"""Compile the circle proofs in a fresh directory and independently replay each module."""
from __future__ import annotations

import argparse
import hashlib
import os
from pathlib import Path
import re
import shlex
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
MODULES = (
    "RealLineModel", "RealCircle", "RealNoGap", "CircleBranch", "RealScore",
    "RealRigidity", "RealRows", "RealShortBound", "RealSpacing", "RealLoss",
    "CoverageValue", "RealSimpleRows", "RealAllBounds", "RealUniform", "AllWindows", "DoubleCover",
    "OrderedLayouts", "EqualityBranches", "EqualityDepthSpacing", "EqualityDepth",
    "EqualityPairs", "EqualityGaps", "EqualityFull", "EqualityBands", "AllOptimalLayouts", "ExamplesWide",
    "GapCap", "EvenObjective", "EvenNoSingle", "EvenShort", "EvenPairs", "EvenMiddle",
    "EvenFour", "EvenMany", "SixCovered", "SixGapFamilies", "EvenOptimalLayouts",
    "NineGapSupport", "NineGapUpper", "NineGapWitness", "NineGapFixed", "NineGapValue",
    "NineExactSpan", "EndpointInterpolation", "TripleRowsInterpolation",
    "DenseDeletionCore", "NoncoprimeOrbitCore", "ClusterSlopeCore",
)
MAIN = tuple("DoubleHits.RealCircle." + name for name in (
    "exact_value_all_windows", "odd_short_envelope", "odd_short_upper", "odd_short_attained",
    "odd_short_score_iff", "odd_short_unique", "odd_zero_layout", "odd_switch_layouts",
    "switch_distinct_witnesses", "odd_after_switch", "odd_middle_layouts",
    "odd_middle_coprime_unique", "odd_critical_layouts", "odd_above_critical_layouts",
    "odd_all_optimal_layouts", "even_all_optimal_layouts", "six_all_below_half",
    "six_layouts", "six_covered_boundary", "six_gap_shape_of_guarantee", "six_guarantee_of_gap_shape",
    "even_strict_short_layouts", "even_two_boundary_layouts", "even_middle_layouts",
    "general_critical_layouts", "general_wide_layouts", "even_zero_layout", "unit_all_layouts",
    "two_all_layouts", "gap_cap_real", "five_gap_cap_real", "nine_gap_comparison",
)) + tuple("DoubleHits.ExamplesWide." + name for name in (
    "nine_each_deletion", "nine_optimal", "five_switch_scores", "seven_switch_scores",
))
MAIN += ("DoubleHits.EvenFour.four_optimal_iff", "DoubleHits.EvenFour.three_arc_length",
         "DoubleHits.RealSpacing.middle_alternating_iff", "DoubleHits.RealSpacing.six_period_of_middle")
MAIN += tuple("DoubleHits.RealCircle." + name for name in (
    "fitsSpan_iff_gapAfter", "nine_fixed_span_max", "nine_gapped_isLUB", "nine_gapped_attained_iff",
    "nine_three_tenths_supremum", "nine_three_tenths_gap_tradeoff", "nine_width_one_no_gap",
    "nine_gap_width_upper",
)) + ("DoubleHits.NineGap.line_each", "DoubleHits.NineGap.circle_each",
      "DoubleHits.RealLine.span_ledger_bound", "DoubleHits.NineExactSpan.descending_max",
      "DoubleHits.NineExactSpan.plateau_max", "DoubleHits.RealLine.volume_survives_blend_common",
      "DoubleHits.RealLine.volume_survives_blend", "DoubleHits.RealLine.tripleRows_middle_attained",
      "DoubleHits.RealLine.tripleRows_capacity_max")
MAIN += (
    "DenseDeletionCore.telescoping_step", "DenseDeletionCore.dense_spacing",
    "DenseDeletionCore.window_bound_and_equality", "NoncoprimeOrbitCore.orbit_partial_sum_bounds",
    "NoncoprimeOrbitCore.high_mean_orbit_has_separation", "ClusterSlopeCore.unimodal_nonpositive_prefix",
    "ClusterSlopeCore.increment_ratio_test", "ClusterSlopeCore.three_cluster_windows_exceed_budget",
)
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def run(args, cwd=ROOT, env=None):
    print("$", shlex.join([Path(args[0]).name, *map(str, args[1:])]), flush=True)
    result = subprocess.run(args, cwd=cwd, env=env, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT)
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    return result.stdout


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fetch", action="store_true", help="download pinned dependencies and their official mathlib cache")
    args = parser.parse_args()
    lake = shutil.which("lake")
    if lake is None:
        raise SystemExit("请将与 lean-toolchain 匹配的 Lean 和 Lake 工具链加入 PATH。")
    if args.fetch:
        imports = set()
        for module in MODULES:
            for line in (ROOT / (module + ".lean")).read_text().splitlines():
                imports.update(re.findall(r"^import (Mathlib\.[\w.]+)$", line.strip()))
        run([lake, "exe", "cache", "get", *sorted(imports)],
            env={**os.environ, "MATHLIB_NO_CACHE_ON_UPDATE": "1"})
    lean = subprocess.check_output([lake, "env", "which", "lean"], cwd=ROOT, text=True).strip()
    checker = subprocess.check_output([lake, "env", "which", "leanchecker"], cwd=ROOT, text=True).strip()
    run([lean, "--version"])
    manifest = ROOT / "lake-manifest.json"
    print("lake-manifest.json SHA-256", hashlib.sha256(manifest.read_bytes()).hexdigest())

    raw_paths = subprocess.check_output([lake, "env", "printenv", "LEAN_PATH"],
                                        cwd=ROOT, text=True).strip().split(os.pathsep)
    deps = []
    for entry in raw_paths:
        if not entry:
            continue
        path = Path(entry)
        if not path.is_absolute():
            path = ROOT / path
        path = path.resolve()
        if path != ROOT and not path.is_relative_to((ROOT / ".lake" / "build").resolve()):
            deps.append(str(path))

    with tempfile.TemporaryDirectory(prefix="double-cover-real-") as name:
        tmp = Path(name)
        # leanchecker calls lean by name from outside the project directory.
        env = {
            **os.environ,
            "PATH": os.pathsep.join([str(Path(lean).parent), os.environ["PATH"]]),
            "LEAN_PATH": os.pathsep.join([name, *deps]),
            "LEAN_NUM_THREADS": "1",
        }
        for module in MODULES:
            src = ROOT / (module + ".lean")
            if re.search(r"\b(?:sorry|admit|axiom|native_decide)\b", src.read_text()):
                raise SystemExit("需审查的证明占位或额外可信声明：" + src.name)
            shutil.copyfile(src, tmp / src.name)
            print("\nSHA-256", hashlib.sha256(src.read_bytes()).hexdigest(), src.name, flush=True)
            output = run([lean, "-j", "1", "-o", module + ".olean", src.name], tmp, env)
            if re.search(r"\bsorryAx\b|declaration uses 'sorry'", output):
                raise SystemExit("未完成的声明：" + module)
            run([checker, "--verbose", module], tmp, env)

        audit = tmp / "AuditMain.lean"
        audit.write_text("import EvenOptimalLayouts\nimport ExamplesWide\nimport NineGapValue\nimport NineExactSpan\nimport TripleRowsInterpolation\nimport DenseDeletionCore\nimport NoncoprimeOrbitCore\nimport ClusterSlopeCore\n" + "\n".join(
            "#print axioms " + theorem for theorem in MAIN) + "\n")
        result = run([lean, audit.name], tmp, env)
        for theorem in MAIN:
            match = re.search(re.escape("'" + theorem + "' depends on axioms: [")
                              + r"([^\]]*)\]", result)
            if match is None or set(match.group(1).split(", ")) != STANDARD:
                raise SystemExit("主定理的公理依赖与预期不符：" + theorem)
    print(f"PASS: {len(MODULES)} modules freshly compiled and kernel-replayed; "
          f"all {len(MAIN)} main declarations audited.", flush=True)


if __name__ == "__main__":
    main()
