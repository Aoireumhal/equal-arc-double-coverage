"""Nine equal intervals: exact closed-gap optimization and a symbolic lower certificate.

Run: python3 -B check_nine_gap.py
Requires the Z3 executable for the continuous optimizer and the UNSAT checks.
The affine endpoint certificate uses only Python integer and rational arithmetic.
"""
from fractions import Fraction
import re
import subprocess


def numeral(value):
    value = Fraction(value)
    if value < 0:
        return f"(- {numeral(-value)})"
    if value.denominator == 1:
        return str(value.numerator)
    return f"(/ {value.numerator} {value.denominator})"


def total(terms):
    if not terms:
        return "0"
    return terms[0] if len(terms) == 1 else "(+ " + " ".join(terms) + ")"


def run_z3(problem, timeout=60):
    process = subprocess.run(["z3", "-in", "-smt2"], input=problem, text=True,
                             capture_output=True, timeout=timeout)
    if process.returncode or "(error " in process.stdout:
        raise RuntimeError((process.stderr or process.stdout).strip())
    return process.stdout.strip()


def sexpression(text):
    tokens = iter(re.findall(r"\(|\)|[^()\s]+", text))

    def read(token):
        if token != "(":
            return token
        items = []
        for item in tokens:
            if item == ")":
                return items
            items.append(read(item))
        raise ValueError("Incomplete Z3 expression")

    result = read(next(tokens))
    if next(tokens, None) is not None:
        raise ValueError("Unexpected trailing Z3 output")
    return result


def rational(expr):
    if isinstance(expr, str):
        return Fraction(expr)
    if len(expr) == 3 and expr[0] == "/":
        return rational(expr[1]) / rational(expr[2])
    if len(expr) == 2 and expr[0] == "-":
        return -rational(expr[1])
    raise ValueError(f"Unexpected Z3 rational output {expr!r}")


def sweep(starts, r, w):
    """Direct midpoint test on all phase cells, entirely in rational arithmetic."""
    endpoints = sorted({Fraction(0), Fraction(1), *starts, *((p + w) % 1 for p in starts)})
    answers = [Fraction(0) for _ in starts]
    for a, b in zip(endpoints, endpoints[1:]):
        midpoint = (a + b) / 2
        active = [(midpoint - p) % 1 < w for p in starts]
        count = sum(active)
        for j in range(len(starts)):
            if count - active[j] >= r:
                answers[j] += b - a
    return answers


def line_model():
    """Sorted real starts; score after each deletion = adjacent hinges minus two-step hinges."""
    rows = ["(set-logic QF_LRA)", "(declare-const w Real)", "(assert (>= w 0))",
            "(declare-const R Real)"]
    rows.extend(f"(declare-const x{i} Real)" for i in range(9))
    rows.append("(assert (= x0 0))")
    rows.extend(f"(assert (<= x{i} x{i+1}))" for i in range(8))
    for i in range(9):
        for j in range(i+1, 9):
            length = f"(- (+ x{i} w) x{j})"
            rows.append(f"(define-fun h{i}_{j} () Real (ite (>= {length} 0) {length} 0))")
    for deleted in range(9):
        b = [i for i in range(9) if i != deleted]
        adjacent = total([f"h{i}_{j}" for i, j in zip(b, b[1:])])
        two_step = total([f"h{i}_{j}" for i, j in zip(b, b[2:])])
        rows.append(f"(assert (<= R (- {adjacent} {two_step})))")
    return "\n".join(rows) + "\n"


def check_unsat(base, claim, name):
    output = run_z3(base + f"(assert {claim})\n(check-sat)\n")
    if output != "unsat":
        raise AssertionError((name, output))
    print(f"  {name}: {output}")


def optimize_and_refute():
    model = line_model()
    fixed = model + "(assert (= w (/ 3 10)))\n"
    closed = fixed + "(assert (<= x8 (/ 7 10)))\n"
    names = ["R"] + [f"x{i}" for i in range(9)]
    query = "(maximize R)\n(check-sat)\n(get-value (" + " ".join(names) + "))\n"
    output = run_z3(closed + query)
    status, _, answers = output.partition("\n")
    if status != "sat":
        raise AssertionError(output)
    values = {name: rational(val) for name, val in sexpression(answers)}
    starts = [values[name] for name in names[1:]]
    optimum = values["R"]
    assert sorted(starts) == starts and starts[0] == 0 and starts[-1] <= Fraction(7,10)
    assert min(sweep(starts, 2, Fraction(3,10))) == optimum == Fraction(37,40)
    print(f"Z3 optimum on the closed domain: {optimum}; starts: {' '.join(map(str,starts))}")
    check_unsat(closed, f"(> R {numeral(optimum)})", "A larger score on the closed domain")
    check_unsat(fixed, "(and (< x8 (/ 7 10)) (>= R (/ 37 40)))", "A positive gap with score at least 37/40")
    family = model + ("(declare-const s Real)\n(assert (> w 0))\n(assert (<= 0 s w))\n"
                      "(assert (<= x8 (+ (* 2 w) s)))\n(assert (>= (* 4 R) (+ (* 12 w) s)))\n")
    mismatch = "(or " + " ".join(f"(not (= (* 4 x{i}) (+ (* {4*a} w) (* {b} s))))"
                                 for i,(a,b) in enumerate(STARTS)) + ")"
    check_unsat(family, mismatch, "Another sorted layout reaching the bound with span budget 3w+s (0 <= s <= w)")
    # S is the end of the last window; the layout is contained in [0,S].
    check_unsat(model, "(or (> R (+ x8 w)) (> (* 4 R) (+ x8 (* 10 w))) (> (* 4 R) (* 13 w)))",
                "A real layout violating S, (S+9w)/4 or 13w/4")
    check_unsat(model, "(and (> R (* 3 w)) (> (* 4 R) (- (* 16 w) x8)))",
                "A real layout violating max(3w, (17w-S)/4) for prescribed span S")


# Each coordinate (a,b) denotes a*w+b*s/4, for 0 <= s <= w.
STARTS = ((0,0),(0,0),(0,3),(1,0),(1,2),(1,4),(2,1),(2,4),(2,4))
MIDDLE_LABELS = ((0,1),(0,1,2),(2,3),(2,3,4),(3,4),(3,4,5),
                 (4,5),(4,5,6),(5,6),(6,7,8),(7,8))


def symbolic_endpoints():
    ends = [(a+1, b) for a,b in STARTS]
    # Sort once in the open cone; an ordering of affine functions extends to
    # the closed cone iff it holds on both boundary rays s=0 and s=w.
    cuts = sorted(set(STARTS) | set(ends), key=lambda p: 8*p[0]+p[1])
    lengths = [(0,0) for _ in STARTS]
    for (a,b), (c,d), labels in zip(cuts[:-1], cuts[1:], MIDDLE_LABELS, strict=True):
        du, dv = c-a, d-b
        assert du >= 0 and 4*du+dv >= 0
        active = tuple(i for i, (start,end) in enumerate(zip(STARTS,ends))
                       if cuts.index(start) <= cuts.index((a,b)) < cuts.index(end))
        assert active == labels
        for i in range(9):
            if len(set(active)-{i}) >= 2:
                u,v = lengths[i]
                lengths[i] = (u+du,v+dv)
    assert len(cuts) == len(MIDDLE_LABELS)+1
    assert lengths == [(3,1),(3,1),(3,2),(3,1),(3,2),(3,1),(3,2),(3,1),(3,1)]
    print("For 0 <= s <= w, deletion scores are 3w + (s/4)*(1,1,2,1,2,1,2,1,1).")
    for delta in map(Fraction, ("0","1/1000","1/50","1/10")):
        w,s = Fraction(3,10),Fraction(1,10)-delta
        p = [a*w+b*s/4 for a,b in STARTS]
        expected = [a*w+b*s/4 for a,b in lengths]
        assert sweep(p,2,w) == expected
        assert 1-p[-1]-w == delta and min(expected) == Fraction(37,40)-delta/4
        print(f"  gap={delta}, deletion scores: {' '.join(map(str,expected))}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run this check without Python optimization so that all assertions are evaluated.")
    print(subprocess.run(["z3","--version"],check=True,capture_output=True,text=True).stdout.strip())
    optimize_and_refute()
    symbolic_endpoints()
