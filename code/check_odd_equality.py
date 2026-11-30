"""Check odd-n value and equality cases for real widths and real placements.

Run with Python 3 and the Z3 command-line program on PATH. Rotation puts a
largest gap last. No reflection symmetry or grid is imposed.
"""
import argparse
from fractions import Fraction
import subprocess


def number(x):
    x = Fraction(x)
    if x < 0:
        return f"(- {number(-x)})"
    return str(x.numerator) if x.denominator == 1 else f"(/ {x.numerator} {x.denominator})"


def expression(op, terms):
    return "(" + op + " " + " ".join(terms) + ")"


def constraints(n):
    g = [f"g{i}" for i in range(n)]
    rows = ["(set-logic QF_LRA)", "(declare-const w Real)",
            "(define-fun hinge ((x Real)) Real (ite (> w x) (- w x) 0))"]
    for gap in g:
        rows += [f"(declare-const {gap} Real)", f"(assert (>= {gap} 0))"]
    rows.append(f"(assert (= {expression('+', g)} 1))")
    rows += [f"(assert (<= {gap} {g[-1]}))" for gap in g[:-1]]
    for removed in range(n):
        # Deleting a start merges its incoming and outgoing gaps. The sequence
        # below starts at its predecessor and traverses the surviving circle.
        merged = f"(+ {g[removed-1]} {g[removed]})"
        h = [merged] + [g[(removed+i) % n] for i in range(1, n-1)]
        # A gap of length b following a gap of length a contributes
        # (w-a)_+ - (w-a-b)_+ to the surviving double coverage.
        terms = [f"(- (hinge {h[i-1]}) (hinge (+ {h[i-1]} {b})))"
                 for i, b in enumerate(h)]
        rows.append(f"(define-fun R{removed} () Real {expression('+', terms)})")
    return "\n".join(rows) + "\n", g


def cases(n, g):
    m = n // 2
    u = number(Fraction(m*(2*m-1), n*(m*m-1)))
    one, two, three = (number(Fraction(i, n)) for i in (1, 2, 3))
    short = f"(* {number(m-1+Fraction(1,m))} w)"
    middle = f"(* {n-2} (- w {one}))"
    long = f"(+ {number(1-Fraction(6,n))} (* 2 w))"
    positions = sorted([*range(m), *(Fraction(i*(m-1), m) for i in range(m+1))])
    # The exterior gap of the two-row design is strictly the largest for w<=u
    # (m*w<1). Its interior gaps specify the design, up to rotation.
    staggered = expression("and", [
        f"(= {gap} (* {number(b-a)} w))"
        for gap, a, b in zip(g, positions, positions[1:])])
    uniform = expression("and", [f"(= {gap} {one})" for gap in g])
    period3 = expression("and", [f"(= {gap} {g[(i+3)%n]})" for i,gap in enumerate(g)])

    def sums_at_most_w(k):
        return expression("and", [
            f"(<= {expression('+', [g[(i+j)%n] for j in range(k)])} w)" for i in range(n)])

    yield "zero", "(= w 0)", "0", "true"
    yield "short", f"(< 0 w {u})", short, staggered
    yield "switch", f"(= w {u})", short, f"(or {uniform} {staggered})"
    if n != 5:  # u=2/n for n=5, so this branch is empty there.
        yield "middle", f"(and (< {u} w) (<= w {two}))", middle, uniform
    yield "two-three", f"(< {two} w {three})", long, f"(and {period3} {sums_at_most_w(2)})"
    yield "threshold", f"(= w {three})", "1", period3
    yield "full", f"(and (< {three} w) (<= w 1))", "1", sums_at_most_w(3)


def audit(n, timeout):
    model, g = constraints(n)
    for label, domain, value, shape in cases(n, g):
        at_least = expression("and", [f"(>= R{i} {value})" for i in range(n)])
        better = expression("and", [f"(> R{i} {value})" for i in range(n)])
        # If all scores are >= V then either the layout is classified and
        # has minimum exactly V, or it is a counterexample.
        bad = f"(or {better} (xor {at_least} {shape}))"
        query = model + f"(assert {domain})\n(assert {bad})\n(check-sat)\n"
        result = subprocess.run(["z3", "-in", "-smt2"], input=query, text=True,
                                capture_output=True, check=True, timeout=timeout)
        status = result.stdout.strip()
        if status != "unsat":
            raise RuntimeError(f"n={n} {label}: {status} {result.stderr}")
        print(f"n={n}  {label}  {status}", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", nargs="*", type=int, default=[5, 7, 9, 11, 13, 15])
    parser.add_argument("--timeout", type=int, default=120, help="seconds per query")
    args = parser.parse_args()
    if any(n < 5 or n % 2 == 0 for n in args.n) or args.timeout <= 0:
        parser.error("n must be odd and at least 5, and timeout must be positive")
    print(subprocess.run(["z3", "--version"], capture_output=True, text=True, check=True).stdout.strip(), flush=True)
    for n in args.n:
        audit(n, args.timeout)
