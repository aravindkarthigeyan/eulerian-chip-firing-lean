"""Produce and inspect certificates for balanced multigraph chip-firing.

This is a demonstration frontend, separate from the Lean proof of bit
complexity. JSON mode uses z3-solver for witness search only. --path uses
closed-form witnesses and needs only Python 3.10+. The Lean checker reads
the two binary strings printed with --wire.
"""
from __future__ import annotations
import argparse
import json
import sys
from dataclasses import dataclass
from pathlib import Path


def bits(n):
    return format(n, "b")[::-1] if n else ""


def pack(a, b):
    return "0" * len(a) + "1" + a + b


def table(items):
    return "".join(pack(x, "") for x in items)


def vector(xs):
    return table(bits(x) for x in xs)


def valid(xs, n):
    return len(xs) == n and all(type(x) is int and x >= 0 for x in xs)


@dataclass(frozen=True)
class Pile:
    arc: tuple
    initial: tuple

    def __post_init__(self):
        n = len(self.initial)
        if (not n or not valid(self.initial, n) or len(self.arc) != n
                or any(not valid(row, n) for row in self.arc)):
            raise ValueError("Expected a nonempty natural vector and square natural matrix")
        deg = tuple(map(sum, self.arc))
        if deg != tuple(map(sum, zip(*self.arc))):
            raise ValueError("Outgoing and incoming multiplicities differ")
        object.__setattr__(self, "n", n)
        object.__setattr__(self, "deg", deg)
        object.__setattr__(self, "rhs", tuple(d - x - 1 if d else 0
                                             for d, x in zip(deg, self.initial)))
        h = 1 + sum(d + abs(r) + 2 for d, r in zip(deg, self.rhs))
        B = 1 << (n * h.bit_length())
        object.__setattr__(self, "B", B)
        object.__setattr__(self, "M", n * (B + 1) + 1)

    def encode(self):
        rows = (pack(bits(v), vector(row)) for v, row in zip(self.initial, self.arc))
        return "0" * (self.n - 1) + "1" + table(rows)

    def row(self, x, i):
        return sum(self.arc[j][i] * (v - x[i]) for j, v in enumerate(x))

    def verify_counts(self, x):
        """Test stability plus minimality by peeling subsets of the support."""
        if not valid(x, self.n) or any(self.row(x, i) > r for i, r in enumerate(self.rhs)):
            return False
        support = {i for i, v in enumerate(x) if v}
        for _ in range(self.n):
            if not support:
                break
            y = [v - (i in support) for i, v in enumerate(x)]
            support = {i for i in support if self.row(y, i) <= self.rhs[i]}
        return not support

    def verify_infinite(self, c):
        if not valid(c, self.n):
            return False
        for i, r in enumerate(self.rhs):
            z = [-((p - c[i]) // self.M) for p in c]
            if max(z) <= self.B and sum(self.arc[j][i] * d for j, d in enumerate(z)) <= r:
                return False
        return True

    def report(self, halts, x):
        """Recheck a witness. Return both human-readable and raw report fields."""
        if not (self.verify_counts(x) if halts else self.verify_infinite(x)):
            raise ValueError("Invalid certificate")
        result = {"answer": "halts" if halts else "infinite",
                  "counts" if halts else "prices": list(x)}
        if halts:
            final = [a + self.row(x, i) for i, a in enumerate(self.initial)]
            result.update(length=sum(x), final=final)
            result["report_word"] = "1" + pack(bits(sum(x)), pack(vector(x), vector(final)))
        else:
            result["report_word"] = "0"
        result["input_word"] = self.encode()
        result["certificate_word"] = ("1" if halts else "0") + vector(x)
        return result

    def search(self, timeout=15000):
        """Minimize a stopping script or solve for a negative certificate.

        No time bound is claimed for this demonstration solver. The Lean
        algorithm uses extremal price search, not an SMT solver.
        """
        try:
            import z3
        except ImportError as exc:
            raise RuntimeError("JSON search requires z3-solver. --path works without it.") from exc
        pos = z3.Optimize()
        pos.set(timeout=timeout)
        x = z3.IntVector("x", self.n)
        for i, r in enumerate(self.rhs):
            pos.add(x[i] >= 0, x[i] <= self.B, self.row(x, i) <= r)
        opt = pos.minimize(sum(x))
        status = pos.check()
        if status == z3.sat:
            m = pos.model()
            y = [m[t].as_long() for t in x]
            if not self.verify_counts(y) or str(opt.lower()) != str(sum(y)):
                raise RuntimeError("SMT search did not finish minimization")
            return True, y
        if status != z3.unsat:
            raise RuntimeError("SMT search incomplete: " + pos.reason_unknown())
        # c_i = M y_i + t_i. The last update times need only retain their order.
        neg = z3.Solver()
        neg.set(timeout=timeout)
        y = z3.IntVector("y", self.n)
        t = z3.IntVector("t", self.n)
        for i, r in enumerate(self.rhs):
            neg.add(y[i] >= 0, y[i] <= self.B + 1, t[i] >= 0, t[i] <= self.n)
            z = [y[i] - y[j] + z3.If(t[i] > t[j], 1, 0) for j in range(self.n)]
            neg.add(z3.Or(sum(self.arc[j][i] * d for j, d in enumerate(z)) > r,
                          *[d > self.B for d in z]))
        if neg.check() != z3.sat:
            raise RuntimeError("Negative witness search incomplete: " + neg.reason_unknown())
        m = neg.model()
        c = [self.M * m[b].as_long() + m[a].as_long() for b, a in zip(y, t)]
        if not self.verify_infinite(c):
            raise RuntimeError("SMT witness failed the independent test")
        return False, c


def path_case(k, extra):
    if k <= 0:
        raise ValueError("Multiplicity must be positive")
    g = Pile(((0, k, 0, 0), (k, 0, 1, 0), (0, 1, 0, k), (0, 0, k, 0)),
             (k, k + int(extra), 0, 0))
    if extra:
        return g, False, (0, 1, k * g.M + 2, k * g.M + 3)
    return g, True, (k + 1, k, 0, 0)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    choice = ap.add_mutually_exclusive_group(required=True)
    choice.add_argument("--path", type=int, metavar="M", help="both 4-vertex examples")
    choice.add_argument("--json", type=Path, help="input file with arc and initial entries")
    ap.add_argument("--wire", action="store_true", help="print pairs of words for Verify.lean")
    ap.add_argument("--raw", action="store_true", help="include encoded words in the JSON output")
    ap.add_argument("--timeout", type=int, default=15000, help="milliseconds per SMT check")
    args = ap.parse_args()
    if args.json:
        data = json.loads(args.json.read_text(encoding="utf-8"))
        g = Pile(tuple(map(tuple, data["arc"])), tuple(data["initial"]))
        if "counts" in data and "prices" in data:
            raise ValueError("Supply only one witness")
        if "counts" in data:
            query = (True, data["counts"])
        elif "prices" in data:
            query = (False, data["prices"])
        else:
            query = g.search(args.timeout)
        cases = [(g, *query)]
    else:
        cases = [path_case(args.path, b) for b in (False, True)]
    for graph, answer, proof in cases:
        r = graph.report(answer, proof)
        if args.wire:
            print(r["input_word"], r["certificate_word"])
        else:
            if not args.raw:
                r = {k: v for k, v in r.items() if not k.endswith("_word")}
            print(json.dumps(r))


if __name__ == "__main__":
    try:
        main()
    except (ValueError, TypeError, KeyError, RuntimeError, OSError) as exc:
        sys.exit(str(exc))
