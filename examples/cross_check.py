"""Run after lake build, with lake env python examples/cross_check.py.

Compare actual play with the Lean word checker on every balanced binary
matrix of order 1 through 3 and every initial pile vector over 0..3.
Only the standard Python library and the compiled Lean project are used.
"""
from itertools import product
from pathlib import Path
import subprocess

from chipfiring import Pile, bits, pack, vector
from test_chips import all_graphs, decisions, witness


def cases():
    for n in range(1, 4):
        for a in all_graphs(n):
            for c in product(range(4), repeat=n):
                g = Pile(a, c)
                result = decisions(g)
                if result is None:
                    halts, prices = witness(g)
                    if halts:
                        raise ValueError("Unexpected stopping witness")
                    certificate = "0" + vector(prices)
                    expected = "0"
                    wrong = "1" + vector([0] * n)
                else:
                    counts, final = result
                    certificate = "1" + vector(counts)
                    expected = "1" + pack(bits(sum(counts)), pack(vector(counts), vector(final)))
                    # This script gives the same final piles but cannot be least.
                    wrong = "1" + vector([x + 1 for x in counts])
                yield g.encode() + " " + certificate, expected
                yield g.encode() + " " + wrong, "REJECT"


def main():
    data = list(cases())
    check = subprocess.run(
        ["lean", "-j2", "--run", "Verify.lean"],
        cwd=Path(__file__).resolve().parents[1],
        input="".join(line + "\n" for line, _ in data),
        encoding="utf8", stdout=subprocess.PIPE, check=True,
    )
    responses = check.stdout.splitlines()
    if len(responses) != len(data):
        raise RuntimeError(f"Expected {len(data)} lines, got {len(responses)}")
    for i, (reply, (line, expected)) in enumerate(zip(responses, data), 1):
        if reply != expected:
            raise ValueError(f"Case {i}, {line}: expected {expected}, got {reply}")
    print(f"Lean agreed with exhaustive legal play on {len(data)//2} inputs.")
    print(f"All {len(data)//2} invalid firing vectors were rejected.")


if __name__ == "__main__":
    main()
