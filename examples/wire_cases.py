"""Reproducible test vectors for the executable Lean verifier."""
from chipfiring import Pile, path_case


def cases():
    for k in (1, 2, 17, 2**80 + 13, 2**256):
        pos, neg = (g.report(b, x) for g, b, x in (path_case(k, t) for t in (False, True)))
        for witness, other in ((pos, neg), (neg, pos)):
            a, b = witness["input_word"], witness["certificate_word"]
            yield f"{a} {b}", witness["report_word"]
            yield f"{a} {other['certificate_word']}", "REJECT"
            yield f"{a} {b}0", "REJECT"
            yield f"{a}1 {b}", "REJECT"
            yield f"{a} {b[:-1]}", "REJECT"
    for g, b, x in [
        (Pile(((0,),), (13,)), True, [0]),
        (Pile(((3,),), (3,)), False, [0]),
        (Pile(((0, 1, 0), (0, 0, 1), (1, 0, 0)), (1, 0, 0)), False, [0, 1, 2]),
        (Pile(((1, 2, 0), (0, 1, 2), (2, 0, 1)), (3, 0, 0)), True, [1, 0, 0]),
    ]:
        r = g.report(b, x)
        yield r["input_word"] + " " + r["certificate_word"], r["report_word"]
    for bad in ("", "1", "spam 10", "001 12", "01 0", "01 1", "0 0", "11  11"):
        yield bad, "REJECT"


if __name__ == "__main__":
    for line, _ in cases():
        print(line)
