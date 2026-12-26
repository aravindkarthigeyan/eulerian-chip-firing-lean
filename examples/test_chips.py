"""Independent finite-state checks of chip-firing certificates."""
from itertools import product
from random import Random
from chipfiring import Pile, path_case


def decisions(g):
    """Explore actual legal firings from the initial piles, in every order."""
    seen, active, finals = {}, set(), set()
    cycle = False

    def visit(c, x):
        nonlocal cycle
        if c in active:
            cycle = True
            return
        if c in seen:
            return
        active.add(c)
        moves = [i for i, d in enumerate(g.deg) if 0 < d <= c[i]]
        if not moves:
            finals.add((x, c))
        for i in moves:
            visit(tuple(v + g.arc[i][j] - (i == j) * g.deg[i] for j, v in enumerate(c)),
                  tuple(v + (i == j) for j, v in enumerate(x)))
        active.remove(c)
        seen[c] = x

    visit(g.initial, (0,) * g.n)
    assert (cycle, len(finals)) in ((True, 0), (False, 1))
    return next(iter(finals)) if finals else None


def component(g, i):
    found = {i}
    while True:
        larger = found | {j for k in found for j, a in enumerate(g.arc[k]) if a}
        if larger == found:
            return found
        found = larger


def witness(g):
    """On a full component, the order of the last firings gives prices."""
    x = [0] * g.n
    last = [0] * g.n
    for tick in range(1, 100001):
        i = next((i for i in range(g.n) if g.row(x, i) > g.rhs[i]), None)
        if i is None:
            return True, x
        x[i] += 1
        last[i] = tick
        region = component(g, i)
        if all(last[j] for j in region):
            times = {a: k for k, a in enumerate(sorted(last))}
            raw = {j: times[last[j]] - g.M * x[j] for j in region}
            lo = min(raw.values())
            c = [raw[j] - lo if j in region else (g.B + 1) * g.M for j in range(g.n)]
            return False, c
    raise RuntimeError("Tiny example exceeded the enumeration cap")


def test(g):
    stable = decisions(g)
    b, x = witness(g)
    r = g.report(b, x)
    assert b == (stable is not None)
    assert not g.verify_infinite([0] * g.n) or stable is None
    if b:
        assert (tuple(x), tuple(r["final"])) == stable
        # Translated scripts stabilize algebraically, but are never least.
        assert not g.verify_counts([v + 1 for v in x])
        for i in range(g.n):
            assert not g.verify_counts([v + (i == j) for j, v in enumerate(x)])
    else:
        assert max(x) <= g.M * (g.B + 2)
        assert not g.verify_counts([0] * g.n)
    return b


def all_graphs(n):
    for w in product(range(2), repeat=n*n):
        a = tuple(w[j:j+n] for j in range(0, n*n, n))
        if list(map(sum, a)) == list(map(sum, zip(*a))):
            yield a


def main():
    if not __debug__:
        raise RuntimeError("Tests require Python assertions")
    pos = neg = graphs = 0
    for n in (1, 2, 3):
        for a in all_graphs(n):
            graphs += 1
            for c in product(range(4), repeat=n):
                g = Pile(a, c)
                if test(g):
                    pos += 1
                else:
                    neg += 1
    print(f"All {graphs} labelled balanced Boolean matrices through order 3, initial piles 0..3")
    print(f"{pos+neg} legal state-space checks passed ({pos} halting, {neg} infinite)")
    rng = Random(4135)
    for _ in range(300):
        n = rng.randrange(1, 5)
        a = [[0] * n for _ in range(n)]
        for _ in range(rng.randrange(1, 5)):
            cycle = rng.sample(range(n), rng.randrange(1, n+1))
            k = rng.randrange(1, 4)
            for i, j in zip(cycle, cycle[1:] + cycle[:1]):
                a[i][j] += k
        g = Pile(tuple(map(tuple, a)), tuple(rng.randrange(5) for _ in range(n)))
        test(g)
    print("300 additional seeded balanced multigraphs passed")
    for k in [1, 2, 5, 17, 2**100, 2**256]:
        for extra in (False, True):
            g, b, x = path_case(k, extra)
            report = g.report(b, x)
            if b:
                assert report["length"] == 2*k+1
                assert report["final"] == [0, k, k, 0]
            else:
                assert report["report_word"] == "0"
    print("All path certificates through multiplicity 2^256 passed")


if __name__ == "__main__":
    main()
