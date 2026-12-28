"""Independent finite checks for the short proof. Python 3.10+, standard library."""
from itertools import combinations, product
from math import prod


def check_transversals():
    def sums(s):
        return {(a + b) % 9 for a, b in product(s, repeat=2)}

    def neg(s):
        return {(-a) % 9 for a in s}

    triples = [set(t) for t in product(*(range(i, 9, 3) for i in range(3)))]
    assert len(triples) == 27
    for triple in triples:
        centers = [a for a in triple if (sum(triple) - 3*a) % 9 == 0]
        assert len(centers) == 1
        m = centers[0]
        step = (next(iter(triple - {m})) - m) % 9
        assert step % 3 and {(m + i*step) % 9 for i in (-1, 0, 1)} == triple
        assert not any(sums(triple).isdisjoint(b) and sums(b).isdisjoint(c)
                       and sums(c).isdisjoint(neg(triple))
                       for b, c in product(triples, repeat=2))
    first = {8, 0, 1}
    second = [b for b in triples if sums(first).isdisjoint(b)]
    assert second == [{3, 4, 5}, {4, 5, 6}]
    for b in second:
        fourth = [c for c in triples if sums(b).isdisjoint(c)]
        assert len(fourth) == 2
        assert all(not sums(c).isdisjoint(neg(first)) for c in fourth)
    print("27 transversals. Four normalized continuations, none compatible with S8.")


def count_sections(moduli, x, expected):
    """Enumerate all symmetric choices after fixing the doubled pair +/-x."""
    elements = list(product(*(range(m) for m in moduli)))
    index = {a: i for i, a in enumerate(elements)}

    def plus(a, b):
        return tuple((s + t) % m for s, t, m in zip(a, b, moduli))

    def neg(a):
        return tuple(-s % m for s, m in zip(a, moduli))

    zero = elements[0]
    assert x != zero and plus(x, x) == neg(x)
    line = {zero, x, neg(x)}
    pairs = []
    remaining = set(elements) - line
    while remaining:
        rep = min(remaining)
        orbit = sorted(plus(rep, p) for p in line)
        opposite = [neg(p) for p in orbit]
        assert set(orbit).isdisjoint(opposite)
        remaining.difference_update(orbit + opposite)
        pairs.append([(index[a], index[b]) for a, b in zip(orbit, opposite)])
    assert len(pairs) * 6 + 3 == prod(moduli)

    # A bit for each group element. Only distinct summands are inspected.
    bits = [1 << i for i in range(len(elements))]
    table = [[bits[index[plus(a, b)]] for b in elements] for a in elements]
    hits = visited = 0

    def extend(i, selected, mask, allowed):
        nonlocal visited, hits
        if i == len(pairs):
            visited += 1
            hits += int(allowed)
            return
        for a, b in pairs[i]:
            if not allowed:
                # Keep the exact size of the rejected subtree in the count.
                visited += 3 ** (len(pairs) - 1 - i)
                continue
            enlarged = selected + (a, b)
            bigger = mask | bits[a] | bits[b]
            ok = not any(table[u][v] & bigger for u, v in combinations(enlarged, 2))
            extend(i + 1, enlarged, bigger, ok)

    i, j = index[x], index[neg(x)]
    extend(0, (i, j), bits[i] | bits[j], True)
    assert visited == 3 ** len(pairs)
    assert (hits > 0) == expected
    print(f"{moduli} with x={x}: {hits} weak sections among {visited} choices.")


def check_constructions():
    for w in [1, 3, 7, 9, 13, 21]:
        band = list(range(w, 2*w+1))
        assert all((a + b) % (3*w) not in band for a, b in combinations(band, 2))
        grid = set(product(range(3), band)) - {(0, w), (0, 2*w)}
        assert len(grid) == 3*w+1
        assert all(((a+b) % 3, (c+d) % (3*w)) not in grid
                   for (a, c), (b, d) in combinations(grid, 2))
    print("Both positive constructions passed for w = 1, 3, 7, 9, 13, 21.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so all checks execute.")
    check_transversals()
    check_constructions()
    count_sections((3,), (1,), True)
    count_sections((3, 3), (1, 0), True)
    count_sections((3, 9), (1, 0), True)
    count_sections((3, 9), (0, 3), True)
    count_sections((3, 3, 3), (1, 0, 0), False)
    count_sections((9, 9), (3, 0), False)
