"""Exact checks of finite implication, geometric support and the dephasing control."""
from fractions import Fraction as Q
from itertools import product

from verify_examples import partitions


def implications(p, q):
    """Truth table from event probabilities. Subsets are integer bit masks."""
    events = range(1 << len(p))
    def masses(r):
        return [sum(r[i] for i in range(len(r)) if A & (1 << i)) for A in events]
    u, v = masses(p), masses(q)
    return {(A, B): max(u[A], v[A]) > 0 and u[A & ~B] == v[A & ~B] == 0
            for A, B in product(events, repeat=2)}


def support():
    laws = [tuple(Q(x, 4) for x in row) for row in product(range(5), repeat=3)
            if sum(row) == 4]
    assert len(laws) == 15
    tables = {}
    defined = partial = empty = 0
    for p, q in product(laws, repeat=2):
        table = implications(p, q)
        S = sum(1 << i for i in range(3) if p[i] > 0 or q[i] > 0)
        for (A, B), value in table.items():
            assert value == (A & S != 0 and A & S & ~B == 0)
        assert table == tables.setdefault(S, table)
        # Conditioning needs positive success separately on both rows.
        for H in range(8):
            def keep(r):
                return tuple(w if H & (1 << i) else Q(0) for i,w in enumerate(r))
            u, v = keep(p), keep(q)
            if not sum(u) or not sum(v):
                if sum(u)+sum(v):
                    partial += 1
                else:
                    empty += 1
                continue
            defined += 1
            normalized = [tuple(w / sum(row) for w in row) for row in (u, v)]
            assert all(sum(row) == 1 for row in normalized)
            for (A, B), value in implications(*normalized).items():
                assert value == table[A & H, B]
        # All binary maps, including maps leaving an entire label unused.
        for mask in range(8):
            preimage = [0, mask, 7 ^ mask, 7]
            def push(r):
                a = sum(r[i] for i in range(3) if mask & (1 << i))
                return a, 1-a
            for (C, D), value in implications(push(p), push(q)).items():
                assert value == table[preimage[C], preimage[D]]
    assert defined + partial + empty == len(laws)**2 * 8
    assert defined > 0 and partial > 0 and empty > 0
    print(f"Conditioning: {defined} valid pairs x 64 event pairs, "
          f"{partial} with only one row defined, {empty} with neither defined.")
    assert len(tables) == len({tuple(t.values()) for t in tables.values()}) == 7
    p, q, r = (Q(1, 2), Q(1, 2), 0), (Q(3, 4), Q(1, 4), 0), (Q(1, 2), 0, Q(1, 2))
    assert implications(p, p) == implications(q, q)
    assert not implications(p, p)[7, 5] and implications(r, r)[7, 5]
    print("Support: 225 preparation pairs, 14400 event pairs, 28800 pullbacks, 7 tables.")


# Gaussian rationals represented by (real, imaginary) pairs.
def dot(row, col):
    assert len(row) == len(col)
    pairs = tuple(zip(row, col))
    return (sum(x*u-y*v for (x, y), (u, v) in pairs),
            sum(x*v+y*u for (x, y), (u, v) in pairs))


def matmul(a, b):
    return [[dot(row, col) for col in zip(*b)] for row in a]


def adjoint(a):
    return [[(x, -y) for x, y in col] for col in zip(*a)]


def trace(a):
    return tuple(sum(row[i][k] for i, row in enumerate(a)) for k in range(2))


def geometry():
    """rho=X X*, E=Y* Y. Check E on the columns of rho independently of YX."""
    z, e = (0, 0), (1, 0)
    a, b, j = (Q(3, 5), 0), (Q(4, 5), 0), (0, Q(4, 5))
    factors = [[[e], [z]], [[z], [e]], [[a], [b]], [[a], [j]], [[j], [a]],
               [[a, z], [z, b]]]
    filters = [adjoint(x) for x in factors] + [[[z, z]], [[e, z], [z, e]]]
    probabilities = {}
    for i, X in enumerate(factors):
        rho = matmul(X, adjoint(X))
        assert trace(rho) == e
        for k, Y in enumerate(filters):
            E = matmul(adjoint(Y), Y)
            weight, imag = trace(matmul(rho, E))
            assert imag == 0 and 0 <= weight <= 1
            assert weight == sum(x*x+y*y for row in matmul(Y, X) for x, y in row)
            kills_range = all(c == z for row in matmul(E, rho) for c in row)
            assert (weight == 0) == kills_range
            probabilities[i, k] = weight
    # A fixed rank-one effect distinguishes equal-rank pure states.
    assert probabilities[3, 3] == 1 and probabilities[4, 3] == 0
    assert all(probabilities[5, k] > 0 for k in range(6))
    print("Geometry: 6 preparations x 8 effects, including complex orthogonal rays.")


def dephasing():
    paths = (1, 2, 3, 4)
    parts = list(partitions(paths))
    assert len(set(parts)) == len(parts) == 15
    def success(B, t, flips=()):
        # Group amplitudes are 1 and exp(2 pi i/3).
        a = sum(-1 if i in flips else 1 for i in B if i <= 2)
        b = sum(-1 if i in flips else 1 for i in B if i > 2)
        return ((1-t)*len(B) + t*(a*a + b*b - a*b))/16
    for t in (Q(0), Q(1)):
        for part in parts:
            for B in part:
                w = success(B, t)
                assert w > 0 and Q(len(B), 4)-w > 0
    # Same initial state and filter. Change one three-block instrument only.
    binary = [part for part in parts if len(part) == 2]
    assert len(binary) == 7
    for part in binary:
        Z = sum(success(b, Q(1)) for b in part)
        assert all(success(b, Q(1))/Z == Q(len(b), 4) for b in part)
    part = ((1, 2), (3,), (4,))
    pooled = tuple(Q(len(b), 4) for b in part)
    for flips, expected in [((), (Q(2, 3), Q(1, 6), Q(1, 6))),
                            ((2,), (Q(0), Q(1, 2), Q(1, 2)))]:
        weights = tuple(success(b, Q(1), flips) for b in part)
        law = tuple(w / sum(weights) for w in weights)
        assert law == expected
        assert (implications(law, law) == implications(pooled, pooled)) == (not flips)
    print("Shared numerator: all 7 binary tests pass, changing one branch removes label 12.")
    for k in range(101):
        t = Q(k, 100)
        assert success(paths, t, (1, 3)) == (1-t)/4
    print("Dephasing: 15 partitions at both endpoints, 101 phase-flip checks.")


def binary_criterion():
    """Three paths, real sign amplitudes, uniform final projection."""
    pooled = (Q(2, 3), Q(1, 3))
    reference = implications(pooled, pooled)
    cases = []
    for signs in product((-1, 1), repeat=3):
        for single in range(3):
            pair_sum = sum(signs)-signs[single]
            pair = Q(pair_sum**2, 9)
            atom = Q(1, 9)
            row = pair/(pair+atom), atom/(pair+atom)
            assert row[0] in (0, Q(4, 5))
            assert row != pooled
            assert (implications(row, row)==reference) == (pair>0)
            if not pair:
                assert abs(row[0]-pooled[0]) == pooled[0]
            cases.append(row[0])
    assert cases.count(Q(4, 5))==cases.count(0)==12
    # Impossible antecedents are inapplicable even for self-implication.
    t = implications((Q(1), Q(0)), (Q(1), Q(0)))
    assert t[3, 1] and not t[2, 2] and not t[2, 1] and not t[2, 0]
    # Deterministic preparations with the same union as one fair preparation.
    fair = (Q(1, 2), Q(1, 2))
    assert implications((Q(1), Q(0)), (Q(0), Q(1))) == implications(fair, fair)
    print("Binary criterion: 24 sign/split tests, 12 full supports and 12 missing labels. Two-point premise checks passed.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    support()
    geometry()
    dephasing()
    binary_criterion()
    print("PASS")
