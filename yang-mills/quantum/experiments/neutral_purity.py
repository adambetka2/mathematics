from itertools import combinations, permutations, product
from math import isclose, prod, sqrt


AXES = range(4)
EDGES = [(2, 3), (1, 3), (1, 2), (0, 1), (0, 2), (0, 3)]
SIGNS = list(range(64))


def parity(mask):
    return (mask & (mask >> 3)).bit_count() % 2


def permute(mask, p):
    def index(edge):
        return EDGES.index(tuple(sorted(p[i] for i in edge)))
    return sum(((mask >> i) & 1) << index(edge) for i, edge in enumerate(EDGES))


def projection_checks():
    for p in permutations(AXES):
        assert all(parity(permute(b, p)) == parity(b) for b in SIGNS)
    for m in range(1, 8):
        for j in range(3):
            unit = 1 << j
            if not m & unit:
                continue
            p = list(AXES)
            p[0], p[j+1] = p[j+1], p[0]
            b = permute(m, p)
            assert b % 8 == unit
            assert permute(m + 8 * unit, p) == b + 8 * unit
            k = b // 8
            for e in range(8):
                chi = lambda l: (-1) ** (l & e).bit_count()
                assert chi(k) - chi(k + unit) <= 1 - chi(unit)
    print("Pfaffian signs, all choices of projected bit and sign removal passed.")


def flat_signs():
    masks = set()
    for q in product(range(4), repeat=4):
        masks.add(sum(1 << h for h, (i, j) in enumerate(EDGES)
                      if q[i] and q[j] and q[i] != q[j]))
    assert masks == {b for b in SIGNS if not parity(b)}
    assert len(masks) == 36
    print("Quaternion representatives realize exactly the 36 even twist graphs.")


def check_tree(lengths):
    links = set(product(AXES, product(*(range(n) for n in lengths))))
    tree = {(i, x) for i, x in links if x[i] < lengths[i]-1 and not any(x[i+1:])}
    loops = {(i, x) for i, x in links if x[i] == lengths[i]-1 and sum(x) == x[i]}
    V = prod(lengths)
    assert len(tree) == V-1 and len(loops) == 4
    known = tree | loops
    used_faces = set()

    def move(x, i, step):
        return tuple((v + (step if h == i else 0)) % lengths[h] for h, v in enumerate(x))

    def stage(link):
        i, x = link
        if x[i] != lengths[i]-1:
            return 0, sum(x[i+1:])
        if not any(x[i+1:]):
            return 1, sum(x[:i])
        return 2, sum(x[i+1:])

    for i, x in sorted(links - known, key=stage):
        j = max(h for h in AXES if h != i and x[h])
        y = move(x, j, -1)
        assert {(i, y), (j, y), (j, move(y, i, 1))} <= known
        assert (i, x) not in known
        known.add((i, x))
        used_faces.add((y, min(i, j), max(i, j)))
    assert known == links and len(used_faces) == 3*V-3
    for i, j in combinations(AXES, 2):
        for x in product(*(range(n) for n in lengths)):
            factors = [(i, 1), (j, 1), (i, -1), (j, -1)]
            word = []
            for h, sign in factors:
                if x[h] == lengths[h]-1:
                    if word and word[-1] == (h, -sign):
                        word.pop()
                    else:
                        word.append((h, sign))
            assert not word or word == factors


def cylinder_check():
    n = 27
    rho = (sqrt(2)-1) ** (1/n)
    for l in range(1, 65):
        x = rho**l
        Z = [(1+x)**3 * x**((b % 8).bit_count()) * ((1-x)/(1+x))**((b//8).bit_count())
             for b in SIGNS]
        for j in AXES:
            p = list(AXES)
            p[0], p[j] = p[j], p[0]
            for m, e in product(range(8), repeat=2):
                value = sum((-1)**((k & e).bit_count()) * Z[permute(m+8*k, p)]
                            for k in range(8)) / 8
                assert value >= -1e-12
                if j == 0:
                    assert isclose(value, x**(m.bit_count()+e.bit_count()), abs_tol=1e-12)
        D = sum((-1)**parity(b) * Z[b] for b in SIGNS) / 8
        W = (Z[1]-Z[9])/2
        assert isclose(D, (1+x*x)**3) and isclose(W, x*x*(1+x)**2)
        assert D-1 <= 7*W
        if l == n:
            for p in permutations(AXES):
                assert all(isclose(Z[b], Z[permute(b, p)]) for b in SIGNS)
    print("Cylinder example passed all four Fourier signs and cube exchange.")


if __name__ == "__main__":
    projection_checks()
    flat_signs()
    cylinder_check()
    for lengths in product((3, 4, 5), repeat=4):
        check_tree(lengths)
    print("Triangular plaquette coordinates and wrap words passed on 81 rectangles.")
