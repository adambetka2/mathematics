import sys, itertools
from pysat.card import CardEnc, EncType
from pysat.formula import CNF

class Model:
    def __init__(self, nfix, norb, k, lam, mu):
        self.nfix, self.norb, self.k, self.lam, self.mu = nfix, norb, k, lam, mu
        self.n = nfix + 3 * norb
        self.img = list(range(nfix)) + [nfix + 3 * (o) + (i + 1) % 3 for o in range(norb) for i in range(3)]
        self.val, self.var, self.nv, self.clauses, self.gate = {}, {}, 0, [], {}
    def pt(self, o, i): return self.nfix + 3 * o + i % 3
    def cls(self, x, y):
        best = None
        for _ in range(3):
            c = (x, y) if x < y else (y, x)
            if best is None or c < best: best = c
            x, y = self.img[x], self.img[y]
        return best
    def new(self):
        self.nv += 1; return self.nv
    def set(self, x, y, b):
        c = self.cls(x, y)
        if self.val.get(c, b) != b: raise ValueError(f'conflict {c}')
        self.val[c] = b
    def lit(self, x, y):
        c = self.cls(x, y)
        if c in self.val: return self.val[c]
        if c not in self.var: self.var[c] = self.new()
        return self.var[c]
    def AND(self, a, b):
        if a is False or b is False: return False
        if a is True: return b
        if b is True: return a
        key = (a, b) if a < b else (b, a)
        if key not in self.gate:
            z = self.new(); self.gate[key] = z
            self.clauses += [[-z, a], [-z, b], [z, -a, -b]]
        return self.gate[key]
    def exactly(self, lits, bound):
        const = sum(1 for l in lits if l is True)
        lits = [l for l in lits if l is not True and l is not False]
        bound -= const
        if bound < 0 or bound > len(lits): self.clauses.append([]); return
        if bound == 0: self.clauses += [[-l] for l in lits]; return
        if bound == len(lits): self.clauses += [[l] for l in lits]; return
        enc = CardEnc.equals(lits=lits, bound=bound, top_id=self.nv, encoding=EncType.seqcounter)
        self.nv = max(self.nv, enc.nv); self.clauses += enc.clauses
    def finish(self, restrict=None):
        seen = set()
        vs = range(self.n) if restrict is None else restrict
        for x in vs:
            c0 = min(x, self.img[x], self.img[self.img[x]])
            if ('d', c0) not in seen and restrict is None:
                seen.add(('d', c0))
                self.exactly([self.lit(x, z) for z in range(self.n) if z != x], self.k)
            for y in vs:
                if y <= x: continue
                c = self.cls(x, y)
                if c in seen: continue
                seen.add(c)
                terms = [self.AND(self.lit(x, z), self.lit(y, z)) for z in (range(self.n) if restrict is None else restrict) if z != x and z != y]
                e = self.lit(x, y)
                if restrict is None:
                    if e is True: self.exactly(terms, self.lam)
                    elif e is False: self.exactly(terms, self.mu)
                    else: self.exactly(terms + [e], self.mu)
    def write(self, path):
        f = CNF(from_clauses=self.clauses); f.nv = self.nv; f.to_file(path)
    def decode(self, model):
        s = set(l for l in model if l > 0)
        adj = [[False] * self.n for _ in range(self.n)]
        for x in range(self.n):
            for y in range(self.n):
                if x != y:
                    l = self.lit(x, y); adj[x][y] = l if isinstance(l, bool) else (l in s)
        return adj

def check_srg(adj, k, lam, mu):
    n = len(adj)
    for x in range(n):
        if sum(adj[x]) != k: return False
        for y in range(x + 1, n):
            c = sum(1 for z in range(n) if adj[x][z] and adj[y][z])
            if c != (lam if adj[x][y] else mu): return False
    return True

def free9():
    return Model(0, 3, 4, 1, 2)

def k3frame(case):
    m = Model(3, 32, 14, 1, 2)
    U, V, W, Fo = range(0, 4), range(4, 8), range(8, 12), range(12, 32)
    for a, b in itertools.combinations(range(3), 2): m.set(a, b, True)
    for c, grp in enumerate((U, V, W)):
        for o in range(32):
            m.set(c, m.pt(o, 0), o in grp)
    for o in range(12):
        m.set(m.pt(o, 0), m.pt(o, 1), False)
    for a in U:
        for b in U:
            if a < b:
                for s in range(3): m.set(m.pt(a, 0), m.pt(b, s), (a, b) in ((0, 1), (2, 3)) and s == 0)
        for grp in (V, W):
            for j, b in enumerate(grp):
                for s in range(3): m.set(m.pt(a, 0), m.pt(b, s), j == a and s == 0)
    types = [('D', a) for a in range(4)] + [('S', a, b, s) for a, b in itertools.combinations(range(4), 2) for s in range(3) if not ((a, b) in ((0, 1), (2, 3)) and s == 0)]
    assert len(types) == 20
    for idx, t in enumerate(types):
        f = 12 + idx
        nb = {(t[1], 0), (t[1], 1)} if t[0] == 'D' else {(t[1], 0), (t[2], t[3])}
        if t[0] == 'D': m.set(m.pt(f, 0), m.pt(f, 1), False)
        for a in U:
            for s in range(3): m.set(m.pt(f, 0), m.pt(a, s), (a, s) in nb)
    b, s = ((5, 0), (5, 1), (6, 0))[case]
    m.set(m.pt(4, 0), m.pt(b, s), True)
    m.types = types
    return m

if __name__ == '__main__':
    what = sys.argv[1]
    if what == 'free9':
        from pysat.solvers import Cadical153
        m = free9(); m.finish()
        with Cadical153(bootstrap_with=m.clauses) as sv:
            ok = sv.solve(); print('free9 sat', ok)
            if ok: print('srg check', check_srg(m.decode(sv.get_model()), 4, 1, 2))
    elif what == 'k3':
        case = int(sys.argv[2]); m = k3frame(case); m.finish(); m.write(sys.argv[3])
        print('case', case, 'vars', m.nv, 'clauses', len(m.clauses), 'adjacency vars', len(m.var), 'empty clauses', sum(1 for c in m.clauses if not c))
