"""Exact order-seven certificate. Requires SymPy, no floating-point arithmetic."""
from itertools import permutations
from sympy import Matrix, ilcm

base = [(3,2),(1,-1),(2,0),(2,4),(6,2),(6,-2),(2,-4),(3,-3),
        (1,-2),(1,4),(5,0),(4,0),(5,-1),(5,-3),(3,-4)]
block = [
    (7,[(-37,27),(-36,-27),(-4,10),(-25,33),(27,13),(5,20),(6,7)]),
    (8,[(-9,-43),(31,-27),(-10,17),(-15,-12),(-25,29),(4,24),(7,9)]),
    (0,[(5,-16),(-3,5),(5,-32),(-2,15),(-46,-7),(-2,0),(3,11)])]

def row(x,y,parity):
    return [x**(d-j)*y**j for d in range(1,8) if d%2==parity for j in range(d+1)]

def null_basis():
    even = Matrix([row(x,y,0) for x,y in base])
    odd = Matrix([row(x,y,1) for x,y in base])
    assert even.det() != 0
    N = Matrix.hstack(*odd.nullspace())
    assert N.shape == (20,5) and N.rank() == 5 and odd*N == Matrix.zeros(15,5)
    return N * ilcm(*(t.q for t in N))

def certificate():
    N = null_basis()
    # Coefficients in Z[i][u, u^-1], u=exp(iy), of twice the real and
    # twice the imaginary part of each complex conditional row.
    rows = []
    for x, coeff in block:
        re, im = [dict() for _ in range(5)], [dict() for _ in range(5)]
        for y,(a,b) in enumerate(coeff,-3):
            values = Matrix([row(x,y,1)])*N
            for j,c in enumerate(values):
                c = int(c)
                for k,s in [(y,1),(-y,-1)]:
                    add(re[j],k,a*c,s*b*c)
                    add(im[j],k,b*c,-s*a*c)
        rows.append(re)
        if x: rows.append(im)
    dominate(rows)

def dominate(rows):
    n = len(rows)
    det = {}
    for p in permutations(range(n)):
        sign = (-1)**sum(p[i]>p[j] for i in range(n) for j in range(i+1,n))
        acc = {0:(sign,0)}
        for i,j in enumerate(p):
            prod = {}
            for k,(a,b) in acc.items():
                for h,(c,d) in rows[i][j].items():
                    add(prod,k+h,a*c-b*d,a*d+b*c)
            acc = prod
        for k,(a,b) in acc.items():
            add(det,k,a,b)
    assert det[0][1] == 0
    for k,(a,b) in det.items(): assert det[-k] == (a,-b)
    tail = sum(abs(a)+abs(b) for k,(a,b) in det.items() if k)
    print("constant",det[0][0],"tail bound",tail)
    assert abs(det[0][0]) > tail

def add(p,k,a,b):
    c,d=p.get(k,(0,0))
    p[k]=(c+a,d+b)

if __name__ == '__main__': certificate()
