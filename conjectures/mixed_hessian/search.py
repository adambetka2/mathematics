"""Exact integer certificate for the leading mixed Hessian determinant on T³ × T³."""
from itertools import permutations
from sympy import Matrix, ilcm

p = [[[0, -2, 1], [-2, 0, 2]], [[2, 2, 2], [0, -1, 2]], [[2, 2, 1], [-2, 0, 0]], [[2, -1, -1], [-2, 2, 1]]]
H = [[0, 1], [1, -1], [1, 0], [1, 1]]
q = [[-617, 750, -167, 35, -3363, -2541, 388, -414, 663, -1106, 0, 1, -151, 121, -54, -14], [-11, 14, -3, 4, -42, -117, 13, 14, 182, -3363, 0, 0, -21, 2, 0, -3], [-1692, 3363, 794, 708, -516, 2223, -56, -65, 1672, 1027, 514, -892, 78, -334, -177, -162], [-409, -395, 13, 18, -1663, 1377, -98, -60, 632, -3363, 0, -1, 293, -347, -251, -70], [9, -5, 97, -90, 3363, -42, 6, -11, 0, 0, 0, 0, 0, 0, 0, 0]]

def outer(x,y):
    return [int(a)*int(b) for a in x for b in y]

def shape():
    A = Matrix([outer(x,y) for x,y in p])
    assert A.rank()==4
    N = Matrix.hstack(*A.nullspace())
    N *= ilcm(*(t.q for t in N))
    assert A*N==Matrix.zeros(4,5) and N.rank()==5
    rows=[]
    for i,c in enumerate(q):
        row=[{} for _ in range(5)]
        for k,(a,b) in enumerate(H):
            h=[a,b,0]
            m=4*k if i<4 else 2*k
            u,v=c[m:m+2]
            U=Matrix([outer(h,h)])*N
            V=Matrix.zeros(1,5)
            if i<4:
                x,y=p[i]
                V=(Matrix([outer(x,h)])+Matrix([outer(h,y)]))*N
                r,s=c[m+2:m+4]
            else:r=s=0
            for j in range(5):
                re=int(u*U[j]+r*V[j])
                im=-int(v*U[j]+s*V[j])
                row[j][a,b]=re,im
                row[j][-a,-b]=re,-im
        rows.append(row)
    return rows

def determinant(rows):
    n=len(rows)
    det={}
    for perm in permutations(range(n)):
        sign=(-1)**sum(perm[i]>perm[j] for i in range(n) for j in range(i+1,n))
        acc={(0,0):(sign,0)}
        for i,j in enumerate(perm):
            mul={}
            for (u,v),(a,b) in acc.items():
                for (p1,p2),(c,d) in rows[i][j].items():
                    key=(u+p1,v+p2)
                    r,s=mul.get(key,(0,0))
                    mul[key]=r+a*c-b*d,s+a*d+b*c
            acc=mul
        for key,(a,b) in acc.items():
            r,s=det.get(key,(0,0))
            det[key]=r+a,s+b
    return det

def check():
    det=determinant(shape())
    for (a,b),(x,y) in det.items(): assert det[-a,-b]==(x,-y)
    constant=abs(det[0,0][0])
    tail=sum(abs(x)+abs(y) for (a,b),(x,y) in det.items() if a or b)
    print("constant",constant,"tail",tail)
    assert constant>tail

if __name__=='__main__':check()
