"""Gauge-invariant electric Hamiltonian on two adjacent SU(2) plaquettes.

No group sampling. A coupled-spin calculation is checked against Haar moments
in three trace coordinates. The score is not used to fit the vacuum response.
Run with uv run python -B ym/experiments/locality/faces.py from math/.
"""
import os
for key in ('OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'OMP_NUM_THREADS'):
    os.environ[key]='1'

from functools import cache
from itertools import product
from math import sqrt
from pathlib import Path
import numpy as np
from scipy import sparse
from scipy.sparse.linalg import eigsh
from scipy.linalg import eigh

# The theta graph has paths of lengths 3, 3, 1. Spins are doubled.
def triples(n):
    return [(i+k,j+k,i+j) for m in range(n+1) for i in range(m+1)
            for j in range(m-i+1) for k in (m-i-j,)]

def cas(a):
    return a*(a+2)

def moves(a,b,c):
    """Multiply by a normalized fundamental loop along paths a and c.
    First fuse the new half spin with the old total c, then recouple with a.
    Output is the coefficient in the orthonormal basis."""
    ca=cas(c)
    alpha=(ca+cas(a)-cas(b))/(2*ca) if ca else 0
    for dc in (-1,1):
        cp=c+dc
        if cp<0: continue
        plus=(a+2+alpha*(c if dc==1 else -c-2))/(2*(a+1))
        for da in (-1,1):
            ap=a+da
            if ap<0 or abs(ap-b)>cp or cp>ap+b: continue
            prob=plus if da==1 else 1-plus
            yield ap,b,cp,0.5*prob*sqrt((a+1)*(cp+1)/((ap+1)*(c+1)))

@cache
def matrices(n):
    basis=triples(n)
    index={p:i for i,p in enumerate(basis)}
    m=len(basis)
    def loop(r):
        rows=[]; cols=[]; vals=[]
        for i,p in enumerate(basis):
            for a,b,c,val in moves(*(p[k] for k in r)):
                q=(a,b,c)
                j=index.get(tuple(q[k] for k in r))  # permutations below are involutions
                if j is not None:
                    rows.append(j); cols.append(i); vals.append(val)
        out=sparse.csr_matrix((vals,(rows,cols)),(m,m))
        assert np.max(np.abs((out-out.T).data),initial=0.)<2e-15
        return out
    t=np.array([(3*cas(a)+3*cas(b)+cas(c))/4 for a,b,c in basis])
    return t,loop((0,1,2)),loop((1,0,2)),loop((0,2,1))

def check(n=5):
    import sys
    sys.path.insert(0,str(Path(__file__).resolve().parents[3]/'quantum/experiments'))
    from interactions import ritz_matrices
    t,x,y,w=matrices(n+2)
    u=np.eye(len(t))[0]
    @cache
    def vec(i,j,k):
        if i: return x@vec(i-1,j,k)
        if j: return y@vec(i,j-1,k)
        if k: return w@vec(i,j,k-1)
        return u
    h=np.array([vec(i,j,m-i-j) for m in range(n+1) for i in range(m+1) for j in range(m-i+1)]).T
    for a,b in zip((h.T@h,h.T@(t[:,None]*h),h.T@(x@h),h.T@(y@h)),ritz_matrices(n)):
        np.testing.assert_allclose(a,b,atol=2e-14)
    for a,b,c,r in [(x,y,w,.25),(x,w,y,.75),(y,w,x,.75)]:
        np.testing.assert_allclose(a@(b@h),b@(a@h),atol=1e-14)
        ct=lambda f:t[:,None]*(b@f)-b@(t[:,None]*f)
        np.testing.assert_allclose(a@ct(h)-ct(a@h),2*r*(c@h-a@(b@h)),atol=1e-14)
    print(f'Passed all Gram, electric and two plaquette matrices through degree {n}, plus three double commutators.')

# Polynomials in z = s (1-x, 1-y, 1-w). s=1 by default.
zero=(0,0,0)
unit=np.eye(3,dtype=int).tolist()
z=[{tuple(e):1.} for e in unit]
one={zero:1.}
def add(*args):
    out={}
    for c,f in args:
        for i,v in f.items(): out[i]=out.get(i,0)+c*v
    return {i:v for i,v in out.items() if v}
def mul(f,g):
    out={}
    for i,c in f.items():
        for j,d in g.items():
            a=tuple(u+v for u,v in zip(i,j))
            out[a]=out.get(a,0)+c*d
    return {i:v for i,v in out.items() if v}
def der(f,k):
    return {tuple(v-w for v,w in zip(i,unit[k])):i[k]*c for i,c in f.items() if i[k]}
def monomials(d):
    return [{(i,j,m-i-j):1.} for m in range(1,d+1)
            for i in range(m+1) for j in range(m-i+1)]
class Model:
    def __init__(self,b,n,scale=1.,squared=False):
        self.b,self.n,self.s=b,n,scale; s=scale
        t,x,y,w=matrices(n)
        self.t,self.xyz=t,(x,y,w)
        self.sub=lambda f,g:add((1,f),(-1,g))
        self.face=[add((1,one),(-1/s,a)) for a in z]
        self.V=add(*[(-b,mul(a,a) if squared else a) for a in self.face[:2]])
        self.op=sparse.diags(t)-b*((x@x+y@y) if squared else (x+y))
        self.e,self.U=eigsh(self.op,k=4,which='SA',v0=np.random.default_rng(42).standard_normal(len(t)),tol=1e-13)
        self.psi=self.U[:,0]
        self.w0=1-np.square(self.U[0,0])
        self.G={}
        for i,j in product(range(3),repeat=2):
            r=((4,1,3),(1,4,3),(3,3,6))[i][j]/4
            self.G[i,j]=add((r*s,z[i]),(r*s,z[j]),(-r*s,{} if i==j else z[3-i-j]),(-r,mul(z[i],z[j])))
        self.cache={zero:1.}
        self.contact=.5*self.avg(self.delta(self.V))
        assert self.contact>0
    def gamma(self,f,g):
        return add(*[(1,mul(self.G[i,j],mul(der(f,i),der(g,j)))) for i,j in self.G])
    def delta(self,f):
        return add(*[(1,mul(self.G[i,j],der(der(f,i),j))) for i,j in self.G],
                   *[(c,mul(add((self.s,one),(-1,z[i])),der(f,i))) for i,c in enumerate((3.,3.,4.5))])
    def gamma2(self,f,g):
        return add((.5,self.delta(self.gamma(f,g))),(-.5,self.gamma(self.delta(f),g)),
                   (-.5,self.gamma(f,self.delta(g))))
    def mon(self,p):
        u=self.psi
        for i,k in enumerate(p):
            for _ in range(k):
                u=self.s*(u-self.xyz[i]@u)
        return u
    def apply(self,f):
        return sum((c*self.mon(p) for p,c in f.items()),start=np.zeros_like(self.psi))
    def avg(self,f):
        for p in f:
            if p not in self.cache: self.cache[p]=self.psi@self.mon(p)
        return sum(c*self.cache[p] for p,c in f.items())
    def gram(self,basis):
        g=np.array([[self.avg(self.gamma2(f,h)) for h in basis] for f in basis])
        d=np.array([-self.avg(self.gamma(self.V,h)) for h in basis])
        return (g+g.T)/2,d
    def probe(self,f,basis,gd):
        g,d=gd
        gf=self.gamma(f,f)
        m=self.avg(gf)
        q=self.avg(mul(gf,gf))
        k=self.avg(self.gamma2(f,f))
        l=np.array([self.avg(add((1,self.gamma(f,self.gamma(f,h))),(-.5,self.gamma(h,gf)))) for h in basis])
        phi=self.apply(f)
        hu=self.op@phi-self.e[0]*phi
        np.testing.assert_allclose(m,phi@hu,rtol=3e-7,atol=1e-10)
        value=hu@hu/m
        chol=np.linalg.cholesky(g)
        a,c=np.linalg.solve(chol,np.column_stack((d,l))).T
        residual=self.contact-np.cumsum(a*a)
        noise=q-np.cumsum(c*c)
        approx=np.cumsum(a*c)
        assert np.min(residual)>-1e-7 and np.min(noise)>-1e-7
        slack=np.sqrt(np.maximum(residual,0)*np.maximum(noise,0))
        lo=(k-2*approx-2*slack)/m
        hi=(k-2*approx+2*slack)/m
        assert np.max(lo)<value+1e-6 and np.min(hi)>value-1e-6
        return value,residual,self.contact,lo,hi
def trials(d):
    # All polynomials symmetric under interchanging x and y. Fit both score
    # and probe tensor against the same basis of ordered second derivatives.
    out=[]
    for f in monomials(d):
        i,j,k=next(iter(f))
        if i>=j:
            out.append((k>0,i+j+k,add((.5,f),(.5,{(j,i,k):1.}))))
    return sorted(out,key=lambda item:(item[0],item[1]))
if __name__=='__main__':
    check()
    results={}
    for b in (0.25,1.,4.,9.,16.,36.,64.,100.):
        d=3
        basis=trials(d)
        # Reorder to expose a single elementary force, then all trace-only
        # trials, then add the outer loop, finally use all trials.
        nz=sum(not x[0] for x in basis)
        tab=[]
        for n in (16,22):
            model=Model(b,n)
            basis0=[x[2] for x in basis]
            gram=model.gram(basis0)
            for j,f in enumerate((z[2],add((1,z[0]),(1,z[1])),add((1,z[0]),(-1,z[1])))):
                m,res,c,l,h=model.probe(f,basis0,gram)
                row=np.array([model.e[1]-model.e[0],m,*[l[i] for i in (0,nz-1,nz,-1)],res[nz-1]/c,res[-1]/c])
                if n==16: results[b,j]=row
                else:
                    tab.append(row)
                    err=np.max(abs(results[b,j]-row))
                    print('%6.2f %2s '%(b,['w','+','-'][j])+ ' '.join('%11.7f'%x for x in row)+f'   diff {err:.1e}')
