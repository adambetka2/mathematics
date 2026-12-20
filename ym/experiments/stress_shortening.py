"""Finite bridge identities and tail tests for stress-shortening.md."""
from itertools import combinations
from math import ceil, comb
import numpy as np
from numpy.linalg import matrix_power as power, norm


def audit(P, T, s, r, mark):
    m,u=T+s,2*s
    kernel=power(P,m)
    short=power(P,m-u)
    Z=np.trace(power(P,2*T))
    A=power(P,T-r)*mark
    B=A@power(P,r)
    N=norm(B)**2/Z
    moved=B@power(P,s)
    # Joint weight at the near, original far and extended far pins
    weights=power(P,T)[:,:,None]*power(P,s)[None,:,:]*short[:,None,:]/Z
    F=B/power(P,T)
    G=moved/kernel
    assert abs(weights.sum()-1)<1e-10
    residual=np.sum(weights*abs(F[:,:,None]-G[:,None,:])**2)
    assert abs(N-residual-np.sum(abs(moved)**2*short/kernel)/Z)<1e-10*N
    k=8
    b=m//k
    assert b>=4*u
    sizes=[b+(i<m%k) for i in range(k)]
    L=np.max(abs(mark))
    for delta in (.06,.3,.75):
        j=ceil(k*delta/4)
        bad=short<(1-delta)*kernel
        parts=[power(P,n) for n in sizes]
        restricted=[a*(power(P,n-u)<(1-delta/2)*a) for n,a in zip(sizes,parts)]
        joint=sum(np.linalg.multi_dot([restricted[i] if i in S else a
                                       for i,a in enumerate(parts)])
                  for S in combinations(range(k),j))
        assert np.all((delta/4)*bad*kernel<=joint+1e-15)
        J=4/delta*comb(k,j)*(8*u*np.sqrt(np.trace(power(P,b)))/(delta*b))**j
        assert norm(kernel*bad)<=J+1e-13
        assert residual/N<=delta+(s/r)*np.log(L**2*np.trace(power(P,2*T-2*r))/(N*Z))+L**2*J**2/(N*Z)+1e-11
    v=3*u
    p=5
    coeff=[np.prod([(-u/v-h)/(i-h) for h in range(p) if h!=i]) for i in range(p)]
    approximation=sum(c*power(P,m+i*v) for i,c in enumerate(coeff))
    lam=np.linalg.eigvalsh(P)
    err=lam**(m-u)-sum(c*lam**(m+i*v) for i,c in enumerate(coeff))
    assert abs(norm(approximation-short)-norm(err))<1e-11
    return residual/N, np.min(short/kernel), norm(approximation-short)


if __name__=='__main__':
    rng=np.random.default_rng(2160)
    results=[]
    for n in (4,10,24):
        for rate in (.2,.01,.0001,1e-6):
            # Path Laplacian with a tiny positive complete-graph component.
            grad=np.diff(np.eye(n),axis=0)
            P=np.eye(n)-rate*grad.T@grad
            P=(1-1e-19)*P+1e-19/n
            for s in (1,3):
                mark=rng.normal(size=(n,n))+1j*rng.normal(size=(n,n))
                results.append(audit(P,240,s,110,mark))
    print(len(results),'bridges; 3 thresholds per bridge')
    print('max relative loss, min ratio, max interpolation error')
    print(max(r[0] for r in results),min(r[1] for r in results),max(r[2] for r in results))
