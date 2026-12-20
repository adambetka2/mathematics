"""Finite matrices testing stress-filtered-odd.md. These are not Wilson samples."""
import numpy as np
from math import exp, expm1


def trial(P, mark, T, a, b, step, lag):
    power=lambda j: np.linalg.matrix_power(P,j)
    Z=np.trace(power(2*T))
    A=power(b-a)*mark
    free=power(2*T-2*step)
    law=power(2*step)*free.T/Z
    def read(j):
        return sum(np.linalg.norm(power(a+j)@C@power(T-b-j))**2/Z
                   for C in (A,A.conj().T))
    response=0.
    for C in (A,A.conj().T):
        def projection(j):
            return (power(a+j)@C@power(2*T-2*step-b-j)).T/free.T
        l=projection(0)-projection(lag)
        response += .5*np.sum(law*abs(l-l.T)**2)
    # Form the paired drop without subtracting nearly equal norms.
    eig,V=np.linalg.eigh(P)
    C=V.T@A@V
    terms=[]
    for i,x in enumerate(eig):
        for j,y in enumerate(eig[:i]):
            r=y/x
            weight=x**(2*(T-b))*y**(2*a)*(abs(C[i,j])**2+abs(C[j,i])**2)/Z
            terms.append(weight*(1-r**(2*step))*(1-r**(2*(T-a-b-step))))
    return response,read(0),read(step),sum(terms)


def check():
    rng=np.random.default_rng(2160)
    count=0
    peak=0.
    for size in (2,4,8):
        for eps in (1.,.05,.001):
            for _ in range(8):
                B=rng.uniform(.1,1,(size,size))
                P=np.eye(size)+eps*B@B.T/size
                P/=np.linalg.eigvalsh(P)[-1]
                mark=rng.normal(size=P.shape)+1j*rng.normal(size=P.shape)
                T=60
                for h in (1,3,5):
                    a,b=6,10
                    for lag in (1,5,T-a-b-h):
                        q,u,v,drop=trial(P,mark,T,a,b,h,lag)
                        assert abs(drop-(u-v))<=1e-11*u
                        assert q<=drop*(1+1e-8)
                        if u-v>1e-10*u:
                            peak=max(peak,q/drop)
                        count+=1
                rows=[trial(P,mark,T,a+j,b+j,1,5) for j in range(5)]
                assert sum(r[0] for r in rows)<=rows[0][1]-rows[-1][2]+1e-11*rows[0][1]
    print('finite inequalities',count,'largest response/drop',peak)
    print('omega    Fisher loss/beta    normalized drop   filtered fraction')
    for w in (1.,.1,.01,.001,.0001):
        r=exp(-w)
        # Standard transition has exponent -beta*(y-r*x)^2/(2*r).
        loss=r/(1+r*r)
        drop=-expm1(-2*w)
        filtered=expm1(-w)**2
        print(f'{w:6g}   {loss:15.10f}   {drop:15.10f}   {filtered:15.10g}')


if __name__=='__main__':
    check()
