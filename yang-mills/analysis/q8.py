from decimal import Decimal as D, getcontext
getcontext().prec = 72
def wilson(x):
    z=1+6*x+x*x
    return (1-2*x+x*x)/z,(1-x*x)/z
def weights(a):
    r,s=a
    return [(1+3*r+4*s)/8,(1+3*r-4*s)/8,6*(1-r)/8]
def partition(a,n):
    r,s=a
    return 1+3*r**n+s**n
def dotwork(a,b,n):
    r,s=a
    u,v=3*r**(n-1),s**(n-1)
    p,q=weights(a),weights(b)
    marginal=[w*c/partition(a,n) for w,c in zip(p,[1+u+v,1+u-v,1-u/3])]
    assert abs(sum(marginal)-1)<D('1e-50') and min(marginal)>0
    return n*sum(t*(x/y).ln() for t,x,y in zip(marginal,p,q))
def defect(a,n):
    return 2*partition(a,n).ln()-partition(a,2*n).ln()
def trial(n,lam):
    a=wilson(lam/n)
    b=tuple(z**4 for z in wilson(lam/(4*n)))
    work=2*dotwork(b,a,n)+dotwork(a,b,2*n)
    d=defect(a,n)
    step=defect(b,n)-d
    assert work>=step-D('1e-50')
    assert abs(defect(b,n)-defect(wilson(lam/(4*n)),4*n))<D('1e-50')
    return d,step,work,work-step
if __name__=='__main__':
    print("lambda   short area   defect      change       mean work    KL slack")
    for lam in [D('2'),D('0.1')]:
        for k in range(8):
            n=3*(64*2**k)**2
            print(f"{lam:5} {n:12}",*(f"{v:12.5E}" for v in trial(n,lam)))

def mul(a,b):
    s=1 if a*b>0 else -1
    a,b=abs(a),abs(b)
    if a==1 or b==1: return s*a*b
    if a==b: return -s
    return (s if (b-a)%3==1 else -s)*(9-a-b)
def inv(a): return a if abs(a)==1 else -a
def check_small():
    from itertools import product
    group=(1,-1,2,-2,3,-3,4,-4)
    x=D('0.013')
    def law(x):
        z=1+6*x+x*x
        return {g:(1 if g==1 else x*x if g==-1 else x)/z for g in group}
    def conv(u,v):
        return {g:sum(u[h]*v[mul(inv(h),g)] for h in group) for g in group}
    y=law(x/4)
    h=conv(y,y)
    q=conv(h,h)
    a=wilson(x)
    b=tuple(z**4 for z in wilson(x/4))
    assert max(abs(u-v) for u,v in zip(weights(b),[q[1],q[-1],6*q[2]]))<D('1e-60')
    for p,r,A,B in [(law(x),q,a,b),(q,law(x),b,a)]:
        w={g:(p[g]/r[g]).ln() for g in group}
        z=cost=D(0)
        for i,j,t,u in product(group,repeat=4):
            g=mul(mul(i,t),mul(inv(j),inv(t)))
            f=mul(mul(j,u),mul(inv(i),inv(u)))
            v=64*p[g]*p[f]
            z+=v
            cost+=v*(w[g]+w[f])
        assert abs(z/4096-partition(A,2))<D('1e-60')
        assert abs(cost/z-dotwork(A,B,2))<D('1e-60')
if __name__=='__main__':
    check_small()
    print('Direct Q8 convolution and 4096-configuration checks passed.')
