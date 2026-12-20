"""Small deterministic screens for detector_coupling.md. No Wilson continuum data."""
import numpy as np
from itertools import product
from scipy.linalg import eigh


def group():
    # Binary tetrahedral subgroup of SU(2), represented by unit quaternions.
    g = np.vstack([np.eye(4), -np.eye(4), np.array(list(product([-.5,.5],repeat=4)))])
    a,b = g[:,None,:],g[None,:,:]
    ab = np.concatenate([(a[:,:,:1]*b[:,:,:1]-(a[:,:,1:]*b[:,:,1:]).sum(-1,keepdims=True)),
        a[:,:,:1]*b[:,:,1:]+b[:,:,:1]*a[:,:,1:]+np.cross(a[:,:,1:],b[:,:,1:])],axis=-1)
    mul = (ab@g.T).argmax(-1)
    assert np.array_equal(g[mul],ab)
    inv = (mul==0).argmax(1)
    conj = mul[mul,inv[:,None]]
    return g,mul,conj


def model(beta, spatial, strength=1.):
    # Three parallel spatial edges, gauge fix edge zero. Pair of loops x and y
    # modulo simultaneous conjugation. Sum the shared rail exactly.
    g,mul,c = group()
    n = len(g)
    x,y = np.indices((n,n)).reshape(2,-1)
    rep = (n*c[:,x]+c[:,y]).min(0)
    ids,idx,cnt = np.unique(rep,return_inverse=True,return_counts=True)
    swap = idx[(n*y+x)[ids]]
    A = np.eye(len(ids))[idx]/np.sqrt(cnt)
    k = np.exp(beta*(g@g.T-1))
    raw = sum(k[0,i]*np.kron(k[:,mul[:,i]],k[:,mul[:,i]]) for i in range(n))
    free = A.T@raw@A
    assert np.max(abs(raw@A-A@free)) < 1e-10
    x,y=x[ids],y[ids]
    u,v=g[x,0],g[y,0]
    V = u+v+spatial*(g[x]*g[y]).sum(1)
    w = np.exp(.5*beta*strength*(V-V.max()))
    K = w[:,None]*free*w[None,:]
    e,Q = eigh(K)
    assert e[0] > -1e-11 and np.allclose(K[swap][:,swap],K)
    psi = abs(Q[:,-1])
    assert psi.min()>1e-12
    P = K*psi[None,:]/psi[:,None]/e[-1]
    assert np.max(abs(P.sum(1)-1))<2e-6
    # Rounding cleanup for rare rows.
    P = (P+P[swap][:,swap])/2
    P /= P.sum(1)[:,None]
    pi = (psi**2+psi[swap]**2)/2
    odd = lambda B: (B-B[swap]-B[:,swap]+B[swap][:,swap])/4
    return P,pi,swap,u-v,u,K/e[-1],odd(free)/e[-1],odd(K)/e[-1]


def w2_sym(f,w):
    # Quantile coupling between a real row and its reflection.
    order=np.argsort(f)
    z=f[order]
    c=np.cumsum(w[order])
    c[-1]=1.
    edges=np.unique(np.clip(np.r_[0,c,1-c,1],0,1))
    m=(edges[1:]+edges[:-1])/2
    q=lambda x:z[np.minimum(np.searchsorted(c,x),len(z)-1)]
    return np.diff(edges)@((q(m)+q(1-m))**2)


def screen(data,h,s):
    P,pi,R,f,u,K,free,odd=data
    H=np.linalg.matrix_power(P,h)
    Ho=(H-H[R]-H[:,R]+H[R][:,R])/4
    f=np.linalg.matrix_power(Ho,s)@f
    f=(f-f[R])/2
    f/=np.sqrt(pi@f**2)
    loss=1-pi@(H@f)**2
    # 1. Common regeneration component (stationarity + Jensen on remainder).
    reset=H.min(0).sum()
    # 2. Optimal quadratic transport on measured amplitudes only.
    ot=1-sum(w*w2_sym(f,row) for w,row in zip(pi,H))/4
    # 3. Fold by exchange, then take absolute values in the odd sector.
    folds=np.flatnonzero(np.arange(len(pi))<R)
    C=(H-H[:,R])[np.ix_(folds,folds)]
    a=np.sqrt(pi[folds])
    fold=1-np.linalg.eigvalsh(abs(C)*a[:,None]/a[None,:])[-1]**2
    # 4. Bound multiplication by spatial half-weights by one.
    freebound=1-min(1.,np.linalg.eigvalsh(free)[-1])**(2*h)
    # 5. Integrate signed level cuts of two-step edges.
    z=f*abs(f)
    cut=(pi@((H@H)*abs(z[:,None]-z[None,:])).sum(1))**2/8
    # 6. Resample inside fibers of one measured loop, discarding between-fiber variance.
    U=np.eye(len(np.unique(u)))[np.unique(u,return_inverse=True)[1]]
    fiber=1-pi@(((H*f)@U)**2/(H@U)).sum(1)
    # 7. Cancel conditional positive and negative second moments.
    mix=pi@np.minimum(H@np.maximum(f,0)**2,H@np.minimum(f,0)**2)
    # 8. One fixed time-odd current, infinite chain.
    v=data[3]
    b=pi@((v-H@H@v)*f)
    trial=b*b/(pi@(v*(v-H@H@v)))
    # 9. Detector-weighted contraction quantile, conservative finite bound.
    event=pi@(f**2*(abs(H@f)<=.9*abs(f)))
    # 10. Spectral trace bound in exchange odd sector, with amplification.
    t=np.linalg.eigvalsh(odd)
    trace=1-min(1.,sum(t**(16*h))**(1/8))
    # For 9, use the DIRECT L2 norm bound via nonnegative spectrum
    # E|f-Hf|² <= E|f|² - E|Hf|², hence loss >= .01*event.
    quant=.01*event
    out=np.array([reset,ot,fold,freebound,cut,fiber,mix,trial,quant,trace])
    assert out.min()>-2e-8 and out.max()<=loss+2e-7,(out,loss)
    return np.r_[loss,out,event]


def periodic(data,h,s,T):
    # 2T time links, prediction pinned at 0,T. Compare s with s+h.
    K=data[5]
    M=np.diag(data[3])
    o=data[7]
    e=K-o
    power=np.linalg.matrix_power
    def pair(j):
        return power(o,j)@M@power(e,T-j)+power(e,j)@M@power(o,T-j)
    F,G=pair(s),pair(s+h)
    B=(F*F).sum()
    cross=(F*G).sum()
    C=(G*G).sum()
    r=cross/B
    var=np.sum((G-r*F)**2)/B
    assert abs(var-(C/B-r*r))<1e-10
    prob=lambda q: (F**2*(abs(G)<=q*abs(F))).sum()/B
    assert max(max(r-q,0)**2*prob(q)-var for q in [.3,.5,.7,.9,.99])<1e-10
    # Far return check. Equal marks make this a periodic autocorrelation.
    assert C<=B+1e-12 and r*r<=C/B+1e-10
    def test(W):
        A=(F[W]**2).sum()
        L=(F[W]*G[W]).sum()
        assert max(0,r-L/A)**2*A/B <= var+1e-10
        return L/A,A/B
    w=test(abs(data[3])>=1)
    best=min((l,a,t) for t in [.0,.5,1.,1.5,2.]
             for l,a in [test(abs(data[3])>=t)] if a>=.05)
    return r,var,prob(.9),prob(.5),*w,*best


def control(n):
    # Gaussian first chaos with continuous energy density up to the origin.
    D=lambda m:np.exp(-m)+1e-10*(-np.expm1(-m))/m
    r=D(n+1)/D(n)
    v=max(D(n+2)/D(n)-r*r,0.)
    # F^2-biased tail of a ratio of independent standard normals.
    def tail(x):
        if x<0: return 1-tail(-x)
        return (np.arctan2(np.sqrt(v),x)-x*np.sqrt(v)/(v+x*x))/np.pi
    return r,v,tail(r-.9)-tail(r+.9)


def diffuse(s,mass,alpha,continuum=False):
    # Three spatial dimensions with a first spatial difference. Excitation
    # energy m+x+y, x=p^2 with gamma(5/2,1) law. Optional unresolved y.
    # Trial heat flow multiplies by exp(-alpha*s*x).
    moment=lambda t,z: (1+t+z)**(-2.5)/(1+t if continuum else 1)
    d=lambda t,z:moment(t,z)-np.exp(-2*mass)*moment(t+2,z)
    a=alpha*s
    actual=d(2*s,0)/moment(2*s,0)
    # Cancel the common factor exp(-2*s*mass).
    trial=d(s,a)**2/(d(0,2*a)*moment(2*s,0))
    assert 0<=trial<=actual+1e-10
    return trial,actual


def pair_trial(s,m,N):
    # Radial momenta, relative cosine. A Gaussian UV form factor squared.
    from scipy.special import roots_legendre
    x,w=roots_legendre(N)
    w=w*(1+x)
    x=(1+x)**2/2-1
    p=5*(1+x[:,None,None])
    q=5*(1+x[None,:,None])
    dot=2*p*q*x[None,None,:]
    total=p*p+q*q+dot
    rel=p*p+q*q-dot
    dmu=(p*q)**2*total*np.exp(-p*p-q*q)*w[:,None,None]*w[None,:,None]*w[None,None,:]
    E=np.hypot(m,p)+np.hypot(m,q)
    f=np.exp(-s*(E-2*m))
    d=-np.expm1(-2*E)
    B=np.sum(dmu*f*f)
    loss=np.sum(dmu*d*f*f)/B
    def trial(a,b):
        v=np.exp(-s*(a*total+b*rel))
        gain=np.sum(dmu*d*f*v)**2/(B*np.sum(dmu*d*v*v))
        assert gain<=loss+1e-10
        return gain
    return np.array([loss,trial(1,0),trial(1,1),trial(.5,1.5),trial(s/8,s/8)])


def run():
    print('beta lambda h age | actual reset OT folded free cuts fiber signs current eventLB trace | event90')
    for b in [.6,1.4,2.4,3.2]:
        data=model(b,.65)
        for h,s in [(1,0),(1,5),(3,2)]:
            print(b,.65,h,s,' '.join('%.6f'%x for x in screen(data,h,s)))
    print('periodic beta,h,s,T | r var p90 p50 fixedRatio fixedMass bestRatio bestMass threshold')
    for b in [1.4,2.4,3.2]:
        data=model(b,.65)
        for h,s,T in [(1,1,16),(1,5,16),(1,5,48),(1,10,48),(3,9,48)]:
            print(b,h,s,T,' '.join('%.8g'%x for x in periodic(data,h,s,T)))


    print('weak spatial action beta strength h age | actual reset OT folded free cuts fiber signs current eventLB trace | event90')
    for b in [2.4,4.,6.,9.,12.]:
        data=model(b,.65,.01)
        for h,s in [(1,5),(3,2),(8,4)]:
            print(b,.01,h,s,' '.join('%.7g'%x for x in screen(data,h,s)))
        print('pins h=1 s=10 T=160', *['%.7g'%x for x in periodic(data,1,10,160)])
    print('independent copies | reset traceLB detectorOT')
    data=model(9.,.65,.01)
    a,t=screen(data,1,5)[1:3]
    tr=lambda K:np.sum(np.linalg.eigvalsh(K)**16)
    for k in [1,10,100,1000,10000,100000000]:
        logtr=np.log(tr(data[7]))+(k-1)*np.log(tr(data[5]))
        print(k,a**k,1-np.exp(min(0,logtr/8)),t)
    print('late periodic pins beta=9 strength=.01 h=1 | s T r var p90 p50 fixedRatio fixedMass bestRatio bestMass threshold')
    data=model(9.,.65,.01)
    for s in [5,10,20,40,80,160,320]:
        print(s,4*s+40,*['%.9g'%x for x in periodic(data,1,s,4*s+40)])
    print('heat-smearing current | mass continuum age fixed halfwidth matched doublewidth loss')
    for mass,cont in [(.2,False),(.2,True),(0.,False)]:
        for s in [1,10,100,1000,10000]:
            v=[diffuse(s,mass,a,cont) for a in [0,.5,1,2]]
            print(mass,cont,s,*['%.7g'%x for x in [t for t,_ in v]+[v[0][1]]])
    print('relativistic pair | m s loss center only both unequal ballistic | quadrature delta')
    for m in [.25,0.]:
        for s in [1,10,100]:
            a=pair_trial(s,m,80)
            b=pair_trial(s,m,120)
            print(m,s,*['%.7g'%x for x in b],max(abs(a-b)))
    print('gapless Gaussian control n ratio residual p90')
    for n in [2,10,20,25,30,50,100,200,1000,2000]:
        print(n,*['%.9g'%x for x in control(n)])


if __name__=='__main__':
    run()
