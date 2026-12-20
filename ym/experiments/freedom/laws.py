"""Solvable checks for ym/notes/freedom.md.
Part A: spatially homogeneous SU(2) Yang-Mills on a three-sphere of radius R, gauge-invariant spin-zero states.
  Canonical 3x3 field Y (colour x space), magnetic field B = 2Y - s g cof(Y), energies in units 1/R:
  H = -Lap/2 + |B|^2/2.  s=1 keeps the commutator, s=0 deletes it.
  Invariant functions depend on the signed singular values y1>y2>|y3| with volume factor prod(yi^2-yj^2).
Part B: one flat direction with and without its zero-point price."""
import numpy as np, scipy.linalg as la, scipy.sparse as sp, scipy.sparse.linalg as sla
def grid(alpha,nr=70,na=44):
    gr,wr=np.polynomial.laguerre.laggauss(nr)             # tau = alpha rho^2
    ga,wa=np.polynomial.legendre.leggauss(na); a=(ga+1)/2; wa=wa/2
    gb,wb=np.polynomial.legendre.leggauss(na)
    T,A,B=np.meshgrid(gr,a,gb,indexing='ij'); W=wr[:,None,None]*wa[None,:,None]*wb[None,None,:]
    c=1+A*A+A*A*B*B; rho=np.sqrt(T/alpha); y1=rho/np.sqrt(c); y2=y1*A; y3=y2*B
    # dy1dy2dy3 = y1^2 A dy1 dA dB , dy1 = drho/sqrt c , drho = dT/(2 alpha rho); weight e^{-T} kept in W
    jac=y1*y1*A/np.sqrt(c)/(2*alpha*rho)*(y1**2-y2**2)*(y1**2-y3**2)*(y2**2-y3**2)
    return [v.ravel() for v in (y1,y2,y3)],(W*jac).ravel()
def basis(y,alpha,deg):
    y1,y2,y3=y; s1=y1**2+y2**2+y3**2; s2=(y1*y2)**2+(y1*y3)**2+(y2*y3)**2; s3=y1*y2*y3
    d1=[2*y1,2*y2,2*y3]; d2=[2*y1*(y2**2+y3**2),2*y2*(y1**2+y3**2),2*y3*(y1**2+y2**2)]; d3=[y2*y3,y1*y3,y1*y2]
    F=[];D=[[],[],[]]
    for n in range(deg+1):
        for c in range(n//3+1):
            for b in range((n-3*c)//4+1):
                r=n-3*c-4*b
                if r%2: continue
                a=r//2
                f=s1**a*s2**b*s3**c; F.append(f)
                for i in range(3):
                    g=0*f
                    if a: g=g+a*s1**(a-1)*s2**b*s3**c*d1[i]
                    if b: g=g+b*s1**a*s2**(b-1)*s3**c*d2[i]
                    if c: g=g+c*s1**a*s2**b*s3**(c-1)*d3[i]
                    D[i].append(g-alpha*y[i]*f)
    return np.array(F).T,[np.array(x).T for x in D],(s1,s2,s3)
class Model:
    def __init__(m,alpha=1.0,deg=30):
        y,w=grid(alpha); F,D,S=basis(y,alpha,deg); q=np.sqrt(w)[:,None]
        sc=np.sqrt((w[:,None]*F*F).sum(0)); F=F/sc; D=[d/sc for d in D]
        Q,s,Vt=la.svd(q*F,full_matrices=False); k=s>s[0]*1e-9
        T=Vt[k].T/s[k]; P=F@T; m.n=k.sum()
        m.lap=sum((lambda G:G.T@(w[:,None]*G))(d@T) for d in D)
        mat=lambda v:P.T@((w*v)[:,None]*P)
        m.s1,m.s2,m.s3=map(mat,S)
    def run(m,g,s=1,levels=3):
        V=2*m.s1-6*g*s*m.s3+.5*(g*s)**2*m.s2; Wm=(g*s)**2*m.s2-6*g*s*m.s3
        e,v=la.eigh(.5*m.lap+V); ex=lambda M,i:v[:,i]@M@v[:,i]
        out=[]
        for i in range(1,levels):
            K=ex(.5*m.lap,i)-ex(.5*m.lap,0); U=ex(V,i)-ex(V,0); W=ex(Wm,i)-ex(Wm,0)
            out.append((e[i]-e[0],K,U,W))
        return e,out
if __name__=='__main__':
    print("A. Homogeneous SU(2) Yang-Mills on a three-sphere: basis width tuned per coupling, two widths compared")
    print("     g  |   z=R*E    other width |  electric  magnetic | commutator work W | [2(K-U)-W]/z")
    cache={}
    def mod(al,deg):
        k=(round(al,3),deg)
        if k not in cache: cache[k]=Model(*k)
        return cache[k]
    for g in (.05,.1,.2,.3,1.,1.5,2.,3.,5.,8.,12.):
        best=None; r=[]
        for f in (.7,1.,1.4):
            al=max(1.,1.15*g**(2/3))*f; e,o=mod(al,36).run(g); r.append((e[0],o[0]))
        r.sort(key=lambda t:abs(2*(t[1][1]-t[1][2])-t[1][3])/t[1][0]); z,K,U,W=r[0][1]; z2=r[1][1][0]
        print(f"  {g:5.2f} | {z:10.6f}  {z2-z:9.1e}  | {K:9.5f} {U:9.5f} | {W:12.6f}      | {(2*(K-U)-W)/z:9.1e}")
    print("\nB. Flat direction, fourth-order grid, two spacings extrapolated")
    def toy(L,kind,h):
        n=int(round(2*L/h))-1; x=-L+h*np.arange(1,n+1); I=sp.identity(n)
        T=sp.diags([np.full(n,2.5),np.full(n-1,-4/3),np.full(n-1,-4/3),np.full(n-2,1/12),np.full(n-2,1/12)],[0,1,-1,2,-2])/h**2
        X=sp.diags(x); H=sp.kron(T,I)+sp.kron(I,T)
        if kind!='free': H=H+sp.kron(X@X,X@X)
        if kind=='cancel': H=sp.kron(H,sp.identity(2))+sp.kron(sp.kron(X,I),np.array([[0,1],[1,0]]))+sp.kron(sp.kron(I,X),np.array([[1,0],[0,-1]]))
        return sla.eigsh(H.tocsc(),k=1,sigma=-.05,which='LM',return_eigenvectors=False)[0]
    print("      L    no commutator (exact)   commutator   cancelled zero-point: value, grid change")
    for L in (4,6,8,10,12):
        a,b=toy(L,'cancel',.125),toy(L,'cancel',.1); r=(.125/.1)**4; c=(r*b-a)/(r-1)
        print(f"   {L:4d}   {2*(np.pi/2/L)**2:12.5f}         {toy(L,'comm',.125):10.5f}   {c:10.5f} {c-b:9.1e}",flush=True)
