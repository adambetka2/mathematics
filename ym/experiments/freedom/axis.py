"""Colour-axis meter. In a box of R^D sites of the smoothed field, w = R^2 * lowest eigenvalue of the adjoint
covariant Laplacian with free ends. w=0 exactly when the box carries a covariantly constant colour axis.
Arguments: dimension L beta thermalization separation configurations seed R1 R2 ...  Needs clang, NumPy, SciPy."""
import os,sys,subprocess,tempfile,numpy as np,scipy.sparse as sp,scipy.sparse.linalg as sla,itertools,json
D,L,beta,nt,ns,nc,seed=int(sys.argv[1]),int(sys.argv[2]),float(sys.argv[3]),*map(int,sys.argv[4:8]); Rs=list(map(int,sys.argv[8:]))
N=L**D; st=[L**i for i in range(D)]
def Ad(q):
    w,x,y,z=q.T
    return np.stack([np.stack([1-2*(y*y+z*z),2*(x*y-w*z),2*(x*z+w*y)],-1),np.stack([2*(x*y+w*z),1-2*(x*x+z*z),2*(y*z-w*x)],-1),np.stack([2*(x*z-w*y),2*(y*z+w*x),1-2*(x*x+y*y)],-1)],-2)
def meter(U,R,o):
    X=np.stack(np.unravel_index(np.arange(R**D),(R,)*D),1); s=((X+o)%L)@np.array(st); n=R**D
    H=sp.csr_matrix((3*n,3*n)); dg=np.zeros(n)
    for m in range(D):
        k=np.where(X[:,m]+1<R)[0]; Y=X[k].copy(); Y[:,m]+=1; j=np.ravel_multi_index(Y.T,(R,)*D)
        A=Ad(U[s[k],m].astype(float)); r=(3*k[:,None,None]+np.arange(3)[None,:,None]+0*A.astype(int)).ravel(); c=(3*j[:,None,None]+np.arange(3)[None,None,:]+0*A.astype(int)).ravel()
        B=sp.csr_matrix((A.ravel(),(r,c)),shape=(3*n,3*n)); H=H+B+B.T; np.add.at(dg,k,1); np.add.at(dg,j,1)
    H=sp.diags(np.repeat(dg,3))-H
    return R*R*sla.eigsh(H,k=1,which='SA',ncv=40,tol=1e-5,return_eigenvectors=False)[0]
tmp=tempfile.TemporaryDirectory(); exe=os.path.join(tmp.name,'su2')
subprocess.check_call(['clang','-O3','-ffast-math','-mcpu=native',f'-DD={D}',os.path.join(os.path.dirname(os.path.abspath(__file__)),'su2.c'),'-o',exe,'-lm'])
p=subprocess.Popen([exe,str(L),str(beta),str(nt),str(ns),str(nc),str(seed),str(len(Rs)),*map(str,Rs)],stdout=subprocess.PIPE)
res={R:[] for R in Rs}; E={R:[] for R in Rs}; P0=[]; rng=np.random.default_rng(seed)
for k in range(nc):
    for R in Rs:
        h=np.frombuffer(p.stdout.read(24)); U=np.frombuffer(p.stdout.read(16*N*D),dtype=np.float32).reshape(N,D,4)
        # quaternion 1-Re gives action density; t^2<E> with E = (1/4)F^a F^a = 4*sum_p(1-Re) in these units
        t=R*R/32; E[R].append(4*h[2]*t*t); P0.append(h[1])
        nb=min(6 if R>6 else 10,(L//R)**D); o=[np.array(v)*R for v in itertools.product(range(L//R),repeat=D)]; rng.shuffle(o)
        res[R].append(np.mean([meter(U,R,v) for v in o[:nb]]))
out=dict(D=D,L=L,beta=beta,nconf=nc,plaq=float(1-np.mean(P0)/(D*(D-1)/2)),R=Rs,w=[float(np.mean(res[R])) for R in Rs],dw=[float(np.std(res[R],ddof=1)/np.sqrt(nc)) for R in Rs],t2E=[float(np.mean(E[R])) for R in Rs],dt2E=[float(np.std(E[R],ddof=1)/np.sqrt(nc)) for R in Rs])
print(json.dumps(out),flush=True)
