"""Generate checked data for k=2,3,4,5 from Fourier coefficients."""
from pathlib import Path
from sympy import Matrix, I, ilcm
from order7 import dominate

cases = {2: ([],
     [1, 2, 0],
     [[[-1, 0], [-6, -3], [8, 9], [2, 6], [1, -2]],
      [[3, -2], [-14, -4], [-5, -10], [4, 16], [-3, 1]],
      [[3, -4], [7, -8], [-2, -6], [-9, -16], [-24, 0]]]),
 3: ([(1, -1), (1, 1), (3, 2)],
     [5, 0],
     [[[4, 2], [208, 386], [1, -5], [-155, -72], [8, -8]],
      [[-36, -8], [-195, 169], [-8, 32], [-188, -152], [37, -8]]]),
 4: ([(4, -1), (4, -2), (3, -1), (2, 2), (4, 1)],
     [5, 6],
     [[[0, 1], [4, -3], [-9, 0], [1, -1], [-2, 3]], [[7, -9], [3, 16], [-3, 6], [-2, 2], [-4, 2]]]),
 5: ([(1, -1), (3, 3), (4, -2), (3, -2), (4, 1), (2, 1), (1, -2), (3, 1)],
 [5, 6],
 [[[4, -2], [-22, -30], [-10, 15], [-9, -6], [-25, 0], [9, -10], [2, -19]],
  [[2, 2], [3, -7], [2, -3], [-5, 2], [41, -12], [-6, 5], [-6, 10]]])}
def make(k,data,cert):
    base,X,amps=cases[k]
    freqs,ws=[],[]
    def pair(x,y,cs,twice):
        freqs.append((x,y))
        ws.append(list(map(tuple,cs)))
        if twice:
            freqs.append((x,y))
            ws.append([(b,-a) for a,b in cs])
    for x,y in base:
        pair(x,y,[(0,0)]*3+[(1,0)]+[(0,0)]*3,True)
    s=len(ws)
    for x,c in zip(X,amps):
        pair(x,0,c if len(c)==7 else [(0,0)]+c+[(0,0)],x!=0)
    n=len(ws)
    r=n-s
    ords=[(d-j,j) for d in range(1,k+1) for j in range(d+1)]
    assert len(ords)==n
    print(f'\ndef data{k} : Data {n} where',file=data)
    for name,l in [('ord',ords),('freq',freqs),('amp',ws)]:
        print(f'  {name} := fun i '+('j ' if name=='amp' else '')+'=> match i.val with',file=data)
        for j,v in enumerate(l):
            expr=str(v)+('[j.val]?.getD (0,0)' if name=='amp' else '')
            print(f'    | {j} => {expr}',file=data)
        print('    | _ => (0,0)',file=data)
    def val(i,j,l):
        x,y=freqs[i]
        p,q=ords[j]
        a,b=ws[i][l]
        return (a+I*b)*I**(p+q)*x**p*(y+l-3)**q
    def coeff(i,j,l):
        return (val(i,j,l)+val(i,j,6-l).conjugate()).expand()
    A=Matrix(s,n,lambda i,j:coeff(i,j,3))
    assert A.rank()==s
    cols=list(A.rref()[1])
    free=[j for j in range(n) if j not in cols]
    B=A.col_join(Matrix.eye(n)[free,:])
    L=B.inv()
    d=ilcm(*(v.q for v in L))
    W=d*L
    assert A*W==d*Matrix.eye(n)[:s,:]
    rows=[[{} for _ in range(r)] for _ in range(r)]
    for l in range(7):
        C=Matrix(r,n,lambda i,j:coeff(s+i,j,l))*W[:,s:]
        for i in range(r):
            for j in range(r):
                rows[i][j][l-3]=tuple(map(int,C[i,j].as_real_imag()))
    print('order',k)
    dominate(rows)
    print(f'\ndef W{k} (i j : Fin {n}) : ℤ := match i.val with',file=cert)
    for i,v in enumerate(W.tolist()):
        print(f'  | {i} => {v}[j.val]?.getD 0',file=cert)
    print('  | _ => 0',file=cert)
    print(f'\ndef residual{k} (i j : Fin {r}) : P := match i.val,j.val with',file=cert)
    for i,row in enumerate(rows):
        for j,v in enumerate(row):
            print(f'  | {i},{j} => {list(v.values())}',file=cert)
    print('  | _,_ => []',file=cert)
    print(f'''
theorem det{k} (u : ℂ) (hu : ‖u‖ = 1) : (matrix u (raw data{k})).det ≠ 0 := by
  apply via_blocks (s := {s}) (r := {r}) data{k} W{k} residual{k} {d} (by decide)
  · decide +kernel
  · decide +kernel
  · apply certify u residual{k} {3*r} _ hu
    decide +kernel
  · exact hu''',file=cert)

if __name__ == '__main__':
    with open('low_data.lean','w') as data,open('low_cert.lean','w') as cert:
        for f,imp in [(data,'low_defs'),(cert,'low_blocks')]:
            print(f'''module
public import wave3.higher_freeness.{imp}
@[expose] public section
namespace Wave3.HigherFreeness.Low
open Certifier
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000''',file=f)
        for k in cases:make(k,data,cert)
        for f in [data,cert]:print('end Wave3.HigherFreeness.Low',file=f)
