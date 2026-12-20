"""Generate exact moment tables and witnesses for integer left inverses."""
from order7 import base, row, block, null_basis
from sympy import Matrix
from pathlib import Path
with Path('basis.lean').open('w') as f:
    def emit(s): print(s,file=f)
    emit('''module
public import wave3.higher_freeness.seven

@[expose] public section
namespace Wave3.HigherFreeness.Seven
open Certifier''')
    for name,l,ty in [('base',base,'G'),('evenP',[(d-j,j) for d in (2,4,6) for j in range(d+1)],'ℕ × ℕ'),
                      ('oddP',[(d-j,j) for d in (1,3,5,7) for j in range(d+1)],'ℕ × ℕ')]:
        emit(f'\ndef {name} (i : Fin {len(l)}) : {ty} := match i.val with')
        for i,v in enumerate(l):emit(f'  | {i} => {v}')
        emit('  | _ => (0,0)')
    emit('''
def mon (p : ℕ × ℕ) (f : G) : ℤ := f.1^p.1 * f.2^p.2
def even (i j : Fin 15) := mon (evenP j) (base i)
def odd (i : Fin 15) (j : Fin 20) := mon (oddP j) (base i)
def select (i : Fin 5) (j : Fin 20) : ℤ := if j.val = 15+i.val then 241920 else 0
''')
    E=Matrix([row(x,y,0) for x,y in base])
    A=Matrix([row(x,y,1) for x,y in base]).col_join(Matrix.eye(20)[15:,:])
    for name,M in [('leftE',41762649600*E.inv()),('leftO',43835555635200*A.inv()[:,:15]),('N',null_basis())]:
        emit(f'def {name} (i : Fin {M.rows}) (j : Fin {M.cols}) : ℤ := match i.val with')
        for i,v in enumerate(M.tolist()):
            emit(f'  | {i} => {v}[j.val]?.getD 0')
        emit('  | _ => 0\n')
    emit('def amp (i : Fin 3) (j : Fin 7) : G := match i.val,j.val with')
    for i,(x,arr) in enumerate(block):
        for j,c in enumerate(arr):emit(f'  | {i},{j} => {c}')
    emit('  | _,_ => (0,0)\nend Wave3.HigherFreeness.Seven')
