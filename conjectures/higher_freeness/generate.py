"""Generate Lean polynomial matrix data from exact Fourier arrays."""
from pathlib import Path
import curves
import order7
from itertools import chain

def emit(name,rows,offset):
    n=len(rows)
    with Path(name+'.lean').open('w') as f:
        print('''module
public import wave3.higher_freeness.certifier

@[expose] public section
namespace Wave3.HigherFreeness
open Certifier
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000''',file=f)
        print(f'\n/-- Each row multiplied by the unit-circle phase u^{offset}. -/',file=f)
        print(f'def {name} : Table {n} := fun i j => match i.val, j.val with',file=f)
        for i,row in enumerate(rows):
            for j,p in enumerate(row):
                assert min(p)>=-offset and max(p)<=offset
                coeff=[p.get(t,(0,0)) for t in range(-offset,offset+1)]
                print(f'  | {i}, {j} => {coeff}',file=f)
        print('  | _, _ => []',file=f)
        print(f'''
theorem {name}_nonsingular (u : ℂ) (hu : ‖u‖ = 1) :
    (matrix u {name}).det ≠ 0 := by
  apply certify u {name} {n*offset} _ hu
  decide +kernel
end Wave3.HigherFreeness''',file=f)
if __name__ == '__main__':
    curves.dominate=lambda rows:emit('curve'+str(len(rows)),rows,len(rows)+3)
    curves.check()
    order7.dominate=lambda rows:emit('seven',rows,3)
    order7.certificate()
