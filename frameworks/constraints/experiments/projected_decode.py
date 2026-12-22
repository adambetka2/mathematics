from pathlib import Path
import argparse
import sympy as sp

from projected_channels import model, t, weights, center
from projected_profile import check

out = Path(__file__).resolve().parents[3] / 'frameworks/constraints/lean/Gromov/Physics/Projected/Channels.lean'


def constant_inverse(A):
    d = max(sp.degree(q,t) for q in A)
    T = sp.Matrix.vstack(*(A.applyfunc(lambda p:p.expand().coeff(t,i)).T
                           for i in range(d+1)))
    Id = sp.Matrix.vstack(sp.eye(A.cols),sp.zeros(A.cols*d,A.cols))
    order = sorted(range(T.cols), key=lambda k: (sum(p != 0 for p in T[:,k]), k))
    R, piv = T[:,order].row_join(Id).rref()
    check(all(q < len(order) for q in piv), "no constant left inverse")
    inv = sp.zeros(A.cols,A.rows)
    for i,k in enumerate(piv):
        inv[:,order[k]] = R[i,-A.cols:].T
    used = sorted(i for i in range(A.rows) if not inv[:,i].is_zero_matrix)
    check((inv*A-sp.eye(A.cols)).applyfunc(sp.expand).is_zero_matrix, "constant decoder")
    return used, inv[:,used]


def show(p):
    return str(p).replace("**","^")


def lin(A):
    var = sp.symbols(f'w0:{A.cols}')
    fs = A*sp.Matrix(var)
    res = []
    for p in fs:
        expr = show(p)
        for i in reversed(range(A.cols)):
            expr = expr.replace(f'w{i}',f'w {i}')
        res.append(expr)
    return '  ![' + ',\n    '.join(res) + ']'


def content():
    u, _, _, U, V = model()
    first = [0,1,2,3,4,9,10,11,13,14]
    U = U[first,:]
    D = sp.diag(*weights)
    Ubar = (U*D.inv()).applyfunc(sp.cancel)
    W = (Ubar.inv(method="DM")*(7*t*t+6)).applyfunc(sp.cancel)
    check(all(q.is_polynomial(t) for q in W), "third-order polynomial")
    check((W*U-(7*t*t+6)*D).applyfunc(sp.expand).is_zero_matrix, "third-order inverse")
    second, Z = constant_inverse(V)
    V = V[second,:]
    C = sp.Matrix(center(u)).jacobian(u)
    Wsize = f"(Fin {len(second)} → ℝ)"
    return f"""module

public import Gromov.Physics.Projected.Vacuum

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace Gromov.Physics.Projected.Channels
open Gromov.Physics.Einstein.SharpCost

def coordinates (t : ℝ) (w : State) : State :=
  ![sample t w 0, sample t w 5, sample t w 6, sample t w 9,
    w 0, w 4, w 5, w 6, w 1, w 9]

def centre (t : ℝ) (w : State) : State :=
{lin(C)}

theorem centre_recover (t : ℝ) (w : State) : coordinates t (centre t w) = w := by
  funext i
  fin_cases i <;> simp [coordinates, centre, sample] <;> ring

theorem coordinates_recover (t : ℝ) (w : State) : centre t (coordinates t w) = w := by
  funext i
  fin_cases i <;> simp [coordinates, centre, sample] <;> ring

def weights (t : ℝ) : State := ![1, 1, 1, 1, 1, 1, t, t, t^2, t^2]

def cubic (t : ℝ) (w : State) : State :=
{lin(U)}

def numerator (t : ℝ) (w : State) : State :=
{lin(W)}

def quartic (t : ℝ) (w : State) : {Wsize} :=
{lin(V)}

def decoder (w : {Wsize}) : State :=
{lin(Z)}

set_option maxHeartbeats 3200000 in
theorem cubic_numerator (t : ℝ) (w : State) :
    numerator t (cubic t w) = (7*t^2+6) • (weights t * w) := by
  funext i
  fin_cases i <;> simp [cubic, numerator, weights] <;> ring

theorem cubic_recovery (t : ℝ) (w : State) :
    (7*t^2+6)⁻¹ • numerator t (cubic t w) = weights t * w := by
  rw [cubic_numerator, inv_smul_smul₀ (by positivity : 7*t^2+6 ≠ 0)]

set_option maxHeartbeats 6400000 in
theorem quartic_recovery (t : ℝ) (w : State) : decoder (quartic t w) = w := by
  funext i
  fin_cases i <;> simp [quartic, decoder] <;> ring

theorem quartic_injective (t : ℝ) : Function.Injective (quartic t) := by
  intro u v h
  exact (quartic_recovery t u).symm.trans ((congrArg decoder h).trans (quartic_recovery t v))

theorem cubic_kernel (t : ℝ) (w : State) :
    cubic t w = 0 ↔ weights t * w = 0 := by
  constructor
  · intro h
    rw [← cubic_recovery t w, h]
    have hn : numerator t 0 = 0 := by funext i; fin_cases i <;> simp [numerator]
    rw [hn, smul_zero]
  · intro h
    have h₀ := congrFun h 0
    have h₁ := congrFun h 1
    have h₂ := congrFun h 2
    have h₃ := congrFun h 3
    have h₄ := congrFun h 4
    have h₅ := congrFun h 5
    have h₆ := congrFun h 6
    have h₇ := congrFun h 7
    have h₈ := congrFun h 8
    have h₉ := congrFun h 9
    simp [weights] at h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
    by_cases ht : t = 0
    · subst t
      funext i
      fin_cases i <;> simp [cubic, h₀, h₁, h₂, h₃, h₄, h₅]
    · simp [ht] at h₆ h₇ h₈ h₉
      funext i
      fin_cases i <;> simp [cubic, h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉]

end Gromov.Physics.Projected.Channels
"""


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write",action="store_true")
    args = parser.parse_args()
    result = content()
    if args.write:
        out.write_text(result)
    check(out.read_text() == result, "Channels.lean differs")
    print("All row polynomials and both decoders match Channels.lean.")
