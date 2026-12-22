module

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
  ![w 4,
    w 8,
    -t*w 8/3 - w 1/3 - 2*w 6/3 + w 7/3,
    -w 3/3 + w 6/3 - w 7/6,
    w 5,
    w 6,
    w 7,
    -7*t*w 4/6 + w 2/3 + w 6/3,
    -2*t*w 4/3 + t*w 9/3 - w 0/3,
    w 9]

theorem centre_recover (t : ℝ) (w : State) : coordinates t (centre t w) = w := by
  funext i
  fin_cases i <;> simp [coordinates, centre, sample] <;> ring

theorem coordinates_recover (t : ℝ) (w : State) : centre t (coordinates t w) = w := by
  funext i
  fin_cases i <;> simp [coordinates, centre, sample] <;> ring

def weights (t : ℝ) : State := ![1, 1, 1, 1, 1, 1, t, t, t^2, t^2]

def cubic (t : ℝ) (w : State) : State :=
  ![-w 0,
    -t^2*w 9/3 + t*w 0/3 + w 4*(2*t^2/3 + 4),
    8*w 4 - w 5,
    -w 2,
    2*t*w 2/3 + 2*t*w 6/3 + w 4*(-7*t^2/3 - 2),
    2*t*w 7,
    -t^2*w 8/3 - t*w 1/3 - 2*t*w 6/3 - 2*t*w 7/3 - w 4,
    -w 1,
    -2*t*w 3/3 + 2*t*w 6/3 + t*w 7/6,
    -w 3]

def numerator (t : ℝ) (w : State) : State :=
  ![w 0*(-7*t^2 - 6),
    w 7*(-7*t^2 - 6),
    w 3*(-7*t^2 - 6),
    w 9*(-7*t^2 - 6),
    -2*t*w 3 - 2*t*w 9 - 3*w 4 - w 5/4 + 3*w 8,
    -16*t*w 3 - 16*t*w 9 + w 2*(-7*t^2 - 6) - 24*w 4 - 2*w 5 + 24*w 8,
    w 5*(-7*t^2/8 - 3/4) + w 8*(21*t^2/2 + 9) + w 9*(-7*t^3 - 6*t),
    w 5*(7*t^2/2 + 3),
    6*t*w 3 + 9*w 4 + w 5*(-21*t^2/4 - 15/4) + w 6*(-21*t^2 - 18) + w 7*(7*t^3 + 6*t) + w 8*(-21*t^2 - 27) + w 9*(14*t^3 + 18*t),
    w 0*(-7*t^3 - 6*t) + w 1*(-21*t^2 - 18) + w 3*(-4*t^3 - 24*t) + w 4*(-6*t^2 - 36) + w 5*(-t^2/2 - 3) + w 8*(6*t^2 + 36) + w 9*(-4*t^3 - 24*t)]

def quartic (t : ℝ) (w : State) : (Fin 20 → ℝ) :=
  ![7*t*w 4/3 + 2*t*w 8 - 2*t*w 9/3 + 2*w 0/3 - w 1/6 - w 3/3,
    2*t*w 1/9 + 4*t*w 6/9 - 2*t*w 7/9 - 16*w 4/3 + 2*w 5 + w 8*(2*t^2/9 + 8),
    -7*t*w 4/3 - 7*t*w 8/2 + w 1/12 + 2*w 2/3 + w 3/6 - 4*w 6/3,
    t*w 1/18 + 2*t*w 3/9 - t*w 6/9 + t*w 7/18 + 2*w 4/3 + w 8*(t^2/18 - 2),
    7*t*w 4/3 + 7*t*w 8/2 + 5*w 1/12 - 2*w 2/3 + 5*w 3/6 + 4*w 6/3,
    -4*t^2*w 4/3 + 2*t^2*w 9/3 - 2*t*w 0/3,
    -2*t^2*w 9/3 + 2*t*w 0/3 + 2*t*w 2/3 + 2*t*w 6/3 - t*w 7 + w 4*(2 - t^2) - 2*w 8,
    4*t^2*w 4/3 + t^2*w 9/2 - t*w 0/2 - 2*t*w 2/3 + 4*t*w 6/3,
    20*t^2*w 4/9 - 3*t^2*w 9/2 + 3*t*w 0/2 + 2*t*w 2/9 - 16*t*w 6/9 + 2*w 5/3,
    -7*t*w 4/6 - 4*t*w 8 - 8*w 1/3 + w 2/3 - 26*w 6/3 + 4*w 7,
    -13*t*w 1/12 - 5*t*w 3/9 - 29*t*w 6/18 + 89*t*w 7/36 - 19*w 4/4 + 2*w 5 + w 8*(8 - 13*t^2/12),
    2*t*w 4/3 + 2*t*w 9/3,
    t*w 0/18 - 2*t*w 2/9 - 2*t*w 6/9 + w 4*(8*t^2/9 - 25/3) + w 5/3 + w 9*(-t^2/18 - 6),
    5*t*w 4/2 + 11*t*w 9/6 - 2*w 3/3 - 2*w 6/3 - w 7/3,
    13*t*w 1/12 - t*w 3/3 + 5*t*w 6/2 - 35*t*w 7/12 - 7*w 4/4 + w 8*(13*t^2/12 + 2),
    7*t*w 8/6 + w 1/12 - 7*w 3/6 + 2*w 6 - w 7,
    -8*t*w 4 - 4*t*w 8 + 2*w 3/3 - w 6 + w 7/2,
    7*t*w 1/4 - t*w 3/3 + 23*t*w 6/6 - 43*t*w 7/12 + w 4/4 + w 8*(7*t^2/4 + 2),
    4*t^2*w 7 + 49*t*w 4/12 + 6*t*w 9 + w 6/3,
    -55*t*w 4/4 - 14*t*w 9/3 - w 6/3 + w 7*(-6*t^2 - 2)]

def decoder (w : (Fin 20 → ℝ)) : State :=
  ![3*w 0/2 + 3*w 11/2 - 1395*w 15/928 + 9*w 16/16 - 1339*w 2/928 - 773*w 4/464 - 207*w 9/464,
    -405*w 11/476 + 207*w 13/119 + 324243*w 15/55216 + 999*w 16/952 - 108*w 18/119 - 72*w 19/119 + 376555*w 2/55216 + 204557*w 4/27608 + 32559*w 9/27608,
    474*w 11/119 - 144*w 13/119 + 316971*w 15/55216 - 369*w 16/952 - 18*w 18/119 - 12*w 19/119 + 377891*w 2/55216 + 165925*w 4/27608 + 36783*w 9/27608,
    405*w 11/952 - 207*w 13/238 - 324243*w 15/110432 - 999*w 16/1904 + 54*w 18/119 + 36*w 19/119 - 266123*w 2/110432 - 149341*w 4/55216 - 32559*w 9/55216,
    2*w 1/31 - 9*w 10/62 - 163*w 14/372 + 73*w 17/372 - 45*w 3/62 + 65*w 5/124 + 5*w 6/31 + 15*w 7/62 + 15*w 8/62,
    -7*w 1/186 + 35*w 10/93 - 4*w 14/93 + 7*w 17/31 + 113*w 3/93 + 65*w 5/62 + 10*w 6/31 + 15*w 7/31 + 15*w 8/31,
    237*w 11/119 - 72*w 13/119 - 28293*w 15/220864 + 95*w 16/3808 - 9*w 18/119 - 6*w 19/119 - 346727*w 2/662592 - 191713*w 4/331296 - 12233*w 9/110432,
    813*w 11/238 - 6*w 13/119 + 506847*w 15/110432 + 1427*w 16/1904 - 90*w 18/119 - 60*w 19/119 + 1452709*w 2/331296 + 813107*w 4/165648 + 57835*w 9/55216,
    17*w 1/93 - 151*w 10/744 - 137*w 14/496 + 73*w 17/1488 - 631*w 3/744 + 65*w 5/496 + 5*w 6/124 + 15*w 7/248 + 15*w 8/248,
    -25*w 1/279 + 25*w 10/124 - w 12/6 + 4075*w 14/6696 - 1825*w 17/6696 + 125*w 3/124 - 153*w 5/248 - 125*w 6/558 - 47*w 7/186 - 47*w 8/186]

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
