import Stress
import MassGap.Bending.Strain

noncomputable section
set_option autoImplicit false
open Real YMMassGap.Bending
namespace YMMassGap.Joint

def shear (x : ℝ) :=
  exp (-x)*((2-4*x+x^2)-6*(1-x)+15)/_root_.YM.Stress.total (-2)

theorem formula (i : ℕ) :
    shear i = Hankel.profile (exp (-1)) (2/11) (1/11) i := by
  rw [shear,_root_.YM.Stress.characteristic,(_root_.YM.Stress.shear 0).1,Hankel.profile,
    ← Real.exp_natCast_mul,mul_neg,mul_one]
  ring

theorem finite_test (S : Spectrum) {t h : ℝ} (ht : S.cut < t) (hh : 0 ≤ h) :
    ∃ i : ℕ, i ≤ 4 ∧ 1/6000 < |Hankel.samples S t h i-shear i| := by
  obtain ⟨i,hi,he⟩ := Hankel.shear_error (Hankel.allowed S ht hh) (2/11)
  exact ⟨i,hi,by rwa [formula]⟩

theorem all_ratios (r : ℝ) {y : ℝ} (hy : 0 < y) :
    ¬ Hankel.Allowed (fun j => Strain.characteristic 1 r (j*y)) :=
  fun h => one_ne_zero ((Strain.shape (Or.inl one_ne_zero) hy).mp h)

end YMMassGap.Joint

#print axioms YMMassGap.Joint.formula
#print axioms YMMassGap.Joint.finite_test
#print axioms YMMassGap.Joint.all_ratios
