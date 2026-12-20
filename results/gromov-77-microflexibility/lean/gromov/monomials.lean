module

public import gromov.ordinary

@[expose] public section

/-! A fixed finite family of polynomials spans all jets of the selected
orders at *every* point of the chart. The derivatives of top order are
constant, so moving away from the center only introduces triangular terms. -/

set_option autoImplicit false
noncomputable section

open Gromov.Universal

namespace Gromov.Jets.RealChart

variable {n q : ℕ} {O : Set (Space n)} {p : O}

theorem top_spike (hO : IsOpen O) (p : O) (s : Fin q) (b : MI n) :
    ∃ z : O → Jet n (Fin q) ℝ, Holonomic (calculus p) z ∧ ∃ u : ℝ, u ≠ 0 ∧
    ∀ x r a, deg b ≤ deg a → z x r a = u * spike s b r a := by
  let C := calculus p
  let E := frame hO p
  induction b using mi_induction with
  | base =>
    refine ⟨fun _ => spike s 0, ⟨fun _ _ => C.const_good _, ?_⟩, 1, one_ne_zero,
      fun _ _ _ _ => (one_mul _).symm⟩
    intro i r a x
    have he : a + unitMI i ≠ 0 := by
      intro h
      have := congrFun h i
      simp [unitMI] at this
    rw [(calculus p).d_const, Pi.zero_apply]
    simp [spike,he]
  | step b i ih =>
    obtain ⟨z,hz,u,hu,h⟩ := ih
    refine ⟨raiseTest E p i z, raised_holonomic E p i hz, ((b i + 1 : ℕ) : ℝ)*u,
      mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)) hu, ?_⟩
    intro x r a ha
    rw [deg_step] at ha
    have hne : a ≠ b := fun he => by subst a; omega
    have ea : z x r a = 0 := by rw [h x r a (by omega)]; simp [spike,hne]
    rw [raiseTest,ea,mul_zero,zero_add]
    by_cases hai : a i = 0
    · have hnot : a ≠ b + unitMI i := by
        intro he
        simp [he,unitMI] at hai
      simp [hai,spike,hnot]
    have hle : unitMI i ≤ a := by
      intro j
      by_cases hj : j = i
      · subst j
        simpa [unitMI] using Nat.one_le_iff_ne_zero.mpr hai
      · simp [unitMI,hj]
    have hstep := deg_step (a-unitMI i) i
    rw [mi_sub_cancel hle] at hstep
    rw [h _ _ _ (by omega)]
    by_cases he : a = b + unitMI i
    · subst a
      have e : b + unitMI i - unitMI i = b := by funext k; simp
      simp [e,spike,unitMI]
    · have ne : a - unitMI i ≠ b := fun he' => he (by rw [← he',mi_sub_cancel hle])
      simp [spike,ne,he]

abbrev Fields (p : O) (q : ℕ) := Fin q → Fn p

def sequenceL (hO : IsOpen O) (p : O) : List (Fin n) → Fn p →ₗ[ℝ] Fn p
  | [] => .id
  | i::l => (differentiate hO p i).toLinearMap.comp (sequenceL hO p l)

lemma sequenceL_apply (hO : IsOpen O) (f : Fn p) (l : List (Fin n)) :
    (sequenceL hO p l f).val = iterD p l f.val := by
  induction l with
  | nil => rfl
  | cons i l ih => exact congrArg (partialD p i) ih

def sample (hO : IsOpen O) (p x : O) (t : Index n q) : Fields p q →ₗ[ℝ] ℝ :=
  (LinearMap.proj x).comp ((smoothRing p).val.toLinearMap.comp
    ((sequenceL hO p (word_exists t.2).choose).comp (LinearMap.proj t.1)))

lemma sample_apply (hO : IsOpen O) (x : O) (t : Index n q) (Y : Fields p q) :
    sample hO p x t Y = lift p (Y t.1).val x t.2 :=
  congrFun (sequenceL_apply hO _ _) x

lemma sample_smooth (hO : IsOpen O) (t : Index n q) (Y : Fields p q) :
    Smooth p (fun x => sample hO p x t Y) :=
  (sequenceL hO p (word_exists t.2).choose (Y t.1)).property

theorem monomial (hO : IsOpen O) (p : O) (t : Index n q) :
    ∃ Y : Fields p q, ∀ x w, deg t.2 ≤ deg w.2 →
      sample hO p x w Y = if w = t then 1 else 0 := by
  obtain ⟨z,hz,u,hu,h⟩ := top_spike hO p t.1 t.2
  let Z : Fields p q := fun r => ⟨fun x => z x r 0,hz.regular r 0⟩
  refine ⟨u⁻¹ • Z,?_⟩
  intro x w hd
  rw [map_smul,smul_eq_mul,sample_apply]
  have hw : lift p (Z w.1).val x w.2 = z x w.1 w.2 := by
    unfold lift
    change iterD p (word_exists w.2).choose (fun y => z y w.1 0) x = _
    rw [test_word hz,show order (word_exists w.2).choose = w.2 from
      funext (word_exists w.2).choose_spec]
  rw [hw,h x _ _ hd,← mul_assoc,inv_mul_cancel₀ hu,one_mul]
  simp [spike,Prod.ext_iff]

end Gromov.Jets.RealChart
end
