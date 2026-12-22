module

public import Gromov.TheoryResult.Filtered

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Theory
open Gromov.Jets

open MvPolynomial
variable {n k q : ℕ} {S R J K V : Type} [Field K] [AddCommGroup V] [Module K V]

namespace System
variable [CharZero K] {A : System n S K V} {d : ℕ} {b : MI n}
    {w z : Row n S K} {f g : S → Poly n K} {v v' : V}

structure Order (A : System n S K V) (b : MI n) (d : ℕ) (w : Row n S K)
    (f : S → Poly n K) : Prop where
  bound : ∀ s a, ¬ a ≤ b → w (s,a) = 0
  high : ∀ s a, d < deg a + A.weight s → w (s,a) = 0
  top : ∀ s a, (f s).coeff (power a) =
      if deg a + A.weight s = d then w (s,a) else 0

def Models (A : System n S K V) (b : MI n) (d : ℕ) (v : V) (f : S → Poly n K) :=
  ∃ w, A.read w = v ∧ A.Order b d w f

lemma Order.add (h : A.Order b d w f) (j : A.Order b d z g) : A.Order b d (w+z) (f+g) := by
  refine ⟨fun s a ha => by simp [h.bound s a ha,j.bound s a ha],
    fun s a ha => by simp [h.high s a ha,j.high s a ha],fun s a => ?_⟩
  simp only [Pi.add_apply,AddMonoidAlgebra.coeff_add,h.top,j.top,add_apply]
  split <;> simp

lemma Order.smul (h : A.Order b d w f) (c : K) : A.Order b d (c • w) (c • f) := by
  refine ⟨fun s a ha => by simp [h.bound s a ha],fun s a ha => by simp [h.high s a ha],
    fun s a => ?_⟩
  simp only [Pi.smul_apply,AddMonoidAlgebra.coeff_smul,h.top,smul_apply]
  split <;> simp

lemma pred (a : MI n) (i : Fin n) (ha : a i ≠ 0) : ∃ t, a = t + unitMI i := by
  have hle : unitMI i ≤ a := by
    intro j
    by_cases hj : j = i
    · subst j; simp [unitMI]; omega
    simp [unitMI,hj]
  exact ⟨a - unitMI i,funext fun j => (Nat.sub_add_cancel (hle j)).symm⟩

lemma Order.step (h : A.Order b d w f) (i : Fin n) :
    A.Order (b+unitMI i) (d+1) (A.step i w) ((X i : Poly n K) • f) := by
  constructor
  · intro s a ha
    have hu := h.bound s a (fun e => ha (e.trans (le_self_add)))
    by_cases hz : a i = 0
    · rw [at_zero _ _ _ _ _ hz,hu,map_zero]
    obtain ⟨t,rfl⟩ := pred a i hz
    rw [at_step,hu,map_zero,zero_add]
    exact h.bound s t (fun ht => ha (add_le_add_left ht _))
  · intro s a ha
    have hu := h.high s a (by omega)
    by_cases hz : a i = 0
    · rw [at_zero _ _ _ _ _ hz,hu,map_zero]
    obtain ⟨t,rfl⟩ := pred a i hz
    rw [at_step,hu,map_zero,zero_add]
    rw [deg_step] at ha
    exact h.high s t (by omega)
  · intro s a
    by_cases hz : a i = 0
    · simp [smul_eq_mul,coeff_X_mul',hz,A.at_zero _ _ s a hz]
      intro he
      rw [h.high s a (by omega),map_zero]
    obtain ⟨t,rfl⟩ := pred a i hz
    simp only [Pi.smul_apply,smul_eq_mul,mul_comm (X i : Poly n K),power_add,power_unit,
      coeff_mul_X,h.top,at_step,deg_step]
    split_ifs with ha hb
    · rw [h.high s (t+unitMI i) (by rw [deg_step]; omega),map_zero,zero_add]
    all_goals first | omega | rfl

lemma Models.more (h : A.Models b d 0 f) (a : MI n) :
    A.Models (b+a) (d+deg a) 0 (mon K a • f) := by
  induction a using mi_induction with
  | base => simpa [deg] using h
  | step a i ih =>
    obtain ⟨w,hw,ht⟩ := ih
    rw [deg_step,mon_step,← add_assoc,← add_assoc,mul_smul]
    exact ⟨A.step i w,by rw [differentiate,hw,map_zero],ht.step i⟩

end System

end Gromov.Theory
end
