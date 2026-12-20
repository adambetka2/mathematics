module

public import gromov.curved.dilation.action

@[expose] public section

/-! The coordinate change preserves every polynomial multiplier for the full, untruncated adjoint. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Dilation

open Gromov.Jets Ambient Ambient.Graded MvPolynomial
variable {n q : ℕ} {K : Type} [Field K] [CharZero K]
    {p : Pol n q →+* K} {P : Ideal (Pol n q)}
    {c : ℝ} (z : Fin q → ℝ)

def liftRow (c : ℝ) : Row n q →+ Row n q :=
  Finsupp.mapRange.addMonoidHom (act z c).toAddMonoidHom

lemma single (s : Universal.Slot n) (x : Pol n q) :
    liftRow z c (Finsupp.single s x) = Finsupp.single s (act z c x) :=
  by simp [liftRow]

lemma scalar (f : Pol n q) (w : Row n q) :
    liftRow z c (f • w) = act z c f • liftRow z c w := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => rw [smul_add,map_add,hu,hv,map_add,smul_add]
  | single s x => rw [Finsupp.smul_single,single,single,Finsupp.smul_single,
      smul_eq_mul,smul_eq_mul,map_mul]

lemma step (hc : c ≠ 0) (i : Fin n) (w : Row n q) :
    liftRow z c (next q i w) = next q i (liftRow z c w) := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp only [map_add,hu,hv]
  | single s x => rw [next_single,map_add,single,single,single,next_single,chain z hc]

lemma fixed (s : SymSlot n) :
    liftRow z c (valueRow q s) = valueRow q s := by rw [valueRow,single,map_one]

lemma row_scale (hc : c ≠ 0) (l : Fin q) : liftRow z c (row (n := n) l) =
    (C c⁻¹ : Pol n q) • row l := by
  simp only [row,Stack.zeroth,map_add,map_sum,scalar,step z hc,fixed,on_U,on_H z hc,
    smul_add,Finset.smul_sum,mul_smul]

lemma carries_word (hc : c ≠ 0) (w : Row n q)
    (hw : liftRow z c w ∈ equations row) (l : List (Fin n)) :
    liftRow z c (wordD q l w) ∈ equations row := by
  induction l generalizing w with
  | nil => exact hw
  | cons i l ih =>
    apply ih (next q i w)
    rw [step z hc]
    exact equations_closed _ _ _ hw

lemma carries (hc : c ≠ 0) (w : Row n q) (hw : w ∈ equations row) :
    liftRow z c w ∈ equations row := by
  unfold equations at hw
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨r,l,rfl⟩ := hw
    apply carries_word z hc
    rw [row_scale z hc]
    exact Submodule.smul_mem _ _ (word_mem row r [])
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add u v _ _ hu hv => rw [map_add]; exact Submodule.add_mem _ hu hv
  | smul a u _ hu => rw [scalar]; exact Submodule.smul_mem _ _ hu

theorem preserves (hc : c ≠ 0) {f : Pol n q} (hf : f ∈ I n q) : act z c f ∈ I n q := by
  intro s
  have hh := carries z hc (f • valueRow q s) (hf s)
  rwa [scalar,fixed] at hh

end Gromov.Curved.Conormal.Dilation
end
