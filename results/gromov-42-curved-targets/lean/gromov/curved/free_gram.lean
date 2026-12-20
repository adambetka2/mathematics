module

public import gromov.curved.manifold

@[expose] public section

/-! A common smooth inverse of the moment conditions for an independent list of vectors. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.FreeMap

variable {n q : ℕ}

open Gromov.Jets Gromov.Jets.RealChart Gromov.Universal

variable {ι : Type} [Fintype ι]

abbrev Coords (ι : Type) := ι → ℝ

def columns (ι : Type) [Fintype ι] (q : ℕ) :
    (ι → R q) →L[ℝ] Coords ι →L[ℝ] R q :=
  LinearMap.toContinuousLinearMap {
    toFun := fun Z => (Fintype.linearCombination ℝ Z).toContinuousLinearMap
    map_add' := by
      intro A B
      ext c i
      simp [Fintype.linearCombination_apply,smul_add,Finset.sum_add_distrib]
    map_smul' := by
      intro r A
      ext c i
      simp [Fintype.linearCombination_apply,Finset.sum_apply,Finset.mul_sum,mul_left_comm r] }

lemma columns_apply (Z : ι → R q) (c : Coords ι) :
    columns ι q Z c = ∑ i, c i • Z i := Fintype.linearCombination_apply _ _ _

def moments (ι : Type) [Fintype ι] (q : ℕ) :
    (ι → R q) →L[ℝ] R q →L[ℝ] Coords ι :=
  LinearMap.toContinuousLinearMap {
    toFun := fun Z => LinearMap.toContinuousLinearMap {
      toFun := fun w i => dot (Z i) w
      map_add' := by intros; ext; simp [dot,mul_add,Finset.sum_add_distrib]
      map_smul' := by
        intro r a
        ext i
        simp [dot,Finset.mul_sum,mul_left_comm r] }
    map_add' := by intros; ext; simp [dot,add_mul,Finset.sum_add_distrib]
    map_smul' := by intros; ext; simp [dot,Finset.mul_sum,mul_assoc] }

def gram (Z : ι → R q) := (moments ι q Z).comp (columns ι q Z)

def independent (Z : ι → R q) := Function.Injective (columns ι q Z)

lemma open_independent : IsOpen {Z : ι → R q | independent Z} :=
  ContinuousLinearMap.isOpen_injective.preimage (columns ι q).continuous

lemma gram_injective {Z : ι → R q} (hz : independent Z) : Function.Injective (gram Z) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro c hc
  let w := columns ι q Z c
  have he (i) : dot (Z i) w = 0 := congrFun hc i
  have ht : dot w w = 0 := by
    conv_lhs => lhs; rw [show w = ∑ i, c i • Z i from columns_apply Z c]
    simp only [dot,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun i _ => by rw [← Finset.mul_sum]; exact mul_eq_zero_of_right _ (he i)
  apply hz
  rw [map_zero]
  ext i
  exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun j (_ : j ∈ Finset.univ) => mul_self_nonneg (w j))).mp ht i (Finset.mem_univ _))

lemma equiv {Z : ι → R q} (hz : independent Z) :
    ∃ e : Coords ι ≃L[ℝ] Coords ι, ↑e = gram Z := by
  have hi : Function.Injective (gram Z).toLinearMap := gram_injective hz
  exact ⟨ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hi)),rfl⟩

def solve (Z : ι → R q) := (columns ι q Z).comp (gram Z).inverse

lemma solve_spec {Z : ι → R q} (hz : independent Z) (c : Coords ι) (i : ι) :
    dot (Z i) (solve Z c) = c i := by
  obtain ⟨e,he⟩ := equiv hz
  change gram Z ((gram Z).inverse c) i = _
  rw [← he,ContinuousLinearMap.inverse_equiv]
  exact congrFun (e.apply_symm_apply c) i

lemma solve_smooth {Z : ι → R q} (hz : independent Z) : ContDiffAt ℝ ∞ solve Z := by
  obtain ⟨e,he⟩ := equiv hz
  have hc : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (gram Z) := by
    rw [← he]
    exact contDiffAt_map_inverse _
  exact (columns ι q).contDiff.contDiffAt.clm_comp (hc.comp (f := gram) _
    ((moments ι q).contDiff.contDiffAt.clm_comp (columns ι q).contDiff.contDiffAt))

end Gromov.Curved.FreeMap
end
