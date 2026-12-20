module

public import gromov.conormal
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

/-! The two-jet test without counting loci on a Grassmannian.
Z is the combined Hessian and first derivative. Its domain comprises
a symmetric matrix and a vector. S sends that pair to the matrix,
acting on directions. The conormal is in the dual of the space of Z's,
represented by linear maps in the opposite direction. -/

set_option autoImplicit false
noncomputable section

open LinearMap Module

namespace Gromov.Conormal

variable {k K V B D W ι : Type*} [Field K] [Field k]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [AddCommGroup B] [Module K B] [Module k B] [SMulCommClass k K B]
  [AddCommGroup D] [Module K D] [FiniteDimensional K D]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]

omit [FiniteDimensional K D] [FiniteDimensional K W] in
lemma left_null (g : D →ₗ[K] W) (h : finrank K (LinearMap.range g) < finrank K W) :
    ∃ c : Dual K W, c ≠ 0 ∧ c.comp g = 0 := by
  have hn : LinearMap.range g ≠ ⊤ := by
    intro he
    rw [he,finrank_top] at h
    exact (lt_irrefl _ h)
  obtain ⟨c,hc,he⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top
    (lt_top_iff_ne_top.mpr hn) inferInstance
  refine ⟨c,hc,?_⟩
  ext u
  have hmem : c (g u) ∈ (LinearMap.range g).map c := ⟨g u,⟨u,rfl⟩,rfl⟩
  rw [he] at hmem
  exact hmem

/-- On the stratum of fixed rank of Z, the elementary conormals have
the form u ⊗ c with u in its kernel and c in its left kernel. -/
theorem deficient (Z : D →ₗ[K] W) (T : Submodule K (W →ₗ[K] D))
    (h : ∀ u, Z u = 0 → ∀ c : Dual K W, c.comp Z = 0 → c.smulRight u ∈ T)
    (gap : finrank K (LinearMap.range Z) < finrank K W) :
    finrank K (LinearMap.ker Z) ≤ finrank K T := by
  obtain ⟨c,hc,he⟩ := left_null Z gap
  let f : LinearMap.ker Z →ₗ[K] T :=
    ((LinearMap.smulRightₗ c).domRestrict (LinearMap.ker Z)).codRestrict T
      (fun u => h _ u.property c he)
  apply LinearMap.finrank_le_finrank_of_injective (f := f)
  have hc' : ∃ y, c y ≠ 0 := by
    by_contra! hz
    exact hc (LinearMap.ext hz)
  obtain ⟨y,hy⟩ := hc'
  intro u v huv
  have hm : c y • u.val = c y • v.val :=
    LinearMap.congr_fun (congrArg Subtype.val huv) y
  exact Subtype.ext (smul_right_injective D hy hm)

def atDirection (S : D →ₗ[K] V →ₗ[k] B) (x : V) : D →ₗ[K] B where
  toFun := fun u => S u x
  map_add' := by intros; simp
  map_smul' := by intros; simp

def fails (Z : D →ₗ[K] W) (S : D →ₗ[K] V →ₗ[k] B) (x : V) : Prop :=
  ∃ u : D, u ≠ 0 ∧ Z u = 0 ∧ S u x = 0

omit [FiniteDimensional K W] [FiniteDimensional k V] in
/-- If the joint kernel is nonzero and the kernel of Z has dimension
at most n, the evaluation on that kernel has a nonzero left null vector. -/
lemma companion (Z : D →ₗ[K] W) (S : D →ₗ[K] V →ₗ[k] B)
    (hk : finrank K (LinearMap.ker Z) ≤ finrank K B)
    (x : V) (h : fails Z S x) :
    ∃ b : Dual K B, b ≠ 0 ∧ ∃ c : Dual K W, c.comp Z = b.comp (atDirection S x) := by
  let g := (atDirection S x).domRestrict (LinearMap.ker Z)
  obtain ⟨u,hu,hz,hs⟩ := h
  have hp : 0 < finrank K (LinearMap.ker g) := by
    refine (finrank_pos_iff (R := K) (M := ↥(LinearMap.ker g))).mpr ?_
    exact ⟨⟨⟨⟨u,hz⟩,hs⟩, 0, fun he => hu (congrArg (fun z : LinearMap.ker g => z.val.val) he)⟩⟩
  have hr := g.finrank_range_add_finrank_ker
  obtain ⟨b,hb,he⟩ := left_null g (by omega)
  refine ⟨b,hb,?_⟩
  have hm : b.comp (atDirection S x) ∈ LinearMap.range Z.dualMap := by
    rw [range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    intro u hu
    exact LinearMap.congr_fun he ⟨u,hu⟩
  exact hm

/-- T contains the elementary conormals to the fixed rank conditions
of Z and its augmentations by evaluation in each tested direction. -/
structure ContainsNormals (Z : D →ₗ[K] W) (S : D →ₗ[K] V →ₗ[k] B)
    (T : Submodule K (W →ₗ[K] D)) : Prop where
  plain : ∀ u, Z u = 0 → ∀ c : Dual K W, c.comp Z = 0 → c.smulRight u ∈ T
  stacked : ∀ x : V, x ≠ 0 → ∀ u, Z u = 0 → S u x = 0 →
    ∀ (b : Dual K B) (c : Dual K W), c.comp Z = b.comp (atDirection S x) → c.smulRight u ∈ T

/-- Finite rank-one matrices such as eᵢ eᵢᵀ and (eᵢ+eⱼ)(eᵢ+eⱼ)ᵀ
give these tests for the symmetric-matrix symbol. -/
structure Tests (S : D →ₗ[K] V →ₗ[k] B) (ι : Type*) where
  form : ι → Dual k V
  arg : ι → D
  vanish : ∀ i x, form i x = 0 → S (arg i) x = 0
  detect : ∀ x : V, x ≠ 0 → ∀ b : Dual K B, b ≠ 0 → ∃ i, b (S (arg i) x) ≠ 0

theorem exceptional [Finite ι] [Infinite k] [Nontrivial V]
    (Z : D →ₗ[K] W) (S : D →ₗ[K] V →ₗ[k] B) (tests : Tests S ι)
    (size : finrank K B = finrank k V)
    (gap : finrank K D < finrank K W + finrank K B)
    (full : ∀ u, Z u = 0 → S u = 0 → u = 0)
    (T : Submodule K (W →ₗ[K] D)) (ht : ContainsNormals Z S T)
    (bad : ∀ x : V, x ≠ 0 → fails Z S x) :
    finrank k V < finrank K T := by
  by_cases hk : finrank K (LinearMap.ker Z) ≤ finrank K B
  · let A (i : ι) : T →ₗ[K] V →ₗ[k] B := {
      toFun := fun t => S (t.val (Z (tests.arg i)))
      map_add' := by intros; simp
      map_smul' := by intros; simp }
    apply strict tests.form A
    intro x hx
    obtain ⟨b,hb,c,he⟩ := companion Z S hk x (bad x hx)
    obtain ⟨u,hu,hz,hs⟩ := bad x hx
    let t : T := ⟨c.smulRight u,ht.stacked x hx u hz hs b c he⟩
    have ee (i : ι) : A i t = b (S (tests.arg i) x) • S u := by
      change S (c (Z (tests.arg i)) • u) = _
      rw [map_smul]
      exact congrArg (· • S u) (LinearMap.congr_fun he (tests.arg i))
    refine ⟨t,?_,?_,?_⟩
    · obtain ⟨i,hi⟩ := tests.detect x hx b hb
      exact ⟨i, by rw [ee]; exact smul_ne_zero hi (fun e => hu (full u hz e))⟩
    · intro i hi
      rw [ee, tests.vanish i x hi, map_zero, zero_smul]
    · intro i
      rw [ee, LinearMap.smul_apply, hs, smul_zero]
  · rw [← size]
    have hr := Z.finrank_range_add_finrank_ker
    exact (lt_of_not_ge hk).trans_le (deficient Z T ht.plain (by omega))

end Gromov.Conormal
end
