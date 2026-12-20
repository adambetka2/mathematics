module

public import gromov.curved.conormal_freeze
public import gromov.selection

@[expose] public section

/-! A finite list of module elements with no common denominator surviving a specialization has a nonzero dual vector there. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal
open MvPolynomial

variable {ι : Type} {R : Type} [CommRing R] [Algebra ℚ R] {P Q : Ideal R}
    {D : ι → Derivation ℚ R R} {F G : MvPolynomial ι R}

open Matrix Module
variable {J W K : Type} [Fintype J] [AddCommGroup W] [Module R W] [Field K]
    {p : R →+* K} {v : J → W} {S : Submodule R W} {x : J → K}

def Witness (p : R →+* K) (S : Submodule R W) (v : J → W) (x : J → K) :=
  ∀ c : J → R, (∑ j, c j • v j) ∈ S → (∑ j, p (c j) * x j) = 0

omit [Algebra ℚ R] in
theorem witness (h : multipliers S v ≤ RingHom.ker p) :
    ∃ x : J → K, x ≠ 0 ∧ Witness p S v x := by
  classical
  by_contra! hh
  let T : Set (J → K) := {y | ∃ c : J → R, (∑ j, c j • v j) ∈ S ∧ ∀ j, p (c j) = y j}
  obtain ⟨B,hB,he,hind⟩ := exists_linearIndependent K T
  have hf := hind.finite
  let _ := Fintype.ofFinite B
  let A : Matrix B J K := Matrix.of fun b => b.val
  have hi : Function.Injective A.mulVec := by
    refine (injective_iff_map_eq_zero A.mulVecLin).mpr ?_
    intro z hz
    by_contra hn
    apply hh z hn
    intro c hc
    let y := fun j => p (c j)
    have hy : y ∈ Submodule.span K B := by rw [he]; exact Submodule.subset_span ⟨c,hc,fun _ => rfl⟩
    change (∑ j, y j * z j) = 0
    clear_value y
    induction hy using Submodule.span_induction with
    | mem y hy => exact congrFun hz ⟨y,hy⟩
    | zero => simp
    | add a b _ _ ha hb => simp [add_mul,Finset.sum_add_distrib,ha,hb]
    | smul a b _ hb => simp [mul_assoc,← Finset.mul_sum,hb]
  obtain ⟨r,hr⟩ := select_rows _ hi
  choose c hc hce using fun j => show ∃ c : J → R, (∑ t, c t • v t) ∈ S ∧ ∀ t, p (c t) = (r j).val t
    from hB (r j).property
  let M := Matrix.of c
  have hd : Clears S v (M.det*1) := clear_adjugate M v S 1 (by intro j; rw [one_smul]; exact hc j)
  rw [mul_one] at hd
  have hz : p M.det = 0 := h hd
  rw [RingHom.map_det,show p.mapMatrix M = A.submatrix r id from by ext i j; exact hce i j] at hz
  exact hr hz

def Rep (p : R →+* K) (v : J → W) (x : J → K) (w : W) (z : K) :=
  ∃ c : J → R, (∑ j, c j • v j) = w ∧ (∑ j, p (c j) * x j) = z

variable {w w' : W} {z z' : K}

omit [Algebra ℚ R] in
lemma Rep.base (j : J) : Rep p v x (v j) (x j) := by
  classical
  exact ⟨Pi.single j 1,by simp [Pi.single_apply,ite_smul],by simp [Pi.single_apply,apply_ite p,ite_mul]⟩

omit [Algebra ℚ R] in
lemma Rep.add (h : Rep p v x w z) (g : Rep p v x w' z') :
    Rep p v x (w+w') (z+z') := by
  obtain ⟨c,rfl,rfl⟩ := h
  obtain ⟨d,rfl,rfl⟩ := g
  exact ⟨c+d,by simp [add_smul,Finset.sum_add_distrib],by simp [add_mul,Finset.sum_add_distrib]⟩

omit [Algebra ℚ R] in
lemma Rep.smul (a : R) (h : Rep p v x w z) : Rep p v x (a • w) (p a * z) := by
  obtain ⟨c,rfl,rfl⟩ := h
  exact ⟨a • c,by simp [mul_smul,Finset.smul_sum],by simp [mul_assoc,Finset.mul_sum]⟩

omit [Algebra ℚ R] in
lemma Rep.sum {σ : Type} [Fintype σ] {f : σ → W} {g : σ → K}
    (h : ∀ i, Rep p v x (f i) (g i)) : Rep p v x (∑ i, f i) (∑ i, g i) := by
  choose c hc hd using h
  refine ⟨∑ i, c i,?_,?_⟩
  · simp only [Finset.sum_apply,Finset.sum_smul]
    rw [Finset.sum_comm]
    simp_rw [hc]
  · simp only [Finset.sum_apply,map_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [hd]

omit [Algebra ℚ R] in
lemma Rep.eq (h : Rep p v x w z) (g : Rep p v x w z') (hw : Witness p S v x) : z = z' := by
  obtain ⟨c,hc,rfl⟩ := h
  obtain ⟨d,hd,rfl⟩ := g
  have he := hw (c-d) (by simp [sub_smul,Finset.sum_sub_distrib,hc,hd])
  simpa [sub_mul,Finset.sum_sub_distrib,sub_eq_zero] using he

omit [Algebra ℚ R] in
lemma Rep.zero (h : Rep p v x w z) (hw : Witness p S v x) (hm : w ∈ S) : z = 0 := by
  obtain ⟨c,rfl,rfl⟩ := h
  exact hw _ hm

end Gromov.Curved.Conormal
end
