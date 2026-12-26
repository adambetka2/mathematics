module

public import WeightedPowers.Interpolation
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Wave3.Weighted.EvenPowers

open MvPolynomial

variable {n p d : ℕ}

section

variable {ι : Type} {S : Set (ι → ℝ)} {x y : ι → ℝ}

def sums (S : Set (ι → ℝ)) : Set (ι → ℝ) :=
  {x | ∃ (m : ℕ) (u : Fin m → ι → ℝ), (∀ i, u i ∈ S) ∧ ∑ i, u i = x}

def Scalable (S : Set (ι → ℝ)) := ∀ u ∈ S, ∀ t : ℝ, 0 < t → t • u ∈ S

lemma sums_zero (S : Set (ι → ℝ)) : 0 ∈ sums S :=
  ⟨0,fun _ => 0,fun i => Fin.elim0 i,by simp⟩

lemma sums_single (hx : x ∈ S) : x ∈ sums S :=
  ⟨1,fun _ => x,fun _ => hx,by simp⟩

lemma sums_add (hx : x ∈ sums S) (hy : y ∈ sums S) : x+y ∈ sums S := by
  obtain ⟨m,u,hu,rfl⟩ := hx
  obtain ⟨l,v,hv,rfl⟩ := hy
  refine ⟨m+l,Fin.append u v,?_,?_⟩
  · intro i
    refine Fin.addCases ?_ ?_ i
    · intro j; simpa using hu j
    intro j; simpa using hv j
  rw [Fin.sum_univ_add]
  simp

lemma sums_smul (hs : Scalable S) (hx : x ∈ sums S) {t : ℝ} (ht : 0 ≤ t) :
    t • x ∈ sums S := by
  rcases ht.eq_or_lt with rfl | ht
  · rw [zero_smul]; exact sums_zero S
  obtain ⟨m,u,hu,rfl⟩ := hx
  exact ⟨m,fun i => t • u i,fun i => hs _ (hu i) _ ht,(Finset.smul_sum ..).symm⟩

lemma convex_sums (hs : Scalable S) : Convex ℝ (sums S) :=
  fun _ hx _ hy _ _ ha hb _ => sums_add (sums_smul hs hx ha) (sums_smul hs hy hb)

lemma shorten [Fintype ι] (hs : Scalable S) (h : x ∈ sums S) :
    ∃ (m : ℕ) (_ : m ≤ Fintype.card ι + 1) (u : Fin m → ι → ℝ), (∀ i, u i ∈ S) ∧ ∑ i, u i = x := by
  obtain ⟨m,u,hu,rfl⟩ := h
  by_cases hm : m = 0
  · exact ⟨m, by omega,u,hu,rfl⟩
  have hr : 0 < (m:ℝ) := by positivity
  have hh : (m:ℝ)⁻¹ • (∑ i, u i) ∈ convexHull ℝ S := by
    refine mem_convexHull_of_exists_fintype (fun _ => (m:ℝ)⁻¹) u
      (fun _ => by positivity) ?_ hu (Finset.smul_sum ..).symm
    simp [hm]
  obtain ⟨α,f,v,w,hv,ha,hw,_,he⟩ := eq_pos_convex_span_of_mem_convexHull hh
  let e := (Fintype.equivFin α).symm
  have hcard : Fintype.card α ≤ Fintype.card ι + 1 := by
    apply ha.card_le_finrank_succ.trans
    have hh := (vectorSpan ℝ (Set.range v)).finrank_le
    rw [Module.finrank_fintype_fun_eq_card] at hh
    omega
  refine ⟨_,hcard,fun j => ((m:ℝ)*w (e j)) • v (e j),
    fun j => hs _ (hv (Set.mem_range_self _)) _ (mul_pos hr (hw _)),?_⟩
  simp_rw [mul_smul]
  rw [← Finset.smul_sum, e.sum_comp (fun i => w i • v i), he, smul_inv_smul₀ hr.ne']

end

def columns (n p d : ℕ) (a b : Bool) : Set (GridValues n p d) :=
  {u | ∃ P Q : Poly n, small p d P Q ∧ SignRule a b P Q ∧ col p d P Q = u}

lemma scalable_columns (n d : ℕ) (hp : 0 < p) (a b : Bool) :
    Scalable (columns n p d a b) := by
  rintro _ ⟨P,Q,hs,hr,rfl⟩ t ht
  let r := t ^ (p:ℝ)⁻¹
  have hr₀ : 0 < r := Real.rpow_pos_of_pos ht _
  have hr₁ : r^p = t := Real.rpow_inv_natCast_pow ht.le hp.ne'
  refine ⟨r • P,Q,?_,⟨?_,hr.2⟩,by rw [col_scale,hr₁]⟩
  · exact (Nat.add_le_add_right (totalDegree_smul_le _ _) _).trans hs
  intro ha x
  rw [applyPoly,smul_eq_C_mul,map_mul,eval_C]
  exact mul_pos hr₀ (hr.1 ha _)


lemma mem_of_restricted {a b : Bool} {T : Form ℝ n}
    (hp : 0 < p) (he : Even p) (ht : BoundedForm p d T) (h : Restricted a b p T) :
    restrictGrid p d T ∈ sums (columns n p d a b) := by
  obtain ⟨m,P,Q,hh,hw⟩ := limited hp he ht h
  refine ⟨m,fun i => col p d (P i) (Q i),fun i => ⟨_,_,(hh i).1,(hh i).2,rfl⟩,?_⟩
  funext j
  rw [Finset.sum_apply]
  exact hw (lattice j.1) (lattice j.2)

lemma test_of_mem {a b : Bool} {T : Form ℝ n} (hp : 0 < p)
    (h : restrictGrid p d T ∈ sums (columns n p d a b)) : RestrictedTest a b p d T := by
  obtain ⟨m,hm,u,hu,hs⟩ := shorten (scalable_columns n d hp a b) h
  choose P Q hP hQ hc using hu
  refine ⟨m,hm,P,Q,fun i => ⟨hP i,hQ i⟩,fun j => ?_⟩
  change ∑ i, col p d (P i) (Q i) j = restrictGrid p d T j
  simp_rw [hc]
  rw [← Finset.sum_apply,hs]

theorem sign_classification : SignClassification := by
  intro n p d hp he a b T ht
  have hp₀ : 0 < p := by omega
  exact ⟨fun h => test_of_mem hp₀ (mem_of_restricted hp₀ he ht h),test_suffices hp₀ ht⟩

lemma unrestricted_test {T : Form ℝ n} (hp : 2 ≤ p) (he : Even p) (ht : BoundedForm p d T) :
    WeightedSum (polynomials ℝ n) p T ↔ FiniteTest p d T := by
  rw [polynomial_iff,sign_classification n p d hp he _ _ _ ht]
  simp [RestrictedTest,FiniteTest,SignRule]

end Wave3.Weighted.EvenPowers
end
