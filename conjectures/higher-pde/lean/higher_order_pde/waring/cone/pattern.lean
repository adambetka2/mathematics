module

public import higher_order_pde.waring.cone.binary

@[expose] public section

/-! Along the zero tensor pick a point where the support of the
vertical derivative and all proportionality classes are locally constant. -/

set_option autoImplicit false
noncomputable section

namespace HigherOrderPDE.Waring.Cone
open Finset Filter Topology
open scoped ContDiff
open Gromov.Targets
open HigherOrderPDE.Waring.Exact.Lower

variable {n p q : ℕ}

theorem stable_pattern {ι : Type} [Fintype ι] (g : ℝ → ι → ℝ) (hg : Continuous g) :
    ∃ x, ∀ᶠ y in 𝓝 x, ∀ i, g x i = 0 ↔ g y i = 0 := by
  classical
  let S (x : ℝ) := univ.filter fun i => g x i ≠ 0
  let P (k : ℕ) := ∃ x, (S x).card = k
  have hb (x : ℝ) : (S x).card ≤ Fintype.card ι := card_le_univ _
  obtain ⟨x,hx⟩ := Nat.findGreatest_spec (P := P) (hb 0) ⟨0,rfl⟩
  have hmax (y : ℝ) : (S y).card ≤ (S x).card := by
    rw [hx]
    by_contra! h
    exact Nat.findGreatest_is_greatest h (hb y) ⟨y,rfl⟩
  have hev : ∀ᶠ y in 𝓝 x, ∀ i, g x i ≠ 0 → g y i ≠ 0 := by
    rw [eventually_all]
    intro i
    by_cases h : g x i = 0
    · simp [h]
    have hc : ContinuousAt (fun y => g y i) x := (continuous_apply i).continuousAt.comp
      hg.continuousAt
    exact (hc.eventually_ne h).mono (fun y hy _ => hy)
  refine ⟨x,?_⟩
  filter_upwards [hev] with y hy
  intro i
  have hs : S x ⊆ S y := fun j hj => mem_filter.mpr
    ⟨mem_univ _,hy _ (mem_filter.mp hj).2⟩
  have he := eq_of_subset_of_card_le hs (hmax y)
  have he' : i ∉ S x ↔ i ∉ S y := by rw [he]
  simpa [S] using he'

variable {A B : ℝ → R q} {x : ℝ}

def Fixed (A B : ℝ → R q) (x : ℝ) :=
  ∀ᶠ y in 𝓝 x, (∀ i, B x i = 0 ↔ B y i = 0) ∧
    ∀ i j, det (A x) (B x) i j = 0 ↔ det (A y) (B y) i j = 0

lemma fixed_at (ha : Continuous A) (hb : Continuous B) : ∃ x, Fixed A B x := by
  let g (x : ℝ) : Fin q ⊕ Fin q × Fin q → ℝ :=
    Sum.elim (B x) (fun t => det (A x) (B x) t.1 t.2)
  have hg : Continuous g := by
    apply continuous_pi
    rintro (i|⟨i,j⟩)
    · exact (continuous_apply _).comp hb
    · simp only [g,Sum.elim_inr,det]
      fun_prop
  obtain ⟨x,h⟩ := stable_pattern g hg
  exact ⟨x,h.mono fun _ hy => ⟨fun i => hy (.inl i),fun i j => hy (.inr (i,j))⟩⟩

lemma Fixed.zeros (h : Fixed A B x) (hb : DifferentiableAt ℝ B x) {i : Fin q}
    (hi : B x i = 0) : deriv B x i = 0 := by
  have hz : (fun y => B y i) =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
    h.mono (fun _ hy => (hy.1 i).mp hi)
  have hd := (ContinuousLinearMap.proj i : R q →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt x
    hb.hasDerivAt
  exact hd.unique ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hz)

lemma Fixed.sum (h : Fixed A B x) (hb : DifferentiableAt ℝ B x)
    (hp : 0 < p) (hq : q ≤ p + 1) (he : ∀ y, Null p (A y) (B y))
    {i : Fin q} (hi : B x i ≠ 0) :
    ∑ j ∈ block (A x) (B x) i, B x j ^ (p-1) * deriv B x j = 0 := by
  let K := block (A x) (B x) i
  have hz : (fun z => ∑ j ∈ K, B z j ^ p) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [h] with z h'
    have hK : K = block (A z) (B z) i := by
      ext j
      simp only [K,block,mem_filter,mem_univ,true_and,h'.2]
    rw [hK]
    exact (he z).class_sum hq (fun e => hi ((h'.1 i).mpr e))
  have hd (j : Fin q) : HasDerivAt (fun z => B z j ^ p)
      (p * (B x j ^ (p-1) * deriv B x j)) x := by
    rw [← mul_assoc]
    exact ((ContinuousLinearMap.proj j : R q →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt x
      hb.hasDerivAt).pow p
  have ht := HasDerivAt.fun_sum (u := K) (fun j _ => hd j)
  have he' := ht.unique ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hz)
  rw [← mul_sum] at he'
  exact (mul_eq_zero.mp he').resolve_left (by positivity)

end HigherOrderPDE.Waring.Cone
