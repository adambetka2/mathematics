module

public import higher_order_pde.waring.bounds.local_result

@[expose] public section

/-! At a point in any open solution patch discard every identically
cancelling group. The resulting smaller map is still a solution near that point. -/

set_option autoImplicit false
noncomputable section

namespace HigherOrderPDE.Waring.Bounds
open Finset Module

open Filter Topology
open scoped ContDiff
open Gromov.Targets
open HigherOrderPDE.Waring.Exact HigherOrderPDE.Waring.Exact.Lower

variable {n p q : ℕ} {H : Bundle n p → R q}

lemma stable_in {X ι : Type} [TopologicalSpace X] [Fintype ι]
    (P : X → ι → Prop) (h : ∀ x i, P x i → ∀ᶠ y in 𝓝 x, P y i)
    (U : X → Prop) (ho : ∀ x, U x → ∀ᶠ y in 𝓝 x, U y) (hu : ∃ x, U x) :
    ∃ x, (∀ᶠ y in 𝓝 x, U y ∧ ∀ i, P x i ↔ P y i) := by
  classical
  obtain ⟨x₀,h₀⟩ := hu
  let S (x : X) := univ.filter (P x)
  let A (k : ℕ) := ∃ x, U x ∧ (S x).card = k
  have hb (x : X) : (S x).card ≤ Fintype.card ι := card_le_univ _
  obtain ⟨x,hu,hx⟩ := Nat.findGreatest_spec (P := A) (hb x₀) ⟨x₀,h₀,rfl⟩
  have hmax (y : X) (hy : U y) : (S y).card ≤ (S x).card := by
    rw [hx]
    by_contra! h
    exact Nat.findGreatest_is_greatest h (hb y) ⟨y,hy,rfl⟩
  have hev : ∀ᶠ y in 𝓝 x, ∀ i, P x i → P y i := by
    rw [eventually_all]
    intro i
    by_cases hi : P x i
    · exact (h x i hi).mono fun _ hh _ => hh
    simp [hi]
  refine ⟨x,?_⟩
  filter_upwards [ho x hu,hev] with y hy hh
  refine ⟨hy,fun i => ?_⟩
  have hs : S x ⊆ S y := fun j hj => mem_filter.mpr
    ⟨mem_univ _,hh _ (mem_filter.mp hj).2⟩
  have he := eq_of_subset_of_card_le hs (hmax y hy)
  have he' : i ∈ S x ↔ i ∈ S y := by rw [he]
  simpa [S] using he'

def mask (s : Finset (Fin q)) : R q →L[ℝ] R q :=
  ContinuousLinearMap.pi fun i => if i ∈ s then ContinuousLinearMap.proj i else 0

lemma mask_apply (s : Finset (Fin q)) (x : R q) (i : Fin q) :
    mask s x i = if i ∈ s then x i else 0 := by
  by_cases hi : i ∈ s <;> simp [mask,hi]

lemma mask_diff (hH : ContDiff ℝ ∞ H) (s : Finset (Fin q)) (z v : Bundle n p) (i : Fin q) :
    fderiv ℝ (mask s ∘ H) z v i = if i ∈ s then fderiv ℝ H z v i else 0 := by
  rw [fderiv_comp _ (mask s).differentiableAt (hH.differentiable (by simp) _),
    (mask s).fderiv,ContinuousLinearMap.comp_apply,mask_apply]

lemma mask_zero (hH : ContDiff ℝ ∞ H) (s : Finset (Fin q)) (z v : Bundle n p)
    (i : Fin q) (hi : i ∉ s) : fderiv ℝ (mask s ∘ H) z v i = 0 := by
  rw [mask_diff hH,ite_eq_right hi]

def cols (H : Bundle n p → R q) (z : Bundle n p) (i : Fin q) (v : Bundle n p) :=
  fderiv ℝ H z v i

variable {z₀ : Bundle n p}

theorem reduce (h : Here H z₀) (hH : ContDiff ℝ ∞ H) (hp : 0 < p) :
    ∃ (F : Bundle n p → R q) (z : Bundle n p) (t : Finset (Fin q)),
      ContDiff ℝ ∞ F ∧ Here F z ∧ Essential (cols F z) p t ∧
        ∀ i ∉ t, ∀ v, cols F z i v = 0 := by
  let P (x : Bundle n p) (s : Finset (Fin q)) :=
    ∃ v, ∑ i ∈ s, cols H x i v ^ p ≠ 0
  have ho : ∀ x s, P x s → ∀ᶠ y in 𝓝 x, P y s := by
    rintro x s ⟨v,hv⟩
    have hd := (hH.fderiv_right (m := ∞) (by simp)).continuous
    have hh : Continuous (fun y => ∑ i ∈ s, cols H y i v ^ p) := by
      unfold cols
      fun_prop
    exact (hh.continuousAt.eventually_ne hv).mono fun _ hh => ⟨v,hh⟩
  obtain ⟨z,hz⟩ := stable_in P ho (Here H)
    (fun _ hx => eventually_eventually_nhds.mpr hx) ⟨z₀,h⟩
  let Q (t : Finset (Fin q)) := ¬ P z (univ \ t)
  have ha : Q univ := by simp [Q,P]
  obtain ⟨t,_,ht,hmin⟩ := smallest univ Q ha
  have theq (v) : ∑ i ∈ univ \ t, cols H z i v ^ p = 0 :=
    not_not.mp fun hh => ht ⟨v,hh⟩
  refine ⟨mask t ∘ H,z,t,(mask t).contDiff.comp hH,?_,?_,fun i hi v => mask_zero hH t z v i hi⟩
  · have hh : Here H z := hz.self_of_nhds.1
    unfold Here
    filter_upwards [hh,hz] with y hy hy'
    intro v
    have h₀ : ∑ i ∈ univ \ t, cols H y i v ^ p = 0 := by
      by_contra hn
      exact ht ((hy'.2 _).mpr ⟨v,hn⟩)
    have h₁ := sum_sdiff (subset_univ t) (f := fun i => cols H y i v ^ p)
    rw [h₀,zero_add] at h₁
    rw [← hy v]
    unfold powerSum
    simp only [mask_diff hH,ite_pow,zero_pow hp.ne',← sum_filter]
    simpa [cols] using h₁
  · intro a ha hn
    by_contra he
    push Not at he
    apply hmin (t \ a) (sdiff_ssubset ha hn)
    rintro ⟨v,hv⟩
    apply hv
    have hh : univ \ (t \ a) = (univ \ t) ∪ a := by
      ext i
      simp only [Finset.mem_sdiff,mem_univ,true_and,mem_union]
      tauto
    have hd : Disjoint (univ \ t) a := Finset.disjoint_left.mpr
      fun _ hi hj => (mem_sdiff.mp hi).2 (ha hj)
    rw [hh,sum_union hd,theq v,zero_add]
    refine Eq.trans ?_ (he v)
    apply sum_congr rfl
    intro i hi
    simp only [cols,mask_diff hH,ite_eq_left (ha hi)]

end HigherOrderPDE.Waring.Bounds
