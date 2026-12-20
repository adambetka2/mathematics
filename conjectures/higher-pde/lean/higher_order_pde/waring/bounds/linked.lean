module

public import higher_order_pde.waring.bounds.product

@[expose] public section

/-! A connected family of decomposable tensors has rank at least
one plus the sum of the factor ranks minus one per factor. We need the
two-factor statement and the special case of repeated linear forms. -/

set_option autoImplicit false
noncomputable section

namespace HigherOrderPDE.Waring.Bounds
open Finset Module

variable {ι X : Type} {u v w : ι → X → ℝ} {s t : Finset ι}

variable [DecidableEq ι]

def Linked (w : ι → X → ℝ) (t : Finset ι) :=
  ∀ s ⊂ t, s.Nonempty → Meet w s (t \ s)

lemma Factors.linked (h : Factors u v w) (hc : Linked w t) : Linked v t :=
  fun _ hs hn => h.meet (hc _ hs hn)

lemma Factors.bound (h : Factors u v w) (hc : Linked w t) (ht : t.Nonempty)
    (hw : ∀ i ∈ t, w i ≠ 0) : rk u t + rk v t ≤ rk w t + 1 := by
  classical
  let P (s : Finset ι) := s.Nonempty ∧ rk u s + rk v s ≤ rk w s + 1
  obtain ⟨i,hi⟩ := ht
  have hh : P {i} := by
    refine ⟨singleton_nonempty _,?_⟩
    rw [rk_single w (hw i hi)]
    have h₁ := rk_card u {i}
    have h₂ := rk_card v {i}
    simp only [card_singleton] at h₁ h₂
    omega
  obtain ⟨s,hs,hm⟩ := exists_max_image (t.powerset.filter P) card
    (by exact ⟨{i},mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hi),hh⟩⟩)
  obtain ⟨ha,hb⟩ := mem_filter.mp hs
  have hst := mem_powerset.mp ha
  by_cases he : s = t
  · exact he ▸ hb.2
  obtain ⟨a,hsu,hh,hl⟩ := smallest (t \ s) (Meet w s) (hc s (Finset.ssubset_iff_subset_ne.mpr
    ⟨hst,he⟩) hb.1)
  have he' : Crossing w s a := ⟨hh,hl⟩
  have hP : P (s ∪ a) := by
    refine ⟨hb.1.mono (subset_union_left),?_⟩
    have := hb.2
    have := h.gain he'
    have := he'.gain
    omega
  have ht' : s ∪ a ⊆ t := union_subset hst (hsu.trans sdiff_subset)
  have hl' := hm _ (mem_filter.mpr ⟨mem_powerset.mpr ht',hP⟩)
  obtain ⟨j,hj⟩ := he'.nonempty
  have hn := (mem_sdiff.mp (hsu hj)).2
  have hlt : s ⊂ s ∪ a := ⟨subset_union_left,fun hr => hn (hr (mem_union_right _ hj))⟩
  exact False.elim ((card_lt_card hlt).not_ge hl')

def powers (u : ι → X → ℝ) (p : ℕ) (i : ι) (x : X) := u i x ^ p

omit [DecidableEq ι] in
lemma powers_ne (p : ℕ) {i : ι} (h : u i ≠ 0) : powers u p i ≠ 0 := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp h
  exact Function.ne_iff.mpr ⟨x,pow_ne_zero _ hx⟩

variable [Add X] [SMul ℝ X]

omit [DecidableEq ι] in
lemma slice_deriv (lin : ∀ i (x y : X) (r : ℝ), u i (x + r • y) = u i x + r * u i y)
    (s : Finset ι) (a : ι → ℝ) (p : ℕ) (x y : X) :
    HasDerivAt (fun r : ℝ => (∑ i ∈ s, a i • powers u (p+1) i) (x + r • y))
      ((↑(p+1 : ℕ) : ℝ) * (∑ i ∈ s, (a i * u i y) • powers u p i) x) 0 := by
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,powers,lin,mul_sum]
  apply HasDerivAt.fun_sum
  intro i _
  have hh := ((((hasDerivAt_id' (0:ℝ)).mul_const (u i y)).const_add (u i x)).pow
    (p+1)).const_mul (a i)
  simp only [zero_mul,add_zero,one_mul,Nat.add_sub_cancel] at hh
  convert hh using 1
  ring

omit [DecidableEq ι] in
theorem powers_factors (lin : ∀ i (x y : X) (r : ℝ), u i (x + r • y) = u i x + r * u i y)
    (p : ℕ) : Factors u (powers u p) (powers u (p+1)) := by
  refine ⟨fun i x => pow_succ' _ _,?_⟩
  intro s t a b he y
  funext x
  have hh := slice_deriv lin s a p x y
  rw [he] at hh
  exact mul_left_cancel₀ (by positivity : (↑(p+1 : ℕ) : ℝ) ≠ 0)
    (hh.unique (slice_deriv lin t b p x y))

theorem power_bound (lin : ∀ i (x y : X) (r : ℝ), u i (x + r • y) = u i x + r * u i y)
    (ht : t.Nonempty) (hu : ∀ i ∈ t, u i ≠ 0) (p : ℕ) (hp : 0 < p)
    (hc : Linked (powers u p) t) :
    p * rk u t + 1 ≤ rk (powers u p) t + p := by
  induction p with
  | zero => omega
  | succ p ih =>
    by_cases hz : p = 0
    · subst p
      simp [show powers u 1 = u by funext i x; simp [powers]]
    have hf := powers_factors lin p
    have h₁ := ih (by omega) (hf.linked hc)
    have h₂ := hf.bound hc ht fun i hi => powers_ne _ (hu i hi)
    rw [Nat.succ_mul]
    omega

end HigherOrderPDE.Waring.Bounds
