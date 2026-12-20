module

public import higher_order_pde.waring.exact_result.rank

@[expose] public section

/-! Restrict a pointwise rule to a line of base points and a pure tensor
in its fiber. Affine dependence yields a two-parameter polynomial identity. -/

set_option autoImplicit false
noncomputable section

namespace HigherOrderPDE.Waring.Exact.Lower
open Finset Filter Topology
open scoped ContDiff
open Gromov.Targets

variable {n p q : ℕ}

theorem maximal_support (A : ℝ → R q) (hA : Differentiable ℝ A) :
    ∃ x, ∀ i, A x i = 0 → deriv A x i = 0 := by
  classical
  let S (x : ℝ) := univ.filter (fun i : Fin q => A x i ≠ 0)
  let P (k : ℕ) := ∃ x, (S x).card = k
  have hb (x : ℝ) : (S x).card ≤ q := by
    simpa using card_le_univ (S x)
  obtain ⟨x,hx⟩ := Nat.findGreatest_spec (P := P) (hb 0) ⟨0,rfl⟩
  have hmax (y : ℝ) : (S y).card ≤ (S x).card := by
    rw [hx]
    by_contra! h
    exact Nat.findGreatest_is_greatest h (hb y) ⟨y,rfl⟩
  have hev : ∀ᶠ y in 𝓝 x, ∀ i : Fin q, A x i ≠ 0 → A y i ≠ 0 := by
    rw [eventually_all]
    intro i
    by_cases h : A x i = 0
    · simp [h]
    have hc : ContinuousAt (fun y => A y i) x := (continuous_apply i).continuousAt.comp
      hA.continuous.continuousAt
    exact (hc.eventually_ne h).mono (fun y hy _ => hy)
  refine ⟨x,?_⟩
  intro i hi
  have hz : (fun y => A y i) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    filter_upwards [hev] with y hy
    have hs : S x ⊆ S y := fun j hj => mem_filter.mpr
      ⟨mem_univ _,hy _ (mem_filter.mp hj).2⟩
    have he := eq_of_subset_of_card_le hs (hmax y)
    by_contra hn
    have hh : i ∈ S y := mem_filter.mpr ⟨mem_univ _,hn⟩
    rw [← he] at hh
    exact (mem_filter.mp hh).2 hi
  have hd := (ContinuousLinearMap.proj i : R q →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt x
    (hA x).hasDerivAt
  exact hd.unique ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hz)

theorem normalize_line (hp : 0 < p) (A D C : R q) (hz : ∀ i, A i = 0 → D i = 0)
    (he : ∀ b t : ℝ, powerSum p (C + (t • D + b • A)) = t) :
    LineIdentity p (fun i => (A i)^p) (fun i => D i / A i) (fun i => C i / A i)
      (-(∑ i, if A i = 0 then C i ^ p else 0)) := by
  intro b t
  conv_rhs => rw [← he b t]
  unfold powerSum
  rw [← sub_eq_add_neg, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  by_cases ha : A i = 0
  · simp [ha,hz i ha,zero_pow hp.ne']
  · rw [ite_eq_right ha,sub_zero,← mul_pow]
    congr 1
    field_simp
    ring

theorem affine_line {H : Input n p → R q} (hH : ContDiff ℝ ∞ H)
    (ha : AffineInput H) (he : Induces (restrict H)) (i : Fin n) :
    ∃ A C : ℝ → R q, Differentiable ℝ A ∧
      ∀ s b t : ℝ, powerSum p (deriv C s + (t • deriv A s + b • A s)) = t := by
  let e := basisVector i
  let a := veronese p e
  let G := restrict H
  let C (r : ℝ) := G (r • e,0)
  let A (r : ℝ) := G (r • e,a) - C r
  have hG := (restrict_reg hH).differentiable (by simp)
  have hc : Differentiable ℝ C := hG.comp (by fun_prop : Differentiable ℝ
    (fun r : ℝ => (r • e,(0 : Slots n p))))
  have hd : Differentiable ℝ A :=
    (hG.comp (by fun_prop : Differentiable ℝ (fun r : ℝ => (r • e,a)))).sub hc
  refine ⟨A,C,hd,?_⟩
  intro s b t
  let v : Bundle n p := (e,b • a)
  let z : Bundle n p := (s • e,t • a)
  let g (r : ℝ) := z + (r-s) • v
  have hg : HasDerivAt g v s := by
    simpa [g] using ((((hasDerivAt_id' s).sub_const s).smul_const v).const_add z)
  have h₁ := (hG (g s)).hasFDerivAt.comp_hasDerivAt s hg
  have h₂ := (hc s).hasDerivAt.add
    (((((hasDerivAt_id' s).sub_const s).mul_const b).const_add t).smul (hd s).hasDerivAt)
  have hg' (r : ℝ) : g r = (r • e,(t + (r-s)*b) • a) := by
    apply Prod.ext
    · change s • e + (r-s) • e = _
      rw [← add_smul,add_sub_cancel]
    · change t • a + (r-s) • b • a = _
      rw [← mul_smul,← add_smul]
  have hid : (restrict H ∘ g) = C + (fun r => t + (r-s)*b) • A := by
    funext r
    rw [Function.comp_apply,hg']
    have hh := ha (r • e) 0 (full n p a) (t + (r-s)*b)
    simpa [C,A,G,restrict] using hh
  rw [hid] at h₁
  have hh := h₁.unique h₂
  rw [show g s = z by simp [g],sub_self,zero_mul,add_zero,one_mul] at hh
  rw [← hh,he]
  change taut (t • a) e = t
  rw [← test_apply e ((0,t • a) : Bundle n p)]
  have hv : ((0,t • a) : Bundle n p) = t • ((0,a) : Bundle n p) := by simp
  rw [hv,map_smul,smul_eq_mul,test_apply]
  change t * taut (veronese p e) e = t
  rw [taut_pure,covector_apply]
  simp [e,basisVector,Pi.single_apply]

theorem affine_lower_bound {H : Input n p → R q} (hn : 0 < n) (hp : 0 < p)
    (hH : ContDiff ℝ ∞ H) (ha : AffineInput H) (he : SectionAt p H) : 2 * p ≤ q := by
  obtain ⟨A,C,hA,hh⟩ := affine_line hH ha (induces_of_section hn hH he) ⟨0,hn⟩
  obtain ⟨s,hs⟩ := maximal_support A hA
  exact (normalize_line hp (A s) (deriv A s) (deriv C s) hs (hh s)).bound

/-- Within smooth affine pointwise rules on a real line the upper bound is sharp. -/
theorem affine_line_minimum (hp : 2 ≤ p) (ho : Odd p) :
    IsLeast {q : ℕ | ∃ H : Input 1 p → R q, ContDiff ℝ ∞ H ∧
      AffineInput H ∧ SectionAt p H} (2*p) := by
  constructor
  · have hw : width 1 p = 2*p := by
      simp only [width, symDim, Nat.add_comm 1 _, Nat.add_sub_cancel, Nat.choose_self]
    rw [← hw]
    obtain ⟨H,_,hH,ha,_,he⟩ := universal_odd (by decide : 0 < 1) hp ho
    exact ⟨H,hH,ha,he⟩
  · rintro q ⟨H,hH,ha,he⟩
    exact affine_lower_bound (by decide) (by omega) hH ha he

end HigherOrderPDE.Waring.Exact.Lower
