module

public import MassGap.SelfRotor.Lie
public import MassGap.ContinuumTarget.Target
public import MassGap.Axis

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Real Filter Topology MeasureTheory
open scoped RealInnerProductSpace
namespace YMMassGap.SelfRotor

open YMMassGap.ContinuumTarget
variable {g : Gauge} {R : Reference g} (Q : Theory R)

theorem massive_of_returns {E : Type*} [TopologicalSpace E]
    {A : E → Q.H} (hc : Continuous A) (ht : LocallyTotal A)
    {K : E → ℝ → ℕ → ℝ} {U : Set E} (hu : ¬ IsMeagre U)
    (hm : ∀ u ∈ U, ∀ t > 0, Matches (K u t) (diag Q.sector (Q.sector.center (A u)) t))
    (hr : ∀ u ∈ U, ∃ d > 0, Drops (K u) d) : Q.Massive := by
  apply Q.massive_iff.mpr
  apply Q.sector.gap_of_nonmeagre hc ht
  intro small
  apply hu
  refine IsMeagre.mono ?_ small
  intro u h
  obtain ⟨d,hd,hk⟩ := hr u h
  exact ⟨d,hd,drop_support _ _ (hm u h) hk⟩

structure OddTest (original truncated r p : ℝ) : Prop where
  data : ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
    (y u z v a w : H) (M c : ℝ),
    Leg y u z M (exp (-r)) ∧ Leg v a w M (exp (-r)) ∧
    original = c * insert (-1) y z v w ∧ truncated = c * insert (-1) u z a w ∧
    2 * |c| * M^2 ≤ p

theorem odd_error {b a r p : ℝ} (t : OddTest b a r p) :
    |b-a| ≤ p*exp (-r) := by
  obtain ⟨H,_,_,y,u,z,v,x,w,M,c,h,k,rfl,rfl,hp⟩ := t.data
  rw [← mul_sub,abs_mul]
  refine (mul_le_mul_of_nonneg_left (insert_error h k (σ:=-1) (by norm_num))
    (abs_nonneg c)).trans ?_
  exact le_trans (le_of_eq (by ring : |c| *(2*M^2*exp (-r)) =
    2*|c| *M^2*exp (-r))) (mul_le_mul_of_nonneg_right hp (exp_pos _).le)

theorem odd_sum {b a r p : ℝ} {ι : Type*} [Fintype ι] (f h c : ι → ℝ)
    (ho : ∀ i, OddTest (f i) (h i) r (c i))
    (hb : b = ∑ i, f i) (ha : a = ∑ i, h i) (hc : ∑ i, c i ≤ p) :
    |b-a| ≤ p*exp (-r) := by
  rw [hb,ha,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (fun i _ => odd_error (ho i))).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right hc (exp_pos _).le

structure Seen (a : ℕ → ℝ) (x : ℝ) : Prop where
  certified : ∃ (b R : ℕ → ℝ) (C : ℝ) (m : ℕ),
    Tendsto b atTop (𝓝 x) ∧ Tendsto R atTop atTop ∧
    ∀ᶠ n in atTop, |b n-a n| ≤ C * R n ^ m * exp (-R n)

theorem odd_limit {a : ℕ → ℝ} {x : ℝ} (h : Seen a x) :
    Tendsto a atTop (𝓝 x) := by
  obtain ⟨b,r,C,m,hb,hr,he⟩ := h.certified
  have hh := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).comp hr).const_mul C
  rw [mul_zero] at hh
  have ha : Tendsto (fun n => |b n-a n|) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
      (Eventually.of_forall fun _ => abs_nonneg _) ?_
    filter_upwards [he] with n hn
    simpa [mul_assoc] using hn
  have ht : Tendsto (fun n => b n-a n) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa using ha)
  simpa using hb.sub ht

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem odd_bound {A : H →L[ℝ] H} {d : ℝ} (hd : 0 ≤ d)
    (test : ∀ x y : H, ‖x‖ = 1 → ‖y‖ = 1 →
      ∃ a : ℕ → ℝ, Seen a ⟪y,A x⟫ ∧ ∃ᶠ n in atTop, |a n| ≤ d) :
    ‖A‖ ≤ d := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hd
  intro x hx
  rcases eq_or_ne (A x) 0 with hz|hz
  · simpa [hz] using hd
  let y := ‖A x‖⁻¹ • A x
  have hn := norm_pos_iff.mpr hz
  have hy : ‖y‖ = 1 := by
    unfold y
    rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ ‖A x‖⁻¹),inv_mul_cancel₀ hn.ne']
  obtain ⟨a,hs,hb⟩ := test x y hx hy
  have hv : |⟪y,A x⟫| ≤ d :=
    le_of_tendsto_of_tendsto_of_frequently (odd_limit hs).abs tendsto_const_nhds hb
  unfold y at hv
  rwa [real_inner_smul_left,real_inner_self_eq_norm_sq,sq,← mul_assoc,
    inv_mul_cancel₀ hn.ne',one_mul,abs_of_pos hn] at hv

theorem axis_gap [CompleteSpace H] {S : ContinuousOSSystem}
    (F : Axis.Family S H) {d : ℕ → ℝ} (hd : ∀ j, 0 ≤ d j)
    (test : ∀ j, ∀ x y : H, ‖x‖ = 1 → ‖y‖ = 1 →
      ∃ a : ℕ → ℝ, Seen a ⟪y,F.K j x⟫ ∧ ∃ᶠ n in atTop, |a n| ≤ d j)
    (mean : Axis.SmallMean d) :
    ∃ᶠ j : ℕ in atTop,
      HasContinuousGap (osContSemigroup S) (osContVac S) (F.s₀ / 2^j / 2) := by
  apply F.of_mean
  exact mean.mono fun _ h => (Finset.sum_le_sum
    (fun j _ => odd_bound (hd j) (test j))).trans h

end YMMassGap.SelfRotor
