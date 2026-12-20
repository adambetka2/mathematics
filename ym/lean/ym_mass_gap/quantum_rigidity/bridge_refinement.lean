module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Order.Filter.Curry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Uniform small-shift removal in stress-shortening.md §3

All bounds at fixed physical period may depend on the period, δ and k.
The cutoff threshold is chosen after these parameters but before the
shift. Neither the pressure nor the grade-four bound is derived here.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Real Filter
open scoped Topology
namespace YMMassGap.BridgeRefinement

def order (k : ℕ) (δ : ℝ) := ⌈k*δ/4⌉₊

theorem choose_order {α δ : ℝ} (ha : 0 < α) (hd : 0 < δ) :
    ∃ k : ℕ, 0 < k ∧ 4 < α * order k δ := by
  obtain ⟨k,hk⟩ := exists_nat_gt (4/α*4/δ)
  have kp : (0:ℝ) < k := lt_trans (by positivity) hk
  refine ⟨k,by exact_mod_cast kp,?_⟩
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left (Nat.le_ceil (k*δ/4)) ha.le)
  rw [div_lt_iff₀ hd] at hk
  have e := (lt_div_iff₀ (by norm_num : (0:ℝ) < 4)).mpr hk
  exact (div_lt_iff₀' ha).mp e

theorem shift_ratio {D r C α s : ℝ} (hd : 0 < D) (hr : 0 < r)
    (scale : D ≤ C*r) (size : s ≤ D^(1-α)) :
    s/r ≤ C * D^(-α) := by
  rw [div_le_iff₀ hr]
  apply size.trans
  rw [sub_eq_add_neg, rpow_add hd, rpow_one, mul_right_comm C]
  exact mul_le_mul_of_nonneg_right scale (by positivity)

/-- The right side in (1) with u = 2s is bounded by a fixed multiple
of D^(-αj) when D/b and the piece trace are bounded. -/
theorem tail_growth {D b C α δ s Z : ℝ} (hd : 0 < D) (hb : 0 < b)
    (hc : 0 < C) (scale : D ≤ C*b) (hs : 0 ≤ s) (size : s ≤ D^(1-α))
    (hδ : 0 < δ) (hz : √Z ≤ C) (j : ℕ) :
    (8*(2*s)*√Z/(δ*b))^j ≤ (16*C*C/δ)^j * D^(-(α*j)) := by
  rw [← neg_mul, rpow_mul_natCast hd.le, ← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  have h := mul_le_mul (shift_ratio hd hb scale size) hz (Real.sqrt_nonneg Z) (by positivity)
  calc
    _ = (16/δ)*(s/b*√Z) := by field_simp; ring
    _ ≤ (16/δ)*(C*D^(-α)*C) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

/-- N times the full trace is denoted by P. The hypotheses keep the
unscaled short trace and the insertion envelope separate. -/
structure Bounds (D α δ C η loss s : ℝ) (j : ℕ) where
  L : ℝ
  Z : ℝ
  P : ℝ
  r : ℝ
  J : ℝ
  insertion : 0 < L
  growth : L ≤ D^(4+η/2)
  trace : 1 ≤ Z
  pressure : Z ≤ C
  normal : 0 < P
  lower : 1 ≤ C*P
  arm : 0 < r
  scale : D ≤ C*r
  tail : 0 ≤ J
  decay : J ≤ C * D^(-(α*j))
  nonneg : 0 ≤ loss
  estimate : loss ≤ δ + s/r * log (L^2 * Z / P) + L^2*J^2/P

def envelope (α C η D : ℝ) :=
  C * D^(-α) * (log (C^2) + (8+η)*log D) + C^3 * D^(-η)

theorem majorize {D α δ C η loss s : ℝ} {j : ℕ} (hD : 1 ≤ D)
    (hc : 1 ≤ C) (he : η = α*j-4) (hp : 0 < η) (hs : 0 ≤ s) (size : s ≤ D^(1-α))
    (B : Bounds D α δ C η loss s j) : loss ≤ δ + envelope α C η D := by
  have hd : 0 < D := by linarith
  have c : 0 < C := by linarith
  have p := B.normal
  have z := B.trace
  have l := B.insertion
  have sq : B.L^2 ≤ D^(8+η) := by
    apply (pow_le_pow_left₀ l.le B.growth 2).trans_eq
    rw [← rpow_mul_natCast hd.le]
    norm_num
    congr 1
    ring
  have a : B.L^2/B.P ≤ C * D^(8+η) := by
    rw [div_le_iff₀ p, mul_right_comm C]
    exact sq.trans (le_mul_of_one_le_left (by positivity) B.lower)
  have b : B.L^2*B.Z/B.P ≤ C^2 * D^(8+η) := by
    rw [mul_div_right_comm]
    exact (mul_le_mul a B.pressure (by linarith) (by positivity)).trans_eq (by ring)
  have logb := log_le_log (by positivity) b
  rw [log_mul (by positivity) (by positivity), log_rpow hd] at logb
  have logp : 0 ≤ log (C^2) + (8+η)*log D := add_nonneg
    (log_nonneg (one_le_pow₀ hc)) (mul_nonneg (by positivity) (log_nonneg hD))
  have first := mul_le_mul_of_nonneg_left logb (div_nonneg hs B.arm.le)
  have second : B.L^2*B.J^2/B.P ≤ C^3 * D^(-η) := by
    rw [mul_div_right_comm]
    apply (mul_le_mul a (pow_le_pow_left₀ B.tail B.decay 2) (sq_nonneg _) (by positivity)).trans_eq
    rw [mul_pow, ← rpow_mul_natCast hd.le]
    have h : D^(8+η) * D^(-(α*j)*(↑(2:ℕ):ℝ)) = D^(-η) := by
      rw [← rpow_add hd]
      congr 1
      push_cast
      linarith only [he]
    rw [← h]
    ring
  apply B.estimate.trans
  unfold envelope
  rw [add_assoc]
  exact add_le_add_right (add_le_add (first.trans
    (mul_le_mul_of_nonneg_right (shift_ratio hd B.arm B.scale size) logp)) second) _

theorem envelope_limit {α η : ℝ} (ha : 0 < α) (hp : 0 < η) (C : ℝ) :
    Tendsto (envelope α C η) atTop (𝓝 0) := by
  have a := (isLittleO_log_rpow_atTop ha).tendsto_div_nhds_zero
  have b := (tendsto_rpow_neg_atTop ha).const_mul (log (C^2))
  have t := ((b.add (a.const_mul (8+η))).const_mul C).add
    ((tendsto_rpow_neg_atTop hp).const_mul (C^3))
  simp only [mul_zero,add_zero] at t
  apply t.congr'
  filter_upwards [eventually_gt_atTop 0] with D hd
  simp only [envelope, rpow_neg hd.le, div_eq_mul_inv]
  ring

/-- For each fixed δ, k and growth slack η, one choice of C works for all
allowed shifts on the mesh tail. It can change with all three parameters. -/
def Period (D : ℕ → ℝ) (loss : ℕ → ℕ → ℝ) (α : ℝ) : Prop :=
  Tendsto D atTop atTop ∧
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ k : ℕ, 0 < k → ∀ η : ℝ, 0 < η →
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ n in atTop, ∀ s : ℕ, 1 ≤ s → (s:ℝ) ≤ D n ^ (1-α) →
      Nonempty (Bounds (D n) α δ C η (loss n s) s (order k δ))

theorem uniform {D : ℕ → ℝ} {loss : ℕ → ℕ → ℝ} {α : ℝ} (ha : 0 < α)
    (period : Period D loss α) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ s : ℕ, 1 ≤ s → (s:ℝ) ≤ D n ^ (1-α) → |loss n s| < ε := by
  let δ := min (ε/2) (1/2)
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have slack : 0 < ε-δ := sub_pos.mpr ((min_le_left _ _).trans_lt (half_lt_self he))
  obtain ⟨k,hk,hj⟩ := choose_order ha hd
  let η := α * order k δ - 4
  have hp : 0 < η := sub_pos.mpr hj
  obtain ⟨C,hc,h⟩ := period.2 δ hd hd' k hk η hp
  have lim := (envelope_limit ha hp C).comp period.1
  filter_upwards [h, period.1.eventually (eventually_ge_atTop 1),
    lim.eventually (gt_mem_nhds slack)] with n hn hD ht
  intro s hs size
  obtain ⟨B⟩ := hn s hs size
  rw [abs_of_nonneg B.nonneg]
  apply (majorize hD hc rfl hp (Nat.cast_nonneg _) size B).trans_lt
  change envelope α C η (D n) < ε-δ at ht
  linarith only [ht]

/-- Nested tails, with the mesh threshold allowed to depend on the period. -/
theorem ordered {D : ℕ → ℕ → ℝ} {loss : ℕ → ℕ → ℕ → ℝ} {α : ℝ} (ha : 0 < α)
    (runs : ∀ᶠ r in atTop, Period (D r) (loss r) α) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in (atTop : Filter ℕ).curry atTop,
      ∀ s : ℕ, 1 ≤ s → (s:ℝ) ≤ D i.1 i.2 ^ (1-α) → |loss i.1 i.2 s| < ε := by
  rw [eventually_curry_iff]
  exact runs.mono fun _ hr => uniform ha hr he

theorem vanishes {D : ℕ → ℕ → ℝ} {loss : ℕ → ℕ → ℕ → ℝ} {α : ℝ} (ha : 0 < α)
    (runs : ∀ᶠ r in atTop, Period (D r) (loss r) α) (s : ℕ × ℕ → ℕ)
    (allowed : ∀ᶠ i in (atTop : Filter ℕ).curry atTop,
      1 ≤ s i ∧ (s i:ℝ) ≤ D i.1 i.2 ^ (1-α)) :
    Tendsto (fun i : ℕ × ℕ => loss i.1 i.2 (s i)) ((atTop : Filter ℕ).curry atTop)
      (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [ordered ha runs he,allowed] with i hi h
  rw [Real.dist_eq, sub_zero]
  exact hi _ h.1 h.2

/-- Sufficient raw bounds on the terms of (2). The piece length b and its
trace Zb enter the exact right side of (1). P is the product N Z_(2T). -/
def RawPeriod (D : ℕ → ℝ) (loss : ℕ → ℕ → ℝ) (α : ℝ) : Prop :=
  Tendsto D atTop atTop ∧
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ k : ℕ, 0 < k → ∀ η : ℝ, 0 < η →
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ n in atTop, ∀ s : ℕ, 1 ≤ s → (s:ℝ) ≤ D n ^ (1-α) →
      ∃ L Z P r b Zb : ℝ,
      0 < L ∧ L ≤ D n ^ (4+η/2) ∧ 1 ≤ Z ∧ Z ≤ C ∧ 0 < P ∧ 1 ≤ C*P ∧
      0 < r ∧ D n ≤ C*r ∧ 0 < b ∧ D n ≤ C*b ∧ √Zb ≤ C ∧
      0 ≤ loss n s ∧ loss n s ≤ δ + s/r * log (L^2 * Z / P) +
        L^2*(4/δ*k.choose (order k δ)*(8*(2*s)*√Zb/(δ*b))^(order k δ))^2/P

theorem raw_period {D : ℕ → ℝ} {loss : ℕ → ℕ → ℝ} {α : ℝ}
    (raw : RawPeriod D loss α) : Period D loss α := by
  refine ⟨raw.1, ?_⟩
  intro δ hd hd' k hk η hp
  obtain ⟨C,hc,h⟩ := raw.2 δ hd hd' k hk η hp
  let j := order k δ
  let A := 4/δ*k.choose j
  let M := max C (A * (16*C*C/δ)^j)
  have cm : C ≤ M := le_max_left _ _
  have cp : 0 < C := by linarith
  have ap : 0 ≤ A := by unfold A; positivity
  refine ⟨M,hc.trans cm,?_⟩
  filter_upwards [h,raw.1.eventually (eventually_gt_atTop 0)] with n hn hD
  intro s hs size
  obtain ⟨L,Z,P,r,b,Zb,hl,hg,hz,hz',hnp,hp',hr,hsr,hb,hsb,hb',h0,he⟩ := hn s hs size
  let J := A * (8*(2*(s:ℝ))*√Zb/(δ*b))^j
  have decay : J ≤ M * D n ^ (-(α*j)) := by
    apply (mul_le_mul_of_nonneg_left
      (tail_growth hD hb cp hsb (Nat.cast_nonneg s) size hd hb' j) ap).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  exact ⟨⟨L,Z,P,r,J,hl,hg,hz,hz'.trans cm,hnp,
    hp'.trans (mul_le_mul_of_nonneg_right cm hnp.le),hr,
    hsr.trans (mul_le_mul_of_nonneg_right cm hr.le),by unfold J; positivity,decay,h0,he⟩⟩

theorem raw_uniform {D : ℕ → ℕ → ℝ} {loss : ℕ → ℕ → ℕ → ℝ} {α : ℝ} (ha : 0 < α)
    (runs : ∀ᶠ r in atTop, RawPeriod (D r) (loss r) α) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in (atTop : Filter ℕ).curry atTop,
      ∀ s : ℕ, 1 ≤ s → (s:ℝ) ≤ D i.1 i.2 ^ (1-α) → |loss i.1 i.2 s| < ε :=
  ordered ha (runs.mono fun _ hr => raw_period hr) he

end YMMassGap.BridgeRefinement
