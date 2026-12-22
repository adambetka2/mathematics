module

public import Gromov.Quantum.Thermal
public import MassGap.ContinuumTarget.Target

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology Real Gromov.Quantum.Thermal
open YMMassGap.ContinuumTarget

namespace YMMassGap.Periodic

structure Row (n w : ℕ) (r : ℕ → ℝ) (ε : ℝ) (μ v : ℂ) (C : ℝ) where
  fit : 2*w ≤ n
  z : ℕ → ℂ
  trace : HasSum (fun i => (r i)^(n-w) • z i) ((1+ε) • μ - v)
  moment : ∀ M : ℕ, ‖v‖^2 + (∑ i ∈ Finset.range M, (r i)^(n-2*w) * ‖z i‖^2) ≤ (1+ε)*C

structure Pair (j : ℕ) (C G : ℝ) where
  Z : ℕ → ℕ → ℕ → ℕ → ℝ
  box : Tori Z
  n : ℕ
  t : ℕ
  k : ℕ
  w : ℕ
  ht : 3 ≤ t
  hn : 3*t ≤ n
  hk : t*j ≤ k
  test : 2 * Z (3*t) (3*t) (3*t) t - Z (3*t) (3*t) (3*t) (2*t) ≤ 1/1000
  b : ℂ
  a : ℂ
  F : ℂ
  first : Row n w (box.r n n n) (exp (box.thermal n n n n) - 1) 0 b C
  product : Row n (2*w+k) (box.r n n n) (exp (box.thermal n n n n) - 1) F a G
  col : ℕ → ℝ
  pos : ∀ i, 0 ≤ col i
  ground : HasSum (fun i => (box.r n n n i)^k * col i) (‖a‖ - ‖b‖^2)
  cost : ∀ M : ℕ, ∑ i ∈ Finset.range M, col i ≤ exp (box.thermal n n n n)*C

namespace Pair
variable {j : ℕ} {C G : ℝ} (D : Pair j C G)

def excess : ℝ := exp (D.box.thermal D.n D.n D.n D.n) - 1

def size : ℝ := D.n / (6 * (D.t : ℝ))

theorem tail : 0 ≤ D.excess ∧ D.excess ≤ exp (-log (125/98) * D.size) := by
  have hn : 3 ≤ D.n := by have := D.hn; have := D.ht; omega
  refine ⟨(D.box.trace _ _ _ _ hn hn hn hn).nonneg
    (fun i => pow_nonneg (D.box.ratios _ _ _ hn hn hn i).1 _),?_⟩
  rw [size, ← mul_div_assoc]
  exact (D.box.criterion D.ht D.hn D.test).2

theorem estimate :
    D.F.re ≤ D.excess*C + (98/125)^j * ((1+D.excess)*C) + √(D.excess*G) := by
  have hn : 3 ≤ D.n := by have := D.hn; have := D.ht; omega
  have r := D.box.ratios D.n D.n D.n hn hn hn
  have hr := fun i => (r i).1
  have tr := D.box.trace D.n D.n D.n D.n hn hn hn hn
  have hb : ‖D.b‖^2 ≤ D.excess*C := by
    simpa [excess, Tori.thermal] using
      slab D.first.fit hr tr D.first.trace D.first.moment
  have ha : ‖D.F - D.a‖ ≤ √(D.excess*G) := by
    apply Real.le_sqrt_of_sq_le
    exact (slab D.product.fit hr tr D.product.trace D.product.moment).trans
      (mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) D.tail.1)
  have he : ‖D.a‖ - ‖D.b‖^2 ≤ (98/125)^j * ((1+D.excess)*C) := by
    apply le_of_tendsto D.ground.tendsto_sum_nat
    refine Eventually.of_forall fun M => ?_
    have hcol : (∑ i ∈ Finset.range M, D.col i) ≤ (1+D.excess)*C := by
      simpa [excess] using D.cost M
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hcol (by positivity))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (D.pos i)
    refine (pow_le_pow_of_le_one (hr i) (r i).2 D.hk).trans ?_
    rw [pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg (hr i) _) ((D.box.criterion D.ht D.hn D.test).1 i) _
  linarith only [D.F.re_le_norm, norm_le_norm_sub_add D.F D.a, ha, he, hb]

theorem limit {A : ℝ} (P : ℕ → Pair j C G)
    (hsize : Tendsto (fun i => (P i).size) atTop atTop)
    (hF : Tendsto (fun i => (P i).F.re) atTop (𝓝 A)) :
    A ≤ (98/125)^j * C := by
  have hp : 0 < log (125/98) := log_pos (by norm_num)
  have he : Tendsto (fun i => (P i).excess) atTop (𝓝 0) :=
    squeeze_zero (fun i => (P i).tail.1) (fun i => (P i).tail.2)
      (tendsto_exp_atBot.comp (hsize.const_mul_atTop_of_neg (neg_lt_zero.mpr hp)))
  have hb := ((he.mul_const C).add (((he.const_add 1).mul_const C).const_mul
    ((98/125 : ℝ)^j))).add (he.mul_const G).sqrt
  simpa using le_of_tendsto_of_tendsto hF hb (Eventually.of_forall fun i => (P i).estimate)

end Pair

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {S : Sector H} {τ : ℝ}

def Matched (S : Sector H) (τ : ℝ) (x : H) : Prop :=
  ∃ C : ℝ, ∀ j : ℕ, ∃ (G : ℝ) (P : ℕ → Pair j C G),
    Tendsto (fun i => (P i).size) atTop atTop ∧
    Tendsto (fun i => (P i).F.re) atTop (𝓝 (inner ℂ x (S.T (τ*(1+j)) x)).re)

theorem sparse {x : H} (hτ : 0 < τ) (h : Matched S τ x) :
    S.Sparse x (log (125/98) / τ) := by
  obtain ⟨C,hC⟩ := h
  refine ⟨(125/98)*C,fun R => ?_⟩
  obtain ⟨j,hj⟩ := exists_nat_gt (R/τ)
  obtain ⟨G,P,hs,hF⟩ := hC j
  refine ⟨τ*(1+j),?_ ,(Pair.limit P hs hF).trans_eq ?_⟩
  · rw [div_lt_iff₀ hτ] at hj
    nlinarith only [hτ,hj]
  have e : exp (-(log (125/98) / τ) * (τ*(1+j))) =
      (98/125) * (98/125)^j := by
    rw [show -(log (125/98) / τ) * (τ*(1+j)) =
      -log (125/98) + (j:ℝ) * -log (125/98) by field_simp; ring,
      exp_add, exp_natCast_mul, exp_neg, exp_log (by norm_num)]
    norm_num
  rw [e]
  ring

variable {g : Gauge} {R : Reference g} (Q : Theory R)

def Words (τ : ℝ) : Prop :=
  ∀ n B f, Matched Q.sector τ
    (Q.sector.center (word Q.fields.Φ n B f Q.fields.vacuum : Q.H))

theorem gap (hτ : 0 < τ) (h : Words Q τ) : Q.sector.OpenGap (log (125/98) / τ) :=
  Q.sector.gap_iff_open.mp ((Q.fields.gap_iff_words).mpr
    ⟨div_pos (log_pos (by norm_num)) hτ, fun n B f => sparse hτ (h n B f)⟩)

theorem lower_scale : ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, 0 < t → Words Q t → c ≤ t := by
  obtain ⟨B,hB⟩ := Q.fields.finite_edge
  have hp : 0 < log (125/98) := log_pos (by norm_num)
  have hu : 0 < max B 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨_,div_pos hp hu,fun t ht hw => ?_⟩
  have hh : log (125/98) / t ≤ B := hB (Q.sector.gap_iff_open.mpr (gap Q ht hw))
  rw [div_le_iff₀ hu, mul_comm]
  exact (div_le_iff₀ ht).mp (hh.trans (le_max_left _ _))

end YMMassGap.Periodic
