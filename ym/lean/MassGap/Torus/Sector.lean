module

public import MassGap.Torus.Zeros
public import MassGap.Torus.Limit
public import Mathlib.Analysis.Complex.AbsMax

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Real Topology Filter Metric
open YMMassGap.RigidityStep

namespace YMMassGap.Torus

def push (X : ℝ) (R : ℂ) : ℂ := R + R^3/(X:ℂ)^2

structure Sector (K C c : ℝ) (m : ℕ) where
  U : Set ℂ
  X : ℝ
  pos : 0 < X
  F : ℂ → ℂ
  bounded : Bornology.IsBounded U
  hol : DiffContOnCl ℂ F U
  right : ∀ R ∈ frontier U, 0 ≤ R.re
  poly : ∀ R ∈ frontier U, ‖F R‖ ≤ K * (1+‖R‖)^m
  edge : ∀ R ∈ frontier U, (push X R).re ≤ C * log (2+‖R‖) ∨
    (‖R‖ = X ∧ ‖F R‖ ≤ exp (-c*X))

theorem shift_norm {R : ℂ} (h : 0 ≤ R.re) : 1+‖R‖ ≤ 2*‖1+R‖ ∧ 1 ≤ ‖1+R‖ := by
  have a : 1 ≤ ‖1+R‖ := by
    have := Complex.re_le_norm (1+R)
    rw [Complex.add_re, Complex.one_re] at this
    linarith only [this,h]
  have b : ‖R‖ ≤ ‖1+R‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]
    nlinarith only [h]
  exact ⟨by linarith only [a,b],a⟩

def degree (C c : ℝ) (m : ℕ) : ℕ := m + ⌈c/2*C⌉₊

theorem Sector.decay {K C c : ℝ} {m : ℕ} (hK : 1 ≤ K) (hc : 0 < c)
    (S : Sector K C c m) {R : ℝ} (h₀ : 0 ≤ R) (hR : (R:ℂ) ∈ S.U) :
    ‖S.F R‖ ≤ K * 4^(degree C c m) * (1+R)^(degree C c m) * exp (-(c/2)*R) := by
  let M := degree C c m
  let q : ℂ → ℂ := fun R => Complex.exp ((c/2:ℝ) * push S.X R) / (1+R)^M
  have X0 := S.pos
  have part : Differentiable ℂ (push S.X) :=
    differentiable_id.add ((differentiable_id.pow 3).div_const _)
  have inside (z : ℂ) (hz : z ∈ closure S.U) : 0 ≤ z.re := by

    by_contra! neg
    obtain ⟨w,hw,hmin⟩ := S.bounded.isCompact_closure.exists_isMinOn ⟨z,hz⟩
      Complex.continuous_re.continuousOn
    have low : w.re ≤ z.re := hmin hz
    have wU : w ∈ interior S.U := by
      by_contra no
      have wf : w ∈ frontier S.U := ⟨hw,no⟩
      linarith only [S.right w wf,low,neg]
    obtain ⟨ε,hε,ball⟩ := Metric.isOpen_iff.mp isOpen_interior w wU
    have near : w - (ε/2:ℝ) ∈ closure S.U := subset_closure (interior_subset (ball (by
      rw [mem_ball, dist_eq_norm]
      rw [show w - (ε/2:ℝ) - w = -((ε/2:ℝ):ℂ) by ring, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      linarith only [hε])))
    have l : w.re ≤ (w - (ε/2:ℝ)).re := hmin near
    rw [Complex.sub_re, Complex.ofReal_re] at l
    linarith only [l,hε]
  have nz (z : ℂ) (hz : z ∈ closure S.U) : (1+z)^M ≠ 0 := by
    refine pow_ne_zero _ fun e => ?_
    have n := (shift_norm (inside z hz)).2
    rw [e, norm_zero] at n
    linarith only [n]
  have dq (z : ℂ) (hz : z ∈ closure S.U) : DifferentiableAt ℂ q z :=
    (((differentiable_const _).mul part).cexp z).div
      (((differentiable_const _).add differentiable_id).pow M z) (nz z hz)
  have dc : DiffContOnCl ℂ (fun z => S.F z * q z) S.U := by
    refine ⟨S.hol.differentiableOn.mul fun z hz => ?_,S.hol.continuousOn.mul fun z hz => ?_⟩
    · exact (dq z (subset_closure hz)).differentiableWithinAt
    · exact (dq z hz).continuousAt.continuousWithinAt
  have nq (z : ℂ) : ‖q z‖ = exp (c/2 * (push S.X z).re) / ‖1+z‖^M := by
    unfold q
    rw [norm_div, norm_pow, Complex.norm_exp, Complex.re_ofReal_mul]
  have top : ∀ z ∈ frontier S.U, ‖S.F z * q z‖ ≤ K * 4^M := by
    intro z hz
    obtain ⟨s₁,s₂⟩ := shift_norm (S.right z hz)
    have n0 : 0 ≤ ‖z‖ := norm_nonneg z
    have p0 : 0 < ‖1+z‖^M := pow_pos (by linarith only [s₂]) _
    rw [norm_mul, nq]
    rcases S.edge z hz with low|⟨far,tiny⟩
    · have e : exp (c/2 * (push S.X z).re) ≤ (2+‖z‖)^(⌈c/2*C⌉₊) := by
        have l0 : 0 ≤ log (2+‖z‖) := log_nonneg (by linarith only [n0])
        calc
          _ ≤ exp (⌈c/2*C⌉₊ * log (2+‖z‖)) := by
            refine exp_le_exp.mpr ?_
            have a := mul_le_mul_of_nonneg_left low (by positivity : 0 ≤ c/2)
            have b := mul_le_mul_of_nonneg_right (Nat.le_ceil (c/2*C)) l0
            linarith only [a,b]
          _ = _ := by rw [Real.exp_natCast_mul, exp_log (by linarith only [n0])]
      have w : (2+‖z‖) ≤ 2*(1+‖z‖) := by linarith only [n0]
      have all : ‖S.F z‖ * exp (c/2 * (push S.X z).re) ≤ K * (4*‖1+z‖)^M := by
        calc
          _ ≤ (K * (1+‖z‖)^m) * (2+‖z‖)^(⌈c/2*C⌉₊) :=
            mul_le_mul (S.poly z hz) e (exp_pos _).le (by positivity)
          _ ≤ (K * (2*(1+‖z‖))^m) * (2*(1+‖z‖))^(⌈c/2*C⌉₊) := by
            refine mul_le_mul ?_ (pow_le_pow_left₀ (by linarith only [n0]) w _) (by positivity)
              (by positivity)
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) (by linarith only [n0]) _) (by positivity)
          _ = K * (2*(1+‖z‖))^M := by
            rw [mul_assoc, ← pow_add]
            rfl
          _ ≤ _ := by
            refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) (by positivity)
            linarith only [s₁]
      rw [← mul_div_assoc, div_le_iff₀ p0]
      refine all.trans_eq ?_
      rw [mul_pow]
      ring
    · have grow : (push S.X z).re ≤ 2*S.X := by
        refine (Complex.re_le_norm _).trans ?_
        unfold push
        refine (norm_add_le _ _).trans ?_
        rw [norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg X0.le, far]
        have : S.X^3/S.X^2 = S.X := by field_simp
        rw [this]
        linarith only []
      have e := mul_le_mul_of_nonneg_left grow (by positivity : 0 ≤ c/2)
      have one : ‖S.F z‖ * exp (c/2 * (push S.X z).re) ≤ 1 := by
        refine (mul_le_mul tiny (exp_le_exp.mpr e) (exp_pos _).le (exp_pos _).le).trans ?_
        rw [← exp_add]
        refine (exp_le_one_iff.mpr ?_)
        linarith only []
      rw [← mul_div_assoc]
      refine (div_le_one_of_le₀ (one.trans (one_le_pow₀ s₂)) p0.le).trans ?_
      have f : (1:ℝ) ≤ 4^M := one_le_pow₀ (by norm_num)
      exact one_le_mul_of_one_le_of_one_le hK f
  have max := Complex.norm_le_of_forall_mem_frontier_norm_le S.bounded dc top (subset_closure hR)
  rw [norm_mul, nq] at max
  have n : ‖(1:ℂ)+R‖ = 1+R := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
      Real.norm_of_nonneg (by linarith only [h₀])]
  have er : (push S.X (R:ℂ)).re = R + R^3/S.X^2 := by
    unfold push
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_div, ← Complex.ofReal_add,
      Complex.ofReal_re]
  rw [n, er, ← mul_div_assoc, div_le_iff₀ (by positivity)] at max
  have more : exp (c/2*R) ≤ exp (c/2*(R + R^3/S.X^2)) := by
    refine exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have : 0 ≤ R^3/S.X^2 := by positivity
    linarith only [this]
  have fin : ‖S.F R‖ * exp (c/2*R) ≤ K * 4^M * (1+R)^M :=
    (mul_le_mul_of_nonneg_left more (norm_nonneg _)).trans max
  rw [neg_mul, exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _)]
  exact fin

theorem sector_small {K C c η : ℝ} {m : ℕ} (hK : 1 ≤ K) (hc : 0 < c) (hη : 0 < η) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ S : Sector K C c m, ∀ R : ℝ, R₀ ≤ R → (R:ℂ) ∈ S.U →
      ‖S.F R‖ ≤ η := by
  let M := degree C c m
  have lim : Tendsto (fun R : ℝ => K * 4^M * (1+R)^M * exp (-(c/2)*R)) atTop (𝓝 0) := by
    have base := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero M).comp
      ((tendsto_atTop_add_const_left atTop 1 tendsto_id).const_mul_atTop
        (by positivity : 0 < c/2))).const_mul (K * 4^M * exp (c/2) / (c/2)^M)
    rw [mul_zero] at base
    refine base.congr fun R => ?_
    simp only [Function.comp_apply, id_eq]
    have hs : (c/2)^M ≠ 0 := by positivity
    have ex : exp (-(c/2*(1+R))) * exp (c/2) = exp (-(c/2)*R) := by
      rw [← exp_add]
      congr 1
      ring
    rw [← ex, mul_pow]
    field_simp
  obtain ⟨R₀,h⟩ := ((lim.eventually (ge_mem_nhds hη)).and
    (eventually_gt_atTop 0)).exists_forall_of_atTop
  refine ⟨max R₀ 1,lt_of_lt_of_le one_pos (le_max_right _ _),fun S R hR hU => ?_⟩
  obtain ⟨a,b⟩ := h R ((le_max_left _ _).trans hR)
  exact (S.decay hK hc b.le hU).trans a

section Gauge
open MeasureTheory Gromov.Quantum.ThermalScale
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

structure Scaled (ν : Measure G) (K C c : ℝ) (m : ℕ) (R : ℝ) where
  A : ℕ → Action G
  t : ℕ → ℕ
  ht : ∀ i, 3 ≤ t i
  mesh : ℕ → ℝ
  pos : ∀ i, 0 < mesh i
  f : ℕ → ℝ
  S : ℕ → Sector K C c m
  mem : ∀ i, (R:ℂ) ∈ (S i).U
  value : ∀ i, (S i).F R = (exp (remainder (A i) ν (f i) (t i)) - 1 : ℝ)
  S' : ℕ → Sector K C c m
  mem' : ∀ i, ((3*R : ℝ):ℂ) ∈ (S' i).U
  value' : ∀ i, (S' i).F (3*R : ℝ) = (exp (remainder (A i) ν (f i) (3*t i)) - 1 : ℝ)

theorem small_log {r : ℝ} (h : |exp r - 1| ≤ 1/200000) : |r| ≤ 1/100000 := by
  obtain ⟨l,u⟩ := abs_le.mp h
  have a := Real.add_one_le_exp r
  have b := Real.add_one_le_exp (-r)
  rw [Real.exp_neg] at b
  have p : (199999/200000 : ℝ) ≤ exp r := by linarith only [l]
  have q : (exp r)⁻¹ ≤ 200000/199999 := by
    rw [inv_le_comm₀ (exp_pos _) (by norm_num)]
    exact (by norm_num : (200000/199999 : ℝ)⁻¹ ≤ 199999/200000).trans p
  rw [abs_le]
  constructor <;> linarith only [a,b,u,q]

variable {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsInvInvariant] [ν.IsOpenPosMeasure]

theorem scaled_passes {K C c : ℝ} {m : ℕ} (hK : 1 ≤ K) (hc : 0 < c) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R, R₀ ≤ R → ∀ (D : Scaled ν K C c m R) (i : ℕ),
      Test (table (D.A i) ν) (D.t i) := by
  obtain ⟨R₀,h₀,h⟩ := sector_small (C := C) (m := m) hK hc (by norm_num : (0:ℝ) < 1/200000)
  refine ⟨R₀,h₀,fun R hR D i => ?_⟩
  have s₁ := h (D.S i) R hR (D.mem i)
  have s₂ := h (D.S' i) (3*R) (by linarith only [hR,h₀]) (D.mem' i)
  rw [D.value i, Complex.norm_real, Real.norm_eq_abs] at s₁
  rw [D.value' i, Complex.norm_real, Real.norm_eq_abs] at s₂
  refine test_of_remainder (D.A i) (D.ht i) (D.f i) (le_of_abs_le (small_log s₁)) ?_
  linarith only [neg_le_of_abs_le (small_log s₂)]

def Scaled.cutoff {K C c : ℝ} {m : ℕ} {R : ℝ} (D : Scaled ν K C c m R)
    (test : ∀ i, Test (table (D.A i) ν) (D.t i)) (n : ℕ → ℕ) (hn : ∀ i, 3*D.t i ≤ n i)
    (i : ℕ) : Cutoff ν where
  A := D.A i
  t := D.t i
  n := n i
  a := D.mesh i
  ha := D.pos i
  ht := D.ht i
  hn := hn i
  test := test i

end Gauge
end YMMassGap.Torus
