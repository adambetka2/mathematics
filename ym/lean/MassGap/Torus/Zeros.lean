module

public import MassGap.Torus.Carry
public import MassGap.Torus.Ladder

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open MeasureTheory Set Real Topology Filter Metric
open Gromov.Quantum.ThermalScale YMMassGap.RigidityStep

namespace YMMassGap.ThermalBridge

open Gromov.Quantum.Thermal

variable {Z : Table} (H : Tori Z) {t n : ℕ}

include H in

theorem pressure_fade (ht : 3 ≤ t) (pass : defect Z t ≤ 1/1000) (hn : 3*t ≤ n) :
    0 ≤ pressure Z n ∧ pressure Z n ≤ 1094 * fade t n := by
  have hn3 : 3 ≤ n := by omega
  have h3 : 3 ≤ 3*n := by omega
  have n0 : (0:ℝ) < (n:ℝ)^3 := by
    have : 0 < n := by omega
    positivity
  have f0 := fade_pos (t := t) (n := n)
  have one (a b c : ℕ) (ha : n ≤ a) (hb : n ≤ b) (hc : n ≤ c) {k : ℝ}
      (e : (a:ℝ)*b*c = k*(n:ℝ)^3) :
      0 ≤ H.thermal a b c n ∧ H.thermal a b c n ≤ 27/8 * k * fade t n := by
    obtain ⟨p,q⟩ := excited H ht pass hn ha hb hc le_rfl
    refine ⟨p,?_⟩
    rw [e] at q
    have : (n:ℝ)^3 * H.thermal a b c n ≤ (n:ℝ)^3 * (27/8 * k * fade t n) := by
      linarith only [q]
    exact le_of_mul_le_mul_left this n0
  obtain ⟨p₀,q₀⟩ := one n n n le_rfl le_rfl le_rfl (k := 1) (by ring)
  obtain ⟨p₁,q₁⟩ := one (3*n) n n (by omega) le_rfl le_rfl (k := 3) (by push_cast; ring)
  obtain ⟨p₂,q₂⟩ := one (3*n) (3*n) n (by omega) (by omega) le_rfl (k := 9) (by push_cast; ring)
  obtain ⟨p₃,q₃⟩ := one (3*n) (3*n) (3*n) (by omega) (by omega) (by omega) (k := 27)
    (by push_cast; ring)
  rw [telescope H hn3]
  have b₀ := stretch_bounds H hn3 hn3 hn3 hn3
  have b₁ := stretch_bounds H h3 hn3 hn3 hn3
  have b₂ := stretch_bounds H h3 h3 hn3 hn3
  have b₃ := stretch_bounds H h3 h3 h3 hn3
  constructor
  · linarith only [b₀.1,b₁.1,b₂.1,b₃.1,p₀,p₁,p₂,p₃]
  · linarith only [b₀.2,b₁.2,b₂.2,b₃.2,q₀,q₁,q₂,q₃,f0]

end YMMassGap.ThermalBridge

namespace YMMassGap.Torus

theorem travel {B r a C η : ℝ} {t₀ : ℕ} (d : ℕ) (hr : 0 < r) (ha : 0 < a) (hC : 0 < C)
    (hη : 0 < η) (ht : 3 ≤ t₀) : ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ p : ℝ → ℝ,
      (∀ x, 0 ≤ x → x ≤ a → |p x| ≤ 1094 * ThermalBridge.fade t₀ (rung k)) →
      Extends p B r (C * (rung k:ℝ)^d) → ∀ x ∈ Icc 0 B, |p x| ≤ η := by
  have t0 : (0:ℝ) < t₀ := by exact_mod_cast (show 0 < t₀ by omega)
  let δ := min r a / 16
  have δ0 : 0 < δ := div_pos (lt_min hr ha) (by norm_num)
  obtain ⟨N,hN⟩ := exists_nat_ge (B/δ)
  have reach : B ≤ a + N*δ := by
    have := (div_le_iff₀ δ0).mp hN
    linarith only [this,ha]
  let θ : ℝ := (1/2)^N
  have θ0 : 0 < θ := by unfold θ; positivity
  let ε (k : ℕ) : ℝ := 1094 * ThermalBridge.fade t₀ (rung k)
  let V (k : ℕ) : ℝ := 1094 + C * (rung k:ℝ)^d
  let β : ℝ := θ * (log (125/98) / (6*t₀))
  have β0 : 0 < β := mul_pos θ0 (div_pos (log_pos (by norm_num)) (by positivity))
  have size : Tendsto (fun k => (rung k:ℝ)) atTop atTop := by
    refine tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun k => ?_) tendsto_id)
    exact (Nat.lt_pow_self (by norm_num : 1 < 3)).le.trans (Nat.le_mul_of_pos_left _ (by norm_num))
  have ε0 (k : ℕ) : 0 < ε k := mul_pos (by norm_num) ThermalBridge.fade_pos
  have ε1 (k : ℕ) : ε k ≤ 1094 := by
    have : ThermalBridge.fade t₀ (rung k) ≤ 1 := by
      unfold ThermalBridge.fade
      refine Real.exp_le_one_iff.mpr ?_
      rw [neg_mul, neg_div, neg_nonpos]
      have := log_nonneg (by norm_num : (1:ℝ) ≤ 125/98)
      positivity
    unfold ε
    linarith only [this]
  have V1 (k : ℕ) : 1094 ≤ V k := le_add_of_nonneg_right (by positivity)
  have Vp (k : ℕ) : 0 < V k := lt_of_lt_of_le (by norm_num) (V1 k)
  have lim : Tendsto (fun k => V k * (ε k)^θ) atTop (𝓝 0) := by
    have run := size.const_mul_atTop β0
    have base := (((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero d).comp run).const_mul
      (C*1094^θ/β^d)).add (((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).comp run).const_mul
      (1094*1094^θ))
    rw [mul_zero, mul_zero, add_zero] at base
    refine base.congr fun k => ?_
    have s₂ : (ε k)^θ = 1094^θ * exp (-(β * rung k)) := by
      unfold ε
      rw [Real.mul_rpow (by norm_num) ThermalBridge.fade_pos.le]
      congr 1
      unfold ThermalBridge.fade
      rw [← Real.exp_mul]
      congr 1
      unfold β
      ring
    rw [s₂]
    unfold V
    simp only [Function.comp_apply]
    have := pow_ne_zero d β0.ne'
    rw [mul_pow]
    field_simp
    ring
  obtain ⟨k₀,hk₀⟩ := (lim.eventually (ge_mem_nhds hη)).exists_forall_of_atTop
  refine ⟨k₀,fun k hk p small ext x hx => ?_⟩
  have wide : Extends p B r (V k) := fun c h₀ h₁ => by
    obtain ⟨F,dF,bF,eF⟩ := ext c h₀ h₁
    exact ⟨F,dF,fun z hz => (bF z hz).trans (le_add_of_nonneg_left (by norm_num)),eF⟩
  have go := sweep hr ha (ε0 k) ((ε1 k).trans (V1 k)) wide small N x hx.1 hx.2 (hx.2.trans reach)
  refine go.trans (le_trans ?_ (hk₀ k hk))
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (div_nonneg (ε0 k).le (Vp k).le)
    (div_le_self (ε0 k).le ((by norm_num : (1:ℝ) ≤ 1094).trans (V1 k))) θ0.le) (Vp k).le

structure Path (r a C : ℝ) (t₀ : ℕ) where
  Z : ℝ → ThermalBridge.Table
  tori : ∀ s ∈ Icc (0:ℝ) 1, Nonempty (Gromov.Quantum.Thermal.Tori (Z s))
  start : ∀ s, 0 ≤ s → s ≤ a → ThermalBridge.defect (Z s) t₀ ≤ 1/1000
  extend : ∀ k, Extends (fun s => ThermalBridge.pressure (Z s) (rung k)) 1 r (C*(rung k:ℝ)^4)

theorem path_passes {r a C : ℝ} {t₀ : ℕ} (hr : 0 < r) (ha : 0 < a) (ha' : a ≤ 1) (hC : 0 < C)
    (ht : 3 ≤ t₀) : ∃ t : ℕ, 3 ≤ t ∧ ∀ P : Path r a C t₀, Test (P.Z 1) t := by
  obtain ⟨k₀,h⟩ := travel (B := 1) 4 hr ha hC (by norm_num : (0:ℝ) < 3/2000) ht
  refine ⟨rung (k₀+t₀),rung_ge _,fun P => ?_⟩
  have long : 3*t₀ ≤ rung (k₀+t₀) := by
    have h₁ : t₀ ≤ 3^(k₀+t₀) := (Nat.le_add_left _ _).trans (Nat.lt_pow_self (by norm_num)).le
    unfold rung
    omega
  have go := h (k₀+t₀) (by omega) (fun s => ThermalBridge.pressure (P.Z s) (rung (k₀+t₀)))
    (fun s h₀ h₁ => by
      obtain ⟨p,q⟩ := ThermalBridge.pressure_fade (P.tori s ⟨h₀,h₁.trans ha'⟩).some ht
        (P.start s h₀ h₁) long
      rw [abs_of_nonneg p]
      exact q) (P.extend _) 1 ⟨zero_le_one,le_rfl⟩
  exact ThermalBridge.test (P.tori 1 ⟨zero_le_one,le_rfl⟩).some (rung_ge _)
    ((le_abs_self _).trans go)

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {ν : Measure G} [IsProbabilityMeasure ν] (A D : Action G)

def total (A : Action G) (n : ℕ) (U : Sites (2*n) (2*n) (2*n) (2*n) × Fin 4 → G) : ℝ :=
  energy A (shift (2*n) (2*n) (2*n) (2*n)) U

theorem total_cont (n : ℕ) : Continuous (total A n) := energy_cont A _

def partition (A D : Action G) (ν : Measure G) (n : ℕ) (z : ℂ) : ℂ :=
  ∫ U, Complex.exp (-(total A n U + z * total D n U))
    ∂links ν (Sites (2*n) (2*n) (2*n) (2*n) × Fin 4)

theorem partition_real (n : ℕ) (s : ℝ) :
    partition A D ν n s = (torus (A.along D s) ν (2*n) (2*n) (2*n) (2*n) : ℝ) := by
  unfold partition torus part
  refine Eq.trans ?_ integral_complex_ofReal
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  change Complex.exp (-((total A n U : ℂ) + (s:ℂ) * (total D n U : ℂ))) = ((Real.exp _ : ℝ) : ℂ)
  rw [energy_along]
  push_cast
  rfl

def load (M : ℝ) (n : ℕ) : ℝ := 12 * M * ((2*n : ℕ):ℝ)^4

variable {A D} in
theorem total_le {M : ℝ} (hM : A.Bound M) (n : ℕ) (U) : |total A n U| ≤ load M n := by
  refine (energy_abs A hM _ U).trans_eq ?_
  unfold load
  simp only [Sites, Fintype.card_prod, Fintype.card_fin]
  push_cast
  ring

variable {A D} in
theorem norm_weight {M : ℝ} (hA : A.Bound M) (hD : D.Bound M) (n : ℕ) (z : ℂ) (U) :
    ‖Complex.exp (-((total A n U : ℂ) + z * total D n U))‖ ≤ exp ((1+‖z‖) * load M n) := by
  rw [Complex.norm_exp, Real.exp_le_exp, Complex.neg_re, Complex.add_re, Complex.ofReal_re,
    Complex.re_mul_ofReal]
  have h := mul_le_mul (Complex.abs_re_le_norm z) (total_le hD n U) (abs_nonneg _) (norm_nonneg z)
  rw [← abs_mul] at h
  have h₁ := neg_le_abs (total A n U)
  have h₂ := neg_le_abs (z.re * total D n U)
  have h₃ := total_le hA n U
  linarith only [h,h₁,h₂,h₃]

variable {A D} in
theorem partition_bound {M : ℝ} (hA : A.Bound M) (hD : D.Bound M) (n : ℕ) (z : ℂ) :
    ‖partition A D ν n z‖ ≤ exp ((1+‖z‖) * load M n) := by
  refine (norm_integral_le_of_norm_le_const (C := exp ((1+‖z‖) * load M n))
    (Eventually.of_forall fun U => norm_weight hA hD n z U)).trans_eq ?_
  rw [probReal_univ, mul_one]

theorem partition_entire (n : ℕ) : Differentiable ℂ (partition A D ν n) := by
  intro z
  obtain ⟨M₁,_,h₁⟩ := A.bounded
  obtain ⟨M₂,_,h₂⟩ := D.bounded
  have hA : A.Bound (max M₁ M₂) :=
    ⟨fun g => (h₁.1 g).trans (le_max_left _ _),fun g => (h₁.2 g).trans (le_max_left _ _)⟩
  have hD : D.Bound (max M₁ M₂) :=
    ⟨fun g => (h₂.1 g).trans (le_max_right _ _),fun g => (h₂.2 g).trans (le_max_right _ _)⟩
  generalize max M₁ M₂ = M at hA hD
  have ca : Continuous fun U => (total A n U : ℂ) := Complex.continuous_ofReal.comp (total_cont A n)
  have cd : Continuous fun U => (total D n U : ℂ) := Complex.continuous_ofReal.comp (total_cont D n)
  let F (z : ℂ) (U : Sites (2*n) (2*n) (2*n) (2*n) × Fin 4 → G) : ℂ :=
    Complex.exp (-(total A n U + z * total D n U))
  let F' (z : ℂ) (U : Sites (2*n) (2*n) (2*n) (2*n) × Fin 4 → G) : ℂ :=
    Complex.exp (-(total A n U + z * total D n U)) * -(total D n U : ℂ)
  have cF (z : ℂ) : Continuous (F z) := (ca.add (continuous_const.mul cd)).neg.cexp
  have load0 : 0 ≤ load M n := (abs_nonneg _).trans (total_le hA n 1)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := links ν (Sites (2*n) (2*n) (2*n) (2*n) × Fin 4)) (F := F) (F' := F')
    (bound := fun _ => exp ((1+(‖z‖+1)) * load M n) * load M n)
    (ball_mem_nhds z one_pos) (Eventually.of_forall fun w => (cF w).aestronglyMeasurable)
    ((cF z).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((cF z).mul cd.neg).aestronglyMeasurable
    (Eventually.of_forall fun U w hw => by
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul ((norm_weight hA hD n w U).trans (Real.exp_le_exp.mpr ?_))
        (total_le hD n U) (abs_nonneg _) (exp_pos _).le
      refine mul_le_mul_of_nonneg_right ?_ load0
      rw [mem_ball, dist_eq_norm] at hw
      have := norm_sub_norm_le w z
      linarith only [this,hw])
    (integrable_const _)
    (Eventually.of_forall fun U w _ => by
      have d := (((hasDerivAt_id w).mul_const (total D n U : ℂ)).const_add (total A n U : ℂ)).neg.cexp
      simpa [F,F'] using d)
  exact h.2.differentiableAt

def ZeroFree (A D : Action G) (ν : Measure G) (B r : ℝ) (n : ℕ) : Prop :=
  ∀ c : ℝ, 0 ≤ c → c ≤ B → ∀ z ∈ ball (c:ℂ) r, partition A D ν n z ≠ 0

theorem torus_log {M : ℝ} (hM : A.Bound M) (a b c t : ℕ) :
    |log (torus A ν a b c t)| ≤ 12 * M * (a*b*c*t : ℕ) := by
  have h := torus_lipschitz (ν := ν) (Action.none G) A hM 1 0 a b c t
  have e₁ : torus ((Action.none G).along A 1) ν a b c t = torus A ν a b c t := by
    unfold torus part
    simp only [energy_along, energy_none, zero_add, one_mul]
  have e₀ : torus ((Action.none G).along A 0) ν a b c t = 1 := by
    unfold torus part
    simp [energy_along, energy_none]
  rwa [e₁, e₀, log_one, sub_zero, sub_zero, abs_one, one_mul] at h

variable {A D} in

theorem log_extends {M B r c : ℝ} (hA : A.Bound M) (hD : D.Bound M) (M0 : 0 < M) (hr : 0 < r)
    {n : ℕ} (hn : 0 < n) (free : ZeroFree A D ν B r n) (hc : 0 ≤ c) (hB : c ≤ B) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball (c:ℂ) (r/2)) ∧
      (∀ z ∈ ball (c:ℂ) (r/2), ‖g z‖ ≤ 5*(B+r+1)*load M n) ∧
      ∀ x : ℝ, |x-c| < r/2 → g x = log (torus (A.along D x) ν (2*n) (2*n) (2*n) (2*n)) := by
  have S0 : 0 < load M n := by
    unfold load
    positivity
  obtain ⟨g,dg,eg,bg⟩ := local_log (Z := partition A D ν n)
    (y := fun x => torus (A.along D x) ν (2*n) (2*n) (2*n) (2*n)) (S := load M n) (c := c) (r := r)
    (partition_entire A D n) (partition_real A D n) (fun x => torus_pos _ _ _ _ _) S0
    (partition_bound hA hD n) hr (free c hc hB)
  have half : ball (c:ℂ) (r/2) ⊆ ball (c:ℂ) r := ball_subset_ball (by linarith only [hr])
  refine ⟨g,dg.mono half,fun z hz => (bg z hz).trans ?_,fun x hx => eg x (by linarith only [hx,hr])⟩
  have l := torus_lipschitz (ν := ν) A D hD c 0 (2*n) (2*n) (2*n) (2*n)
  have l₀ := torus_log (ν := ν) A hA (2*n) (2*n) (2*n) (2*n)
  have e₀ : torus (A.along D 0) ν (2*n) (2*n) (2*n) (2*n) = torus A ν (2*n) (2*n) (2*n) (2*n) := by
    unfold torus part
    simp only [energy_along, zero_mul, add_zero]
  have e : 12*M*((2*n*(2*n)*(2*n)*(2*n) : ℕ):ℝ) = load M n := by
    unfold load
    push_cast
    ring
  rw [e₀, sub_zero, abs_of_nonneg hc, e] at l
  rw [e] at l₀
  have tri := abs_sub_abs_le_abs_sub (log (torus (A.along D c) ν (2*n) (2*n) (2*n) (2*n)))
    (log (torus A ν (2*n) (2*n) (2*n) (2*n)))
  rw [abs_of_nonneg hc]
  have h₁ := mul_le_mul_of_nonneg_right hB S0.le
  have h₂ : 0 ≤ r * load M n := by positivity
  linarith only [l,l₀,tri,h₁,h₂,S0]

def profile (A D : Action G) (ν : Measure G) (k : ℕ) (s : ℝ) : ℝ :=
  ThermalBridge.pressure (table (A.along D s) ν) (rung k)

variable {A D} in

theorem profile_extends {M B r : ℝ} (hA : A.Bound M) (hD : D.Bound M) (M0 : 0 < M) (hr : 0 < r)
    (k : ℕ) (free : ZeroFree A D ν B r (rung k)) (free' : ZeroFree A D ν B r (rung (k+1))) :
    Extends (profile A D ν k) B (r/2) (810*(B+r+1)*load M (rung k)) := by
  intro c hc hB
  have k0 : 0 < rung k := by have := rung_ge k; omega
  have next : rung (k+1) = 3*rung k := by unfold rung; ring
  obtain ⟨g,dg,bg,eg⟩ := log_extends hA hD M0 hr k0 free hc hB
  obtain ⟨h,dh,bh,eh⟩ := log_extends hA hD M0 hr (by omega : 0 < rung (k+1)) free' hc hB
  refine ⟨fun z => 81*g z - h z,(dg.const_mul _).sub dh,fun z hz => ?_,fun x hx => ?_⟩
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_ofNat]
    have l : load M (rung (k+1)) = 81*load M (rung k) := by
      unfold load
      rw [next]
      push_cast
      ring
    have b₂ := bh z hz
    rw [l] at b₂
    linarith only [bg z hz,b₂]
  · change 81*g x - h x = _
    rw [eg x hx, eh x hx, next]
    unfold profile ThermalBridge.pressure ThermalBridge.cube table
    push_cast
    rfl

variable [T2Space G] [ν.IsInvInvariant] [ν.IsOpenPosMeasure]

theorem passes_right {t : ℕ} (ht : 3 ≤ t) (pass : Test (table (A.along D 0) ν) t) (B : ℝ)
    {r : ℝ} (hr : 0 < r) : ∃ k₀ : ℕ, ∀ k ≥ k₀,
      ZeroFree A D ν B r (rung k) → ZeroFree A D ν B r (rung (k+1)) →
      ∀ s ∈ Icc 0 B, Test (table (A.along D s) ν) (rung k) := by
  by_cases hB : 0 ≤ B
  swap
  · exact ⟨0,fun _ _ _ _ s hs => absurd (hs.1.trans hs.2) hB⟩
  obtain ⟨M₁,m₁,h₁⟩ := A.bounded
  obtain ⟨M₂,_,h₂⟩ := D.bounded
  have hA : A.Bound (max M₁ M₂) :=
    ⟨fun g => (h₁.1 g).trans (le_max_left _ _),fun g => (h₁.2 g).trans (le_max_left _ _)⟩
  have hD : D.Bound (max M₁ M₂) :=
    ⟨fun g => (h₂.1 g).trans (le_max_right _ _),fun g => (h₂.2 g).trans (le_max_right _ _)⟩
  have M0 : 0 < max M₁ M₂ := one_pos.trans_le (m₁.trans (le_max_left _ _))
  generalize max M₁ M₂ = M at hA hD M0
  have t0 : (0:ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have a0 : 0 < 1/10^12 / (M * (t:ℝ)^4) := by positivity
  have C0 : 0 < 810*(B+r+1)*(12*M*2^4) := by positivity
  obtain ⟨k₀,h⟩ := travel (B := B) 4 (half_pos hr) a0 C0 (by norm_num : (0:ℝ) < 3/2000)
    (show 3 ≤ 4*t by omega)
  refine ⟨k₀+4*t,fun k hk free free' s hs => ?_⟩
  have long : 3*(4*t) ≤ rung k := by
    have e : 4*t ≤ 3^k := by
      have := (Nat.lt_pow_self (by norm_num : 1 < 3) (n := k)).le
      omega
    unfold rung
    omega
  refine ThermalBridge.test (exists_tori (ν := ν) (A.along D s)).some (rung_ge k)
    ((le_abs_self _).trans (h k (by omega) (profile A D ν k) (fun x x₀ hx => ?_) ?_ s hs))
  · have near := persists (ν := ν) A D hD (x := 0) (y := x) ht pass (by
      rw [sub_zero, abs_of_nonneg x₀]
      exact (le_div_iff₀ (by positivity)).mp hx)
    obtain ⟨p,q⟩ := ThermalBridge.pressure_fade (exists_tori (ν := ν) (A.along D x)).some
      (by omega : 3 ≤ 4*t) near long
    unfold profile
    rw [abs_of_nonneg p]
    exact q
  · have e := profile_extends hA hD M0 hr k free free'
    rwa [show 810*(B+r+1)*load M (rung k) = 810*(B+r+1)*(12*M*2^4)*(rung k:ℝ)^4 by
      unfold load
      push_cast
      ring] at e

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [BorelSpace G]
  [T2Space G] [IsProbabilityMeasure ν] [ν.IsInvInvariant] [ν.IsOpenPosMeasure] in

theorem table_shift (c σ s : ℝ) :
    table ((A.along D c).along (D.at σ) s) ν = table (A.along D (c+σ*s)) ν := by
  funext a b c t
  unfold table torus part
  simp only [energy_along, energy_at]
  congr 2
  funext U
  ring_nf

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [BorelSpace G]
  [T2Space G] [IsProbabilityMeasure ν] [ν.IsInvInvariant] [ν.IsOpenPosMeasure] in
theorem partition_shift (c σ : ℝ) (n : ℕ) (z : ℂ) :
    partition (A.along D c) (D.at σ) ν n z = partition A D ν n (c+σ*z) := by
  unfold partition total
  simp only [energy_along, energy_at]
  congr 1
  funext U
  push_cast
  ring_nf

theorem no_transition {B c : ℝ} (hc : c ∈ Icc 0 B) {t : ℕ} (ht : 3 ≤ t)
    (pass : Test (table (A.along D c) ν) t) {r : ℝ} (hr : 0 < r) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ZeroFree A D ν B r (rung k) → ZeroFree A D ν B r (rung (k+1)) →
      ∀ s ∈ Icc 0 B, Test (table (A.along D s) ν) (rung k) := by
  have shift_free (σ L : ℝ) (hσ : |σ| = 1) (hL : ∀ x, 0 ≤ x → x ≤ L → c+σ*x ∈ Icc 0 B) (n : ℕ)
      (free : ZeroFree A D ν B r n) : ZeroFree (A.along D c) (D.at σ) ν L r n := by
    intro x h₀ h₁ z hz
    rw [partition_shift]
    obtain ⟨p,q⟩ := hL x h₀ h₁
    refine free (c+σ*x) p q _ ?_
    rw [mem_ball, dist_eq_norm] at hz ⊢
    have e : ((c:ℂ)+σ*z) - ((c+σ*x : ℝ):ℂ) = σ*(z-x) := by
      push_cast
      ring
    rwa [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, hσ, one_mul]
  have base (σ : ℝ) : Test (table ((A.along D c).along (D.at σ) 0) ν) t := by
    rw [table_shift, mul_zero, add_zero]
    exact pass
  have right (x : ℝ) (h₀ : 0 ≤ x) (h₁ : x ≤ B-c) : c+1*x ∈ Icc 0 B :=
    ⟨by linarith only [hc.1,h₀],by linarith only [h₁]⟩
  have left (x : ℝ) (h₀ : 0 ≤ x) (h₁ : x ≤ c) : c+(-1)*x ∈ Icc 0 B :=
    ⟨by linarith only [h₁],by linarith only [hc.2,h₀]⟩
  obtain ⟨k₁,h₁⟩ := passes_right (ν := ν) (A.along D c) (D.at 1) ht (base 1) (B-c) hr
  obtain ⟨k₂,h₂⟩ := passes_right (ν := ν) (A.along D c) (D.at (-1)) ht (base (-1)) c hr
  refine ⟨max k₁ k₂,fun k hk free free' s hs => ?_⟩
  rcases le_total c s with le|le
  · have g := h₁ k ((le_max_left _ _).trans hk) (shift_free 1 _ abs_one right _ free)
      (shift_free 1 _ abs_one right _ free') (s-c) ⟨sub_nonneg.mpr le,by linarith only [hs.2]⟩
    rwa [table_shift, one_mul, add_sub_cancel] at g
  · have g := h₂ k ((le_max_right _ _).trans hk) (shift_free (-1) _ (by simp) left _ free)
      (shift_free (-1) _ (by simp) left _ free') (c-s) ⟨sub_nonneg.mpr le,by linarith only [hs.1]⟩
    rwa [table_shift, show c+(-1)*(c-s) = s by ring] at g

def Clear (A D : Action G) (ν : Measure G) : Prop :=
  ∃ r > 0, ∀ᶠ k in atTop, ZeroFree A D ν 1 r (rung k)

theorem Clear.rigid (h : Clear A D ν) {x y : ℝ} (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1)
    (rigid : Rigid (A.along D x) ν) : Rigid (A.along D y) ν := by
  obtain ⟨r,hr,free⟩ := h
  obtain ⟨t,ht,pass⟩ := rigid
  obtain ⟨k₀,go⟩ := no_transition (ν := ν) A D hx ht pass hr
  obtain ⟨k₁,far⟩ := free.exists_forall_of_atTop
  exact ⟨rung (max k₀ k₁),rung_ge _,go _ (le_max_left _ _) (far _ (le_max_right _ _))
    (far _ ((le_max_right _ _).trans (Nat.le_succ _))) y hy⟩

theorem zero_free_gap (B : ℝ) {r : ℝ} (hB : 0 ≤ B) (hr : 0 < r) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ZeroFree (Action.none G) A ν B r (rung k) →
      ZeroFree (Action.none G) A ν B r (rung (k+1)) →
      ∀ b ∈ Icc 0 B, ∀ n : ℕ, 3*rung k ≤ n →
        ∃ w L, Level (links ν (Cube (2*n) (2*n) (2*n) × Fin 3))
            (slab (A.at b) ν (shift₃ (2*n) (2*n) (2*n)) (2*rung k)) w L ∧
          ∀ u, Continuous u → dot (links ν _) w u = 0 →
            Growth (signal (links ν _)
              (slab (A.at b) ν (shift₃ (2*n) (2*n) (2*n)) (2*rung k)) L u) gain := by
  obtain ⟨t,ht,pass⟩ := zero_passes (ν := ν) A
  obtain ⟨k₀,h⟩ := no_transition (ν := ν) (Action.none G) A ⟨le_rfl,hB⟩ ht pass hr
  exact ⟨k₀,fun k hk free free' b hb n hn => one_box (A.at b) (rung_ge k) hn (h k hk free free' b hb)⟩

theorem soft_zeros {β r : ℝ} (hβ : 0 ≤ β) (hr : 0 < r) (soft : β ∉ Passes A ν) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ c : ℝ, 0 ≤ c ∧ c ≤ β ∧ ∃ z ∈ ball (c:ℂ) r,
      partition (Action.none G) A ν (rung k) z = 0 ∨
      partition (Action.none G) A ν (rung (k+1)) z = 0 := by
  obtain ⟨t,ht,pass⟩ := zero_passes (ν := ν) A
  obtain ⟨k₀,h⟩ := no_transition (ν := ν) (Action.none G) A ⟨le_rfl,hβ⟩ ht pass hr
  refine ⟨k₀,fun k hk => ?_⟩
  by_contra! no
  refine soft ⟨rung k,rung_ge k,h k hk ?_ ?_ β ⟨hβ,le_rfl⟩⟩
  · exact fun c h₀ h₁ z hz => (no c h₀ h₁ z hz).1
  · exact fun c h₀ h₁ z hz => (no c h₀ h₁ z hz).2

end YMMassGap.Torus
