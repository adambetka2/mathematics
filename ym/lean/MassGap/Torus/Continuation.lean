module

public import MassGap.Torus.Sector

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Real Topology Filter Metric
open Gromov.Quantum.ThermalScale YMMassGap.RigidityStep

namespace YMMassGap.Torus

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

structure Family (ν : Measure G) where
  A : ℝ → Action G
  φ : ℝ → ℝ
  F : ℕ → ℂ → ℂ
  value : ∀ k (x : ℝ), F k x = (exp (remainder (A x) ν (φ x) (rung k)) - 1 : ℝ)
  t : ℕ
  ht : 3 ≤ t
  a : ℝ
  ha : 0 < a
  start : ∀ x, 0 ≤ x → x ≤ a →
    Test (table (A x) ν) t ∧ Tendsto (remainder (A x) ν (φ x)) atTop (𝓝 0)

theorem rung_pos (k : ℕ) : (0:ℝ) < rung k := by
  exact_mod_cast (show 0 < rung k by have := rung_ge k; omega)

theorem rung_one (k : ℕ) : (1:ℝ) ≤ rung k := by
  exact_mod_cast (show 1 ≤ rung k by have := rung_ge k; omega)

theorem rung_nat : Tendsto rung atTop atTop := by
  refine tendsto_atTop_mono (fun k => ?_) tendsto_id
  exact (Nat.lt_pow_self (by norm_num : 1 < 3)).le.trans (Nat.le_mul_of_pos_left _ (by norm_num))

theorem rung_limit : Tendsto (fun k => (rung k:ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp rung_nat

variable {ν : Measure G}

def Family.Bounded (S : Family ν) (B : ℝ) : Prop :=
  ∃ r > 0, ∃ (C : ℝ) (d : ℕ), ∀ᶠ k in atTop, ∀ c : ℝ, 0 ≤ c → c ≤ B →
    DifferentiableOn ℂ (S.F k) (ball (c:ℂ) r) ∧
      ∀ z ∈ ball (c:ℂ) r, ‖S.F k z‖ ≤ C * (rung k:ℝ)^d

variable [IsProbabilityMeasure ν] [ν.IsInvInvariant] [ν.IsOpenPosMeasure] [T2Space G]

theorem settled {t : ℕ} (ht : 3 ≤ t) : ∃ k₁, ∀ k ≥ k₁, ∀ (A : Action G) (e : ℝ),
    Test (table A ν) t → Tendsto (remainder A ν e) atTop (𝓝 0) →
      |exp (remainder A ν e (rung k)) - 1| ≤ 27 * ThermalBridge.fade t (rung k) := by
  have thin := ((ThermalBridge.fade_limit ht).comp rung_nat).const_mul (27/2)
  rw [mul_zero] at thin
  obtain ⟨k₁,far⟩ := ((thin.eventually (ge_mem_nhds one_pos)).and
    (rung_nat.eventually_ge_atTop (3*t))).exists_forall_of_atTop
  refine ⟨k₁,fun k hk A e pass lim => ?_⟩
  obtain ⟨one,long⟩ := far k hk
  have b := remainder_bound A ht pass lim long
  have e := Real.abs_exp_sub_one_le (b.trans one)
  linarith only [e,b]

theorem Family.rigid (S : Family ν) {B : ℝ} (h : S.Bounded B) :
    ∃ t : ℕ, 3 ≤ t ∧ ∀ x ∈ Icc 0 B, Test (table (S.A x) ν) t ∧
      Tendsto (remainder (S.A x) ν (S.φ x)) atTop (𝓝 0) := by
  obtain ⟨r,hr,C,d,up⟩ := h
  have C0 : 0 < |C|+1 := by positivity
  let p (k : ℕ) (x : ℝ) : ℝ := exp (remainder (S.A x) ν (S.φ x) (rung k)) - 1
  obtain ⟨k₀,go⟩ := travel (B := B) d hr S.ha C0 (by norm_num : (0:ℝ) < 1/200000) S.ht
  obtain ⟨k₁,up⟩ := up.exists_forall_of_atTop
  obtain ⟨k₂,near⟩ := settled (ν := ν) (G := G) S.ht
  have small (x : ℝ) (hx : x ∈ Icc 0 B) (k : ℕ) (hk : max k₀ (max k₁ k₂) ≤ k) :
      |p k x| ≤ 1/200000 := by
    obtain ⟨h₀,h₁,h₂⟩ : k₀ ≤ k ∧ k₁ ≤ k ∧ k₂ ≤ k := by
      simpa only [max_le_iff] using hk
    refine go k h₀ (p k) (fun y y₀ hy => ?_) (fun c c₀ hc => ?_) x hx
    · obtain ⟨pass,lim⟩ := S.start y y₀ hy
      have b := near k h₂ _ _ pass lim
      have f0 := ThermalBridge.fade_pos (t := S.t) (n := rung k)
      change |exp _ - 1| ≤ _
      linarith only [b,f0]
    · obtain ⟨dF,bF⟩ := up k h₁ c c₀ hc
      refine ⟨S.F k,dF,fun z hz => (bF z hz).trans ?_,fun y _ => S.value k y⟩
      exact mul_le_mul_of_nonneg_right (by linarith only [le_abs_self C])
        (pow_nonneg (rung_pos k).le d)
  refine ⟨rung (max k₀ (max k₁ k₂)),rung_ge _,fun x hx => ?_⟩
  have test : Test (table (S.A x) ν) (rung (max k₀ (max k₁ k₂))) := by
    have s₁ := small_log (small x hx _ le_rfl)
    have s₂ := small_log (small x hx _ (Nat.le_succ _))
    rw [Nat.succ_eq_add_one, show rung (max k₀ (max k₁ k₂) + 1) = 3*rung (max k₀ (max k₁ k₂)) by
      unfold rung; ring] at s₂
    exact test_of_remainder _ (rung_ge _) (S.φ x) (le_of_abs_le s₁)
      (by linarith only [neg_le_of_abs_le s₂])
  refine ⟨test,?_⟩

  obtain ⟨e,he⟩ := (rigid_iff (S.A x)).mp ⟨_,rung_ge _,test⟩
  have same : e = S.φ x := by
    by_contra ne
    have pos : 0 < |e-S.φ x| := abs_pos.mpr (sub_ne_zero.mpr ne)
    have big := ((tendsto_pow_atTop (by norm_num : (4:ℕ) ≠ 0)).comp
      rung_limit).const_mul_atTop pos
    obtain ⟨k,⟨h₁,h₂⟩,h₃⟩ := (((big.eventually_gt_atTop 2).and
      (((he.comp rung_nat).abs).eventually (gt_mem_nhds (by simp : |(0:ℝ)| < 1)))).and
      (eventually_ge_atTop (max k₀ (max k₁ k₂)))).exists
    have s := small_log (small x hx k h₃)
    have id : remainder (S.A x) ν (S.φ x) (rung k) - remainder (S.A x) ν e (rung k) =
        (e-S.φ x) * (rung k:ℝ)^4 := by
      unfold remainder
      ring
    have tri := abs_sub (remainder (S.A x) ν (S.φ x) (rung k)) (remainder (S.A x) ν e (rung k))
    rw [id, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (rung k:ℝ)^4)] at tri
    change |e-S.φ x| * (rung k:ℝ)^4 > 2 at h₁
    change |remainder (S.A x) ν e (rung k)| < 1 at h₂
    linarith only [h₁,h₂,s,tri]
  exact same ▸ he

omit [ν.IsInvInvariant] [ν.IsOpenPosMeasure] [T2Space G] in
theorem partition_value (A D : Action G) {f g : ℂ → ℂ} {φ γ : ℝ → ℝ} (hg : ∀ x : ℝ, g x = γ x)
    (hf : ∀ x : ℝ, f x = φ x) (n : ℕ) (x : ℝ) :
    partition A D ν n (g x) * Complex.exp (-(f x * (n:ℂ)^4)) - 1 =
      (exp (remainder (A.along D (γ x)) ν (φ x) n) - 1 : ℝ) := by
  rw [hg, partition_real, hf]
  unfold remainder
  rw [exp_sub, exp_log (torus_pos _ _ _ _ _), div_eq_mul_inv, ← Real.exp_neg]
  push_cast
  rfl

def running (A D : Action G) (f g : ℂ → ℂ) (φ γ : ℝ → ℝ) (hg : ∀ x : ℝ, g x = γ x)
    (hf : ∀ x : ℝ, f x = φ x) {t : ℕ} (ht : 3 ≤ t) {a : ℝ} (ha : 0 < a)
    (start : ∀ x, 0 ≤ x → x ≤ a → Test (table (A.along D (γ x)) ν) t ∧
      Tendsto (remainder (A.along D (γ x)) ν (φ x)) atTop (𝓝 0)) : Family ν where
  A x := A.along D (γ x)
  φ := φ
  F k z := partition A D ν (rung k) (g z) * Complex.exp (-(f z * (rung k:ℂ)^4)) - 1
  value k x := partition_value A D hg hf (rung k) x
  t := t
  ht := ht
  a := a
  ha := ha
  start := start

theorem linear_start (A D : Action G) {φ : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (start : ∀ x, 0 ≤ x → x ≤ a → Tendsto (remainder (A.along D x) ν (φ x)) atTop (𝓝 0)) :
    ∃ t : ℕ, 3 ≤ t ∧ ∃ b > 0, ∀ x, 0 ≤ x → x ≤ b → Test (table (A.along D x) ν) t ∧
      Tendsto (remainder (A.along D x) ν (φ x)) atTop (𝓝 0) := by
  obtain ⟨t,ht,pass⟩ := (rigid_iff (A.along D 0)).mpr ⟨_,start 0 le_rfl ha.le⟩
  obtain ⟨M,M1,hM⟩ := D.bounded
  have M0 : 0 < M := one_pos.trans_le M1
  have t0 : (0:ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  refine ⟨4*t,by omega,min a (1/10^12 / (M * (t:ℝ)^4)),lt_min ha (by positivity),
    fun x x₀ hx => ⟨?_,start x x₀ (hx.trans (min_le_left _ _))⟩⟩
  refine persists (ν := ν) A D hM (x := 0) (y := x) ht pass ?_
  rw [sub_zero, abs_of_nonneg x₀]
  exact (le_div_iff₀ (by positivity)).mp (hx.trans (min_le_right _ _))

end YMMassGap.Torus
