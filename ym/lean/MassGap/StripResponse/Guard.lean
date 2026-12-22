module

public import MassGap.StripResponse.Critical
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RealDeriv

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Real Topology Filter Metric
open Gromov.Quantum.ThermalScale YMMassGap.RigidityStep YMMassGap.Torus

namespace YMMassGap.StripResponse

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {ν : Measure G} [IsProbabilityMeasure ν] (A : Action G)

def quotient (A : Action G) (ν : Measure G) (k : ℕ) (z : ℂ) : ℂ :=
  partition (Action.none G) A ν (rung k) z ^ 81 /
    partition (Action.none G) A ν (rung (k+1)) z

theorem exp_reading (k : ℕ) (b : ℝ) : exp (reading A ν k b) =
    torus (A.at b) ν (2*rung k) (2*rung k) (2*rung k) (2*rung k) ^ 81 /
      torus (A.at b) ν (2*rung (k+1)) (2*rung (k+1)) (2*rung (k+1)) (2*rung (k+1)) := by
  have next : rung (k+1) = 3*rung k := by unfold rung; ring
  have p₁ := torus_pos (ν := ν) (A.at b) (2*rung k) (2*rung k) (2*rung k) (2*rung k)
  have p₂ := torus_pos (ν := ν) (A.at b) (2*(3*rung k)) (2*(3*rung k)) (2*(3*rung k))
    (2*(3*rung k))
  rw [next]
  unfold Torus.reading ThermalBridge.pressure ThermalBridge.cube table
  rw [exp_sub, exp_log p₂]
  congr 1
  have h := Real.exp_natCast_mul 81
    (log (torus (A.at b) ν (2*rung k) (2*rung k) (2*rung k) (2*rung k)))
  rw [exp_log p₁] at h
  exact_mod_cast h

theorem quotient_real (k : ℕ) (b : ℝ) :
    quotient A ν k b = (exp (reading A ν k b) : ℝ) := by
  unfold quotient
  rw [partition_real, partition_real, exp_reading]
  push_cast
  rfl

theorem quotient_differentiable (k : ℕ) {z : ℂ}
    (h : partition (Action.none G) A ν (rung (k+1)) z ≠ 0) :
    DifferentiableAt ℂ (quotient A ν k) z :=
  ((partition_entire (ν := ν) (Action.none G) A (rung k) z).pow 81).div
    (partition_entire (ν := ν) (Action.none G) A (rung (k+1)) z) h

theorem reading_slope {k : ℕ} {b ρ a : ℝ} (hρ : 0 < ρ) (h₀ : 0 ≤ reading A ν k b)
    (free : ∀ z ∈ closedBall (b:ℂ) ρ, partition (Action.none G) A ν (rung (k+1)) z ≠ 0)
    (bound : ∀ z ∈ closedBall (b:ℂ) ρ, ‖partition (Action.none G) A ν (rung k) z‖^81 ≤
      a * ‖partition (Action.none G) A ν (rung (k+1)) z‖) :
    ∃ s, HasDerivAt (reading A ν k) s b ∧ s ≤ a/ρ := by
  have on : DifferentiableOn ℂ (quotient A ν k) (closedBall (b:ℂ) ρ) :=
    fun z hz => (quotient_differentiable A k (free z hz)).differentiableWithinAt
  have small (z : ℂ) (hz : z ∈ sphere (b:ℂ) ρ) : ‖quotient A ν k z‖ ≤ a := by
    have m := sphere_subset_closedBall hz
    unfold quotient
    rw [norm_div, norm_pow, div_le_iff₀ (norm_pos_iff.mpr (free z m))]
    exact bound z m
  have cauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ
    (on.diffContOnCl_ball subset_rfl) small
  have dq : HasDerivAt (quotient A ν k) (deriv (quotient A ν k) (b:ℂ)) (b:ℂ) :=
    (quotient_differentiable A k (free _ (mem_closedBall_self hρ.le))).hasDerivAt
  have re := dq.real_of_complex
  have val (x : ℝ) : (quotient A ν k (x:ℂ)).re = exp (reading A ν k x) := by
    rw [quotient_real, Complex.ofReal_re]
  have same : reading A ν k = fun x : ℝ => log ((quotient A ν k (x:ℂ)).re) := by
    funext x
    rw [val, log_exp]
  have dl := re.log (by rw [val]; exact (exp_pos _).ne')
  rw [← same, val] at dl
  refine ⟨_,dl,?_⟩
  have one : 1 ≤ exp (reading A ν k b) := one_le_exp h₀
  have top : (deriv (quotient A ν k) (b:ℂ)).re ≤ a/ρ :=
    (Complex.re_le_norm _).trans cauchy
  have nn : 0 ≤ a/ρ := (norm_nonneg _).trans cauchy
  rw [div_le_iff₀ (exp_pos _)]
  nlinarith only [one,top,nn]

variable [T2Space G] [ν.IsInvInvariant] [ν.IsOpenPosMeasure]

def Guarded (A : Action G) (ν : Measure G) (B : ℝ) (ρ a : ℕ → ℝ) : Prop :=
  ∀ k (b : ℝ), 0 ≤ b → b ≤ B → 1/2000 < reading A ν k b → reading A ν k b ≤ 3/2000 →
    ∀ z ∈ closedBall (b:ℂ) (ρ k),
      partition (Action.none G) A ν (rung (k+1)) z ≠ 0 ∧
        ‖partition (Action.none G) A ν (rung k) z‖^81 ≤
          a k * ‖partition (Action.none G) A ν (rung (k+1)) z‖

theorem Guarded.corridor {B : ℝ} {ρ a : ℕ → ℝ} (hρ : ∀ k, 0 < ρ k) (ha : ∀ k, 0 ≤ a k)
    (h : Guarded A ν B ρ a) : (ofAction A ν).Corridor B fun k => a k / ρ k := by
  refine corridor_of_slopes A (fun k => div_nonneg (ha k) (hρ k).le)
    fun k z hz hB lo hi => ?_
  have g := h k z hz hB lo hi
  exact reading_slope A (hρ k) (by linarith only [lo])
    (fun w hw => (g w hw).1) fun w hw => (g w hw).2

theorem guarded_no_soft {B : ℝ} {ρ a : ℕ → ℝ} (hρ : ∀ k, 0 < ρ k) (ha : ∀ k, 0 < a k)
    (div : ¬ Summable fun k => ρ k / a k) (h : Guarded A ν B ρ a) {b : ℝ}
    (hb : b ∈ Icc 0 B) : b ∈ Torus.Passes A ν := by
  refine gauge_no_soft A (fun k => div_pos (ha k) (hρ k)) ?_
    (h.corridor A hρ fun k => (ha k).le) hb
  have e : (fun k => 1/(a k / ρ k)) = fun k => ρ k / a k := by
    funext k
    rw [one_div_div]
  rwa [e]

theorem guarded_log {B r a : ℝ} (hr : 0 < r) (ha : 0 < a)
    (h : Guarded A ν B (fun k => r/(k+1)) fun _ => a) {b : ℝ} (hb : b ∈ Icc 0 B) :
    b ∈ Torus.Passes A ν := by
  refine guarded_no_soft A (fun k => by positivity) (fun _ => ha) ?_ h hb
  intro s
  have g := s.mul_left (a/r)
  have e : (fun k : ℕ => a/r * (r/((k:ℝ)+1)/a)) = fun k : ℕ => 1/((k:ℝ)+1) := by
    funext k
    field_simp
  rw [e] at g
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp (by exact_mod_cast g))

omit [IsProbabilityMeasure ν] [T2Space G] [ν.IsInvInvariant] [ν.IsOpenPosMeasure] in

theorem volume_cancel (w : ℂ) (k : ℕ) :
    Complex.exp (-(w * (rung k:ℂ)^4))^81 = Complex.exp (-(w * (rung (k+1):ℂ)^4)) := by
  have next : ((rung (k+1) : ℕ) : ℂ) = 3 * (rung k : ℂ) := by
    unfold rung
    push_cast
    ring
  rw [← Complex.exp_natCast_mul, next]
  congr 1
  push_cast
  ring

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [BorelSpace G]
  [IsProbabilityMeasure ν] [T2Space G] [ν.IsInvInvariant] [ν.IsOpenPosMeasure] in

theorem quotient_normalized (f : ℂ → ℂ) (k : ℕ) (z : ℂ) :
    quotient A ν k z =
      (partition (Action.none G) A ν (rung k) z * Complex.exp (-(f z * (rung k:ℂ)^4)))^81 /
        (partition (Action.none G) A ν (rung (k+1)) z *
          Complex.exp (-(f z * (rung (k+1):ℂ)^4))) := by
  unfold quotient
  rw [mul_pow, volume_cancel, mul_div_mul_right _ _ (Complex.exp_ne_zero _)]

theorem ratio_bound {P P' E E' : ℂ} {δ : ℝ} (hδ : δ < 1) (hE : E^81 = E')
    (h₁ : ‖P * E - 1‖ ≤ δ) (h₂ : ‖P' * E' - 1‖ ≤ δ) :
    P' ≠ 0 ∧ ‖P‖^81 ≤ (1+δ)^81/(1-δ) * ‖P'‖ := by
  have up : ‖P * E‖ ≤ 1 + δ := by
    have t := norm_add_le (P * E - 1) 1
    rw [sub_add_cancel, norm_one] at t
    linarith only [t,h₁]
  have dn : 1 - δ ≤ ‖P' * E'‖ := by
    have t := norm_sub_le (P' * E') (P' * E' - 1)
    rw [sub_sub_cancel, norm_one] at t
    linarith only [t,h₂]
  have ne : P' ≠ 0 := fun z => by
    rw [z, zero_mul, norm_zero] at dn
    linarith only [dn,hδ]
  refine ⟨ne,?_⟩
  have a : ‖P‖^81 * ‖E'‖ ≤ (1+δ)^81 := by
    rw [← hE, norm_pow, ← mul_pow, ← norm_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) up 81
  rw [norm_mul] at dn
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith only [hδ])]
  calc
    ‖P‖^81 * (1-δ) ≤ ‖P‖^81 * (‖P'‖ * ‖E'‖) :=
      mul_le_mul_of_nonneg_left dn (by positivity)
    _ = ‖P‖^81 * ‖E'‖ * ‖P'‖ := by ring
    _ ≤ (1+δ)^81 * ‖P'‖ := mul_le_mul_of_nonneg_right a (norm_nonneg _)

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [BorelSpace G]
  [IsProbabilityMeasure ν] [T2Space G] [ν.IsInvInvariant] [ν.IsOpenPosMeasure] in

theorem guarded_of_normalized {B δ : ℝ} {ρ : ℕ → ℝ} (f : ℂ → ℂ) (hδ : δ < 1)
    (h : ∀ k (b : ℝ), 0 ≤ b → b ≤ B → 1/2000 < reading A ν k b → reading A ν k b ≤ 3/2000 →
      ∀ z ∈ closedBall (b:ℂ) (ρ k),
        ‖partition (Action.none G) A ν (rung k) z *
          Complex.exp (-(f z * (rung k:ℂ)^4)) - 1‖ ≤ δ ∧
        ‖partition (Action.none G) A ν (rung (k+1)) z *
          Complex.exp (-(f z * (rung (k+1):ℂ)^4)) - 1‖ ≤ δ) :
    Guarded A ν B ρ fun _ => (1+δ)^81/(1-δ) := by
  intro k b hb hB lo hi z hz
  obtain ⟨h₁,h₂⟩ := h k b hb hB lo hi z hz
  exact ratio_bound hδ (volume_cancel (f z) k) h₁ h₂

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [BorelSpace G]
  [IsProbabilityMeasure ν] [T2Space G] [ν.IsInvInvariant] [ν.IsOpenPosMeasure] in

theorem partition_none (n : ℕ) (w : ℂ) : partition (Action.none G) A ν n w =
    ∫ U, Complex.exp (-(w * (Torus.total A n U : ℂ)))
      ∂links ν (Sites (2*n) (2*n) (2*n) (2*n) × Fin 4) := by
  unfold partition
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  have z0 : Torus.total (Action.none G) n U = 0 := energy_none _ U
  simp only [z0, Complex.ofReal_zero, zero_add]

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [BorelSpace G]
  [IsProbabilityMeasure ν] [T2Space G] [ν.IsInvInvariant] [ν.IsOpenPosMeasure] in

theorem partition_le_real (n : ℕ) (z : ℂ) :
    ‖partition (Action.none G) A ν n z‖ ≤ torus (A.at z.re) ν (2*n) (2*n) (2*n) (2*n) := by
  rw [partition_none, torus_at]
  refine (norm_integral_le_integral_norm _).trans_eq
    (integral_congr_ae (Eventually.of_forall fun U => ?_))
  change ‖Complex.exp (-(z * (Torus.total A n U : ℂ)))‖ = exp (-(z.re * Torus.total A n U))
  rw [Complex.norm_exp]
  congr 1
  simp

omit [T2Space G] [ν.IsInvInvariant] [ν.IsOpenPosMeasure] in

theorem partition_near {M : ℝ} (hM : A.Bound M) (n : ℕ) {b ρ : ℝ} {z : ℂ}
    (hz : z ∈ closedBall (b:ℂ) ρ) (small : ρ * load M n ≤ 1) :
    ‖partition (Action.none G) A ν n z - (torus (A.at b) ν (2*n) (2*n) (2*n) (2*n) : ℝ)‖ ≤
      2 * (ρ * load M n) * torus (A.at b) ν (2*n) (2*n) (2*n) (2*n) := by
  have hzb : ‖z - b‖ ≤ ρ := by rwa [mem_closedBall, dist_eq_norm] at hz
  have ce : Continuous (Torus.total A n) := total_cont A n
  have cc : Continuous fun U => (Torus.total A n U : ℂ) := Complex.continuous_ofReal.comp ce
  have cF (w : ℂ) : Continuous fun U => Complex.exp (-(w * (Torus.total A n U : ℂ))) :=
    (continuous_const.mul cc).neg.cexp
  have int (w : ℂ) : Integrable (fun U => Complex.exp (-(w * (Torus.total A n U : ℂ))))
      (links ν (Sites (2*n) (2*n) (2*n) (2*n) × Fin 4)) :=
    (cF w).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have real : ((torus (A.at b) ν (2*n) (2*n) (2*n) (2*n) : ℝ) : ℂ) =
      partition (Action.none G) A ν n (b:ℂ) := (partition_real (Action.none G) A n b).symm
  rw [real, partition_none A n z, partition_none A n (b:ℂ), ← integral_sub (int z) (int b),
    torus_at A n b,
    ← integral_const_mul]
  refine norm_integral_le_of_norm_le ?_ (Eventually.of_forall fun U => ?_)
  · exact ((continuous_const.mul ce).neg.rexp.const_mul _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · have split : Complex.exp (-(z * (Torus.total A n U : ℂ))) -
          Complex.exp (-((b:ℂ) * (Torus.total A n U : ℂ))) =
        Complex.exp (-((b:ℂ) * (Torus.total A n U : ℂ))) *
          (Complex.exp (-((z - b) * (Torus.total A n U : ℂ))) - 1) := by
      rw [mul_sub, mul_one, ← Complex.exp_add]
      congr 2
      ring
    have nb : ‖Complex.exp (-((b:ℂ) * (Torus.total A n U : ℂ)))‖ =
        exp (-(b * Torus.total A n U)) := by
      rw [Complex.norm_exp]
      congr 1
      simp
    have nu : ‖-((z - b) * (Torus.total A n U : ℂ))‖ ≤ ρ * load M n := by
      rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul hzb (total_le hM n U) (abs_nonneg _) ((norm_nonneg _).trans hzb)
    have ex := Complex.norm_exp_sub_one_le (nu.trans small)
    rw [split, norm_mul, nb]
    have m := mul_le_mul_of_nonneg_left (ex.trans (mul_le_mul_of_nonneg_left nu zero_le_two))
      (exp_pos (-(b * Torus.total A n U))).le
    linarith only [m]

theorem load_pos {M : ℝ} (M0 : 0 < M) (k : ℕ) : 0 < load M (rung k) := by
  have r0 : (0:ℝ) < rung k := by
    have := rung_ge k
    exact_mod_cast (by omega : 0 < rung k)
  unfold load
  push_cast
  positivity

omit [T2Space G] [ν.IsInvInvariant] [ν.IsOpenPosMeasure] in

theorem guarded_trivial {M : ℝ} (M0 : 0 < M) (hM : A.Bound M) (B : ℝ) :
    Guarded A ν B (fun k => 1/(200 * load M (rung (k+1)))) fun _ => 2 := by
  intro k b _ _ _ hi z hz
  have hz' : z ∈ closedBall (b:ℂ) (1/(200 * load M (rung (k+1)))) := hz
  have next : rung (k+1) = 3*rung k := by unfold rung; ring
  have L0 := load_pos M0 k
  have L' : load M (rung (k+1)) = 81 * load M (rung k) := by
    unfold load
    rw [next]
    push_cast
    ring
  have s' : 1/(200 * load M (rung (k+1))) * load M (rung (k+1)) = 1/200 := by
    rw [L']
    field_simp
  have s : 1/(200 * load M (rung (k+1))) * load M (rung k) = 1/16200 := by
    rw [L']
    field_simp
    norm_num
  have near' := partition_near (ν := ν) A hM (rung (k+1)) hz' (by rw [s']; norm_num)
  have near := partition_near (ν := ν) A hM (rung k) hz' (by rw [s]; norm_num)
  rw [s'] at near'
  rw [s] at near
  have er := exp_reading (ν := ν) A k b
  obtain ⟨Z,hZ⟩ : ∃ Z, Z = torus (A.at b) ν (2*rung k) (2*rung k) (2*rung k) (2*rung k) :=
    ⟨_,rfl⟩
  obtain ⟨Z',hZ'⟩ : ∃ Z', Z' = torus (A.at b) ν (2*rung (k+1)) (2*rung (k+1)) (2*rung (k+1))
    (2*rung (k+1)) := ⟨_,rfl⟩
  have Zp : 0 < Z := hZ ▸ torus_pos _ _ _ _ _
  have Zp' : 0 < Z' := hZ' ▸ torus_pos _ _ _ _ _
  rw [← hZ] at near
  rw [← hZ'] at near'
  rw [← hZ, ← hZ'] at er
  have low : 99/100 * Z' ≤ ‖partition (Action.none G) A ν (rung (k+1)) z‖ := by
    have t := norm_sub_le (partition (Action.none G) A ν (rung (k+1)) z)
      (partition (Action.none G) A ν (rung (k+1)) z - ((Z':ℝ):ℂ))
    rw [sub_sub_cancel, Complex.norm_real, Real.norm_of_nonneg Zp'.le] at t
    linarith only [t,near']
  have high : ‖partition (Action.none G) A ν (rung k) z‖ ≤ (1/8100 + 1) * Z := by
    have t := norm_add_le (partition (Action.none G) A ν (rung k) z - ((Z:ℝ):ℂ)) ((Z:ℝ):ℂ)
    rw [sub_add_cancel, Complex.norm_real, Real.norm_of_nonneg Zp.le] at t
    linarith only [t,near]
  refine ⟨fun e => ?_,?_⟩
  · rw [e, norm_zero] at low
    linarith only [low,Zp']
  · change ‖partition (Action.none G) A ν (rung k) z‖^81 ≤
      2 * ‖partition (Action.none G) A ν (rung (k+1)) z‖
    have p₁ : (1/8100 + 1 : ℝ)^81 ≤ exp (1/100) := by
      have h := pow_le_pow_left₀ (by norm_num) (Real.add_one_le_exp (1/8100 : ℝ)) 81
      rw [← Real.exp_natCast_mul] at h
      have e : ((81:ℕ):ℝ) * (1/8100) = 1/100 := by norm_num
      rwa [e] at h
    have p₂ : exp (1/100) * exp (reading A ν k b) ≤ 2000/1977 := by
      rw [← exp_add]
      have m : exp (1/100 + reading A ν k b) ≤ exp (23/2000) :=
        exp_le_exp.mpr (by linarith only [hi])
      have g := Real.add_one_le_exp (-(23/2000:ℝ))
      rw [exp_neg] at g
      have q := mul_le_mul_of_nonneg_left g (exp_pos (23/2000:ℝ)).le
      rw [mul_inv_cancel₀ (exp_pos _).ne'] at q
      linarith only [m,q]
    have zz : Z^81 = exp (reading A ν k b) * Z' := by
      rw [er, div_mul_cancel₀ _ Zp'.ne']
    calc
      ‖partition (Action.none G) A ν (rung k) z‖^81 ≤ ((1/8100 + 1) * Z)^81 :=
        pow_le_pow_left₀ (norm_nonneg _) high 81
      _ = (1/8100 + 1)^81 * Z^81 := mul_pow _ _ _
      _ ≤ exp (1/100) * Z^81 := mul_le_mul_of_nonneg_right p₁ (by positivity)
      _ = exp (1/100) * exp (reading A ν k b) * Z' := by rw [zz]; ring
      _ ≤ 2000/1977 * Z' := mul_le_mul_of_nonneg_right p₂ Zp'.le
      _ ≤ 2 * (99/100 * Z') := by linarith only [Zp']
      _ ≤ 2 * ‖partition (Action.none G) A ν (rung (k+1)) z‖ := by linarith only [low]

theorem gauge_guard_iff {B : ℝ} : (∀ b ∈ Icc 0 B, b ∈ Torus.Passes A ν) ↔
    ∃ ρ a : ℕ → ℝ, (∀ k, 0 < ρ k) ∧ (∀ k, 0 < a k) ∧ (¬ Summable fun k => ρ k / a k) ∧
      Guarded A ν B ρ a := by
  constructor
  · intro all
    obtain ⟨M,M1,hM⟩ := A.bounded
    have M0 : 0 < M := one_pos.trans_le M1
    obtain ⟨K,cold⟩ := (ofAction A ν).uniform fun b hb => (passes_iff A b).mp (all b hb)
    let ρ (k : ℕ) : ℝ := if k < K then 1/(200 * load M (rung (k+1))) else 1
    have late (k : ℕ) (hk : K ≤ k) : ρ k = 1 := ite_eq_right (not_lt.mpr hk)
    refine ⟨ρ,fun _ => 2,fun k => ?_,fun _ => two_pos,fun s => ?_,
      fun k b hb hB lo hi z hz => ?_⟩
    · by_cases h : k < K
      · have e : ρ k = 1/(200 * load M (rung (k+1))) := ite_eq_left h
        have := load_pos M0 (k+1)
        rw [e]
        positivity
      · rw [late k (not_lt.mp h)]
        exact one_pos
    · have ev : (fun _ : ℕ => (1/2:ℝ)) =ᶠ[atTop] fun k => ρ k / 2 := by
        filter_upwards [eventually_ge_atTop K] with k hk
        rw [late k hk]
      exact (by norm_num : (1/2:ℝ) ≠ 0)
        (tendsto_nhds_unique (tendsto_const_nhds.congr' ev) s.tendsto_atTop_zero)
    · by_cases h : k < K
      · have e : ρ k = 1/(200 * load M (rung (k+1))) := ite_eq_left h
        rw [e] at hz
        exact guarded_trivial A M0 hM B k b hb hB lo hi z hz
      · have c : reading A ν k b ≤ 1/2000 := cold k (not_lt.mp h) b ⟨hb,hB⟩
        exact absurd lo (not_lt.mpr c)
  · rintro ⟨ρ,a,hρ,ha,div,h⟩ b hb
    exact guarded_no_soft A hρ ha div h hb

end YMMassGap.StripResponse
