module

public import MassGap.RouteAssembly.VarianceBound
public import MassGap.StripResponse.Endpoint
public import MassGap.QuantumRigidity.GTGRigidityFlexibility

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped BigOperators RealInnerProductSpace
open MeasureTheory Set Real Topology Filter Metric Finset
open YMMassGap.ContinuumTarget YMMassGap.Torus YMMassGap.StripResponse
open YMMassGap.MasterAssembly.VarianceShield

namespace YMMassGap.QuantumRigidity.ComplexFlowShield

section ContourShield

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem complex_contour_variance_bound
    (A Θ : Ω → ℝ) (θ₀ : ℝ)
    (hC : Integrable (fun ω => Complex.exp ((A ω : ℂ) + Complex.I * (Θ ω : ℂ))) μ)
    (hCos : Integrable (fun ω => Real.exp (A ω) * Real.cos (Θ ω - θ₀)) μ)
    (hLow : Integrable (fun ω => Real.exp (A ω) * (1 - (Θ ω - θ₀) ^ 2 / 2)) μ) :
    (∫ ω, Real.exp (A ω) * (1 - (Θ ω - θ₀) ^ 2 / 2) ∂μ) ≤
      ‖∫ ω, Complex.exp ((A ω : ℂ) + Complex.I * (Θ ω : ℂ)) ∂μ‖ := by
  let Z : ℂ := ∫ ω, Complex.exp ((A ω : ℂ) + Complex.I * (Θ ω : ℂ)) ∂μ
  let phase : ℂ := Complex.exp (-(Complex.I * (θ₀ : ℂ)))
  have hphase_norm : ‖phase‖ = 1 := by
    dsimp only [phase]
    rw [Complex.norm_exp]
    simp
  have hre_le : (phase * Z).re ≤ ‖Z‖ := by
    calc
      (phase * Z).re ≤ ‖phase * Z‖ := Complex.re_le_norm _
      _ = ‖phase‖ * ‖Z‖ := norm_mul _ _
      _ = ‖Z‖ := by rw [hphase_norm, one_mul]
  have hre_eq : (phase * Z).re = ∫ ω, Real.exp (A ω) * Real.cos (Θ ω - θ₀) ∂μ := by
    dsimp only [Z]
    rw [← integral_const_mul]
    have hre_map := (Complex.reCLM.integral_comp_comm (hC.const_mul phase)).symm
    refine hre_map.trans (integral_congr_ae (Eventually.of_forall fun ω => ?_))
    change (phase * Complex.exp ((A ω : ℂ) + Complex.I * (Θ ω : ℂ))).re = _
    dsimp only [phase]
    rw [← Complex.exp_add, Complex.exp_re]
    have hre_arg : (-(Complex.I * (θ₀ : ℂ)) + ((A ω : ℂ) + Complex.I * (Θ ω : ℂ))).re = A ω := by
      simp
    have him_arg :
        (-(Complex.I * (θ₀ : ℂ)) + ((A ω : ℂ) + Complex.I * (Θ ω : ℂ))).im = Θ ω - θ₀ := by
      simp
      ring
    rw [hre_arg, him_arg]
  have hlow_le :
      (∫ ω, Real.exp (A ω) * (1 - (Θ ω - θ₀) ^ 2 / 2) ∂μ) ≤
        ∫ ω, Real.exp (A ω) * Real.cos (Θ ω - θ₀) ∂μ := by
    refine integral_mono hLow hCos fun ω => ?_
    exact mul_le_mul_of_nonneg_left (one_sub_sq_div_two_le_cos (Θ ω - θ₀)) (Real.exp_pos _).le
  exact hlow_le.trans (hre_eq.symm.le.trans hre_le)

theorem complex_contour_tilted_bound
    (A Θ : Ω → ℝ) (θ₀ : ℝ)
    (hC : Integrable (fun ω => Complex.exp ((A ω : ℂ) + Complex.I * (Θ ω : ℂ))) μ)
    (hCos : Integrable (fun ω => Real.exp (A ω) * Real.cos (Θ ω - θ₀)) μ)
    (hExp : Integrable (fun ω => Real.exp (A ω)) μ)
    (hSq : Integrable (fun ω => Real.exp (A ω) * (Θ ω - θ₀) ^ 2) μ)
    (hM : 0 < ∫ ω, Real.exp (A ω) ∂μ) :
    let M_A := ∫ ω, Real.exp (A ω) ∂μ
    let V_A := (∫ ω, Real.exp (A ω) * (Θ ω - θ₀) ^ 2 ∂μ) / M_A
    (1 - V_A / 2) * M_A ≤ ‖∫ ω, Complex.exp ((A ω : ℂ) + Complex.I * (Θ ω : ℂ)) ∂μ‖ ∧
      (V_A < 2 → ∫ ω, Complex.exp ((A ω : ℂ) + Complex.I * (Θ ω : ℂ)) ∂μ ≠ 0) := by
  intro M_A V_A
  have hLow : Integrable (fun ω => Real.exp (A ω) * (1 - (Θ ω - θ₀) ^ 2 / 2)) μ := by
    have hpt : (fun ω => Real.exp (A ω) * (1 - (Θ ω - θ₀) ^ 2 / 2)) =
        fun ω => Real.exp (A ω) - (1 / 2 : ℝ) * (Real.exp (A ω) * (Θ ω - θ₀) ^ 2) := by
      funext ω; ring
    rw [hpt]
    exact hExp.sub (hSq.const_mul (1 / 2 : ℝ))
  have hsh := complex_contour_variance_bound A Θ θ₀ hC hCos hLow
  have heval : (∫ ω, Real.exp (A ω) * (1 - (Θ ω - θ₀) ^ 2 / 2) ∂μ) = (1 - V_A / 2) * M_A := by
    have hpt : (fun ω => Real.exp (A ω) * (1 - (Θ ω - θ₀) ^ 2 / 2)) =
        fun ω => Real.exp (A ω) - (1 / 2 : ℝ) * (Real.exp (A ω) * (Θ ω - θ₀) ^ 2) := by
      funext ω; ring
    rw [hpt, integral_sub hExp (hSq.const_mul (1 / 2 : ℝ)), integral_const_mul]
    have hMne : M_A ≠ 0 := hM.ne'
    have hV : (∫ ω, Real.exp (A ω) * (Θ ω - θ₀) ^ 2 ∂μ) = V_A * M_A := by
      dsimp only [V_A]
      exact (div_mul_cancel₀ _ hMne).symm
    change M_A - (1 / 2 : ℝ) * (∫ ω, Real.exp (A ω) * (Θ ω - θ₀) ^ 2 ∂μ) = (1 - V_A / 2) * M_A
    rw [hV]
    ring
  rw [heval] at hsh
  refine ⟨hsh, fun hlt hz => ?_⟩
  rw [hz, norm_zero] at hsh
  have hpos : 0 < (1 - V_A / 2) * M_A := mul_pos (by linarith) hM
  linarith

theorem flow_screened_radius_boost {V₀ R2 y : ℝ}
    (hV₀ : 0 < V₀) (hR2_lt : R2 < 1)
    (hy : |y| < Real.sqrt (2 / V₀) / Real.sqrt (1 - R2)) :
    (1 - R2) * y ^ 2 * V₀ < 2 := by
  have h1 : 0 < 1 - R2 := by linarith
  have hsq_pos : 0 < Real.sqrt (1 - R2) := Real.sqrt_pos.mpr h1
  have hmul : |y| * Real.sqrt (1 - R2) < Real.sqrt (2 / V₀) := (lt_div_iff₀ hsq_pos).mp hy
  have hsq : (|y| * Real.sqrt (1 - R2)) ^ 2 < (Real.sqrt (2 / V₀)) ^ 2 := by
    have hnn : 0 ≤ |y| * Real.sqrt (1 - R2) := by positivity
    nlinarith [sq_nonneg (|y| * Real.sqrt (1 - R2)), Real.sqrt_nonneg (2 / V₀)]
  rw [mul_pow, sq_abs, Real.sq_sqrt h1.le, Real.sq_sqrt (by positivity)] at hsq
  have hlt := (lt_div_iff₀ hV₀).mp hsq
  linarith

theorem order_k_holomorphic_flow_radius (k : ℕ) {C_k L y : ℝ}
    (hC : 0 < C_k) (hL : 0 < L)
    (hy : |y| < (2 / C_k) ^ ((1 : ℝ) / (4 * (k : ℝ) + 2)) *
      L ^ (-(2 : ℝ) / (2 * (k : ℝ) + 1))) :
    C_k * L ^ 4 * |y| ^ (4 * k + 2) < 2 := by
  have hexp_pos : (0 : ℝ) < 4 * (k : ℝ) + 2 := by positivity
  have hpow_lt : |y| ^ (4 * k + 2) <
      ((2 / C_k) ^ ((1 : ℝ) / (4 * (k : ℝ) + 2)) *
        L ^ (-(2 : ℝ) / (2 * (k : ℝ) + 1))) ^ (4 * k + 2) := by
    exact pow_lt_pow_left₀ hy (abs_nonneg y) (by omega)
  have hnat_cast : ((4 * k + 2 : ℕ) : ℝ) = 4 * (k : ℝ) + 2 := by push_cast; ring
  have hbase1 : 0 < 2 / C_k := by positivity
  have hrhs1 : ((2 / C_k) ^ ((1 : ℝ) / (4 * (k : ℝ) + 2))) ^ (4 * k + 2) = 2 / C_k := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hbase1.le, hnat_cast,
      one_div_mul_cancel hexp_pos.ne', Real.rpow_one]
  have hrhs2 : (L ^ (-(2 : ℝ) / (2 * (k : ℝ) + 1))) ^ (4 * k + 2) = L ^ (-4 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le, hnat_cast]
    congr 1
    have hden : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hden]
    ring
  rw [mul_pow, hrhs1, hrhs2] at hpow_lt
  have hL4 : L ^ 4 * L ^ (-4 : ℝ) = 1 := by
    rw [← Real.rpow_natCast L 4, ← Real.rpow_add hL]
    norm_num
  have hmul := mul_lt_mul_of_pos_left hpow_lt (show 0 < C_k * L ^ 4 by positivity)
  calc
    C_k * L ^ 4 * |y| ^ (4 * k + 2)
        < C_k * L ^ 4 * (2 / C_k * L ^ (-4 : ℝ)) := hmul
    _ = (C_k * (2 / C_k)) * (L ^ 4 * L ^ (-4 : ℝ)) := by ring
    _ = 2 := by rw [mul_div_cancel₀ _ hC.ne', hL4, mul_one]

end ContourShield

section TorusContourBridge

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {ν : Measure G} [IsProbabilityMeasure ν] (A : Action G)

structure TorusContourShield (A : Action G) (ν : Measure G) (n : ℕ) (z : ℂ) (c₀ : ℝ) where
  logAmp : (Sites (2 * n) (2 * n) (2 * n) (2 * n) × Fin 4 → G) → ℝ
  phase : (Sites (2 * n) (2 * n) (2 * n) (2 * n) × Fin 4 → G) → ℝ
  shift : ℝ
  c₀_pos : 0 < c₀
  intC : Integrable (fun U =>
    Complex.exp (((logAmp U - z.re * total A n U : ℝ) : ℂ) + Complex.I * (phase U : ℂ)))
    (torusLaw ν n)
  intCos : Integrable (fun U =>
    Real.exp (logAmp U - z.re * total A n U) * Real.cos (phase U - shift))
    (torusLaw ν n)
  intExp : Integrable (fun U => Real.exp (logAmp U - z.re * total A n U)) (torusLaw ν n)
  intSq : Integrable (fun U =>
    Real.exp (logAmp U - z.re * total A n U) * (phase U - shift) ^ 2) (torusLaw ν n)
  cauchy_eq :
    partition (Action.none G) A ν n z =
      ∫ U, Complex.exp (((logAmp U - z.re * total A n U : ℝ) : ℂ) + Complex.I * (phase U : ℂ))
        ∂torusLaw ν n
  mass_lower :
    c₀ * torus (A.at z.re) ν (2 * n) (2 * n) (2 * n) (2 * n) ≤
      ∫ U, Real.exp (logAmp U - z.re * total A n U) ∂torusLaw ν n
  var_le_one :
    (∫ U, Real.exp (logAmp U - z.re * total A n U) * (phase U - shift) ^ 2 ∂torusLaw ν n) ≤
      ∫ U, Real.exp (logAmp U - z.re * total A n U) ∂torusLaw ν n

theorem TorusContourShield.norm_lower {n : ℕ} {z : ℂ} {c₀ : ℝ}
    (S : TorusContourShield A ν n z c₀) :
    partition (Action.none G) A ν n z ≠ 0 ∧
      (c₀ / 2) * torus (A.at z.re) ν (2 * n) (2 * n) (2 * n) (2 * n) ≤
        ‖partition (Action.none G) A ν n z‖ := by
  have hZpos : 0 < torus (A.at z.re) ν (2 * n) (2 * n) (2 * n) (2 * n) :=
    torus_pos (ν := ν) (A.at z.re) (2 * n) (2 * n) (2 * n) (2 * n)
  have hMpos : 0 < ∫ U, Real.exp (S.logAmp U - z.re * total A n U) ∂torusLaw ν n :=
    lt_of_lt_of_le (mul_pos S.c₀_pos hZpos) S.mass_lower
  obtain ⟨hsh, hne⟩ := complex_contour_tilted_bound
    (fun U => S.logAmp U - z.re * total A n U) S.phase S.shift
    S.intC S.intCos S.intExp S.intSq hMpos
  have hV_le : (∫ U, Real.exp (S.logAmp U - z.re * total A n U) * (S.phase U - S.shift) ^ 2
      ∂torusLaw ν n) / (∫ U, Real.exp (S.logAmp U - z.re * total A n U) ∂torusLaw ν n) ≤ 1 :=
    (div_le_one hMpos).mpr S.var_le_one
  rw [← S.cauchy_eq] at hsh hne
  refine ⟨hne (by linarith), ?_⟩
  have hhalf : (1 / 2 : ℝ) * (∫ U, Real.exp (S.logAmp U - z.re * total A n U) ∂torusLaw ν n) ≤
      ‖partition (Action.none G) A ν n z‖ := by
    refine le_trans ?_ hsh
    exact mul_le_mul_of_nonneg_right (by linarith) hMpos.le
  calc
    (c₀ / 2) * torus (A.at z.re) ν (2 * n) (2 * n) (2 * n) (2 * n)
        = (1 / 2 : ℝ) * (c₀ * torus (A.at z.re) ν (2 * n) (2 * n) (2 * n) (2 * n)) := by ring
    _ ≤ (1 / 2 : ℝ) * (∫ U, Real.exp (S.logAmp U - z.re * total A n U) ∂torusLaw ν n) :=
          mul_le_mul_of_nonneg_left S.mass_lower (by norm_num)
    _ ≤ ‖partition (Action.none G) A ν n z‖ := hhalf

theorem TorusContourShield.bulk_collapse_obstruction {n : ℕ} {z : ℂ} {c₀ : ℝ}
    (hdec : ‖partition (Action.none G) A ν n z‖ /
        torus (A.at z.re) ν (2 * n) (2 * n) (2 * n) (2 * n) < c₀ / 2) :
    IsEmpty (TorusContourShield A ν n z c₀) := by
  refine ⟨fun S => ?_⟩
  have hZpos : 0 < torus (A.at z.re) ν (2 * n) (2 * n) (2 * n) (2 * n) :=
    torus_pos (ν := ν) (A.at z.re) (2 * n) (2 * n) (2 * n) (2 * n)
  have hlow := (S.norm_lower A).2
  have hge : c₀ / 2 ≤ ‖partition (Action.none G) A ν n z‖ /
      torus (A.at z.re) ν (2 * n) (2 * n) (2 * n) (2 * n) :=
    (le_div_iff₀ hZpos).mpr hlow
  linarith

theorem flow_screened_torus_quotient_bound (k : ℕ) {z : ℂ} {c₀ : ℝ}
    (S : TorusContourShield A ν (rung (k + 1)) z c₀) :
    partition (Action.none G) A ν (rung (k + 1)) z ≠ 0 ∧
      ‖partition (Action.none G) A ν (rung k) z‖ ^ 81 ≤
        ((2 / c₀) * Real.exp (reading A ν k z.re)) *
          ‖partition (Action.none G) A ν (rung (k + 1)) z‖ := by
  obtain ⟨hne, hlow⟩ := S.norm_lower A
  refine ⟨hne, ?_⟩
  let Z := torus (A.at z.re) ν (2 * rung k) (2 * rung k) (2 * rung k) (2 * rung k)
  let Z' := torus (A.at z.re) ν (2 * rung (k + 1)) (2 * rung (k + 1))
    (2 * rung (k + 1)) (2 * rung (k + 1))
  have hZ'pos : 0 < Z' :=
    torus_pos (ν := ν) (A.at z.re) (2 * rung (k + 1)) (2 * rung (k + 1))
      (2 * rung (k + 1)) (2 * rung (k + 1))
  have hup : ‖partition (Action.none G) A ν (rung k) z‖ ^ 81 ≤ Z ^ 81 :=
    pow_le_pow_left₀ (norm_nonneg _) (partition_norm_le_real (ν := ν) A (rung k) z) 81
  have hexp : Z ^ 81 = Real.exp (reading A ν k z.re) * Z' :=
    (div_eq_iff hZ'pos.ne').mp (exp_reading_eq (ν := ν) A k z.re).symm
  have hc0ne : c₀ ≠ 0 := S.c₀_pos.ne'
  calc
    ‖partition (Action.none G) A ν (rung k) z‖ ^ 81
        ≤ Z ^ 81 := hup
    _ = Real.exp (reading A ν k z.re) * Z' := hexp
    _ = ((2 / c₀) * Real.exp (reading A ν k z.re)) * ((c₀ / 2) * Z') := by
          field_simp [hc0ne]
    _ ≤ ((2 / c₀) * Real.exp (reading A ν k z.re)) *
          ‖partition (Action.none G) A ν (rung (k + 1)) z‖ := by
          have hc0p : 0 < c₀ := S.c₀_pos
          exact mul_le_mul_of_nonneg_left hlow (by positivity)

theorem flow_screened_guarded [T2Space G] [ν.IsInvInvariant] [ν.IsOpenPosMeasure]
    {B c₀ R_max : ℝ} {ρ : ℕ → ℝ} (hc₀ : 0 < c₀)
    (hshield : ∀ k (b : ℝ), 0 ≤ b → b ≤ B →
      1 / 2000 < reading A ν k b → reading A ν k b ≤ 3 / 2000 →
      ∀ z ∈ closedBall (b : ℂ) (ρ k),
        Nonempty (TorusContourShield A ν (rung (k + 1)) z c₀) ∧ reading A ν k z.re ≤ R_max) :
    Guarded A ν B ρ (fun _ => (2 / c₀) * Real.exp R_max) := by
  intro k b hb hB lo hi z hz
  obtain ⟨⟨S⟩, hR⟩ := hshield k b hb hB lo hi z hz
  obtain ⟨hne, hq⟩ := flow_screened_torus_quotient_bound (ν := ν) A k S
  refine ⟨hne, hq.trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hR) (by positivity))
    (norm_nonneg _)

end TorusContourBridge

section GaugeContourReached

attribute [local instance] ContinuumTarget.Gauge.group ContinuumTarget.Gauge.top
  ContinuumTarget.Gauge.hausdorff ContinuumTarget.Gauge.compact ContinuumTarget.Gauge.connected
  ContinuumTarget.Gauge.charts ContinuumTarget.Gauge.lie Torus.gauge_second Torus.gauge_group
  Final.borelGauge Final.borelSpace

theorem flow_screened_corridor_reached (g : Gauge)
    {A : Action g.G} (H : Torus.Sized A (Torus.haar g.G))
    {r c₀ R_max : ℝ → ℝ}
    (hr : ∀ B, 0 < r B) (hc₀ : ∀ B, 0 < c₀ B)
    (hshield : ∀ B k (b : ℝ), 0 ≤ b → b ≤ B →
      1 / 2000 < reading A (Torus.haar g.G) k b →
      reading A (Torus.haar g.G) k b ≤ 3 / 2000 →
      ∀ z ∈ closedBall (b : ℂ) (r B / (k + 1)),
        Nonempty (TorusContourShield A (Torus.haar g.G) (rung (k + 1)) z (c₀ B)) ∧
        reading A (Torus.haar g.G) k z.re ≤ R_max B) :
    StripResponse.Reached g A :=
  StripResponse.from_guard g H hr (fun B => by have := hc₀ B; positivity)
    fun B => flow_screened_guarded A (hc₀ B) (hshield B)

end GaugeContourReached

section MultiOperatorScreening

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def residualSq {m : ℕ} (S : E) (D : Fin m → E) (c : Fin m → ℝ) : ℝ :=
  ‖S - ∑ j : Fin m, c j • D j‖ ^ 2

def screeningFrac {m : ℕ} (S : E) (D : Fin m → E) (c : Fin m → ℝ) : ℝ :=
  1 - residualSq S D c / ‖S‖ ^ 2

theorem screeningFrac_le_one {m : ℕ} (S : E) (D : Fin m → E) (c : Fin m → ℝ) :
    screeningFrac S D c ≤ 1 := by
  unfold screeningFrac residualSq
  have h : 0 ≤ ‖S - ∑ j : Fin m, c j • D j‖ ^ 2 / ‖S‖ ^ 2 := by positivity
  linarith

theorem multi_operator_screening_monotone {m : ℕ} (S : E) (D : Fin m → E) (D_new : E)
    (c : Fin m → ℝ) :
    screeningFrac S (Fin.snoc D D_new) (Fin.snoc c 0) = screeningFrac S D c := by
  unfold screeningFrac residualSq
  congr 3
  rw [Fin.sum_univ_castSucc]
  simp [Fin.snoc]

theorem multi_operator_screening_strict_improvement {m : ℕ}
    (S : E) (D : Fin m → E) (D_new : E) (c : Fin m → ℝ)
    (hS : S ≠ 0) (hD : D_new ≠ 0)
    (hcov : ⟪S - ∑ j : Fin m, c j • D j, D_new⟫ ≠ 0) :
    let R := S - ∑ j : Fin m, c j • D j
    let c_new := ⟪R, D_new⟫ / ‖D_new‖ ^ 2
    residualSq S (Fin.snoc D D_new) (Fin.snoc c c_new) =
      residualSq S D c - ⟪R, D_new⟫ ^ 2 / ‖D_new‖ ^ 2 ∧
    screeningFrac S D c < screeningFrac S (Fin.snoc D D_new) (Fin.snoc c c_new) := by
  intro R c_new
  have hDpos : 0 < ‖D_new‖ ^ 2 := pow_pos (norm_pos_iff.mpr hD) 2
  have hSpos : 0 < ‖S‖ ^ 2 := pow_pos (norm_pos_iff.mpr hS) 2
  have hdiff : S - ∑ j : Fin (m + 1),
      (Fin.snoc (α := fun _ => ℝ) c c_new j) • (Fin.snoc (α := fun _ => E) D D_new j) =
      R - c_new • D_new := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    dsimp only [R]
    abel
  have hres : residualSq S (Fin.snoc D D_new) (Fin.snoc c c_new) =
      residualSq S D c - ⟪R, D_new⟫ ^ 2 / ‖D_new‖ ^ 2 := by
    unfold residualSq
    rw [hdiff, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_right]
    dsimp only [R, c_new]
    field_simp [hDpos.ne']
    ring
  refine ⟨hres, ?_⟩
  unfold screeningFrac
  rw [hres]
  have hinc : 0 < ⟪R, D_new⟫ ^ 2 / ‖D_new‖ ^ 2 := div_pos (sq_pos_of_ne_zero hcov) hDpos
  have hdiv : (residualSq S D c - ⟪R, D_new⟫ ^ 2 / ‖D_new‖ ^ 2) / ‖S‖ ^ 2 <
      residualSq S D c / ‖S‖ ^ 2 :=
    div_lt_div_of_pos_right (by linarith) hSpos
  linarith

theorem u1_gtg_screening_increment_zero {m : ℕ} (S : E) (D : Fin m → E)
    (c : Fin m → ℝ) (c_new : ℝ) :
    screeningFrac S (Fin.snoc D (0 : E)) (Fin.snoc c c_new) = screeningFrac S D c := by
  unfold screeningFrac residualSq
  congr 3
  rw [Fin.sum_univ_castSucc]
  simp [Fin.snoc]

end MultiOperatorScreening

section SU2GTGLaplacian

abbrev Quat4 := Fin 4 → ℝ

def quatImSq (p : Quat4) : ℝ :=
  p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2

def quatCrossSq (p q : Quat4) : ℝ :=
  (p 2 * q 3 - p 3 * q 2) ^ 2 +
  (p 3 * q 1 - p 1 * q 3) ^ 2 +
  (p 1 * q 2 - p 2 * q 1) ^ 2

def su2GTGComm (p q : Quat4) : ℝ :=
  2 * quatCrossSq p q

def leftImagMul (a : Fin 3) (p : Quat4) : Quat4 :=
  match a with
  | ⟨0, _⟩ => ![(-p 1), p 0, p 3, (-p 2)]
  | ⟨1, _⟩ => ![(-p 2), (-p 3), p 0, p 1]
  | ⟨2, _⟩ => ![(-p 3), p 2, (-p 1), p 0]

def quatGeodesic (a : Fin 3) (p : Quat4) (t : ℝ) : Quat4 :=
  fun i => Real.cos t * p i + Real.sin t * leftImagMul a p i

def su2GTGCommBilin (p v q : Quat4) : ℝ :=
  2 * ((p 2 * q 3 - p 3 * q 2) * (v 2 * q 3 - v 3 * q 2) +
       (p 3 * q 1 - p 1 * q 3) * (v 3 * q 1 - v 1 * q 3) +
       (p 1 * q 2 - p 2 * q 1) * (v 1 * q 2 - v 2 * q 1))

theorem su2GTGComm_geodesic_expand (a : Fin 3) (p q : Quat4) (t : ℝ) :
    su2GTGComm (quatGeodesic a p t) q =
      Real.cos t ^ 2 * su2GTGComm p q +
      2 * (Real.cos t * Real.sin t) * su2GTGCommBilin p (leftImagMul a p) q +
      Real.sin t ^ 2 * su2GTGComm (leftImagMul a p) q := by
  unfold su2GTGComm quatCrossSq su2GTGCommBilin quatGeodesic
  ring

theorem su2_gtg_geodesic_second_deriv (a : Fin 3) (p q : Quat4) :
    HasDerivAt
      (fun t => deriv (fun s => su2GTGComm (quatGeodesic a p s) q) t)
      (2 * (su2GTGComm (leftImagMul a p) q - su2GTGComm p q)) 0 := by
  let A := su2GTGComm p q
  let B := su2GTGCommBilin p (leftImagMul a p) q
  let C := su2GTGComm (leftImagMul a p) q
  have hd1 : ∀ t : ℝ,
      HasDerivAt (fun s => su2GTGComm (quatGeodesic a p s) q)
        (2 * (C - A) * (Real.sin t * Real.cos t) + 2 * B * (Real.cos t ^ 2 - Real.sin t ^ 2)) t := by
    intro t
    have heq : (fun s => su2GTGComm (quatGeodesic a p s) q) =
        fun s => Real.cos s ^ 2 * A + 2 * (Real.cos s * Real.sin s) * B + Real.sin s ^ 2 * C := by
      funext s; exact su2GTGComm_geodesic_expand a p q s
    rw [heq]
    have h1 : HasDerivAt (fun s => Real.cos s ^ 2 * A) (2 * Real.cos t * (-Real.sin t) * A) t := by
      have hc := (Real.hasDerivAt_cos t).pow 2
      simpa [mul_assoc] using hc.mul_const A
    have h2 : HasDerivAt (fun s => 2 * (Real.cos s * Real.sin s) * B)
        (2 * ((-Real.sin t) * Real.sin t + Real.cos t * Real.cos t) * B) t := by
      have hp := (Real.hasDerivAt_cos t).mul (Real.hasDerivAt_sin t)
      simpa [mul_assoc] using (hp.const_mul 2).mul_const B
    have h3 : HasDerivAt (fun s => Real.sin s ^ 2 * C) (2 * Real.sin t * Real.cos t * C) t := by
      have hs := (Real.hasDerivAt_sin t).pow 2
      simpa [mul_assoc] using hs.mul_const C
    convert (h1.add h2).add h3 using 1
    ring
  have hderiv_eq : (fun t => deriv (fun s => su2GTGComm (quatGeodesic a p s) q) t) =
      fun t => 2 * (C - A) * (Real.sin t * Real.cos t) +
        2 * B * (Real.cos t ^ 2 - Real.sin t ^ 2) := by
    funext t; exact (hd1 t).deriv
  rw [hderiv_eq]
  have hd2_1 : HasDerivAt (fun t => 2 * (C - A) * (Real.sin t * Real.cos t))
      (2 * (C - A) * (Real.cos 0 * Real.cos 0 + Real.sin 0 * (-Real.sin 0))) 0 :=
    ((Real.hasDerivAt_sin 0).mul (Real.hasDerivAt_cos 0)).const_mul (2 * (C - A))
  have hd2_2 : HasDerivAt (fun t => 2 * B * (Real.cos t ^ 2 - Real.sin t ^ 2))
      (2 * B * (2 * Real.cos 0 * (-Real.sin 0) - 2 * Real.sin 0 * Real.cos 0)) 0 := by
    have hc := (Real.hasDerivAt_cos 0).pow 2
    have hs := (Real.hasDerivAt_sin 0).pow 2
    convert (hc.sub hs).const_mul (2 * B) using 1
    ring
  convert hd2_1.add hd2_2 using 1
  simp [A, C]

def su2GTGSingleLinkLaplacian (p q : Quat4) : ℝ :=
  ∑ a : Fin 3, 2 * (su2GTGComm (leftImagMul a p) q - su2GTGComm p q)

theorem su2_gtg_single_link_laplacian (p q : Quat4)
    (hp : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 = 1) :
    su2GTGSingleLinkLaplacian p q = 8 * quatImSq q - 8 * su2GTGComm p q := by
  unfold su2GTGSingleLinkLaplacian
  rw [Fin.sum_univ_three]
  unfold su2GTGComm quatCrossSq quatImSq leftImagMul
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hpoly :
      2 * (2 * ((p 3 * q 3 - (-p 2) * q 2) ^ 2 + ((-p 2) * q 1 - p 0 * q 3) ^ 2 +
            (p 0 * q 2 - p 3 * q 1) ^ 2) -
          2 * ((p 2 * q 3 - p 3 * q 2) ^ 2 + (p 3 * q 1 - p 1 * q 3) ^ 2 +
            (p 1 * q 2 - p 2 * q 1) ^ 2)) +
      2 * (2 * ((p 0 * q 3 - p 1 * q 2) ^ 2 + (p 1 * q 1 - (-p 3) * q 3) ^ 2 +
            ((-p 3) * q 2 - p 0 * q 1) ^ 2) -
          2 * ((p 2 * q 3 - p 3 * q 2) ^ 2 + (p 3 * q 1 - p 1 * q 3) ^ 2 +
            (p 1 * q 2 - p 2 * q 1) ^ 2)) +
      2 * (2 * (((-p 1) * q 3 - p 0 * q 2) ^ 2 + (p 0 * q 1 - p 2 * q 3) ^ 2 +
            (p 2 * q 2 - (-p 1) * q 1) ^ 2) -
          2 * ((p 2 * q 3 - p 3 * q 2) ^ 2 + (p 3 * q 1 - p 1 * q 3) ^ 2 +
            (p 1 * q 2 - p 2 * q 1) ^ 2)) -
      (8 * (q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2) -
        8 * (2 * ((p 2 * q 3 - p 3 * q 2) ^ 2 + (p 3 * q 1 - p 1 * q 3) ^ 2 +
          (p 1 * q 2 - p 2 * q 1) ^ 2))) =
      8 * (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 - 1) * (q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2) := by
    ring
  rw [hp] at hpoly
  linarith

theorem su2GTGComm_symm (p q : Quat4) : su2GTGComm p q = su2GTGComm q p := by
  unfold su2GTGComm quatCrossSq
  ring

theorem su2_gtg_4d_full_laplacian (p q : Quat4)
    (hp : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 = 1)
    (hq : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 = 1) :
    4 * su2GTGSingleLinkLaplacian p q + 4 * su2GTGSingleLinkLaplacian q p =
      32 * (quatImSq p + quatImSq q) - 64 * su2GTGComm p q := by
  rw [su2_gtg_single_link_laplacian p q hp, su2_gtg_single_link_laplacian q p hq, su2GTGComm_symm q p]
  ring

theorem su2_gtg_schwinger_dyson_expectation
    {eC eP eQ eDrift β : ℝ}
    (hibp : 32 * (eP + eQ) - 64 * eC = β * eDrift) :
    eC = (1 / 2 : ℝ) * (eP + eQ) - (β / 64) * eDrift := by
  linarith

end SU2GTGLaplacian

end YMMassGap.QuantumRigidity.ComplexFlowShield
