module

public import MassGap.RouteAssembly.VarianceBound
public import MassGap.ClayTrack.GeneralGroupRigidity
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

open MeasureTheory Set Real Topology Filter Metric
open Gromov.Quantum.ThermalScale YMMassGap.RigidityStep YMMassGap.Torus
open YMMassGap.MasterAssembly.VarianceShield YMMassGap.ClayTrack

namespace YMMassGap.ScaleAnomaly

section LandauKolmogorov

theorem landau_kolmogorov_one_sided {P P' P'' : ℝ → ℝ} {b h D : ℝ} (hh : 0 < h)
    (dP : ∀ x ∈ Icc (b - h) b, HasDerivAt P (P' x) x)
    (dP' : ∀ x ∈ Icc (b - h) b, HasDerivAt P' (P'' x) x)
    (hnonneg : 0 ≤ P (b - h))
    (hcurv : ∀ x ∈ Icc (b - h) b, P'' x ≤ D) :
    P' b ≤ P b / h + h / 2 * D := by
  have hle : b - h ≤ b := by linarith
  let g' : ℝ → ℝ := fun x => P' x - P' b - (x - b) * D
  have dg' : ∀ x ∈ Icc (b - h) b, HasDerivAt g' (P'' x - D) x := fun x hx => by
    have h1 : HasDerivAt (fun y : ℝ => P' y - P' b) (P'' x) x := (dP' x hx).sub_const (P' b)
    have h2 : HasDerivAt (fun y : ℝ => (y - b) * D) D x := by
      simpa using ((hasDerivAt_id x).sub_const b).mul_const D
    exact h1.sub h2
  have hanti : AntitoneOn g' (Icc (b - h) b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc (b - h) b) ?_ ?_ ?_
    · exact fun x hx => (dg' x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (dg' x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' := interior_subset hx
      rw [(dg' x hx').deriv]
      linarith [hcurv x hx']
  have hg'_nonneg : ∀ x ∈ Icc (b - h) b, 0 ≤ g' x := fun x hx => by
    have hxb : g' b ≤ g' x := hanti hx (right_mem_Icc.mpr hle) hx.2
    have hgb : g' b = 0 := by simp [g']
    linarith
  let g : ℝ → ℝ := fun x => P x - P b - (x - b) * P' b - (x - b) ^ 2 / 2 * D
  have dg : ∀ x ∈ Icc (b - h) b, HasDerivAt g (g' x) x := fun x hx => by
    have h1 : HasDerivAt (fun y : ℝ => P y - P b) (P' x) x := (dP x hx).sub_const (P b)
    have h2 : HasDerivAt (fun y : ℝ => (y - b) * P' b) (P' b) x := by
      simpa using ((hasDerivAt_id x).sub_const b).mul_const (P' b)
    have h3 : HasDerivAt (fun y : ℝ => (y - b) ^ 2 / 2 * D) ((x - b) * D) x := by
      have hsub : HasDerivAt (fun y : ℝ => y - b) 1 x := by
        simpa using (hasDerivAt_id' x).sub_const b
      have hp := hsub.pow 2
      convert (hp.div_const 2).mul_const D using 1
      ring
    exact (h1.sub h2).sub h3
  have hmono : MonotoneOn g (Icc (b - h) b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc (b - h) b) ?_ ?_ ?_
    · exact fun x hx => (dg x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (dg x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' := interior_subset hx
      rw [(dg x hx').deriv]
      exact hg'_nonneg x hx'
  have hgb_le : g (b - h) ≤ g b :=
    hmono (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle) hle
  have hgb0 : g b = 0 := by simp [g]
  have hgbh : g (b - h) = P (b - h) - P b + h * P' b - h ^ 2 / 2 * D := by
    dsimp only [g]
    ring
  rw [hgb0, hgbh] at hgb_le
  have hmul : h * P' b ≤ P b + h ^ 2 / 2 * D := by linarith
  rw [le_iff_exists_nonneg_add] at hmul
  rcases hmul with ⟨c, hc, heq⟩
  have hdiv : P' b = (P b + h ^ 2 / 2 * D - c) / h := by
    field_simp [hh.ne']
    linarith
  rw [hdiv]
  have hc_div : 0 ≤ c / h := div_nonneg hc hh.le
  have hsplit : (P b + h ^ 2 / 2 * D - c) / h = P b / h + h / 2 * D - c / h := by
    field_simp [hh.ne']
  linarith

theorem landau_kolmogorov_sharp_witness (b h D : ℝ) (hh : 0 < h) (hD : 0 ≤ D) :
    let P : ℝ → ℝ := fun x => D / 2 * (x - (b - h)) ^ 2
    let P' : ℝ → ℝ := fun x => D * (x - (b - h))
    0 ≤ P (b - h) ∧
    (∀ x, HasDerivAt P (P' x) x) ∧
    (∀ x, HasDerivAt P' D x) ∧
    P' b = P b / h + h / 2 * D := by
  have hD_nn : 0 ≤ D := hD
  let _ := hD_nn
  refine ⟨by simp, fun x => ?_, fun x => ?_, ?_⟩
  · have hsub : HasDerivAt (fun y : ℝ => y - (b - h)) 1 x := by
      simpa using (hasDerivAt_id' x).sub_const (b - h)
    have hp := hsub.pow 2
    convert hp.const_mul (D / 2) using 1
    ring
  · simpa using ((hasDerivAt_id' x).sub_const (b - h)).const_mul D
  · field_simp [hh.ne']
    ring

theorem landau_kolmogorov_optimal {P P' P'' : ℝ → ℝ} {b R_max D : ℝ}
    (hR : 0 < R_max) (hD : 0 < D)
    (dP : ∀ x ∈ Icc (b - Real.sqrt (2 * R_max / D)) b, HasDerivAt P (P' x) x)
    (dP' : ∀ x ∈ Icc (b - Real.sqrt (2 * R_max / D)) b, HasDerivAt P' (P'' x) x)
    (hnonneg : 0 ≤ P (b - Real.sqrt (2 * R_max / D)))
    (hPb : P b ≤ R_max)
    (hcurv : ∀ x ∈ Icc (b - Real.sqrt (2 * R_max / D)) b, P'' x ≤ D) :
    P' b ≤ Real.sqrt (2 * R_max * D) := by
  set h := Real.sqrt (2 * R_max / D)
  have hh : 0 < h := Real.sqrt_pos.mpr (div_pos (by positivity) hD)
  have h1 := landau_kolmogorov_one_sided hh dP dP' hnonneg hcurv
  have h2 : P b / h ≤ R_max / h := div_le_div_of_nonneg_right hPb hh.le
  have hh_sq : h ^ 2 = 2 * R_max / D := Real.sq_sqrt (div_nonneg (by positivity) hD.le)
  have halg : R_max / h + h / 2 * D = Real.sqrt (2 * R_max * D) := by
    have hprod : h * D = Real.sqrt (2 * R_max * D) := by
      have hsq : (h * D) ^ 2 = 2 * R_max * D := by
        calc (h * D) ^ 2 = h ^ 2 * D ^ 2 := by ring
          _ = (2 * R_max / D) * D ^ 2 := by rw [hh_sq]
          _ = 2 * R_max * D := by field_simp [hD.ne']
      rw [← hsq, Real.sqrt_sq (by positivity)]
    have hr : R_max / h = h / 2 * D := by
      rw [div_eq_iff hh.ne']
      calc R_max = (2 * R_max / D) * D / 2 := by field_simp [hD.ne']
        _ = h ^ 2 * D / 2 := by rw [hh_sq]
        _ = h / 2 * D * h := by ring
    rw [hr]
    linarith [hprod]
  linarith

theorem landau_kolmogorov_concave {P P' P'' : ℝ → ℝ} {b₀ b : ℝ} (hb : b₀ < b)
    (dP : ∀ x ∈ Icc b₀ b, HasDerivAt P (P' x) x)
    (dP' : ∀ x ∈ Icc b₀ b, HasDerivAt P' (P'' x) x)
    (hnonneg : 0 ≤ P b₀)
    (hconc : ∀ x ∈ Icc b₀ b, P'' x ≤ 0) :
    P' b ≤ P b / (b - b₀) := by
  have hh : 0 < b - b₀ := sub_pos.mpr hb
  have heq : b - (b - b₀) = b₀ := by ring
  have dP1 : ∀ x ∈ Icc (b - (b - b₀)) b, HasDerivAt P (P' x) x := by rwa [heq]
  have dP'1 : ∀ x ∈ Icc (b - (b - b₀)) b, HasDerivAt P' (P'' x) x := by rwa [heq]
  have hn1 : 0 ≤ P (b - (b - b₀)) := by rwa [heq]
  have hc1 : ∀ x ∈ Icc (b - (b - b₀)) b, P'' x ≤ 0 := by rwa [heq]
  have h1 := landau_kolmogorov_one_sided (D := 0) hh dP1 dP'1 hn1 hc1
  linarith

end LandauKolmogorov

section ScaleHeatDefect

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {ν : Measure G} [IsProbabilityMeasure ν]

def scaleHeatDefect (A : Action G) (ν : Measure G) (k : ℕ) (b : ℝ) : ℝ :=
  81 * energyVar A ν (rung k) b - energyVar A ν (rung (k + 1)) b

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [IsProbabilityMeasure ν] in

theorem scaleHeatDefect_cancels_bulk (c_bulk δ₁ δ₂ : ℝ) (k : ℕ) :
    81 * (c_bulk * ((2 * rung k : ℕ) : ℝ) ^ 4 + δ₁) -
      (c_bulk * ((2 * rung (k + 1) : ℕ) : ℝ) ^ 4 + δ₂) =
    81 * δ₁ - δ₂ := by
  have hnext : ((2 * rung (k + 1) : ℕ) : ℝ) = 3 * ((2 * rung k : ℕ) : ℝ) := by
    unfold rung
    push_cast
    ring
  rw [hnext]
  ring

theorem groupResponse_eq_energyMean_diff (A : Action G) (k : ℕ) (b : ℝ) :
    groupResponse A ν k b =
      energyMean A ν (rung (k + 1)) b - 81 * energyMean A ν (rung k) b := by
  have d1 := hasDerivAt_reading_general A ν k b
  have d2 := reading_first_deriv (ν := ν) A k b
  exact d1.unique d2

theorem hasDerivAt_groupResponse (A : Action G) (k : ℕ) (b : ℝ) :
    HasDerivAt (groupResponse A ν k) (scaleHeatDefect A ν k b) b := by
  have heq : groupResponse A ν k =
      fun x => energyMean A ν (rung (k + 1)) x - 81 * energyMean A ν (rung k) x :=
    funext fun x => groupResponse_eq_energyMean_diff (ν := ν) A k x
  rw [heq]
  exact reading_second_deriv (ν := ν) A k b

theorem reading_nonneg_all [T2Space G] [ν.IsInvInvariant] [ν.IsOpenPosMeasure]
    (A : Action G) (k : ℕ) (b : ℝ) :
    0 ≤ reading A ν k b := by
  obtain ⟨H⟩ := exists_tori (ν := ν) (A.at b)
  have ht : 3 ≤ rung k := rung_ge k
  have hn : 3 ≤ 3 * rung k := by omega
  have hpos (i j m : ℕ) (hi : 3 ≤ i) (hj : 3 ≤ j) (hm : 3 ≤ m) :
      0 ≤ ThermalBridge.stretch (table (A.at b) ν) i j m (rung k) :=
    (mul_nonneg (by norm_num) ((H.box.first j m hj hm).pos i (rung k) hi ht)).trans
      (ThermalBridge.stretch_bounds H hi hj hm ht).1
  unfold Torus.reading
  rw [ThermalBridge.telescope H ht]
  linarith [hpos (rung k) (rung k) (rung k) ht ht ht,
    hpos (3 * rung k) (rung k) (rung k) hn ht ht,
    hpos (3 * rung k) (3 * rung k) (rung k) hn hn ht,
    hpos (3 * rung k) (3 * rung k) (3 * rung k) hn hn hn]

theorem reading_slope_of_scaleHeatDefect [T2Space G] [ν.IsInvInvariant] [ν.IsOpenPosMeasure]
    (A : Action G) (k : ℕ) {b h D : ℝ} (hh : 0 < h)
    (hcurv : ∀ x ∈ Icc (b - h) b, scaleHeatDefect A ν k x ≤ D) :
    groupResponse A ν k b ≤ reading A ν k b / h + h / 2 * D :=
  landau_kolmogorov_one_sided hh
    (fun x _ => hasDerivAt_reading_general A ν k x)
    (fun x _ => hasDerivAt_groupResponse (ν := ν) A k x)
    (reading_nonneg_all (ν := ν) A k (b - h))
    hcurv

theorem corridor_slope_of_scaleHeatDefect [T2Space G] [ν.IsInvInvariant] [ν.IsOpenPosMeasure]
    (A : Action G) (k : ℕ) {b D : ℝ} (hD : 0 < D)
    (hread : reading A ν k b ≤ 3 / 2000)
    (hcurv : ∀ x ∈ Icc (b - Real.sqrt (2 * (3 / 2000) / D)) b, scaleHeatDefect A ν k x ≤ D) :
    groupResponse A ν k b ≤ Real.sqrt (3 * D / 1000) := by
  have h1 := landau_kolmogorov_optimal (R_max := 3 / 2000) (by norm_num) hD
    (fun x _ => hasDerivAt_reading_general A ν k x)
    (fun x _ => hasDerivAt_groupResponse (ν := ν) A k x)
    (reading_nonneg_all (ν := ν) A k _)
    hread hcurv
  have heq : 2 * (3 / 2000 : ℝ) * D = 3 * D / 1000 := by ring
  rwa [heq] at h1

theorem slope_of_nonpos_scaleHeatDefect [T2Space G] [ν.IsInvInvariant] [ν.IsOpenPosMeasure]
    (A : Action G) (k : ℕ) {b₀ b : ℝ} (hb : b₀ < b)
    (hconc : ∀ x ∈ Icc b₀ b, scaleHeatDefect A ν k x ≤ 0) :
    groupResponse A ν k b ≤ reading A ν k b / (b - b₀) :=
  landau_kolmogorov_concave hb
    (fun x _ => hasDerivAt_reading_general A ν k x)
    (fun x _ => hasDerivAt_groupResponse (ν := ν) A k x)
    (reading_nonneg_all (ν := ν) A k b₀)
    hconc

end ScaleHeatDefect

end YMMassGap.ScaleAnomaly
