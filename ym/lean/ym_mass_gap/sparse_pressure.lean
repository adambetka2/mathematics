module

public import ym_mass_gap.opposite.periodic

/-! Spectral exclusion from sparse positive-time triples on any family of
thermal tables. Periods and cutoffs recur in that order. The physical
length stays fixed, while the tested times may depend on the vector. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open MeasureTheory Real Set Filter Topology
open Gromov.Quantum.Thermal
open YMMassGap.QuantumRigidity.StrippedContinuumCore
open YMMassGap.QuantumRigidity.ContinuumSpectrumBridge

namespace YMMassGap.Opposite.Moments

variable {μ : Measure ℝ} {τ δ q : ℝ}

/-- Positive defect means that consecutive differences decay too slowly. -/
def defectAt (μ : Measure ℝ) (τ q : ℝ) (j : ℕ) :=
  drop μ τ (j+2) - q * drop μ τ (j+1)

section
variable [IsFiniteMeasure μ]

/-- At each energy the increment has the sign of (x-q)²(1-x), x = exp(-τE). -/
theorem defect_step (hn : ∀ᵐ E ∂μ, 0 ≤ E) (ht : 0 < τ) (q : ℝ) (j : ℕ) :
    q * defectAt μ τ q j ≤ defectAt μ τ q (j+1) := by
  let f := fun (i : ℕ) (E : ℝ) => exp (-τ*E)^i - exp (-τ*E)^(i+1)
  have hi (i : ℕ) : Integrable (f i) μ :=
    (integrable hn ht i).sub (integrable hn ht (i+1))
  have eq (i : ℕ) : defectAt μ τ q i =
      ∫ E, f (i+2) E - q * f (i+1) E ∂μ := by
    rw [integral_sub (hi _) ((hi _).const_mul q), integral_const_mul]
    unfold defectAt
    rw [diff_eq hn ht, diff_eq hn ht]
  rw [eq,eq,← integral_const_mul]
  apply integral_mono_ae (((hi _).sub ((hi _).const_mul q)).const_mul q)
    ((hi _).sub ((hi _).const_mul q))
  filter_upwards [hn] with E hE
  let x := exp (-τ*E)
  have hx : x ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
  have h := mul_nonneg (mul_nonneg (pow_nonneg (show 0 ≤ x from (exp_pos _).le) (j+1))
    (sub_nonneg.mpr hx)) (sq_nonneg (x-q))
  simp only [Pi.sub_apply, f, pow_add] at h ⊢
  unfold x at h
  linarith only [h]

/-- Even one positive violation propagates to all later times. Thus the
three-point test is needed only at unbounded starting times. -/
theorem sparse_bounds (hn : ∀ᵐ E ∂μ, 0 ≤ E) (ht : 0 < τ) (cut : exp (-τ*δ) = q)
    (test : ∀ j₀, ∃ j ≥ j₀, defectAt μ τ q j ≤ 0) :
    ∀ j, drop μ τ (j+2) ≤ q * drop μ τ (j+1) := by
  intro j
  apply sub_nonpos.mp
  change defectAt μ τ q j ≤ 0
  by_contra! h
  have pos (k : ℕ) (hk : j ≤ k) : 0 < defectAt μ τ q k := by
    induction k, hk using Nat.le_induction with
    | base => exact h
    | succ k _ ih =>
      exact (mul_pos (show 0 < q from cut ▸ exp_pos _) ih).trans_le (defect_step hn ht q k)
  obtain ⟨k,hk,hbad⟩ := test j
  exact (pos k hk).not_ge hbad

end

/-- Control the signed error for an arbitrary contraction factor. -/
theorem defect_of_samples {ε : ℝ} {j : ℕ} {x : ℕ → ℝ}
    (h : Samples μ τ j ε x) (hq : 0 ≤ q) (hu : q ≤ 1) (bounds : ∀ i, x i ∈ Icc (0:ℝ) q) :
    defectAt μ τ q j ≤ 2*(1+q)*ε := by
  obtain ⟨s,a,c,nn,m⟩ := h
  have l (i) (hi : i ∈ s) :
      a i*x i^(j+2) - a i*x i^(j+3) ≤ q*(a i*x i^(j+1)-a i*x i^(j+2)) := by
    obtain ⟨lo,up⟩ := bounds i
    have e := mul_nonneg (mul_nonneg (nn i hi) (pow_nonneg lo (j+1)))
      (mul_nonneg (sub_nonneg.mpr up) (show 0 ≤ 1-x i by linarith))
    rw [pow_succ _ (j+2),pow_succ _ (j+1)]
    linarith only [e]
  have z := Finset.sum_le_sum l
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_sub_distrib] at z
  have u := (abs_le.mp (m (j+1) (by constructor <;> omega))).1
  have v := (abs_le.mp (m (j+2) (by constructor <;> omega))).2
  have w := (abs_le.mp (m (j+3) (by constructor <;> omega))).1
  unfold defectAt drop
  linarith only [mul_le_mul_of_nonneg_left u hq, v, mul_le_mul_of_nonneg_left v hq, w,z]

/-- For each cyclic vector, match three consecutive periodic readings at
arbitrarily late starts. The reflected moment bound may depend on the
chosen start. No uniformity in time or across vectors is required. -/
def SparseRead (μ : Measure ℝ) (A : ℕ) (D : ℕ → ℕ)
    (Z : ℕ → ℕ → ThermalBridge.Table) :=
  ∀ j₀ : ℕ, ∃ j ≥ j₀, ∃ B : ℝ, 0 ≤ B ∧
    ∀ ε : ℝ, 0 < ε → ∀ m : ℕ, ∀ᶠ p : ℕ in atTop, ∀ᶠ k : ℕ in atTop,
      ∃ (n : ℕ) (H : Tori (Z p k)), 3*(A*D k) ≤ n ∧ A*D k*m ≤ n ∧
        Triple μ (2*(A:ℝ)) j ε B (A*D k) n (H.r n n n)

/-- Direct pressure route for general thermal tables, retaining the
1900/96 rate. Neither calibration nor insertion matching is supplied here. -/
theorem pressure_defects {A : ℕ} {D : ℕ → ℕ}
    {Z : ℕ → ℕ → ThermalBridge.Table}
    (cal : Recurrent (fun p k => 2000 ≤ A*D k ∧
      ThermalBridge.pressure (Z p k) (A*D k) ≤ 151/100000))
    (link : SparseRead μ A D Z) :
    ∀ j₀, ∃ j ≥ j₀, defectAt μ (2*A) (96/1900) j ≤ 0 := by
  intro j₀
  obtain ⟨j,hj,B,hB,data⟩ := link j₀
  refine ⟨j,hj,?_⟩
  by_contra! h
  let ε := defectAt μ (2*A) (96/1900) j / 8
  have ep : 0 < ε := div_pos h (by norm_num)
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 96/1900) (by norm_num)).mul_const B
  rw [zero_mul] at lim
  obtain ⟨m,hm⟩ := (lim.eventually (gt_mem_nhds (show (0:ℝ) < ε^2 by positivity))).exists
  obtain ⟨p₀,g⟩ := eventually_atTop.1 (data ε ep m)
  obtain ⟨p,hp,w⟩ := cal p₀
  obtain ⟨k₀,z⟩ := eventually_atTop.1 (g p hp)
  obtain ⟨k,hk,sz,test⟩ := w k₀
  obtain ⟨n,H,hn,hmn,trip⟩ := z k hk
  have h3 : 3 ≤ n := by omega
  obtain ⟨pos,le,eq,_,rates⟩ := openai_mesh_rates_1900 H sz test
  obtain ⟨rat,thermal⟩ := rates n hn
  have nn := fun i => (H.ratios n n n h3 h3 h3 i).1
  have tr := H.trace n n n n h3 h3 h3 h3
  have tail : (∑' i, (H.r n n n i)^n) ≤ (96/1900:ℝ)^m := by
    rw [tr.tsum_eq]
    apply thermal.trans
    apply (mul_le_of_le_one_left (pow_nonneg pos.le n) (by norm_num : (1:ℝ)/96 ≤ 1)).trans
    conv_rhs => rw [← eq,← pow_mul]
    exact pow_le_pow_of_le_one pos.le le hmn
  have approx := extract trip nn tr.summable ep ((mul_le_mul_of_nonneg_right tail hB).trans hm.le)
  have bd := defect_of_samples approx (by norm_num : (0:ℝ) ≤ 96/1900) (by norm_num)
    (fun i => ⟨pow_nonneg (nn i) _, (pow_le_pow_left₀ (nn i) (rat i) _).trans_eq eq⟩)
  unfold ε at bd
  linarith only [bd,h]


/-- A positive defect forces at least linear growth of the rescaled drops.
The bound also holds when the starting defect is negative. -/
theorem defect_growth [IsFiniteMeasure μ] (hn : ∀ᵐ E ∂μ, 0 ≤ E)
    (ht : 0 < τ) (hq : 0 < q) (j n : ℕ) :
    q^n * (n * max (defectAt μ τ q j) 0) ≤ q * drop μ τ (j+n+1) := by
  have pos (i : ℕ) : 0 ≤ drop μ τ i := by
    rw [diff_eq hn ht]
    apply integral_nonneg_of_ae
    filter_upwards [hn] with E hE
    rw [pow_succ,← mul_one_sub]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (exp_le_one_iff.mpr (by nlinarith)))
  rcases le_total (defectAt μ τ q j) 0 with h|h
  · rw [max_eq_right h,mul_zero,mul_zero]
    exact mul_nonneg hq.le (pos _)
  rw [max_eq_left h]
  have low (k : ℕ) : q^k * defectAt μ τ q j ≤ defectAt μ τ q (j+k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih hq.le).trans (defect_step hn ht q (j+k))
  induction n with
  | zero => simpa using mul_nonneg hq.le (pos (j+1))
  | succ n ih =>
    have b := low n
    unfold defectAt at b
    rw [pow_succ, Nat.cast_succ, show j + (n+1) + 1 = j+n+2 by omega]
    have b' := mul_le_mul_of_nonneg_left b hq.le
    have ih' := mul_le_mul_of_nonneg_left ih hq.le
    unfold defectAt at ih' ⊢
    linarith only [b',ih']

/-- An estimate on phase averages reaches every phase. Continuity is only
needed for the drops, so arbitrary phase-dependent constants cancel. -/
theorem phase_exclusion {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    {ν : Measure X} [ν.IsOpenPosMeasure] (ρ : X → Measure ℝ)
    [∀ x, IsFiniteMeasure (ρ x)] (hn : ∀ x, ∀ᵐ E ∂ρ x, 0 ≤ E)
    (ht : 0 < τ) (cut : exp (-τ*δ) = q)
    (hc : ∀ i : ℕ, Continuous (fun x => drop (ρ x) τ (i+1)))
    (hi : ∀ i : ℕ, Integrable (fun x => drop (ρ x) τ (i+1)) ν)
    (avg : ∀ j : ℕ, (∫ x, drop (ρ x) τ (j+2) ∂ν) ≤ q * ∫ x, drop (ρ x) τ (j+1) ∂ν)
    (x : X) : ρ x (Ioo 0 δ) = 0 := by
  have hq : 0 < q := cut ▸ exp_pos _
  refine exclusion (hn x) ht cut fun j => sub_nonpos.mp ?_
  let f := fun y => max (defectAt (ρ y) τ q j) 0
  have cf : Continuous f :=
    ((hc (j+1)).sub (continuous_const.mul (hc j))).max continuous_const
  have fi : Integrable f ν :=
    ((hi (j+1)).sub ((hi j).const_mul q)).sup (integrable_zero _ _ _)
  have f0 : ∀ y, 0 ≤ f y := fun _ => le_max_right _ _
  let M := ∫ y, drop (ρ y) τ (j+1) ∂ν
  have geo (n : ℕ) : (∫ y, drop (ρ y) τ (j+n+1) ∂ν) ≤ q^n * M := by
    induction n with
    | zero => simp [M]
    | succ n ih =>
      rw [pow_succ',mul_assoc]
      exact (avg (j+n)).trans (mul_le_mul_of_nonneg_left ih hq.le)
  have bound (n : ℕ) : n * (∫ y, f y ∂ν) ≤ q*M := by
    have h := integral_mono ((fi.const_mul (n:ℝ)).const_mul (q^n))
      ((hi (j+n)).const_mul q) (fun y => defect_growth (hn y) ht hq j n)
    simp only [integral_const_mul] at h
    apply le_of_mul_le_mul_left _ (pow_pos hq n)
    exact h.trans ((mul_le_mul_of_nonneg_left (geo n) hq.le).trans_eq (by ring))
  have z : (∫ y, f y ∂ν) = 0 := by
    refine le_antisymm ?_ (integral_nonneg f0)
    by_contra! h
    obtain ⟨n,hn'⟩ := exists_nat_gt (q*M / ∫ y, f y ∂ν)
    exact (bound n).not_gt ((div_lt_iff₀ h).mp hn')
  have ae := (integral_eq_zero_iff_of_nonneg f0 fi).mp z
  have eq : f = fun _ => 0 := (cf.ae_eq_iff_eq ν continuous_const).mp ae
  exact (le_max_left _ _).trans_eq (congrFun eq x)


section
variable {A : ℕ} {D : ℕ → ℕ} {Z : ℕ → ℕ → ThermalBridge.Table}
    (a : 0 < A)
    (cal : Recurrent (fun p k => 2000 ≤ A*D k ∧
      ThermalBridge.pressure (Z p k) (A*D k) ≤ 151/100000))
include a

private theorem rate :
    exp (-(2*(A:ℝ)) * (log (1900/96) / (2*(A:ℝ)))) = 96/1900 := by
  rw [neg_mul,mul_div_cancel₀ _ (by positivity),exp_neg,exp_log (by norm_num)]
  norm_num

include cal

theorem sparse_pressure_transfer (S : StrippedSpectralCore)
    (link : ∀ u ∈ S.cyclicSet, SparseRead (S.diagMeasure u) A D Z) :
    S.proj (Ioo 0 (log (1900/96) / (2*(A:ℝ)))) = 0 := by
  refine spectral_proj_zero_of_cyclic_null S measurableSet_Ioo ?_
  intro u hu
  let fin := S.diag_finite u
  exact exclusion (S.diag_nonneg u) (by positivity) (rate a)
    (sparse_bounds (S.diag_nonneg u) (by positivity) (rate a)
      (pressure_defects cal (link u hu)))

/-- The measured triples may belong to a phase average. Only the positive-time
differences of that average need to decompose continuously into phase readings.
The selected phase need not be an atom or the unique observable phase. -/
theorem phase_pressure_transfer (C : StrippedContinuum)
    (link : ∀ u ∈ C.spec.cyclicSet, ∃ (μ : Measure ℝ) (ρ : C.Character → Measure ℝ),
      IsFiniteMeasure μ ∧ (∀ᵐ E ∂μ, 0 ≤ E) ∧ SparseRead μ A D Z ∧
      ρ C.selected = C.spec.diagMeasure u ∧
      (∀ x, IsFiniteMeasure (ρ x)) ∧ (∀ x, ∀ᵐ E ∂ρ x, 0 ≤ E) ∧
      ∀ j : ℕ, Continuous (fun x => drop (ρ x) (2*A) (j+1)) ∧
        (∫ x, drop (ρ x) (2*A) (j+1) ∂C.phaseMeasure) = drop μ (2*A) (j+1)) :
    C.spec.proj (Ioo 0 (log (1900/96) / (2*(A:ℝ)))) = 0 := by
  refine spectral_proj_zero_of_cyclic_null C.spec measurableSet_Ioo ?_
  intro u hu
  obtain ⟨μ,ρ,fin,hn,read,sel,fins,nns,data⟩ := link u hu
  have b := sparse_bounds hn (by positivity) (rate a) (pressure_defects cal read)
  rw [← sel]
  refine phase_exclusion (ν := C.phaseMeasure) ρ nns (by positivity) (rate a)
    (fun i => (data i).1) (fun i =>
      (data i).1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) ?_ _
  intro j
  rw [(data (j+1)).2, (data j).2]
  exact b j

end
end YMMassGap.Opposite.Moments
