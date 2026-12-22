module

public import MassGap.Opposite.Periodic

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

def defectAt (μ : Measure ℝ) (τ q : ℝ) (j : ℕ) :=
  drop μ τ (j+2) - q * drop μ τ (j+1)

section
variable [IsFiniteMeasure μ]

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

end
end YMMassGap.Opposite.Moments
