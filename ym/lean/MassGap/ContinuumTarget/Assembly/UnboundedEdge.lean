module

public import MassGap.ContinuumTarget.Spectrum
public import MassGap.AxisContinuum.Boost
public import MassGap.Vacuum.Detector
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Real Filter Topology MeasureTheory Finset
open Gromov.Physics
open YMMassGap.ContinuumTarget

namespace YMMassGap.ContinuumTarget.Assembly

private lemma continuous_mink_right (a : X) : Continuous (fun p : X => mink p a) := by
  unfold mink
  fun_prop

theorem Fields.law_boost {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {g : Gauge} {S : Sector H} (F : Fields g S)
    (Λ : Lorentz) (y : H) :
    S.law (F.V Λ y) = (S.law y).map Λ.L := by
  have := S.finite y
  have : IsFiniteMeasure ((S.law y).map Λ.L) := Measure.isFiniteMeasure_map (S.law y) Λ.L
  refine (S.unique_law (F.V Λ y) ((S.law y).map Λ.L) fun a => ?_).symm
  have hsemi : F.V Λ (S.U (Λ.L.symm a) y) = S.U a (F.V Λ y) := by
    simpa using F.semidirect Λ (Λ.L.symm a) y
  rw [← hsemi, (F.V Λ).inner_map_map, S.fourier]
  have hcont : Continuous (fun q : X => Complex.exp (Complex.I * (mink q a : ℂ))) :=
    Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_mink_right a)))
  rw [integral_map Λ.L.continuous.measurable.aemeasurable hcont.aestronglyMeasurable]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  dsimp only
  have hm : mink p (Λ.L.symm a) = mink (Λ.L p) a := by
    simpa using (Λ.metric p (Λ.L.symm a)).symm
  rw [hm]

def hermiteStep (t : ℝ) : ℝ := 3 * t ^ 2 - 2 * t ^ 3

def hermite : ℕ → ℝ → ℝ
  | 0, t => t
  | k + 1, t => hermiteStep (hermite k t)

def hermiteLim (t : ℝ) : ℝ :=
  if t < 1 / 2 then 0 else if t = 1 / 2 then 1 / 2 else 1

private lemma continuous_hermite (k : ℕ) : Continuous (hermite k) := by
  induction k with
  | zero => exact continuous_id
  | succ k ih =>
    simp only [hermite, hermiteStep]
    exact (continuous_const.mul (ih.pow 2)).sub (continuous_const.mul (ih.pow 3))

private lemma hermiteStep_mem_Icc {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ hermiteStep t ∧ hermiteStep t ≤ 1 := by
  unfold hermiteStep
  constructor
  · nlinarith [sq_nonneg t]
  · have h : 1 - (3 * t ^ 2 - 2 * t ^ 3) = (1 - t) ^ 2 * (1 + 2 * t) := by ring
    nlinarith [sq_nonneg (1 - t)]

private lemma hermiteStep_symm (t : ℝ) : hermiteStep (1 - t) = 1 - hermiteStep t := by
  unfold hermiteStep; ring

private lemma hermiteStep_half : hermiteStep (1 / 2) = 1 / 2 := by
  unfold hermiteStep; norm_num

private lemma hermiteStep_le_self {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1 / 2) :
    hermiteStep t ≤ t := by
  unfold hermiteStep
  have h : t - (3 * t ^ 2 - 2 * t ^ 3) = t * (1 - t) * (1 - 2 * t) := by ring
  have h1 : 0 ≤ 1 - t := by linarith
  have h2 : 0 ≤ 1 - 2 * t := by linarith
  have h3 : 0 ≤ t * (1 - t) * (1 - 2 * t) := by positivity
  linarith

private lemma hermite_mem_Icc (k : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ hermite k t ∧ hermite k t ≤ 1 := by
  induction k with
  | zero => exact ⟨ht0, ht1⟩
  | succ k ih => exact hermiteStep_mem_Icc ih.1 ih.2

private lemma hermite_symm (k : ℕ) (t : ℝ) : hermite k (1 - t) = 1 - hermite k t := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [hermite, ih, hermiteStep_symm]

private lemma hermite_half (k : ℕ) : hermite k (1 / 2) = 1 / 2 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [hermite, ih, hermiteStep_half]

private lemma hermite_le_half (k : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht : t < 1 / 2) :
    hermite k t ≤ t ∧ hermite k t < 1 / 2 := by
  induction k with
  | zero => exact ⟨le_rfl, ht⟩
  | succ k ih =>
    have h0 := (hermite_mem_Icc k ht0 (by linarith)).1
    have hstep := hermiteStep_le_self h0 ih.2.le
    exact ⟨hstep.trans ih.1, lt_of_le_of_lt hstep ih.2⟩

private lemma hermite_antitone_lower {t : ℝ} (ht0 : 0 ≤ t) (ht : t < 1 / 2) :
    Antitone (fun k => hermite k t) := by
  refine antitone_nat_of_succ_le fun k => ?_
  have h0 := (hermite_mem_Icc k ht0 (by linarith)).1
  have hlt := (hermite_le_half k ht0 ht).2
  exact hermiteStep_le_self h0 hlt.le

private lemma hermite_tendsto_lower {t : ℝ} (ht0 : 0 ≤ t) (ht : t < 1 / 2) :
    Tendsto (fun k => hermite k t) atTop (𝓝 0) := by
  have hanti := hermite_antitone_lower ht0 ht
  have hbdd : BddBelow (Set.range fun k => hermite k t) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; exact (hermite_mem_Icc k ht0 (by linarith)).1⟩
  have hconv := tendsto_atTop_ciInf hanti hbdd
  set L : ℝ := ⨅ k, hermite k t
  have hL0 : 0 ≤ L := le_ciInf fun k => (hermite_mem_Icc k ht0 (by linarith)).1
  have hLt : L ≤ t := ciInf_le hbdd 0
  have hstep_lim : Tendsto (fun k => hermite (k + 1) t) atTop (𝓝 (hermiteStep L)) := by
    have hc : Continuous hermiteStep := by unfold hermiteStep; fun_prop
    exact (hc.continuousAt (x := L)).tendsto.comp hconv
  have hshift : Tendsto (fun k => hermite (k + 1) t) atTop (𝓝 L) :=
    (tendsto_add_atTop_iff_nat 1).mpr hconv
  have hfix : hermiteStep L = L := tendsto_nhds_unique hstep_lim hshift
  have hfac : L * (1 - L) * (1 - 2 * L) = 0 := by
    unfold hermiteStep at hfix; linarith
  have h1L : 1 - L ≠ 0 := by linarith
  have h2L : 1 - 2 * L ≠ 0 := by linarith
  have hL_zero : L = 0 := by
    rcases mul_eq_zero.mp hfac with h1 | h2
    · rcases mul_eq_zero.mp h1 with hL | h1L'
      · exact hL
      · exact absurd h1L' h1L
    · exact absurd h2 h2L
  simpa [hL_zero] using hconv

private lemma hermite_tendsto {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Tendsto (fun k => hermite k t) atTop (𝓝 (hermiteLim t)) := by
  unfold hermiteLim
  split_ifs with hlt heq
  · exact hermite_tendsto_lower ht0 hlt
  · subst heq
    simp_rw [hermite_half]
    exact tendsto_const_nhds
  · have hgt : 1 / 2 < t := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
    have h1 := hermite_tendsto_lower (t := 1 - t) (by linarith) (by linarith)
    have h2 : Tendsto (fun k => 1 - hermite k (1 - t)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub h1
    simpa [hermite_symm] using h2

private lemma hermiteLim_measurable : Measurable hermiteLim := by
  unfold hermiteLim
  refine Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const ?_
  exact Measurable.ite (measurableSet_eq_fun measurable_id measurable_const)
    measurable_const measurable_const

def convMul (c d : ℤ →₀ ℝ) : ℤ →₀ ℝ :=
  c.sum fun m r => d.sum fun n s => Finsupp.single (m + n) (r * s)

def evalOp {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : Sector H) (a₀ : X) (c : ℤ →₀ ℝ) (x : H) : H :=
  c.sum fun m r => (r : ℂ) • S.U ((m : ℝ) • a₀) x

def evalSym (a₀ : X) (c : ℤ →₀ ℝ) (p : X) : ℂ :=
  c.sum fun m r => (r : ℂ) * Complex.exp (Complex.I * ((m : ℝ) * mink p a₀ : ℂ))

private lemma evalOp_add {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : Sector H) (a₀ : X) (c d : ℤ →₀ ℝ) (x : H) :
    evalOp S a₀ (c + d) x = evalOp S a₀ c x + evalOp S a₀ d x := by
  unfold evalOp
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [add_smul])

private lemma evalOp_sub {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : Sector H) (a₀ : X) (c d : ℤ →₀ ℝ) (x : H) :
    evalOp S a₀ (c - d) x = evalOp S a₀ c x - evalOp S a₀ d x := by
  have h : c = (c - d) + d := (sub_add_cancel c d).symm
  have h1 := evalOp_add S a₀ (c - d) d x
  rw [← h] at h1
  exact eq_sub_of_add_eq h1.symm

private lemma evalSym_single (a₀ : X) (m : ℤ) (r : ℝ) (p : X) :
    evalSym a₀ (Finsupp.single m r) p =
      (r : ℂ) * Complex.exp (Complex.I * ((m : ℝ) * mink p a₀ : ℂ)) := by
  simp [evalSym]

private lemma evalSym_add (a₀ : X) (c d : ℤ →₀ ℝ) (p : X) :
    evalSym a₀ (c + d) p = evalSym a₀ c p + evalSym a₀ d p := by
  unfold evalSym
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [add_mul])

private lemma evalSym_sub (a₀ : X) (c d : ℤ →₀ ℝ) (p : X) :
    evalSym a₀ (c - d) p = evalSym a₀ c p - evalSym a₀ d p := by
  have h : c = (c - d) + d := (sub_add_cancel c d).symm
  have h1 := evalSym_add a₀ (c - d) d p
  rw [← h] at h1
  exact eq_sub_of_add_eq h1.symm

private lemma evalSym_smul (a₀ : X) (t : ℝ) (c : ℤ →₀ ℝ) (p : X) :
    evalSym a₀ (t • c) p = (t : ℂ) * evalSym a₀ c p := by
  unfold evalSym
  rw [Finsupp.sum_smul_index' (fun _ => by simp)]
  simp only [Finsupp.sum, smul_eq_mul, Complex.ofReal_mul, Finset.mul_sum, mul_assoc]

private lemma evalSym_convMul (a₀ : X) (c d : ℤ →₀ ℝ) (p : X) :
    evalSym a₀ (convMul c d) p = evalSym a₀ c p * evalSym a₀ d p := by
  unfold convMul evalSym
  rw [Finsupp.sum_sum_index (fun _ => by simp) (fun _ _ _ => by simp [add_mul])]
  change ∑ m ∈ c.support, (d.sum fun n s => Finsupp.single (m + n) (c m * s)).sum
      (fun k r => (r : ℂ) * Complex.exp (Complex.I * ((k : ℝ) * mink p a₀ : ℂ))) =
    (∑ m ∈ c.support, (c m : ℂ) * Complex.exp (Complex.I * ((m : ℝ) * mink p a₀ : ℂ))) *
      (∑ n ∈ d.support, (d n : ℂ) * Complex.exp (Complex.I * ((n : ℝ) * mink p a₀ : ℂ)))
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum, Finsupp.sum_sum_index (fun _ => by simp) (fun _ _ _ => by simp [add_mul])]
  rw [Finsupp.sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finsupp.sum_single_index (by simp), Complex.ofReal_mul, Int.cast_add, Complex.ofReal_add]
  have hexp : Complex.exp (Complex.I * (((m : ℝ) + (n : ℝ)) * mink p a₀ : ℂ)) =
      Complex.exp (Complex.I * ((m : ℝ) * mink p a₀ : ℂ)) *
        Complex.exp (Complex.I * ((n : ℝ) * mink p a₀ : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]; ring

private lemma evalOp_vac_orth {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (S : Sector H) (a₀ : X) (c : ℤ →₀ ℝ) {x : H} (hx : inner ℂ S.Ω x = 0) :
    inner ℂ S.Ω (evalOp S a₀ c x) = 0 := by
  rw [evalOp, Finsupp.sum, inner_sum]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [inner_smul_right]
  have h1 : inner ℂ S.Ω (S.U ((m : ℝ) • a₀) x) = inner ℂ S.Ω x := by
    simpa [S.u_vac] using (S.U ((m : ℝ) • a₀)).inner_map_map S.Ω x
  rw [h1, hx, mul_zero]

private lemma mink_add_right (p a b : X) : mink p (a + b) = mink p a + mink p b := by
  simp only [mink, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma mink_smul_right (p : X) (r : ℝ) (a : X) : mink p (r • a) = r * mink p a := by
  simp only [mink, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

private lemma integrable_finset_sum_c {ι : Type*} {μ : Measure X} (s : Finset ι)
    (f : ι → X → ℂ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun p => ∑ i ∈ s, f i p) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_c {ι : Type*} {μ : Measure X} (s : Finset ι)
    (f : ι → X → ℂ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ p, (∑ i ∈ s, f i p) ∂μ = ∑ i ∈ s, ∫ p, f i p ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hfa : Integrable (f a) μ := hf a (Finset.mem_insert_self a t)
    have hft : Integrable (fun p => ∑ i ∈ t, f i p) μ :=
      integrable_finset_sum_c t f fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add hfa hft, ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma evalOp_fourier {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (S : Sector H) (a₀ : X) (c : ℤ →₀ ℝ) (x : H) (b : X) :
    inner ℂ (evalOp S a₀ c x) (S.U b (evalOp S a₀ c x)) =
      ∫ p, (starRingEnd ℂ (evalSym a₀ c p) * evalSym a₀ c p) *
        Complex.exp (Complex.I * (mink p b : ℂ)) ∂S.law x := by
  have := S.finite x
  rw [evalOp, Finsupp.sum, map_sum, inner_sum]
  have hterm : ∀ m n : ℤ,
      inner ℂ ((c m : ℂ) • S.U ((m : ℝ) • a₀) x) (S.U b ((c n : ℂ) • S.U ((n : ℝ) • a₀) x)) =
        ∫ p, ((c m : ℂ) * starRingEnd ℂ (Complex.exp (Complex.I * ((m : ℝ) * mink p a₀ : ℂ)))) *
          ((c n : ℂ) * Complex.exp (Complex.I * ((n : ℝ) * mink p a₀ : ℂ))) *
          Complex.exp (Complex.I * (mink p b : ℂ)) ∂S.law x := by
    intro m n
    rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← S.u_add]
    have hshift : inner ℂ (S.U ((m : ℝ) • a₀) x) (S.U (b + (n : ℝ) • a₀) x) =
        inner ℂ x (S.U (b + ((n : ℝ) - (m : ℝ)) • a₀) x) := by
      have h1 := (S.U (-((m : ℝ) • a₀))).inner_map_map (S.U ((m : ℝ) • a₀) x)
        (S.U (b + (n : ℝ) • a₀) x)
      rw [← S.u_add, ← S.u_add, neg_add_cancel, S.u_zero] at h1
      have ha : -((m : ℝ) • a₀) + (b + (n : ℝ) • a₀) = b + ((n : ℝ) - (m : ℝ)) • a₀ := by
        ext i; simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [ha] at h1
      exact h1.symm
    rw [hshift, S.fourier, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    dsimp only
    have hconj : starRingEnd ℂ (Complex.exp (Complex.I * ((m : ℝ) * mink p a₀ : ℂ))) =
        Complex.exp (-(Complex.I * ((m : ℝ) * mink p a₀ : ℂ))) := by
      rw [← Complex.exp_conj]
      congr 1
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
      ring
    rw [hconj, mink_add_right, mink_smul_right]
    have hexp : Complex.exp (Complex.I * ((mink p b + ((n : ℝ) - (m : ℝ)) * mink p a₀ : ℝ) : ℂ)) =
        Complex.exp (-(Complex.I * ((m : ℝ) * mink p a₀ : ℂ))) *
          Complex.exp (Complex.I * ((n : ℝ) * mink p a₀ : ℂ)) *
          Complex.exp (Complex.I * (mink p b : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [hexp]; ring
  have hint : ∀ m n : ℤ, Integrable (fun p : X =>
      ((c m : ℂ) * starRingEnd ℂ (Complex.exp (Complex.I * ((m : ℝ) * mink p a₀ : ℂ)))) *
        ((c n : ℂ) * Complex.exp (Complex.I * ((n : ℝ) * mink p a₀ : ℂ))) *
        Complex.exp (Complex.I * (mink p b : ℂ))) (S.law x) := by
    intro m n
    have hc : Continuous (fun p : X =>
        ((c m : ℂ) * starRingEnd ℂ (Complex.exp (Complex.I * ((m : ℝ) * mink p a₀ : ℂ)))) *
          ((c n : ℂ) * Complex.exp (Complex.I * ((n : ℝ) * mink p a₀ : ℂ))) *
          Complex.exp (Complex.I * (mink p b : ℂ))) := by
      have h1 : Continuous (fun p : X => Complex.exp (Complex.I * ((m : ℝ) * mink p a₀ : ℂ))) :=
        Complex.continuous_exp.comp (continuous_const.mul
          (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_mink_right a₀))))
      have h2 : Continuous (fun p : X => Complex.exp (Complex.I * ((n : ℝ) * mink p a₀ : ℂ))) :=
        Complex.continuous_exp.comp (continuous_const.mul
          (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_mink_right a₀))))
      have h3 : Continuous (fun p : X => Complex.exp (Complex.I * (mink p b : ℂ))) :=
        Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_mink_right b)))
      exact ((continuous_const.mul (Complex.continuous_conj.comp h1)).mul
        (continuous_const.mul h2)).mul h3
    refine (integrable_const (|c m| * |c n|)).mono' hc.aestronglyMeasurable
      (Eventually.of_forall fun p => ?_)
    have hnorm : ∀ r : ℝ, ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := fun r => by simp
    simp only [norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs]
    rw [show ((m : ℝ) * mink p a₀ : ℂ) = (((m : ℝ) * mink p a₀ : ℝ) : ℂ) by push_cast; rfl,
      show ((n : ℝ) * mink p a₀ : ℂ) = (((n : ℝ) * mink p a₀ : ℝ) : ℂ) by push_cast; rfl,
      hnorm, hnorm, hnorm]
    simp
  have hlhs : ∑ m ∈ c.support, inner ℂ ((c m : ℂ) • S.U ((m : ℝ) • a₀) x)
      (∑ n ∈ c.support, S.U b ((c n : ℂ) • S.U ((n : ℝ) • a₀) x)) =
      ∑ m ∈ c.support, ∑ n ∈ c.support,
        ∫ p, ((c m : ℂ) * starRingEnd ℂ (Complex.exp (Complex.I * ((m : ℝ) * mink p a₀ : ℂ)))) *
          ((c n : ℂ) * Complex.exp (Complex.I * ((n : ℝ) * mink p a₀ : ℂ))) *
          Complex.exp (Complex.I * (mink p b : ℂ)) ∂S.law x := by
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun n _ => hterm m n
  have hsum_lhs : (∑ n ∈ c.support, inner ℂ (∑ m ∈ c.support, (c m : ℂ) • S.U ((m : ℝ) • a₀) x)
      (S.U b ((c n : ℂ) • S.U ((n : ℝ) • a₀) x))) =
      ∑ m ∈ c.support, inner ℂ ((c m : ℂ) • S.U ((m : ℝ) • a₀) x)
        (∑ n ∈ c.support, S.U b ((c n : ℂ) • S.U ((n : ℝ) • a₀) x)) := by
    simp_rw [sum_inner, inner_sum]
    rw [Finset.sum_comm]
  rw [hsum_lhs, hlhs]
  have hswap : (∑ m ∈ c.support, ∑ n ∈ c.support,
      ∫ p, ((c m : ℂ) * starRingEnd ℂ (Complex.exp (Complex.I * ((m : ℝ) * mink p a₀ : ℂ)))) *
        ((c n : ℂ) * Complex.exp (Complex.I * ((n : ℝ) * mink p a₀ : ℂ))) *
        Complex.exp (Complex.I * (mink p b : ℂ)) ∂S.law x) =
      ∫ p, ∑ m ∈ c.support, ∑ n ∈ c.support,
        ((c m : ℂ) * starRingEnd ℂ (Complex.exp (Complex.I * ((m : ℝ) * mink p a₀ : ℂ)))) *
          ((c n : ℂ) * Complex.exp (Complex.I * ((n : ℝ) * mink p a₀ : ℂ))) *
          Complex.exp (Complex.I * (mink p b : ℂ)) ∂S.law x := by
    rw [integral_finset_sum_c _ _ fun m _ =>
      integrable_finset_sum_c _ _ fun n _ => hint m n]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [integral_finset_sum_c _ _ fun n _ => hint m n]
  rw [hswap]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  dsimp only
  simp only [evalSym, Finsupp.sum, map_sum, map_mul, Complex.conj_ofReal,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]

def cosFilterGen : ℤ →₀ ℝ :=
  (1 / 2 : ℝ) • Finsupp.single (0 : ℤ) (1 : ℝ) -
    (1 / 4 : ℝ) • Finsupp.single (1 : ℤ) (1 : ℝ) -
    (1 / 4 : ℝ) • Finsupp.single (-1 : ℤ) (1 : ℝ)

def hermitePoly : ℕ → ℤ →₀ ℝ
  | 0 => cosFilterGen
  | k + 1 => (3 : ℝ) • convMul (hermitePoly k) (hermitePoly k) -
      (2 : ℝ) • convMul (convMul (hermitePoly k) (hermitePoly k)) (hermitePoly k)

private lemma evalSym_cosFilterGen (a₀ : X) (p : X) :
    evalSym a₀ cosFilterGen p = (((1 - Real.cos (mink p a₀)) / 2 : ℝ) : ℂ) := by
  unfold cosFilterGen
  rw [evalSym_sub, evalSym_sub, evalSym_smul, evalSym_smul, evalSym_smul,
    evalSym_single, evalSym_single, evalSym_single]
  push_cast
  have hneg : Complex.I * (-1 * (mink p a₀ : ℂ)) = -(Complex.I * (mink p a₀ : ℂ)) := by ring
  rw [hneg]
  simp only [zero_mul, mul_zero, Complex.exp_zero, one_mul, mul_one]
  rw [Complex.cos]
  have h1 : (mink p a₀ : ℂ) * Complex.I = Complex.I * (mink p a₀ : ℂ) := by ring
  have h2 : -(mink p a₀ : ℂ) * Complex.I = -(Complex.I * (mink p a₀ : ℂ)) := by ring
  rw [h1, h2]
  ring

private lemma evalSym_hermitePoly (a₀ : X) (k : ℕ) (p : X) :
    evalSym a₀ (hermitePoly k) p =
      ((hermite k ((1 - Real.cos (mink p a₀)) / 2) : ℝ) : ℂ) := by
  induction k with
  | zero => exact evalSym_cosFilterGen a₀ p
  | succ k ih =>
    simp only [hermitePoly, hermite, hermiteStep]
    rw [evalSym_sub, evalSym_smul, evalSym_smul, evalSym_convMul, evalSym_convMul,
      evalSym_convMul, ih]
    push_cast; ring

def lightCoord (s : ℝ) (p : X) : ℝ := p 0 + s * p 1

private lemma lightCoord_nonneg {s : ℝ} (hs : s = 1 ∨ s = -1) {p : X} (hp : Forward p) :
    0 ≤ lightCoord s p := by
  have cone := hp.2
  norm_num [mink, sign, Fin.sum_univ_four] at cone
  have hp1 : |p 1| ≤ p 0 :=
    (sq_le_sq₀ (abs_nonneg _) hp.1).mp (by
      rw [sq_abs]; nlinarith [sq_nonneg (p 2), sq_nonneg (p 3)])
  rcases hs with rfl | rfl
  · unfold lightCoord; linarith [neg_le_abs (p 1)]
  · unfold lightCoord; linarith [le_abs_self (p 1)]

private lemma exists_dyadic_interval {r : ℝ} (hr : 0 < r) :
    ∃ n : ℤ, (2 : ℝ) ^ n ≤ r ∧ r ≤ 3 * (2 : ℝ) ^ n := by
  let n : ℤ := Int.floor (Real.log r / Real.log 2)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlo : (n : ℝ) ≤ Real.log r / Real.log 2 := Int.floor_le _
  have hhi : Real.log r / Real.log 2 < (n : ℝ) + 1 := Int.lt_floor_add_one _
  have hlo' : (n : ℝ) * Real.log 2 ≤ Real.log r := (le_div_iff₀ hlog2).mp hlo
  have hhi' : Real.log r < ((n : ℝ) + 1) * Real.log 2 := (div_lt_iff₀ hlog2).mp hhi
  have hpow : (2 : ℝ) ^ n = Real.exp ((n : ℝ) * Real.log 2) := by
    rw [← Real.rpow_intCast (2 : ℝ) n, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
  refine ⟨n, ?_, ?_⟩
  · rw [hpow, ← Real.exp_log hr]
    exact Real.exp_le_exp.mpr hlo'
  · have hlt2 : r < 2 * (2 : ℝ) ^ n := by
      rw [hpow, ← Real.exp_log hr]
      have h2 : 2 * Real.exp ((n : ℝ) * Real.log 2) = Real.exp (((n : ℝ) + 1) * Real.log 2) := by
        rw [add_mul, one_mul, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2), mul_comm]
      rw [h2]
      exact Real.exp_lt_exp.mpr hhi'
    have hpos : 0 < (2 : ℝ) ^ n := zpow_pos (by norm_num) n
    linarith

theorem Fields.unbounded_edge {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {g : Gauge} {S : Sector H} (F : Fields g S) (M : ℝ) :
    ∃ (z : H) (hz : S.center z ≠ 0), M ≤ (Vacuum.detector S hz).edge := by
  obtain ⟨i, j, k, l, f, hx0_ne⟩ := F.excited
  let x₀ : H := S.center (F.Φ (g.curvaturePair i j k l) f F.vacuum : H)
  have hx₀_orth : inner ℂ S.Ω x₀ = 0 := S.centered _
  have hx₀_ne : x₀ ≠ 0 := hx0_ne
  have := S.finite x₀

  have hpos_p0 : 0 < S.law x₀ {p : X | 0 < p 0} := by
    have hmass : (S.law x₀).real Set.univ = ‖x₀‖ ^ 2 := S.mass x₀
    have hne0 : S.law x₀ Set.univ ≠ 0 := by
      intro h0
      have hsq : ‖x₀‖ ^ 2 = 0 := by simpa [Measure.real, h0] using hmass.symm
      exact hx₀_ne (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
    have hcompl : S.law x₀ {p : X | 0 < p 0}ᶜ = 0 := ae_iff.mp (S.no_extra_zero hx₀_orth)
    have huniv : S.law x₀ Set.univ ≤
        S.law x₀ {p : X | 0 < p 0} + S.law x₀ {p : X | 0 < p 0}ᶜ := by
      rw [← Set.union_compl_self {p : X | 0 < p 0}]
      exact measure_union_le _ _
    rw [hcompl, add_zero] at huniv
    exact pos_iff_ne_zero.mpr fun h0 => hne0 (nonpos_iff_eq_zero.mp (huniv.trans_eq h0))
  have hsub_pm : {p : X | 0 < p 0} ⊆
      {p : X | 0 < lightCoord 1 p} ∪ {p : X | 0 < lightCoord (-1) p} := by
    intro p hp
    simp only [Set.mem_union, Set.mem_ofPred_eq, lightCoord] at hp ⊢
    by_contra h
    push Not at h
    linarith
  have hs_ex : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ 0 < S.law x₀ {p : X | 0 < lightCoord s p} := by
    by_contra h
    push Not at h
    have h1 : S.law x₀ {p : X | 0 < lightCoord 1 p} = 0 :=
      nonpos_iff_eq_zero.mp (h 1 (Or.inl rfl))
    have h2 : S.law x₀ {p : X | 0 < lightCoord (-1) p} = 0 :=
      nonpos_iff_eq_zero.mp (h (-1) (Or.inr rfl))
    have hle : S.law x₀ {p : X | 0 < p 0} ≤ 0 :=
      (measure_mono hsub_pm).trans ((measure_union_le _ _).trans (by simp [h1, h2]))
    exact (lt_of_lt_of_le hpos_p0 hle).false
  obtain ⟨s, hs, hpos_s⟩ := hs_ex

  have hdyad_sub : {p : X | 0 < lightCoord s p} ⊆
      ⋃ n : ℤ, {p : X | (2 : ℝ) ^ n ≤ lightCoord s p ∧ lightCoord s p ≤ 3 * (2 : ℝ) ^ n} := by
    intro p hp
    obtain ⟨n, hlo, hhi⟩ := exists_dyadic_interval hp
    exact Set.mem_iUnion.mpr ⟨n, hlo, hhi⟩
  have hband_ex : ∃ n : ℤ,
      0 < S.law x₀ {p : X | (2 : ℝ) ^ n ≤ lightCoord s p ∧ lightCoord s p ≤ 3 * (2 : ℝ) ^ n} := by
    by_contra h
    push Not at h
    have hnull : S.law x₀ (⋃ n : ℤ,
        {p : X | (2 : ℝ) ^ n ≤ lightCoord s p ∧ lightCoord s p ≤ 3 * (2 : ℝ) ^ n}) = 0 :=
      measure_iUnion_null fun n => nonpos_iff_eq_zero.mp (h n)
    have hle : S.law x₀ {p : X | 0 < lightCoord s p} ≤ 0 :=
      (measure_mono hdyad_sub).trans hnull.le
    exact (lt_of_lt_of_le hpos_s hle).false
  obtain ⟨n₀, hband_pos⟩ := hband_ex
  set δ : ℝ := (2 : ℝ) ^ n₀
  have hδ : 0 < δ := zpow_pos (by norm_num) n₀

  let h : ℝ := Real.pi / (2 * δ)
  have hh_pos : 0 < h := by positivity
  let a₀ : X := h • (eVec 0 - s • eVec 1)
  have hmink_a₀ : ∀ p : X, mink p a₀ = h * lightCoord s p := by
    intro p
    simp only [a₀, lightCoord, mink, sign, Fin.sum_univ_four, eVec,
      Pi.sub_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    norm_num
    ring
  let μfun : X → ℝ := fun p => (1 - Real.cos (mink p a₀)) / 2
  have hμ_mem : ∀ p : X, 0 ≤ μfun p ∧ μfun p ≤ 1 := fun p => by
    have h1 := Real.neg_one_le_cos (mink p a₀)
    have h2 := Real.cos_le_one (mink p a₀)
    dsimp [μfun]; constructor <;> linarith
  have hμ_cont : Continuous μfun := by
    dsimp [μfun]
    exact (continuous_const.sub (Real.continuous_cos.comp (continuous_mink_right a₀))).div_const 2

  let yseq : ℕ → H := fun k => evalOp S a₀ (hermitePoly k) x₀
  have hdiff_norm : ∀ m n : ℕ, ‖yseq m - yseq n‖ ^ 2 =
      ∫ p, (hermite m (μfun p) - hermite n (μfun p)) ^ 2 ∂S.law x₀ := by
    intro m n
    have hsub : yseq m - yseq n = evalOp S a₀ (hermitePoly m - hermitePoly n) x₀ :=
      (evalOp_sub S a₀ (hermitePoly m) (hermitePoly n) x₀).symm
    rw [hsub]
    have hinner := evalOp_fourier S a₀ (hermitePoly m - hermitePoly n) x₀ 0
    rw [S.u_zero] at hinner
    have hre := congrArg Complex.re hinner
    have hnorm_sq : (inner ℂ (evalOp S a₀ (hermitePoly m - hermitePoly n) x₀)
        (evalOp S a₀ (hermitePoly m - hermitePoly n) x₀)).re =
        ‖evalOp S a₀ (hermitePoly m - hermitePoly n) x₀‖ ^ 2 :=
      inner_self_eq_norm_sq (𝕜 := ℂ) _
    rw [hnorm_sq] at hre
    rw [hre]
    have hsimp : ∀ p : X,
        (starRingEnd ℂ (evalSym a₀ (hermitePoly m - hermitePoly n) p) *
          evalSym a₀ (hermitePoly m - hermitePoly n) p) *
          Complex.exp (Complex.I * (mink p 0 : ℂ)) =
        (((hermite m (μfun p) - hermite n (μfun p)) ^ 2 : ℝ) : ℂ) := by
      intro p
      have hm0 : mink p 0 = 0 := by simp [mink]
      rw [hm0, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
        evalSym_sub, evalSym_hermitePoly, evalSym_hermitePoly, ← Complex.ofReal_sub,
        Complex.conj_ofReal, ← Complex.ofReal_mul, sq]
    simp_rw [hsimp]
    have hint_c : Integrable (fun p : X =>
        (((hermite m (μfun p) - hermite n (μfun p)) ^ 2 : ℝ) : ℂ)) (S.law x₀) := by
      refine (integrable_const (4 : ℝ)).mono'
        (Complex.continuous_ofReal.comp
          ((((continuous_hermite m).comp hμ_cont).sub
            ((continuous_hermite n).comp hμ_cont)).pow 2)).aestronglyMeasurable
        (Eventually.of_forall fun p => by
          rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
          have h1 := hermite_mem_Icc m (hμ_mem p).1 (hμ_mem p).2
          have h2 := hermite_mem_Icc n (hμ_mem p).1 (hμ_mem p).2
          nlinarith)
    have hre_int := Complex.reCLM.integral_comp_comm hint_c
    rw [← Complex.reCLM_apply, ← hre_int]
    simp only [Complex.reCLM_apply, Complex.ofReal_re]
  have hcauchy : CauchySeq yseq := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hlim0 : Tendsto (fun k : ℕ =>
        ∫ p, (hermite k (μfun p) - hermiteLim (μfun p)) ^ 2 ∂S.law x₀) atTop (𝓝 0) := by
      have h0 : (0 : ℝ) = ∫ _p : X, (0 : ℝ) ∂S.law x₀ := by simp
      rw [h0]
      refine tendsto_integral_of_dominated_convergence (fun _ => (4 : ℝ))
        (fun k => ((((continuous_hermite k).comp hμ_cont).measurable.sub
          (hermiteLim_measurable.comp hμ_cont.measurable)).pow_const 2).aestronglyMeasurable)
        (integrable_const 4)
        (fun k => Eventually.of_forall fun p => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have h1 := hermite_mem_Icc k (hμ_mem p).1 (hμ_mem p).2
          have h2 : 0 ≤ hermiteLim (μfun p) ∧ hermiteLim (μfun p) ≤ 1 := by
            unfold hermiteLim; split_ifs <;> norm_num
          nlinarith)
        (Eventually.of_forall fun p => by
          have ht := (hermite_tendsto (hμ_mem p).1 (hμ_mem p).2).sub_const (hermiteLim (μfun p))
          simpa using ht.pow 2)
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (hlim0.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε ^ 2 / 4)))
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    have hint : ∀ k : ℕ, Integrable (fun p => (hermite k (μfun p) - hermiteLim (μfun p)) ^ 2)
        (S.law x₀) := fun k =>
      (integrable_const (4 : ℝ)).mono'
        ((((continuous_hermite k).comp hμ_cont).measurable.sub
          (hermiteLim_measurable.comp hμ_cont.measurable)).pow_const 2).aestronglyMeasurable
        (Eventually.of_forall fun p => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have h1 := hermite_mem_Icc k (hμ_mem p).1 (hμ_mem p).2
          have h2 : 0 ≤ hermiteLim (μfun p) ∧ hermiteLim (μfun p) ≤ 1 := by
            unfold hermiteLim; split_ifs <;> norm_num
          nlinarith)
    have htri : ‖yseq m - yseq n‖ ^ 2 ≤
        2 * ∫ p, (hermite m (μfun p) - hermiteLim (μfun p)) ^ 2 ∂S.law x₀ +
        2 * ∫ p, (hermite n (μfun p) - hermiteLim (μfun p)) ^ 2 ∂S.law x₀ := by
      rw [hdiff_norm m n, ← integral_const_mul, ← integral_const_mul,
        ← integral_add ((hint m).const_mul 2) ((hint n).const_mul 2)]
      refine integral_mono_ae ?_ (((hint m).const_mul 2).add ((hint n).const_mul 2))
        (Eventually.of_forall fun p => ?_)
      · refine (integrable_const (4 : ℝ)).mono'
          ((((continuous_hermite m).comp hμ_cont).sub
            ((continuous_hermite n).comp hμ_cont)).pow 2).aestronglyMeasurable
          (Eventually.of_forall fun p => by
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            have h1 := hermite_mem_Icc m (hμ_mem p).1 (hμ_mem p).2
            have h2 := hermite_mem_Icc n (hμ_mem p).1 (hμ_mem p).2
            nlinarith)
      · nlinarith [sq_nonneg ((hermite m (μfun p) - hermiteLim (μfun p)) +
          (hermite n (μfun p) - hermiteLim (μfun p)))]
    have hlt : ‖yseq m - yseq n‖ ^ 2 < ε ^ 2 := by
      have hm' := hN m hm
      have hn' := hN n hn
      linarith
    exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hlt
  obtain ⟨y, hy_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have := S.finite y

  let w : X → ℝ := fun p => (hermiteLim (μfun p)) ^ 2
  have hw_nn : ∀ p, 0 ≤ w p := fun _ => sq_nonneg _
  have hw_le1 : ∀ p, w p ≤ 1 := fun p => by
    dsimp [w]
    have h2 : 0 ≤ hermiteLim (μfun p) ∧ hermiteLim (μfun p) ≤ 1 := by
      unfold hermiteLim; split_ifs <;> norm_num
    nlinarith
  have hw_meas : Measurable w := (hermiteLim_measurable.comp hμ_cont.measurable).pow_const 2
  let ν : Measure X := (S.law x₀).withDensity (fun p => ENNReal.ofReal (w p))
  have hν_fin : IsFiniteMeasure ν := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ]
    calc
      ∫⁻ p in Set.univ, ENNReal.ofReal (w p) ∂S.law x₀
          ≤ ∫⁻ _p in Set.univ, (1 : ENNReal) ∂S.law x₀ := by
            refine setLIntegral_mono' MeasurableSet.univ fun p _ => ?_
            exact ENNReal.ofReal_le_one.mpr (hw_le1 p)
      _ = S.law x₀ Set.univ := by simp
      _ < ⊤ := measure_lt_top (S.law x₀) Set.univ
  have hlaw_y : S.law y = ν := by
    refine (S.unique_law y ν fun b => ?_).symm
    have hlhs : Tendsto (fun k => inner ℂ (yseq k) (S.U b (yseq k))) atTop
        (𝓝 (inner ℂ y (S.U b y))) :=
      hy_lim.inner ((S.U b).continuous.continuousAt.tendsto.comp hy_lim)
    have hcont_b : Continuous (fun p : X => Complex.exp (Complex.I * (mink p b : ℂ))) :=
      Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_mink_right b)))
    have hrhs : Tendsto (fun k => inner ℂ (yseq k) (S.U b (yseq k))) atTop
        (𝓝 (∫ p, (w p : ℂ) * Complex.exp (Complex.I * (mink p b : ℂ)) ∂S.law x₀)) := by
      have heq : (fun k => inner ℂ (yseq k) (S.U b (yseq k))) =
          fun k => ∫ p, ((hermite k (μfun p) ^ 2 : ℝ) : ℂ) *
            Complex.exp (Complex.I * (mink p b : ℂ)) ∂S.law x₀ := by
        funext k
        rw [evalOp_fourier S a₀ (hermitePoly k) x₀ b]
        refine integral_congr_ae (Eventually.of_forall fun p => ?_)
        dsimp only
        rw [evalSym_hermitePoly, Complex.conj_ofReal, ← Complex.ofReal_mul, sq]
      rw [heq]
      refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
        (fun k => ((Complex.continuous_ofReal.comp
          (((continuous_hermite k).comp hμ_cont).pow 2)).mul hcont_b).aestronglyMeasurable)
        (integrable_const 1)
        (fun k => Eventually.of_forall fun p => by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _),
            show ‖Complex.exp (Complex.I * (mink p b : ℂ))‖ = 1 by simp, mul_one]
          have h1 := hermite_mem_Icc k (hμ_mem p).1 (hμ_mem p).2
          nlinarith)
        (Eventually.of_forall fun p =>
          (Complex.continuous_ofReal.continuousAt.tendsto.comp
            ((hermite_tendsto (hμ_mem p).1 (hμ_mem p).2).pow 2)).mul tendsto_const_nhds)
    have huniq := tendsto_nhds_unique hlhs hrhs
    rw [huniq]
    have hw_eq : ∫ p, Complex.exp (Complex.I * (mink p b : ℂ)) ∂ν =
        ∫ p, (w p : ℂ) * Complex.exp (Complex.I * (mink p b : ℂ)) ∂S.law x₀ := by
      dsimp [ν]
      rw [integral_withDensity_eq_integral_toReal_smul (hw_meas.ennreal_ofReal)
        (Eventually.of_forall fun p => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (hw_nn p), Complex.real_smul]
    exact hw_eq.symm

  have hy_orth : inner ℂ S.Ω y = 0 := by
    have ht : Tendsto (fun k => inner ℂ S.Ω (yseq k)) atTop (𝓝 (inner ℂ S.Ω y)) :=
      tendsto_const_nhds.inner hy_lim
    have hz : ∀ k, inner ℂ S.Ω (yseq k) = 0 :=
      fun k => evalOp_vac_orth S a₀ (hermitePoly k) hx₀_orth
    simp_rw [hz] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  have hy_ne : y ≠ 0 := by
    intro hy0
    have hmass_y : S.law y Set.univ = 0 := by
      have h1 : (S.law y).real Set.univ = 0 := by
        rw [S.mass y, hy0, norm_zero, zero_pow (by decide : 2 ≠ 0)]
      exact (measureReal_eq_zero_iff (measure_ne_top (S.law y) Set.univ)).mp h1
    rw [hlaw_y, withDensity_apply _ MeasurableSet.univ] at hmass_y
    let band : Set X := {p : X | δ ≤ lightCoord s p ∧ lightCoord s p ≤ 3 * δ}
    have hband_meas : MeasurableSet band := by
      have hlc : Continuous (lightCoord s) := by unfold lightCoord; fun_prop
      exact (measurableSet_le measurable_const hlc.measurable).inter
        (measurableSet_le hlc.measurable measurable_const)
    have hge : ENNReal.ofReal (1 / 4) * S.law x₀ band ≤
        ∫⁻ p in Set.univ, ENNReal.ofReal (w p) ∂S.law x₀ := by
      calc
        ENNReal.ofReal (1 / 4) * S.law x₀ band
            = ∫⁻ _p in band, ENNReal.ofReal (1 / 4) ∂S.law x₀ := by simp
        _ ≤ ∫⁻ p in band, ENNReal.ofReal (w p) ∂S.law x₀ := by
              refine setLIntegral_mono' hband_meas fun p hp => ENNReal.ofReal_le_ofReal ?_
              have harg_lo : Real.pi / 2 ≤ mink p a₀ := by
                rw [hmink_a₀]
                have h1 : h * δ = Real.pi / 2 := by dsimp [h]; field_simp [hδ.ne']
                nlinarith [hp.1]
              have harg_hi : mink p a₀ ≤ 3 * Real.pi / 2 := by
                rw [hmink_a₀]
                have h1 : h * (3 * δ) = 3 * Real.pi / 2 := by dsimp [h]; field_simp [hδ.ne']
                nlinarith [hp.2]
              have hcos_le : Real.cos (mink p a₀) ≤ 0 := by
                have hsub : mink p a₀ - Real.pi ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
                  constructor <;> linarith
                have hpos := Real.cos_nonneg_of_mem_Icc hsub
                rw [Real.cos_sub_pi] at hpos
                linarith
              have hμ_ge : 1 / 2 ≤ μfun p := by dsimp [μfun]; linarith
              have hlim_ge : 1 / 2 ≤ hermiteLim (μfun p) := by
                unfold hermiteLim
                split_ifs with hlt heq
                · linarith
                · norm_num
                · norm_num
              dsimp [w]
              nlinarith
        _ ≤ ∫⁻ p in Set.univ, ENNReal.ofReal (w p) ∂S.law x₀ :=
              lintegral_mono_set (Set.subset_univ band)
    rw [hmass_y] at hge
    have hpos_prod : 0 < ENNReal.ofReal (1 / 4) * S.law x₀ band :=
      ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by norm_num)).ne' hband_pos.ne'
    exact (lt_of_lt_of_le hpos_prod hge).false
  have hy_supp : ∀ᵐ p ∂S.law y, δ ≤ lightCoord s p := by
    rw [hlaw_y, ae_iff]
    have hmeas : MeasurableSet {p : X | ¬ δ ≤ lightCoord s p} := by
      have hlc : Continuous (lightCoord s) := by unfold lightCoord; fun_prop
      exact (measurableSet_le measurable_const hlc.measurable).compl
    rw [withDensity_apply _ hmeas]
    have hzero : ∫⁻ p in {p : X | ¬ δ ≤ lightCoord s p}, ENNReal.ofReal (w p) ∂S.law x₀ =
        ∫⁻ _p in {p : X | ¬ δ ≤ lightCoord s p}, (0 : ENNReal) ∂S.law x₀ := by
      refine setLIntegral_congr_fun_ae hmeas ?_
      filter_upwards [S.cone x₀] with p hp hnot
      have hlt : lightCoord s p < δ := not_le.mp hnot
      have hnn : 0 ≤ lightCoord s p := lightCoord_nonneg hs hp
      have harg_nn : 0 ≤ mink p a₀ := by rw [hmink_a₀]; positivity
      have harg_lt : mink p a₀ < Real.pi / 2 := by
        rw [hmink_a₀]
        have h1 : h * δ = Real.pi / 2 := by dsimp [h]; field_simp [hδ.ne']
        nlinarith
      have hcos_pos : 0 < Real.cos (mink p a₀) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], harg_lt⟩
      have hμ_lt : μfun p < 1 / 2 := by dsimp [μfun]; linarith
      have hw0 : w p = 0 := by
        dsimp [w, hermiteLim]
        rw [ite_eq_left hμ_lt]
        norm_num
      simp [hw0]
    rw [hzero, lintegral_zero]

  let b : ℝ := max 1 (M / δ)
  have hb_pos : 0 < b := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hbδ : M ≤ b * δ := (div_le_iff₀ hδ).mp (le_max_right _ _)
  let Λ : Lorentz := AxisContinuum.boost (s * b)
  let z : H := F.V Λ y
  have hz_orth : inner ℂ S.Ω z = 0 := by
    dsimp [z]
    rw [← F.v_vac Λ, (F.V Λ).inner_map_map, hy_orth]
  have hz_center : S.center z = z := by
    simp [Sector.center, hz_orth]
  have hz_ne : S.center z ≠ 0 := by
    rw [hz_center]
    intro h0
    apply hy_ne
    have hn : ‖y‖ = 0 := by simpa [z, (F.V Λ).norm_map] using congrArg norm h0
    exact norm_eq_zero.mp hn
  refine ⟨z, hz_ne, le_csSup (Vacuum.bounded S hz_ne) ?_⟩
  change ∀ᵐ q ∂S.law (S.center z), M ≤ q 0
  rw [hz_center, Fields.law_boost F Λ y,
    ae_map_iff Λ.L.continuous.measurable.aemeasurable
      (measurableSet_le measurable_const (measurable_pi_apply 0))]
  filter_upwards [S.cone y, hy_supp] with p hp hω
  change M ≤ AxisContinuum.tilt (s * b) p 0
  simp only [AxisContinuum.tilt, Matrix.cons_val_zero]
  have hs_sq : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hgam : b ≤ AxisContinuum.gamma (s * b) := by
    unfold AxisContinuum.gamma
    refine (sq_le_sq₀ hb_pos.le (Real.sqrt_nonneg _)).mp ?_
    rw [Real.sq_sqrt (by positivity), mul_pow, hs_sq, one_mul]
    linarith
  have h1 : b * p 0 ≤ AxisContinuum.gamma (s * b) * p 0 :=
    mul_le_mul_of_nonneg_right hgam hp.1
  have h2 : b * lightCoord s p = b * p 0 + s * b * p 1 := by
    unfold lightCoord; ring
  have h3 : b * δ ≤ b * lightCoord s p := mul_le_mul_of_nonneg_left hω hb_pos.le
  linarith

end YMMassGap.ContinuumTarget.Assembly
