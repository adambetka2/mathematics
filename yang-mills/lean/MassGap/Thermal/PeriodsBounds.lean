module

public import MassGap.Thermal.Periods
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Real Filter Topology MeasureTheory
open scoped BigOperators
open YMMassGap.ContinuumTarget YMMassGap.SelfRotor

namespace YMMassGap.Periods

section VariationalAndTolerance

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] (S : Sector H)

theorem loss_nonneg (y : H) {s h : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h) :
    0 ≤ loss S y h s := by
  rw [loss_formula S y hs hh]
  refine integral_nonneg_of_ae ?_
  filter_upwards [S.cone y] with p hp
  have h1 : exp (-p 0 * h) ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp.1) hh)
  exact mul_nonneg (exp_pos _).le (sub_nonneg.mpr h1)

theorem loss_zero_imp_later_zero (y : H) {s h : ℝ} (hs : 0 ≤ s) (hh : 0 < h)
    (hz : loss S y h s = 0) : loss S y h (s + h) = 0 := by
  rw [loss_formula S y hs hh.le] at hz
  have hnn : 0 ≤ᵐ[S.law y] fun p : X => exp (-p 0 * s) * (1 - exp (-p 0 * h)) := by
    filter_upwards [S.cone y] with p hp
    have h1 : exp (-p 0 * h) ≤ 1 :=
      exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp.1) hh.le)
    exact mul_nonneg (exp_pos _).le (sub_nonneg.mpr h1)
  have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnn (integrable_loss S y hs hh.le)).mp hz
  rw [loss_formula S y (add_nonneg hs hh.le) hh.le]
  have hae_later : (fun p : X => exp (-p 0 * (s + h)) * (1 - exp (-p 0 * h))) =ᵐ[S.law y] fun _ => 0 := by
    filter_upwards [hae0] with p hp
    have hp' : exp (-p 0 * s) * (1 - exp (-p 0 * h)) = 0 := by simpa using hp
    have hfac : exp (-p 0 * s) ≠ 0 := (exp_pos _).ne'
    have h1m : 1 - exp (-p 0 * h) = 0 := (mul_eq_zero.mp hp').resolve_left hfac
    rw [h1m, mul_zero]
  rw [integral_congr_ae hae_later]
  exact integral_zero _ _

theorem ratio_le_exp_of_openGap (y : H) {s h δ : ℝ} (hs : 0 ≤ s) (hh : 0 < h)
    (hg : S.OpenGap δ) (hy : 0 < loss S y h s) :
    loss S y h (s + h) / loss S y h s ≤ exp (-δ * h) := by
  have hle : loss S y h (s + h) ≤ exp (-δ * h) * loss S y h s :=
    (fixed_iff S dense_univ hs hh hg.1).mp hg y (mem_univ y)
  exact (div_le_iff₀ hy).mpr hle

theorem mass_le_of_probe (y : H) {s h δ : ℝ} (hs : 0 ≤ s) (hh : 0 < h)
    (hg : S.OpenGap δ) (hy : 0 < loss S y h s) (hy' : 0 < loss S y h (s + h)) :
    δ ≤ -log (loss S y h (s + h) / loss S y h s) / h := by
  have hrat := ratio_le_exp_of_openGap S y hs hh hg hy
  have hlog : log (loss S y h (s + h) / loss S y h s) ≤ -δ * h := by
    calc log (loss S y h (s + h) / loss S y h s)
        ≤ log (exp (-δ * h)) := log_le_log (div_pos hy' hy) hrat
      _ = -δ * h := log_exp _
  rw [le_div_iff₀ hh]
  linarith

theorem variational_mass {P : Set H} (hd : Dense P) {s h m : ℝ} (hs : 0 ≤ s) (hh : 0 < h)
    (hm_pos : 0 < m) (hm : IsLUB {a | S.OpenGap a} m) :
    IsLUB {r : ℝ | ∃ y ∈ P, 0 < loss S y h s ∧ r = loss S y h (s + h) / loss S y h s}
      (exp (-m * h)) := by
  let R : Set ℝ := {r : ℝ | ∃ y ∈ P, 0 < loss S y h s ∧ r = loss S y h (s + h) / loss S y h s}
  constructor
  ·

    rintro r ⟨y, _, hy, rfl⟩
    have hupper : ∀ ε : ℝ, 0 < ε → loss S y h (s + h) / loss S y h s ≤ exp (-(m - ε) * h) := by
      intro ε hε
      have hnot_ub : ¬ (m - ε ∈ upperBounds {a | S.OpenGap a}) := fun hub => by
        have := hm.2 hub; linarith
      rw [mem_upperBounds] at hnot_ub
      push Not at hnot_ub
      obtain ⟨δ, hδ_gap, hδ_gt⟩ := hnot_ub
      have hle := ratio_le_exp_of_openGap S y hs hh hδ_gap hy
      exact hle.trans (exp_le_exp.mpr (by nlinarith))
    by_contra hgt
    push Not at hgt
    have hcont : Continuous (fun ε : ℝ => exp (-(m - ε) * h)) := by fun_prop
    have htend : Tendsto (fun n : ℕ => exp (-(m - 1 / ((n : ℝ) + 1)) * h)) atTop
        (𝓝 (exp (-m * h))) := by
      have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa only [Function.comp_def, sub_zero] using (hcont.tendsto 0).comp h0
    have hle_lim : loss S y h (s + h) / loss S y h s ≤ exp (-m * h) :=
      ge_of_tendsto htend (Eventually.of_forall fun n => hupper _ (by positivity))
    linarith
  ·

    intro b hb
    by_contra hlt
    push Not at hlt
    have hR_nonempty : R.Nonempty := by
      have hnot : ¬ S.OpenGap (m + 1) := fun hg => by
        have := hm.1 hg; linarith
      rw [fixed_iff S hd hs hh (by linarith)] at hnot
      push Not at hnot
      obtain ⟨y, hyP, hy_fail⟩ := hnot
      have hy_pos : 0 < loss S y h s := by
        rcases (loss_nonneg S y hs hh.le).eq_or_lt with hz | hpos
        · exfalso
          have hlater := loss_zero_imp_later_zero S y hs hh hz.symm
          rw [hlater, ← hz, mul_zero] at hy_fail
          exact lt_irrefl 0 hy_fail
        · exact hpos
      exact ⟨loss S y h (s + h) / loss S y h s, y, hyP, hy_pos, rfl⟩
    have hb_nonneg : 0 ≤ b := by
      obtain ⟨r, ⟨y, _, hy, rfl⟩⟩ := hR_nonempty
      have hr0 : 0 ≤ loss S y h (s + h) / loss S y h s :=
        div_nonneg (loss_nonneg S y (add_nonneg hs hh.le) hh.le) hy.le
      exact hr0.trans (hb ⟨y, ‹_›, hy, rfl⟩)
    let c : ℝ := max b (exp (-m * h) / 2)
    have hc_pos : 0 < c := lt_of_lt_of_le (half_pos (exp_pos _)) (le_max_right _ _)
    have hc_lt : c < exp (-m * h) := max_lt hlt (half_lt_self (exp_pos _))
    let δ : ℝ := -log c / h
    have hδ_gt : m < δ := by
      have hlog : log c < -m * h := by
        calc log c < log (exp (-m * h)) := log_lt_log hc_pos hc_lt
          _ = -m * h := log_exp _
      dsimp only [δ]
      rw [lt_div_iff₀ hh]
      linarith
    have hδ_pos : 0 < δ := hm_pos.trans hδ_gt
    have hexp_δ : exp (-δ * h) = c := by
      dsimp only [δ]
      rw [neg_div, neg_neg, div_mul_cancel₀ _ hh.ne', exp_log hc_pos]
    have hgap_δ : S.OpenGap δ := by
      rw [fixed_iff S hd hs hh hδ_pos]
      intro y hyP
      rw [hexp_δ]
      rcases (loss_nonneg S y hs hh.le).eq_or_lt with hz | hy_pos
      · rw [loss_zero_imp_later_zero S y hs hh hz.symm, ← hz, mul_zero]
      · have hrb : loss S y h (s + h) / loss S y h s ≤ b := hb ⟨y, hyP, hy_pos, rfl⟩
        exact (div_le_iff₀ hy_pos).mp (hrb.trans (le_max_left _ _))
    have hle_m : δ ≤ m := hm.1 hgap_δ
    linarith

theorem variational_mass_sSup {P : Set H} (hd : Dense P) {s h m : ℝ} (hs : 0 ≤ s) (hh : 0 < h)
    (hm_pos : 0 < m) (hm : IsLUB {a | S.OpenGap a} m) :
    sSup {r : ℝ | ∃ y ∈ P, 0 < loss S y h s ∧ r = loss S y h (s + h) / loss S y h s} =
      exp (-m * h) := by
  have hlub := variational_mass S hd hs hh hm_pos hm
  have hne : {r : ℝ | ∃ y ∈ P, 0 < loss S y h s ∧ r = loss S y h (s + h) / loss S y h s}.Nonempty := by
    have hnot : ¬ S.OpenGap (m + 1) := fun hg => by have := hm.1 hg; linarith
    rw [fixed_iff S hd hs hh (by linarith)] at hnot
    push Not at hnot
    obtain ⟨y, hyP, hy_fail⟩ := hnot
    have hy_pos : 0 < loss S y h s := by
      rcases (loss_nonneg S y hs hh.le).eq_or_lt with hz | hpos
      · exfalso
        rw [loss_zero_imp_later_zero S y hs hh hz.symm, ← hz, mul_zero] at hy_fail
        exact lt_irrefl 0 hy_fail
      · exact hpos
    exact ⟨_, y, hyP, hy_pos, rfl⟩
  exact le_antisymm (csSup_le hne hlub.1) (hlub.2 fun _ hr => le_csSup ⟨_, hlub.1⟩ hr)

theorem fixed_relative_tolerance {P : Set H} (hd : Dense P) {s h q η₀ η₁ : ℝ}
    (hs : 0 ≤ s) (hh : 0 < h) (hq : 0 ≤ q)
    (hqeff_pos : 0 < q * (1 + η₀) + η₁) (hqeff_lt : q * (1 + η₀) + η₁ < 1)
    (test : ∀ y ∈ P, ∃ A₀ A₁ : ℝ,
      A₁ ≤ q * A₀ ∧
      A₀ ≤ (1 + η₀) * loss S y h s ∧
      loss S y h (s + h) ≤ A₁ + η₁ * loss S y h s) :
    S.OpenGap (-log (q * (1 + η₀) + η₁) / h) := by
  let qeff := q * (1 + η₀) + η₁
  have hδ_pos : 0 < -log qeff / h :=
    div_pos (neg_pos.mpr (log_neg hqeff_pos hqeff_lt)) hh
  rw [fixed_iff S hd hs hh hδ_pos]
  have hexp : exp (-(-log qeff / h) * h) = qeff := by
    rw [neg_div, neg_neg, div_mul_cancel₀ _ hh.ne', exp_log hqeff_pos]
  rw [hexp]
  intro y hyP
  obtain ⟨A₀, A₁, h1, h2, h3⟩ := test y hyP
  calc loss S y h (s + h)
      ≤ A₁ + η₁ * loss S y h s := h3
    _ ≤ q * A₀ + η₁ * loss S y h s := by linarith
    _ ≤ q * ((1 + η₀) * loss S y h s) + η₁ * loss S y h s := by
        have := mul_le_mul_of_nonneg_left h2 hq; linarith
    _ = qeff * loss S y h s := by dsimp only [qeff]; ring

theorem fixed_relative_tolerance_standard {P : Set H} (hd : Dense P) {s h η : ℝ}
    (hs : 0 ≤ s) (hh : 0 < h) (hη0 : 0 ≤ η) (hη : η < 27 / 223)
    (test : ∀ y ∈ P, ∃ A₀ A₁ : ℝ,
      A₁ ≤ 98 / 125 * A₀ ∧
      A₀ ≤ (1 + η) * loss S y h s ∧
      loss S y h (s + h) ≤ A₁ + η * loss S y h s) :
    S.OpenGap (-log (98 / 125 * (1 + η) + η) / h) :=
  fixed_relative_tolerance S hd hs hh (by norm_num) (by linarith) (by linarith) test

end VariationalAndTolerance

section Counterexamples

abbrev C3 := EuclideanSpace ℂ (Fin 3)

def ceb (i : Fin 3) : C3 := WithLp.toLp 2 (Pi.single i (1 : ℂ))

lemma ceb_norm (i : Fin 3) : ‖ceb i‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ j : Fin 3, ‖(ceb i) j‖ ^ 2 = 1 := by
    fin_cases i <;> simp [ceb, Fin.sum_univ_three]
  rw [hsum, Real.sqrt_one]

def mom0 : X := 0
def momE (E : ℝ) : X := fun i => if i = 0 then E else 0

def twoModeU (E₁ E₂ : ℝ) (a : X) : C3 ≃ₗᵢ[ℂ] C3 :=
  let φ : C3 →ₗ[ℂ] C3 :=
    { toFun := fun v => WithLp.toLp 2 (fun i : Fin 3 =>
        match i with
        | 0 => v 0
        | 1 => Complex.exp (Complex.I * ((E₁ * a 0 : ℝ) : ℂ)) * v 1
        | 2 => Complex.exp (Complex.I * ((E₂ * a 0 : ℝ) : ℂ)) * v 2)
      map_add' := by intro x y; ext i; fin_cases i <;> simp [mul_add]
      map_smul' := by intro c x; ext i; fin_cases i <;> simp [mul_left_comm] }
  let φinv : C3 →ₗ[ℂ] C3 :=
    { toFun := fun v => WithLp.toLp 2 (fun i : Fin 3 =>
        match i with
        | 0 => v 0
        | 1 => Complex.exp (-(Complex.I * ((E₁ * a 0 : ℝ) : ℂ))) * v 1
        | 2 => Complex.exp (-(Complex.I * ((E₂ * a 0 : ℝ) : ℂ))) * v 2)
      map_add' := by intro x y; ext i; fin_cases i <;> simp [mul_add]
      map_smul' := by intro c x; ext i; fin_cases i <;> simp [mul_left_comm] }
  { toLinearEquiv := LinearEquiv.ofLinearMap φ φinv
      (by ext v i; fin_cases i <;> simp [φ, φinv, ← mul_assoc, ← Complex.exp_add])
      (by ext v i; fin_cases i <;> simp [φ, φinv, ← mul_assoc, ← Complex.exp_add])
    norm_map' := by
      intro v
      have h1 : ‖Complex.exp (Complex.I * ((E₁ * a 0 : ℝ) : ℂ))‖ = 1 := by
        rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I (E₁ * a 0)
      have h2 : ‖Complex.exp (Complex.I * ((E₂ * a 0 : ℝ) : ℂ))‖ = 1 := by
        rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I (E₂ * a 0)
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      congr 1
      simp only [Fin.sum_univ_three, LinearEquiv.coe_ofLinearMap, φ, LinearMap.coe_mk,
        AddHom.coe_mk, norm_mul, h1, h2, one_mul] }

def twoModeT (E₁ E₂ : ℝ) (t : ℝ) : C3 →L[ℂ] C3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 (fun i : Fin 3 =>
        match i with
        | 0 => v 0
        | 1 => ((Real.exp (-E₁ * t) : ℝ) : ℂ) * v 1
        | 2 => ((Real.exp (-E₂ * t) : ℝ) : ℂ) * v 2)
      map_add' := by intro x y; ext i; fin_cases i <;> simp [mul_add]
      map_smul' := by intro c x; ext i; fin_cases i <;> simp [mul_left_comm] }

def twoModeLaw (E₁ E₂ : ℝ) (v : C3) : Measure X :=
  ENNReal.ofReal (‖v 0‖ ^ 2) • Measure.dirac mom0 +
  ENNReal.ofReal (‖v 1‖ ^ 2) • Measure.dirac (momE E₁) +
  ENNReal.ofReal (‖v 2‖ ^ 2) • Measure.dirac (momE E₂)

lemma twoModeLaw_finite (E₁ E₂ : ℝ) (v : C3) : IsFiniteMeasure (twoModeLaw E₁ E₂ v) := by
  have : IsFiniteMeasure (ENNReal.ofReal (‖v 0‖ ^ 2) • Measure.dirac mom0) := ⟨by simp⟩
  have : IsFiniteMeasure (ENNReal.ofReal (‖v 1‖ ^ 2) • Measure.dirac (momE E₁)) := ⟨by simp⟩
  have : IsFiniteMeasure (ENNReal.ofReal (‖v 2‖ ^ 2) • Measure.dirac (momE E₂)) := ⟨by simp⟩
  unfold twoModeLaw
  infer_instance

lemma dirac_smul_ae' {α : Type*} [MeasurableSpace α] {P : α → Prop} {q : α}
    (c : ENNReal) (hmeas : MeasurableSet {x | P x}) (hq : P q) :
    ∀ᵐ x ∂(c • Measure.dirac q), P x := by
  rw [ae_iff]
  change (c • Measure.dirac q) {x | P x}ᶜ = 0
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hmeas.compl,
    Set.indicator_of_notMem (show q ∉ {x | P x}ᶜ from fun h => h hq), mul_zero]

lemma add_ae_of' {α : Type*} [MeasurableSpace α] {μ ν : Measure α} {P : α → Prop}
    (hμ : ∀ᵐ x ∂μ, P x) (hν : ∀ᵐ x ∂ν, P x) : ∀ᵐ x ∂(μ + ν), P x := by
  rw [ae_iff] at hμ hν ⊢
  simp [hμ, hν]

def twoModeSector {E₁ E₂ : ℝ} (hE₁ : 0 < E₁) (hE₂ : 0 < E₂) : Sector C3 where
  Ω := ceb 0
  unit := ceb_norm 0
  U := twoModeU E₁ E₂
  u_zero := by intro x; ext i; fin_cases i <;> simp [twoModeU]
  u_add := by
    intro a b x; ext i; fin_cases i
    · simp [twoModeU]
    · simp only [twoModeU, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_ofLinearMap,
        LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, Pi.add_apply]
      rw [← mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    · simp only [twoModeU, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_ofLinearMap,
        LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, Pi.add_apply]
      rw [← mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
  u_cont := by
    intro x
    have hc : Continuous (fun a : X => fun i : Fin 3 =>
        match i with
        | 0 => x 0
        | 1 => Complex.exp (Complex.I * ((E₁ * a 0 : ℝ) : ℂ)) * x 1
        | 2 => Complex.exp (Complex.I * ((E₂ * a 0 : ℝ) : ℂ)) * x 2) := by
      refine continuous_pi fun i => ?_
      fin_cases i
      · exact continuous_const
      · change Continuous fun a : X => Complex.exp (Complex.I * ((E₁ * a 0 : ℝ) : ℂ)) * x 1
        fun_prop
      · change Continuous fun a : X => Complex.exp (Complex.I * ((E₂ * a 0 : ℝ) : ℂ)) * x 2
        fun_prop
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℂ)).comp hc
  u_vac := by intro a; ext i; fin_cases i <;> simp [twoModeU, ceb]
  law := twoModeLaw E₁ E₂
  finite := twoModeLaw_finite E₁ E₂
  cone := fun x => by
    have hmeas : MeasurableSet {p : X | Forward p} := by
      have hm : Continuous (fun p : X => mink p p) := by unfold mink; fun_prop
      exact (isClosed_le continuous_const (continuous_apply 0)).measurableSet.inter
        (isClosed_le continuous_const hm).measurableSet
    have h0 : Forward mom0 := by simp [Forward, mom0, mink]
    have h1 : Forward (momE E₁) := by
      refine ⟨by simp [momE, hE₁.le], ?_⟩
      simp only [momE, mink, Fin.sum_univ_four, sign]
      norm_num
      exact mul_self_nonneg E₁
    have h2 : Forward (momE E₂) := by
      refine ⟨by simp [momE, hE₂.le], ?_⟩
      simp only [momE, mink, Fin.sum_univ_four, sign]
      norm_num
      exact mul_self_nonneg E₂
    exact add_ae_of' (add_ae_of' (dirac_smul_ae' _ hmeas h0) (dirac_smul_ae' _ hmeas h1))
      (dirac_smul_ae' _ hmeas h2)
  atom := fun x => by
    have hmeas : MeasurableSet {p : X | p 0 = 0} :=
      (isClosed_eq (continuous_apply 0) continuous_const).measurableSet
    have hm0 : mom0 ∈ {p : X | p 0 = 0} := rfl
    have hm1 : momE E₁ ∉ {p : X | p 0 = 0} := by simp [momE, hE₁.ne']
    have hm2 : momE E₂ ∉ {p : X | p 0 = 0} := by simp [momE, hE₂.ne']
    have hμ : twoModeLaw E₁ E₂ x {p : X | p 0 = 0} = ENNReal.ofReal (‖x 0‖ ^ 2) := by
      unfold twoModeLaw
      simp only [FunLike.coe_add, Pi.add_apply, smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ hmeas, Set.indicator_of_mem hm0, Set.indicator_of_notMem hm1,
        Set.indicator_of_notMem hm2, Pi.one_apply, mul_one, mul_zero, add_zero]
    rw [MeasureTheory.measureReal_def, hμ, ENNReal.toReal_ofReal (sq_nonneg _)]
    have hinn : inner ℂ (ceb 0) x = x 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp [ceb]
    rw [hinn]
  fourier := fun x a => by
    have hi (μ : Measure X) [IsFiniteMeasure μ] :
        Integrable (fun p : X => Complex.exp (Complex.I * (mink p a : ℂ))) μ := by
      refine (integrable_const (1 : ℝ)).mono'
        (show Continuous (fun p : X => Complex.exp (Complex.I * (mink p a : ℂ))) by
          unfold mink; fun_prop).aestronglyMeasurable ?_
      exact Eventually.of_forall fun p => by
        rw [mul_comm Complex.I]; exact (Complex.norm_exp_ofReal_mul_I _).le
    have : IsFiniteMeasure (ENNReal.ofReal (‖x 0‖ ^ 2) • Measure.dirac mom0) := ⟨by simp⟩
    have : IsFiniteMeasure (ENNReal.ofReal (‖x 1‖ ^ 2) • Measure.dirac (momE E₁)) := ⟨by simp⟩
    have : IsFiniteMeasure (ENNReal.ofReal (‖x 2‖ ^ 2) • Measure.dirac (momE E₂)) := ⟨by simp⟩
    unfold twoModeLaw
    rw [integral_add_measure (hi _) (hi _), integral_add_measure (hi _) (hi _),
      integral_smul_measure, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac, integral_dirac,
      ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_ofReal (sq_nonneg _),
      ENNReal.toReal_ofReal (sq_nonneg _)]
    have hm0 : mink mom0 a = 0 := by simp [mom0, mink]
    have hm1 : mink (momE E₁) a = E₁ * a 0 := by
      simp [momE, mink, sign]
    have hm2 : mink (momE E₂) a = E₂ * a 0 := by
      simp [momE, mink, sign]
    rw [hm0, hm1, hm2, PiLp.inner_apply, Fin.sum_univ_three]
    simp only [twoModeU, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_ofLinearMap,
      LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, RCLike.inner_apply,
      Complex.real_smul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    have hsq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := by
      rw [Complex.mul_conj', Complex.ofReal_pow]
    rw [hsq (x 0), hsq (x 1), hsq (x 2)]
    ring
  T := twoModeT E₁ E₂
  t_zero := by ext x i; fin_cases i <;> simp [twoModeT]
  t_add := by
    intro s t _ _
    ext x i; fin_cases i
    · simp [twoModeT]
    · simp only [twoModeT, ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
        LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp]
      rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, show -E₁ * (s + t) = -E₁ * s + -E₁ * t by ring]
    · simp only [twoModeT, ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
        LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp]
      rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, show -E₂ * (s + t) = -E₂ * s + -E₂ * t by ring]
  t_cont := fun x => by
    have hc : Continuous (fun t : ℝ => fun i : Fin 3 =>
        match i with
        | 0 => x 0
        | 1 => ((Real.exp (-E₁ * t) : ℝ) : ℂ) * x 1
        | 2 => ((Real.exp (-E₂ * t) : ℝ) : ℂ) * x 2) := by
      refine continuous_pi fun i => ?_
      fin_cases i
      · exact continuous_const
      · change Continuous fun t : ℝ => ((Real.exp (-E₁ * t) : ℝ) : ℂ) * x 1; fun_prop
      · change Continuous fun t : ℝ => ((Real.exp (-E₂ * t) : ℝ) : ℂ) * x 2; fun_prop
    exact ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℂ)).comp hc).continuousOn
  t_vac := by intro t _; ext i; fin_cases i <;> simp [twoModeT, ceb]
  t_symm := by
    intro t _ x y
    rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [twoModeT, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      WithLp.ofLp_toLp, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    ring
  laplace := fun x {t} ht => by
    have hi (μ : Measure X) [IsFiniteMeasure μ] (hcone : ∀ᵐ p ∂μ, 0 ≤ p 0) :
        Integrable (fun p : X => exp (-p 0 * t)) μ := by
      refine (integrable_const (1 : ℝ)).mono'
        (show Continuous (fun p : X => exp (-p 0 * t)) by fun_prop).aestronglyMeasurable ?_
      filter_upwards [hcone] with p hp
      rw [Real.norm_of_nonneg (exp_pos _).le, exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp) ht
    have hm : MeasurableSet {p : X | 0 ≤ p 0} :=
      (isClosed_le continuous_const (continuous_apply 0)).measurableSet
    have : IsFiniteMeasure (ENNReal.ofReal (‖x 0‖ ^ 2) • Measure.dirac mom0) := ⟨by simp⟩
    have : IsFiniteMeasure (ENNReal.ofReal (‖x 1‖ ^ 2) • Measure.dirac (momE E₁)) := ⟨by simp⟩
    have : IsFiniteMeasure (ENNReal.ofReal (‖x 2‖ ^ 2) • Measure.dirac (momE E₂)) := ⟨by simp⟩
    have hc0 : ∀ᵐ p ∂(ENNReal.ofReal (‖x 0‖ ^ 2) • Measure.dirac mom0), 0 ≤ p 0 :=
      dirac_smul_ae' _ hm (le_refl 0)
    have hc1 : ∀ᵐ p ∂(ENNReal.ofReal (‖x 1‖ ^ 2) • Measure.dirac (momE E₁)), 0 ≤ p 0 :=
      dirac_smul_ae' _ hm (by simp [momE, hE₁.le])
    have hc2 : ∀ᵐ p ∂(ENNReal.ofReal (‖x 2‖ ^ 2) • Measure.dirac (momE E₂)), 0 ≤ p 0 :=
      dirac_smul_ae' _ hm (by simp [momE, hE₂.le])
    unfold twoModeLaw
    rw [integral_add_measure (hi _ (add_ae_of' hc0 hc1)) (hi _ hc2),
      integral_add_measure (hi _ hc0) (hi _ hc1),
      integral_smul_measure, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac, integral_dirac,
      ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_ofReal (sq_nonneg _),
      ENNReal.toReal_ofReal (sq_nonneg _)]
    have hm0 : mom0 0 = 0 := rfl
    have hm1 : momE E₁ 0 = E₁ := rfl
    have hm2 : momE E₂ 0 = E₂ := rfl
    rw [hm0, hm1, hm2, PiLp.inner_apply, Fin.sum_univ_three]
    simp only [twoModeT, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      WithLp.ofLp_toLp, RCLike.inner_apply, smul_eq_mul, neg_zero, zero_mul, Real.exp_zero, mul_one,
      Complex.add_re]
    have hre (r : ℝ) (z : ℂ) : (((r : ℂ) * z) * starRingEnd ℂ z).re = r * ‖z‖ ^ 2 := by
      have : ((r : ℂ) * z) * starRingEnd ℂ z = ((r * ‖z‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_assoc, Complex.mul_conj', Complex.ofReal_mul, Complex.ofReal_pow]
      rw [this, Complex.ofReal_re]
    have hre0 (z : ℂ) : (z * starRingEnd ℂ z).re = ‖z‖ ^ 2 := by
      simpa using hre 1 z
    rw [hre0, hre, hre]
    ring

private lemma twoMode_diag {E₁ E₂ : ℝ} (hE₁ : 0 < E₁) (hE₂ : 0 < E₂) (v : C3) {t : ℝ}
    (_ht : 0 ≤ t) :
    diag (twoModeSector hE₁ hE₂) v t =
      ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 * exp (-E₁ * t) + ‖v 2‖ ^ 2 * exp (-E₂ * t) := by
  change (inner ℂ v (twoModeT E₁ E₂ t v)).re = _
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [twoModeT, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    WithLp.ofLp_toLp, RCLike.inner_apply, Complex.add_re]
  have hre (r : ℝ) (z : ℂ) : (((r : ℂ) * z) * starRingEnd ℂ z).re = r * ‖z‖ ^ 2 := by
    have : ((r : ℂ) * z) * starRingEnd ℂ z = ((r * ‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_assoc, Complex.mul_conj', Complex.ofReal_mul, Complex.ofReal_pow]
    rw [this, Complex.ofReal_re]
  have hre0 (z : ℂ) : (z * starRingEnd ℂ z).re = ‖z‖ ^ 2 := by simpa using hre 1 z
  rw [hre0, hre, hre]
  ring

private lemma twoMode_loss {E₁ E₂ : ℝ} (hE₁ : 0 < E₁) (hE₂ : 0 < E₂) (v : C3) {s h : ℝ}
    (hs : 0 ≤ s) (hh : 0 ≤ h) :
    loss (twoModeSector hE₁ hE₂) v h s =
      ‖v 1‖ ^ 2 * (exp (-E₁ * s) - exp (-E₁ * (s + h))) +
      ‖v 2‖ ^ 2 * (exp (-E₂ * s) - exp (-E₂ * (s + h))) := by
  rw [loss, twoMode_diag hE₁ hE₂ v hs, twoMode_diag hE₁ hE₂ v (add_nonneg hs hh)]
  ring

private lemma twoMode_not_openGap {E₁ E₂ : ℝ} (hE₁ : 0 < E₁) (hE₂ : 0 < E₂) {δ : ℝ}
    (hE₁δ : E₁ < δ) : ¬ (twoModeSector hE₁ hE₂).OpenGap δ := by
  intro hg
  have hzero := hg.2 (ceb 1)
  have hmeas : MeasurableSet {p : X | 0 < p 0 ∧ p 0 < δ} :=
    (isOpen_lt continuous_const (continuous_apply 0)).measurableSet.inter
      (isOpen_lt (continuous_apply 0) continuous_const).measurableSet
  have hmem1 : momE E₁ ∈ {p : X | 0 < p 0 ∧ p 0 < δ} := ⟨hE₁, hE₁δ⟩
  have hge : ENNReal.ofReal (‖(ceb 1) 1‖ ^ 2) ≤ (twoModeSector hE₁ hE₂).law (ceb 1)
      {p : X | 0 < p 0 ∧ p 0 < δ} := by
    change _ ≤ twoModeLaw E₁ E₂ (ceb 1) _
    unfold twoModeLaw
    calc ENNReal.ofReal (‖(ceb 1) 1‖ ^ 2)
        = (ENNReal.ofReal (‖(ceb 1) 1‖ ^ 2) • Measure.dirac (momE E₁))
            {p : X | 0 < p 0 ∧ p 0 < δ} := by
          rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hmeas,
            Set.indicator_of_mem hmem1, Pi.one_apply, mul_one]
      _ ≤ (ENNReal.ofReal (‖(ceb 1) 0‖ ^ 2) • Measure.dirac mom0 +
            ENNReal.ofReal (‖(ceb 1) 1‖ ^ 2) • Measure.dirac (momE E₁))
            {p : X | 0 < p 0 ∧ p 0 < δ} := le_add_self
      _ ≤ _ := le_self_add
  rw [hzero] at hge
  have h1 : ‖(ceb 1) 1‖ ^ 2 = 1 := by simp [ceb]
  rw [h1, ENNReal.ofReal_one] at hge
  exact not_le_of_gt zero_lt_one hge

theorem span_dense_fixed_three_times_false :
    ∃ (S : Sector C3) (P : Set C3),
      Dense (Submodule.span ℂ P : Set C3) ∧
      (∀ y ∈ P, loss S y 1 2 ≤ exp (-log 2 * 1) * loss S y 1 1) ∧
      ¬ S.OpenGap (log 2) := by
  have hE₁ : 0 < log (10 / 9 : ℝ) := log_pos (by norm_num)
  have hE₂ : 0 < log (10 : ℝ) := log_pos (by norm_num)
  let S := twoModeSector hE₁ hE₂
  let r : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  let vPlus : C3 := r • (ceb 1 + ceb 2)
  let vMinus : C3 := r • (ceb 1 - ceb 2)
  let P : Set C3 := {ceb 0, vPlus, vMinus}
  refine ⟨S, P, ?_, ?_, ?_⟩
  ·
    have htop : Submodule.span ℂ P = ⊤ := by
      rw [eq_top_iff]
      have h0 : ceb 0 ∈ Submodule.span ℂ P := Submodule.subset_span (by simp [P])
      have hp : vPlus ∈ Submodule.span ℂ P := Submodule.subset_span (by simp [P])
      have hm : vMinus ∈ Submodule.span ℂ P := Submodule.subset_span (by simp [P])
      have hrne : r ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne')
      have hsum : ceb 1 + ceb 2 ∈ Submodule.span ℂ P := by
        have := (Submodule.span ℂ P).smul_mem r⁻¹ hp
        rwa [smul_smul, inv_mul_cancel₀ hrne, one_smul] at this
      have hdiff : ceb 1 - ceb 2 ∈ Submodule.span ℂ P := by
        have := (Submodule.span ℂ P).smul_mem r⁻¹ hm
        rwa [smul_smul, inv_mul_cancel₀ hrne, one_smul] at this
      have h1 : ceb 1 ∈ Submodule.span ℂ P := by
        have := (Submodule.span ℂ P).smul_mem ((2 : ℂ)⁻¹) ((Submodule.span ℂ P).add_mem hsum hdiff)
        have heq : (2 : ℂ)⁻¹ • ((ceb 1 + ceb 2) + (ceb 1 - ceb 2)) = ceb 1 := by
          ext i; fin_cases i
          · simp [ceb]
          · simp [ceb]; norm_num
          · simp [ceb]
        rwa [heq] at this
      have h2 : ceb 2 ∈ Submodule.span ℂ P := by
        have := (Submodule.span ℂ P).smul_mem ((2 : ℂ)⁻¹) ((Submodule.span ℂ P).sub_mem hsum hdiff)
        have heq : (2 : ℂ)⁻¹ • ((ceb 1 + ceb 2) - (ceb 1 - ceb 2)) = ceb 2 := by
          ext i; fin_cases i
          · simp [ceb]
          · simp [ceb]
          · simp [ceb]; norm_num
        rwa [heq] at this
      intro v _
      have hv : v = v 0 • ceb 0 + v 1 • ceb 1 + v 2 • ceb 2 := by
        ext i; fin_cases i <;> simp [ceb]
      rw [hv]
      exact (Submodule.span ℂ P).add_mem
        ((Submodule.span ℂ P).add_mem ((Submodule.span ℂ P).smul_mem _ h0)
          ((Submodule.span ℂ P).smul_mem _ h1))
        ((Submodule.span ℂ P).smul_mem _ h2)
    rw [htop]
    exact dense_univ
  ·
    have hq : exp (-log 2 * 1) = 1 / 2 := by
      rw [mul_one, exp_neg, exp_log (by norm_num)]; norm_num
    have he1_1 : exp (-log (10 / 9 : ℝ) * 1) = 9 / 10 := by
      rw [mul_one, exp_neg, exp_log (by norm_num)]; norm_num
    have he1_2 : exp (-log (10 / 9 : ℝ) * (1 + 1)) = 81 / 100 := by
      rw [show -log (10 / 9 : ℝ) * (1 + 1) = (-log (10 / 9 : ℝ) * 1) + (-log (10 / 9 : ℝ) * 1) by ring,
        exp_add, he1_1]; norm_num
    have he1_3 : exp (-log (10 / 9 : ℝ) * (2 + 1)) = 729 / 1000 := by
      rw [show -log (10 / 9 : ℝ) * (2 + 1) = (-log (10 / 9 : ℝ) * (1 + 1)) + (-log (10 / 9 : ℝ) * 1) by ring,
        exp_add, he1_2, he1_1]; norm_num
    have he2_1 : exp (-log (10 : ℝ) * 1) = 1 / 10 := by
      rw [mul_one, exp_neg, exp_log (by norm_num)]; norm_num
    have he2_2 : exp (-log (10 : ℝ) * (1 + 1)) = 1 / 100 := by
      rw [show -log (10 : ℝ) * (1 + 1) = (-log (10 : ℝ) * 1) + (-log (10 : ℝ) * 1) by ring,
        exp_add, he2_1]; norm_num
    have he2_3 : exp (-log (10 : ℝ) * (2 + 1)) = 1 / 1000 := by
      rw [show -log (10 : ℝ) * (2 + 1) = (-log (10 : ℝ) * (1 + 1)) + (-log (10 : ℝ) * 1) by ring,
        exp_add, he2_2, he2_1]; norm_num
    have he1_2' : exp (-log (10 / 9 : ℝ) * 2) = 81 / 100 := by simpa [show (1 : ℝ) + 1 = 2 by norm_num] using he1_2
    have he2_2' : exp (-log (10 : ℝ) * 2) = 1 / 100 := by simpa [show (1 : ℝ) + 1 = 2 by norm_num] using he2_2
    have hnorm_r : ‖r‖ ^ 2 = 1 / 2 := by
      simp only [r, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [hq]
    intro y hy
    simp only [P, mem_insert_iff, mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl
    · rw [twoMode_loss hE₁ hE₂ (ceb 0) (by norm_num) (by norm_num),
        twoMode_loss hE₁ hE₂ (ceb 0) (by norm_num) (by norm_num)]
      simp [ceb]
    · rw [twoMode_loss hE₁ hE₂ vPlus (by norm_num) (by norm_num),
        twoMode_loss hE₁ hE₂ vPlus (by norm_num) (by norm_num),
        he1_1, he1_2, he1_2', he1_3, he2_1, he2_2, he2_2', he2_3]
      have hv1 : ‖vPlus 1‖ ^ 2 = 1 / 2 := by simp [vPlus, ceb, hnorm_r]
      have hv2 : ‖vPlus 2‖ ^ 2 = 1 / 2 := by simp [vPlus, ceb, hnorm_r]
      rw [hv1, hv2]; norm_num
    · rw [twoMode_loss hE₁ hE₂ vMinus (by norm_num) (by norm_num),
        twoMode_loss hE₁ hE₂ vMinus (by norm_num) (by norm_num),
        he1_1, he1_2, he1_2', he1_3, he2_1, he2_2, he2_2', he2_3]
      have hv1 : ‖vMinus 1‖ ^ 2 = 1 / 2 := by simp [vMinus, ceb, hnorm_r]
      have hv2 : ‖vMinus 2‖ ^ 2 = 1 / 2 := by simp [vMinus, ceb, hnorm_r]
      rw [hv1, hv2]; norm_num
  ·
    exact twoMode_not_openGap hE₁ hE₂ (log_lt_log (by norm_num) (by norm_num))

theorem uniform_absolute_error_insufficient {ε q s h δ : ℝ}
    (hε : 0 < ε) (hq0 : 0 < q) (hs : 0 ≤ s) (hh : 0 < h) (hδ : 0 < δ) :
    ∃ (S : Sector C3) (A₀ A₁ : C3 → ℝ),
      (∀ y : C3, ‖y‖ ≤ 1 →
        |A₀ y - loss S y h s| ≤ ε ∧
        |A₁ y - loss S y h (s + h)| ≤ ε ∧
        A₁ y ≤ q * A₀ y) ∧
      ¬ S.OpenGap δ := by
  let E : ℝ := min (δ / 2) (q * ε / (2 * h))
  have hE_pos : 0 < E := lt_min (half_pos hδ) (by positivity)
  have hE_lt_δ : E < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hEh : E * h ≤ q * ε := by
    have hle : E ≤ q * ε / (2 * h) := min_le_right _ _
    have hmul := mul_le_mul_of_nonneg_right hle hh.le
    have : q * ε / (2 * h) * h = q * ε / 2 := by field_simp
    nlinarith [mul_pos hq0 hε]
  let S := twoModeSector hE_pos hE_pos
  refine ⟨S, fun y => loss S y h s + ε, fun y => loss S y h (s + h), ?_,
    twoMode_not_openGap hE_pos hE_pos hE_lt_δ⟩
  intro y hy
  refine ⟨by simp [abs_of_pos hε], by simp [hε.le], ?_⟩
  have hloss_le : loss S y h (s + h) ≤ q * ε := by
    rw [twoMode_loss hE_pos hE_pos y (add_nonneg hs hh.le) hh.le]
    have h1m : exp (-E * (s + h)) - exp (-E * (s + h + h)) ≤ E * h := by
      have hexp_le1 : exp (-E * (s + h)) ≤ 1 :=
        exp_le_one_iff.mpr (by nlinarith)
      have hfactor : exp (-E * (s + h)) - exp (-E * (s + h + h)) =
          exp (-E * (s + h)) * (1 - exp (-E * h)) := by
        rw [mul_sub, mul_one, ← exp_add]; congr 2; ring
      have hlin : 1 - exp (-E * h) ≤ E * h := by
        linarith [add_one_le_exp (-E * h)]
      rw [hfactor]
      have hnn : 0 ≤ 1 - exp (-E * h) :=
        sub_nonneg.mpr (exp_le_one_iff.mpr (by nlinarith))
      nlinarith [exp_pos (-E * (s + h))]
    have hnorm_sum : ‖y 1‖ ^ 2 + ‖y 2‖ ^ 2 ≤ 1 := by
      have hsq : ‖y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg y]
      have heq : ‖y‖ ^ 2 = ‖y 0‖ ^ 2 + ‖y 1‖ ^ 2 + ‖y 2‖ ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
          Fin.sum_univ_three]
      nlinarith [sq_nonneg ‖y 0‖]
    have hcomb : ‖y 1‖ ^ 2 * (exp (-E * (s + h)) - exp (-E * (s + h + h))) +
        ‖y 2‖ ^ 2 * (exp (-E * (s + h)) - exp (-E * (s + h + h))) =
        (‖y 1‖ ^ 2 + ‖y 2‖ ^ 2) * (exp (-E * (s + h)) - exp (-E * (s + h + h))) := by ring
    rw [hcomb]
    have hdiff_nn : 0 ≤ exp (-E * (s + h)) - exp (-E * (s + h + h)) := by
      have : exp (-E * (s + h + h)) ≤ exp (-E * (s + h)) := exp_le_exp.mpr (by nlinarith)
      linarith
    calc (‖y 1‖ ^ 2 + ‖y 2‖ ^ 2) * (exp (-E * (s + h)) - exp (-E * (s + h + h)))
        ≤ 1 * (E * h) := mul_le_mul hnorm_sum h1m hdiff_nn zero_le_one
      _ = E * h := one_mul _
      _ ≤ q * ε := hEh
  have hloss0 : 0 ≤ loss S y h s := loss_nonneg S y hs hh.le
  nlinarith

end Counterexamples

end YMMassGap.Periods
