module

public import gromov.curved_nonlinear.curved_machine

@[expose] public section

/-! Quantitative inversion bounds (Goal 2):
1. Sharp derivative-loss comparisons (`sharpLoss k m < Nash.loss m` for all `k + 1 ≤ m`,
   with asymptotic slope `7/3` vs `29`).
2. Denominator-margin calculus (`PoleControl`): sharp `O(μ^{-(p + j)})` derivative bounds
   for `(denom b k)⁻¹`, `Universal.Expr.rule`, and `Targets.recipe A b k` near singular loci
   `denom b k (jet k X x) → 0`.
3. Explicit quantitative curved & Euclidean nonlinear inversion bounding inverse operator norm,
   linearized & nonlinear correction cost, and attainable metric-neighborhood radius
   `ε(μ) ≥ c_ε * (min 1 (min r d_KL)) ^ sharpPower k m * μ ^ (sharpPower k m * E₀)`
   as an explicit polynomial function of the denominator margin `μ`. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff
open Gromov.Targets Gromov.Nash Filter Metric Set Topology
open Gromov.Curved (value value_jet)

namespace Gromov.CurvedNonlinear

variable {n q k m j p : ℕ}

/-! ### 1. Sharp derivative-loss comparisons (`sharpLoss k m` vs `Nash.loss m`) -/

/-- `sharpLoss k m` is strictly smaller than `Nash.loss m = 29 * m + 89` for every `k + 1 ≤ m`. -/
theorem sharpLoss_lt_nashLoss (hm : k + 1 ≤ m) : sharpLoss k m < Nash.loss m := by
  unfold sharpLoss sharpOrder sharpStart sharpDepth sharpPower
    Nash.loss Nash.order Nash.start Nash.depth Nash.power
  omega

/-- Asymptotic slope `7/3` bound on `sharpLoss k m` (vs slope `29` in `localized.lean`). -/
theorem sharpLoss_asymptotic (h : 3 * k + 8 ≤ m) :
    3 * sharpLoss k m ≤ 7 * m + 24 * k + 105 := by
  unfold sharpLoss sharpOrder sharpStart sharpDepth sharpPower
  omega

/-- General linear upper bound on `sharpLoss k m` valid for all `k, m : ℕ`. -/
theorem sharpLoss_le_linear (k m : ℕ) :
    3 * sharpLoss k m ≤ max (7 * m + 24 * k + 105) (72 * k + 239) := by
  unfold sharpLoss sharpOrder sharpStart sharpDepth sharpPower
  omega

/-! ### 2. `PoleControl`: sharp `O(μ^{-(p + i)})` derivative bounds on general normed spaces -/

/-- Derivatives of `f : E → F` at `w` up to order `j` scale at most like `C / μ ^ (p + i)`. -/
def PoleControl {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j p : ℕ) (f : E → F) (w : E) (C μ : ℝ) : Prop :=
  ∀ i ≤ j, ‖iteratedFDeriv ℝ i f w‖ ≤ C / μ ^ (p + i)

namespace PoleControl

variable {E F G H : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {f f₁ f₂ : E → F} {g : E → G} {w : E} {B C μ : ℝ}

lemma nonneg (h : PoleControl j p f w C μ) (hμ : 0 < μ) : 0 ≤ C := by
  have h0 := h 0 (Nat.zero_le j)
  have h1 : 0 ≤ C / μ ^ (p + 0) := (norm_nonneg _).trans h0
  exact (div_nonneg_iff.mp h1).elim (fun a => a.1)
    (fun a => absurd a.2 (not_le_of_gt (pow_pos hμ _)))

lemma val (h : PoleControl j p f w C μ) : ‖f w‖ ≤ C / μ ^ p := by
  simpa only [norm_iteratedFDeriv_zero, add_zero] using h 0 (Nat.zero_le j)

lemma of_control (h : Control j f w C) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) :
    PoleControl j 0 f w C μ := by
  intro i hi
  have hpow : μ ^ (0 + i) ≤ 1 := pow_le_one₀ hμ0.le hμ1
  have hC0 : 0 ≤ C := h.nonneg
  calc
    ‖iteratedFDeriv ℝ i f w‖ ≤ C := h i hi
    _ = C / 1 := (div_one C).symm
    _ ≤ C / μ ^ (0 + i) := div_le_div_of_nonneg_left hC0 (pow_pos hμ0 _) hpow

lemma to_control (h : PoleControl j p f w C μ) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) :
    Control j f w (C / μ ^ (p + j)) := by
  have hC0 : 0 ≤ C := h.nonneg hμ0
  intro i hi
  refine (h i hi).trans ?_
  exact div_le_div_of_nonneg_left hC0 (pow_pos hμ0 _)
    (pow_le_pow_of_le_one hμ0.le hμ1 (by omega))

lemma mono (h : PoleControl j p f w B μ) {j' p' : ℕ} {C : ℝ}
    (hj : j' ≤ j) (hp : p ≤ p') (hBC : B ≤ C) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) :
    PoleControl j' p' f w C μ := by
  have hB0 : 0 ≤ B := h.nonneg hμ0
  intro i hi
  refine (h i (hi.trans hj)).trans ?_
  calc
    B / μ ^ (p + i) ≤ C / μ ^ (p + i) := div_le_div_of_nonneg_right hBC (pow_pos hμ0 _).le
    _ ≤ C / μ ^ (p' + i) := div_le_div_of_nonneg_left (hB0.trans hBC) (pow_pos hμ0 _)
        (pow_le_pow_of_le_one hμ0.le hμ1 (by omega))

lemma const (v : F) (j : ℕ) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) :
    PoleControl j 0 (fun _ : E => v) w (max 1 ‖v‖) μ := by
  refine of_control ?_ hμ0 hμ1
  intro i _
  cases i with
  | zero =>
    rw [norm_iteratedFDeriv_zero]
    exact le_max_right 1 ‖v‖
  | succ i =>
    have hz : iteratedFDeriv ℝ (i + 1) (fun _ : E => v) w = 0 :=
      congrFun (iteratedFDeriv_const_of_ne (𝕜 := ℝ) (Nat.succ_ne_zero i) v) w
    rw [hz, norm_zero]
    exact zero_le_one.trans (le_max_left 1 ‖v‖)

lemma zero (j : ℕ) (hμ0 : 0 < μ) (_hμ1 : μ ≤ 1) :
    PoleControl j 0 (0 : E → F) w 1 μ := by
  intro i _
  have h1 : 0 ≤ (1 : ℝ) / μ ^ (0 + i) := div_nonneg zero_le_one (pow_pos hμ0 _).le
  cases i with
  | zero =>
    rw [norm_iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
    exact h1
  | succ i =>
    have hz : iteratedFDeriv ℝ (i + 1) (0 : E → F) w = 0 :=
      congrFun (iteratedFDeriv_const_of_ne (𝕜 := ℝ) (Nat.succ_ne_zero i) (0 : F)) w
    rw [hz, norm_zero]
    exact h1

lemma add (h₁ : PoleControl j p f₁ w B μ) (h₂ : PoleControl j p f₂ w C μ)
    (hf₁ : ContDiffAt ℝ ∞ f₁ w) (hf₂ : ContDiffAt ℝ ∞ f₂ w) :
    PoleControl j p (f₁ + f₂) w (B + C) μ := by
  intro i hi
  rw [iteratedFDeriv_add_apply (hf₁.of_le (by simp)) (hf₂.of_le (by simp)), add_div]
  exact (norm_add_le _ _).trans (add_le_add (h₁ i hi) (h₂ i hi))

lemma neg (h : PoleControl j p f w C μ) :
    PoleControl j p (-f) w C μ := by
  intro i hi
  rw [iteratedFDeriv_neg_apply, norm_neg]
  exact h i hi

lemma congr (h : PoleControl j p f₁ w C μ) (he : f₁ =ᶠ[𝓝 w] f₂) :
    PoleControl j p f₂ w C μ := by
  intro i hi
  rw [← (he.iteratedFDeriv ℝ i).eq_of_nhds]
  exact h i hi

lemma clm (h : PoleControl j p f w C μ) (hf : ContDiffAt ℝ ∞ f w) (L : F →L[ℝ] G) :
    PoleControl j p (L ∘ f) w (‖L‖ * C) μ := by
  intro i hi
  rw [mul_div_assoc]
  exact (L.norm_iteratedFDeriv_comp_left hf (by simp)).trans
    (mul_le_mul_of_nonneg_left (h i hi) (norm_nonneg L))

lemma comp_clm {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {L : E' →L[ℝ] E} {w' : E'}
    (h : PoleControl j p f (L w') C μ) (hf : Reg f (L w'))
    (hL : ‖L‖ ≤ 1) (hμ0 : 0 < μ) :
    PoleControl j p (f ∘ L) w' C μ := by
  induction j generalizing F f p with
  | zero =>
    intro i hi
    have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
    subst hi0
    simpa [norm_iteratedFDeriv_zero] using h 0 le_rfl
  | succ j ih =>
    intro i hi
    cases i with
    | zero => simpa [norm_iteratedFDeriv_zero] using h 0 (Nat.zero_le _)
    | succ i =>
      rw [← norm_iteratedFDeriv_fderiv]
      have hfd_pole : PoleControl j (p + 1) (fderiv ℝ f) (L w') C μ := by
        intro l hl
        rw [norm_iteratedFDeriv_fderiv]
        have heq : p + 1 + l = p + (l + 1) := by omega
        rw [heq]
        exact h (l + 1) (Nat.succ_le_succ hl)
      have hfd_reg : Reg (fderiv ℝ f) (L w') :=
        hf.mono fun _ hy => hy.fderiv_right (m := ∞) (by simp)
      have hcomp_fd : PoleControl j (p + 1) (fderiv ℝ f ∘ L) w' C μ :=
        ih hfd_pole hfd_reg
      let compR : (E →L[ℝ] F) →L[ℝ] (E' →L[ℝ] F) :=
        (ContinuousLinearMap.compL ℝ E' E F).flip L
      have hcompR_norm : ‖compR‖ ≤ 1 := by
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T => ?_
        rw [one_mul]
        exact (T.opNorm_comp_le L).trans (mul_le_of_le_one_right (norm_nonneg T) hL)
      have hfeq : fderiv ℝ (f ∘ L) =ᶠ[𝓝 w'] compR ∘ (fderiv ℝ f ∘ L) := by
        filter_upwards [L.continuous.continuousAt.eventually hf] with y hy
        rw [fderiv_comp y (hy.differentiableAt (by simp)) L.differentiableAt, L.fderiv]
        rfl
      have hclm := (hcomp_fd.clm ((hfd_reg.atPt).comp w' L.contDiff.contDiffAt) compR).congr hfeq.symm
      have hstep := hclm i (Nat.le_of_succ_le_succ hi)
      have hC0 : 0 ≤ C := h.nonneg hμ0
      have heq : p + 1 + i = p + (i + 1) := by omega
      rw [heq] at hstep
      refine hstep.trans ?_
      have h1 : ‖compR‖ * C ≤ C := by
        calc ‖compR‖ * C ≤ 1 * C := mul_le_mul_of_nonneg_right hcompR_norm hC0
        _ = C := one_mul C
      exact div_le_div_of_nonneg_right h1 (pow_pos hμ0 _).le

lemma comp_snd {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {z : A × E} (h : PoleControl j p f z.2 C μ) (hf : Reg f z.2) (hμ0 : 0 < μ) :
    PoleControl j p (fun w : A × E => f w.2) z C μ := by
  let L : A × E →L[ℝ] E := ContinuousLinearMap.snd ℝ A E
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
    rw [one_mul]; exact norm_snd_le u
  exact h.comp_clm (L := L) (w' := z) hf hL hμ0

lemma bilin {p₁ p₂ : ℕ}
    (h₁ : PoleControl j p₁ f w B μ) (h₂ : PoleControl j p₂ g w C μ)
    (hf : Reg f w) (hg : Reg g w) (L : F →L[ℝ] G →L[ℝ] H) (hμ0 : 0 < μ) :
    PoleControl j (p₁ + p₂) (fun y => L (f y) (g y)) w (‖L‖ * 2 ^ j * B * C) μ := by
  obtain ⟨U, hu, hwu, hfs⟩ := hf.openSet
  obtain ⟨V, hv, hwv, hgs⟩ := hg.openSet
  have hUV := hu.inter hv
  have hwUV : w ∈ U ∩ V := ⟨hwu, hwv⟩
  have hB0 : 0 ≤ B := h₁.nonneg hμ0
  have hC0 : 0 ≤ C := h₂.nonneg hμ0
  intro i hi
  have e := L.norm_iteratedFDerivWithin_le_of_bilinear (hfs.mono inter_subset_left)
    (hgs.mono inter_subset_right) hUV.uniqueDiffOn hwUV (n := i) (by simp)
  have he {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (u : E → A) (a : ℕ) :=
    iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (f := u) a hUV hwUV
  simp only [he] at e
  refine e.trans ?_
  calc
    ‖L‖ * ∑ a ∈ Finset.range (i + 1),
        (i.choose a : ℝ) * ‖iteratedFDeriv ℝ a f w‖ * ‖iteratedFDeriv ℝ (i - a) g w‖
      ≤ ‖L‖ * ∑ a ∈ Finset.range (i + 1),
          (i.choose a : ℝ) * (B * C / μ ^ (p₁ + p₂ + i)) := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg L)
        refine Finset.sum_le_sum fun a ha => ?_
        have ha' : a ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        have hmul : (B / μ ^ (p₁ + a)) * (C / μ ^ (p₂ + (i - a))) =
            B * C / μ ^ (p₁ + p₂ + i) := by
          rw [div_mul_div_comm, ← pow_add]
          congr 2
          omega
        calc
          (i.choose a : ℝ) * ‖iteratedFDeriv ℝ a f w‖ * ‖iteratedFDeriv ℝ (i - a) g w‖
            ≤ (i.choose a : ℝ) * (B / μ ^ (p₁ + a)) * (C / μ ^ (p₂ + (i - a))) := by
              gcongr
              · exact h₁ a (ha'.trans hi)
              · exact h₂ (i - a) (Nat.le_trans (Nat.sub_le i a) hi)
          _ = (i.choose a : ℝ) * ((B / μ ^ (p₁ + a)) * (C / μ ^ (p₂ + (i - a)))) := by ring
          _ = (i.choose a : ℝ) * (B * C / μ ^ (p₁ + p₂ + i)) := by rw [hmul]
    _ = ‖L‖ * 2 ^ i * B * C / μ ^ (p₁ + p₂ + i) := by
        rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
        ring
    _ ≤ ‖L‖ * 2 ^ j * B * C / μ ^ (p₁ + p₂ + i) := by
        have h2 : (2 : ℝ) ^ i ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hi
        have hpos : 0 < μ ^ (p₁ + p₂ + i) := pow_pos hμ0 _
        gcongr

lemma smul {p₁ p₂ : ℕ} {a : E → ℝ}
    (ha : PoleControl j p₁ a w B μ) (hf : PoleControl j p₂ f w C μ)
    (hra : Reg a w) (hrf : Reg f w) (hμ0 : 0 < μ) :
    PoleControl j (p₁ + p₂) (fun y => a y • f y) w (2 ^ j * B * C) μ := by
  let L : ℝ →L[ℝ] F →L[ℝ] F := ContinuousLinearMap.lsmul ℝ ℝ
  have hL : ‖L‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun c => ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    simp [L, norm_smul]
  have hB0 : 0 ≤ B := ha.nonneg hμ0
  have hC0 : 0 ≤ C := hf.nonneg hμ0
  have hb := bilin ha hf hra hrf L hμ0
  intro i hi
  refine (hb i hi).trans ?_
  have hpos : 0 < μ ^ (p₁ + p₂ + i) := pow_pos hμ0 _
  calc
    ‖L‖ * 2 ^ j * B * C / μ ^ (p₁ + p₂ + i)
      ≤ 1 * 2 ^ j * B * C / μ ^ (p₁ + p₂ + i) := by gcongr
    _ = 2 ^ j * B * C / μ ^ (p₁ + p₂ + i) := by ring

lemma sum {ι : Type} (s : Finset ι) (f : ι → E → F) (C : ι → ℝ)
    (hf : ∀ a ∈ s, ContDiffAt ℝ ∞ (f a) w)
    (h : ∀ a ∈ s, PoleControl j p (f a) w (C a) μ) (_hμ0 : 0 < μ) :
    PoleControl j p (fun y => ∑ a ∈ s, f a y) w (∑ a ∈ s, C a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro i _
    simp only [Finset.sum_empty, zero_div]
    cases i with
    | zero => rw [norm_iteratedFDeriv_zero, norm_zero]
    | succ i =>
      rw [congrFun (iteratedFDeriv_const_of_ne (𝕜 := ℝ) (Nat.succ_ne_zero i) (0 : F)) w]
      simp
  | insert a s ha ih =>
    have hsum_cd : ContDiffAt ℝ ∞ (fun y => ∑ b ∈ s, f b y) w :=
      ContDiffAt.sum fun b hb => hf b (Finset.mem_insert_of_mem hb)
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih (fun b hb => hf b (Finset.mem_insert_of_mem hb))
      (fun b hb => h b (Finset.mem_insert_of_mem hb))
    have hadd := h1.add h2 (hf a (Finset.mem_insert_self a s)) hsum_cd
    have heq : (fun y => ∑ b ∈ insert a s, f b y) = f a + fun y => ∑ b ∈ s, f b y := by
      funext y
      exact Finset.sum_insert ha
    rw [heq, Finset.sum_insert ha]
    exact hadd

/-- Sharp `O(μ^{-(1 + i)})` derivative bound for the reciprocal `(g y)⁻¹` on any normed space. -/
theorem inv_comp (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : ℕ) {B : ℝ} (_hB : 1 ≤ B) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {g : E → ℝ} {w : E} {μ : ℝ},
      Reg g w → 0 < μ → μ ≤ 1 → μ ≤ |g w| → Control j g w B →
      PoleControl j 1 (fun y => (g y)⁻¹) w C μ := by
  induction j with
  | zero =>
    refine ⟨1, le_rfl, fun {g w μ} _ hμ0 _ hμg _ i hi => ?_⟩
    have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
    subst hi0
    rw [norm_iteratedFDeriv_zero, add_zero, pow_one, Real.norm_eq_abs, abs_inv, one_div]
    exact inv_anti₀ hμ0 hμg
  | succ j ih =>
    obtain ⟨C_j, hCj1, hIH⟩ := ih
    let C_next : ℝ := max 1 (2 ^ j * (2 ^ j * C_j * C_j) * B)
    have hCn1 : 1 ≤ C_next := le_max_left _ _
    refine ⟨C_next, hCn1, fun {g w μ} hg hμ0 hμ1 hμg hctrl => ?_⟩
    have hgw_ne : g w ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at hμg
      linarith
    have hf_reg : Reg (fun y => (g y)⁻¹) w := by
      have hne : ∀ᶠ y in 𝓝 w, g y ≠ 0 :=
        hg.atPt.continuousAt.eventually (isOpen_ne.mem_nhds hgw_ne)
      filter_upwards [hg, hne] with y hy hyn
      exact hy.inv hyn
    have h_ih : PoleControl j 1 (fun y => (g y)⁻¹) w C_j μ :=
      hIH hg hμ0 hμ1 hμg (hctrl.mono (Nat.le_succ j) le_rfl)
    have hsq : PoleControl j 2 (fun y => (g y)⁻¹ * (g y)⁻¹) w (2 ^ j * C_j * C_j) μ :=
      h_ih.smul h_ih hf_reg hf_reg hμ0
    have hfd_ctrl : Control j (fderiv ℝ g) w B := by
      intro l hl
      rw [norm_iteratedFDeriv_fderiv]
      exact hctrl (l + 1) (Nat.succ_le_succ hl)
    have hfd_reg : Reg (fderiv ℝ g) w :=
      hg.mono fun _ hy => hy.fderiv_right (m := ∞) (by simp)
    have hfd_pole : PoleControl j 0 (fderiv ℝ g) w B μ :=
      of_control hfd_ctrl hμ0 hμ1
    have hprod : PoleControl j 2 (fun y => -(((g y)⁻¹ * (g y)⁻¹) • fderiv ℝ g y)) w
        (2 ^ j * (2 ^ j * C_j * C_j) * B) μ := by
      have hsm := (hsq.smul hfd_pole
        (hf_reg.mono fun _ hy => hy.mul hy) hfd_reg hμ0).neg
      have hfn : (fun y => -(((g y)⁻¹ * (g y)⁻¹) • fderiv ℝ g y)) =
          -(fun y => ((g y)⁻¹ * (g y)⁻¹) • fderiv ℝ g y) := rfl
      rw [hfn]
      intro i hi
      simpa only [add_zero] using hsm i hi
    have hfeq : fderiv ℝ (fun y => (g y)⁻¹) =ᶠ[𝓝 w]
        fun y => -(((g y)⁻¹ * (g y)⁻¹) • fderiv ℝ g y) := by
      have hne : ∀ᶠ y in 𝓝 w, g y ≠ 0 :=
        hg.atPt.continuousAt.eventually (isOpen_ne.mem_nhds hgw_ne)
      filter_upwards [hg, hne] with y hy hyn
      have hfd := (hasFDerivAt_inv hyn).comp y (hy.differentiableAt (by simp)).hasFDerivAt
      change fderiv ℝ ((fun x : ℝ => x⁻¹) ∘ g) y = _
      rw [hfd.fderiv]
      ext v
      change fderiv ℝ g y v * -(g y ^ 2)⁻¹ = -((g y)⁻¹ * (g y)⁻¹ * fderiv ℝ g y v)
      rw [sq, mul_inv]
      ring
    have hfderiv_pole : PoleControl j 2 (fderiv ℝ (fun y => (g y)⁻¹)) w C_next μ :=
      (hprod.congr hfeq.symm).mono le_rfl le_rfl (le_max_right _ _) hμ0 hμ1
    intro i hi
    cases i with
    | zero =>
      rw [norm_iteratedFDeriv_zero, add_zero, pow_one, Real.norm_eq_abs, abs_inv]
      calc
        |g w|⁻¹ ≤ μ⁻¹ := inv_anti₀ hμ0 hμg
        _ = 1 / μ := (one_div μ).symm
        _ ≤ C_next / μ := div_le_div_of_nonneg_right hCn1 hμ0.le
    | succ i =>
      rw [← norm_iteratedFDeriv_fderiv]
      have hstep := hfderiv_pole i (Nat.le_of_succ_le_succ hi)
      have hexp : 2 + i = 1 + (i + 1) := by omega
      rwa [hexp] at hstep

end PoleControl

/-! ### 3. Quantitative denominator-margin estimates for `Universal.Expr` and `recipe A b k` -/

/-- Uniform `O(μ^{-(poleOrder e + i)})` derivative estimate for any symbolic inverse expression
`Universal.Expr.rule` on the jet ball `‖w‖ ≤ M` with denominator margin `|denom b k w| ≥ μ`. -/
theorem expr_pole_bound (e : Universal.Expr n q) (b : Universal.RingX n q) (k j : ℕ)
    {M : ℝ} (_hM : 0 ≤ M) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ w : Tower n k (R q), ‖w‖ ≤ M →
      ∀ μ : ℝ, 0 < μ → μ ≤ 1 → μ ≤ |denom b k w| →
      PoleControl j (poleOrder e)
        (fun z => Universal.Expr.rule (gather k z) (tensorData k) (denom b k z)⁻¹ e) w C μ := by
  let : ProperSpace (Tower n k (R q)) := FiniteDimensional.proper ℝ _
  have hK : IsCompact (closedBall (0 : Tower n k (R q)) M) := isCompact_closedBall 0 M
  obtain ⟨B_b, hBb1, hBb⟩ := Nash.compact_control hK
    (fun z _ => (denom_smooth b k).contDiffAt (x := z)) j
  obtain ⟨C_inv, hCinv1, hInv⟩ := PoleControl.inv_comp (Tower n k (R q)) j hBb1
  induction e with
  | zero =>
    refine ⟨1, le_rfl, fun w _ μ hμ0 hμ1 _ => ?_⟩
    exact PoleControl.zero j hμ0 hμ1
  | entry t l =>
    refine ⟨max 1 ‖tensorData k t l‖, le_max_left _ _, fun w _ μ hμ0 hμ1 _ => ?_⟩
    exact PoleControl.const (tensorData k t l) j hμ0 hμ1
  | add a d iha ihd =>
    obtain ⟨Ca, hCa1, Ha⟩ := iha
    obtain ⟨Cd, hCd1, Hd⟩ := ihd
    refine ⟨Ca + Cd, by linarith, fun w hw μ hμ0 hμ1 hμb => ?_⟩
    have hbw : denom b k w ≠ 0 := fun h0 => by rw [h0, abs_zero] at hμb; linarith
    have hreg (u : Universal.Expr n q) :
        ContDiffAt ℝ ∞
          (fun z => Universal.Expr.rule (gather k z) (tensorData k) (denom b k z)⁻¹ u) w :=
      Universal.Expr.rule_smooth (z := gather k) (H := fun _ => tensorData k)
        (fun t => (gather_smooth k t).contDiffAt)
        (fun _ _ => contDiffAt_const) ((denom_smooth b k).contDiffAt.inv hbw) u
    have ha' := (Ha w hw μ hμ0 hμ1 hμb).mono le_rfl (le_max_left (poleOrder a) (poleOrder d)) le_rfl hμ0 hμ1
    have hd' := (Hd w hw μ hμ0 hμ1 hμb).mono le_rfl (le_max_right (poleOrder a) (poleOrder d)) le_rfl hμ0 hμ1
    exact ha'.add hd' (hreg a) (hreg d)
  | neg a iha =>
    obtain ⟨Ca, hCa1, Ha⟩ := iha
    exact ⟨Ca, hCa1, fun w hw μ hμ0 hμ1 hμb => (Ha w hw μ hμ0 hμ1 hμb).neg⟩
  | scale f a iha =>
    obtain ⟨Ca, hCa1, Ha⟩ := iha
    obtain ⟨Bf, hBf1, hBf⟩ := Nash.compact_control hK
      (fun z _ => (denom_smooth f k).contDiffAt (x := z)) j
    refine ⟨2 ^ j * Bf * Ca, ?_, fun w hw μ hμ0 hμ1 hμb => ?_⟩
    · have h2 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h2 hBf1) hCa1
    · have hwK : w ∈ closedBall (0 : Tower n k (R q)) M := by simpa [mem_closedBall, dist_zero_right]
      have hbw : denom b k w ≠ 0 := fun h0 => by rw [h0, abs_zero] at hμb; linarith
      have hf_pole : PoleControl j 0 (denom f k) w Bf μ :=
        PoleControl.of_control (hBf w hwK) hμ0 hμ1
      have hf_reg : Reg (denom f k) w :=
        Eventually.of_forall fun z => (denom_smooth f k).contDiffAt
      have ha_reg : Reg
          (fun z => Universal.Expr.rule (gather k z) (tensorData k) (denom b k z)⁻¹ a) w := by
        have hne : ∀ᶠ z in 𝓝 w, denom b k z ≠ 0 :=
          (denom_smooth b k).continuous.continuousAt.eventually (isOpen_ne.mem_nhds hbw)
        filter_upwards [hne] with z hz
        exact Universal.Expr.rule_smooth (z := gather k) (H := fun _ => tensorData k)
          (fun t => (gather_smooth k t).contDiffAt)
          (fun _ _ => contDiffAt_const) ((denom_smooth b k).contDiffAt.inv hz) a
      have hsm := hf_pole.smul (Ha w hw μ hμ0 hμ1 hμb) hf_reg ha_reg hμ0
      intro i hi
      simpa only [Universal.Expr.rule, denom, poleOrder, zero_add] using hsm i hi
  | divide a iha =>
    obtain ⟨Ca, hCa1, Ha⟩ := iha
    refine ⟨2 ^ j * C_inv * Ca, ?_, fun w hw μ hμ0 hμ1 hμb => ?_⟩
    · have h2 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h2 hCinv1) hCa1
    · have hwK : w ∈ closedBall (0 : Tower n k (R q)) M := by simpa [mem_closedBall, dist_zero_right]
      have hbw : denom b k w ≠ 0 := fun h0 => by rw [h0, abs_zero] at hμb; linarith
      have hgb_reg : Reg (denom b k) w :=
        Eventually.of_forall fun z => (denom_smooth b k).contDiffAt
      have hinv_pole : PoleControl j 1 (fun z => (denom b k z)⁻¹) w C_inv μ :=
        hInv hgb_reg hμ0 hμ1 hμb (hBb w hwK)
      have hinv_reg : Reg (fun z => (denom b k z)⁻¹) w := by
        have hne : ∀ᶠ z in 𝓝 w, denom b k z ≠ 0 :=
          (denom_smooth b k).continuous.continuousAt.eventually (isOpen_ne.mem_nhds hbw)
        filter_upwards [hne] with z hz
        exact (denom_smooth b k).contDiffAt.inv hz
      have ha_reg : Reg
          (fun z => Universal.Expr.rule (gather k z) (tensorData k) (denom b k z)⁻¹ a) w := by
        have hne : ∀ᶠ z in 𝓝 w, denom b k z ≠ 0 :=
          (denom_smooth b k).continuous.continuousAt.eventually (isOpen_ne.mem_nhds hbw)
        filter_upwards [hne] with z hz
        exact Universal.Expr.rule_smooth (z := gather k) (H := fun _ => tensorData k)
          (fun t => (gather_smooth k t).contDiffAt)
          (fun _ _ => contDiffAt_const) ((denom_smooth b k).contDiffAt.inv hz) a
      have hsm := hinv_pole.smul (Ha w hw μ hμ0 hμ1 hμb) hinv_reg ha_reg hμ0
      intro i hi
      simpa only [Universal.Expr.rule, poleOrder, add_comm 1 (poleOrder a)] using hsm i hi

lemma iteratedFDeriv_clm_proj {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {q : ℕ}
    (r : Fin q) {f : E → (F →L[ℝ] R q)} {z : E} (hf : ContDiffAt ℝ ∞ f z)
    (i : ℕ) (v : Fin i → E) (u : F) :
    ((iteratedFDeriv ℝ i f z v) u) r =
      (iteratedFDeriv ℝ i (fun w => (ContinuousLinearMap.proj (R := ℝ) r).comp (f w)) z v) u := by
  let ev : (F →L[ℝ] R q) →L[ℝ] (F →L[ℝ] ℝ) :=
    ContinuousLinearMap.compL ℝ F (R q) ℝ (ContinuousLinearMap.proj r)
  have h := ev.iteratedFDeriv_comp_left hf (i := i) (by simp)
  simpa [ev, Function.comp_def] using congrArg (fun M => M v u) h.symm

/-- Uniform `O(μ^{-(systemPole A b + i)})` derivative estimate for `Targets.recipe A b k`
on the jet ball `‖z.2‖ ≤ M` with denominator margin `|denom b k z.2| ≥ μ`. -/
theorem recipe_pole_bound (A : Universal.Plan.System n q) (b : Universal.RingX n q) (k j : ℕ)
    {M : ℝ} (hM : 0 ≤ M) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ z : Inputs n q k, ‖z.2‖ ≤ M →
      ∀ μ : ℝ, 0 < μ → μ ≤ 1 → μ ≤ |denom b k z.2| →
      PoleControl j (systemPole A b) (recipe A b k) z C μ := by
  choose Ce hCe1 hCe using fun (r : Fin q) (t : Jets.SymSlot n) =>
    expr_pole_bound (Universal.Expr.compile A b r t) b k j hM
  let C_comp : Fin q → ℝ := fun r => ∑ t : Jets.SymSlot n, Ce r t
  let C_pi : ℝ := max 1 (∑ r : Fin q, C_comp r)
  have hCpi1 : 1 ≤ C_pi := le_max_left _ _
  refine ⟨C_pi, hCpi1, fun z hz μ hμ0 hμ1 hμb => ?_⟩
  have hbw : denom b k z.2 ≠ 0 := fun h0 => by rw [h0, abs_zero] at hμb; linarith
  have hrec_cd : ContDiffAt ℝ ∞ (recipe A b k) z :=
    (recipe_smooth A b k z hbw).contDiffAt ((domain_open b k).mem_nhds hbw)
  let compFn (r : Fin q) : Tower n k (R q) → (Tower n k (Mat n) →L[ℝ] ℝ) :=
    fun w => Universal.Expr.component A b r (gather k w) (tensorData k)
  have hcomp_pole (r : Fin q) : PoleControl j (systemPole A b) (compFn r) z.2 (C_comp r) μ := by
    refine PoleControl.sum Finset.univ
      (fun t w => Universal.Expr.rule (gather k w) (tensorData k) (denom b k w)⁻¹
        (Universal.Expr.compile A b r t)) (Ce r) ?_ ?_ hμ0
    · intro t _
      exact Universal.Expr.rule_smooth (z := gather k) (H := fun _ => tensorData k)
        (fun s => (gather_smooth k s).contDiffAt)
        (fun _ _ => contDiffAt_const) ((denom_smooth b k).contDiffAt.inv hbw) _
    · intro t _
      have hp_le : poleOrder (Universal.Expr.compile A b r t) ≤ systemPole A b := by
        unfold systemPole
        exact (Finset.le_sup (f := fun s => poleOrder (Universal.Expr.compile A b r s))
          (Finset.mem_univ t)).trans
          (Finset.le_sup (f := fun l => Finset.univ.sup fun s =>
            poleOrder (Universal.Expr.compile A b l s)) (Finset.mem_univ r))
      exact (hCe r t z.2 hz μ hμ0 hμ1 hμb).mono le_rfl hp_le le_rfl hμ0 hμ1
  have hcomp_in_pole (r : Fin q) :
      PoleControl j (systemPole A b) (fun w : Inputs n q k => compFn r w.2) z (C_comp r) μ := by
    have hreg : Reg (compFn r) z.2 := by
      have hne : ∀ᶠ w in 𝓝 z.2, denom b k w ≠ 0 :=
        (denom_smooth b k).continuous.continuousAt.eventually (isOpen_ne.mem_nhds hbw)
      filter_upwards [hne] with w hw
      exact Universal.Expr.component_smooth (z := gather k) (H := fun _ => tensorData k)
        (fun s => (gather_smooth k s).contDiffAt) (fun _ _ => contDiffAt_const) A b hw r
    exact (hcomp_pole r).comp_snd hreg hμ0
  have hCpi_ge (r : Fin q) : C_comp r ≤ C_pi := by
    have hcr_nn (r' : Fin q) : 0 ≤ C_comp r' :=
      Finset.sum_nonneg fun t _ => zero_le_one.trans (hCe1 r' t)
    exact (Finset.single_le_sum (fun r' _ => hcr_nn r') (Finset.mem_univ r)).trans (le_max_right 1 _)
  intro i hi
  have hpos : 0 < μ ^ (systemPole A b + i) := pow_pos hμ0 _
  have hCpi0 : 0 ≤ C_pi := zero_le_one.trans hCpi1
  refine ContinuousMultilinearMap.opNorm_le_bound (div_nonneg hCpi0 hpos.le) fun v => ?_
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (div_nonneg hCpi0 hpos.le) (Finset.prod_nonneg fun _ _ => norm_nonneg _)) fun u => ?_
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg (div_nonneg hCpi0 hpos.le)
    (Finset.prod_nonneg fun _ _ => norm_nonneg _)) (norm_nonneg u))).mpr fun r => ?_
  have hcomp_eval : ((iteratedFDeriv ℝ i (recipe A b k) z v) u) r =
      (iteratedFDeriv ℝ i (fun w : Inputs n q k => compFn r w.2) z v) u := by
    rw [iteratedFDeriv_clm_proj r hrec_cd i v u]
    have hev_fn : (fun w => (ContinuousLinearMap.proj (R := ℝ) r).comp (recipe A b k w)) =
        fun w : Inputs n q k => compFn r w.2 := by
      funext w
      ext y
      rfl
    rw [hev_fn]
  rw [hcomp_eval]
  calc
    ‖(iteratedFDeriv ℝ i (fun w : Inputs n q k => compFn r w.2) z v) u‖
      ≤ ‖iteratedFDeriv ℝ i (fun w : Inputs n q k => compFn r w.2) z v‖ * ‖u‖ :=
        ContinuousLinearMap.le_opNorm _ u
    _ ≤ (‖iteratedFDeriv ℝ i (fun w : Inputs n q k => compFn r w.2) z‖ * ∏ a : Fin i, ‖v a‖) * ‖u‖ :=
        mul_le_mul_of_nonneg_right (ContinuousMultilinearMap.le_opNorm _ v) (norm_nonneg u)
    _ ≤ ((C_comp r / μ ^ (systemPole A b + i)) * ∏ a : Fin i, ‖v a‖) * ‖u‖ := by
        gcongr
        exact hcomp_in_pole r i hi
    _ ≤ ((C_pi / μ ^ (systemPole A b + i)) * ∏ a : Fin i, ‖v a‖) * ‖u‖ := by
        gcongr
        exact hCpi_ge r

/-- Explicit inverse operator norm bound `‖recipe A b k z‖ ≤ C_op / μ ^ (systemPole A b)`
in terms of the denominator margin `μ ≤ |denom b k z.2|`. -/
theorem recipe_opNorm_bound (A : Universal.Plan.System n q) (b : Universal.RingX n q) (k : ℕ)
    {M : ℝ} (hM : 0 ≤ M) :
    ∃ C_op : ℝ, 1 ≤ C_op ∧ ∀ z : Inputs n q k, ‖z.2‖ ≤ M →
      ∀ μ : ℝ, 0 < μ → μ ≤ 1 → μ ≤ |denom b k z.2| →
      ‖recipe A b k z‖ ≤ C_op / μ ^ systemPole A b := by
  obtain ⟨C, hC1, H⟩ := recipe_pole_bound A b k 0 hM
  exact ⟨C, hC1, fun z hz μ hμ0 hμ1 hμb => (H z hz μ hμ0 hμ1 hμb).val⟩

/-- Explicit linearized correction cost bound `‖displacement A b k X g x‖ ≤ (C_op / μ^p) * ‖jet k g x‖`
on a compact set `L` with denominator margin `DenomMargin b k L X μ`. -/
theorem linearized_correction_cost (A : Universal.Plan.System n q) (b : Universal.RingX n q)
    (k : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    ∃ C_op : ℝ, 1 ≤ C_op ∧ ∀ {L : Set (R n)} {X : R n → R q} {g : R n → Mat n} {μ : ℝ},
      DenomMargin b k L X μ → μ ≤ 1 → (∀ x ∈ L, ‖jet k X x‖ ≤ M) →
      ∀ x ∈ L, ‖displacement A b k X g x‖ ≤ (C_op / μ ^ systemPole A b) * ‖jet k g x‖ := by
  obtain ⟨C_op, hCop1, H⟩ := recipe_opNorm_bound A b k hM
  refine ⟨C_op, hCop1, fun {L X g μ} hμ hμ1 hXM x hx => ?_⟩
  have hop := H (x, jet k X x) (hXM x hx) μ hμ.1 hμ1 (hμ.2 x hx)
  exact ((recipe A b k (x, jet k X x)).le_opNorm (jet k g x)).trans
    (mul_le_mul_of_nonneg_right hop (norm_nonneg _))

/-- Explicit Lipschitz safe jet radius: on `‖jet k Y x‖ ≤ B_Y`, staying within
`η(μ) = min 1 (μ / (2 * L_b))` of `jet k Y x` keeps `|denom b k z| ≥ μ / 2`. -/
theorem safe_jet_radius (b : Universal.RingX n q) (k : ℕ) {B_Y : ℝ} (_hB : 0 ≤ B_Y) :
    ∃ L_b : ℝ, 1 ≤ L_b ∧ ∀ {w z : Tower n k (R q)} {μ : ℝ},
      ‖w‖ ≤ B_Y → 0 < μ → μ ≤ |denom b k w| →
      ‖z - w‖ ≤ min 1 (μ / (2 * L_b)) →
      ‖z‖ ≤ B_Y + 1 ∧ μ / 2 ≤ |denom b k z| := by
  let : ProperSpace (Tower n k (R q)) := FiniteDimensional.proper ℝ _
  have hK : IsCompact (closedBall (0 : Tower n k (R q)) (B_Y + 2)) :=
    isCompact_closedBall 0 (B_Y + 2)
  obtain ⟨L_b, hLb1, hLb⟩ := Nash.compact_control hK
    (fun z _ => (denom_smooth b k).contDiffAt (x := z)) 1
  refine ⟨L_b, hLb1, fun {w z μ} hw hμ0 hμw hzw => ?_⟩
  have hzw1 : ‖z - w‖ ≤ 1 := hzw.trans (min_le_left _ _)
  have hzwμ : ‖z - w‖ ≤ μ / (2 * L_b) := hzw.trans (min_le_right _ _)
  have hz_norm : ‖z‖ ≤ B_Y + 1 := by
    calc
      ‖z‖ = ‖w + (z - w)‖ := by rw [add_sub_cancel]
      _ ≤ ‖w‖ + ‖z - w‖ := norm_add_le _ _
      _ ≤ B_Y + 1 := add_le_add hw hzw1
  have hball : Convex ℝ (ball (0 : Tower n k (R q)) (B_Y + 2)) := convex_ball 0 _
  have hdiff : DifferentiableOn ℝ (denom b k) (ball 0 (B_Y + 2)) :=
    (denom_smooth b k).differentiable (by simp) |>.differentiableOn
  have hfd_bd : ∀ u ∈ ball (0 : Tower n k (R q)) (B_Y + 2),
      ‖fderivWithin ℝ (denom b k) (ball 0 (B_Y + 2)) u‖ ≤ L_b := by
    intro u hu
    have hfd_eq : ‖fderiv ℝ (denom b k) u‖ ≤ L_b := by
      rw [← norm_iteratedFDeriv_one]
      exact hLb u (ball_subset_closedBall hu) 1 le_rfl
    have huniq : UniqueDiffWithinAt ℝ (ball (0 : Tower n k (R q)) (B_Y + 2)) u :=
      Metric.isOpen_ball.uniqueDiffOn u hu
    rwa [fderivWithin_eq_fderiv huniq ((denom_smooth b k).differentiable (by simp) u)]
  have hw_mem : w ∈ ball (0 : Tower n k (R q)) (B_Y + 2) := by
    rw [mem_ball, dist_zero_right]
    linarith
  have hz_mem : z ∈ ball (0 : Tower n k (R q)) (B_Y + 2) := by
    rw [mem_ball, dist_zero_right]
    linarith
  have hmvt := hball.norm_image_sub_le_of_norm_fderivWithin_le hdiff hfd_bd hw_mem hz_mem
  have hlip : |denom b k z - denom b k w| ≤ μ / 2 := by
    calc
      |denom b k z - denom b k w| = ‖denom b k z - denom b k w‖ := (Real.norm_eq_abs _).symm
      _ ≤ L_b * ‖z - w‖ := hmvt
      _ ≤ L_b * (μ / (2 * L_b)) := by gcongr
      _ = μ / 2 := by field_simp [show L_b ≠ 0 by linarith]
  refine ⟨hz_norm, ?_⟩
  have htri : |denom b k w| - |denom b k z| ≤ |denom b k z - denom b k w| := by
    have h1 := abs_sub_abs_le_abs_sub (denom b k w) (denom b k z)
    rwa [abs_sub_comm] at h1
  linarith

/-! ### 4. Explicit polynomial scaling of `CurvedSetup.seedFreq` and attainable radius `ε(μ)` -/

/-- Explicit polynomial exponent `E₀(k, m, p)` controlling the seed frequency
`Z.seedFreq ≤ C / (min 1 (min r d_KL) * μ ^ E₀)` as a function of denominator margin `μ`. -/
def marginExponent (k m p : ℕ) : ℕ :=
  let r₀ := k + 1 + sharpStart k m
  max ((p + r₀) + r₀ * p + (k + r₀ + 2) * p) (max (2 * p) (p + 1))

lemma pow_le_pow_of_inv_margin {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) {a b : ℕ} (hab : a ≤ b) :
    (1 : ℝ) / μ ^ a ≤ 1 / μ ^ b :=
  div_le_div_of_nonneg_left zero_le_one (pow_pos hμ0 _)
    (pow_le_pow_of_le_one hμ0.le hμ1 hab)

/-- Explicit uniform seed-frequency constant depending ONLY on
`(n, q, k, m, L_b, C_op, C_r₀, M_h, B_Y, R_x)` (independent of `μ, r, d_KL`). -/
def marginSeedConst (n q k m : ℕ) (L_b C_op C_r₀ M_h B_Y R_x : ℝ) : ℝ :=
  let r₀ := k + 1 + sharpStart k m
  let b := max (B_Y + 1)
    (‖curvedTri n q‖ * 4 ^ sharpOrder k m *
      ((sharpOrder k m).factorial * M_h * (B_Y + 1) ^ sharpOrder k m) * (B_Y + 1) * (B_Y + 1) + 1)
  let H := CurvedMachine.Khigh n q k r₀
  let B_top := b + ceiling n q (k + r₀ + 1) C_op
  let B_max := max R_x (H.K_tx * B_top)
  let A_coef :=
    2 ^ r₀ * (H.K_comp * C_r₀ * B_max ^ r₀) * (H.K_tg * (B_top + H.K_ind * M_h * B_top ^ (k + r₀ + 2)))
  let L_coef := (Ksmooth n q (k + 1)).cost * C_op
  let C_base :=
    ‖curvedTri n q‖ * 4 ^ k * (2 ^ k + 2) *
        (k.factorial * M_h * (b + 1) ^ k) * (b + 1) ^ 2 * A_coef +
      curvedRemConst n q k M_h (b + 1) 2 * L_coef ^ 2
  max (max C_base (4 * L_b * (2 : ℝ) ^ sharpStart k m))
    (max (4 * L_b * ceiling n q m C_op) (max 64 ((2 : ℝ) ^ sharpStart k m)))

/-- Explicit quantitative nonlinear inversion for ANY `CurvedMachine n h k` equipped with
polynomial denominator-margin bounds `(p, L_b, C_op, C_r₀)` on a compact set `L`, yielding:
1. Explicit seed frequency bound `W.seedFreq ≤ marginSeedConst ... / (ρ * μ ^ E₀)`.
2. Explicit attainable metric-neighborhood radius
   `ε(μ) ≥ (1 / max (2*L_b) (marginSeedConst ...) ^ d) * ρ ^ d * μ ^ (d * E₀)`.
3. Nonlinear correction `u` with `ContDiff ℝ ∞ u`, `Off L u`, `Small m u r`,
   and exact equation `Curved.induced h (X + u) = Curved.induced h X + e`. -/
theorem quantitative_curved_inversion
    {h : R q → Mat q} (S : CurvedMachine n h k) (hm : k + 1 ≤ m)
    {K L : Set (R n)} {Y : R n → R q}
    (hK : IsCompact K) (hL : IsCompact L) (_hKL : K ⊆ interior L)
    (hY : ∀ x ∈ L, Reg Y x)
    {d_KL : ℝ} (hd_pos : 0 < d_KL) (hd_sub : cthickening d_KL K ⊆ L)
    {p : ℕ} {L_b C_op C_r₀ M_h B_Y R_x : ℝ}
    (hLb : 1 ≤ L_b) (hCop : 1 ≤ C_op) (hCr₀ : 1 ≤ C_r₀)
    (hMh : 1 ≤ M_h) (hBY : 1 ≤ B_Y) (hRx : 1 ≤ R_x)
    (hL_norm : ∀ x ∈ L, ‖x‖ ≤ R_x)
    (hY_ctrl : ∀ x ∈ L, Control (sharpLoss k m) Y x B_Y)
    {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hη_in : ∀ x ∈ L, ∀ z : Tower n k (R q),
      ‖z - jet k Y x‖ ≤ min 1 (μ / (2 * L_b)) →
      (x, z) ∈ S.domain ∧
      ‖S.coeff (x, z)‖ ≤ C_op / μ ^ p ∧
      Control (k + 1 + sharpStart k m) S.coeff (x, z) (C_r₀ / μ ^ (p + (k + 1 + sharpStart k m))) ∧
      Control (max (k + 2) (max (sharpOrder k m) (2 * k + 1 + sharpStart k m))) h
        (value n k (R q) z) M_h)
    {r : ℝ} (hr : 0 < r) :
    let c_seed := marginSeedConst n q k m L_b C_op C_r₀ M_h B_Y R_x
    ∃ (W : CurvedSetup S m),
      1 ≤ c_seed ∧
      W.seedFreq ≤ c_seed / (min 1 (min r (d_KL / 2)) * μ ^ marginExponent k m p) ∧
      let ε_rad : ℝ := min 1 (min W.δ (1 / W.seedFreq ^ sharpPower k m))
      0 < ε_rad ∧
      (1 / (max (2 * L_b) c_seed) ^ sharpPower k m) *
          (min 1 (min r (d_KL / 2))) ^ sharpPower k m *
          μ ^ (sharpPower k m * marginExponent k m p) ≤ ε_rad ∧
      ∀ {X : R n → R q} {e : R n → Mat n},
        (∀ x ∈ L, Reg X x) → (∀ x ∈ L, Control (sharpLoss k m) (X - Y) x ε_rad) →
        ContDiff ℝ ∞ e → (∀ x i l, e x i l = e x l i) → Off K e →
        Small (sharpLoss k m) e ε_rad →
        ∃ u : R n → R q, ContDiff ℝ ∞ u ∧ Off L u ∧ Small m u r ∧
          Curved.induced h (X + u) = Curved.induced h X + e := by
  let r₀ := k + 1 + sharpStart k m
  let E₀ := marginExponent k m p
  let η : ℝ := min 1 (μ / (2 * L_b))
  have hη_pos : 0 < η := lt_min zero_lt_one (div_pos hμ0 (by linarith))
  have hη_le1 : η ≤ 1 := min_le_left _ _
  have hη_ge : μ / (2 * L_b) ≤ η := by
    apply le_min
    · exact (div_le_one (by linarith)).mpr (by linarith)
    · exact le_rfl
  let : ProperSpace (Inputs n q k) := FiniteDimensional.proper ℝ _
  -- Build compact carrier `P` as the compact image of `L × closedBall 0 η` under `(x, v) ↦ (x, jet k Y x + v)`
  let φ : R n × Tower n k (R q) → Inputs n q k := fun z => (z.1, jet k Y z.1 + z.2)
  have hφ_cont : ContinuousOn φ (L ×ˢ closedBall (0 : Tower n k (R q)) η) := by
    intro z hz
    have hjY : ContinuousAt (fun x => jet k Y x) z.1 := (jet_smooth (hY z.1 hz.1).atPt k).continuousAt
    exact (continuousAt_fst.prodMk ((hjY.comp continuousAt_fst).add continuousAt_snd)).continuousWithinAt
  have hP_comp : IsCompact (φ '' (L ×ˢ closedBall (0 : Tower n k (R q)) η)) :=
    (hL.prod (isCompact_closedBall 0 η)).image_of_continuousOn hφ_cont
  have hP_mem : ∀ w ∈ φ '' (L ×ˢ closedBall (0 : Tower n k (R q)) η),
      w ∈ S.domain ∧
      ‖S.coeff w‖ ≤ C_op / μ ^ p ∧
      Control r₀ S.coeff w (C_r₀ / μ ^ (p + r₀)) ∧
      Control (max (k + 2) (max (sharpOrder k m) (2 * k + 1 + sharpStart k m))) h
        (value n k (R q) w.2) M_h := by
    rintro _ ⟨⟨x, v⟩, ⟨hxL, hv⟩, rfl⟩
    have hv_norm : ‖(jet k Y x + v) - jet k Y x‖ ≤ η := by
      simpa [mem_closedBall, dist_zero_right] using hv
    exact hη_in x hxL (jet k Y x + v) hv_norm
  let P : S.Region := ⟨φ '' (L ×ˢ closedBall 0 η), hP_comp, fun w hw => (hP_mem w hw).1⟩
  have hP_contain (x : R n) (hxL : x ∈ L) (z : Tower n k (R q)) (hz : ‖z - jet k Y x‖ ≤ η) :
      (x, z) ∈ P.carrier := by
    refine ⟨(x, z - jet k Y x), ⟨hxL, by simpa [mem_closedBall, dist_zero_right] using hz⟩, ?_⟩
    simp [φ]
  let ρ : ℝ := min 1 (min r (d_KL / 2))
  have hρ_pos : 0 < ρ := by unfold ρ; positivity
  have hρ_le1 : ρ ≤ 1 := min_le_left _ _
  have hρ_r : ρ ≤ r := (min_le_right _ _).trans (min_le_left _ _)
  have hρ_d : ρ ≤ d_KL / 2 := (min_le_right _ _).trans (min_le_right _ _)
  let δ : ℝ := min r (min (d_KL / 2) (η / 2))
  have hδ_pos : 0 < δ := by unfold δ; positivity
  have hδ_r : δ ≤ r := min_le_left _ _
  have hδ_d : δ ≤ d_KL / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_η : δ ≤ η / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hδ_le1 : δ ≤ 1 := hδ_η.trans (by linarith)
  have hδ_ge : ρ * μ / (4 * L_b) ≤ δ := by
    apply le_min
    · calc
        ρ * μ / (4 * L_b) ≤ ρ * 1 / 1 := by
          apply div_le_div₀ (by positivity) (by nlinarith) zero_lt_one (by linarith)
        _ = ρ := by ring
        _ ≤ r := hρ_r
    · apply le_min
      · calc
          ρ * μ / (4 * L_b) ≤ ρ * 1 / 1 := by
            apply div_le_div₀ (by positivity) (by nlinarith) zero_lt_one (by linarith)
          _ = ρ := by ring
          _ ≤ d_KL / 2 := hρ_d
      · calc
          ρ * μ / (4 * L_b) ≤ 1 * μ / (4 * L_b) := by gcongr
          _ = (μ / (2 * L_b)) / 2 := by ring
          _ ≤ η / 2 := by linarith [hη_ge]
  have hw : cthickening (δ * 2) K ⊆ L :=
    (cthickening_mono (show δ * 2 ≤ d_KL by linarith) K).trans hd_sub
  let b : ℝ := max (B_Y + 1)
    (‖curvedTri n q‖ * 4 ^ sharpOrder k m *
      ((sharpOrder k m).factorial * M_h * (B_Y + 1) ^ sharpOrder k m) * (B_Y + 1) * (B_Y + 1) + 1)
  have hb1 : 1 ≤ b := (show 1 ≤ B_Y + 1 by linarith).trans (le_max_left _ _)
  have hD_pos : 0 ≤ C_op / μ ^ p := div_nonneg (zero_le_one.trans hCop) (pow_pos hμ0 _).le
  have hCc_ge1 : 1 ≤ C_r₀ / μ ^ (p + r₀) := by
    rw [le_div_iff₀ (pow_pos hμ0 _)]
    calc
      1 * μ ^ (p + r₀) = μ ^ (p + r₀) := one_mul _
      _ ≤ 1 := pow_le_one₀ hμ0.le hμ1
      _ ≤ C_r₀ := hCr₀
  let W : CurvedSetup S m :=
    { hm := hm
      K := K
      compact := hK
      δ := δ
      pos := hδ_pos
      P := P
      D := C_op / μ ^ p
      nonneg := hD_pos
      coeff := fun z hz => (hP_mem z hz).2.1
      C_coeff := C_r₀ / μ ^ (p + r₀)
      C_coeff_pos := hCc_ge1
      coeff_high := fun z hz => (hP_mem z hz).2.2.1
      M_h := M_h
      M_h_pos := hMh
      metric_bound := by
        rintro _ ⟨z, hz, rfl⟩
        exact (hP_mem z hz).2.2.2.mono (by omega) le_rfl
      B := b
      large := hb1
      R_x := R_x
      R_x_large := hRx
      outer_bound := fun x hx => hL_norm x (hw hx) }
  -- Now bound `W.seedFreq` explicitly by `c_seed / (ρ * μ ^ E₀)`
  let H := CurvedMachine.Khigh n q k r₀
  have hH1 : 1 ≤ H.K_comp := H.K_comp_pos
  have hH2 : 1 ≤ H.K_tx := H.K_tx_pos
  have hH3 : 1 ≤ H.K_tg := H.K_tg_pos
  have hH4 : 1 ≤ H.K_ind := H.K_ind_pos
  -- Upper bound on `ceiling n q a (C_op / μ ^ p)` is `ceiling n q a C_op / μ ^ p`
  have hceil_scale (a : ℕ) : ceiling n q a (C_op / μ ^ p) = ceiling n q a C_op / μ ^ p := by
    unfold ceiling
    ring
  let B_top : ℝ := b + ceiling n q (k + r₀ + 1) C_op
  have hBtop1 : 1 ≤ B_top := hb1.trans (le_add_of_nonneg_right (ceiling_nn n q _ (zero_le_one.trans hCop)))
  have hBdata_le : b + ceiling n q (k + r₀ + 1) W.D ≤ B_top / μ ^ p := by
    change b + ceiling n q (k + r₀ + 1) (C_op / μ ^ p) ≤ B_top / μ ^ p
    rw [hceil_scale]
    have hb_le : b ≤ b / μ ^ p := by
      rw [le_div_iff₀ (pow_pos hμ0 _)]
      exact mul_le_of_le_one_right (zero_le_one.trans hb1) (pow_le_one₀ hμ0.le hμ1)
    rw [add_div]
    exact add_le_add hb_le le_rfl
  let B_max : ℝ := max R_x (H.K_tx * B_top)
  have hBmax1 : 1 ≤ B_max := hRx.trans (le_max_left _ _)
  have hmax_le : max R_x (H.K_tx * (b + ceiling n q (k + r₀ + 1) W.D)) ≤ B_max / μ ^ p := by
    apply max_le
    · rw [le_div_iff₀ (pow_pos hμ0 _)]
      exact (mul_le_of_le_one_right (zero_le_one.trans hRx) (pow_le_one₀ hμ0.le hμ1)).trans
        (le_max_left _ _)
    · calc
        H.K_tx * (b + ceiling n q (k + r₀ + 1) W.D)
          ≤ H.K_tx * (B_top / μ ^ p) := by gcongr
        _ = (H.K_tx * B_top) / μ ^ p := by ring
        _ ≤ B_max / μ ^ p := by gcongr; exact le_max_right _ _
  let A_coef : ℝ :=
    2 ^ r₀ * (H.K_comp * C_r₀ * B_max ^ r₀) * (H.K_tg * (B_top + H.K_ind * M_h * B_top ^ (k + r₀ + 2)))
  have hAcoef_nn : 0 ≤ A_coef := by
    have := zero_le_one.trans hH1; have := zero_le_one.trans hH2
    have := zero_le_one.trans hH3; have := zero_le_one.trans hH4
    have := zero_le_one.trans hCr₀; have := zero_le_one.trans hBmax1
    have := zero_le_one.trans hBtop1; have := zero_le_one.trans hMh
    positivity
  have hA_bound :
      CurvedMachine.highFactor n q k r₀ W.C_coeff W.M_h (W.B + ceiling n q (k + r₀ + 1) W.D) W.R_x ≤
        A_coef / μ ^ ((p + r₀) + r₀ * p + (k + r₀ + 2) * p) := by
    unfold CurvedMachine.highFactor
    change 2 ^ r₀ * (H.K_comp * (C_r₀ / μ ^ (p + r₀)) *
          max R_x (H.K_tx * (b + ceiling n q (k + r₀ + 1) W.D)) ^ r₀) *
        (H.K_tg * ((b + ceiling n q (k + r₀ + 1) W.D) +
          H.K_ind * M_h * (b + ceiling n q (k + r₀ + 1) W.D) ^ (k + r₀ + 2))) ≤ _
    have hμp_pos : 0 < μ ^ p := pow_pos hμ0 p
    have hpart1 : max R_x (H.K_tx * (b + ceiling n q (k + r₀ + 1) W.D)) ^ r₀ ≤
        B_max ^ r₀ / μ ^ (r₀ * p) := by
      calc
        _ ≤ (B_max / μ ^ p) ^ r₀ := pow_le_pow_left₀ (le_max_of_le_left (zero_le_one.trans hRx)) hmax_le r₀
        _ = B_max ^ r₀ / (μ ^ p) ^ r₀ := div_pow _ _ _
        _ = B_max ^ r₀ / μ ^ (r₀ * p) := by rw [← pow_mul, mul_comm p r₀]
    have hpart2 : (b + ceiling n q (k + r₀ + 1) W.D) +
        H.K_ind * M_h * (b + ceiling n q (k + r₀ + 1) W.D) ^ (k + r₀ + 2) ≤
        (B_top + H.K_ind * M_h * B_top ^ (k + r₀ + 2)) / μ ^ ((k + r₀ + 2) * p) := by
      have h1 : b + ceiling n q (k + r₀ + 1) W.D ≤ B_top / μ ^ ((k + r₀ + 2) * p) := by
        refine hBdata_le.trans (div_le_div_of_nonneg_left (zero_le_one.trans hBtop1) (pow_pos hμ0 _) ?_)
        exact pow_le_pow_of_le_one hμ0.le hμ1 (Nat.le_mul_of_pos_left p (by omega))
      have h2 : (b + ceiling n q (k + r₀ + 1) W.D) ^ (k + r₀ + 2) ≤
          B_top ^ (k + r₀ + 2) / μ ^ ((k + r₀ + 2) * p) := by
        calc
          _ ≤ (B_top / μ ^ p) ^ (k + r₀ + 2) :=
              pow_le_pow_left₀ (by linarith [ceiling_nn n q (k + r₀ + 1) hD_pos]) hBdata_le _
          _ = B_top ^ (k + r₀ + 2) / (μ ^ p) ^ (k + r₀ + 2) := div_pow _ _ _
          _ = B_top ^ (k + r₀ + 2) / μ ^ ((k + r₀ + 2) * p) := by rw [← pow_mul, mul_comm p _]
      rw [add_div, mul_div_assoc]
      exact add_le_add h1 (mul_le_mul_of_nonneg_left h2 (mul_nonneg (zero_le_one.trans hH4) (zero_le_one.trans hMh)))
    have hcomb :
        2 ^ r₀ * (H.K_comp * (C_r₀ / μ ^ (p + r₀)) * (B_max ^ r₀ / μ ^ (r₀ * p))) *
          (H.K_tg * ((B_top + H.K_ind * M_h * B_top ^ (k + r₀ + 2)) / μ ^ ((k + r₀ + 2) * p))) =
        A_coef / μ ^ ((p + r₀) + r₀ * p + (k + r₀ + 2) * p) := by
      unfold A_coef
      rw [pow_add, pow_add]
      ring
    rw [← hcomb]
    have h0a : 0 ≤ b + ceiling n q (k + r₀ + 1) W.D := by
      linarith [ceiling_nn n q (k + r₀ + 1) hD_pos]
    have h0b : 0 ≤ max R_x (H.K_tx * (b + ceiling n q (k + r₀ + 1) W.D)) :=
      le_max_of_le_left (zero_le_one.trans hRx)
    have h0c : 0 ≤ H.K_comp * (C_r₀ / μ ^ (p + r₀)) := by
      have := zero_le_one.trans hH1; have := zero_le_one.trans hCr₀; positivity
    have h0d : 0 ≤ H.K_tg := zero_le_one.trans hH3
    gcongr
  -- Now bound `W.baseConst`
  let L_coef : ℝ := (Ksmooth n q (k + 1)).cost * C_op
  let C_base : ℝ :=
    ‖curvedTri n q‖ * 4 ^ k * (2 ^ k + 2) *
        (k.factorial * M_h * (b + 1) ^ k) * (b + 1) ^ 2 * A_coef +
      curvedRemConst n q k M_h (b + 1) 2 * L_coef ^ 2
  have hrem_mono : curvedRemConst n q k M_h (b + δ) (2 * δ) ≤ curvedRemConst n q k M_h (b + 1) 2 := by
    unfold curvedRemConst
    have hM0 : 0 ≤ M_h := zero_le_one.trans hMh
    have hb0 : 0 ≤ b + δ := by linarith
    have hb_le : b + δ ≤ b + 1 := by linarith
    have h2δ_le : 2 * δ ≤ 2 := by linarith
    have hmax_nn : 0 ≤ max (b + δ) (2 * δ) := le_max_of_le_left hb0
    have hmax_le : max (b + δ) (2 * δ) ≤ max (b + 1) 2 := max_le_max hb_le h2δ_le
    gcongr
  have hbase_le : W.baseConst ≤ C_base / μ ^ E₀ := by
    unfold CurvedSetup.baseConst
    dsimp only
    have hE1 : (p + r₀) + r₀ * p + (k + r₀ + 2) * p ≤ E₀ := le_max_left _ _
    have hE2 : 2 * p ≤ E₀ := (le_max_left _ _).trans (le_max_right _ _)
    have hA_E0 : CurvedMachine.highFactor n q k r₀ W.C_coeff W.M_h
        (W.B + ceiling n q (k + r₀ + 1) W.D) W.R_x ≤ A_coef / μ ^ E₀ :=
      hA_bound.trans (div_le_div_of_nonneg_left hAcoef_nn (pow_pos hμ0 _)
        (pow_le_pow_of_le_one hμ0.le hμ1 hE1))
    have hL_sq : ((Ksmooth n q (k + 1)).cost * W.D) ^ 2 ≤ L_coef ^ 2 / μ ^ E₀ := by
      have heq : ((Ksmooth n q (k + 1)).cost * (C_op / μ ^ p)) ^ 2 = L_coef ^ 2 / μ ^ (2 * p) := by
        unfold L_coef
        rw [← mul_div_assoc, div_pow, ← pow_mul, mul_comm p 2]
      change ((Ksmooth n q (k + 1)).cost * (C_op / μ ^ p)) ^ 2 ≤ _
      rw [heq]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hμ0 _)
        (pow_le_pow_of_le_one hμ0.le hμ1 hE2)
    have hrem0 : 0 ≤ curvedRemConst n q k M_h (b + δ) (2 * δ) :=
      curvedRemConst_nonneg n q k (zero_le_one.trans hMh) (by linarith) (by linarith)
    have hterm1 : ‖curvedTri n q‖ * 4 ^ k * (2 ^ k + 2) *
          (k.factorial * M_h * (b + δ) ^ k) * (b + δ) ^ 2 *
          CurvedMachine.highFactor n q k r₀ W.C_coeff W.M_h
            (W.B + ceiling n q (k + r₀ + 1) W.D) W.R_x ≤
        ‖curvedTri n q‖ * 4 ^ k * (2 ^ k + 2) *
          (k.factorial * M_h * (b + 1) ^ k) * (b + 1) ^ 2 * (A_coef / μ ^ E₀) := by
      have hM0 : 0 ≤ M_h := zero_le_one.trans hMh
      have hb0 : 0 ≤ b + δ := by linarith
      have hA_nn : 0 ≤ CurvedMachine.highFactor n q k r₀ W.C_coeff W.M_h
          (W.B + ceiling n q (k + r₀ + 1) W.D) W.R_x :=
        CurvedMachine.highFactor_nonneg n q k r₀ (zero_le_one.trans hCc_ge1) hM0
          (by linarith [ceiling_nn n q (k + r₀ + 1) hD_pos]) (zero_le_one.trans hRx)
      gcongr
    have hterm2 : curvedRemConst n q k M_h (b + δ) (2 * δ) *
          ((Ksmooth n q (k + 1)).cost * W.D) ^ 2 ≤
        curvedRemConst n q k M_h (b + 1) 2 * (L_coef ^ 2 / μ ^ E₀) :=
      mul_le_mul hrem_mono hL_sq (sq_nonneg _)
        (curvedRemConst_nonneg n q k (zero_le_one.trans hMh) (by linarith [hb1]) (by norm_num))
    calc
      _ ≤ ‖curvedTri n q‖ * 4 ^ k * (2 ^ k + 2) *
            (k.factorial * M_h * (b + 1) ^ k) * (b + 1) ^ 2 * (A_coef / μ ^ E₀) +
          curvedRemConst n q k M_h (b + 1) 2 * (L_coef ^ 2 / μ ^ E₀) :=
        add_le_add hterm1 hterm2
      _ = C_base / μ ^ E₀ := by unfold C_base; ring
  -- Now bound all 5 branches of `W.seedFreq` by `c_seed / (ρ * μ ^ E₀)`
  let c_seed : ℝ := max (max C_base (4 * L_b * (2 : ℝ) ^ sharpStart k m))
    (max (4 * L_b * ceiling n q m C_op) (max 64 ((2 : ℝ) ^ sharpStart k m)))
  have hcseed1 : 1 ≤ c_seed := by
    have h64 : (1 : ℝ) ≤ 64 := by norm_num
    exact h64.trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hρμ_le1 : ρ * μ ^ E₀ ≤ 1 := by
    calc
      ρ * μ ^ E₀ ≤ 1 * 1 := mul_le_mul hρ_le1 (pow_le_one₀ hμ0.le hμ1) (pow_nonneg hμ0.le _) zero_le_one
      _ = 1 := one_mul 1
  have hρμ_pos : 0 < ρ * μ ^ E₀ := mul_pos hρ_pos (pow_pos hμ0 _)
  have hseed_le : W.seedFreq ≤ c_seed / (ρ * μ ^ E₀) := by
    unfold CurvedSetup.seedFreq
    apply max_le
    · refine hbase_le.trans ?_
      have hCbase_nn : 0 ≤ C_base := by
        have hM0 : 0 ≤ M_h := zero_le_one.trans hMh
        have hb1' : 0 ≤ b + 1 := by linarith [hb1]
        have hrem1 := curvedRemConst_nonneg n q k hM0 hb1' (by norm_num : (0 : ℝ) ≤ 2)
        have h1 : 0 ≤ ‖curvedTri n q‖ * 4 ^ k * (2 ^ k + 2) *
            (k.factorial * M_h * (b + 1) ^ k) * (b + 1) ^ 2 * A_coef := by
          positivity
        have h2 : 0 ≤ curvedRemConst n q k M_h (b + 1) 2 * L_coef ^ 2 :=
          mul_nonneg hrem1 (sq_nonneg _)
        exact add_nonneg h1 h2
      calc
        C_base / μ ^ E₀ ≤ C_base / (ρ * μ ^ E₀) :=
          div_le_div_of_nonneg_left hCbase_nn hρμ_pos
            (mul_le_of_le_one_left (pow_pos hμ0 _).le hρ_le1)
        _ ≤ c_seed / (ρ * μ ^ E₀) :=
          div_le_div_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) hρμ_pos.le
    · apply max_le
      · have hE_ge1 : 1 ≤ E₀ := by
          have : 1 ≤ p + 1 := Nat.succ_le_succ (Nat.zero_le p)
          exact this.trans ((le_max_right _ _).trans (le_max_right _ _))
        calc
          (2 : ℝ) ^ sharpStart k m / δ
            ≤ (2 : ℝ) ^ sharpStart k m / (ρ * μ / (4 * L_b)) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hδ_ge
          _ = (4 * L_b * (2 : ℝ) ^ sharpStart k m) / (ρ * μ ^ 1) := by
              rw [pow_one]
              field_simp [ne_of_gt hμ0, ne_of_gt hρ_pos, show (4 : ℝ) * L_b ≠ 0 by linarith]
          _ ≤ (4 * L_b * (2 : ℝ) ^ sharpStart k m) / (ρ * μ ^ E₀) :=
              div_le_div_of_nonneg_left (by positivity) hρμ_pos
                (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hμ0.le hμ1 hE_ge1) hρ_pos.le)
          _ ≤ c_seed / (ρ * μ ^ E₀) :=
              div_le_div_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) hρμ_pos.le
      · apply max_le
        · have hEp1 : p + 1 ≤ E₀ := (le_max_right _ _).trans (le_max_right _ _)
          change ceiling n q m (C_op / μ ^ p) / δ ≤ _
          rw [hceil_scale]
          have hcn : 0 ≤ ceiling n q m C_op := ceiling_nn n q m (zero_le_one.trans hCop)
          calc
            (ceiling n q m C_op / μ ^ p) / δ
              ≤ (ceiling n q m C_op / μ ^ p) / (ρ * μ / (4 * L_b)) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hδ_ge
            _ = (4 * L_b * ceiling n q m C_op) / (ρ * μ ^ (p + 1)) := by
                rw [pow_succ]; field_simp [ne_of_gt hμ0, ne_of_gt hρ_pos, show (4 : ℝ) * L_b ≠ 0 by linarith]
            _ ≤ (4 * L_b * ceiling n q m C_op) / (ρ * μ ^ E₀) :=
                div_le_div_of_nonneg_left (by positivity) hρμ_pos
                  (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hμ0.le hμ1 hEp1) hρ_pos.le)
            _ ≤ c_seed / (ρ * μ ^ E₀) :=
                div_le_div_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hρμ_pos.le
        · apply max_le
          · calc
              (64 : ℝ) = 64 / 1 := (div_one _).symm
              _ ≤ 64 / (ρ * μ ^ E₀) := div_le_div_of_nonneg_left (by norm_num) hρμ_pos hρμ_le1
              _ ≤ c_seed / (ρ * μ ^ E₀) :=
                  div_le_div_of_nonneg_right
                    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hρμ_pos.le
          · calc
              (2 : ℝ) ^ sharpStart k m = (2 : ℝ) ^ sharpStart k m / 1 := (div_one _).symm
              _ ≤ (2 : ℝ) ^ sharpStart k m / (ρ * μ ^ E₀) :=
                  div_le_div_of_nonneg_left (by positivity) hρμ_pos hρμ_le1
              _ ≤ c_seed / (ρ * μ ^ E₀) :=
                  div_le_div_of_nonneg_right
                    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hρμ_pos.le
  -- Now run `sharp_compact_inversion W` and prove the explicit polynomial lower bound on `ε_rad`
  obtain ⟨ha_pos, Hinv⟩ := sharp_compact_inversion W
  let a : ℝ := 1 / W.seedFreq ^ sharpPower k m
  let ε_rad : ℝ := min 1 (min W.δ a)
  have hε_pos : 0 < ε_rad := by unfold ε_rad; positivity
  let M_c : ℝ := max (2 * L_b) c_seed
  have hMc1 : 1 ≤ M_c := hcseed1.trans (le_max_right _ _)
  have hMc_ge_c : c_seed ≤ M_c := le_max_right _ _
  have hMc_ge_2Lb : 2 * L_b ≤ M_c := le_max_left _ _
  have hMc_ge_4Lb : 4 * L_b ≤ M_c ^ 2 := by
    have h2 : (2 : ℝ) ≤ 2 * L_b := by linarith
    have h4 : 4 * L_b ≤ (2 * L_b) ^ 2 := by nlinarith
    exact h4.trans (pow_le_pow_left₀ (by linarith) hMc_ge_2Lb 2)
  have hd_ge2 : 2 ≤ sharpPower k m := by unfold sharpPower; omega
  have hpoly_le : (1 / M_c ^ sharpPower k m) * ρ ^ sharpPower k m *
      μ ^ (sharpPower k m * E₀) ≤ ε_rad := by
    have h_eq : (1 / M_c ^ sharpPower k m) * ρ ^ sharpPower k m * μ ^ (sharpPower k m * E₀) =
        (ρ * μ ^ E₀ / M_c) ^ sharpPower k m := by
      rw [div_pow, mul_pow, ← pow_mul, mul_comm E₀ (sharpPower k m)]
      ring
    rw [h_eq]
    have hbase_le1 : ρ * μ ^ E₀ / M_c ≤ 1 := by
      rw [div_le_one (zero_lt_one.trans_le hMc1)]
      exact hρμ_le1.trans hMc1
    have hbase_nn : 0 ≤ ρ * μ ^ E₀ / M_c := div_nonneg hρμ_pos.le (zero_le_one.trans hMc1)
    apply le_min
    · exact pow_le_one₀ hbase_nn hbase_le1
    · apply le_min
      · -- Bound `≤ W.δ = δ`
        have hE_ge1 : 1 ≤ E₀ := by
          have : 1 ≤ p + 1 := Nat.succ_le_succ (Nat.zero_le p)
          exact this.trans ((le_max_right _ _).trans (le_max_right _ _))
        have hpow2 : (ρ * μ ^ E₀ / M_c) ^ sharpPower k m ≤ (ρ * μ ^ E₀ / M_c) ^ 2 :=
          pow_le_pow_of_le_one hbase_nn hbase_le1 hd_ge2
        refine hpow2.trans ?_
        have hnum : (ρ * μ ^ E₀) ^ 2 ≤ ρ * μ := by
          calc
            (ρ * μ ^ E₀) ^ 2 = (ρ * ρ) * (μ ^ E₀ * μ ^ E₀) := by ring
            _ ≤ (ρ * 1) * (μ ^ 1 * 1) := by
              have hμE1 : μ ^ E₀ ≤ 1 := pow_le_one₀ hμ0.le hμ1
              have hμEμ : μ ^ E₀ ≤ μ ^ 1 := pow_le_pow_of_le_one hμ0.le hμ1 hE_ge1
              gcongr
            _ = ρ * μ := by ring
        calc
          (ρ * μ ^ E₀ / M_c) ^ 2 = (ρ * μ ^ E₀) ^ 2 / M_c ^ 2 := div_pow _ _ _
          _ ≤ (ρ * μ) / (4 * L_b) :=
              div_le_div₀ (by positivity) hnum (by linarith) hMc_ge_4Lb
          _ ≤ δ := hδ_ge
      · -- Bound `≤ a = 1 / W.seedFreq ^ sharpPower k m`
        have hseed_pos : 0 < W.seedFreq := by
          have h64 : (0 : ℝ) < 64 := by norm_num
          exact h64.trans_le ((le_max_left _ _).trans ((le_max_right _ _).trans
            ((le_max_right _ _).trans (le_max_right _ _))))
        have h1 : W.seedFreq ≤ M_c / (ρ * μ ^ E₀) :=
          hseed_le.trans (div_le_div_of_nonneg_right hMc_ge_c hρμ_pos.le)
        have h2 : W.seedFreq ^ sharpPower k m ≤ (M_c / (ρ * μ ^ E₀)) ^ sharpPower k m :=
          pow_le_pow_left₀ hseed_pos.le h1 _
        have h3 : 1 / (M_c / (ρ * μ ^ E₀)) ^ sharpPower k m ≤ 1 / W.seedFreq ^ sharpPower k m :=
          div_le_div_of_nonneg_left zero_le_one (pow_pos hseed_pos _) h2
        rw [div_pow, one_div_div] at h3
        simpa [a, div_pow] using h3
  refine ⟨W, hcseed1, hseed_le, hε_pos, hpoly_le, ?_⟩
  intro X e hX hx he hs ho hm'
  have hε1 : ε_rad ≤ 1 := min_le_left _ _
  have hεδ : ε_rad ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have hεa : ε_rad ≤ a := (min_le_right _ _).trans (min_le_right _ _)
  have hg (x : R n) : Reg e x := Reg.of_global he
  have hX_mem (x : R n) (hxL : x ∈ L) : (x, jet k X x) ∈ P.carrier := by
    apply hP_contain x hxL
    rw [← jet_sub (hX x hxL).atPt (hY x hxL).atPt]
    exact (control_iff.mp ((hx x hxL).mono (l := k)
      (by unfold sharpLoss sharpOrder; omega) hεδ)).trans (by linarith)
  have hi : CurvedInput W X (Curved.induced h X + e) := by
    refine ⟨fun x hz => hX x (hw hz),
      fun x hz => (reg_induced (S.metric_reg (S.val_in_target (P.inside (hX_mem x (hw hz)))))
        (hX x (hw hz))).add (hg x),
      ?_, fun x hz => by rw [Pi.add_apply, ho x hz, add_zero], ?_, ?_⟩
    · intro x hz
      have hcont : ContinuousAt (fun y => (y, jet k X y)) x :=
        continuousAt_id.prodMk (jet_smooth (hX x (hw hz)).atPt k).continuousAt
      filter_upwards [hcont (S.isOpen.mem_nhds (P.inside (hX_mem x (hw hz))))] with y hy
      intro i l
      simp only [Pi.add_apply, induced_symm (S.metricSymm _ (S.val_in_target hy)) i l, hs y i l]
    · intro x hz
      have hy := hw hz
      have hX_ctrl : Control (sharpLoss k m) X x (B_Y + 1) := by
        have hadd := (hY_ctrl x hy).add ((hx x hy).mono le_rfl hε1)
          (hY x hy).atPt ((hX x hy).sub (hY x hy)).atPt
        simpa [add_sub_cancel] using hadd
      have hX_ord : Control (sharpOrder k m) X x b :=
        hX_ctrl.mono (Nat.le_succ _) (le_max_left _ _)
      have hX_tmem : X x ∈ P.targetSet := ⟨_, hX_mem x hy, by dsimp only; exact value_jet X x k⟩
      have hMh_ord : Control (sharpOrder k m) h (X x) M_h := by
        have h' := (hP_mem _ (hX_mem x hy)).2.2.2.mono (l := sharpOrder k m)
          ((le_max_left _ _).trans (le_max_right _ _)) le_rfl
        simpa [value_jet] using h'
      have hind_ctrl := control_induced (k := sharpOrder k m)
        (S.metric_reg (P.targetInside hX_tmem)) (hX x hy)
        (by linarith) hMh_ord hX_ctrl
      have hg_ctrl : Control (sharpOrder k m) (Curved.induced h X + e) x b :=
        (hind_ctrl.add ((hm' x).mono (Nat.le_succ _) hε1)
          (reg_induced (S.metric_reg (P.targetInside hX_tmem)) (hX x hy)).atPt (hg x).atPt).mono
          le_rfl (le_max_right _ _)
      exact ⟨hX_ord, hg_ctrl⟩
    · intro x hz v hv hc
      have hy := hw hz
      apply hP_contain x hy
      rw [jet_add (hX x hy).atPt hv, add_sub_right_comm, ← jet_sub (hX x hy).atPt (hY x hy).atPt]
      refine (norm_add_le _ _).trans ?_
      have a1 : ‖jet k (X - Y) x‖ ≤ δ :=
        control_iff.mp ((hx x hy).mono (l := k) (by unfold sharpLoss sharpOrder; omega) hεδ)
      have a2 : ‖jet k v x‖ ≤ W.δ :=
        control_iff.mp (hc.mono (l := k) (by omega) le_rfl)
      exact (add_le_add a1 a2).trans (by linarith)
  have he' : Small k (Curved.induced h X + e - Curved.induced h X) a := by
    rw [add_sub_cancel_left]
    exact hm'.mono (by unfold sharpLoss sharpOrder; omega) hεa
  obtain ⟨u, hu, ho', h₀, h₁⟩ := Hinv hi he'
  exact ⟨u, hu, fun x hx => ho' x (fun ht => hx (hw ht)), h₀.mono le_rfl hδ_r, h₁⟩

/-- End-to-end quantitative inversion for any compiled universal inverse plan `(A, b)`
near a singular configuration `b(j^k Y) → 0`: given `DenomMargin b k L Y μ`, produces
explicit universal constants `(C_op, c_ε)` independent of `(μ, r, d_KL)` such that
the inverse operator norm is `≤ C_op / μ ^ systemPole A b`, linearized correction cost
is `≤ (C_op / μ ^ systemPole A b) * ‖jet k g x‖`, and the attainable metric-neighborhood
radius satisfies `ε(μ) ≥ c_ε * (min 1 (min r (d_KL / 2))) ^ sharpPower k m * μ ^ (sharpPower k m * E₀)`. -/
theorem quantitative_plan_inversion
    {A : Universal.Plan.System n q} {b : Universal.RingX n q}
    (hA : Universal.Plan.Inverts A b)
    (hm : Universal.Expr.budget A b + 1 ≤ m)
    {B_Y R_x : ℝ} (hBY : 1 ≤ B_Y) (hRx : 1 ≤ R_x) :
    let k := Universal.Expr.budget A b
    let p := systemPole A b
    let E₀ := marginExponent k m p
    ∃ (C_op c_ε : ℝ), 1 ≤ C_op ∧ 0 < c_ε ∧
      ∀ {K L : Set (R n)} {Y : R n → R q} {d_KL μ r : ℝ},
        IsCompact K → IsCompact L → K ⊆ interior L →
        0 < d_KL → cthickening d_KL K ⊆ L →
        (∀ x ∈ L, ‖x‖ ≤ R_x) →
        (∀ x ∈ L, Reg Y x) →
        (∀ x ∈ L, Control (sharpLoss k m) Y x B_Y) →
        DenomMargin b k L Y μ → μ ≤ 1 → 0 < r →
        -- (1) Explicit inverse operator norm bound
        (∀ x ∈ L, ‖recipe A b k (x, jet k Y x)‖ ≤ C_op / μ ^ p) ∧
        -- (2) Explicit linearized correction cost bound
        (∀ (g : R n → Mat n), ∀ x ∈ L,
          ‖displacement A b k Y g x‖ ≤ (C_op / μ ^ p) * ‖jet k g x‖) ∧
        -- (3) Explicit attainable metric-neighborhood radius and nonlinear correction cost
        let ε_min : ℝ :=
          c_ε * (min 1 (min r (d_KL / 2))) ^ sharpPower k m * μ ^ (sharpPower k m * E₀)
        ∀ {X : R n → R q} {e : R n → Mat n},
          (∀ x ∈ L, Reg X x) → (∀ x ∈ L, Control (sharpLoss k m) (X - Y) x ε_min) →
          ContDiff ℝ ∞ e → (∀ x i l, e x i l = e x l i) → Off K e →
          Small (sharpLoss k m) e ε_min →
          ∃ u : R n → R q, ContDiff ℝ ∞ u ∧ Off L u ∧ Small m u r ∧
            phi (X + u) = phi X + e := by
  let k := Universal.Expr.budget A b
  let p := systemPole A b
  let r₀ := k + 1 + sharpStart k m
  let E₀ := marginExponent k m p
  let S := ofFlatMachine (Nash.fromPlan hA)
  obtain ⟨L_b, hLb1, hSafe⟩ := safe_jet_radius b k (zero_le_one.trans hBY)
  obtain ⟨C_op_raw, hCop1, hOp⟩ := recipe_opNorm_bound A b k (by linarith : 0 ≤ B_Y + 1)
  obtain ⟨C_r₀_raw, hCr₀1, hPole⟩ := recipe_pole_bound A b k r₀ (by linarith : 0 ≤ B_Y + 1)
  -- Rescale by `2 ^ p` and `2 ^ (p + r₀)` to account for `μ / 2` on the safe ball
  let C_op : ℝ := C_op_raw * 2 ^ p
  let C_r₀ : ℝ := C_r₀_raw * 2 ^ (p + r₀)
  have hCop_ge1 : 1 ≤ C_op := one_le_mul_of_one_le_of_one_le hCop1 (one_le_pow₀ (by norm_num))
  have hCr₀_ge1 : 1 ≤ C_r₀ := one_le_mul_of_one_le_of_one_le hCr₀1 (one_le_pow₀ (by norm_num))
  -- Build a fixed uniform constant `c_seed_u` matching `quantitative_curved_inversion`'s `c_seed`
  have hMh_eucl (N_ord : ℕ) (y : R q) : Control N_ord (euclMetric q) y (max 1 ‖euclMetric q 0‖) := by
    intro i _
    cases i with
    | zero =>
      rw [norm_iteratedFDeriv_zero]
      exact le_max_right 1 _
    | succ i =>
      have hz : iteratedFDeriv ℝ (i + 1) (euclMetric q) y = 0 :=
        congrFun (iteratedFDeriv_const_of_ne (𝕜 := ℝ) (Nat.succ_ne_zero i) (euclMetric q 0)) y
      rw [hz, norm_zero]
      exact zero_le_one.trans (le_max_left 1 _)
  let M_h : ℝ := max 1 ‖euclMetric q 0‖
  have hMh1 : 1 ≤ M_h := le_max_left _ _
  let c_seed_u : ℝ := marginSeedConst n q k m L_b C_op C_r₀ M_h B_Y R_x
  let M_c : ℝ := max (2 * L_b) c_seed_u
  have hMc_pos : 0 < M_c := by
    have : (0 : ℝ) < 2 * L_b := by linarith
    exact this.trans_le (le_max_left _ _)
  let c_ε : ℝ := 1 / M_c ^ sharpPower k m
  refine ⟨C_op, c_ε, hCop_ge1, one_div_pos.mpr (pow_pos hMc_pos _), ?_⟩
  intro K L Y d_KL μ r hK hL hKL hd_pos hd_sub hL_norm hY hY_ctrl hμ hμ1 hr
  have hμ0 : 0 < μ := hμ.1
  have hY_jet_le (x : R n) (hx : x ∈ L) : ‖jet k Y x‖ ≤ B_Y :=
    control_iff.mp ((hY_ctrl x hx).mono (by unfold sharpLoss sharpOrder; omega) le_rfl)
  -- (1) Operator norm bound at Y
  have h1 : ∀ x ∈ L, ‖recipe A b k (x, jet k Y x)‖ ≤ C_op / μ ^ p := by
    intro x hx
    have hraw := hOp (x, jet k Y x) (by linarith [hY_jet_le x hx]) μ hμ0 hμ1 (hμ.2 x hx)
    refine hraw.trans ?_
    have h2p : (1 : ℝ) ≤ 2 ^ p := one_le_pow₀ (by norm_num)
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (zero_le_one.trans hCop1) h2p)
      (pow_pos hμ0 _).le
  -- (2) Linearized correction cost
  have h2 : ∀ (g : R n → Mat n), ∀ x ∈ L,
      ‖displacement A b k Y g x‖ ≤ (C_op / μ ^ p) * ‖jet k g x‖ := by
    intro g x hx
    exact ((recipe A b k (x, jet k Y x)).le_opNorm (jet k g x)).trans
      (mul_le_mul_of_nonneg_right (h1 x hx) (norm_nonneg _))
  -- (3) Safe jet region hypotheses for `quantitative_curved_inversion`
  have hη_in : ∀ x ∈ L, ∀ z : Tower n k (R q),
      ‖z - jet k Y x‖ ≤ min 1 (μ / (2 * L_b)) →
      (x, z) ∈ S.domain ∧
      ‖S.coeff (x, z)‖ ≤ C_op / μ ^ p ∧
      Control r₀ S.coeff (x, z) (C_r₀ / μ ^ (p + r₀)) ∧
      Control (max (k + 2) (max (sharpOrder k m) (2 * k + 1 + sharpStart k m))) (euclMetric q)
        (value n k (R q) z) M_h := by
    intro x hx z hzw
    obtain ⟨hz_norm, hμ2⟩ := hSafe (hY_jet_le x hx) hμ0 (hμ.2 x hx) hzw
    have hμ2_pos : 0 < μ / 2 := half_pos hμ0
    have hμ2_le1 : μ / 2 ≤ 1 := by linarith
    have hdom : denom b k z ≠ 0 := fun h0 => by rw [h0, abs_zero] at hμ2; linarith
    have hS_coeff_eq : S.coeff = recipe A b k := by
      funext w; rfl
    refine ⟨⟨trivial, hdom⟩, ?_, ?_, hMh_eucl _ _⟩
    · rw [hS_coeff_eq]
      have hop := hOp (x, z) hz_norm (μ / 2) hμ2_pos hμ2_le1 hμ2
      have heq : C_op_raw / (μ / 2) ^ p = C_op / μ ^ p := by
        unfold C_op
        rw [div_pow, div_div_eq_mul_div]
      rwa [heq] at hop
    · rw [hS_coeff_eq]
      have hpole := (hPole (x, z) hz_norm (μ / 2) hμ2_pos hμ2_le1 hμ2).to_control hμ2_pos hμ2_le1
      have heq : C_r₀_raw / (μ / 2) ^ (p + r₀) = C_r₀ / μ ^ (p + r₀) := by
        unfold C_r₀
        rw [div_pow, div_div_eq_mul_div]
      rwa [heq] at hpole
  obtain ⟨W, _, _, _, hpoly_le, Hnl⟩ :=
    quantitative_curved_inversion S hm hK hL hKL hY hd_pos hd_sub hLb1 hCop_ge1 hCr₀_ge1
      hMh1 hBY hRx hL_norm hY_ctrl hμ0 hμ1 hη_in hr
  refine ⟨h1, h2, ?_⟩
  dsimp only
  intro X e hX hx he hs ho hm'
  obtain ⟨u, hu, ho', hsmall, heq⟩ := Hnl hX
    (fun x hxL => (hx x hxL).mono le_rfl hpoly_le) he hs ho (hm'.mono le_rfl hpoly_le)
  have hind_eq (Z : R n → R q) : Curved.induced (euclMetric q) Z = phi Z := by
    funext x i l
    simp [Curved.induced, Curved.contract, euclMetric, phi, pair, gram, gramLinear]
  rw [hind_eq, hind_eq] at heq
  exact ⟨u, hu, ho', hsmall, heq⟩

end Gromov.CurvedNonlinear
end
