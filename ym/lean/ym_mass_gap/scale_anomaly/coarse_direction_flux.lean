module

public import ym_mass_gap.scale_anomaly.rung1_rung2_bare_wilson_rg_step

/-!
# Flux bounds with all coarse links moving together, and one-link bounds without a gap

`rung1_rung2_bare_wilson_rg_step.lean` proves the flux inequality for one coarse link and one axis,
and its one- and two-link estimates assume a Poincaré inequality. This file supplies

* `cond_flux_bound`: the inequality for an arbitrary direction field `ξ` on all coarse links,
* `cond_flux_bound_exact`: no Poincaré inequality is needed when the flux has zero residual,
* `cond_full_gradient_bound`: a flux family with bounds uniform in `ξ` controls the whole
  coarse gradient with the same constant, with no factor counting coarse links,
* `one_link_no_gap`, `two_link_no_gap`: the one-link bound for every `κ`, and the straight two-link
  bound for every observable of both links, with no gap hypothesis,
* `drop_beats_af`: that drop exceeds the one-loop asymptotic-freedom requirement for `κ ≥ 1`,
* `two_link_u1`: on two `U(1)` links no `-c/κ` drop is possible,
* `tot_smooth`: the smoothness hypothesis on the action holds for straight two-link blocking.

**Not proved here.** No flux on the coupled four-dimensional lattice is constructed, and no
conditional Poincaré inequality is proved for it. `cond_flux_bound` and `cond_full_gradient_bound`
take both as hypotheses.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false

open scoped BigOperators
open Set Filter Topology Real Finset MeasureTheory
open YMMassGap

namespace YMMassGap.ScaleAnomaly.CoarseFlux

/-! ## Positive expectations -/

lemma cmul {X : Type*} [TopologicalSpace X] {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => f x * g x := hf.mul hg

lemma cadd {X : Type*} [TopologicalSpace X] {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => f x + g x := hf.add hg

lemma csmul {X : Type*} [TopologicalSpace X] (c : ℝ) {g : X → ℝ} (hg : Continuous g) :
    Continuous fun x => c * g x := continuous_const.mul hg

lemma cneg {X : Type*} [TopologicalSpace X] {g : X → ℝ} (hg : Continuous g) :
    Continuous fun x => -g x := hg.neg

lemma csq {X : Type*} [TopologicalSpace X] {g : X → ℝ} (hg : Continuous g) :
    Continuous fun x => g x ^ 2 := hg.pow 2

lemma csub {X : Type*} [TopologicalSpace X] {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => f x - g x := hf.sub hg

/-- What the flux argument uses about an expectation. -/
structure PosExp (X : Type*) [TopologicalSpace X] where
  E : (X → ℝ) → ℝ
  add : ∀ {F G : X → ℝ}, Continuous F → Continuous G → E (fun x => F x + G x) = E F + E G
  smul : ∀ (c : ℝ) (F : X → ℝ), E (fun x => c * F x) = c * E F
  nonneg : ∀ {F : X → ℝ}, (∀ x, 0 ≤ F x) → 0 ≤ E F

namespace PosExp

variable {X : Type*} [TopologicalSpace X] (P : PosExp X)

lemma sub {F G : X → ℝ} (hF : Continuous F) (hG : Continuous G) :
    P.E (fun x => F x - G x) = P.E F - P.E G := by
  have h := P.add hF (csmul (-1) hG)
  rw [P.smul] at h
  have e : (fun x => F x - G x) = fun x => F x + -1 * G x := funext fun _ => by ring
  rw [e, h]; ring

lemma sum {ι : Type*} (s : Finset ι) {F : ι → X → ℝ} (hF : ∀ i, Continuous (F i)) :
    P.E (fun x => ∑ i ∈ s, F i x) = ∑ i ∈ s, P.E (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using P.smul 0 (fun _ => 0)
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [P.add (hF i) (continuous_finsetSum _ fun j _ => hF j), ih]

/-- Cauchy–Schwarz for finite families. -/
theorem cs {ι : Type*} [Fintype ι] {A B : ι → X → ℝ}
    (hA : ∀ i, Continuous (A i)) (hB : ∀ i, Continuous (B i)) :
    P.E (fun x => ∑ i, A i x * B i x) ^ 2 ≤
      P.E (fun x => ∑ i, A i x ^ 2) * P.E (fun x => ∑ i, B i x ^ 2) := by
  have hq : ∀ t : ℝ, 0 ≤ P.E (fun x => ∑ i, A i x ^ 2) * (t * t) +
      2 * P.E (fun x => ∑ i, A i x * B i x) * t + P.E (fun x => ∑ i, B i x ^ 2) := by
    intro t
    have h := P.nonneg (F := fun x => ∑ i, (t * A i x + B i x) ^ 2)
      fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have e : (fun x => ∑ i, (t * A i x + B i x) ^ 2) = fun x =>
        t * t * (∑ i, A i x ^ 2) + (2 * t * (∑ i, A i x * B i x) + ∑ i, B i x ^ 2) := by
      funext x
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have c1 : Continuous fun x => ∑ i, A i x ^ 2 := continuous_finsetSum _ fun i _ => (hA i).pow 2
    have c2 : Continuous fun x => ∑ i, A i x * B i x :=
      continuous_finsetSum _ fun i _ => (hA i).mul (hB i)
    have c3 : Continuous fun x => ∑ i, B i x ^ 2 := continuous_finsetSum _ fun i _ => (hB i).pow 2
    rw [e, P.add (csmul _ c1) (cadd (csmul _ c2) c3), P.add (csmul _ c2) c3, P.smul, P.smul] at h
    linarith
  have := discrim_le_zero hq
  unfold discrim at this
  nlinarith

lemma cs_one {A B : X → ℝ} (hA : Continuous A) (hB : Continuous B) :
    P.E (fun x => A x * B x) ^ 2 ≤ P.E (fun x => A x ^ 2) * P.E (fun x => B x ^ 2) := by
  simpa using P.cs (ι := Unit) (A := fun _ => A) (B := fun _ => B) (fun _ => hA) fun _ => hB

/-- The flux inequality. `f` is centred, `D` its Dirichlet form, `r` the residual. -/
theorem flux {ι : Type*} [Fintype ι] {f g r : X → ℝ} {Xf W : ι → X → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (cf : Continuous f) (cr : Continuous r)
    (cX : ∀ i, Continuous (Xf i)) (cW : ∀ i, Continuous (W i))
    (split : P.E (fun x => f x * g x) =
      P.E (fun x => ∑ i, Xf i x * W i x) + P.E (fun x => f x * r x))
    (gap : P.E (fun x => f x ^ 2) ≤ (1 / γ) * P.E (fun x => ∑ i, Xf i x ^ 2)) :
    P.E (fun x => f x * g x) ^ 2 ≤
      (√(P.E fun x => ∑ i, W i x ^ 2) + √(P.E (fun x => r x ^ 2) / γ)) ^ 2 *
        P.E (fun x => ∑ i, Xf i x ^ 2) := by
  set D := P.E (fun x => ∑ i, Xf i x ^ 2)
  set w := P.E fun x => ∑ i, W i x ^ 2
  set e := P.E (fun x => r x ^ 2)
  have hD : 0 ≤ D := P.nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hw : 0 ≤ w := P.nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have he : 0 ≤ e := P.nonneg fun _ => sq_nonneg _
  have h1 : |P.E (fun x => ∑ i, Xf i x * W i x)| ≤ √w * √D := by
    rw [← Real.sqrt_mul hw]
    exact Real.abs_le_sqrt ((P.cs cX cW).trans_eq (mul_comm _ _))
  have h2 : |P.E (fun x => f x * r x)| ≤ √(e / γ) * √D := by
    rw [← Real.sqrt_mul (div_nonneg he hγ.le)]
    refine Real.abs_le_sqrt ((P.cs_one cf cr).trans ?_)
    calc _ ≤ (1 / γ) * D * e := mul_le_mul_of_nonneg_right gap he
      _ = e / γ * D := by ring
  rw [split]
  have h := (abs_add_le _ _).trans (add_le_add h1 h2)
  rw [← add_mul] at h
  calc _ = |P.E (fun x => ∑ i, Xf i x * W i x) + P.E (fun x => f x * r x)| ^ 2 := (sq_abs _).symm
    _ ≤ ((√w + √(e / γ)) * √D) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
    _ = _ := by rw [mul_pow, Real.sq_sqrt hD]

/-- The expectation of a positive continuous weight. -/
def ofWeight [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (ρ : X → ℝ) (hρ : Continuous ρ) (pos : ∀ x, 0 ≤ ρ x) (Z : ℝ) (hZ : 0 ≤ Z) :
    PosExp X where
  E F := Z⁻¹ * ∫ x, F x * ρ x ∂μ
  add {F G} hF hG := by
    have i : ∀ {H : X → ℝ}, Continuous H → Integrable (fun x => H x * ρ x) μ := fun h =>
      (h.mul hρ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    simp_rw [add_mul]
    rw [integral_add (i hF) (i hG), mul_add]
  smul c F := by simp_rw [mul_assoc c]; rw [integral_const_mul]; ring
  nonneg h := mul_nonneg (inv_nonneg.mpr hZ) (integral_nonneg fun x => mul_nonneg (h x) (pos x))

end PosExp

/-! ## One link: a flux with zero residual -/

section OneLink

lemma continuous_su2Im (a : Fin 3) : Continuous fun u : SU2 => su2Im u a := by
  fin_cases a <;> exact continuous_su2_coord _

lemma abs_su2Im_le (u : SU2) (a : Fin 3) : |su2Im u a| ≤ 1 := by
  fin_cases a <;> exact SU2.abs_coord_le_one _ _

/-- Half the sum of the left and right translation fields along `a`, in the left-invariant frame. -/
def symFlux (a b : Fin 3) (u : SU2) : ℝ :=
  (if a = b then u.1 0 * u.1 0 else 0) + su2Im u a * su2Im u b -
    u.1 0 * ∑ c, su2Eps a b c * su2Im u c

/-- Its derivative along `b`. -/
def symFluxD (a b : Fin 3) (u : SU2) : ℝ :=
  (if a = b then su2CoordLeftDeriv b 0 u * u.1 0 + u.1 0 * su2CoordLeftDeriv b 0 u else 0) +
    (su2CoordLeftDeriv b a.succ u * su2Im u b + su2Im u a * su2CoordLeftDeriv b b.succ u) -
    (su2CoordLeftDeriv b 0 u * ∑ c, su2Eps a b c * su2Im u c +
      u.1 0 * ∑ c, su2Eps a b c * su2CoordLeftDeriv b c.succ u)

lemma im_eq (u : SU2) (a : Fin 3) : su2Im u a = u.1 a.succ := by fin_cases a <;> rfl

lemma symFlux_deriv (a b : Fin 3) : HasSU2LeftDeriv b (symFlux a b) (symFluxD a b) := by
  have c0 := hasSU2LeftDeriv_coord b 0
  have cs : ∀ c : Fin 3, HasSU2LeftDeriv b (fun u => su2Im u c) (su2CoordLeftDeriv b c.succ) := by
    intro c; simp_rw [im_eq]; exact hasSU2LeftDeriv_coord b c.succ
  refine ⟨?_, ?_, fun u t => ?_⟩
  · unfold symFlux
    refine Continuous.sub (Continuous.add ?_ ((cs a).1.mul (cs b).1)) (c0.1.mul
      (continuous_finsetSum _ fun c _ => continuous_const.mul (cs c).1))
    split_ifs
    exacts [c0.1.mul c0.1, continuous_const]
  · unfold symFluxD
    refine Continuous.sub (Continuous.add ?_
      (((cs a).2.1.mul (cs b).1).add ((cs a).1.mul (cs b).2.1)))
      ((c0.2.1.mul (continuous_finsetSum _ fun c _ => continuous_const.mul (cs c).1)).add
        (c0.1.mul (continuous_finsetSum _ fun c _ => continuous_const.mul (cs c).2.1)))
    split_ifs
    exacts [(c0.2.1.mul c0.1).add (c0.1.mul c0.2.1), continuous_const]
  · unfold symFlux symFluxD
    refine HasDerivAt.sub (HasDerivAt.add ?_ (((cs a).2.2 u t).mul ((cs b).2.2 u t)))
      ((c0.2.2 u t).mul (HasDerivAt.fun_sum fun c _ => ((cs c).2.2 u t).const_mul _))
    split_ifs
    exacts [(c0.2.2 u t).mul (c0.2.2 u t), hasDerivAt_const _ _]

lemma symFlux_div (a : Fin 3) (u : SU2) : ∑ b, symFluxD a b u = 0 := by
  fin_cases a <;> simp [symFluxD, Fin.sum_univ_three, su2Eps, su2CoordLeftDeriv, su2Im] <;> ring

lemma symFlux_dot (a : Fin 3) (u : SU2) : ∑ b, su2Im u b * symFlux a b u = su2Im u a := by
  have h := u.2
  fin_cases a <;> simp [symFlux, Fin.sum_univ_three, su2Eps, su2Im]
  · linear_combination u.1 1 * h
  · linear_combination u.1 2 * h
  · linear_combination u.1 3 * h

lemma symFlux_sq (a : Fin 3) (u : SU2) :
    ∑ b, symFlux a b u ^ 2 = u.1 0 ^ 2 + su2Im u a ^ 2 := by
  have h := u.2
  fin_cases a <;> simp [symFlux, Fin.sum_univ_three, su2Eps, su2Im]
  · linear_combination (u.1 0 ^ 2 + u.1 1 ^ 2) * h
  · linear_combination (u.1 0 ^ 2 + u.1 2 ^ 2) * h
  · linear_combination (u.1 0 ^ 2 + u.1 3 ^ 2) * h

/-- Integration by parts against the flux leaves no residual. -/
theorem symFlux_ibp (κ : ℝ) (a : Fin 3) {F : SU2 → ℝ} {XF : Fin 3 → SU2 → ℝ}
    (hF : ∀ b, HasSU2LeftDeriv b F (XF b)) :
    ∫ u, F u * (κ * su2Im u a) * Real.exp (κ * SU2.normTrace u) ∂su2Haar =
      ∫ u, (∑ b, XF b u * symFlux a b u) * Real.exp (κ * SU2.normTrace u) ∂su2Haar := by
  have hS : ∀ b, HasSU2LeftDeriv b (fun u : SU2 => -(κ * SU2.normTrace u))
      (fun u => κ * su2Im u b) := by
    intro b
    have h := hasSU2LeftDeriv_coord b 0
    have e : ∀ u, su2CoordLeftDeriv b 0 u = -su2Im u b := by
      intro u; fin_cases b <;> rfl
    refine ⟨(continuous_const.mul SU2.continuous_normTrace).neg,
      continuous_const.mul (continuous_su2Im b), fun u t => ?_⟩
    exact ((h.2.2 u t).const_mul κ).neg.congr_deriv (by rw [e]; ring)
  have ibp := fun b => su2Haar_ibp_boltzmann b (hF b) (symFlux_deriv a b) (hS b)
  simp only [neg_neg] at ibp
  have cE : Continuous fun u : SU2 => Real.exp (κ * SU2.normTrace u) :=
    Real.continuous_exp.comp (continuous_const.mul SU2.continuous_normTrace)
  have int : ∀ {H : SU2 → ℝ}, Continuous H → Integrable H su2Haar := fun h =>
    h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum _ fun b _ => int (cmul (cmul (hF b).2.1 (symFlux_deriv a b).1) cE)]
  simp_rw [ibp]
  rw [← integral_finsetSum _ fun b _ => int (cmul (cmul (hF b).1
    (cadd (cneg (symFlux_deriv a b).2.1) (cmul (hS b).2.1 (symFlux_deriv a b).1))) cE)]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  dsimp only
  rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    symFlux_div]
  simp_rw [mul_assoc κ]
  rw [← Finset.mul_sum, symFlux_dot]; ring

/-- The von Mises expectation as a `PosExp`. -/
def vm (κ : ℝ) : PosExp SU2 :=
  .ofWeight su2Haar (fun u => Real.exp (κ * SU2.normTrace u))
    (Real.continuous_exp.comp (continuous_const.mul SU2.continuous_normTrace))
    (fun _ => (Real.exp_pos _).le) (su2VMNorm κ) (su2VMNorm_pos κ).le

lemma vm_E (κ : ℝ) (F : SU2 → ℝ) : (vm κ).E F = su2VMExpect κ F := rfl

lemma vm_sq (κ : ℝ) (b : Fin 3) :
    κ * su2VMExpect κ (fun u => su2Im u b ^ 2) = su2VMExpect κ (fun u => u.1 0) := by
  have cs : HasSU2LeftDeriv b (fun u => su2Im u b) (fun u => u.1 0) := by
    simp_rw [im_eq]
    have h := hasSU2LeftDeriv_coord b b.succ
    have e : su2CoordLeftDeriv b b.succ = fun u => u.1 0 := by fin_cases b <;> rfl
    rwa [e] at h
  have h := symFlux_ibp κ b (F := fun u => su2Im u b) (XF := fun c => su2CoordLeftDeriv c b.succ)
    fun c => by simp_rw [im_eq]; exact hasSU2LeftDeriv_coord c b.succ
  have e : ∀ u : SU2, ∑ c, su2CoordLeftDeriv c b.succ u * symFlux b c u = u.1 0 := by
    intro u
    have hu := u.2
    fin_cases b <;> simp [symFlux, Fin.sum_univ_three, su2Eps, su2CoordLeftDeriv, su2Im]
    · linear_combination u.1 0 * hu
    · linear_combination u.1 0 * hu
    · linear_combination u.1 0 * hu
  simp_rw [e] at h
  rw [← su2VMExpect_const_mul]
  unfold su2VMExpect
  rw [← h]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun u => by dsimp only; ring)

lemma vm_mean (κ : ℝ) : su2VMExpect κ (fun u => u.1 0) = NonabelianRigidity.su2MeanCos κ := by
  have cE : Continuous fun x : ℝ => Real.exp (κ * x) := by fun_prop
  have h1 := integral_su2Haar_normTrace_eq (cmul continuous_id cE)
  have h0 := integral_su2Haar_normTrace_eq cE
  have e1 : ∫ u : SU2, u.1 0 * Real.exp (κ * SU2.normTrace u) ∂su2Haar =
      (2 / Real.pi) * NonabelianRigidity.su2M1 κ := by
    refine Eq.trans h1 (congrArg _ ?_)
    unfold NonabelianRigidity.su2M1
    exact intervalIntegral.integral_congr fun x _ => by dsimp only [id]; ring
  have e0 : su2VMNorm κ = (2 / Real.pi) * NonabelianRigidity.su2Z1 κ := h0
  unfold su2VMExpect NonabelianRigidity.su2MeanCos
  rw [e1, e0]
  have := (NonabelianRigidity.su2Z1_pos κ).ne'
  have := Real.pi_ne_zero
  field_simp

/-- Energy of the symmetric flux: `1 - 2 / (2 + √(4 + κ²))` or less. -/
theorem symFlux_energy {κ : ℝ} (hκ : 0 < κ) (a : Fin 3) :
    su2VMExpect κ (fun u => u.1 0 ^ 2 + su2Im u a ^ 2) ≤ 1 - 2 / (2 + √(4 + κ ^ 2)) := by
  have c0 : Continuous fun u : SU2 => u.1 0 := continuous_su2_coord 0
  have ci := fun b => csq (continuous_su2Im b)
  have one : su2VMExpect κ (fun u => u.1 0 ^ 2 + su2Im u a ^ 2) +
      2 * (NonabelianRigidity.su2MeanCos κ / κ) = 1 := by
    have hb : ∀ b, su2VMExpect κ (fun u => su2Im u b ^ 2) = NonabelianRigidity.su2MeanCos κ / κ := by
      intro b; rw [eq_div_iff hκ.ne', mul_comm, vm_sq, vm_mean]
    have s := su2VMExpect_const κ 1
    have e : (fun _ : SU2 => (1 : ℝ)) = fun u => u.1 0 ^ 2 + ∑ b, su2Im u b ^ 2 := by
      funext u; rw [Fin.sum_univ_three]; have := u.2
      show (1 : ℝ) = u.1 0 ^ 2 + (u.1 1 ^ 2 + u.1 2 ^ 2 + u.1 3 ^ 2); linarith
    rw [e, su2VMExpect_add κ (csq c0) (continuous_finsetSum _ fun b _ => ci b)] at s
    have hs := (vm κ).sum Finset.univ ci
    simp only [vm_E, hb, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    rw [hs] at s
    rw [su2VMExpect_add κ (csq c0) (ci a), hb]
    push_cast at s; linarith
  have lo := (NonabelianRigidity.su2MeanCos_enclosure hκ).1
  have : 1 / (2 + √(4 + κ ^ 2)) ≤ NonabelianRigidity.su2MeanCos κ / κ := by
    rw [le_div_iff₀ hκ]; calc _ = κ / (2 + √(4 + κ ^ 2)) := by ring
      _ ≤ _ := lo
  have e : 2 / (2 + √(4 + κ ^ 2)) = 2 * (1 / (2 + √(4 + κ ^ 2))) := by ring
  linarith

/-- **One link, every `κ > 0`, no gap hypothesis.** -/
theorem one_link_no_gap {κ : ℝ} (hκ : 0 < κ) (a : Fin 3) {F : SU2 → ℝ} {XF : Fin 3 → SU2 → ℝ}
    (hF : ∀ b, HasSU2LeftDeriv b F (XF b)) :
    deriv (fun s => su2VMExpectAt κ (su2ExpAxis a s) F) 0 ^ 2 ≤
      (1 - 2 / (2 + √(4 + κ ^ 2))) * su2VMExpect κ (fun u => ∑ b, XF b u ^ 2) := by
  have cF := (hF 0).1
  rw [(su2_vmf_coarse_grad_eq_cov κ a cF).deriv,
    su2VMCov_eq_expect_sub_mul κ cF (csmul κ (continuous_su2Im a))]
  have hf : ∀ b, HasSU2LeftDeriv b (fun u => F u - su2VMExpect κ F) (XF b) := fun b =>
    ⟨cF.sub continuous_const, (hF b).2.1, fun u t => ((hF b).2.2 u t).sub_const _⟩
  have e : su2VMExpect κ (fun u => (F u - su2VMExpect κ F) * (κ * su2Im u a)) =
      su2VMExpect κ (fun u => ∑ b, XF b u * symFlux a b u) :=
    congrArg (fun x => (su2VMNorm κ)⁻¹ * x) (symFlux_ibp κ a hf)
  rw [e]
  have h := (vm κ).cs (fun b => (hF b).2.1) fun b => (symFlux_deriv a b).1
  simp only [vm_E, symFlux_sq] at h
  refine h.trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (symFlux_energy hκ a)
    (su2VMExpect_nonneg κ fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- The drop exceeds the one-loop asymptotic-freedom requirement for `κ ≥ 1`. -/
theorem drop_beats_af {κ : ℝ} (hκ : 1 ≤ κ) :
    4 * (1 - 2 / (2 + √(4 + κ ^ 2))) < 4 - 44 * Real.log 2 / (3 * Real.pi ^ 2) / κ := by
  have h := su2_cAF_enclosure.2
  have hs : √(4 + κ ^ 2) ≤ 2 + κ := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have hs' : √(4 + κ ^ 2) ≤ 9 / 4 * κ := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have p : 0 < 2 + √(4 + κ ^ 2) := by positivity
  have k : 0 < κ := by linarith
  have : 44 * Real.log 2 / (3 * Real.pi ^ 2) / κ < 8 / (2 + √(4 + κ ^ 2)) := by
    rw [div_lt_div_iff₀ k p]; nlinarith
  have e : 8 / (2 + √(4 + κ ^ 2)) = 4 * (2 / (2 + √(4 + κ ^ 2))) := by ring
  linarith

end OneLink

/-! ## Two links in a row, every observable -/

section TwoLinks

/-- `F` is `C¹` on two links. `X₀ b` differentiates the first link along left translation and
`X₁ b` the second along right translation, so `∑ b, X₀ b ^ 2 + X₁ b ^ 2` is `|∇F|²`. -/
structure PairDeriv (F : SU2 × SU2 → ℝ) (X₀ X₁ : Fin 3 → SU2 × SU2 → ℝ) : Prop where
  cont : Continuous F
  cont₀ : ∀ b, Continuous (X₀ b)
  cont₁ : ∀ b, Continuous (X₁ b)
  deriv₀ : ∀ b u v t, HasDerivAt (fun s => F (su2ExpAxis b s * u, v))
    (X₀ b (su2ExpAxis b t * u, v)) t
  deriv₁ : ∀ b u v t, HasDerivAt (fun s => F (u, v * su2ExpAxis b s))
    (X₁ b (u, v * su2ExpAxis b t)) t

/-- The conditional law of two links given their product, softened with strength `κ`. -/
def pair (κ : ℝ) : PosExp (SU2 × SU2) :=
  .ofWeight (su2Haar.prod su2Haar) (fun p => Real.exp (κ * SU2.normTrace (p.1 * p.2)))
    (Real.continuous_exp.comp (continuous_const.mul
      (SU2.continuous_normTrace.comp (continuous_fst.mul continuous_snd))))
    (fun _ => (Real.exp_pos _).le) (su2VMNorm κ) (su2VMNorm_pos κ).le

lemma pair_E (κ : ℝ) (F : SU2 × SU2 → ℝ) : (pair κ).E F =
    (su2VMNorm κ)⁻¹ * ∫ p, F p * Real.exp (κ * SU2.normTrace (p.1 * p.2)) ∂su2Haar.prod su2Haar :=
  rfl

lemma pint {H : SU2 × SU2 → ℝ} (h : Continuous H) : Integrable H (su2Haar.prod su2Haar) :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- An observable of the product alone sees one von Mises link. -/
lemma pair_prod (κ : ℝ) {f : SU2 → ℝ} (hf : Continuous f) :
    (pair κ).E (fun p => f (p.1 * p.2)) = su2VMExpect κ f := by
  have cE : Continuous fun u : SU2 => f u * Real.exp (κ * SU2.normTrace u) :=
    cmul hf (Real.continuous_exp.comp (continuous_const.mul SU2.continuous_normTrace))
  rw [pair_E]
  unfold su2VMExpect
  congr 1
  have ci : Continuous fun p : SU2 × SU2 => f (p.1 * p.2) *
      Real.exp (κ * SU2.normTrace (p.1 * p.2)) := cE.comp (continuous_fst.mul continuous_snd)
  rw [integral_prod _ (pint ci)]
  have h : ∀ u : SU2, ∫ v, f (u * v) * Real.exp (κ * SU2.normTrace (u * v)) ∂su2Haar =
      ∫ v, f v * Real.exp (κ * SU2.normTrace v) ∂su2Haar := fun u =>
    integral_mul_left_eq_self (μ := su2Haar) (fun v => f v * Real.exp (κ * SU2.normTrace v)) u
  simp [h]

variable {F : SU2 × SU2 → ℝ} {X₀ X₁ : Fin 3 → SU2 × SU2 → ℝ}

lemma pair_ibp₁ (κ : ℝ) (a : Fin 3) (hF : PairDeriv F X₀ X₁) :
    (pair κ).E (fun p => F p * (κ * su2Im (p.1 * p.2) a)) =
      (pair κ).E fun p => ∑ b, X₁ b p * symFlux a b (p.1 * p.2) := by
  have cm : Continuous fun p : SU2 × SU2 => p.1 * p.2 := continuous_fst.mul continuous_snd
  have cE : Continuous fun p : SU2 × SU2 => Real.exp (κ * SU2.normTrace (p.1 * p.2)) :=
    Real.continuous_exp.comp (continuous_const.mul (SU2.continuous_normTrace.comp cm))
  have ci : Continuous fun p : SU2 × SU2 => su2Im (p.1 * p.2) a := (continuous_su2Im a).comp cm
  have cs : Continuous fun p : SU2 × SU2 => ∑ b, X₁ b p * symFlux a b (p.1 * p.2) :=
    continuous_finsetSum _ fun b _ => (hF.cont₁ b).mul ((symFlux_deriv a b).1.comp cm)
  rw [pair_E, pair_E]
  congr 1
  rw [integral_prod _ (pint (cmul (cmul hF.cont (csmul κ ci)) cE)), integral_prod _ (pint (cmul cs cE))]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  have h := symFlux_ibp κ a (F := fun P => F (u, u⁻¹ * P)) (XF := fun b P => X₁ b (u, u⁻¹ * P))
    fun b => ⟨hF.cont.comp (by fun_prop), (hF.cont₁ b).comp (by fun_prop), fun P t => by
      simpa only [mul_assoc] using hF.deriv₁ b u (u⁻¹ * P) t⟩
  rw [← integral_mul_left_eq_self (μ := su2Haar) _ u,
    ← integral_mul_left_eq_self (μ := su2Haar) (fun P => (∑ b, X₁ b (u, u⁻¹ * P) *
      symFlux a b P) * Real.exp (κ * SU2.normTrace P)) u] at h
  simpa only [inv_mul_cancel_left] using h

lemma pair_ibp₀ (κ : ℝ) (a : Fin 3) (hF : PairDeriv F X₀ X₁) :
    (pair κ).E (fun p => F p * (κ * su2Im (p.1 * p.2) a)) =
      (pair κ).E fun p => ∑ b, X₀ b p * symFlux a b (p.1 * p.2)⁻¹ := by
  have cm : Continuous fun p : SU2 × SU2 => p.1 * p.2 := continuous_fst.mul continuous_snd
  have cE : Continuous fun p : SU2 × SU2 => Real.exp (κ * SU2.normTrace (p.1 * p.2)) :=
    Real.continuous_exp.comp (continuous_const.mul (SU2.continuous_normTrace.comp cm))
  have ci : Continuous fun p : SU2 × SU2 => su2Im (p.1 * p.2) a := (continuous_su2Im a).comp cm
  have cs : Continuous fun p : SU2 × SU2 => ∑ b, X₀ b p * symFlux a b (p.1 * p.2)⁻¹ :=
    continuous_finsetSum _ fun b _ => (hF.cont₀ b).mul ((symFlux_deriv a b).1.comp cm.inv)
  rw [pair_E, pair_E]
  congr 1
  rw [integral_prod_symm _ (pint (cmul (cmul hF.cont (csmul κ ci)) cE)),
    integral_prod_symm _ (pint (cmul cs cE))]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  have h := symFlux_ibp κ a (F := fun Q => F (Q⁻¹ * v⁻¹, v))
    (XF := fun b Q => -X₀ b (Q⁻¹ * v⁻¹, v))
    fun b => ⟨hF.cont.comp (by fun_prop), ((hF.cont₀ b).comp (by fun_prop)).neg, fun Q t => by
      have e : ∀ s, (Q * su2ExpAxis b s)⁻¹ * v⁻¹ = su2ExpAxis b (-s) * (Q⁻¹ * v⁻¹) := fun s => by
        rw [mul_inv_rev, su2ExpAxis_neg, mul_assoc]
      simp_rw [e]
      have d := (hF.deriv₀ b (Q⁻¹ * v⁻¹) v (-t)).scomp t (hasDerivAt_neg t)
      simp only [smul_eq_mul, neg_mul, one_mul] at d
      exact d⟩
  have im : ∀ P : SU2, su2Im P⁻¹ a = -su2Im P a := fun P => by fin_cases a <;> rfl
  have tr : ∀ P : SU2, SU2.normTrace P⁻¹ = SU2.normTrace P := fun P => rfl
  rw [← integral_inv_eq_self _ su2Haar, ← integral_inv_eq_self (fun Q => (∑ b,
      -X₀ b (Q⁻¹ * v⁻¹, v) * symFlux a b Q) * Real.exp (κ * SU2.normTrace Q)) su2Haar,
    ← integral_mul_right_eq_self (μ := su2Haar) _ v,
    ← integral_mul_right_eq_self (μ := su2Haar) (fun P => (∑ b, -X₀ b ((P⁻¹)⁻¹ * v⁻¹, v) *
      symFlux a b P⁻¹) * Real.exp (κ * SU2.normTrace P⁻¹)) v] at h
  simp only [inv_inv, mul_inv_cancel_right, im, tr, neg_mul, mul_neg, Finset.sum_neg_distrib,
    integral_neg, neg_inj] at h
  exact h

lemma pair_deriv (κ : ℝ) (a : Fin 3) (hF : Continuous F) :
    HasDerivAt (fun s => (su2VMNorm κ)⁻¹ * ∫ p : SU2 × SU2,
        F p * Real.exp (κ * SU2.normTrace ((su2ExpAxis a s)⁻¹ * (p.1 * p.2))) ∂su2Haar.prod su2Haar)
      ((pair κ).E fun p => F p * (κ * su2Im (p.1 * p.2) a)) 0 := by
  have cm : Continuous fun p : SU2 × SU2 => p.1 * p.2 := continuous_fst.mul continuous_snd
  have cE : ∀ s, Continuous fun p : SU2 × SU2 =>
      Real.exp (κ * SU2.normTrace ((su2ExpAxis a s)⁻¹ * (p.1 * p.2))) := fun s =>
    Real.continuous_exp.comp (continuous_const.mul
      (SU2.continuous_normTrace.comp (continuous_const.mul cm)))
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 1 (mem_univ _))
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := su2Haar.prod su2Haar)
    (s := Metric.ball (0 : ℝ) 1) (Metric.ball_mem_nhds 0 one_pos)
    (F := fun s p => F p * Real.exp (κ * SU2.normTrace ((su2ExpAxis a s)⁻¹ * (p.1 * p.2))))
    (F' := fun s p => F p * (κ * su2Im ((su2ExpAxis a s)⁻¹ * (p.1 * p.2)) a) *
      Real.exp (κ * SU2.normTrace ((su2ExpAxis a s)⁻¹ * (p.1 * p.2))))
    (bound := fun _ => M * |κ| * Real.exp |κ|) ?_ ?_ ?_ ?_ (integrable_const _) ?_).2
  · rw [pair_E]
    simpa only [su2ExpAxis_zero, inv_one, one_mul] using h.const_mul (su2VMNorm κ)⁻¹
  · exact Eventually.of_forall fun s => (cmul hF (cE s)).aestronglyMeasurable
  · exact pint (cmul hF (cE 0))
  · exact (cmul (cmul hF (csmul κ ((continuous_su2Im a).comp (continuous_const.mul cm))))
      (cE 0)).aestronglyMeasurable
  · refine Eventually.of_forall fun p s _ => ?_
    rw [norm_mul, norm_mul, Real.norm_eq_abs (κ * _), abs_mul, Real.norm_eq_abs (Real.exp _),
      abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul (mul_le_mul (hM p (mem_univ _)) (mul_le_of_le_one_right (abs_nonneg _)
      (abs_su2Im_le _ a)) (by positivity) hM0) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
      (by positivity)
    refine (le_abs_self _).trans ?_
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (SU2.abs_coord_le_one _ 0)
  · refine Eventually.of_forall fun p s _ => ?_
    have d := hasDerivAt_normTrace_inv_mul_expAxis a 1 (p.1 * p.2) s
    simp only [one_mul] at d
    exact ((d.const_mul κ).exp.const_mul (F p)).congr_deriv (by ring)

/-- **Two links in a row, every `κ > 0`, every `C¹` observable of both links, no gap hypothesis.**
The factor `1/2` is the free two-link value. -/
theorem two_link_no_gap {κ : ℝ} (hκ : 0 < κ) (a : Fin 3) (hF : PairDeriv F X₀ X₁) :
    deriv (fun s => (su2VMNorm κ)⁻¹ * ∫ p : SU2 × SU2,
        F p * Real.exp (κ * SU2.normTrace ((su2ExpAxis a s)⁻¹ * (p.1 * p.2)))
          ∂su2Haar.prod su2Haar) 0 ^ 2 ≤
      (1 / 2) * (1 - 2 / (2 + √(4 + κ ^ 2))) *
        (pair κ).E fun p => ∑ b, X₀ b p ^ 2 + ∑ b, X₁ b p ^ 2 := by
  have cm : Continuous fun p : SU2 × SU2 => p.1 * p.2 := continuous_fst.mul continuous_snd
  rw [(pair_deriv κ a hF.cont).deriv]
  set J := (pair κ).E fun p => F p * (κ * su2Im (p.1 * p.2) a) with hJ
  have w₁ : ∀ b, Continuous fun p : SU2 × SU2 => symFlux a b (p.1 * p.2) := fun b =>
    (symFlux_deriv a b).1.comp cm
  have w₀ : ∀ b, Continuous fun p : SU2 × SU2 => symFlux a b (p.1 * p.2)⁻¹ := fun b =>
    (symFlux_deriv a b).1.comp cm.inv
  let A : Fin 3 ⊕ Fin 3 → SU2 × SU2 → ℝ := Sum.elim X₀ X₁
  let W : Fin 3 ⊕ Fin 3 → SU2 × SU2 → ℝ :=
    Sum.elim (fun b p => symFlux a b (p.1 * p.2)⁻¹) fun b p => symFlux a b (p.1 * p.2)
  have cA : ∀ i, Continuous (A i) := by rintro (b | b); exacts [hF.cont₀ b, hF.cont₁ b]
  have cW : ∀ i, Continuous (W i) := by rintro (b | b); exacts [w₀ b, w₁ b]
  have two : (pair κ).E (fun p => ∑ i, A i p * W i p) = 2 * J := by
    simp only [Fintype.sum_sum_type, A, W, Sum.elim_inl, Sum.elim_inr]
    rw [(pair κ).add (continuous_finsetSum _ fun b _ => cmul (hF.cont₀ b) (w₀ b))
      (continuous_finsetSum _ fun b _ => cmul (hF.cont₁ b) (w₁ b)),
      ← pair_ibp₀ κ a hF, ← pair_ibp₁ κ a hF]
    ring
  have eW : (pair κ).E (fun p => ∑ i, W i p ^ 2) ≤ 2 * (1 - 2 / (2 + √(4 + κ ^ 2))) := by
    have e : (fun p => ∑ i, W i p ^ 2) = fun p : SU2 × SU2 =>
        2 * ((p.1 * p.2).1 0 ^ 2 + su2Im (p.1 * p.2) a ^ 2) := by
      funext p
      simp only [Fintype.sum_sum_type, W, Sum.elim_inl, Sum.elim_inr, symFlux_sq]
      have im : su2Im (p.1 * p.2)⁻¹ a = -su2Im (p.1 * p.2) a := by fin_cases a <;> rfl
      have tr : (p.1 * p.2)⁻¹.1 0 = (p.1 * p.2).1 0 := rfl
      rw [im, tr]; ring
    rw [e, (pair κ).smul, pair_prod κ (f := fun u => u.1 0 ^ 2 + su2Im u a ^ 2)
      (cadd (csq (continuous_su2_coord 0)) (csq (continuous_su2Im a)))]
    linarith [symFlux_energy hκ a]
  have h := (pair κ).cs cA cW
  rw [two] at h
  have eA : (fun p => ∑ i, A i p ^ 2) = fun p => ∑ b, X₀ b p ^ 2 + ∑ b, X₁ b p ^ 2 := by
    funext p; simp only [Fintype.sum_sum_type, A, Sum.elim_inl, Sum.elim_inr]
  rw [eA] at h
  have hD : 0 ≤ (pair κ).E fun p => ∑ b, X₀ b p ^ 2 + ∑ b, X₁ b p ^ 2 :=
    (pair κ).nonneg fun _ => add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have := h.trans (mul_le_mul_of_nonneg_left eW hD)
  linarith

/-! ### The Abelian comparison on two links -/

/-- The same law for two `U(1)` links. -/
def pairU1 (κ : ℝ) (f : ℝ → ℝ → ℝ) : ℝ :=
  (2 * Real.pi * s1VMNorm κ)⁻¹ * ∫ x in (-Real.pi)..Real.pi, ∫ y in (-Real.pi)..Real.pi,
    f x y * Real.exp (κ * Real.cos (x + y))

lemma pairU1_sum (κ : ℝ) {f : ℝ → ℝ} (hf : Function.Periodic f (2 * Real.pi)) :
    pairU1 κ (fun x y => f (x + y)) = s1VMExpect κ f := by
  have per : Function.Periodic (fun y => f y * Real.exp (κ * Real.cos y)) (2 * Real.pi) := fun y => by
    simp only [hf y, Real.cos_add_two_pi]
  have h : ∀ x : ℝ, ∫ y in (-Real.pi)..Real.pi, f (x + y) * Real.exp (κ * Real.cos (x + y)) =
      ∫ y in (-Real.pi)..Real.pi, f y * Real.exp (κ * Real.cos y) := fun x => by
    rw [intervalIntegral.integral_comp_add_left (fun y => f y * Real.exp (κ * Real.cos y)) x]
    have e := per.intervalIntegral_add_eq (x + -Real.pi) (-Real.pi)
    rw [show x + -Real.pi + 2 * Real.pi = x + Real.pi by ring,
      show -Real.pi + 2 * Real.pi = Real.pi by ring] at e
    exact e
  unfold pairU1 s1VMExpect
  simp_rw [h, intervalIntegral.integral_const, smul_eq_mul]
  have := Real.pi_ne_zero
  rw [mul_inv, show Real.pi - -Real.pi = 2 * Real.pi by ring]
  field_simp

/-- **`U(1)`, two links:** for `sin (x + y)` the squared coarse derivative over the Dirichlet energy
`E[2 cos²(x + y)]` is at least `(1/2)(1 - 4/κ²)`, so no `-c/κ` drop is possible and the
asymptotic-freedom requirement fails for `κ ≥ 16`. -/
theorem two_link_u1 {κ : ℝ} (hκ : 16 ≤ κ) :
    let m := pairU1 κ fun x y => Real.cos (x + y)
    let D := pairU1 κ fun x y => 2 * Real.cos (x + y) ^ 2
    0 < D ∧ (1 / 2) * (1 - 4 / κ ^ 2) ≤ m ^ 2 / D ∧
      4 - 44 * Real.log 2 / (3 * Real.pi ^ 2) / κ < 4 * (2 * (m ^ 2 / D)) := by
  intro m D
  have h := u1_s1_coarse_contraction_no_linear_drop (by linarith : 8 ≤ κ)
  have hm : m = s1VMExpect κ Real.cos := pairU1_sum κ Real.cos_periodic
  have hD : D = 2 * s1VMExpect κ fun θ => Real.cos θ ^ 2 := by
    have e := pairU1_sum κ (f := fun θ => 2 * Real.cos θ ^ 2) fun θ => by
      simp only [Real.cos_add_two_pi]
    refine e.trans ?_
    unfold s1VMExpect
    simp_rw [mul_assoc (2 : ℝ), intervalIntegral.integral_const_mul]; ring
  have e : m ^ 2 / D = (1 / 2) * (s1VMExpect κ Real.cos ^ 2 / s1VMExpect κ fun θ => Real.cos θ ^ 2) := by
    rw [hm, hD]; field_simp
  refine ⟨by rw [hD]; linarith [h.2.2.2.1], by rw [e]; linarith [h.2.2.2.2.1], ?_⟩
  rw [e]; linarith [h.2.2.2.2.2 hκ]

end TwoLinks

/-! ## The four-dimensional block, all coarse links together -/

section Block

lemma r3_zero {ξ : Fin 3 → ℝ} (h : √(r3NormSq ξ) = 0) (i : Fin 3) : ξ i = 0 := by
  have h2 : r3NormSq ξ = 0 := by
    have := Real.sq_sqrt (r3NormSq_nonneg ξ); rw [h] at this; linarith
  unfold r3NormSq at h2
  have h0 := sq_nonneg (ξ 0)
  have h1 := sq_nonneg (ξ 1)
  have h3 := sq_nonneg (ξ 2)
  have : ξ i ^ 2 ≤ 0 := by
    fin_cases i
    · change ξ 0 ^ 2 ≤ 0; linarith
    · change ξ 1 ^ 2 ≤ 0; linarith
    · change ξ 2 ^ 2 ≤ 0; linarith
  exact pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm this (sq_nonneg _))

lemma expVec_trace (ξ : Fin 3 → ℝ) (v u : SU2) (s : ℝ) :
    SU2.normTrace ((v * su2ExpVec ξ s)⁻¹ * u) =
      (v⁻¹ * u).1 0 * Real.cos (s * √(r3NormSq ξ)) +
        (∑ a, ξ a * su2Im (v⁻¹ * u) a) * (Real.sin (s * √(r3NormSq ξ)) / √(r3NormSq ξ)) := by
  rw [mul_inv_rev, mul_assoc]
  set w := v⁻¹ * u
  change SU2.qmul (SU2.qconj (su2ExpVec ξ s).1) w.1 0 = _
  unfold su2ExpVec
  dsimp only
  split_ifs with h
  · rw [h]; simp only [mul_zero, Real.cos_zero, Real.sin_zero, zero_div]
    change SU2.qmul (SU2.qconj SU2.qone) w.1 0 = _
    simp [SU2.qmul, SU2.qconj, SU2.qone]
  · simp only [SU2.qmul, SU2.qconj, Fin.sum_univ_three, su2Im]
    change Real.cos _ * w.1 0 - -(Real.sin _ * (ξ 0 / _)) * w.1 1 - -(Real.sin _ * (ξ 1 / _)) * w.1 2 -
      -(Real.sin _ * (ξ 2 / _)) * w.1 3 = _
    ring

lemma expVec_im (ξ : Fin 3 → ℝ) (v u : SU2) (s : ℝ) :
    ∑ a, ξ a * su2Im ((v * su2ExpVec ξ s)⁻¹ * u) a =
      -(v⁻¹ * u).1 0 * (Real.sin (s * √(r3NormSq ξ)) * √(r3NormSq ξ)) +
        (∑ a, ξ a * su2Im (v⁻¹ * u) a) * Real.cos (s * √(r3NormSq ξ)) := by
  by_cases h : √(r3NormSq ξ) = 0
  · simp [r3_zero h]; simp [h]
  rw [mul_inv_rev, mul_assoc]
  set w := v⁻¹ * u
  have hr : √(r3NormSq ξ) * √(r3NormSq ξ) = ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2 :=
    Real.mul_self_sqrt (r3NormSq_nonneg ξ)
  change ∑ a, ξ a * (fun i : Fin 3 => match i with
    | ⟨0, _⟩ => SU2.qmul (SU2.qconj (su2ExpVec ξ s).1) w.1 1
    | ⟨1, _⟩ => SU2.qmul (SU2.qconj (su2ExpVec ξ s).1) w.1 2
    | ⟨2, _⟩ => SU2.qmul (SU2.qconj (su2ExpVec ξ s).1) w.1 3) a = _
  unfold su2ExpVec
  dsimp only
  rw [dite_eq_right h]
  simp only [Fin.sum_univ_three, su2Im, SU2.qmul, SU2.qconj]
  set r := √(r3NormSq ξ)
  change ξ 0 * (Real.cos (s * r) * w.1 1 + -(Real.sin (s * r) * (ξ 0 / r)) * w.1 0 +
      -(Real.sin (s * r) * (ξ 1 / r)) * w.1 3 - -(Real.sin (s * r) * (ξ 2 / r)) * w.1 2) +
    ξ 1 * (Real.cos (s * r) * w.1 2 - -(Real.sin (s * r) * (ξ 0 / r)) * w.1 3 +
      -(Real.sin (s * r) * (ξ 1 / r)) * w.1 0 + -(Real.sin (s * r) * (ξ 2 / r)) * w.1 1) +
    ξ 2 * (Real.cos (s * r) * w.1 3 + -(Real.sin (s * r) * (ξ 0 / r)) * w.1 2 -
      -(Real.sin (s * r) * (ξ 1 / r)) * w.1 1 + -(Real.sin (s * r) * (ξ 2 / r)) * w.1 0) = _
  field_simp
  linear_combination Real.sin (s * r) * w.1 0 * hr

lemma expVec_hasDeriv (ξ : Fin 3 → ℝ) (v u : SU2) (t : ℝ) :
    HasDerivAt (fun s => SU2.normTrace ((v * su2ExpVec ξ s)⁻¹ * u))
      (∑ a, ξ a * su2Im ((v * su2ExpVec ξ t)⁻¹ * u) a) t := by
  simp_rw [expVec_trace, expVec_im]
  set r := √(r3NormSq ξ)
  have hl : HasDerivAt (fun s : ℝ => s * r) r t := by simpa using (hasDerivAt_id t).mul_const r
  refine ((hl.cos.const_mul _).add ((hl.sin.div_const r).const_mul _)).congr_deriv ?_
  by_cases h : r = 0
  · simp only [Fin.sum_univ_three, r3_zero h, h]; ring
  · field_simp

variable {L T : ℕ} [NeZero L] [NeZero T]

abbrev Fine (L T : ℕ) := Config4 (2 * L) (2 * T)

/-- Every coarse link `e` moved along `ξ e` for time `s`. -/
def move (V : Config4 L T) (ξ : Link4 L T → Fin 3 → ℝ) (s : ℝ) : Config4 L T :=
  fun e => V e * su2ExpVec (ξ e) s

/-- The observable dual to moving all coarse links along `ξ`. -/
def source (lam : ℝ) (B : Fine L T → Config4 L T) (V : Config4 L T)
    (ξ : Link4 L T → Fin 3 → ℝ) (U : Fine L T) : ℝ :=
  lam * ∑ e, ∑ a, ξ e a * su2Im ((V e)⁻¹ * B U e) a

/-- The pinning action. -/
def pin (lam : ℝ) (B : Fine L T → Config4 L T) (V : Config4 L T) (U : Fine L T) : ℝ :=
  lam * ∑ e, SU2.normTrace ((V e)⁻¹ * B U e)

lemma move_zero (V : Config4 L T) (ξ : Link4 L T → Fin 3 → ℝ) : move V ξ 0 = V := by
  funext e; simp [move, su2ExpVec_zero]

lemma pin_hasDeriv (lam : ℝ) (B : Fine L T → Config4 L T) (V : Config4 L T)
    (ξ : Link4 L T → Fin 3 → ℝ) (U : Fine L T) (t : ℝ) :
    HasDerivAt (fun s => pin lam B (move V ξ s) U) (source lam B (move V ξ t) ξ U) t :=
  (HasDerivAt.fun_sum fun e _ => expVec_hasDeriv (ξ e) (V e) (B U e) t).const_mul lam

lemma pin_cont (lam : ℝ) {B : Fine L T → Config4 L T} (hB : Continuous B) (V : Config4 L T) :
    Continuous (pin lam B V) :=
  continuous_const.mul (continuous_finsetSum _ fun e _ => SU2.continuous_normTrace.comp
    (continuous_const.mul ((continuous_apply e).comp hB)))

lemma source_cont (lam : ℝ) {B : Fine L T → Config4 L T} (hB : Continuous B) (V : Config4 L T)
    (ξ : Link4 L T → Fin 3 → ℝ) : Continuous (source lam B V ξ) :=
  continuous_const.mul (continuous_finsetSum _ fun e _ => continuous_finsetSum _ fun a _ =>
    continuous_const.mul ((continuous_su2Im a).comp
      (continuous_const.mul ((continuous_apply e).comp hB))))

lemma kernel_eq (lam : ℝ) (B : Fine L T → Config4 L T) (V : Config4 L T) (U : Fine L T) :
    softBlockKernel4 lam B U V =
      (su2VMNorm lam)⁻¹ ^ Fintype.card (Link4 L T) * Real.exp (pin lam B V U) := by
  unfold softBlockKernel4 MultiscalePolymer.blockKernel pin su2VonMisesKernel
  rw [Finset.mul_sum, Real.exp_sum, ← Finset.card_univ, ← Finset.prod_const,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun e _ => by rw [div_eq_inv_mul]; rfl

lemma weight_cont (β : ℝ) : Continuous (wilsonWeight4 (L := L) (T := T) β) := by
  unfold wilsonWeight4 wilsonAction4
  exact Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun x _ =>
    continuous_finsetSum _ fun p _ => SU2.continuous_normTrace.comp
      ((((continuous_apply (x, p.1)).mul (continuous_apply (stepSite4 x p.1, p.2))).mul
        (continuous_apply (stepSite4 x p.2, p.1)).inv).mul (continuous_apply (x, p.2)).inv)))

/-- Conditional density without its constant normalisation. -/
def dens (β lam : ℝ) (B : Fine L T → Config4 L T) (V : Config4 L T) (U : Fine L T) : ℝ :=
  Real.exp (pin lam B V U) * wilsonWeight4 β U

lemma dens_cont (β lam : ℝ) {B : Fine L T → Config4 L T} (hB : Continuous B) (V : Config4 L T) :
    Continuous (dens β lam B V) :=
  cmul (Real.continuous_exp.comp (pin_cont lam hB V)) (weight_cont β)

lemma dens_pos (β lam : ℝ) (B : Fine L T → Config4 L T) (V : Config4 L T) (U : Fine L T) :
    0 < dens β lam B V U := mul_pos (Real.exp_pos _) (Real.exp_pos _)

lemma intble {H : Fine L T → ℝ} (h : Continuous H) : Integrable H (configHaar4 (2 * L) (2 * T)) :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma dens_int_pos (β lam : ℝ) {B : Fine L T → Config4 L T} (hB : Continuous B) (V : Config4 L T) :
    0 < ∫ U, dens β lam B V U ∂configHaar4 (2 * L) (2 * T) := by
  obtain ⟨U₀, _, h⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty (dens_cont β lam hB V).continuousOn
  calc 0 < dens β lam B V U₀ := dens_pos ..
    _ = ∫ _, dens β lam B V U₀ ∂configHaar4 (2 * L) (2 * T) := by simp
    _ ≤ _ := integral_mono (integrable_const _) (intble (dens_cont β lam hB V)) fun U => h (mem_univ U)

/-- The conditional expectation as a `PosExp`. -/
def cond (β lam : ℝ) {B : Fine L T → Config4 L T} (hB : Continuous B) (V : Config4 L T) :
    PosExp (Fine L T) :=
  .ofWeight (configHaar4 (2 * L) (2 * T)) (dens β lam B V) (dens_cont β lam hB V)
    (fun U => (dens_pos β lam B V U).le) _ (dens_int_pos β lam hB V).le

lemma cond_E (β lam : ℝ) {B : Fine L T → Config4 L T} (hB : Continuous B) (V : Config4 L T)
    (F : Fine L T → ℝ) : (cond β lam hB V).E F = condWilsonExpect4 β lam B V F := by
  unfold condWilsonExpect4 condWilsonPartition4
  have hk : (su2VMNorm lam)⁻¹ ^ Fintype.card (Link4 L T) ≠ 0 :=
    pow_ne_zero _ (inv_ne_zero (su2VMNorm_pos lam).ne')
  have e1 : ∀ U, softBlockKernel4 lam B U V * wilsonWeight4 β U =
      (su2VMNorm lam)⁻¹ ^ Fintype.card (Link4 L T) * dens β lam B V U := fun U => by
    rw [kernel_eq]; unfold dens; ring
  have e2 : ∀ U, softBlockKernel4 lam B U V * F U * wilsonWeight4 β U =
      (su2VMNorm lam)⁻¹ ^ Fintype.card (Link4 L T) * (F U * dens β lam B V U) := fun U => by
    rw [kernel_eq]; unfold dens; ring
  simp_rw [e1, e2]
  rw [integral_const_mul, integral_const_mul]
  generalize (su2VMNorm lam)⁻¹ ^ Fintype.card (Link4 L T) = k at hk
  rw [mul_inv, mul_mul_mul_comm, inv_mul_cancel₀ hk, one_mul]
  rfl

lemma cond_one (β lam : ℝ) {B : Fine L T → Config4 L T} (hB : Continuous B) (V : Config4 L T)
    (c : ℝ) : (cond β lam hB V).E (fun _ => c) = c := by
  change (∫ U, dens β lam B V U ∂configHaar4 (2 * L) (2 * T))⁻¹ *
    ∫ U, c * dens β lam B V U ∂configHaar4 (2 * L) (2 * T) = c
  rw [integral_const_mul]
  have hZ := (dens_int_pos β lam hB V).ne'
  field_simp

/-- Differentiating the weighted integral along a common motion of all coarse links. -/
lemma int_hasDeriv (β lam : ℝ) {B : Fine L T → Config4 L T} (hB : Continuous B) (V : Config4 L T)
    (ξ : Link4 L T → Fin 3 → ℝ) {G : Fine L T → ℝ} (hG : Continuous G) :
    HasDerivAt (fun s => ∫ U, G U * dens β lam B (move V ξ s) U ∂configHaar4 (2 * L) (2 * T))
      (∫ U, G U * source lam B V ξ U * dens β lam B V U ∂configHaar4 (2 * L) (2 * T)) 0 := by
  have hGW := cmul hG (weight_cont (L := 2 * L) (T := 2 * T) β)
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hGW.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 1 (mem_univ _))
  set N : ℝ := |lam| * ∑ _e : Link4 L T, (1 : ℝ)
  set S : ℝ := |lam| * ∑ e : Link4 L T, ∑ a, |ξ e a|
  have hS0 : 0 ≤ S := mul_nonneg (abs_nonneg _)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hpin : ∀ V' U, pin lam B V' U ≤ N := fun V' U => by
    refine (le_abs_self _).trans ?_
    unfold pin; rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun e _ => SU2.abs_coord_le_one _ 0)) (abs_nonneg _)
  have hsrc : ∀ V' U, |source lam B V' ξ U| ≤ S := fun V' U => by
    unfold source; rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun e _ => (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun a _ => ?_))) (abs_nonneg _)
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_su2Im_le _ a)
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := configHaar4 (2 * L) (2 * T))
    (s := Metric.ball (0 : ℝ) 1) (Metric.ball_mem_nhds 0 one_pos)
    (F := fun s U => G U * dens β lam B (move V ξ s) U)
    (F' := fun s U => G U * source lam B (move V ξ s) ξ U * dens β lam B (move V ξ s) U)
    (bound := fun _ => S * Real.exp N * M) ?_ ?_ ?_ ?_ (integrable_const _) ?_).2
  · simpa only [move_zero] using h
  · exact Eventually.of_forall fun s => (cmul hG (dens_cont β lam hB _)).aestronglyMeasurable
  · exact intble (cmul hG (dens_cont β lam hB _))
  · exact (cmul (cmul hG (source_cont lam hB _ ξ)) (dens_cont β lam hB _)).aestronglyMeasurable
  · refine Eventually.of_forall fun U s _ => ?_
    have e : G U * source lam B (move V ξ s) ξ U * dens β lam B (move V ξ s) U =
        source lam B (move V ξ s) ξ U * Real.exp (pin lam B (move V ξ s) U) *
          (G U * wilsonWeight4 β U) := by unfold dens; ring
    rw [e, norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (mul_le_mul (hsrc _ U) (Real.exp_le_exp.mpr (hpin _ U)) (Real.exp_pos _).le hS0)
      (hM U (mem_univ _)) (norm_nonneg _) (mul_nonneg hS0 (Real.exp_pos _).le)
  · refine Eventually.of_forall fun U s _ => ?_
    unfold dens
    exact (((pin_hasDeriv lam B V ξ U s).exp.mul_const _).const_mul (G U)).congr_deriv (by ring)

/-- **Covariance identity for a common motion of all coarse links.** -/
theorem cond_deriv (β lam : ℝ) {B : Fine L T → Config4 L T} (hB : Continuous B) (V : Config4 L T)
    (ξ : Link4 L T → Fin 3 → ℝ) {F : Fine L T → ℝ} (hF : Continuous F) :
    HasDerivAt (fun s => condWilsonExpect4 β lam B (move V ξ s) F)
      ((cond β lam hB V).E fun U => (F U - (cond β lam hB V).E F) * source lam B V ξ U) 0 := by
  have hs := source_cont lam hB V ξ
  have hZ := (dens_int_pos β lam hB V).ne'
  have n := int_hasDeriv β lam hB V ξ hF
  have d := int_hasDeriv β lam hB V ξ (continuous_const (y := (1 : ℝ)))
  simp only [one_mul] at d
  have q := n.div d (by simpa only [move_zero] using hZ)
  simp_rw [← cond_E β lam hB]
  have e : (fun s => (cond β lam hB (move V ξ s)).E F) = fun s =>
      (∫ U, F U * dens β lam B (move V ξ s) U ∂configHaar4 (2 * L) (2 * T)) /
        ∫ U, dens β lam B (move V ξ s) U ∂configHaar4 (2 * L) (2 * T) := by
    funext s; exact (div_eq_inv_mul _ _).symm
  rw [e]
  refine q.congr_deriv ?_
  simp only [move_zero]
  set c := (cond β lam hB V).E F
  have e2 : (fun U => (F U - c) * source lam B V ξ U) = fun U =>
      F U * source lam B V ξ U - c * source lam B V ξ U := funext fun _ => by ring
  rw [e2, (cond β lam hB V).sub (cmul hF hs) (csmul c hs), (cond β lam hB V).smul]
  change _ = (∫ U, dens β lam B V U ∂configHaar4 (2 * L) (2 * T))⁻¹ * _ -
    (∫ U, dens β lam B V U ∂configHaar4 (2 * L) (2 * T))⁻¹ * _ *
      ((∫ U, dens β lam B V U ∂configHaar4 (2 * L) (2 * T))⁻¹ * _)
  field_simp

/-- The total action, whose Boltzmann weight is the conditional density. -/
def tot (β lam : ℝ) (B : Fine L T → Config4 L T) (V : Config4 L T) (U : Fine L T) : ℝ :=
  -wilsonAction4 β U - pin lam B V U

/-- The weighted divergence of a flux. -/
def wdiv (XS W XW : Link4 (2 * L) (2 * T) → Fin 3 → Fine L T → ℝ) (U : Fine L T) : ℝ :=
  ∑ e, ∑ b, (-XW e b U + XS e b U * W e b U)

section Flux

variable {β lam : ℝ} {B : Fine L T → Config4 L T} (hB : Continuous B) (V : Config4 L T)
  {XS : Link4 (2 * L) (2 * T) → Fin 3 → Fine L T → ℝ}
  (hS : ∀ e b, HasLinkLeftDeriv e b (tot β lam B V) (XS e b))
  {F : Fine L T → ℝ} {XF : Link4 (2 * L) (2 * T) → Fin 3 → Fine L T → ℝ}
  (hF : ∀ e b, HasLinkLeftDeriv e b F (XF e b))
  {W XW : Link4 (2 * L) (2 * T) → Fin 3 → Fine L T → ℝ}
  (hW : ∀ e b, HasLinkLeftDeriv e b (W e b) (XW e b))

include hS hW in
lemma wdiv_cont : Continuous (wdiv XS W XW) :=
  continuous_finsetSum _ fun e _ => continuous_finsetSum _ fun b _ =>
    cadd (cneg (hW e b).2.1) (cmul (hS e b).2.1 (hW e b).1)

include hS hF hW in
/-- Integration by parts for the conditional expectation. -/
lemma cond_ibp : (cond β lam hB V).E (fun U => F U * wdiv XS W XW U) =
    (cond β lam hB V).E fun U => ∑ i : Link4 (2 * L) (2 * T) × Fin 3, XF i.1 i.2 U * W i.1 i.2 U := by
  have ed : ∀ U, dens β lam B V U = Real.exp (-tot β lam B V U) := fun U => by
    unfold dens tot wilsonWeight4; rw [← Real.exp_add]; congr 1; ring
  have cE : Continuous fun U => Real.exp (-tot β lam B V U) := by
    simp_rw [← ed]; exact dens_cont β lam hB V
  refine congrArg (fun x => (∫ U, dens β lam B V U ∂configHaar4 (2 * L) (2 * T))⁻¹ * x) ?_
  simp_rw [ed, Finset.sum_mul]
  rw [integral_finsetSum _ fun i _ => intble (cmul (cmul (hF i.1 i.2).2.1 (hW i.1 i.2).1) cE)]
  simp_rw [configHaar4_ibp_boltzmann _ _ (hF _ _) (hW _ _) (hS _ _)]
  rw [← integral_finsetSum _ fun i _ => intble (cmul (cmul (hF i.1 i.2).1
    (cadd (cneg (hW i.1 i.2).2.1) (cmul (hS i.1 i.2).2.1 (hW i.1 i.2).1))) cE)]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  dsimp only
  rw [← Finset.sum_mul, ← Finset.mul_sum, Fintype.sum_prod_type]; rfl

include hF in
lemma centred (c : ℝ) : ∀ e b, HasLinkLeftDeriv e b (fun U => F U - c) (XF e b) := fun e b =>
  ⟨(hF e b).1.sub continuous_const, (hF e b).2.1, fun U t => ((hF e b).2.2 U t).sub_const c⟩

include hS hF hW in
lemma cond_split (ξ : Link4 L T → Fin 3 → ℝ) (c : ℝ) :
    (cond β lam hB V).E (fun U => (F U - c) * source lam B V ξ U) =
      (cond β lam hB V).E (fun U => ∑ i : Link4 (2 * L) (2 * T) × Fin 3,
        XF i.1 i.2 U * W i.1 i.2 U) +
      (cond β lam hB V).E (fun U => (F U - c) * (source lam B V ξ U - wdiv XS W XW U)) := by
  have cf := (centred hF c (0, 0) 0).1
  have cw := wdiv_cont V hS hW
  rw [← cond_ibp hB V hS (centred hF c) hW,
    ← (cond β lam hB V).add (cmul cf cw) (cmul cf (csub (source_cont lam hB V ξ) cw))]
  exact congrArg _ (funext fun U => by ring)

include hB hS hF hW in
/-- **Flux inequality with all coarse links moving together.** Coarse link `e` moves along `ξ e`.
`W` is any flux, its defect is `source - wdiv`, and `γ` is a Poincaré constant for `F`. -/
theorem cond_flux_bound (ξ : Link4 L T → Fin 3 → ℝ) {γ : ℝ} (hγ : 0 < γ)
    (gap : condWilsonVar4 β lam B V F ≤
      (1 / γ) * condWilsonExpect4 β lam B V fun U => ∑ e, ∑ b, XF e b U ^ 2) :
    deriv (fun s => condWilsonExpect4 β lam B (move V ξ s) F) 0 ^ 2 ≤
      (√(condWilsonExpect4 β lam B V fun U => ∑ e, ∑ b, W e b U ^ 2) +
        √(condWilsonExpect4 β lam B V (fun U => (source lam B V ξ U - wdiv XS W XW U) ^ 2) / γ)) ^ 2 *
      condWilsonExpect4 β lam B V fun U => ∑ e, ∑ b, XF e b U ^ 2 := by
  have cF := (hF (0, 0) 0).1
  rw [(cond_deriv β lam hB V ξ cF).deriv]
  unfold condWilsonVar4 at gap
  simp_rw [← cond_E β lam hB, ← Fintype.sum_prod_type'
    (f := fun e b => XF e b _ ^ 2), ← Fintype.sum_prod_type' (f := fun e b => W e b _ ^ 2)] at gap ⊢
  exact (cond β lam hB V).flux hγ (cF.sub continuous_const)
    ((source_cont lam hB V ξ).sub (wdiv_cont V hS hW)) (fun i => (hF i.1 i.2).2.1)
    (fun i => (hW i.1 i.2).1) (cond_split hB V hS hF hW ξ _) gap

include hB hS hF hW in
/-- **A flux with zero defect needs no Poincaré inequality.** -/
theorem cond_flux_bound_exact (ξ : Link4 L T → Fin 3 → ℝ)
    (exact : ∀ U, wdiv XS W XW U = source lam B V ξ U) :
    deriv (fun s => condWilsonExpect4 β lam B (move V ξ s) F) 0 ^ 2 ≤
      condWilsonExpect4 β lam B V (fun U => ∑ e, ∑ b, W e b U ^ 2) *
        condWilsonExpect4 β lam B V fun U => ∑ e, ∑ b, XF e b U ^ 2 := by
  have cF := (hF (0, 0) 0).1
  rw [(cond_deriv β lam hB V ξ cF).deriv, cond_split hB V hS hF hW ξ]
  have z : (cond β lam hB V).E (fun U => (F U - (cond β lam hB V).E F) *
      (source lam B V ξ U - wdiv XS W XW U)) = 0 := by
    simp_rw [exact, sub_self, mul_zero]; exact cond_one β lam hB V 0
  rw [z, add_zero]
  simp_rw [← cond_E β lam hB, ← Fintype.sum_prod_type' (f := fun e b => XF e b _ ^ 2),
    ← Fintype.sum_prod_type' (f := fun e b => W e b _ ^ 2)]
  exact ((cond β lam hB V).cs (fun i : Link4 (2 * L) (2 * T) × Fin 3 => (hF i.1 i.2).2.1)
    fun i => (hW i.1 i.2).1).trans_eq (mul_comm _ _)

end Flux

/-- The derivative along one coarse link and axis is a covariance with its source. -/
lemma single_deriv {β lam : ℝ} {B : Fine L T → Config4 L T} (hB : Continuous B) (V : Config4 L T)
    {F : Fine L T → ℝ} (hF : Continuous F) (e : Link4 L T) (a : Fin 3) :
    deriv (fun s => condWilsonExpect4 β lam B (Function.update V e (V e * su2ExpAxis a s)) F) 0 =
      (cond β lam hB V).E fun U => (F U - (cond β lam hB V).E F) *
        (lam * su2Im ((V e)⁻¹ * B U e) a) := by
  rw [(condWilsonExpect4_coarse_deriv_eq_cov β lam hB V e a hF).deriv]
  unfold condWilsonCov4
  simp_rw [← cond_E β lam hB]
  set c := (cond β lam hB V).E F
  set d := (cond β lam hB V).E fun U => lam * su2Im ((V e)⁻¹ * B U e) a
  have cg : Continuous fun U => lam * su2Im ((V e)⁻¹ * B U e) a :=
    csmul lam ((continuous_su2Im a).comp (continuous_const.mul ((continuous_apply e).comp hB)))
  have cf : Continuous fun U => F U - c := hF.sub continuous_const
  have e1 : (fun U => (F U - c) * (lam * su2Im ((V e)⁻¹ * B U e) a - d)) = fun U =>
      (F U - c) * (lam * su2Im ((V e)⁻¹ * B U e) a) - d * (F U - c) := funext fun _ => by ring
  rw [e1, (cond β lam hB V).sub (cmul cf cg) (csmul d cf), (cond β lam hB V).smul,
    (cond β lam hB V).sub hF continuous_const, cond_one]
  simp [c]

/-- **The whole coarse gradient.** If for every direction field `ξ` there is a flux of energy at
most `A |ξ|²` and squared defect at most `R |ξ|²`, then the full coarse gradient obeys the bound
with the same constant `(√A + √(R / γ))²`, whatever the number of coarse links. -/
theorem cond_full_gradient_bound {β lam : ℝ} {B : Fine L T → Config4 L T} (hB : Continuous B)
    (V : Config4 L T) {XS : Link4 (2 * L) (2 * T) → Fin 3 → Fine L T → ℝ}
    (hS : ∀ e b, HasLinkLeftDeriv e b (tot β lam B V) (XS e b))
    {F : Fine L T → ℝ} {XF : Link4 (2 * L) (2 * T) → Fin 3 → Fine L T → ℝ}
    (hF : ∀ e b, HasLinkLeftDeriv e b F (XF e b))
    {γ A R : ℝ} (hγ : 0 < γ) (hA : 0 ≤ A) (hR : 0 ≤ R)
    (gap : condWilsonVar4 β lam B V F ≤
      (1 / γ) * condWilsonExpect4 β lam B V fun U => ∑ e, ∑ b, XF e b U ^ 2)
    (family : ∀ ξ : Link4 L T → Fin 3 → ℝ,
      ∃ W XW : Link4 (2 * L) (2 * T) → Fin 3 → Fine L T → ℝ,
        (∀ e b, HasLinkLeftDeriv e b (W e b) (XW e b)) ∧
        condWilsonExpect4 β lam B V (fun U => ∑ e, ∑ b, W e b U ^ 2) ≤ A * ∑ e, ∑ a, ξ e a ^ 2 ∧
        condWilsonExpect4 β lam B V (fun U => (source lam B V ξ U - wdiv XS W XW U) ^ 2) ≤
          R * ∑ e, ∑ a, ξ e a ^ 2) :
    ∑ e, ∑ a, deriv (fun s =>
        condWilsonExpect4 β lam B (Function.update V e (V e * su2ExpAxis a s)) F) 0 ^ 2 ≤
      (√A + √(R / γ)) ^ 2 * condWilsonExpect4 β lam B V fun U => ∑ e, ∑ b, XF e b U ^ 2 := by
  have cF := (hF (0, 0) 0).1
  set D := condWilsonExpect4 β lam B V fun U => ∑ e, ∑ b, XF e b U ^ 2
  have hD : 0 ≤ D := by
    simp only [D, ← cond_E β lam hB]
    exact (cond β lam hB V).nonneg fun _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _
  set ξ : Link4 L T → Fin 3 → ℝ := fun e a => deriv (fun s =>
    condWilsonExpect4 β lam B (Function.update V e (V e * su2ExpAxis a s)) F) 0 with hξ
  change ∑ e, ∑ a, ξ e a ^ 2 ≤ _
  obtain ⟨W, XW, hW, h1, h2⟩ := family ξ
  set s := ∑ e, ∑ a, ξ e a ^ 2
  have hs : 0 ≤ s := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have b := cond_flux_bound hB V hS hF hW ξ hγ gap
  have key : deriv (fun s => condWilsonExpect4 β lam B (move V ξ s) F) 0 = s := by
    rw [(cond_deriv β lam hB V ξ cF).deriv]
    set c := (cond β lam hB V).E F
    have cg : ∀ i : Link4 L T × Fin 3, Continuous fun U =>
        ξ i.1 i.2 * ((F U - c) * (lam * su2Im ((V i.1)⁻¹ * B U i.1) i.2)) := fun i =>
      csmul _ (cmul (cF.sub continuous_const) (csmul lam ((continuous_su2Im i.2).comp
        (continuous_const.mul ((continuous_apply i.1).comp hB)))))
    have e1 : (fun U => (F U - c) * source lam B V ξ U) = fun U =>
        ∑ i : Link4 L T × Fin 3,
          ξ i.1 i.2 * ((F U - c) * (lam * su2Im ((V i.1)⁻¹ * B U i.1) i.2)) := by
      funext U
      unfold source
      refine Eq.trans ?_ (Fintype.sum_prod_type (fun i : Link4 L T × Fin 3 =>
        ξ i.1 i.2 * ((F U - c) * (lam * su2Im ((V i.1)⁻¹ * B U i.1) i.2)))).symm
      rw [← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [e1, (cond β lam hB V).sum _ cg]
    refine (Fintype.sum_prod_type _).trans ?_
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun a _ => ?_
    rw [(cond β lam hB V).smul, ← single_deriv hB V cF e a, sq]
  rw [key] at b
  have le : (√(condWilsonExpect4 β lam B V fun U => ∑ e, ∑ b, W e b U ^ 2) +
      √(condWilsonExpect4 β lam B V (fun U => (source lam B V ξ U - wdiv XS W XW U) ^ 2) / γ)) ^ 2 ≤
      (√A + √(R / γ)) ^ 2 * s := by
    have l1 := Real.sqrt_le_sqrt h1
    have l2 := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right h2 hγ.le)
    rw [Real.sqrt_mul hA] at l1
    rw [mul_div_right_comm, Real.sqrt_mul (div_nonneg hR hγ.le)] at l2
    calc _ ≤ (√A * √s + √(R / γ) * √s) ^ 2 := pow_le_pow_left₀ (by positivity) (add_le_add l1 l2) 2
      _ = (√A + √(R / γ)) ^ 2 * √s ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt hs]
  have b2 := b.trans (mul_le_mul_of_nonneg_right le hD)
  rcases hs.eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · refine le_of_mul_le_mul_left ?_ h0
    calc s * s = s ^ 2 := by ring
      _ ≤ _ := b2
      _ = _ := by ring

/-! ### The action is smooth, so `hS` above is never an extra assumption -/

/-- `f` is `C¹` along link `e` and axis `b`. -/
def Smooth (e : Link4 L T) (b : Fin 3) (f : Config4 L T → ℝ) : Prop :=
  ∃ X, HasLinkLeftDeriv e b f X

namespace Smooth

variable {e : Link4 L T} {b : Fin 3} {f g : Config4 L T → ℝ}

lemma const (c : ℝ) : Smooth e b fun _ => c :=
  ⟨fun _ => 0, continuous_const, continuous_const, fun _ _ => hasDerivAt_const _ _⟩

lemma add (hf : Smooth e b f) (hg : Smooth e b g) : Smooth e b fun U => f U + g U := by
  obtain ⟨X, h⟩ := hf
  obtain ⟨Y, k⟩ := hg
  exact ⟨fun U => X U + Y U, h.1.add k.1, h.2.1.add k.2.1, fun U t => (h.2.2 U t).add (k.2.2 U t)⟩

lemma mul (hf : Smooth e b f) (hg : Smooth e b g) : Smooth e b fun U => f U * g U := by
  obtain ⟨X, h⟩ := hf
  obtain ⟨Y, k⟩ := hg
  exact ⟨fun U => X U * g U + f U * Y U, h.1.mul k.1, (h.2.1.mul k.1).add (h.1.mul k.2.1),
    fun U t => (h.2.2 U t).mul (k.2.2 U t)⟩

lemma neg (hf : Smooth e b f) : Smooth e b fun U => -f U := by
  simpa using (const (-1)).mul hf

lemma sub (hf : Smooth e b f) (hg : Smooth e b g) : Smooth e b fun U => f U - g U := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

lemma sum {ι : Type*} (s : Finset ι) {f : ι → Config4 L T → ℝ} (h : ∀ i, Smooth e b (f i)) :
    Smooth e b fun U => ∑ i ∈ s, f i U := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | insert i s hi ih => simp_rw [Finset.sum_insert hi]; exact (h i).add ih

lemma coord (e' : Link4 L T) (i : Fin 4) : Smooth e b fun U => (U e').1 i := by
  have c : ∀ j, Continuous fun U : Config4 L T => (U e').1 j := fun j =>
    (continuous_su2_coord j).comp (continuous_apply e')
  by_cases h : e' = e
  · subst h
    have k := hasSU2LeftDeriv_coord b i
    refine ⟨fun U => su2CoordLeftDeriv b i (U e'), c i, k.2.1.comp (continuous_apply e'),
      fun U t => ?_⟩
    simpa only [Function.update_self] using k.2.2 (U e') t
  · refine ⟨fun _ => 0, c i, continuous_const, fun U t => ?_⟩
    simpa only [Function.update_of_ne h] using hasDerivAt_const t ((U e').1 i)

/-- Every quaternion coordinate of `g` is `C¹`. -/
def Quat (e : Link4 L T) (b : Fin 3) (g : Config4 L T → SU2) : Prop :=
  ∀ i, Smooth e b fun U => (g U).1 i

lemma qlink (e' : Link4 L T) : Quat e b fun U => U e' := coord e'

lemma qconst (v : SU2) : Quat e b fun _ => v := fun i => const (v.1 i)

lemma qmul {g h : Config4 L T → SU2} (hg : Quat e b g) (hh : Quat e b h) :
    Quat e b fun U => g U * h U := by
  intro i
  fin_cases i
  · exact (((hg 0).mul (hh 0)).sub ((hg 1).mul (hh 1))).sub ((hg 2).mul (hh 2)) |>.sub
      ((hg 3).mul (hh 3))
  · exact (((hg 0).mul (hh 1)).add ((hg 1).mul (hh 0))).add ((hg 2).mul (hh 3)) |>.sub
      ((hg 3).mul (hh 2))
  · exact (((hg 0).mul (hh 2)).sub ((hg 1).mul (hh 3))).add ((hg 2).mul (hh 0)) |>.add
      ((hg 3).mul (hh 1))
  · exact (((hg 0).mul (hh 3)).add ((hg 1).mul (hh 2))).sub ((hg 2).mul (hh 1)) |>.add
      ((hg 3).mul (hh 0))

lemma qinv {g : Config4 L T → SU2} (hg : Quat e b g) : Quat e b fun U => (g U)⁻¹ := by
  intro i
  fin_cases i
  exacts [hg 0, (hg 1).neg, (hg 2).neg, (hg 3).neg]

end Smooth

/-- The conditional action with straight two-link blocking is `C¹` along every link and axis. -/
theorem tot_smooth (β lam : ℝ) (V : Config4 L T) :
    ∃ XS : Link4 (2 * L) (2 * T) → Fin 3 → Fine L T → ℝ,
      ∀ e b, HasLinkLeftDeriv e b (tot β lam coarseStraightMap4 V) (XS e b) := by
  have h : ∀ e b, Smooth e b (tot β lam (coarseStraightMap4 (L := L) (T := T)) V) := fun e b => by
    refine Smooth.sub (Smooth.neg ?_) ?_
    · unfold wilsonAction4
      refine (Smooth.const β).mul (Smooth.sum _ fun x => Smooth.sum _ fun p => ?_)
      exact Smooth.qmul (Smooth.qmul (Smooth.qmul (Smooth.qlink _) (Smooth.qlink _))
        (Smooth.qinv (Smooth.qlink _))) (Smooth.qinv (Smooth.qlink _)) 0
    · refine (Smooth.const lam).mul (Smooth.sum _ fun c => ?_)
      exact Smooth.qmul (Smooth.qconst _) (Smooth.qmul (Smooth.qlink _) (Smooth.qlink _)) 0
  choose XS hX using h
  exact ⟨XS, hX⟩

end Block

end YMMassGap.ScaleAnomaly.CoarseFlux
