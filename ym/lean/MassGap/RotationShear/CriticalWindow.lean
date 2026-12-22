module

public import MassGap.Final
public import MassGap.Vacuum.Force
public import MassGap.Vacuum.Assembly.Spacing

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set MeasureTheory Filter Topology Real
open Gromov.Quantum.Transfer
open YMMassGap.ContinuumTarget YMMassGap.Bending YMMassGap.Response
open YMMassGap.Vacuum YMMassGap.Vacuum.Assembly
open scoped RealInnerProductSpace

namespace YMMassGap.RotationShear

def fourth (S : Spectrum) (t : ℝ) : ℝ :=
  ∫ E, E ^ 4 * exp (-t * E) ∂S.μ

private lemma pow4_mul_exp_le {c E : ℝ} (hc : 0 < c) (hE : 0 ≤ E) :
    E ^ 4 * exp (-c * E) ≤ (4 / (exp 1 * c)) ^ 4 := by
  have hu : 0 ≤ c * E / 4 := by positivity
  have h1 : c * E / 4 ≤ exp (c * E / 4 - 1) := by
    linarith [add_one_le_exp (c * E / 4 - 1)]
  have h2 : (c * E / 4) ^ 4 ≤ exp (c * E / 4 - 1) ^ 4 :=
    pow_le_pow_left₀ hu h1 4
  have hexp : exp (c * E / 4 - 1) ^ 4 = exp (c * E) / exp 1 ^ 4 := by
    rw [← exp_natCast_mul, ← exp_natCast_mul, ← exp_sub]
    congr 1; norm_num; ring
  rw [hexp] at h2
  have h3 : (c * E / 4) ^ 4 * exp (-c * E) ≤ (exp (c * E) / exp 1 ^ 4) * exp (-c * E) :=
    mul_le_mul_of_nonneg_right h2 (exp_pos _).le
  have hcancel : (exp (c * E) / exp 1 ^ 4) * exp (-c * E) = 1 / exp 1 ^ 4 := by
    rw [div_mul_eq_mul_div, ← exp_add, show c * E + -c * E = 0 by ring, exp_zero]
  rw [hcancel] at h3
  have hc4 : 0 < (c / 4) ^ 4 := by positivity
  have hrew : E ^ 4 * exp (-c * E) = ((c * E / 4) ^ 4 * exp (-c * E)) / (c / 4) ^ 4 := by
    field_simp [hc.ne']
  rw [hrew]
  calc
    ((c * E / 4) ^ 4 * exp (-c * E)) / (c / 4) ^ 4
        ≤ (1 / exp 1 ^ 4) / (c / 4) ^ 4 := div_le_div_of_nonneg_right h3 hc4.le
    _ = (4 / (exp 1 * c)) ^ 4 := by
      have he1 : exp 1 ≠ 0 := (exp_pos 1).ne'
      field_simp [hc.ne', he1]

theorem fourth_integrable (S : Spectrum) {t : ℝ} (ht : S.cut < t) :
    Integrable (fun E => E ^ 4 * exp (-t * E)) S.μ := by
  obtain ⟨a, ha, hat⟩ := exists_between ht
  have hc : 0 < t - a := sub_pos.mpr hat
  refine ((S.finite a ha).const_mul ((4 / (exp 1 * (t - a))) ^ 4)).mono'
    (by fun_prop : Continuous (fun E : ℝ => E ^ 4 * exp (-t * E))).aestronglyMeasurable ?_
  filter_upwards [S.lower] with E hE
  have hE0 : 0 ≤ E := S.nonneg.trans hE
  rw [Real.norm_of_nonneg (by positivity)]
  have heq : E ^ 4 * exp (-t * E) = (E ^ 4 * exp (-(t - a) * E)) * exp (-a * E) := by
    rw [mul_assoc, ← exp_add]; congr 2; ring
  rw [heq]
  exact mul_le_mul_of_nonneg_right (pow4_mul_exp_le hc hE0) (exp_pos _).le

theorem fourth_nonneg (S : Spectrum) {t : ℝ} : 0 ≤ fourth S t := by
  unfold fourth
  refine integral_nonneg_of_ae ?_
  filter_upwards [S.lower] with E hE
  have hE0 : 0 ≤ E := S.nonneg.trans hE
  positivity

theorem fourth_le (S : Spectrum) {a t : ℝ} (ha : S.cut < a) (hat : a < t) :
    fourth S t ≤ (4 / (exp 1 * (t - a))) ^ 4 * S.D a := by
  have hc : 0 < t - a := sub_pos.mpr hat
  unfold fourth Spectrum.D
  rw [← integral_const_mul]
  refine integral_mono_ae (fourth_integrable S (ha.trans hat))
    ((S.finite a ha).const_mul _) ?_
  filter_upwards [S.lower] with E hE
  have hE0 : 0 ≤ E := S.nonneg.trans hE
  have heq : E ^ 4 * exp (-t * E) = (E ^ 4 * exp (-(t - a) * E)) * exp (-a * E) := by
    rw [mul_assoc, ← exp_add]; congr 2; ring
  rw [heq]
  exact mul_le_mul_of_nonneg_right (pow4_mul_exp_le hc hE0) (exp_pos _).le

theorem fourth_ratio_eventually_bdd {A : ℕ → Spectrum} {S : Spectrum}
    (R : Refinement A S) {t : ℝ} (ht : S.cut < t) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in atTop, fourth (A n) t / (A n).D t ≤ B := by
  obtain ⟨a, ha, hat⟩ := exists_between ht
  let C : ℝ := (4 / (exp 1 * (t - a))) ^ 4
  have hC : 0 < C := by
    have : 0 < t - a := sub_pos.mpr hat
    positivity
  have hlim : Tendsto (fun n => (A n).D a / (A n).D t) atTop (𝓝 (S.D a / S.D t)) :=
    (R.corr a ha).div (R.corr t ht) (S.pos ht).ne'
  refine ⟨C * (S.D a / S.D t + 1), by
    have hda : 0 < S.D a := S.pos ha
    have hdt : 0 < S.D t := S.pos ht
    positivity, ?_⟩
  filter_upwards [hlim.eventually_lt_const (lt_add_one (S.D a / S.D t))] with n hn
  have hna : (A n).cut < a := (R.cut n).trans_lt ha
  have hnt : (A n).cut < t := (R.cut n).trans_lt ht
  have hle := fourth_le (A n) hna hat
  have hdt : 0 < (A n).D t := (A n).pos hnt
  calc
    fourth (A n) t / (A n).D t
        ≤ C * (A n).D a / (A n).D t := div_le_div_of_nonneg_right hle hdt.le
    _ = C * ((A n).D a / (A n).D t) := by rw [mul_div_assoc]
    _ ≤ C * (S.D a / S.D t + 1) := mul_le_mul_of_nonneg_left hn.le hC.le

theorem third_deriv (S : Spectrum) {t : ℝ} (ht : S.cut < t) :
    HasDerivAt (second S) (-third S t) t := by
  obtain ⟨a, ha, hat⟩ := exists_between ht
  let b := (t - a) / 2
  have hb : 0 < b := by unfold b; linarith
  let F : ℝ → ℝ → ℝ := fun x E => E * (E * exp (-x * E))
  let G : ℝ → ℝ → ℝ := fun x E => -(E * (E * (E * exp (-x * E))))
  have hi := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := S.μ) (F := F) (F' := G) (Ioi_mem_nhds (show a + b < t by unfold b; linarith))
    (Eventually.of_forall fun x =>
      (show Continuous (F x) by unfold F; fun_prop).aestronglyMeasurable)
    (second_deriv S ht).1
    (show Continuous (G t) by unfold G; fun_prop).aestronglyMeasurable
    (bound := fun E => (E * (E * exp (-a * E))) / b) (by
      filter_upwards [S.lower] with E hE
      intro x hx
      have h0 : 0 ≤ E := S.nonneg.trans hE
      have hx' : a + b < x := hx
      rw [show G x E = -(E * (E * (E * exp (-x * E)))) from rfl,
        norm_neg, Real.norm_of_nonneg (by positivity), le_div_iff₀ hb]
      have h1 : b * E ≤ exp (b * E) := by linarith only [add_one_le_exp (b * E)]
      have h2 : exp (b * E) * exp (-x * E) ≤ exp (-a * E) := by
        rw [← exp_add, exp_le_exp]; nlinarith
      have h3 : (b * E) * exp (-x * E) ≤ exp (-a * E) :=
        (mul_le_mul_of_nonneg_right h1 (exp_pos _).le).trans h2
      have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ E * E by positivity)
      linarith only [h4])
    ((second_deriv S ha).1.div_const b)
    (Eventually.of_forall fun E x _ => by
      have harg : HasDerivAt (fun y : ℝ => -y * E) (-E) x := by
        simpa using (hasDerivAt_id' x).neg.mul_const E
      have hm := (harg.exp.const_mul E).const_mul E
      convert hm using 1
      unfold G; ring)
  have hneg : ∫ E, G t E ∂S.μ = -third S t := by
    unfold G third
    rw [integral_neg]
  have hres := hi.2
  rw [hneg] at hres
  exact hres

theorem third_anti (S : Spectrum) {x y : ℝ} (hx : S.cut < x) (hxy : x ≤ y) :
    third S y ≤ third S x := by
  unfold third
  refine integral_mono_ae (third_integrable S (hx.trans_le hxy)) (third_integrable S hx) ?_
  filter_upwards [S.lower] with E hE
  have hE0 : 0 ≤ E := S.nonneg.trans hE
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith)) hE0) hE0) hE0

theorem third_convergence {A : ℕ → Spectrum} {S : Spectrum}
    (R : Refinement A S) {t : ℝ} (ht : S.cut < t) :
    Tendsto (fun n => third (A n) t) atTop (𝓝 (third S t)) :=
  Response.derivative_limit (F := fun n => second (A n)) (G := fun n => third (A n))
    ht (third_deriv S ht) (fun _ hs => second_convergence R hs)
    (fun n _ hs => third_deriv (A n) ((R.cut n).trans_lt hs))
    (fun n _ _ hx hxy => third_anti (A n) ((R.cut n).trans_lt hx) hxy)

theorem third_ratio_convergence {A : ℕ → Spectrum} {S : Spectrum}
    (R : Refinement A S) {t : ℝ} (ht : S.cut < t) :
    Tendsto (fun n => third (A n) t / (A n).D t) atTop (𝓝 (third S t / S.D t)) :=
  (third_convergence R ht).div (R.corr t ht) (S.pos ht).ne'

theorem weightedLaw_excited {S : Spectrum} (live : S.Excited) :
    (Crossing.weightedLaw S live).Excited :=
  (withDensity_absolutelyContinuous _ _).ae_le live

theorem third_div_N_tendsto {S : Spectrum} (live : S.Excited) :
    Tendsto (fun t => third S t / S.N t) atTop (𝓝 (S.edge ^ 2)) := by
  let W := Crossing.weightedLaw S live
  have hW_live : W.Excited := weightedLaw_excited live
  have hW_edge : Tendsto (fun t => second W t / W.N t) atTop (𝓝 S.edge) :=
    Crossing.edge_limit hW_live
  have hS_edge : Tendsto (fun t => second S t / S.N t) atTop (𝓝 S.edge) :=
    Crossing.edge_limit live
  have hprod := hW_edge.mul hS_edge
  rw [← sq] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop S.cut] with t ht
  have hWN : W.N t = second S t := by
    change ∫ E, E * exp (-t * E) ∂(Crossing.weightedLaw S live).μ = _
    rw [Crossing.weighted_integral live]
    rfl
  have hW2 : second W t = third S t := by
    change ∫ E, E * (E * exp (-t * E)) ∂(Crossing.weightedLaw S live).μ = _
    rw [Crossing.weighted_integral live]
    rfl
  have h2pos : 0 < second S t := second_pos_of_excited S live ht
  rw [hW2, hWN, div_mul_div_cancel₀ h2pos.ne']

theorem phi_le_cube_div_three {z : ℝ} (hz : 0 ≤ z) :
    z - (3 / 2 - 2 * exp (-z) + exp (-(2 * z)) / 2) ≤ z ^ 3 / 3 := by
  let f : ℝ → ℝ := fun x => x ^ 3 / 3 - (x - (3 / 2 - 2 * exp (-x) + exp (-(2 * x)) / 2))
  have hderiv : ∀ x : ℝ, HasDerivAt f (x ^ 2 - (1 - exp (-x)) ^ 2) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => y ^ 3 / 3) (x ^ 2) x := by
      have hp := (hasDerivAt_pow 3 x).div_const (3 : ℝ)
      convert hp using 1; ring
    have h2 : HasDerivAt (fun y : ℝ => exp (-y)) (-exp (-x)) x := by
      have harg : HasDerivAt (fun y : ℝ => -y) (-1) x := (hasDerivAt_id' x).neg
      simpa using harg.exp
    have h3 : HasDerivAt (fun y : ℝ => exp (-(2 * y))) (-2 * exp (-(2 * x))) x := by
      have harg : HasDerivAt (fun y : ℝ => -(2 * y)) (-2) x := by
        have hm := (hasDerivAt_id' x).const_mul (-2 : ℝ)
        have hfun : (fun y : ℝ => -2 * y) = fun y => -(2 * y) := by ext y; ring
        rw [hfun] at hm
        simpa using hm
      simpa [mul_comm] using harg.exp
    have hphi : HasDerivAt (fun y : ℝ => y - (3 / 2 - 2 * exp (-y) + exp (-(2 * y)) / 2))
        ((1 - exp (-x)) ^ 2) x := by
      have ha := (hasDerivAt_id x).sub
        (((hasDerivAt_const x (3 / 2 : ℝ)).sub (h2.const_mul 2)).add (h3.div_const 2))
      have heq : 1 - (0 - 2 * -exp (-x) + -2 * exp (-(2 * x)) / 2) = (1 - exp (-x)) ^ 2 := by
        have he2 : exp (-(2 * x)) = exp (-x) ^ 2 := by
          rw [sq, ← exp_add]; congr 1; ring
        rw [he2]; ring
      rwa [heq] at ha
    exact h1.sub hphi
  have hmono : MonotoneOn f (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
      (fun x _ => (hderiv x).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [interior_Ici] at hx
    rw [(hderiv x).deriv]
    have h1 : 1 - x ≤ exp (-x) := by linarith [add_one_le_exp (-x)]
    have h2 : exp (-x) ≤ 1 := exp_le_one_iff.mpr (by linarith [hx.le])
    nlinarith [sq_nonneg (x - (1 - exp (-x)))]
  have hf0 : f 0 = 0 := by simp [f]; ring
  have hle : f 0 ≤ f z := hmono (show (0 : ℝ) ∈ Ici 0 from le_rfl) hz hz
  rw [hf0] at hle
  dsimp only [f] at hle
  linarith

theorem trial_gap_upper_cubic (S : Spectrum) {t h : ℝ} (ht : S.cut < t) (hh : 0 < h) :
    S.M t - Feedback.trial S t h / h ≤ (h ^ 2 / 3) * (third S t / S.D t) := by
  have hD : 0 < S.D t := S.pos ht
  have h0 := S.finite t ht
  have h1 := S.finite (t + h) (by linarith)
  have h2 := S.finite (t + 2 * h) (by linarith)
  have hi1 : Integrable (fun E => h * (E * exp (-t * E)) - (3 / 2 : ℝ) * exp (-t * E)) S.μ :=
    ((S.moment ht).const_mul h).sub (h0.const_mul (3 / 2 : ℝ))
  have hi2 : Integrable (fun E => (h * (E * exp (-t * E)) - (3 / 2 : ℝ) * exp (-t * E)) +
      2 * exp (-(t + h) * E)) S.μ := hi1.add (h1.const_mul (2 : ℝ))
  have hphi_eq_fun : (fun E => (h * E - (3 / 2 - 2 * exp (-(h * E)) + exp (-(2 * (h * E))) / 2)) *
        exp (-t * E)) =
      fun E => ((h * (E * exp (-t * E)) - (3 / 2 : ℝ) * exp (-t * E)) +
        2 * exp (-(t + h) * E)) - (1 / 2 : ℝ) * exp (-(t + 2 * h) * E) := by
    ext E
    have e1 : exp (-(t + h) * E) = exp (-(h * E)) * exp (-t * E) := by
      rw [← exp_add]; congr 1; ring
    have e2 : exp (-(t + 2 * h) * E) = exp (-(2 * (h * E))) * exp (-t * E) := by
      rw [← exp_add]; congr 1; ring
    rw [e1, e2]; ring
  have hphi_int : Integrable (fun E => (h * E - (3 / 2 - 2 * exp (-(h * E)) +
      exp (-(2 * (h * E))) / 2)) * exp (-t * E)) S.μ := by
    rw [hphi_eq_fun]; exact hi2.sub (h2.const_mul (1 / 2 : ℝ))
  have hphi_eq : ∫ E, (h * E - (3 / 2 - 2 * exp (-(h * E)) + exp (-(2 * (h * E))) / 2)) *
        exp (-t * E) ∂S.μ =
      h * S.N t - (3 / 2 * S.D t - 2 * S.D (t + h) + S.D (t + 2 * h) / 2) := by
    rw [hphi_eq_fun, integral_sub hi2 (h2.const_mul (1 / 2 : ℝ)),
      integral_add hi1 (h1.const_mul (2 : ℝ)),
      integral_sub ((S.moment ht).const_mul h) (h0.const_mul (3 / 2 : ℝ)),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
    unfold Spectrum.D Spectrum.N
    ring
  have hint_le : ∫ E, (h * E - (3 / 2 - 2 * exp (-(h * E)) + exp (-(2 * (h * E))) / 2)) *
        exp (-t * E) ∂S.μ ≤ (h ^ 3 / 3) * third S t := by
    unfold third
    rw [← integral_const_mul]
    refine integral_mono_ae hphi_int ((third_integrable S ht).const_mul (h ^ 3 / 3)) ?_
    filter_upwards [S.lower] with E hE
    have hE0 : 0 ≤ E := S.nonneg.trans hE
    have hle := mul_le_mul_of_nonneg_right (phi_le_cube_div_three (mul_nonneg hh.le hE0))
      (exp_pos (-t * E)).le
    refine hle.trans (le_of_eq ?_)
    ring
  rw [hphi_eq] at hint_le
  have hdiv := div_le_div_of_nonneg_right hint_le (mul_pos hh hD).le
  have hlhs : (h * S.N t - (3 / 2 * S.D t - 2 * S.D (t + h) + S.D (t + 2 * h) / 2)) /
      (h * S.D t) = S.M t - Feedback.trial S t h / h := by
    unfold Feedback.trial Feedback.tilted Spectrum.M
    field_simp [hh.ne', hD.ne']
  have hrhs : (h ^ 3 / 3) * third S t / (h * S.D t) = (h ^ 2 / 3) * (third S t / S.D t) := by
    field_simp [hh.ne', hD.ne']
  rwa [hlhs, hrhs] at hdiv

structure SemigroupPrediction (S : Spectrum) (t : ℝ) extends Prediction S t where
  triple : ∀ h > 0, Feedback.tilted S t (3 * h) = ⟪x, U h (U h (U h x))⟫
  quad : ∀ h > 0, Feedback.tilted S t (4 * h) = ⟪x, U h (U h (U h (U h x)))⟫

namespace SemigroupPrediction

theorem second_diff_norm_sq {S : Spectrum} {t h : ℝ} (P : SemigroupPrediction S t)
    (ht : S.cut < t) (hh : 0 < h) :
    ‖P.x - (2 : ℝ) • P.U h P.x + P.U h (P.U h P.x)‖ ^ 2 ≤ h ^ 4 * (fourth S t / S.D t) := by
  let T := P.U h
  have hB := P.block h hh
  have hnorm_id : ‖P.x - (2 : ℝ) • T P.x + T (T P.x)‖ ^ 2 =
      1 - 4 * Feedback.tilted S t h + 6 * Feedback.tilted S t (2 * h) -
      4 * Feedback.tilted S t (3 * h) + Feedback.tilted S t (4 * h) := by
    have h1 : ⟪P.x, T P.x⟫ = Feedback.tilted S t h := (P.single h hh).symm
    have h1' : ⟪T P.x, P.x⟫ = Feedback.tilted S t h := by rw [real_inner_comm, h1]
    have h2 : ⟪P.x, T (T P.x)⟫ = Feedback.tilted S t (2 * h) := (P.twice h hh).symm
    have h2' : ⟪T (T P.x), P.x⟫ = Feedback.tilted S t (2 * h) := by rw [real_inner_comm, h2]
    have h3 : ⟪P.x, T (T (T P.x))⟫ = Feedback.tilted S t (3 * h) := (P.triple h hh).symm
    have h4 : ⟪P.x, T (T (T (T P.x)))⟫ = Feedback.tilted S t (4 * h) := (P.quad h hh).symm
    have hs1 : ⟪T P.x, T P.x⟫ = Feedback.tilted S t (2 * h) := by rw [hB.symm, h2]
    have hs2 : ⟪T P.x, T (T P.x)⟫ = Feedback.tilted S t (3 * h) := by rw [hB.symm, h3]
    have hs2' : ⟪T (T P.x), T P.x⟫ = Feedback.tilted S t (3 * h) := by rw [real_inner_comm, hs2]
    have hs3 : ⟪T (T P.x), T (T P.x)⟫ = Feedback.tilted S t (4 * h) := by
      rw [hB.symm, hB.symm, h4]
    have hxx : ⟪P.x, P.x⟫ = 1 := by rw [real_inner_self_eq_norm_sq, P.unit]; norm_num
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, hxx, h1, h1', h2, h2', hs1, hs2, hs2', hs3]
    ring
  rw [hnorm_id]
  have hD : 0 < S.D t := S.pos ht
  have hf0 := S.finite t ht
  have hf1 := S.finite (t + h) (by linarith)
  have hf2 := S.finite (t + 2 * h) (by linarith)
  have hf3 := S.finite (t + 3 * h) (by linarith)
  have hf4 := S.finite (t + 4 * h) (by linarith)
  have hcomb_eq : (fun E => (1 - exp (-(h * E))) ^ 4 * exp (-t * E)) =
      fun E => (((exp (-t * E) - 4 * exp (-(t + h) * E)) + 6 * exp (-(t + 2 * h) * E)) -
        4 * exp (-(t + 3 * h) * E)) + exp (-(t + 4 * h) * E) := by
    ext E
    have e1 : exp (-(t + h) * E) = exp (-(h * E)) * exp (-t * E) := by
      rw [← exp_add]; congr 1; ring
    have e2 : exp (-(t + 2 * h) * E) = exp (-(h * E)) ^ 2 * exp (-t * E) := by
      rw [← exp_natCast_mul, ← exp_add]; congr 1; push_cast; ring
    have e3 : exp (-(t + 3 * h) * E) = exp (-(h * E)) ^ 3 * exp (-t * E) := by
      rw [← exp_natCast_mul, ← exp_add]; congr 1; push_cast; ring
    have e4 : exp (-(t + 4 * h) * E) = exp (-(h * E)) ^ 4 * exp (-t * E) := by
      rw [← exp_natCast_mul, ← exp_add]; congr 1; push_cast; ring
    rw [e1, e2, e3, e4]; ring
  have hiA : Integrable (fun E => exp (-t * E) - 4 * exp (-(t + h) * E)) S.μ :=
    hf0.sub (hf1.const_mul 4)
  have hiB : Integrable (fun E => (exp (-t * E) - 4 * exp (-(t + h) * E)) +
      6 * exp (-(t + 2 * h) * E)) S.μ := hiA.add (hf2.const_mul 6)
  have hiC : Integrable (fun E => ((exp (-t * E) - 4 * exp (-(t + h) * E)) +
      6 * exp (-(t + 2 * h) * E)) - 4 * exp (-(t + 3 * h) * E)) S.μ :=
    hiB.sub (hf3.const_mul 4)
  have hcomb_int : Integrable (fun E => (1 - exp (-(h * E))) ^ 4 * exp (-t * E)) S.μ := by
    rw [hcomb_eq]; exact hiC.add hf4
  have hcomb_val : ∫ E, (1 - exp (-(h * E))) ^ 4 * exp (-t * E) ∂S.μ =
      S.D t - 4 * S.D (t + h) + 6 * S.D (t + 2 * h) - 4 * S.D (t + 3 * h) + S.D (t + 4 * h) := by
    rw [hcomb_eq, integral_add hiC hf4, integral_sub hiB (hf3.const_mul 4),
      integral_add hiA (hf2.const_mul 6), integral_sub hf0 (hf1.const_mul 4),
      integral_const_mul, integral_const_mul, integral_const_mul]
    rfl
  have hint_le : ∫ E, (1 - exp (-(h * E))) ^ 4 * exp (-t * E) ∂S.μ ≤ h ^ 4 * fourth S t := by
    unfold fourth
    rw [← integral_const_mul]
    refine integral_mono_ae hcomb_int ((fourth_integrable S ht).const_mul (h ^ 4)) ?_
    filter_upwards [S.lower] with E hE
    have hE0 : 0 ≤ E := S.nonneg.trans hE
    have h1 : 0 ≤ 1 - exp (-(h * E)) :=
      sub_nonneg.mpr (exp_le_one_iff.mpr (by nlinarith))
    have h2 : 1 - exp (-(h * E)) ≤ h * E := by
      linarith [add_one_le_exp (-(h * E))]
    have h4p : (1 - exp (-(h * E))) ^ 4 ≤ (h * E) ^ 4 := pow_le_pow_left₀ h1 h2 4
    have hmul := mul_le_mul_of_nonneg_right h4p (exp_pos (-t * E)).le
    refine hmul.trans (le_of_eq ?_)
    ring
  rw [hcomb_val] at hint_le
  have hdiv := div_le_div_of_nonneg_right hint_le hD.le
  have hlhs : (S.D t - 4 * S.D (t + h) + 6 * S.D (t + 2 * h) - 4 * S.D (t + 3 * h) +
        S.D (t + 4 * h)) / S.D t =
      1 - 4 * Feedback.tilted S t h + 6 * Feedback.tilted S t (2 * h) -
      4 * Feedback.tilted S t (3 * h) + Feedback.tilted S t (4 * h) := by
    unfold Feedback.tilted
    field_simp [hD.ne']
  have hrhs : h ^ 4 * fourth S t / S.D t = h ^ 4 * (fourth S t / S.D t) := by ring
  rwa [hlhs, hrhs] at hdiv

theorem gap_upper_quadratic {S : Spectrum} {t h : ℝ} (P : SemigroupPrediction S t)
    (ht : S.cut < t) (hh : 0 < h) :
    S.M t - P.toPrediction.rate h ≤
      (h ^ 2 / 3) * (third S t / S.D t) + (h ^ 3 / 2) * (fourth S t / S.D t) := by
  have hmid_eq : loss (P.U h) P.x ((1 / 2 : ℝ) • P.x) = Feedback.trial S t h := by
    unfold loss Feedback.trial
    have hB := P.block h hh
    have hTx : ⟪P.U h P.x, (1 / 2 : ℝ) • P.x⟫ = (1 / 2 : ℝ) * Feedback.tilted S t h := by
      rw [real_inner_smul_right, real_inner_comm, P.single h hh]
    have hnorm_half : ‖(1 / 2 : ℝ) • P.x‖ ^ 2 = 1 / 4 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), P.unit]
      norm_num
    have hnorm_Thalf : ‖P.U h ((1 / 2 : ℝ) • P.x)‖ ^ 2 = (1 / 4 : ℝ) * Feedback.tilted S t (2 * h) := by
      rw [map_smul, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
        mul_pow, ← real_inner_self_eq_norm_sq, hB.symm, ← P.twice h hh]
      norm_num
    rw [P.unit, hTx, hnorm_half, hnorm_Thalf]
    ring
  have hopt := midpoint_sub_loss_le (P.block h hh) (P.toPrediction.optimal hh)
  rw [hmid_eq] at hopt
  have h2diff := P.second_diff_norm_sq ht hh
  have hopt_div : Feedback.trial S t h / h - P.toPrediction.rate h ≤
      (h ^ 3 / 2) * (fourth S t / S.D t) := by
    unfold Prediction.rate
    rw [← sub_div]
    have hle : Feedback.trial S t h - loss (P.U h) P.x (P.toPrediction.fit h) ≤
        h ^ 4 * (fourth S t / S.D t) / 2 := hopt.trans (div_le_div_of_nonneg_right h2diff (by norm_num))
    have hd := div_le_div_of_nonneg_right hle hh.le
    have hr : h ^ 4 * (fourth S t / S.D t) / 2 / h = (h ^ 3 / 2) * (fourth S t / S.D t) := by
      field_simp [hh.ne']
    rwa [hr] at hd
  linarith [trial_gap_upper_cubic S ht hh, hopt_div]

end SemigroupPrediction

abbrev SemigroupPredictions {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {S : Sector H} (F : Vacuum.Family S) :=
  ∀ x, ∀ hx : x ∈ F.probes, ∀ h : S.center x ≠ 0, ∀ n : ℕ, ∀ t : ℝ, 0 < t →
    SemigroupPrediction ((F.read x hx h).cutoff n) t

def SemigroupPredictions.toPredictions {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {S : Sector H} {F : Vacuum.Family S}
    (p : SemigroupPredictions F) : F.Predictions :=
  fun x hx h n t ht => (p x hx h n t ht).toPrediction

theorem predictionTest_of_semigroup_critical_window {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {S : Sector H} (F : Vacuum.Family S)
    (p : SemigroupPredictions F) {spacing : ℕ → ℝ} {δ α : ℝ}
    (_hδ_nn : 0 ≤ δ) (_hα_nn : 0 ≤ α)
    (hk : Tendsto F.κ atTop atTop)
    (hpos : ∀ᶠ n in atTop, 0 < spacing n ∧ δ ≤ F.κ n / 2)
    (hquad : Tendsto (fun n => F.κ n * spacing n ^ 2) atTop (𝓝 α))
    (hband : ∀ x, ∀ _ : x ∈ F.probes, ∀ h : S.center x ≠ 0,
      δ < (detector S h).edge - (α / 6) * (detector S h).edge ^ 2) :
    F.PredictionTest p.toPredictions spacing δ := by
  have hh0 : Tendsto spacing atTop (𝓝 0) := by
    have hsq0 : Tendsto (fun n => spacing n ^ 2) atTop (𝓝 0) := by
      have hdiv := hquad.div_atTop hk
      refine hdiv.congr' ?_
      filter_upwards [hk.eventually (eventually_gt_atTop 0)] with n hkn
      field_simp [hkn.ne']
    have habs : Tendsto (fun n => |spacing n|) atTop (𝓝 0) := by
      have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq0
      rw [Real.sqrt_zero] at hsqrt
      refine hsqrt.congr' ?_
      filter_upwards with n
      exact Real.sqrt_sq_eq_abs (spacing n)
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa using habs)
  refine ⟨hpos, fun x hx h => ?_⟩
  let E := F.read x hx h
  have hcom : E.κ = F.κ := F.common x hx h
  have hlim_t : Tendsto (fun t => second (detector S h) t / (detector S h).N t -
      (α / 6) * (third (detector S h) t / (detector S h).N t))
      atTop (𝓝 ((detector S h).edge - (α / 6) * (detector S h).edge ^ 2)) :=
    (Crossing.edge_limit (excited S h)).sub
      ((third_div_N_tendsto (excited S h)).const_mul (α / 6))
  have hgap_t : ∀ᶠ t : ℝ in atTop,
      0 < t ∧ δ < second (detector S h) t / (detector S h).N t -
        (α / 6) * (third (detector S h) t / (detector S h).N t) :=
    (eventually_gt_atTop (0 : ℝ)).and (hlim_t.eventually_const_lt (hband x hx h))
  refine hgap_t.frequently.mono ?_
  rintro t ⟨ht, hgt⟩
  refine ⟨ht, ?_⟩
  have hct : (detector S h).cut < t := ht
  have hD : 0 < (detector S h).D t := (detector S h).pos hct
  have hN : 0 < (detector S h).N t := (detector S h).moment_pos (excited S h) hct
  have hM : 0 < (detector S h).M t := div_pos hN hD
  obtain ⟨B4, hB4pos, hB4⟩ := fourth_ratio_eventually_bdd E.refinement hct
  have hnet_lim : Tendsto (fun n => E.net n t - δ * (E.cutoff n).M t) atTop
      (𝓝 (second (detector S h) t / (detector S h).D t - δ * (detector S h).M t)) :=
    (E.net_limit hct).sub ((mean_convergence E.refinement hct).const_mul δ)
  have hcoeff_quad : Tendsto (fun n => (F.κ n / 2 - δ) * (spacing n ^ 2 / 3)) atTop (𝓝 (α / 6)) := by
    have h1 : Tendsto (fun n => F.κ n * spacing n ^ 2 / 6 - δ * spacing n ^ 2 / 3)
        atTop (𝓝 (α / 6 - 0)) := by
      refine (hquad.div_const 6).sub ?_
      have hs0 : Tendsto (fun n => spacing n ^ 2) atTop (𝓝 0) := by
        simpa using hh0.pow 2
      simpa using (hs0.const_mul δ).div_const 3
    rw [sub_zero] at h1
    exact h1.congr fun n => by ring
  have hcoeff_cube : Tendsto (fun n => (F.κ n / 2 - δ) * (spacing n ^ 3 / 2) * B4) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => (F.κ n * spacing n ^ 2) * spacing n / 4 -
        δ * spacing n ^ 3 / 2) atTop (𝓝 (α * 0 / 4 - 0)) := by
      refine ((hquad.mul hh0).div_const 4).sub ?_
      have hc0 : Tendsto (fun n => spacing n ^ 3) atTop (𝓝 0) := by
        simpa using hh0.pow 3
      simpa using (hc0.const_mul δ).div_const 2
    simp only [mul_zero, zero_div, sub_self] at h1
    have h2 := h1.mul_const B4
    rw [zero_mul] at h2
    exact h2.congr fun n => by ring
  have herr_lim : Tendsto (fun n =>
      (F.κ n / 2 - δ) * (spacing n ^ 2 / 3) * (third (E.cutoff n) t / (E.cutoff n).D t) +
      (F.κ n / 2 - δ) * (spacing n ^ 3 / 2) * B4) atTop
      (𝓝 ((α / 6) * (third (detector S h) t / (detector S h).D t))) := by
    have h := (hcoeff_quad.mul (third_ratio_convergence E.refinement hct)).add hcoeff_cube
    simpa only [add_zero] using h
  have hpos_margin : (α / 6) * (third (detector S h) t / (detector S h).D t) <
      second (detector S h) t / (detector S h).D t - δ * (detector S h).M t := by
    have hmul := mul_lt_mul_of_pos_right hgt hM
    have h1 : second (detector S h) t / (detector S h).N t * (detector S h).M t =
        second (detector S h) t / (detector S h).D t := by
      unfold Spectrum.M; field_simp [hD.ne', hN.ne']
    have h2 : third (detector S h) t / (detector S h).N t * (detector S h).M t =
        third (detector S h) t / (detector S h).D t := by
      unfold Spectrum.M; field_simp [hD.ne', hN.ne']
    rw [sub_mul, mul_assoc, h1, h2] at hmul
    linarith
  have hsub_lim := hnet_lim.sub herr_lim
  have hev_pos : ∀ᶠ n in atTop,
      (F.κ n / 2 - δ) * (spacing n ^ 2 / 3) * (third (E.cutoff n) t / (E.cutoff n).D t) +
        (F.κ n / 2 - δ) * (spacing n ^ 3 / 2) * B4 <
      E.net n t - δ * (E.cutoff n).M t := by
    filter_upwards [hsub_lim.eventually_const_lt (sub_pos.mpr hpos_margin)] with n hn
    linarith
  refine Eventually.frequently ?_
  filter_upwards [hpos, hB4, hev_pos] with n ⟨hhn, hδκ⟩ hB4n hlt
  have hcnt : (E.cutoff n).cut < t := (E.refinement.cut n).trans_lt hct
  have hq := (p x hx h n t ht).gap_upper_quadratic hcnt hhn
  have h4le : (spacing n ^ 3 / 2) * (fourth (E.cutoff n) t / (E.cutoff n).D t) ≤
      (spacing n ^ 3 / 2) * B4 :=
    mul_le_mul_of_nonneg_left hB4n (by positivity)
  have hloss : (F.κ n / 2 - δ) * ((E.cutoff n).M t - (p.toPredictions x hx h n t ht).rate (spacing n)) ≤
      (F.κ n / 2 - δ) * (spacing n ^ 2 / 3) * (third (E.cutoff n) t / (E.cutoff n).D t) +
        (F.κ n / 2 - δ) * (spacing n ^ 3 / 2) * B4 := by
    have h1 : (E.cutoff n).M t - (p.toPredictions x hx h n t ht).rate (spacing n) ≤
        (spacing n ^ 2 / 3) * (third (E.cutoff n) t / (E.cutoff n).D t) +
          (spacing n ^ 3 / 2) * B4 := by
      dsimp only [E, SemigroupPredictions.toPredictions] at h4le ⊢
      linarith [hq, h4le]
    have h2 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hδκ)
    linarith
  dsimp only [E, Experiment.net] at hlt ⊢
  rw [congrFun hcom n] at hlt
  linarith

theorem predictionTest_of_survives_of_quad_zero {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {S : Sector H} (F : Vacuum.Family S)
    (p : SemigroupPredictions F) {spacing : ℕ → ℝ} {δ δ' : ℝ}
    (hsurv : F.Survives δ) (hδ'_nn : 0 ≤ δ') (hδ' : δ' < δ)
    (hk : Tendsto F.κ atTop atTop)
    (hpos : ∀ᶠ n in atTop, 0 < spacing n ∧ δ' ≤ F.κ n / 2)
    (hquad : Tendsto (fun n => F.κ n * spacing n ^ 2) atTop (𝓝 0)) :
    F.PredictionTest p.toPredictions spacing δ' := by
  refine predictionTest_of_semigroup_critical_window F p hδ'_nn le_rfl hk hpos hquad ?_
  intro x hx h
  have hedge : δ ≤ (detector S h).edge :=
    ((F.read x hx h).survives_iff (excited S h)).mp (hsurv x hx h)
  linarith

theorem intermediate_window_separates_semigroup_from_adversarial
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : Sector H} (F : Vacuum.Family S) (p : SemigroupPredictions F)
    {spacing : ℕ → ℝ} {δ δ' : ℝ}
    (hsurv : F.Survives δ) (hδ'_nn : 0 ≤ δ') (hδ' : δ' < δ)
    (hk : Tendsto F.κ atTop atTop)
    (hpos : ∀ᶠ n in atTop, 0 < spacing n ∧ δ' ≤ F.κ n / 2)
    (h0 : Tendsto spacing atTop (𝓝 0))
    (hlin : Tendsto (fun n => F.κ n * spacing n) atTop atTop)
    (hquad : Tendsto (fun n => F.κ n * spacing n ^ 2) atTop (𝓝 0))
    {x₀ : H} (hx₀ : x₀ ∈ F.probes) (h₀ : S.center x₀ ≠ 0)
    (hvar : ∀ᶠ t : ℝ in atTop,
      (detector S h₀).M t ^ 2 < second (detector S h₀) t / (detector S h₀).D t) :
    (∀ δ_adv : ℝ, ¬ F.PredictionTest (adversarialPredictions F) spacing δ_adv) ∧
    F.PredictionTest p.toPredictions spacing δ' :=
  ⟨fun δ_adv => PredictionTest.not_of_adversarial_linear_divergent F δ_adv h0 hlin hx₀ h₀ hvar,
   predictionTest_of_survives_of_quad_zero F p hsurv hδ'_nn hδ' hk hpos hquad⟩

theorem mass_gap_of_dynamical_surplus_semigroup_window
    {g : Gauge} {R : Reference g} (Q : Theory R)
    (F : Vacuum.Family Q.sector) (p : SemigroupPredictions F)
    {spacing : ℕ → ℝ} {δ α C_dyn : ℝ}
    (hδ : 0 < δ) (_hα_nn : 0 ≤ α)
    (hk : Tendsto F.κ atTop atTop)
    (hpos : ∀ᶠ n in atTop, 0 < spacing n ∧ δ ≤ F.κ n / 2)
    (hquad : Tendsto (fun n => F.κ n * spacing n ^ 2) atTop (𝓝 α))
    (hsurplus : ∀ x, ∀ hx : x ∈ F.probes, ∀ h : Q.sector.center x ≠ 0,
      ∃ᶠ t : ℝ in atTop, 0 < t ∧
        δ + (α / 6) * (third (detector Q.sector h) t / (detector Q.sector h).N t) < C_dyn ∧
        ∃ᶠ n in atTop,
          let E := F.read x hx h
          (C_dyn - F.κ n / 2) * (E.cutoff n).M t ≤ E.split.bend n t + E.split.vacuum n t) :
    ∃ m : ℝ, Final.AtMass Q m ∧ δ ≤ m := by
  have hh0 : Tendsto spacing atTop (𝓝 0) := by
    have hsq0 : Tendsto (fun n => spacing n ^ 2) atTop (𝓝 0) := by
      have hdiv := hquad.div_atTop hk
      refine hdiv.congr' ?_
      filter_upwards [hk.eventually (eventually_gt_atTop 0)] with n hkn
      field_simp [hkn.ne']
    have habs : Tendsto (fun n => |spacing n|) atTop (𝓝 0) := by
      have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq0
      rw [Real.sqrt_zero] at hsqrt
      exact hsqrt.congr' (Eventually.of_forall fun n => Real.sqrt_sq_eq_abs (spacing n))
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa using habs)
  refine Final.from_flexibility Q F p.toPredictions hδ ⟨hpos, fun x hx h => ?_⟩
  let E := F.read x hx h
  have hcom : E.κ = F.κ := F.common x hx h
  refine (hsurplus x hx h).mono ?_
  rintro t ⟨ht, hmargin, hfreq_n⟩
  refine ⟨ht, ?_⟩
  have hct : (detector Q.sector h).cut < t := ht
  have hD : 0 < (detector Q.sector h).D t := (detector Q.sector h).pos hct
  have hN : 0 < (detector Q.sector h).N t := (detector Q.sector h).moment_pos (excited Q.sector h) hct
  have hM : 0 < (detector Q.sector h).M t := div_pos hN hD
  obtain ⟨B4, _, hB4⟩ := fourth_ratio_eventually_bdd E.refinement hct
  have hcoeff_quad : Tendsto (fun n => (F.κ n / 2 - δ) * (spacing n ^ 2 / 3)) atTop (𝓝 (α / 6)) := by
    have h1 : Tendsto (fun n => F.κ n * spacing n ^ 2 / 6 - δ * spacing n ^ 2 / 3)
        atTop (𝓝 (α / 6 - 0)) := by
      refine (hquad.div_const 6).sub ?_
      simpa using ((hh0.pow 2).const_mul δ).div_const 3
    rw [sub_zero] at h1
    exact h1.congr fun n => by ring
  have hcoeff_cube : Tendsto (fun n => (F.κ n / 2 - δ) * (spacing n ^ 3 / 2) * B4) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => (F.κ n * spacing n ^ 2) * spacing n / 4 -
        δ * spacing n ^ 3 / 2) atTop (𝓝 (α * 0 / 4 - 0)) := by
      refine ((hquad.mul hh0).div_const 4).sub ?_
      simpa using ((hh0.pow 3).const_mul δ).div_const 2
    simp only [mul_zero, zero_div, sub_self] at h1
    have h2 := h1.mul_const B4
    rw [zero_mul] at h2
    exact h2.congr fun n => by ring
  have hhead_lim : Tendsto (fun n => (C_dyn - δ) * (E.cutoff n).M t) atTop
      (𝓝 ((C_dyn - δ) * (detector Q.sector h).M t)) :=
    (mean_convergence E.refinement hct).const_mul (C_dyn - δ)
  have herr_lim : Tendsto (fun n =>
      (F.κ n / 2 - δ) * (spacing n ^ 2 / 3) * (third (E.cutoff n) t / (E.cutoff n).D t) +
      (F.κ n / 2 - δ) * (spacing n ^ 3 / 2) * B4) atTop
      (𝓝 ((α / 6) * (third (detector Q.sector h) t / (detector Q.sector h).D t))) := by
    simpa only [add_zero] using
      ((hcoeff_quad.mul (third_ratio_convergence E.refinement hct)).add hcoeff_cube)
  have hstrict : (α / 6) * (third (detector Q.sector h) t / (detector Q.sector h).D t) <
      (C_dyn - δ) * (detector Q.sector h).M t := by
    have hmul := mul_lt_mul_of_pos_right hmargin hM
    have h3 : third (detector Q.sector h) t / (detector Q.sector h).N t * (detector Q.sector h).M t =
        third (detector Q.sector h) t / (detector Q.sector h).D t := by
      unfold Spectrum.M; field_simp [hD.ne', hN.ne']
    rw [add_mul, mul_assoc, h3] at hmul
    linarith
  have hev_cmp : ∀ᶠ n in atTop,
      (F.κ n / 2 - δ) * (spacing n ^ 2 / 3) * (third (E.cutoff n) t / (E.cutoff n).D t) +
        (F.κ n / 2 - δ) * (spacing n ^ 3 / 2) * B4 <
      (C_dyn - δ) * (E.cutoff n).M t := by
    filter_upwards [(hhead_lim.sub herr_lim).eventually_const_lt (sub_pos.mpr hstrict)] with n hn
    linarith
  refine (hfreq_n.and_eventually (hpos.and (hB4.and hev_cmp))).mono ?_
  rintro n ⟨hsurp, ⟨hhn, hδκ⟩, hB4n, hlt⟩
  have hcnt : (E.cutoff n).cut < t := (E.refinement.cut n).trans_lt hct
  have hq := (p x hx h n t ht).gap_upper_quadratic hcnt hhn
  have h4le : (spacing n ^ 3 / 2) * (fourth (E.cutoff n) t / (E.cutoff n).D t) ≤
      (spacing n ^ 3 / 2) * B4 :=
    mul_le_mul_of_nonneg_left hB4n (by positivity)
  have hloss : (F.κ n / 2 - δ) * ((E.cutoff n).M t - (p.toPredictions x hx h n t ht).rate (spacing n)) ≤
      (F.κ n / 2 - δ) * (spacing n ^ 2 / 3) * (third (E.cutoff n) t / (E.cutoff n).D t) +
        (F.κ n / 2 - δ) * (spacing n ^ 3 / 2) * B4 := by
    have h0 : (E.cutoff n).M t - (p.toPredictions x hx h n t ht).rate (spacing n) ≤
        (spacing n ^ 2 / 3) * (third (E.cutoff n) t / (E.cutoff n).D t) +
          (spacing n ^ 3 / 2) * B4 := by
      dsimp only [E, SemigroupPredictions.toPredictions] at h4le ⊢
      linarith [hq, h4le]
    have h1 := mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr hδκ)
    linarith
  dsimp only [E] at hsurp hloss hlt ⊢
  linarith

theorem mass_gap_of_dynamical_surplus_linear_window
    {g : Gauge} {R : Reference g} (Q : Theory R)
    (F : Vacuum.Family Q.sector) (p : F.Predictions)
    {spacing : ℕ → ℝ} {δ c C_dyn : ℝ}
    (hδ : 0 < δ) (_hc_nn : 0 ≤ c)
    (hpos : ∀ᶠ n in atTop, 0 < spacing n ∧ δ ≤ F.κ n / 2)
    (hlin : Tendsto (fun n => F.κ n * spacing n) atTop (𝓝 c))
    (hsurplus : ∀ x, ∀ hx : x ∈ F.probes, ∀ h : Q.sector.center x ≠ 0,
      ∃ᶠ t : ℝ in atTop, 0 < t ∧
        δ + (c / 4) * (second (detector Q.sector h) t / (detector Q.sector h).N t) < C_dyn ∧
        ∃ᶠ n in atTop,
          let E := F.read x hx h
          (C_dyn - F.κ n / 2) * (E.cutoff n).M t ≤ E.split.bend n t + E.split.vacuum n t) :
    ∃ m : ℝ, Final.AtMass Q m ∧ δ ≤ m := by
  refine Final.from_flexibility Q F p hδ ⟨hpos, fun x hx h => ?_⟩
  let E := F.read x hx h
  refine (hsurplus x hx h).mono ?_
  rintro t ⟨ht, hmargin, hfreq_n⟩
  refine ⟨ht, ?_⟩
  have hct : (detector Q.sector h).cut < t := ht
  have hD : 0 < (detector Q.sector h).D t := (detector Q.sector h).pos hct
  have hN : 0 < (detector Q.sector h).N t := (detector Q.sector h).moment_pos (excited Q.sector h) hct
  have hM : 0 < (detector Q.sector h).M t := div_pos hN hD
  have hhead_lim : Tendsto (fun n => (C_dyn - δ) * (E.cutoff n).M t) atTop
      (𝓝 ((C_dyn - δ) * (detector Q.sector h).M t)) :=
    (mean_convergence E.refinement hct).const_mul (C_dyn - δ)
  have herr_lim : Tendsto (fun n =>
      (F.κ n * spacing n / 4) * (second (E.cutoff n) t / (E.cutoff n).D t)) atTop
      (𝓝 ((c / 4) * (second (detector Q.sector h) t / (detector Q.sector h).D t))) :=
    (hlin.div_const 4).mul (square_convergence E.refinement hct)
  have hstrict : (c / 4) * (second (detector Q.sector h) t / (detector Q.sector h).D t) <
      (C_dyn - δ) * (detector Q.sector h).M t := by
    have hmul := mul_lt_mul_of_pos_right hmargin hM
    have h2 : second (detector Q.sector h) t / (detector Q.sector h).N t * (detector Q.sector h).M t =
        second (detector Q.sector h) t / (detector Q.sector h).D t := by
      unfold Spectrum.M; field_simp [hD.ne', hN.ne']
    rw [add_mul, mul_assoc, h2] at hmul
    linarith
  have hev_cmp : ∀ᶠ n in atTop,
      (F.κ n * spacing n / 4) * (second (E.cutoff n) t / (E.cutoff n).D t) <
      (C_dyn - δ) * (E.cutoff n).M t := by
    filter_upwards [(hhead_lim.sub herr_lim).eventually_const_lt (sub_pos.mpr hstrict)] with n hn
    linarith
  refine (hfreq_n.and_eventually (hpos.and hev_cmp)).mono ?_
  rintro n ⟨hsurp, ⟨hhn, hδκ⟩, hlt⟩
  have hcnt : (E.cutoff n).cut < t := (E.refinement.cut n).trans_lt hct
  have hgap := Prediction.gap_upper_linear (p x hx h n t ht) hcnt hhn
  have hRn_nn : 0 ≤ second (E.cutoff n) t / (E.cutoff n).D t :=
    div_nonneg (second_nonneg _) ((E.cutoff n).pos hcnt).le
  have hcoeff : (F.κ n / 2 - δ) * (spacing n / 2) ≤ F.κ n * spacing n / 4 := by
    nlinarith [mul_nonneg hδ.le hhn.le]
  have hloss : (F.κ n / 2 - δ) * ((E.cutoff n).M t - (p x hx h n t ht).rate (spacing n)) ≤
      (F.κ n * spacing n / 4) * (second (E.cutoff n) t / (E.cutoff n).D t) := by
    calc
      (F.κ n / 2 - δ) * ((E.cutoff n).M t - (p x hx h n t ht).rate (spacing n))
          ≤ (F.κ n / 2 - δ) * ((spacing n / 2) * (second (E.cutoff n) t / (E.cutoff n).D t)) :=
            mul_le_mul_of_nonneg_left hgap (sub_nonneg.mpr hδκ)
      _ = ((F.κ n / 2 - δ) * (spacing n / 2)) * (second (E.cutoff n) t / (E.cutoff n).D t) := by
            ring
      _ ≤ (F.κ n * spacing n / 4) * (second (E.cutoff n) t / (E.cutoff n).D t) :=
            mul_le_mul_of_nonneg_right hcoeff hRn_nn
  dsimp only [E] at hsurp hloss hlt ⊢
  linarith

theorem drops_of_dynamical_surplus {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {S : Sector H}
    {x : H} (hx : S.center x ≠ 0)
    (E : Experiment (detector S hx)) {δ_u d : ℝ}
    (_hd : 0 < d) (hdlt : d < δ_u)
    (hsurplus : ∀ r < δ_u, ∃ᶠ t : ℝ in atTop, ∃ᶠ n in atTop,
      (r - E.κ n / 2) * (E.cutoff n).M t ≤ E.split.bend n t + E.split.vacuum n t)
    {K : ℝ → ℕ → ℝ} (hm : ∀ t > 0, SelfRotor.Matches (K t) (SelfRotor.diag S (S.center x) t)) :
    SelfRotor.Drops K d := by
  have hsurv : E.Survives δ_u := by
    intro r hr
    refine (hsurplus r hr).mono fun t hn => hn.mono fun n hle => ?_
    unfold Experiment.net
    linarith
  have hedge : δ_u ≤ (detector S hx).edge :=
    (E.survives_iff (excited S hx)).mp hsurv
  refine ⟨1, zero_lt_one, Eventually.frequently ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hct : (detector S hx).cut < t := ht
  have hD_pos : 0 < (detector S hx).D t := (detector S hx).pos hct
  have hdiag_t : SelfRotor.diag S (S.center x) t = (detector S hx).D t := by
    simpa [SelfRotor.diag] using (Vacuum.correlation S hx ht.le).symm
  have hdiag_t1 : SelfRotor.diag S (S.center x) (t + 1) = (detector S hx).D (t + 1) := by
    simpa [SelfRotor.diag] using (Vacuum.correlation S hx (by linarith)).symm
  have hshift : (detector S hx).D (t + 1) ≤ (detector S hx).D t * exp (-δ_u) := by
    have h1 := (detector S hx).shifted_upper hct (show t ≤ t + 1 by linarith)
    have h2 : exp ((t - (t + 1)) * (detector S hx).edge) ≤ exp (-δ_u) :=
      exp_le_exp.mpr (by linarith)
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hD_pos.le)
  have hstrict : (detector S hx).D (t + 1) < exp (-d * 1) * (detector S hx).D t := by
    have hexp_lt : exp (-δ_u) < exp (-d * 1) := exp_lt_exp.mpr (by linarith)
    calc
      (detector S hx).D (t + 1)
          ≤ (detector S hx).D t * exp (-δ_u) := hshift
      _ < (detector S hx).D t * exp (-d * 1) := mul_lt_mul_of_pos_left hexp_lt hD_pos
      _ = exp (-d * 1) * (detector S hx).D t := by ring
  have hlim1 := SelfRotor.cumulant_limit (hm (t + 1) (by linarith))
  have hlim0 := (SelfRotor.cumulant_limit (hm t ht)).const_mul (exp (-d * 1))
  rw [hdiag_t1] at hlim1
  rw [hdiag_t] at hlim0
  have hsub := hlim0.sub hlim1
  refine Eventually.frequently ?_
  filter_upwards [hsub.eventually_const_lt (sub_pos.mpr hstrict)] with n hn
  linarith

theorem mass_gap_of_nonmeagre_dynamical_surplus
    {g : Gauge} {R : Reference g} (Q : Theory R)
    {E : Type*} [TopologicalSpace E]
    {A : E → Q.H} (hc : Continuous A) (ht : LocallyTotal A)
    {K : E → ℝ → ℕ → ℝ} {U : Set E} (hu : ¬ IsMeagre U)
    (hm : ∀ u ∈ U, ∀ t > 0,
      SelfRotor.Matches (K u t) (SelfRotor.diag Q.sector (Q.sector.center (A u)) t))
    (hsurp : ∀ u ∈ U, ∃ h : Q.sector.center (A u) ≠ 0,
      ∃ Ex : Experiment (detector Q.sector h), ∃ δ_u > 0,
        ∀ r < δ_u, ∃ᶠ t : ℝ in atTop, ∃ᶠ n in atTop,
          (r - Ex.κ n / 2) * (Ex.cutoff n).M t ≤ Ex.split.bend n t + Ex.split.vacuum n t) :
    ∃! m : ℝ, Final.AtMass Q m := by
  refine Final.from_returns Q hc ht hu hm ?_
  intro u huU
  obtain ⟨h, Ex, δ_u, hδ_u, hs⟩ := hsurp u huU
  exact ⟨δ_u / 2, half_pos hδ_u,
    drops_of_dynamical_surplus h Ex (half_pos hδ_u) (half_lt_self hδ_u) hs (hm u huU)⟩

end YMMassGap.RotationShear
