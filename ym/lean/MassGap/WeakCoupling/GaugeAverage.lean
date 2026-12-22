module

public import MassGap.WeakCoupling.GaugeDivergence
public import MassGap.WeakCoupling.PoissonDensity

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

open scoped BigOperators
open Set Filter Topology Real Finset MeasureTheory
open YMMassGap YMMassGap.ScaleAnomaly

namespace YMMassGap.WeakCoupling

variable {L T : ℕ} [NeZero L] [NeZero T]

def fade (C : Finset (Site4 L T)) (g : Site4 L T → SU2) : Site4 L T → SU2 :=
  fun x => if x ∈ C then 1 else g x

lemma fade_fixed (C : Finset (Site4 L T)) (g : Site4 L T → SU2) : ∀ x ∈ C, fade C g x = 1 :=
  fun _ h => ite_eq_left h

lemma continuous_fade (C : Finset (Site4 L T)) (x : Site4 L T) : Continuous fun g => fade C g x := by
  unfold fade
  split_ifs
  · exact continuous_const
  · exact continuous_apply x

lemma continuous_faded (C : Finset (Site4 L T)) :
    Continuous fun p : (Site4 L T → SU2) × Config4 L T => gaugeTransform4 (fade C p.1) p.2 :=
  continuous_pi fun e => ((((continuous_fade C e.1).comp continuous_fst).mul
    ((continuous_apply e).comp continuous_snd)).mul
      (((continuous_fade C (stepSite4 e.1 e.2)).comp continuous_fst).inv))

lemma gauge_integrable {φ : (Site4 L T → SU2) → ℝ} (h : Continuous φ) :
    Integrable φ (piHaar (Site4 L T)) :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def gaugeMean (C : Finset (Site4 L T)) (c : (Site4 L T → SU2) → ℝ) (u : Config4 L T → ℝ)
    (U : Config4 L T) : ℝ :=
  ∫ g, c g * u (gaugeTransform4 (fade C g) U) ∂piHaar (Site4 L T)

section Mean

variable {C : Finset (Site4 L T)} {c : (Site4 L T → SU2) → ℝ} {u : Config4 L T → ℝ}

lemma continuous_meaned (hc : Continuous c) (hu : Continuous u) :
    Continuous fun p : (Site4 L T → SU2) × Config4 L T => c p.1 * u (gaugeTransform4 (fade C p.1) p.2) :=
  (hc.comp continuous_fst).mul (hu.comp (continuous_faded C))

lemma integrable_meaned (hc : Continuous c) (hu : Continuous u) (U : Config4 L T) :
    Integrable (fun g => c g * u (gaugeTransform4 (fade C g) U)) (piHaar (Site4 L T)) :=
  gauge_integrable ((continuous_meaned hc hu).comp (continuous_id.prodMk continuous_const))

lemma continuous_gaugeMean (hc : Continuous c) (hu : Continuous u) :
    Continuous (gaugeMean C c u) := by
  have h := continuous_parametric_integral_of_continuous (μ := piHaar (Site4 L T)) (s := Set.univ)
    (f := fun (U : Config4 L T) (g : Site4 L T → SU2) => c g * u (gaugeTransform4 (fade C g) U))
    ((continuous_meaned hc hu).comp continuous_swap) isCompact_univ
  rw [Measure.restrict_univ] at h
  exact h

lemma gaugeMean_sum {ι : Type*} (s : Finset ι) (hc : Continuous c) {f : ι → Config4 L T → ℝ}
    (hf : ∀ i, Continuous (f i)) (U : Config4 L T) :
    gaugeMean C c (fun V => ∑ i ∈ s, f i V) U = ∑ i ∈ s, gaugeMean C c (f i) U := by
  unfold gaugeMean
  simp_rw [Finset.mul_sum]
  exact integral_finsetSum _ fun i _ => integrable_meaned hc (hf i) U

lemma gaugeMean_neg_add (hc : Continuous c) {f k : Config4 L T → ℝ} (hf : Continuous f)
    (hk : Continuous k) (U : Config4 L T) :
    -gaugeMean C c f U + gaugeMean C c k U = gaugeMean C c (fun V => -f V + k V) U := by
  have i1 : Integrable (fun g => -(c g * f (gaugeTransform4 (fade C g) U))) (piHaar (Site4 L T)) :=
    (integrable_meaned hc hf U).neg
  unfold gaugeMean
  rw [← integral_neg, ← integral_add i1 (integrable_meaned hc hk U)]
  exact integral_congr_ae (Eventually.of_forall fun g => by dsimp only; ring)

theorem gaugeMean_deriv (hc : Continuous c) {D : Direction L T → Config4 L T → ℝ}
    (h : ∀ i, HasLinkLeftDeriv i.1 i.2 u (D i)) (e : Link4 L T) (a : Fin 3) :
    HasLinkLeftDeriv e a (gaugeMean C c u) fun U =>
      ∑ b, gaugeMean C (fun g => c g * turned (fade C g (stepSite4 e.1 e.2)) a b) (D (e, b)) U := by
  have cu : Continuous u := (h (e, a)).1
  have ct : ∀ b, Continuous fun g : Site4 L T → SU2 =>
      c g * turned (fade C g (stepSite4 e.1 e.2)) a b := fun b =>
    hc.mul ((continuous_turned a b).comp (continuous_fade C _))
  have cD : ∀ b, Continuous (D (e, b)) := fun b => (h (e, b)).2.1
  refine ⟨continuous_gaugeMean hc cu, continuous_finsetSum _ fun b _ =>
    continuous_gaugeMean (ct b) (cD b), fun U t => ?_⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : (Site4 L T → SU2) × Config4 L T → ℝ, Φ = fun p =>
    ∑ b, c p.1 * turned (fade C p.1 (stepSite4 e.1 e.2)) a b *
      D (e, b) (gaugeTransform4 (fade C p.1) p.2) := ⟨_, rfl⟩
  have cΦ : Continuous Φ := by
    rw [hΦ]
    exact continuous_finsetSum _ fun b _ => continuous_meaned (ct b) (cD b)
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn cΦ.continuousOn
  have main := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := piHaar (Site4 L T))
    (s := Metric.ball t 1) (Metric.ball_mem_nhds t one_pos)
    (F := fun s g => c g * u (gaugeTransform4 (fade C g) (push e a s U)))
    (F' := fun s g => Φ (g, push e a s U)) (bound := fun _ => M)
    (Eventually.of_forall fun s => (integrable_meaned hc cu _).aestronglyMeasurable)
    (integrable_meaned hc cu _)
    (cΦ.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
    (Eventually.of_forall fun g s _ => hM _ (Set.mem_univ _)) (integrable_const M)
    (Eventually.of_forall fun g s _ => by
      refine ((gauge_deriv h (fade C g) e a U s).const_mul (c g)).congr_deriv ?_
      rw [hΦ, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring)).2
  refine main.congr_deriv ?_
  rw [hΦ]
  exact integral_finsetSum _ fun b _ => integrable_meaned (ct b) (cD b) (push e a t U)

lemma smooth_sum {ι : Type*} (s : Finset ι) {n : ℕ} {f : ι → Config4 L T → ℝ}
    (h : ∀ i, Smooth n (f i)) : Smooth n fun U => ∑ i ∈ s, f i U := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact smooth_polynomial n (Submodule.zero_mem (polynomials L T 0))
  | insert i s m ih =>
    simp only [Finset.sum_insert m]
    exact smooth_add (h i) ih

theorem smooth_gaugeMean {n : ℕ} (hc : Continuous c) (hu : Smooth n u) :
    Smooth n (gaugeMean C c u) := by
  induction n generalizing c u with
  | zero => exact continuous_gaugeMean hc hu
  | succ n ih =>
    obtain ⟨D, h1, h2⟩ := hu
    exact ⟨_, fun i => gaugeMean_deriv hc h1 i.1 i.2, fun i => smooth_sum _ fun b =>
      ih (hc.mul ((continuous_turned i.2 b).comp (continuous_fade C _))) (h2 (i.1, b))⟩

theorem gaugeMean_invariant (u : Config4 L T → ℝ) : InvariantOff C (gaugeMean C (fun _ => 1) u) := by
  intro k hk U
  unfold gaugeMean
  have same : ∀ g : Site4 L T → SU2, gaugeTransform4 (fade C g) (gaugeTransform4 k U) =
      gaugeTransform4 (fade C (piMulEquiv 1 k g)) U := by
    intro g
    rw [gauge_mul]
    congr 1
    funext x
    unfold fade piMulEquiv
    by_cases h : x ∈ C
    · simp [h, hk x h]
    · simp [h]
  simp_rw [same]
  exact (measurePreserving_piHaar_mul 1 k).integral_comp'
    fun g => 1 * u (gaugeTransform4 (fade C g) U)

theorem integral_gaugeMean (C : Finset (Site4 L T)) {φ : Config4 L T → ℝ} (hφ : Continuous φ) :
    ∫ U, gaugeMean C (fun _ => 1) φ U ∂configHaar4 L T = ∫ U, φ U ∂configHaar4 L T := by
  have int : Integrable (Function.uncurry fun (U : Config4 L T) (g : Site4 L T → SU2) =>
      1 * φ (gaugeTransform4 (fade C g) U)) ((configHaar4 L T).prod (piHaar (Site4 L T))) :=
    ((continuous_meaned (C := C) continuous_const hφ).comp
      continuous_swap).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold gaugeMean
  rw [integral_integral_swap int]
  have each : ∀ g : Site4 L T → SU2, ∫ U, 1 * φ (gaugeTransform4 (fade C g) U) ∂configHaar4 L T =
      ∫ U, φ U ∂configHaar4 L T := fun g => by
    simp_rw [one_mul]
    exact (measurePreserving_gaugeTransform4 (fade C g)).integral_comp' φ
  simp_rw [each]
  rw [integral_const, probReal_univ, one_smul]

lemma gaugeMean_pull {f : Config4 L T → ℝ} (inv : InvariantOff C f) (φ : Config4 L T → ℝ)
    (U : Config4 L T) : gaugeMean C (fun _ => 1) (fun V => f V * φ V) U =
      f U * gaugeMean C (fun _ => 1) φ U := by
  unfold gaugeMean
  simp_rw [inv _ (fade_fixed C _), one_mul]
  exact integral_const_mul _ _

lemma gaugeMean_sq_le {φ : Config4 L T → ℝ} (hφ : Continuous φ) (U : Config4 L T) :
    gaugeMean C (fun _ => 1) φ U ^ 2 ≤ gaugeMean C (fun _ => 1) (fun V => φ V ^ 2) U := by
  obtain ⟨m, hm⟩ : ∃ m, m = gaugeMean C (fun _ => 1) φ U := ⟨_, rfl⟩
  have i1 := integrable_meaned (C := C) (c := fun _ => 1) continuous_const hφ U
  have i2 : Integrable (fun g => 1 * φ (gaugeTransform4 (fade C g) U) ^ 2) (piHaar (Site4 L T)) :=
    integrable_meaned (C := C) (c := fun _ => 1) continuous_const (hφ.pow 2) U
  have low : 0 ≤ ∫ g, ((1 * φ (gaugeTransform4 (fade C g) U) ^ 2 -
      2 * m * (1 * φ (gaugeTransform4 (fade C g) U))) + m ^ 2) ∂piHaar (Site4 L T) :=
    integral_nonneg fun g => by
      have := sq_nonneg (φ (gaugeTransform4 (fade C g) U) - m)
      dsimp only [Pi.zero_apply]
      linarith
  have i3 : Integrable (fun g => 1 * φ (gaugeTransform4 (fade C g) U) ^ 2 -
      2 * m * (1 * φ (gaugeTransform4 (fade C g) U))) (piHaar (Site4 L T)) := i2.sub (i1.const_mul _)
  rw [integral_add i3 (integrable_const _), integral_sub i2 (i1.const_mul _),
    integral_const_mul (2 * m), integral_const, probReal_univ, one_smul] at low
  have e1 : ∫ g, 1 * φ (gaugeTransform4 (fade C g) U) ∂piHaar (Site4 L T) = m := hm.symm
  rw [e1] at low
  rw [← hm]
  unfold gaugeMean
  linarith

end Mean

section Generator

variable {C : Finset (Site4 L T)} {S : Config4 L T → ℝ} {S1 : Direction L T → Config4 L T → ℝ}

lemma invariant_gradient (h1 : ∀ i, HasLinkLeftDeriv i.1 i.2 S (S1 i)) (inv : InvariantOff C S)
    (g : Site4 L T → SU2) (e : Link4 L T) (a : Fin 3) (U : Config4 L T) :
    S1 (e, a) U = ∑ b, turned (fade C g (stepSite4 e.1 e.2)) a b *
      S1 (e, b) (gaugeTransform4 (fade C g) U) := by
  have d := gauge_deriv h1 (fade C g) e a U 0
  simp_rw [inv _ (fade_fixed C g)] at d
  have k := (h1 (e, a)).2.2 U 0
  have z := k.unique d
  rw [push_zero, su2ExpAxis_zero, mul_one, Function.update_eq_self] at z
  exact z

lemma orthogonal_pair (g : SU2) (X : Fin 3 → Fin 3 → ℝ) :
    ∑ a, ∑ b, ∑ c, turned g a b * turned g a c * X b c = ∑ b, X b b := by
  calc _ = ∑ b, ∑ c, (∑ a, turned g a b * turned g a c) * X b c := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun c _ => (Finset.sum_mul _ _ _).symm
    _ = _ := by
        simp_rw [turned_orthogonal]
        simp

lemma continuous_turned_pair (x : Site4 L T) (a b c : Fin 3) :
    Continuous fun g => turned (fade C g x) a b * turned (fade C g x) a c :=
  ((continuous_turned a b).comp (continuous_fade C x)).mul
    ((continuous_turned a c).comp (continuous_fade C x))

lemma gaugeMean_trace (x : Site4 L T) {X : Fin 3 → Fin 3 → Config4 L T → ℝ}
    (cX : ∀ b c, Continuous (X b c)) (U : Config4 L T) :
    ∑ a, ∑ b, ∑ c, gaugeMean C (fun g => turned (fade C g x) a b * turned (fade C g x) a c)
      (X b c) U = gaugeMean C (fun _ => 1) (fun V => ∑ b, X b b V) U := by
  have i3 : ∀ a b c, Integrable (fun g => turned (fade C g x) a b * turned (fade C g x) a c *
      X b c (gaugeTransform4 (fade C g) U)) (piHaar (Site4 L T)) := fun a b c =>
    integrable_meaned (continuous_turned_pair x a b c) (cX b c) U
  have i2 : ∀ a b, Integrable (fun g => ∑ c, turned (fade C g x) a b * turned (fade C g x) a c *
      X b c (gaugeTransform4 (fade C g) U)) (piHaar (Site4 L T)) := fun a b =>
    integrable_finsetSum _ fun c _ => i3 a b c
  have i1 : ∀ a, Integrable (fun g => ∑ b, ∑ c, turned (fade C g x) a b * turned (fade C g x) a c *
      X b c (gaugeTransform4 (fade C g) U)) (piHaar (Site4 L T)) := fun a =>
    integrable_finsetSum _ fun b _ => i2 a b
  calc _ = ∑ a, ∑ b, ∫ g, ∑ c, turned (fade C g x) a b * turned (fade C g x) a c *
          X b c (gaugeTransform4 (fade C g) U) ∂piHaar (Site4 L T) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          (integral_finsetSum _ fun c _ => i3 a b c).symm
    _ = ∑ a, ∫ g, ∑ b, ∑ c, turned (fade C g x) a b * turned (fade C g x) a c *
          X b c (gaugeTransform4 (fade C g) U) ∂piHaar (Site4 L T) :=
        Finset.sum_congr rfl fun a _ => (integral_finsetSum _ fun b _ => i2 a b).symm
    _ = ∫ g, ∑ a, ∑ b, ∑ c, turned (fade C g x) a b * turned (fade C g x) a c *
          X b c (gaugeTransform4 (fade C g) U) ∂piHaar (Site4 L T) :=
        (integral_finsetSum _ fun a _ => i1 a).symm
    _ = _ := integral_congr_ae (Eventually.of_forall fun g =>
        (orthogonal_pair (fade C g x) fun b c => X b c (gaugeTransform4 (fade C g) U)).trans
          (one_mul _).symm)

lemma gaugeMean_force (h1 : ∀ i, HasLinkLeftDeriv i.1 i.2 S (S1 i)) (inv : InvariantOff C S)
    (e : Link4 L T) (a b : Fin 3) {f : Config4 L T → ℝ} (hf : Continuous f) (U : Config4 L T) :
    S1 (e, a) U * gaugeMean C (fun g => turned (fade C g (stepSite4 e.1 e.2)) a b) f U =
      ∑ c, gaugeMean C (fun g => turned (fade C g (stepSite4 e.1 e.2)) a b *
        turned (fade C g (stepSite4 e.1 e.2)) a c) (fun V => S1 (e, c) V * f V) U := by
  have i3 : ∀ c, Integrable (fun g => turned (fade C g (stepSite4 e.1 e.2)) a b *
      turned (fade C g (stepSite4 e.1 e.2)) a c * (S1 (e, c) (gaugeTransform4 (fade C g) U) *
        f (gaugeTransform4 (fade C g) U))) (piHaar (Site4 L T)) := fun c =>
    integrable_meaned (u := fun V => S1 (e, c) V * f V) (continuous_turned_pair _ a b c)
      ((h1 (e, c)).2.1.mul hf) U
  refine Eq.trans ?_ (integral_finsetSum _ fun c _ => i3 c)
  refine (integral_const_mul _ _).symm.trans (integral_congr_ae (Eventually.of_forall fun g => ?_))
  dsimp only
  rw [invariant_gradient h1 inv g e a U, Finset.sum_mul]
  exact Finset.sum_congr rfl fun c _ => by ring

variable {u : Config4 L T → ℝ} {D1 : Direction L T → Config4 L T → ℝ}
  {D2 : Direction L T → Direction L T → Config4 L T → ℝ}

lemma gaugeMean_second (d1 : ∀ i, HasLinkLeftDeriv i.1 i.2 u (D1 i))
    (d2 : ∀ i j, HasLinkLeftDeriv i.1 i.2 (D1 j) (D2 i j)) {E1 E2 : Config4 L T → ℝ}
    {e : Link4 L T} {a : Fin 3} (e1 : HasLinkLeftDeriv e a (gaugeMean C (fun _ => 1) u) E1)
    (e2 : HasLinkLeftDeriv e a E1 E2) :
    (E1 = fun U => ∑ b, gaugeMean C (fun g => turned (fade C g (stepSite4 e.1 e.2)) a b)
      (D1 (e, b)) U) ∧
    E2 = fun U => ∑ b, ∑ c, gaugeMean C (fun g => turned (fade C g (stepSite4 e.1 e.2)) a b *
      turned (fade C g (stepSite4 e.1 e.2)) a c) (D2 (e, c) (e, b)) U := by
  have one : E1 = fun U => ∑ b, gaugeMean C (fun g => turned (fade C g (stepSite4 e.1 e.2)) a b)
      (D1 (e, b)) U := by
    rw [link_unique e1 (gaugeMean_deriv continuous_const d1 e a)]
    simp only [one_mul]
  refine ⟨one, ?_⟩
  have each := fun b => gaugeMean_deriv (C := C)
    ((continuous_turned a b).comp (continuous_fade C (stepSite4 e.1 e.2))) (fun i => d2 i (e, b)) e a
  refine link_unique e2 ?_
  rw [one]
  exact ⟨continuous_finsetSum _ fun b _ => (each b).1, continuous_finsetSum _ fun b _ => (each b).2.1,
    fun V t => HasDerivAt.fun_sum fun b _ => (each b).2.2 V t⟩

theorem generator_gaugeMean (h1 : ∀ i, HasLinkLeftDeriv i.1 i.2 S (S1 i)) (inv : InvariantOff C S)
    (d1 : ∀ i, HasLinkLeftDeriv i.1 i.2 u (D1 i))
    (d2 : ∀ i j, HasLinkLeftDeriv i.1 i.2 (D1 j) (D2 i j))
    {E1 : Direction L T → Config4 L T → ℝ} {E2 : Direction L T → Direction L T → Config4 L T → ℝ}
    (e1 : ∀ i, HasLinkLeftDeriv i.1 i.2 (gaugeMean C (fun _ => 1) u) (E1 i))
    (e2 : ∀ i j, HasLinkLeftDeriv i.1 i.2 (E1 j) (E2 i j)) (U : Config4 L T) :
    ∑ i, (-E2 i i U + S1 i U * E1 i U) =
      gaugeMean C (fun _ => 1) (fun V => ∑ i, (-D2 i i V + S1 i V * D1 i V)) U := by
  obtain ⟨X, hX⟩ : ∃ X : Link4 L T → Fin 3 → Fin 3 → Config4 L T → ℝ, ∀ e b c V,
    X e b c V = -D2 (e, c) (e, b) V + S1 (e, c) V * D1 (e, b) V := ⟨_, fun _ _ _ _ => rfl⟩
  have cX : ∀ e b c, Continuous (X e b c) := fun e b c => by
    rw [funext (hX e b c)]
    exact (d2 _ _).2.1.neg.add ((h1 _).2.1.mul (d1 _).2.1)
  have link : ∀ e a, -E2 (e, a) (e, a) U + S1 (e, a) U * E1 (e, a) U =
      ∑ b, ∑ c, gaugeMean C (fun g => turned (fade C g (stepSite4 e.1 e.2)) a b *
        turned (fade C g (stepSite4 e.1 e.2)) a c) (X e b c) U := by
    intro e a
    obtain ⟨f1, f2⟩ := gaugeMean_second d1 d2 (e1 (e, a)) (e2 (e, a) (e, a))
    rw [f1, f2, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [gaugeMean_force h1 inv e a b (d1 (e, b)).2.1, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    have ct := continuous_turned_pair (C := C) (stepSite4 e.1 e.2) a b c
    rw [funext (hX e b c)]
    exact gaugeMean_neg_add ct (d2 (e, c) (e, b)).2.1 ((h1 (e, c)).2.1.mul (d1 (e, b)).2.1) U
  have flat : ∀ V, ∑ i, (-D2 i i V + S1 i V * D1 i V) = ∑ e, ∑ b, X e b b V := fun V => by
    simp_rw [hX]
    exact Fintype.sum_prod_type _
  rw [funext flat, gaugeMean_sum _ continuous_const fun e => continuous_finsetSum _ fun b _ => cX e b b,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← gaugeMean_trace (stepSite4 e.1 e.2) (cX e) U]
  exact Finset.sum_congr rfl fun a _ => link e a

end Generator

end YMMassGap.WeakCoupling
