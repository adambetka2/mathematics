module

public import PlaquetteGap
public import MassGap.WeakCoupling.SpectralGap
public import MassGap.WeakCoupling.PlaquetteDerivatives
public import MassGap.WeakCoupling.ActionAlgebra

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

open Finset MeasureTheory Filter Topology
open YMMassGap YMMassGap.VolumeGap YMMassGap.ScaleAnomaly YMMassGap.WeakCoupling
open Results.YMPlaquetteGap (Plaq plaqs edges)

namespace Results.YMLangevinGap

section Decay

variable {L T : ℕ} [NeZero L] [NeZero T]

def mass (S f : Config4 L T → ℝ) : ℝ := ∫ U, f U * Real.exp (-S U) ∂configHaar4 L T

def flow (w : Link4 L T → ℝ) (S1 D1 D2 : Direction L T → Config4 L T → ℝ) (U : Config4 L T) : ℝ :=
  ∑ i, w i.1 * (-D2 i U + S1 i U * D1 i U)

structure Wave (u : Config4 L T → ℝ) (D1 D2 : Direction L T → Config4 L T → ℝ) : Prop where
  smooth : Smooth 3 u
  first : ∀ i, HasLinkLeftDeriv i.1 i.2 u (D1 i)
  second : ∀ i, HasLinkLeftDeriv i.1 i.2 (D1 i) (D2 i)

variable {S : Config4 L T → ℝ} {S1 : Direction L T → Config4 L T → ℝ}

lemma continuous_weight (h1 : ∀ i, HasLinkLeftDeriv i.1 i.2 S (S1 i)) :
    Continuous fun U => Real.exp (-S U) := (h1 (default, 0)).1.neg.rexp

lemma integrable_mass (h1 : ∀ i, HasLinkLeftDeriv i.1 i.2 S (S1 i)) {f : Config4 L T → ℝ}
    (hf : Continuous f) : Integrable (fun U => f U * Real.exp (-S U)) (configHaar4 L T) :=
  integrable_of_continuous (hf.mul (continuous_weight h1))

lemma mass_mono (h1 : ∀ i, HasLinkLeftDeriv i.1 i.2 S (S1 i)) {f g : Config4 L T → ℝ} (hf : Continuous f)
    (hg : Continuous g) (h : ∀ U, f U ≤ g U) : mass S f ≤ mass S g :=
  integral_mono (integrable_mass h1 hf) (integrable_mass h1 hg) fun U =>
    mul_le_mul_of_nonneg_right (h U) (Real.exp_pos _).le

lemma mass_nonneg {f : Config4 L T → ℝ} (h : ∀ U, 0 ≤ f U) : 0 ≤ mass S f :=
  integral_nonneg fun U => mul_nonneg (h U) (Real.exp_pos _).le

lemma mass_add (h1 : ∀ i, HasLinkLeftDeriv i.1 i.2 S (S1 i)) {f g : Config4 L T → ℝ} (hf : Continuous f)
    (hg : Continuous g) : mass S (fun U => f U + g U) = mass S f + mass S g := by
  unfold mass
  rw [← integral_add (integrable_mass h1 hf) (integrable_mass h1 hg)]
  exact integral_congr_ae (Eventually.of_forall fun U => add_mul _ _ _)

lemma mass_smul (c : ℝ) (f : Config4 L T → ℝ) : mass S (fun U => c * f U) = c * mass S f := by
  unfold mass
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun U => mul_assoc _ _ _)

lemma mass_congr {f g : Config4 L T → ℝ} (h : ∀ U, f U = g U) : mass S f = mass S g :=
  congrArg (mass S) (funext h)

lemma mass_schwarz (h1 : ∀ i, HasLinkLeftDeriv i.1 i.2 S (S1 i)) {w : Link4 L T → ℝ} (hw : ∀ e, 0 < w e)
    {f g : Direction L T → Config4 L T → ℝ} (hf : ∀ i, Continuous (f i)) (hg : ∀ i, Continuous (g i)) :
    mass S (fun U => ∑ i, f i U * g i U) ^ 2 ≤
      mass S (fun U => ∑ i, w i.1 * f i U ^ 2) * mass S (fun U => ∑ i, (w i.1)⁻¹ * g i U ^ 2) := by
  have ca : Continuous fun U => ∑ i, w i.1 * f i U ^ 2 :=
    continuous_finsetSum _ fun i _ => continuous_const.mul ((hf i).pow 2)
  have cb : Continuous fun U => ∑ i, f i U * g i U := continuous_finsetSum _ fun i _ => (hf i).mul (hg i)
  have cc : Continuous fun U => ∑ i, (w i.1)⁻¹ * g i U ^ 2 :=
    continuous_finsetSum _ fun i _ => continuous_const.mul ((hg i).pow 2)
  have key : ∀ t : ℝ, 0 ≤ mass S (fun U => ∑ i, w i.1 * f i U ^ 2) * (t * t) +
      2 * mass S (fun U => ∑ i, f i U * g i U) * t + mass S fun U => ∑ i, (w i.1)⁻¹ * g i U ^ 2 := by
    intro t
    have e : mass S (fun U => t * t * ∑ i, w i.1 * f i U ^ 2 + (2 * t * ∑ i, f i U * g i U +
        ∑ i, (w i.1)⁻¹ * g i U ^ 2)) = _ :=
      mass_add h1 (continuous_const.mul ca) ((continuous_const.mul cb).add cc)
    have e' : mass S (fun U => 2 * t * ∑ i, f i U * g i U + ∑ i, (w i.1)⁻¹ * g i U ^ 2) = _ :=
      mass_add h1 (continuous_const.mul cb) cc
    rw [e', mass_smul, mass_smul] at e
    have p : 0 ≤ mass S (fun U => t * t * ∑ i, w i.1 * f i U ^ 2 + (2 * t * ∑ i, f i U * g i U +
        ∑ i, (w i.1)⁻¹ * g i U ^ 2)) := mass_nonneg fun U => by
      have : t * t * ∑ i, w i.1 * f i U ^ 2 + (2 * t * ∑ i, f i U * g i U + ∑ i, (w i.1)⁻¹ * g i U ^ 2) =
          ∑ i, (w i.1)⁻¹ * (w i.1 * t * f i U + g i U) ^ 2 := by
        rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        have := (hw i.1).ne'
        field_simp
        ring
      rw [this]
      exact sum_nonneg fun i _ => mul_nonneg (inv_pos.mpr (hw i.1)).le (sq_nonneg _)
    rw [e] at p
    linarith
  have d := discrim_le_zero key
  unfold discrim at d
  nlinarith

lemma flow_continuous (h1 : ∀ i, HasLinkLeftDeriv i.1 i.2 S (S1 i)) {u : Config4 L T → ℝ}
    {D1 D2 : Direction L T → Config4 L T → ℝ} (hu : Wave u D1 D2) (w : Link4 L T → ℝ) :
    Continuous (flow w S1 D1 D2) :=
  continuous_finsetSum _ fun i _ => continuous_const.mul
    ((hu.second i).2.1.neg.add ((h1 i).2.1.mul (hu.first i).2.1))

lemma flow_form (h1 : ∀ i, HasLinkLeftDeriv i.1 i.2 S (S1 i)) {u : Config4 L T → ℝ}
    {D1 D2 : Direction L T → Config4 L T → ℝ} (hu : Wave u D1 D2) (w : Link4 L T → ℝ)
    {G : Config4 L T → ℝ} {G1 : Direction L T → Config4 L T → ℝ}
    (hG : ∀ i, HasLinkLeftDeriv i.1 i.2 G (G1 i)) :
    mass S (fun U => G U * flow w S1 D1 D2 U) = mass S fun U => ∑ i, G1 i U * (w i.1 * D1 i U) := by
  have h := dirichlet_form (S := S) (XS := fun e a => S1 (e, a)) (fun e a => h1 (e, a))
    (G := G) (XG := fun e a => G1 (e, a)) (fun e a => hG (e, a))
    (Xu := fun e a U => w e * D1 (e, a) U) (DXu := fun e a U => w e * D2 (e, a) U)
    fun e a => link_scale (w e) (hu.second (e, a))
  unfold mass flow
  refine Eq.trans ?_ (h.trans ?_)
  · refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    dsimp only
    rw [Fintype.sum_prod_type (f := fun i : Direction L T => w i.1 * (-D2 i U + S1 i U * D1 i U))]
    congr 2
    exact sum_congr rfl fun e _ => sum_congr rfl fun a _ => by ring
  · refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    dsimp only
    rw [Fintype.sum_prod_type (f := fun i : Direction L T => G1 i U * (w i.1 * D1 i U))]

lemma le_of_quadratic {t p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (h : t ^ 2 ≤ p * t + q) : t ≤ p + √q := by
  by_contra hn
  push Not at hn
  have s := Real.sqrt_nonneg q
  have e := Real.sq_sqrt hq
  nlinarith

theorem decay_of_energy (hS : Smooth 3 S) (h1 : ∀ i, HasLinkLeftDeriv i.1 i.2 S (S1 i))
    {w : Link4 L T → ℝ} (hw : ∀ e, 0 < w e) {ρ σ : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ)
    (energy : ∀ u D1 D2, Wave u D1 D2 → ρ * mass S (fun U => ∑ i, w i.1 * D1 i U ^ 2) ≤
      mass S fun U => flow w S1 D1 D2 U * flow 1 S1 D1 D2 U)
    (coarse : ∀ u D1 D2, Wave u D1 D2 → σ * mass S (fun U => flow w S1 D1 D2 U ^ 2) ≤
      mass S fun U => flow 1 S1 D1 D2 U ^ 2)
    {F G : Config4 L T → ℝ} {F1 G1 : Direction L T → Config4 L T → ℝ}
    (hF : ∀ i, HasLinkLeftDeriv i.1 i.2 F (F1 i)) (hG : ∀ i, HasLinkLeftDeriv i.1 i.2 G (G1 i)) :
    |mass S (fun U => (F U - mass S F / mass S 1) * G U)| ≤
      ρ⁻¹ * √(mass S fun U => ∑ i, w i.1 * F1 i U ^ 2) * √(mass S fun U => ∑ i, (w i.1)⁻¹ * G1 i U ^ 2) := by
  have cS : Continuous S := (h1 (default, 0)).1
  have cw := continuous_weight h1
  have half : ∀ U, Real.exp (-(1 / 2 * S U)) * Real.exp (-(1 / 2 * S U)) = Real.exp (-S U) := fun U => by
    rw [← Real.exp_add]; congr 1; ring
  have ch : Continuous fun U => Real.exp (-(1 / 2 * S U)) := (continuous_const.mul cS).neg.rexp
  have cF : Continuous F := (hF (default, 0)).1
  have cG : Continuous G := (hG (default, 0)).1
  set m := mass S F / mass S 1
  have zpos : 0 < mass S 1 := by
    unfold mass
    simpa using integral_exp_pos (integrable_of_continuous cw)
  let lift : {f : Config4 L T → ℝ // Continuous f} → C(Config4 L T, ℝ) := fun f =>
    ⟨fun U => f.1 U * Real.exp (-(1 / 2 * S U)), f.2.mul ch⟩
  have pair : ∀ f g, inner ℝ (embed (lift f)) (embed (lift g)) = mass S fun U => f.1 U * g.1 U := by
    intro f g
    rw [embed_inner]
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    change f.1 U * _ * (g.1 U * _) = f.1 U * g.1 U * _
    rw [← half]; ring
  set x := embed (lift ⟨fun U => F U - m, cF.sub continuous_const⟩)
  set z := embed (lift ⟨G, cG⟩)
  set A := mass S fun U => ∑ i, w i.1 * F1 i U ^ 2
  set B := mass S fun U => ∑ i, (w i.1)⁻¹ * G1 i U ^ 2
  have mean : ∫ U, lift ⟨fun U => F U - m, cF.sub continuous_const⟩ U * Real.exp (-(1 / 2 * S U))
      ∂configHaar4 L T = 0 := by
    have e : ∫ U, lift ⟨fun U => F U - m, cF.sub continuous_const⟩ U * Real.exp (-(1 / 2 * S U))
        ∂configHaar4 L T = mass S fun U => F U + -m * (1 : Config4 L T → ℝ) U := by
      refine integral_congr_ae (Eventually.of_forall fun U => ?_)
      change (F U - m) * _ * _ = (F U + -m * 1) * _
      rw [mul_assoc, half]; ring
    have s : mass S (fun U => F U + -m * (1 : Config4 L T → ℝ) U) = mass S F + mass S fun U =>
        -m * (1 : Config4 L T → ℝ) U := mass_add h1 cF (continuous_const.mul continuous_one)
    rw [e, s, mass_smul]
    simp only [m]
    field_simp
    ring
  have inside := poisson_density hS h1 mean
  have claim : ∀ y ∈ poissonImages S S1,
      |inner ℝ z y| ≤ √B * (ρ⁻¹ * √A + √(ρ⁻¹ * (√(σ⁻¹) * ‖y‖ * ‖y - x‖))) := by
    rintro y ⟨u, D1, D2, g, su, d1, d2, hg, rfl⟩
    have hu : Wave u D1 D2 := ⟨su, d1, d2⟩
    have c1 := flow_continuous h1 hu 1
    have cW := flow_continuous h1 hu w
    have eg : g = lift ⟨flow 1 S1 D1 D2, c1⟩ := by
      ext U
      rw [hg]
      change _ = flow 1 S1 D1 D2 U * _
      simp [flow]
    rw [eg]
    set y := embed (lift ⟨flow 1 S1 D1 D2, c1⟩)
    set v := embed (lift ⟨flow w S1 D1 D2, cW⟩)
    set W := mass S fun U => ∑ i, w i.1 * D1 i U ^ 2
    have W0 : 0 ≤ W := mass_nonneg fun U => sum_nonneg fun i _ => mul_nonneg (hw i.1).le (sq_nonneg _)
    have A0 : 0 ≤ A := mass_nonneg fun U => sum_nonneg fun i _ => mul_nonneg (hw i.1).le (sq_nonneg _)
    have B0 : 0 ≤ B := mass_nonneg fun U => sum_nonneg fun i _ =>
      mul_nonneg (inv_pos.mpr (hw i.1)).le (sq_nonneg _)
    have pz : inner ℝ z y = mass S fun U => ∑ i, D1 i U * G1 i U := by
      rw [pair, flow_form h1 hu 1 hG]
      exact mass_congr fun U => sum_congr rfl fun i _ => by simp [mul_comm]
    have sz : |inner ℝ z y| ≤ √B * √W := by
      rw [pz, ← Real.sqrt_mul B0, ← Real.sqrt_sq_eq_abs]
      refine Real.sqrt_le_sqrt ?_
      rw [mul_comm]
      exact mass_schwarz h1 hw (fun i => (d1 i).2.1) fun i => (hG i).2.1
    have hF' : ∀ i, HasLinkLeftDeriv i.1 i.2 (fun U => F U - m) (F1 i) := fun i =>
      ⟨(hF i).1.sub continuous_const, (hF i).2.1, fun U t => ((hF i).2.2 U t).sub_const m⟩
    have px : inner ℝ v x ≤ √A * √W := by
      have e : inner ℝ v x = mass S fun U => ∑ i, D1 i U * (w i.1 * F1 i U) := by
        rw [real_inner_comm, pair, flow_form h1 hu w hF']
        exact mass_congr fun U => sum_congr rfl fun i _ => by ring
      rw [e, ← Real.sqrt_mul A0]
      refine Real.le_sqrt_of_sq_le ?_
      have := mass_schwarz h1 hw (fun i => (d1 i).2.1) (g := fun i U => w i.1 * F1 i U)
        fun i => continuous_const.mul (hF i).2.1
      refine this.trans (le_of_eq ?_)
      rw [mul_comm]
      congr 1
      refine mass_congr fun U => sum_congr rfl fun i _ => ?_
      have := (hw i.1).ne'
      field_simp
    have pv : ρ * W ≤ inner ℝ v y := by rw [pair]; exact energy u D1 D2 hu
    have nv : ‖v‖ ≤ √(σ⁻¹) * ‖y‖ := by
      have e := coarse u D1 D2 hu
      have a1 : mass S (fun U => flow w S1 D1 D2 U ^ 2) = ‖v‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, pair]; exact mass_congr fun U => sq _
      have a2 : mass S (fun U => flow 1 S1 D1 D2 U ^ 2) = ‖y‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, pair]; exact mass_congr fun U => sq _
      rw [a1, a2] at e
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, Real.sq_sqrt (inv_pos.mpr hσ).le, ← div_eq_inv_mul, le_div_iff₀ hσ]
      linarith
    have quad : √W ^ 2 ≤ ρ⁻¹ * √A * √W + ρ⁻¹ * (√(σ⁻¹) * ‖y‖ * ‖y - x‖) := by
      have split : inner ℝ v y = inner ℝ v x + inner ℝ v (y - x) := by rw [← inner_add_right]; simp
      have cs : inner ℝ v (y - x) ≤ √(σ⁻¹) * ‖y‖ * ‖y - x‖ :=
        (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right nv (norm_nonneg _))
      rw [Real.sq_sqrt W0]
      have : ρ * W ≤ √A * √W + √(σ⁻¹) * ‖y‖ * ‖y - x‖ := by linarith
      calc W = ρ⁻¹ * (ρ * W) := by field_simp
        _ ≤ ρ⁻¹ * (√A * √W + √(σ⁻¹) * ‖y‖ * ‖y - x‖) :=
            mul_le_mul_of_nonneg_left this (inv_pos.mpr hρ).le
        _ = _ := by ring
    have ri := (inv_pos.mpr hρ).le
    exact sz.trans (mul_le_mul_of_nonneg_left (le_of_quadratic (by positivity) (by positivity) quad)
      (Real.sqrt_nonneg _))
  have closed : IsClosed {y : SquareIntegrable L T |
      |inner ℝ z y| ≤ √B * (ρ⁻¹ * √A + √(ρ⁻¹ * (√(σ⁻¹) * ‖y‖ * ‖y - x‖)))} := by
    refine isClosed_le (continuous_const.inner continuous_id).abs (continuous_const.mul
      (continuous_const.add (Real.continuous_sqrt.comp (continuous_const.mul ?_))))
    exact (continuous_const.mul continuous_norm).mul (continuous_id.sub continuous_const).norm
  have last := closure_minimal (fun y hy => claim y hy) closed inside
  have last' : |inner ℝ z x| ≤ √B * (ρ⁻¹ * √A + √(ρ⁻¹ * (√(σ⁻¹) * ‖x‖ * ‖x - x‖))) := last
  rw [sub_self, norm_zero, mul_zero, mul_zero, Real.sqrt_zero, add_zero, real_inner_comm, pair] at last'
  refine last'.trans (le_of_eq ?_)
  ring

def part (S1 D1 D2 : Direction L T → Config4 L T → ℝ) (e : Link4 L T) (U : Config4 L T) : ℝ :=
  ∑ a, (-D2 (e, a) U + S1 (e, a) U * D1 (e, a) U)

lemma flow_eq (w : Link4 L T → ℝ) (D1 D2 : Direction L T → Config4 L T → ℝ) (U : Config4 L T) :
    flow w S1 D1 D2 U = ∑ e, w e * part S1 D1 D2 e U := by
  unfold flow part
  rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun e _ => by rw [mul_sum]

lemma part_continuous (h1 : ∀ i, HasLinkLeftDeriv i.1 i.2 S (S1 i)) {u : Config4 L T → ℝ}
    {D1 D2 : Direction L T → Config4 L T → ℝ} (hu : Wave u D1 D2) (e : Link4 L T) :
    Continuous (part S1 D1 D2 e) :=
  continuous_finsetSum _ fun a _ => (hu.second (e, a)).2.1.neg.add
    ((h1 (e, a)).2.1.mul (hu.first (e, a)).2.1)

lemma mass_sum (h1 : ∀ i, HasLinkLeftDeriv i.1 i.2 S (S1 i)) {I : Type*} (s : Finset I)
    {f : I → Config4 L T → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    mass S (fun U => ∑ i ∈ s, f i U) = ∑ i ∈ s, mass S (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mass]
  | insert i s hi ih =>
    have e := mass_add h1 (hf i (mem_insert_self i s))
      (continuous_finsetSum s fun j hj => hf j (mem_insert_of_mem hj))
    rw [sum_insert hi, ← ih fun j hj => hf j (mem_insert_of_mem hj), ← e]
    exact mass_congr fun U => sum_insert hi

lemma adjoint (h1 : ∀ i, HasLinkLeftDeriv i.1 i.2 S (S1 i)) (i : Direction L T)
    {f f' g g' : Config4 L T → ℝ} (hf : HasLinkLeftDeriv i.1 i.2 f f') (hg : HasLinkLeftDeriv i.1 i.2 g g') :
    mass S (fun U => f U * (-g' U + S1 i U * g U)) = mass S fun U => f' U * g U := by
  have hw : HasLinkLeftDeriv i.1 i.2 (fun U => Real.exp (-S U)) fun U => -S1 i U * Real.exp (-S U) := by
    refine ⟨(h1 i).1.neg.rexp, (h1 i).2.1.neg.mul (h1 i).1.neg.rexp, fun U t => ?_⟩
    have := ((h1 i).2.2 U t).neg.exp
    rwa [mul_comm] at this
  have p := link_parts (link_mul hf hw) hg
  have c1 : Continuous fun U => f' U * g U := hf.2.1.mul hg.1
  have c2 : Continuous fun U => f U * (-g' U + S1 i U * g U) :=
    hf.1.mul (hg.2.1.neg.add ((h1 i).2.1.mul hg.1))
  have d : mass S (fun U => f' U * g U) - mass S (fun U => f U * (-g' U + S1 i U * g U)) =
      ∫ U, ((f' U * Real.exp (-S U) + f U * (-S1 i U * Real.exp (-S U))) * g U +
        f U * Real.exp (-S U) * g' U) ∂configHaar4 L T := by
    unfold mass
    rw [← integral_sub (integrable_mass h1 c1) (integrable_mass h1 c2)]
    exact integral_congr_ae (Eventually.of_forall fun U => by dsimp only; ring)
  have cw := continuous_weight h1
  have i1 : Integrable (fun U => (f' U * Real.exp (-S U) + f U * (-S1 i U * Real.exp (-S U))) * g U)
      (configHaar4 L T) :=
    integrable_of_continuous (((hf.2.1.mul cw).add (hf.1.mul ((h1 i).2.1.neg.mul cw))).mul hg.1)
  have i2 : Integrable (fun U => f U * Real.exp (-S U) * g' U) (configHaar4 L T) :=
    integrable_of_continuous ((hf.1.mul cw).mul hg.2.1)
  have sp := integral_add i1 i2
  linarith

lemma free_deriv {e f : Link4 L T} (ne : e ≠ f) {b : Fin 3} {g g' : Config4 L T → ℝ} (h : FreeOf e g)
    (hg : HasLinkLeftDeriv f b g g') : FreeOf e g' := by
  intro U x
  have at0 : ∀ V : Config4 L T, HasDerivAt (fun s => g (Function.update V f (V f * su2ExpAxis b s))) (g' V) 0 := by
    intro V
    have := hg.2.2 V 0
    rwa [su2ExpAxis_zero, mul_one, Function.update_eq_self] at this
  have same : (fun s => g (Function.update (Function.update U e x) f (Function.update U e x f * su2ExpAxis b s))) =
      fun s => g (Function.update U f (U f * su2ExpAxis b s)) := by
    funext s
    rw [Function.update_of_ne ne.symm, Function.update_comm ne, h]
  have a := at0 (Function.update U e x)
  rw [same] at a
  exact a.unique (at0 U)

theorem far_pair (h1 : ∀ i, HasLinkLeftDeriv i.1 i.2 S (S1 i)) {e f : Link4 L T} (ne : e ≠ f)
    (free : ∀ b, FreeOf e (S1 (f, b))) {u : Config4 L T → ℝ} {D1 D2 : Direction L T → Config4 L T → ℝ}
    (hu : Wave u D1 D2) : 0 ≤ mass S fun U => part S1 D1 D2 e U * part S1 D1 D2 f U := by
  obtain ⟨E1, E2, E3, e1, e2, e3, b1, b2⟩ := smooth_data hu.smooth
  obtain rfl : D1 = E1 := funext fun i => link_unique (hu.first i) (e1 i)
  have same : ∀ i, D2 i = E2 i i := fun i => link_unique (hu.second i) (e2 i i)
  have one : ∀ a b : Fin 3, 0 ≤ mass S fun U => (-D2 (f, b) U + S1 (f, b) U * D1 (f, b) U) *
      (-D2 (e, a) U + S1 (e, a) U * D1 (e, a) U) := by
    intro a b
    have hS : HasLinkLeftDeriv e a (S1 (f, b)) fun _ => 0 := (free b).hasDeriv (h1 (f, b)).2.1 a
    have t1 : HasLinkLeftDeriv e a (fun U => -D2 (f, b) U + S1 (f, b) U * D1 (f, b) U)
        fun U => -E3 (e, a) (f, b) (f, b) U + (0 * D1 (f, b) U + S1 (f, b) U * E2 (e, a) (f, b) U) := by
      have h := link_add (link_scale (-1) (e3 (e, a) (f, b) (f, b))) (link_mul hS (e2 (e, a) (f, b)))
      rw [same]
      simpa only [neg_one_mul] using h
    have s1 := adjoint h1 (e, a) t1 (e2 (e, a) (e, a))
    have swap : ∀ U, E3 (e, a) (f, b) (f, b) U = E3 (f, b) (e, a) (f, b) U := fun U => by
      have := b2 (f, b) (e, a) (f, b) U
      simp only [ne, ↓reduceIte] at this
      linarith
    have s2 := adjoint h1 (f, b) (e2 (f, b) (e, a)) (e3 (f, b) (e, a) (f, b))
    have comm : ∀ U, E2 (f, b) (e, a) U = E2 (e, a) (f, b) U := fun U => by
      have := b1 (f, b) (e, a) U
      simp only [ne.symm, ↓reduceIte] at this
      linarith
    have e4 : mass S (fun U => (-D2 (f, b) U + S1 (f, b) U * D1 (f, b) U) *
        (-D2 (e, a) U + S1 (e, a) U * D1 (e, a) U)) = mass S fun U => E2 (e, a) (f, b) U ^ 2 := by
      rw [same (e, a)]
      refine s1.trans (Eq.trans (mass_congr fun U => ?_) (s2.trans (mass_congr fun U => ?_)))
      · rw [swap]; ring
      · rw [comm]; ring
    rw [e4]
    exact mass_nonneg fun U => sq_nonneg _
  have c : ∀ i, Continuous fun U => -D2 i U + S1 i U * D1 i U := fun i =>
    (hu.second i).2.1.neg.add ((h1 i).2.1.mul (hu.first i).2.1)
  have expand : mass S (fun U => part S1 D1 D2 e U * part S1 D1 D2 f U) =
      ∑ a, ∑ b, mass S fun U => (-D2 (f, b) U + S1 (f, b) U * D1 (f, b) U) *
        (-D2 (e, a) U + S1 (e, a) U * D1 (e, a) U) := by
    have p : ∀ U, part S1 D1 D2 e U * part S1 D1 D2 f U = ∑ a, ∑ b, (-D2 (f, b) U + S1 (f, b) U * D1 (f, b) U) *
        (-D2 (e, a) U + S1 (e, a) U * D1 (e, a) U) := fun U => by
      unfold part
      rw [sum_mul_sum]
      exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => mul_comm _ _
    refine (mass_congr p).trans ((mass_sum h1 univ (f := fun a U => ∑ b, (-D2 (f, b) U + S1 (f, b) U *
      D1 (f, b) U) * (-D2 (e, a) U + S1 (e, a) U * D1 (e, a) U)) fun a _ =>
        continuous_finsetSum _ fun b _ => (c _).mul (c _)).trans ?_)
    exact sum_congr rfl fun a _ => mass_sum h1 univ (f := fun b U => (-D2 (f, b) U + S1 (f, b) U *
      D1 (f, b) U) * (-D2 (e, a) U + S1 (e, a) U * D1 (e, a) U)) fun b _ => (c _).mul (c _)
  rw [expand]
  exact sum_nonneg fun a _ => sum_nonneg fun b _ => one a b

end Decay

section Cell

open YMMassGap.MasterAssembly.SU2SchwingerDyson
open YMMassGap.QuantumRigidity.DobrushinParamagneticShift
open Results.YMPlaquetteGap (Fun action action_apply corner map_corner trace trace_congr trace_linear square
  squareAction continuous_qdot fibre fibre_action expect_shift expect_nonneg_of_block block_integral
  continuous_extend extend_update measurable bounded mem_plaqs card_through_le plaquette_unique continuous_trace
  abs_trace_le)

def Turns (i : Fin 4) (a : Fin 3) (f f' : (Fin 4 → SU2) → ℝ) : Prop :=
  Continuous f ∧ Continuous f' ∧ ∀ (u : Fin 4 → SU2) (t : ℝ),
    HasDerivAt (fun s => f (Function.update u i (u i * su2ExpAxis a s)))
      (f' (Function.update u i (u i * su2ExpAxis a t))) t

def local4 (S1 D1 D2 : Fin 4 → Fin 3 → (Fin 4 → SU2) → ℝ) (i : Fin 4) (v : Fin 4 → SU2) : ℝ :=
  ∑ a, (-D2 i a v + S1 i a v * D1 i a v)

def size4 (D1 : Fin 4 → Fin 3 → (Fin 4 → SU2) → ℝ) (i : Fin 4) (v : Fin 4 → SU2) : ℝ := ∑ a, D1 i a v ^ 2

def tilt4 (b : ℝ) (h : Fin 4 → Fin 4 → ℝ) (i : Fin 4) (v : Fin 4 → SU2) : ℝ :=
  b * SU2.normTrace (square v) - qdot (v i).1 (h i) / 5

def cellForm (ρ κ A b : ℝ) (h : Fin 4 → Fin 4 → ℝ) (S1 D1 D2 : Fin 4 → Fin 3 → (Fin 4 → SU2) → ℝ)
    (v : Fin 4 → SU2) : ℝ :=
  ∑ i, (local4 S1 D1 D2 i v ^ 2 / 6 + ∑ j ∈ univ.erase i, local4 S1 D1 D2 i v * local4 S1 D1 D2 j v +
    A * (tilt4 b h i v * size4 D1 i v) - ρ * size4 D1 i v - κ * local4 S1 D1 D2 i v ^ 2)

def LangevinCell (β ρ κ A : ℝ) : Prop :=
  ∀ (b : ℝ) (h : Fin 4 → Fin 4 → ℝ), 0 ≤ b → b ≤ β → (∀ i, √(qnormSq (h i)) ≤ 5 * β) →
    ∀ (u : (Fin 4 → SU2) → ℝ) (S1 D1 D2 : Fin 4 → Fin 3 → (Fin 4 → SU2) → ℝ),
      (∀ i a, Turns i a (fun v => -squareAction b h v) (S1 i a)) → (∀ i a, Turns i a u (D1 i a)) →
      (∀ i a, Turns i a (D1 i a) (D2 i a)) →
        0 ≤ gibbsExpect (squareAction b h) (cellForm ρ κ A b h S1 D1 D2)

variable {L T : ℕ} [NeZero L] [NeZero T]

lemma negOne_mul_coord (x : SU2) (k : Fin 4) : (SU2.negOne * x).1 k = -x.1 k := by
  change SU2.qmul SU2.negOne.1 x.1 k = -x.1 k
  fin_cases k <;> simp [SU2.qmul, SU2.negOne]

lemma trace_neg (hL : 2 ≤ L) (hT : 2 ≤ T) {q : Plaq L T} (hq : q ∈ plaqs L T) {e : Link4 L T}
    (he : e ∈ edges q) (V : Config4 L T) :
    trace q (Function.update V e (SU2.negOne * V e)) = -trace q V := by
  obtain ⟨s, hs⟩ := trace_linear hL hT hq he V
  have h1 := hs (V e)
  rw [Function.update_eq_self] at h1
  rw [hs, h1]
  simp only [qdot, negOne_mul_coord]
  ring

lemma outside_field (hL : 2 ≤ L) (hT : 2 ≤ T) {w : Plaq L T → ℝ} {p : Plaq L T} (hp : p ∈ plaqs L T)
    {U : Config4 L T} {h : Fin 4 → Fin 4 → ℝ} {c : ℝ}
    (eq : ∀ u, fibre (action w) (corner hL hT p hp) U u = squareAction (w p) h u + c) (u : Fin 4 → SU2)
    (i : Fin 4) : qdot (u i).1 (h i) = ∑ q ∈ ((plaqs L T).erase p).filter (fun q => corner hL hT p hp i ∈ edges q),
      w q * trace q (Function.extend (corner hL hT p hp) u U) := by
  classical
  set ι := corner hL hT p hp
  set V := Function.extend ι u U
  have vi : V (ι i) = u i := ι.injective.extend_apply _ _ _
  set u' := Function.update u i (SU2.negOne * u i)
  have ev : Function.extend ι u' U = Function.update V (ι i) (SU2.negOne * V (ι i)) := by
    rw [vi]; exact (extend_update ι u U i _).symm
  have edge : ι i ∈ edges p := by rw [← map_corner hL hT p hp]; exact mem_map_of_mem _ (mem_univ i)
  have a1 : action w V = w p * SU2.normTrace (square u) + ∑ k, qdot (u k).1 (h k) + c := eq u
  have a2 : action w (Function.update V (ι i) (SU2.negOne * V (ι i))) =
      w p * SU2.normTrace (square u') + ∑ k, qdot (u' k).1 (h k) + c := by rw [← ev]; exact eq u'
  have t1 : SU2.normTrace (square u) = trace p V := by
    rw [Results.YMPlaquetteGap.trace_eq_square hL hT p hp]
    congr 2; funext k; exact (ι.injective.extend_apply u U k).symm
  have t2 : SU2.normTrace (square u') = -trace p V := by
    rw [← trace_neg hL hT hp edge V, ← ev, Results.YMPlaquetteGap.trace_eq_square hL hT p hp]
    congr 2; funext k; exact (ι.injective.extend_apply u' U k).symm
  have s1 : ∑ k, qdot (u k).1 (h k) - ∑ k, qdot (u' k).1 (h k) = 2 * qdot (u i).1 (h i) := by
    rw [← sum_sub_distrib, sum_eq_single i]
    · simp only [u', Function.update_self, qdot, negOne_mul_coord]; ring
    · intro k _ hk; simp [u', hk]
    · exact fun hh => absurd (mem_univ i) hh
  have s2 : action w V - action w (Function.update V (ι i) (SU2.negOne * V (ι i))) =
      2 * ∑ q ∈ (plaqs L T).filter (fun q => ι i ∈ edges q), w q * trace q V := by
    rw [action_apply, action_apply, ← sum_sub_distrib, sum_filter, mul_sum]
    refine sum_congr rfl fun q hq => ?_
    split_ifs with he
    · rw [trace_neg hL hT hq he]; ring
    · have : trace q (Function.update V (ι i) (SU2.negOne * V (ι i))) = trace q V :=
        trace_congr fun l hl => Function.update_of_ne (fun hh => he (by rw [← hh]; exact hl)) _ _
      rw [this]; ring
  have s3 : ∑ q ∈ (plaqs L T).filter (fun q => ι i ∈ edges q), w q * trace q V =
      w p * trace p V + ∑ q ∈ ((plaqs L T).erase p).filter (fun q => ι i ∈ edges q), w q * trace q V := by
    rw [← add_sum_erase _ _ (mem_filter.mpr ⟨hp, edge⟩)]
    congr 2
    ext q; simp only [mem_filter, mem_erase]; tauto
  rw [a1, a2, t1, t2, s3] at s2
  linarith

def tilt (w : Plaq L T → ℝ) (p : Plaq L T) (e : Link4 L T) (U : Config4 L T) : ℝ :=
  w p * trace p U - (∑ q ∈ ((plaqs L T).erase p).filter (fun q => e ∈ edges q), w q * trace q U) / 5

def size (D1 : Direction L T → Config4 L T → ℝ) (e : Link4 L T) (U : Config4 L T) : ℝ := ∑ a, D1 (e, a) U ^ 2

def cell (ρ κ A : ℝ) (w : Plaq L T → ℝ) (S1 D1 D2 : Direction L T → Config4 L T → ℝ) (p : Plaq L T)
    (U : Config4 L T) : ℝ :=
  ∑ e ∈ edges p, (part S1 D1 D2 e U ^ 2 / 6 +
    ∑ f ∈ (edges p).erase e, part S1 D1 D2 e U * part S1 D1 D2 f U +
      A * (tilt w p e U * size D1 e U) - ρ * size D1 e U - κ * part S1 D1 D2 e U ^ 2)

variable {w : Plaq L T → ℝ} {S1 : Direction L T → Config4 L T → ℝ}

lemma size_continuous {u : Config4 L T → ℝ} {D1 D2 : Direction L T → Config4 L T → ℝ}
    (hu : Wave u D1 D2) (e : Link4 L T) : Continuous (size D1 e) :=
  continuous_finsetSum _ fun a _ => (hu.first (e, a)).2.1.pow 2

lemma tilt_continuous (p : Plaq L T) (e : Link4 L T) : Continuous (tilt w p e) :=
  (continuous_const.mul (continuous_trace p)).sub
    ((continuous_finsetSum _ fun q _ => continuous_const.mul (continuous_trace q)).div_const 5)

lemma cell_continuous (ρ κ A : ℝ) (h1 : ∀ i, HasLinkLeftDeriv i.1 i.2 (fun U => -action w U) (S1 i))
    {u : Config4 L T → ℝ} {D1 D2 : Direction L T → Config4 L T → ℝ} (hu : Wave u D1 D2) (p : Plaq L T) :
    Continuous (cell ρ κ A w S1 D1 D2 p) := by
  have cp := part_continuous h1 hu
  have cs := size_continuous hu
  exact continuous_finsetSum _ fun e _ => ((((((cp e).pow 2).div_const 6).add
    (continuous_finsetSum _ fun f _ => (cp e).mul (cp f))).add
      (continuous_const.mul ((tilt_continuous p e).mul (cs e)))).sub (continuous_const.mul (cs e))).sub
        (continuous_const.mul ((cp e).pow 2))

theorem cell_nonneg {β ρ κ A : ℝ} (g : LangevinCell β ρ κ A) (hL : 3 ≤ L) (hT : 3 ≤ T)
    (hw0 : ∀ q, 0 ≤ w q) (hw1 : ∀ q, w q ≤ β)
    (h1 : ∀ i, HasLinkLeftDeriv i.1 i.2 (fun U => -action w U) (S1 i))
    {u : Config4 L T → ℝ} {D1 D2 : Direction L T → Config4 L T → ℝ} (hu : Wave u D1 D2) {p : Plaq L T}
    (hp : p ∈ plaqs L T) : 0 ≤ mass (fun U => -action w U) (cell ρ κ A w S1 D1 D2 p) := by
  classical
  have hL2 : 2 ≤ L := by omega
  have hT2 : 2 ≤ T := by omega
  set ι := corner hL2 hT2 p hp
  set G : Fun (Link4 L T) := ⟨cell ρ κ A w S1 D1 D2 p, cell_continuous ρ κ A h1 hu p⟩
  have key : 0 ≤ gibbsExpect (action w) G := by
    refine expect_nonneg_of_block (action w) G (univ.map ι) fun U => ?_
    rw [block_integral ι U fun W => G W * Real.exp (action w W)]
    obtain ⟨h, c, hh, eq⟩ := fibre_action hL hT hw0 hw1 hp U
    set back : (Fin 4 → SU2) → Config4 L T := fun v => Function.extend ι v U
    have cb : Continuous back := continuous_extend ι U
    have at_i : ∀ v i, back v (ι i) = v i := fun v i => ι.injective.extend_apply _ _ _
    have turn : ∀ (i : Fin 4) (a : Fin 3) {f f' : Config4 L T → ℝ}, HasLinkLeftDeriv (ι i) a f f' →
        Turns i a (fun v => f (back v)) fun v => f' (back v) := by
      intro i a f f' hf
      refine ⟨hf.1.comp cb, hf.2.1.comp cb, fun v t => ?_⟩
      have := hf.2.2 (back v) t
      rw [at_i] at this
      simpa only [back, extend_update] using this
    have small := g (w p) h (hw0 p) (hw1 p) hh (fun v => u (back v)) (fun i a v => S1 (ι i, a) (back v))
      (fun i a v => D1 (ι i, a) (back v)) (fun i a v => D2 (ι i, a) (back v))
      (fun i a => by
        have t := turn i a (h1 (ι i, a))
        have e : (fun v => -squareAction (w p) h v) = fun v => -action w (back v) + c := by
          funext v
          have : action w (back v) = squareAction (w p) h v + c := eq v
          rw [this]; ring
        refine ⟨(squareAction (w p) h).continuous.neg, t.2.1, fun v s => ?_⟩
        rw [e]
        exact (t.2.2 v s).add_const c)
      (fun i a => turn i a (hu.first (ι i, a))) fun i a => turn i a (hu.second (ι i, a))
    have same : ∀ v, G (back v) = cellForm ρ κ A (w p) h (fun i a v => S1 (ι i, a) (back v))
        (fun i a v => D1 (ι i, a) (back v)) (fun i a v => D2 (ι i, a) (back v)) v := by
      intro v
      change cell ρ κ A w S1 D1 D2 p (back v) = _
      unfold cell cellForm
      rw [← map_corner hL2 hT2 p hp, sum_map]
      refine sum_congr rfl fun i _ => ?_
      rw [← map_erase, sum_map]
      have t : tilt w p (ι i) (back v) = tilt4 (w p) h i v := by
        unfold tilt tilt4
        rw [outside_field hL2 hT2 hp eq v i]
        congr 2
        rw [Results.YMPlaquetteGap.trace_eq_square hL2 hT2 p hp]
        congr 2; funext k; exact at_i v k
      rw [t]
      rfl
    have z := gibbsPartition_pos (measurable (fibre (action w) ι U)) (bounded (fibre (action w) ι U))
    have : ∫ v, G (Function.extend ι v U) * Real.exp (action w (Function.extend ι v U)) ∂piHaar (Fin 4) =
        gibbsPartition (fibre (action w) ι U) * gibbsExpect (fibre (action w) ι U)
          (cellForm ρ κ A (w p) h (fun i a v => S1 (ι i, a) (back v))
            (fun i a v => D1 (ι i, a) (back v)) (fun i a v => D2 (ι i, a) (back v))) := by
      unfold gibbsExpect
      rw [← mul_assoc, mul_inv_cancel₀ z.ne', one_mul]
      exact integral_congr_ae (Eventually.of_forall fun v => by
        change G (back v) * _ = _
        rw [same]; rfl)
    rw [this, expect_shift eq]
    exact mul_nonneg z.le small
  have z := gibbsPartition_pos (measurable (action w)) (bounded (action w))
  have e : mass (fun U => -action w U) (cell ρ κ A w S1 D1 D2 p) =
      gibbsPartition (action w) * gibbsExpect (action w) G := by
    unfold mass gibbsExpect
    rw [← mul_assoc, mul_inv_cancel₀ z.ne', one_mul]
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    change _ * Real.exp (- -action w U) = _ * Real.exp (action w U)
    rw [neg_neg]; rfl
  rw [e]
  exact mul_nonneg z.le key

def through (e : Link4 L T) : Finset (Plaq L T) := (plaqs L T).filter fun q => e ∈ edges q

lemma card_edges (hL : 2 ≤ L) (hT : 2 ≤ T) {q : Plaq L T} (hq : q ∈ plaqs L T) : (edges q).card = 4 := by
  rw [← map_corner hL hT q hq, card_map, card_univ, Fintype.card_fin]

lemma swap_sum {M : Type*} [AddCommMonoid M] (X : Plaq L T → Link4 L T → M) :
    ∑ p ∈ plaqs L T, ∑ e ∈ edges p, X p e = ∑ e, ∑ p ∈ through e, X p e := by
  refine sum_comm' fun p e => ?_
  simp [through]

theorem card_through (hL : 2 ≤ L) (hT : 2 ≤ T) (e : Link4 L T) : (through e).card = 6 := by
  have total : ∑ e : Link4 L T, (through e).card = ∑ _e : Link4 L T, 6 := by
    have h := swap_sum (L := L) (T := T) fun _ _ => (1 : ℕ)
    simp only [sum_const, smul_eq_mul, mul_one] at h
    rw [← h, sum_congr rfl fun p hp => card_edges hL hT hp, sum_const, sum_const, smul_eq_mul, smul_eq_mul]
    have c1 : (plaqs L T).card = Fintype.card (Site4 L T) * 6 := by
      unfold plaqs
      rw [card_product, card_univ]
      congr 1
    have c2 : (univ : Finset (Link4 L T)).card = Fintype.card (Site4 L T) * 4 := by
      rw [card_univ, Fintype.card_prod, Fintype.card_fin]
    rw [c1, c2]; ring
  have le : ∀ e ∈ (univ : Finset (Link4 L T)), (through e).card ≤ 6 := fun e _ => card_through_le e
  exact (sum_eq_sum_iff_of_le le).mp total e (mem_univ e)

lemma tilt_zero (hL : 2 ≤ L) (hT : 2 ≤ T) (e : Link4 L T) (U : Config4 L T) :
    ∑ p ∈ through e, tilt w p e U = 0 := by
  classical
  set t := ∑ q ∈ through e, w q * trace q U
  have one : ∀ p ∈ through e, tilt w p e U = 6 / 5 * (w p * trace p U) - t / 5 := by
    intro p hp
    have s : t = w p * trace p U + ∑ q ∈ ((plaqs L T).erase p).filter (fun q => e ∈ edges q), w q * trace q U := by
      refine (add_sum_erase (through e) (fun q => w q * trace q U) hp).symm.trans ?_
      congr 2
      ext q; simp only [through, mem_filter, mem_erase]; tauto
    unfold tilt
    rw [s]; ring
  rw [sum_congr rfl one, sum_sub_distrib, ← mul_sum, sum_const, card_through hL hT]
  change 6 / 5 * t - 6 • (t / 5) = 0
  rw [nsmul_eq_mul]; push_cast; ring

def Near (e f : Link4 L T) : Prop := ∃ q ∈ plaqs L T, e ∈ edges q ∧ f ∈ edges q

open Classical in
lemma near_count (hL : 3 ≤ L) (hT : 3 ≤ T) (e : Link4 L T) (X : Link4 L T → ℝ) :
    ∑ p ∈ through e, ∑ f ∈ (edges p).erase e, X f = ∑ f ∈ (univ.erase e).filter (Near e), X f := by
  rw [← sum_biUnion]
  · refine sum_congr ?_ fun _ _ => rfl
    ext f
    simp only [mem_biUnion, through, mem_filter, mem_erase, mem_univ, and_true, Near]
    exact ⟨fun ⟨q, ⟨h1, h2⟩, h3, h4⟩ => ⟨h3, q, h1, h2, h4⟩, fun ⟨h3, q, h1, h2, h4⟩ => ⟨q, ⟨h1, h2⟩, h3, h4⟩⟩
  · intro p hp q hq hpq
    obtain ⟨p1, p2⟩ := mem_filter.mp (mem_coe.mp hp)
    obtain ⟨q1, q2⟩ := mem_filter.mp (mem_coe.mp hq)
    refine disjoint_left.mpr fun f hf hf' => hpq ?_
    obtain ⟨n1, f1⟩ := mem_erase.mp hf
    exact plaquette_unique hL hT (mem_plaqs.mp p1) (mem_plaqs.mp q1) n1.symm p2 f1 q2 (mem_erase.mp hf').2

def weighted (A : ℝ) (w : Plaq L T → ℝ) (θ : Link4 L T → ℝ) (S1 D1 D2 : Direction L T → Config4 L T → ℝ)
    (p : Plaq L T) (U : Config4 L T) : ℝ :=
  ∑ e ∈ edges p, θ e * (part S1 D1 D2 e U ^ 2 / 6 +
    ∑ f ∈ (edges p).erase e, part S1 D1 D2 e U * part S1 D1 D2 f U + A * (tilt w p e U * size D1 e U))

open Classical in
theorem split_flow (hL : 3 ≤ L) (hT : 3 ≤ T) (A : ℝ) (θ : Link4 L T → ℝ)
    (D1 D2 : Direction L T → Config4 L T → ℝ) (U : Config4 L T) :
    flow θ S1 D1 D2 U * flow 1 S1 D1 D2 U = ∑ p ∈ plaqs L T, weighted A w θ S1 D1 D2 p U +
      ∑ e, ∑ f ∈ (univ.erase e).filter (fun f => ¬ Near e f), θ e * (part S1 D1 D2 e U * part S1 D1 D2 f U) := by
  set P := fun e => part S1 D1 D2 e U
  have h1 : ∑ p ∈ plaqs L T, weighted A w θ S1 D1 D2 p U =
      ∑ e, θ e * (P e ^ 2 + ∑ f ∈ (univ.erase e).filter (Near e), P e * P f) := by
    unfold weighted
    rw [swap_sum fun p e => θ e * (part S1 D1 D2 e U ^ 2 / 6 +
      ∑ f ∈ (edges p).erase e, part S1 D1 D2 e U * part S1 D1 D2 f U + A * (tilt w p e U * size D1 e U))]
    refine sum_congr rfl fun e _ => ?_
    have z : ∑ p ∈ through e, A * (tilt w p e U * size D1 e U) = 0 := by
      rw [← mul_sum, ← sum_mul, tilt_zero (by omega) (by omega), zero_mul, mul_zero]
    rw [← mul_sum, sum_add_distrib, sum_add_distrib, near_count hL hT e fun f => P e * P f, z,
      sum_const, card_through (by omega) (by omega), nsmul_eq_mul]
    push_cast; ring
  rw [h1, flow_eq, flow_eq, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  have h2 : ∑ f, (1 : Link4 L T → ℝ) f * part S1 D1 D2 f U = P e + (∑ f ∈ (univ.erase e).filter (Near e), P f +
      ∑ f ∈ (univ.erase e).filter (fun f => ¬ Near e f), P f) := by
    rw [sum_filter_add_sum_filter_not, add_sum_erase _ _ (mem_univ e)]
    exact sum_congr rfl fun f _ => one_mul _
  rw [h2, ← mul_sum, ← mul_sum, ← mul_sum]
  change θ e * P e * _ = _
  ring

lemma tilt_le {β : ℝ} (hL : 2 ≤ L) (hT : 2 ≤ T) (hw0 : ∀ q, 0 ≤ w q) (hw1 : ∀ q, w q ≤ β) {p : Plaq L T}
    (hp : p ∈ plaqs L T) {e : Link4 L T} (he : e ∈ edges p) (U : Config4 L T) : |tilt w p e U| ≤ 2 * β := by
  classical
  have one : ∀ q, |w q * trace q U| ≤ β := fun q => by
    rw [abs_mul, abs_of_nonneg (hw0 q)]
    calc w q * |trace q U| ≤ w q * 1 := mul_le_mul_of_nonneg_left (abs_trace_le q U) (hw0 q)
      _ ≤ β := by rw [mul_one]; exact hw1 q
  have c : (((plaqs L T).erase p).filter fun q => e ∈ edges q).card = 5 := by
    have : ((plaqs L T).erase p).filter (fun q => e ∈ edges q) = (through e).erase p := by
      ext q; simp only [through, mem_filter, mem_erase]; tauto
    have m : p ∈ through e := mem_filter.mpr ⟨hp, he⟩
    rw [this, card_erase_of_mem m, card_through hL hT]
  have s : |∑ q ∈ ((plaqs L T).erase p).filter (fun q => e ∈ edges q), w q * trace q U| ≤ 5 * β := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun q _ => one q).trans (le_of_eq ?_))
    rw [sum_const, c, nsmul_eq_mul]; norm_num
  unfold tilt
  obtain ⟨a1, a2⟩ := abs_le.mp (one p)
  obtain ⟨b1, b2⟩ := abs_le.mp s
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma size_nonneg (D1 : Direction L T → Config4 L T → ℝ) (e : Link4 L T) (U : Config4 L T) : 0 ≤ size D1 e U :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem weighted_ge {β ρ κ A s t : ℝ} (hL : 2 ≤ L) (hT : 2 ≤ T) (hw0 : ∀ q, 0 ≤ w q) (hw1 : ∀ q, w q ≤ β)
    {p : Plaq L T} (hp : p ∈ plaqs L T) {θ : Link4 L T → ℝ}
    (lo : ∀ e ∈ edges p, t ≤ θ e) (hi : ∀ e ∈ edges p, θ e ≤ t * (1 + s))
    (D1 D2 : Direction L T → Config4 L T → ℝ) (U : Config4 L T) :
    t * cell ρ κ A w S1 D1 D2 p U + t * (ρ - 2 * s * β * |A|) * ∑ e ∈ edges p, size D1 e U +
      t * (κ - 3 * s) * ∑ e ∈ edges p, part S1 D1 D2 e U ^ 2 ≤ weighted A w θ S1 D1 D2 p U := by
  classical
  set P := fun e => part S1 D1 D2 e U
  set N := fun e => size D1 e U
  have hβ : 0 ≤ β := (hw0 p).trans (hw1 p)
  have cross : ∑ e ∈ edges p, ∑ f ∈ (edges p).erase e, (P e ^ 2 + P f ^ 2) / 2 = 3 * ∑ e ∈ edges p, P e ^ 2 := by
    have e1 : ∀ e ∈ edges p, ∑ f ∈ (edges p).erase e, (P e ^ 2 + P f ^ 2) / 2 =
        P e ^ 2 + (∑ f ∈ edges p, P f ^ 2) / 2 := by
      intro e he
      have s1 := add_sum_erase (edges p) (fun f => P f ^ 2) he
      rw [← sum_div, sum_add_distrib, sum_const, card_erase_of_mem he, card_edges hL hT hp, nsmul_eq_mul]
      push_cast
      linarith
    rw [sum_congr rfl e1, sum_add_distrib, sum_const, card_edges hL hT hp, nsmul_eq_mul]
    push_cast; ring
  have each : ∀ e ∈ edges p, t * (P e ^ 2 / 6 + ∑ f ∈ (edges p).erase e, P e * P f + A * (tilt w p e U * N e) -
      ρ * N e - κ * P e ^ 2) + t * (ρ - 2 * s * β * |A|) * N e + t * κ * P e ^ 2 -
        t * s * ∑ f ∈ (edges p).erase e, (P e ^ 2 + P f ^ 2) / 2 ≤
      θ e * (P e ^ 2 / 6 + ∑ f ∈ (edges p).erase e, P e * P f + A * (tilt w p e U * N e)) := by
    intro e he
    have d0 : 0 ≤ θ e - t := sub_nonneg.mpr (lo e he)
    have d1 : θ e - t ≤ t * s := by have := hi e he; linarith
    have n0 : 0 ≤ N e := size_nonneg D1 e U
    have q0 : 0 ≤ ∑ f ∈ (edges p).erase e, (P e ^ 2 + P f ^ 2) / 2 := sum_nonneg fun f _ => by positivity
    have q1 : -∑ f ∈ (edges p).erase e, (P e ^ 2 + P f ^ 2) / 2 ≤ ∑ f ∈ (edges p).erase e, P e * P f := by
      rw [← sum_neg_distrib]
      exact sum_le_sum fun f _ => by nlinarith [sq_nonneg (P e + P f)]
    have r0 : 0 ≤ 2 * β * |A| * N e := by positivity
    have r1 : -(2 * β * |A| * N e) ≤ A * (tilt w p e U * N e) := by
      have := neg_abs_le (A * (tilt w p e U * N e))
      have b : |A * (tilt w p e U * N e)| ≤ 2 * β * |A| * N e := by
        rw [abs_mul, abs_mul, abs_of_nonneg n0]
        have := mul_le_mul_of_nonneg_right (tilt_le hL hT hw0 hw1 hp he U) n0
        calc |A| * (|tilt w p e U| * N e) ≤ |A| * (2 * β * N e) := mul_le_mul_of_nonneg_left this (abs_nonneg _)
          _ = _ := by ring
      linarith
    have m1 := mul_le_mul_of_nonneg_left q1 d0
    have m2 := mul_le_mul_of_nonneg_left r1 d0
    have m3 := mul_le_mul_of_nonneg_right d1 q0
    have m4 := mul_le_mul_of_nonneg_right d1 r0
    have m5 : 0 ≤ (θ e - t) * (P e ^ 2 / 6) := mul_nonneg d0 (by positivity)
    linarith
  have total := sum_le_sum each
  have left : ∑ e ∈ edges p, (t * (P e ^ 2 / 6 + ∑ f ∈ (edges p).erase e, P e * P f + A * (tilt w p e U * N e) -
      ρ * N e - κ * P e ^ 2) + t * (ρ - 2 * s * β * |A|) * N e + t * κ * P e ^ 2 -
        t * s * ∑ f ∈ (edges p).erase e, (P e ^ 2 + P f ^ 2) / 2) =
      t * cell ρ κ A w S1 D1 D2 p U + t * (ρ - 2 * s * β * |A|) * ∑ e ∈ edges p, N e +
        t * (κ - 3 * s) * ∑ e ∈ edges p, P e ^ 2 := by
    rw [sum_sub_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum, cross]
    unfold cell
    ring
  rw [left] at total
  exact total

lemma far_free {e f : Link4 L T} (ne : e ≠ f) (far : ¬ Near e f)
    (h1 : ∀ i, HasLinkLeftDeriv i.1 i.2 (fun U => -action w U) (S1 i)) (b : Fin 3) : FreeOf e (S1 (f, b)) := by
  classical
  set Q : Config4 L T → ℝ := fun U => ∑ q ∈ (plaqs L T).filter (fun q => f ∉ edges q), w q * trace q U
  have cQ : Continuous Q := continuous_finsetSum _ fun q _ => continuous_const.mul (continuous_trace q)
  have fQ : FreeOf f Q := fun U x => sum_congr rfl fun q hq => by
    exact congrArg (w q * ·) (trace_congr fun l hl =>
      Function.update_of_ne (fun hh => (mem_filter.mp hq).2 (by rw [← hh]; exact hl)) _ _)
  have d := link_add (h1 (f, b)) (fQ.hasDeriv cQ b)
  have fP : FreeOf e fun U => -action w U + Q U := by
    have eP : ∀ U, -action w U + Q U = -∑ q ∈ (plaqs L T).filter (fun q => f ∈ edges q), w q * trace q U := by
      intro U
      rw [action_apply, ← sum_filter_add_sum_filter_not (plaqs L T) fun q => f ∈ edges q]
      simp only [Q]
      ring
    intro U x
    change -action w (Function.update U e x) + Q (Function.update U e x) = -action w U + Q U
    rw [eP, eP]
    congr 1
    refine sum_congr rfl fun q hq => ?_
    obtain ⟨q1, q2⟩ := mem_filter.mp hq
    exact congrArg (w q * ·) (trace_congr fun l hl =>
      Function.update_of_ne (fun hh => far ⟨q, q1, by rw [← hh]; exact hl, q2⟩) _ _)
  have := free_deriv ne fP d
  simpa using this

lemma mass_bound {S : Config4 L T → ℝ} (h1 : ∀ i, HasLinkLeftDeriv i.1 i.2 S (S1 i)) {r : ℝ}
    {a b c d : Config4 L T → ℝ} (ca : Continuous a) (cb : Continuous b) (cc : Continuous c) (cd : Continuous d)
    (point : ∀ U, r * a U + (b U + c U) ≤ d U) (hb : 0 ≤ mass S b) (hc : 0 ≤ mass S c) :
    r * mass S a ≤ mass S d := by
  have e1 : mass S (fun U => r * a U + (b U + c U)) = mass S (fun U => r * a U) + mass S fun U => b U + c U :=
    mass_add h1 (continuous_const.mul ca) (cb.add cc)
  have e2 : mass S (fun U => b U + c U) = mass S b + mass S c := mass_add h1 cb cc
  have e3 := mass_smul (S := S) r a
  have m : mass S (fun U => r * a U + (b U + c U)) ≤ mass S d :=
    mass_mono h1 ((continuous_const.mul ca).add (cb.add cc)) cd point
  linarith

structure Gentle (θ : Link4 L T → ℝ) (s : ℝ) : Prop where
  pos : ∀ e, 0 < θ e
  close : ∀ p ∈ plaqs L T, ∃ t, 0 < t ∧ (∀ e ∈ edges p, t ≤ θ e) ∧ ∀ e ∈ edges p, θ e ≤ t * (1 + s)

lemma far_sum (h1 : ∀ i, HasLinkLeftDeriv i.1 i.2 (fun U => -action w U) (S1 i)) {θ : Link4 L T → ℝ}
    (hθ : ∀ e, 0 ≤ θ e) {u : Config4 L T → ℝ} {D1 D2 : Direction L T → Config4 L T → ℝ} (hu : Wave u D1 D2) :
    open Classical in 0 ≤ mass (fun U => -action w U) (fun U => ∑ e, ∑ f ∈ (univ.erase e).filter (fun f => ¬ Near e f),
      θ e * (part S1 D1 D2 e U * part S1 D1 D2 f U)) := by
  classical
  have cp := part_continuous h1 hu
  have c : ∀ e f : Link4 L T, Continuous fun U => θ e * (part S1 D1 D2 e U * part S1 D1 D2 f U) := fun e f =>
    continuous_const.mul ((cp e).mul (cp f))
  rw [mass_sum h1 univ (f := fun e U => ∑ f ∈ (univ.erase e).filter (fun f => ¬ Near e f),
    θ e * (part S1 D1 D2 e U * part S1 D1 D2 f U)) fun e _ => continuous_finsetSum _ fun f _ => c e f]
  refine sum_nonneg fun e _ => ?_
  rw [mass_sum h1 _ (f := fun f U => θ e * (part S1 D1 D2 e U * part S1 D1 D2 f U)) fun f _ => c e f]
  refine sum_nonneg fun f hf => ?_
  obtain ⟨hf1, hf2⟩ := mem_filter.mp hf
  have ne : e ≠ f := (ne_of_mem_erase hf1).symm
  rw [mass_smul]
  exact mul_nonneg (hθ e) (far_pair h1 ne (far_free ne hf2 h1) hu)

lemma cells_sum {β ρ κ A : ℝ} (g : LangevinCell β ρ κ A) (hL : 3 ≤ L) (hT : 3 ≤ T) (hw0 : ∀ q, 0 ≤ w q)
    (hw1 : ∀ q, w q ≤ β) (h1 : ∀ i, HasLinkLeftDeriv i.1 i.2 (fun U => -action w U) (S1 i)) {t : Plaq L T → ℝ}
    (ht : ∀ p, 0 ≤ t p) {u : Config4 L T → ℝ} {D1 D2 : Direction L T → Config4 L T → ℝ} (hu : Wave u D1 D2) :
    0 ≤ mass (fun U => -action w U) fun U => ∑ p ∈ plaqs L T, t p * cell ρ κ A w S1 D1 D2 p U := by
  rw [mass_sum h1 _ (f := fun p U => t p * cell ρ κ A w S1 D1 D2 p U) fun p _ =>
    continuous_const.mul (cell_continuous ρ κ A h1 hu p)]
  exact sum_nonneg fun p hp => by
    rw [mass_smul]
    exact mul_nonneg (ht p) (cell_nonneg g hL hT hw0 hw1 h1 hu hp)

lemma sum_size (θ : Link4 L T → ℝ) (D1 : Direction L T → Config4 L T → ℝ) (U : Config4 L T) :
    ∑ i, θ i.1 * D1 i U ^ 2 = ∑ e, θ e * size D1 e U := by
  rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun e _ => by unfold size; rw [mul_sum]

theorem energy {β ρ κ A s : ℝ} (g : LangevinCell β ρ κ A) (hL : 3 ≤ L) (hT : 3 ≤ T) (hw0 : ∀ q, 0 ≤ w q)
    (hw1 : ∀ q, w q ≤ β) (h1 : ∀ i, HasLinkLeftDeriv i.1 i.2 (fun U => -action w U) (S1 i)) (hρ : 0 < ρ)
    (s1 : s ≤ 1) (sκ : 3 * s ≤ κ) (sρ : 4 * s * β * |A| ≤ ρ) {θ : Link4 L T → ℝ} (hθ : Gentle θ s)
    {u : Config4 L T → ℝ} {D1 D2 : Direction L T → Config4 L T → ℝ} (hu : Wave u D1 D2) :
    ρ * mass (fun U => -action w U) (fun U => ∑ i, θ i.1 * D1 i U ^ 2) ≤
      mass (fun U => -action w U) fun U => flow θ S1 D1 D2 U * flow 1 S1 D1 D2 U := by
  classical
  have hL2 : 2 ≤ L := by omega
  have hT2 : 2 ≤ T := by omega
  choose! t t0 lo hi using hθ.close
  set t' : Plaq L T → ℝ := fun p => if p ∈ plaqs L T then t p else 0
  have t'0 : ∀ p, 0 ≤ t' p := fun p => by
    by_cases hp : p ∈ plaqs L T
    · simp only [t', hp, ↓reduceIte]; exact (t0 p hp).le
    · simp only [t', hp, ↓reduceIte, le_refl]
  have cs := size_continuous hu
  have cp := part_continuous h1 hu
  set far := fun U => ∑ e, ∑ f ∈ (univ.erase e).filter (fun f => ¬ Near e f),
    θ e * (part S1 D1 D2 e U * part S1 D1 D2 f U)
  have cfar : Continuous far := continuous_finsetSum _ fun e _ => continuous_finsetSum _ fun f _ =>
    continuous_const.mul ((cp e).mul (cp f))
  have csum : Continuous fun U => ∑ p ∈ plaqs L T, t' p * cell ρ κ A w S1 D1 D2 p U :=
    continuous_finsetSum _ fun p _ => continuous_const.mul (cell_continuous ρ κ A h1 hu p)
  have csz : Continuous fun U => ∑ i, θ i.1 * D1 i U ^ 2 :=
    continuous_finsetSum _ fun i _ => continuous_const.mul ((hu.first i).2.1.pow 2)
  have point : ∀ U, ρ * ∑ i, θ i.1 * D1 i U ^ 2 + (∑ p ∈ plaqs L T, t' p * cell ρ κ A w S1 D1 D2 p U + far U) ≤
      flow θ S1 D1 D2 U * flow 1 S1 D1 D2 U := by
    intro U
    rw [split_flow (w := w) hL hT A θ D1 D2 U]
    have one : ∀ p ∈ plaqs L T, t' p * cell ρ κ A w S1 D1 D2 p U + ∑ e ∈ edges p, ρ / 4 * (θ e * size D1 e U) ≤
        weighted A w θ S1 D1 D2 p U := by
      intro p hp
      have key := weighted_ge (S1 := S1) (ρ := ρ) (κ := κ) (A := A) (s := s) (t := t p) hL2 hT2 hw0 hw1 hp
        (lo p hp) (hi p hp) D1 D2 U
      have tp := t0 p hp
      have q0 : 0 ≤ t p * (κ - 3 * s) * ∑ e ∈ edges p, part S1 D1 D2 e U ^ 2 :=
        mul_nonneg (mul_nonneg tp.le (by linarith)) (sum_nonneg fun _ _ => sq_nonneg _)
      have n1 : ∑ e ∈ edges p, ρ / 4 * (θ e * size D1 e U) ≤
          t p * (ρ - 2 * s * β * |A|) * ∑ e ∈ edges p, size D1 e U := by
        rw [mul_sum]
        refine sum_le_sum fun e he => ?_
        have n0 := size_nonneg D1 e U
        have c1 : θ e ≤ 2 * t p := (hi p hp e he).trans (by nlinarith)
        have c2 : ρ / 2 ≤ ρ - 2 * s * β * |A| := by linarith
        have c3 : ρ / 4 * θ e ≤ t p * (ρ - 2 * s * β * |A|) := by nlinarith
        calc ρ / 4 * (θ e * size D1 e U) = ρ / 4 * θ e * size D1 e U := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right c3 n0
      simp only [t', hp, ↓reduceIte]
      linarith
    have total := sum_le_sum one
    rw [sum_add_distrib, swap_sum fun _ e => ρ / 4 * (θ e * size D1 e U)] at total
    have six : ∑ e, ∑ _p ∈ through e, ρ / 4 * (θ e * size D1 e U) = 6 * (ρ / 4) * ∑ e, θ e * size D1 e U := by
      rw [mul_sum]
      refine sum_congr rfl fun e _ => ?_
      rw [sum_const, card_through hL2 hT2, nsmul_eq_mul]; push_cast; ring
    rw [six] at total
    rw [sum_size]
    have p0 : 0 ≤ ∑ e, θ e * size D1 e U := sum_nonneg fun e _ => mul_nonneg (hθ.pos e).le (size_nonneg D1 e U)
    have : ρ * ∑ e, θ e * size D1 e U ≤ 6 * (ρ / 4) * ∑ e, θ e * size D1 e U :=
      mul_le_mul_of_nonneg_right (by linarith) p0
    have ef : far U = ∑ e, ∑ f ∈ (univ.erase e).filter (fun f => ¬ Near e f),
      θ e * (part S1 D1 D2 e U * part S1 D1 D2 f U) := rfl
    rw [ef]
    linarith
  exact mass_bound h1 csz csum cfar ((flow_continuous h1 hu θ).mul (flow_continuous h1 hu 1)) point
    (cells_sum g hL hT hw0 hw1 h1 t'0 hu) (far_sum h1 (fun e => (hθ.pos e).le) hu)

theorem coarse {β ρ κ A : ℝ} (g : LangevinCell β ρ κ A) (hL : 3 ≤ L) (hT : 3 ≤ T) (hw0 : ∀ q, 0 ≤ w q)
    (hw1 : ∀ q, w q ≤ β) (h1 : ∀ i, HasLinkLeftDeriv i.1 i.2 (fun U => -action w U) (S1 i)) (hρ : 0 < ρ)
    (hκ : 0 < κ) {θ : Link4 L T → ℝ} (hθ : 0 < ∑ e, θ e ^ 2)
    {u : Config4 L T → ℝ} {D1 D2 : Direction L T → Config4 L T → ℝ} (hu : Wave u D1 D2) :
    κ / (∑ e, θ e ^ 2) * mass (fun U => -action w U) (fun U => flow θ S1 D1 D2 U ^ 2) ≤
      mass (fun U => -action w U) fun U => flow 1 S1 D1 D2 U ^ 2 := by
  classical
  have hL2 : 2 ≤ L := by omega
  have hT2 : 2 ≤ T := by omega
  have cp := part_continuous h1 hu
  set far := fun U => ∑ e, ∑ f ∈ (univ.erase e).filter (fun f => ¬ Near e f),
    (1 : Link4 L T → ℝ) e * (part S1 D1 D2 e U * part S1 D1 D2 f U)
  have cfar : Continuous far := continuous_finsetSum _ fun e _ => continuous_finsetSum _ fun f _ =>
    continuous_const.mul ((cp e).mul (cp f))
  have csum : Continuous fun U => ∑ p ∈ plaqs L T, (1 : ℝ) * cell ρ κ A w S1 D1 D2 p U :=
    continuous_finsetSum _ fun p _ => continuous_const.mul (cell_continuous ρ κ A h1 hu p)
  have cfl : Continuous fun U => flow θ S1 D1 D2 U ^ 2 := (flow_continuous h1 hu θ).pow 2
  have point : ∀ U, κ / (∑ e, θ e ^ 2) * flow θ S1 D1 D2 U ^ 2 +
      (∑ p ∈ plaqs L T, (1 : ℝ) * cell ρ κ A w S1 D1 D2 p U + far U) ≤ flow 1 S1 D1 D2 U ^ 2 := by
    intro U
    rw [sq (flow 1 S1 D1 D2 U), split_flow (w := w) hL hT A 1 D1 D2 U]
    have one : ∀ p ∈ plaqs L T, (1 : ℝ) * cell ρ κ A w S1 D1 D2 p U + ∑ e ∈ edges p, κ * part S1 D1 D2 e U ^ 2 ≤
        weighted A w 1 S1 D1 D2 p U := by
      intro p hp
      have key := weighted_ge (S1 := S1) (ρ := ρ) (κ := κ) (A := A) (s := 0) (t := 1) (θ := 1) hL2 hT2 hw0 hw1 hp
        (fun _ _ => le_rfl) (fun _ _ => by simp) D1 D2 U
      have q0 : 0 ≤ ρ * ∑ e ∈ edges p, size D1 e U :=
        mul_nonneg hρ.le (sum_nonneg fun e _ => size_nonneg D1 e U)
      rw [← mul_sum]
      simp only [mul_zero, zero_mul, sub_zero, one_mul] at key ⊢
      linarith
    have total := sum_le_sum one
    rw [sum_add_distrib, swap_sum fun _ e => κ * part S1 D1 D2 e U ^ 2] at total
    have six : ∑ e, ∑ _p ∈ through e, κ * part S1 D1 D2 e U ^ 2 = 6 * κ * ∑ e, part S1 D1 D2 e U ^ 2 := by
      rw [mul_sum]
      refine sum_congr rfl fun e _ => ?_
      rw [sum_const, card_through hL2 hT2, nsmul_eq_mul]; push_cast; ring
    rw [six] at total
    have cs : flow θ S1 D1 D2 U ^ 2 ≤ (∑ e, θ e ^ 2) * ∑ e, part S1 D1 D2 e U ^ 2 := by
      rw [flow_eq]; exact sum_mul_sq_le_sq_mul_sq _ _ _
    have p0 : 0 ≤ ∑ e, part S1 D1 D2 e U ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    have b : κ / (∑ e, θ e ^ 2) * flow θ S1 D1 D2 U ^ 2 ≤ κ * ∑ e, part S1 D1 D2 e U ^ 2 := by
      calc _ ≤ κ / (∑ e, θ e ^ 2) * ((∑ e, θ e ^ 2) * ∑ e, part S1 D1 D2 e U ^ 2) :=
            mul_le_mul_of_nonneg_left cs (div_pos hκ hθ).le
        _ = _ := by field_simp
    have : κ * ∑ e, part S1 D1 D2 e U ^ 2 ≤ 6 * κ * ∑ e, part S1 D1 D2 e U ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) p0
    have ef : far U = ∑ e, ∑ f ∈ (univ.erase e).filter (fun f => ¬ Near e f),
      (1 : Link4 L T → ℝ) e * (part S1 D1 D2 e U * part S1 D1 D2 f U) := rfl
    rw [ef]
    linarith
  exact mass_bound h1 cfl csum cfar ((flow_continuous h1 hu 1).pow 2) point
    (cells_sum g hL hT hw0 hw1 h1 (t := fun _ => 1) (fun _ => zero_le_one) hu)
    (far_sum h1 (θ := 1) (fun _ => zero_le_one) hu)

end Cell

section Gap

open YMMassGap.MasterAssembly.SU2SchwingerDyson
open Results.YMLiteral4DSU2
open Results.YMPlaquetteGap (Fun action action_apply trace trace_congr measurable bounded mem_plaqs continuous_trace
  abs_trace_le expect_tilt expect_nonneg base origin origin_apply support card_support_le cubeWeight cubeWeight_far
  cubeWeight_cases full_expect cube_expect NearCube volume_gap_of_near_cube)

variable {L T : ℕ} [NeZero L] [NeZero T]

lemma smooth_action (w : Plaq L T → ℝ) : Smooth 3 fun U : Config4 L T => -action w U := by
  classical
  have one : ∀ q : Plaq L T, Smooth 3 fun U : Config4 L T => trace q U := fun q => by
    have h := smooth_lower (action_smooth (plaquetteAction q.1 q.2))
    rw [plaquetteAction_S] at h
    have k : Smooth 3 fun _ : Config4 L T => (1 : ℝ) := smooth_polynomial 3 (one_mem_polynomials 0)
    have := smooth_add k (smooth_scale (-1) h)
    refine cast (congrArg (Smooth 3) (funext fun U => ?_)) this
    change 1 + -1 * (1 - SU2.normTrace _) = SU2.normTrace _
    ring
  have many : ∀ s : Finset (Plaq L T), Smooth 3 fun U : Config4 L T => ∑ q ∈ s, w q * trace q U := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa using smooth_scale 0 (one ((default : Link4 L T).1, (0, 1)))
    | insert q s hq ih =>
      have := smooth_add (smooth_scale (w q) (one q)) ih
      refine cast (congrArg (Smooth 3) (funext fun U => ?_)) this
      rw [sum_insert hq]
  have := smooth_scale (-1) (many (plaqs L T))
  refine cast (congrArg (Smooth 3) (funext fun U => ?_)) this
  rw [action_apply]; ring

lemma abs_first_le (e : Link4 L T) (a : Fin 3) (q : Plaq L T) (U : Config4 L T) :
    |first e a q.1 q.2 U| ≤ if e ∈ edges q then 1 else 0 := by
  unfold first
  by_cases h : e ∈ edges q
  · have h' : e ∈ links q.1 q.2 := h
    simp only [h, h', ↓reduceIte]
    exact WeakCoupling.abs_trace_le _ _ _
  · have h' : e ∉ links q.1 q.2 := h
    simp [h, h']

lemma edges_near {q : Plaq L T} (hq : q ∈ plaqs L T) {e f : Link4 L T} (he : e ∈ edges q) (hf : f ∈ edges q)
    (o : Site4 L T) : siteDist4 o f.1 ≤ siteDist4 o e.1 + 1 :=
  (siteDist4_triangle o e.1 f.1).trans (Nat.add_le_add_left
    (siteDist4_le_one_of_mem_plaqLinks4 (ne_of_lt (mem_filter.mp (mem_plaqs.mp hq)).2) he hf) _)

lemma gentle {a : ℝ} (ha : 1 < a) (o : Site4 L T) :
    Gentle (fun e : Link4 L T => a ^ (2 * siteDist4 o e.1)) (a ^ 2 - 1) where
  pos e := pow_pos (by linarith) _
  close p hp := by
    have a0 : 0 < a := by linarith
    have ne : (edges p).Nonempty := ⟨(p.1, p.2.1), by simp [edges, plaqLinks4]⟩
    obtain ⟨e, he, hm⟩ := exists_min_image (edges p) (fun e => siteDist4 o e.1) ne
    refine ⟨a ^ (2 * siteDist4 o e.1), pow_pos a0 _, fun f hf => pow_le_pow_right₀ ha.le (by have := hm f hf; omega),
      fun f hf => ?_⟩
    have := edges_near hp he hf o
    calc a ^ (2 * siteDist4 o f.1) ≤ a ^ (2 * siteDist4 o e.1 + 2) := pow_le_pow_right₀ ha.le (by omega)
      _ = _ := by rw [pow_add]; ring

lemma mass_eq (w : Plaq L T → ℝ) (F : Config4 L T → ℝ) :
    mass (fun U => -action w U) F = gibbsPartition (action w) * gibbsExpect (action w) F := by
  have z := gibbsPartition_pos (measurable (action w)) (bounded (action w))
  unfold mass gibbsExpect
  rw [← mul_assoc, mul_inv_cancel₀ z.ne', one_mul]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  change _ * Real.exp (- -action w U) = _ * Real.exp (action w U)
  rw [neg_neg]

def tiltFun (c : ℝ) (q : Plaq L T) : Fun (Link4 L T) :=
  ⟨fun U => Real.exp (c * trace q U), (continuous_const.mul (continuous_trace q)).rexp⟩

theorem correlation {β ρ κ A : ℝ} (hβ : 0 ≤ β) (hρ : 0 < ρ) (hκ : 0 < κ) (g : LangevinCell β ρ κ A) :
    ∃ a C : ℝ, 1 < a ∧ 0 ≤ C ∧ ∀ (L T : ℕ) [NeZero L] [NeZero T], 3 ≤ L → 3 ≤ T →
      ∀ w : Plaq L T → ℝ, (∀ q, 0 ≤ w q) → (∀ q, w q ≤ β) → ∀ q ∈ plaqs L T, ∀ c : ℝ, |c| ≤ β → ∀ K : ℕ,
        (∀ e ∈ edges q, K ≤ siteDist4 (base L T) e.1) →
        |gibbsExpect (action w) (fun U => origin L T U * tiltFun c q U) -
          gibbsExpect (action w) (origin L T) * gibbsExpect (action w) (tiltFun c q)| ≤ C * a⁻¹ ^ K := by
  set s := min 1 (min (κ / 3) (ρ / (4 * β * |A| + 1)))
  have den : 0 < 4 * β * |A| + 1 := by positivity
  have s0 : 0 < s := lt_min one_pos (lt_min (by linarith) (div_pos hρ den))
  have s1 : s ≤ 1 := min_le_left _ _
  have sκ : 3 * s ≤ κ := by
    have : s ≤ κ / 3 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have sρ : 4 * s * β * |A| ≤ ρ := by
    have h : s ≤ ρ / (4 * β * |A| + 1) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ den] at h
    nlinarith
  set a := √(1 + s)
  have a2 : a ^ 2 = 1 + s := Real.sq_sqrt (by linarith)
  have ha : 1 < a := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt zero_le_one (by linarith)
  have a0 : 0 < a := by linarith
  refine ⟨a, ρ⁻¹ * (9 * a) * (4 * (β * Real.exp β)), ha, by positivity, ?_⟩
  intro L T _ _ hL hT w hw0 hw1 q hq c hc K far
  have hL2 : 2 ≤ L := by omega
  have hT2 : 2 ≤ T := by omega
  obtain ⟨S1, h1, -⟩ := smooth_action w
  set θ : Link4 L T → ℝ := fun e => a ^ (2 * siteDist4 (base L T) e.1)
  have hθ : Gentle θ s := by
    have := gentle (L := L) (T := T) ha (base L T)
    rwa [a2, add_sub_cancel_left] at this
  have pos2 : 0 < ∑ e, θ e ^ 2 := sum_pos (fun e _ => pow_pos (hθ.pos e) 2) ⟨default, mem_univ _⟩
  have dτ : ∀ (r : Plaq L T), r ∈ plaqs L T → ∀ i : Direction L T,
      HasLinkLeftDeriv i.1 i.2 (trace r) (first i.1 i.2 r.1 r.2) := fun r hr i =>
    trace_hasDeriv hL2 hT2 r.1 (ne_of_lt (mem_filter.mp (mem_plaqs.mp hr)).2) i.1 i.2
  have hF : ∀ i : Direction L T, HasLinkLeftDeriv i.1 i.2 (origin L T)
      fun U => (1 / 6 : ℝ) * ∑ p ∈ plaqPairs4, first i.1 i.2 (base L T) p U := fun i =>
    hasDeriv_smul (1 / 6) (hasDeriv_sum plaqPairs4 fun p hp => dτ (base L T, p) (mem_plaqs.mpr hp) i)
  have hG : ∀ i : Direction L T, HasLinkLeftDeriv i.1 i.2 (tiltFun c q)
      fun U => c * first i.1 i.2 q.1 q.2 U * Real.exp (c * trace q U) := fun i =>
    link_exp (link_scale c (dτ q hq i))
  have key := decay_of_energy (smooth_action w) h1 hθ.pos hρ (div_pos hκ pos2)
    (fun u D1 D2 hu => energy g hL hT hw0 hw1 h1 hρ s1 sκ sρ hθ hu)
    (fun u D1 D2 hu => coarse g hL hT hw0 hw1 h1 hρ hκ pos2 hu) hF hG
  have z := gibbsPartition_pos (measurable (action w)) (bounded (action w))
  set Z := gibbsPartition (action w)
  have mass_const : ∀ r : ℝ, mass (fun U => -action w U) (fun _ => r) = Z * r := fun r => by
    rw [mass_eq, gibbsExpect_const (measurable (action w)) (bounded (action w))]
  have bF : mass (fun U => -action w U) (fun U => ∑ i : Direction L T, θ i.1 *
      ((1 / 6 : ℝ) * ∑ p ∈ plaqPairs4, first i.1 i.2 (base L T) p U) ^ 2) ≤ (9 * a * √Z) ^ 2 := by
    have p1 : ∀ U, ∑ i : Direction L T, θ i.1 * ((1 / 6 : ℝ) * ∑ p ∈ plaqPairs4, first i.1 i.2 (base L T) p U) ^ 2 ≤
        81 * a ^ 2 := by
      intro U
      rw [Fintype.sum_prod_type]
      have each : ∀ e : Link4 L T, ∑ k : Fin 3, θ e * ((1 / 6 : ℝ) * ∑ p ∈ plaqPairs4, first e k (base L T) p U) ^ 2 ≤
          if e ∈ support L T then 3 * a ^ 2 else 0 := by
        intro e
        have six : (plaqPairs4).card = 6 := by decide
        split_ifs with he
        · have b1 : ∀ k : Fin 3, θ e * ((1 / 6 : ℝ) * ∑ p ∈ plaqPairs4, first e k (base L T) p U) ^ 2 ≤ a ^ 2 := by
            intro k
            have b2 : |(1 / 6 : ℝ) * ∑ p ∈ plaqPairs4, first e k (base L T) p U| ≤ 1 := by
              rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 6)]
              have : |∑ p ∈ plaqPairs4, first e k (base L T) p U| ≤ 6 := by
                refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun p _ =>
                  (abs_first_le e k (base L T, p) U).trans (by split_ifs <;> norm_num :
                    (if e ∈ edges (base L T, p) then (1 : ℝ) else 0) ≤ 1)).trans (le_of_eq ?_))
                rw [sum_const, six]; norm_num
              linarith
            have b3 : θ e ≤ a ^ 2 := pow_le_pow_right₀ ha.le
              (by have := Results.YMPlaquetteGap.support_near he; omega)
            have b4 := (sq_le_one_iff_abs_le_one _).mpr b2
            calc _ ≤ a ^ 2 * 1 := mul_le_mul b3 b4 (sq_nonneg _) (by positivity)
              _ = _ := mul_one _
          refine (sum_le_sum fun k _ => b1 k).trans (le_of_eq ?_)
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
        · refine le_of_eq (sum_eq_zero fun k _ => ?_)
          have : ∑ p ∈ plaqPairs4, first e k (base L T) p U = 0 := sum_eq_zero fun p hp => by
            have h := abs_first_le e k (base L T, p) U
            have hn : e ∉ edges (base L T, p) := fun hh => he (mem_biUnion.mpr ⟨p, hp, hh⟩)
            rw [ite_eq_right hn] at h
            exact abs_nonpos_iff.mp h
          rw [this]; ring
      refine (sum_le_sum fun e _ => each e).trans ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      have c24 : ((univ.filter fun e => e ∈ support L T).card : ℝ) ≤ 24 := by
        rw [filter_mem_eq_inter, univ_inter]
        exact_mod_cast card_support_le (L := L) (T := T)
      nlinarith [sq_nonneg a]
    have cl : Continuous fun U => ∑ i : Direction L T, θ i.1 *
        ((1 / 6 : ℝ) * ∑ p ∈ plaqPairs4, first i.1 i.2 (base L T) p U) ^ 2 :=
      continuous_finsetSum _ fun i _ => continuous_const.mul ((hF i).2.1.pow 2)
    refine (mass_mono h1 cl continuous_const p1).trans (le_of_eq ?_)
    rw [mass_const, mul_pow, mul_pow, Real.sq_sqrt z.le]; ring
  have bG : mass (fun U => -action w U) (fun U => ∑ i : Direction L T, (θ i.1)⁻¹ *
      (c * first i.1 i.2 q.1 q.2 U * Real.exp (c * trace q U)) ^ 2) ≤ (4 * (β * Real.exp β) * a⁻¹ ^ K * √Z) ^ 2 := by
    have p1 : ∀ U, ∑ i : Direction L T, (θ i.1)⁻¹ * (c * first i.1 i.2 q.1 q.2 U * Real.exp (c * trace q U)) ^ 2 ≤
        16 * ((β * Real.exp β) * a⁻¹ ^ K) ^ 2 := by
      intro U
      rw [Fintype.sum_prod_type]
      have ex : Real.exp (c * trace q U) ≤ Real.exp β := Real.exp_le_exp.mpr ((le_abs_self _).trans (by
        rw [abs_mul]
        calc |c| * |trace q U| ≤ β * 1 := mul_le_mul hc (abs_trace_le q U) (abs_nonneg _) hβ
          _ = β := mul_one β))
      have each : ∀ e : Link4 L T, ∑ k : Fin 3, (θ e)⁻¹ * (c * first e k q.1 q.2 U * Real.exp (c * trace q U)) ^ 2 ≤
          if e ∈ edges q then 3 * ((β * Real.exp β) * a⁻¹ ^ K) ^ 2 else 0 := by
        intro e
        split_ifs with he
        · have b1 : ∀ k : Fin 3, (θ e)⁻¹ * (c * first e k q.1 q.2 U * Real.exp (c * trace q U)) ^ 2 ≤
              ((β * Real.exp β) * a⁻¹ ^ K) ^ 2 := by
            intro k
            have b2 : |c * first e k q.1 q.2 U * Real.exp (c * trace q U)| ≤ β * Real.exp β := by
              have h := abs_first_le e k q U
              rw [ite_eq_left he] at h
              rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
              have : |c| * |first e k q.1 q.2 U| ≤ β := by
                calc _ ≤ β * 1 := mul_le_mul hc h (abs_nonneg _) hβ
                  _ = β := mul_one β
              exact mul_le_mul this ex (Real.exp_pos _).le hβ
            have b3 : (θ e)⁻¹ ≤ (a⁻¹ ^ K) ^ 2 := by
              have : a ^ (2 * K) ≤ θ e := pow_le_pow_right₀ ha.le (by have := far e he; omega)
              calc (θ e)⁻¹ ≤ (a ^ (2 * K))⁻¹ := inv_anti₀ (pow_pos a0 _) this
                _ = _ := by rw [inv_pow, inv_pow, ← pow_mul, mul_comm]
            have b4 : (c * first e k q.1 q.2 U * Real.exp (c * trace q U)) ^ 2 ≤ (β * Real.exp β) ^ 2 :=
              sq_le_sq' (abs_le.mp b2).1 (abs_le.mp b2).2
            calc _ ≤ (a⁻¹ ^ K) ^ 2 * (β * Real.exp β) ^ 2 := mul_le_mul b3 b4 (sq_nonneg _) (by positivity)
              _ = _ := by ring
          refine (sum_le_sum fun k _ => b1 k).trans (le_of_eq ?_)
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
        · refine le_of_eq (sum_eq_zero fun k _ => ?_)
          have h := abs_first_le e k q U
          rw [ite_eq_right he] at h
          rw [abs_nonpos_iff.mp h]; ring
      refine (sum_le_sum fun e _ => each e).trans ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      have c4 : ((univ.filter fun e => e ∈ edges q).card : ℝ) = 4 := by
        rw [filter_mem_eq_inter, univ_inter, card_edges hL2 hT2 hq]; norm_num
      rw [c4]
      nlinarith [sq_nonneg ((β * Real.exp β) * a⁻¹ ^ K)]
    have cl : Continuous fun U => ∑ i : Direction L T, (θ i.1)⁻¹ *
        (c * first i.1 i.2 q.1 q.2 U * Real.exp (c * trace q U)) ^ 2 :=
      continuous_finsetSum _ fun i _ => continuous_const.mul ((hG i).2.1.pow 2)
    refine (mass_mono h1 cl continuous_const p1).trans (le_of_eq ?_)
    rw [mass_const, mul_pow (4 * (β * Real.exp β) * a⁻¹ ^ K), Real.sq_sqrt z.le]; ring
  have r1 := Real.sqrt_le_sqrt bF
  have r2 := Real.sqrt_le_sqrt bG
  rw [Real.sqrt_sq (by positivity)] at r1 r2
  have left : mass (fun U => -action w U) (fun U => (origin L T U - mass (fun U => -action w U) (origin L T) /
      mass (fun U => -action w U) 1) * tiltFun c q U) =
      Z * (gibbsExpect (action w) (fun U => origin L T U * tiltFun c q U) -
        gibbsExpect (action w) (origin L T) * gibbsExpect (action w) (tiltFun c q)) := by
    have m1 : mass (fun U => -action w U) (1 : Config4 L T → ℝ) = Z := by
      have := mass_const 1; rwa [mul_one] at this
    rw [m1, mass_eq w (origin L T), mul_div_cancel_left₀ _ z.ne', mass_eq]
    congr 1
    set m := gibbsExpect (action w) (origin L T)
    have e1 : gibbsExpect (action w) (fun U => (origin L T U - m) * tiltFun c q U) =
        gibbsExpect (action w) fun U => origin L T U * tiltFun c q U - m * tiltFun c q U :=
      congrArg _ (funext fun U => sub_mul _ _ _)
    have e2 : gibbsExpect (action w) (fun U => origin L T U * tiltFun c q U - m * tiltFun c q U) =
        gibbsExpect (action w) (fun U => origin L T U * tiltFun c q U) -
          gibbsExpect (action w) fun U => m * tiltFun c q U :=
      gibbsExpect_sub (measurable (action w)) (bounded (action w)) (measurable (origin L T * tiltFun c q))
        (bounded (origin L T * tiltFun c q)) (measurable (m • tiltFun c q)) (bounded (m • tiltFun c q))
    rw [e1, e2, gibbsExpect_const_mul]
  rw [left, abs_mul, abs_of_pos z] at key
  have ri := (inv_pos.mpr hρ).le
  have fin := key.trans (mul_le_mul (mul_le_mul_of_nonneg_left r1 ri) r2 (Real.sqrt_nonneg _) (by positivity))
  have sq := Real.mul_self_sqrt z.le
  have e : ρ⁻¹ * (9 * a * √Z) * (4 * (β * Real.exp β) * a⁻¹ ^ K * √Z) =
      Z * (ρ⁻¹ * (9 * a) * (4 * (β * Real.exp β)) * a⁻¹ ^ K) := by
    calc _ = ρ⁻¹ * (9 * a) * (4 * (β * Real.exp β)) * a⁻¹ ^ K * (√Z * √Z) := by ring
      _ = _ := by rw [sq]; ring
  rw [e] at fin
  exact le_of_mul_le_mul_left fin z

theorem switching {β ρ κ A : ℝ} (hβ : 0 ≤ β) (hρ : 0 < ρ) (hκ : 0 < κ) (g : LangevinCell β ρ κ A) :
    ∃ a C : ℝ, 1 < a ∧ 0 ≤ C ∧ ∀ (L T : ℕ) [NeZero L] [NeZero T], 3 ≤ L → 3 ≤ T → ∀ (K : ℕ)
      (D : Finset (Plaq L T)), D ⊆ plaqs L T → (∀ q ∈ D, ∀ e ∈ edges q, K ≤ siteDist4 (base L T) e.1) →
      ∀ w w' : Plaq L T → ℝ, (∀ q, 0 ≤ w q) → (∀ q, w q ≤ β) → (∀ q, 0 ≤ w' q) → (∀ q, w' q ≤ β) →
        (∀ q ∉ D, w q = w' q) →
        |gibbsExpect (action w) (origin L T) - gibbsExpect (action w') (origin L T)| ≤ D.card * (C * a⁻¹ ^ K) := by
  classical
  obtain ⟨a, C, ha, hC, cor⟩ := correlation hβ hρ hκ g
  refine ⟨a, C * Real.exp β, ha, by positivity, ?_⟩
  intro L T _ _ hL hT K D
  induction D using Finset.induction_on with
  | empty =>
    intro _ _ w w' _ _ _ _ same
    have : w = w' := funext fun q => same q (notMem_empty q)
    simp [this]
  | insert p D hp ih =>
    intro sub far w w' hw0 hw1 hw0' hw1' same
    have hpm : p ∈ plaqs L T := sub (mem_insert_self p D)
    set w₁ := Function.update w p (w' p)
    have b0 : ∀ q, 0 ≤ w₁ q := fun q => by
      by_cases h : q = p
      · subst h; simp [w₁, hw0']
      · simp [w₁, h, hw0]
    have b1 : ∀ q, w₁ q ≤ β := fun q => by
      by_cases h : q = p
      · subst h; simp [w₁, hw1']
      · simp [w₁, h, hw1]
    have rest := ih (fun q hq => sub (mem_insert_of_mem hq)) (fun q hq => far q (mem_insert_of_mem hq))
      w₁ w' b0 b1 hw0' hw1' (fun q hq => by
        by_cases h : q = p
        · subst h; simp [w₁]
        · simp only [w₁, Function.update_of_ne h]
          exact same q fun hh => (mem_insert.mp hh).elim h hq)
    set c := w' p - w p
    have hc : |c| ≤ β := abs_le.mpr ⟨by linarith [hw0' p, hw1 p], by linarith [hw1' p, hw0 p]⟩
    set H : Fun (Link4 L T) := ⟨fun U => c * trace p U, continuous_const.mul (continuous_trace p)⟩
    have hH : ∀ U, |H U| ≤ β := fun U => by
      change |c * trace p U| ≤ β
      rw [abs_mul]
      calc |c| * |trace p U| ≤ β * 1 := mul_le_mul hc (abs_trace_le p U) (abs_nonneg _) hβ
        _ = β := mul_one β
    set G := tiltFun c p
    have sum : action w₁ = action w + H := by
      ext U
      change ∑ q ∈ plaqs L T, w₁ q * trace q U = ∑ q ∈ plaqs L T, w q * trace q U + c * trace p U
      rw [← add_sum_erase _ _ hpm, ← add_sum_erase (plaqs L T) (fun q => w q * trace q U) hpm]
      have : ∑ q ∈ (plaqs L T).erase p, w₁ q * trace q U = ∑ q ∈ (plaqs L T).erase p, w q * trace q U :=
        sum_congr rfl fun q hq => by simp only [w₁, Function.update_of_ne (ne_of_mem_erase hq)]
      rw [this]
      simp only [w₁, Function.update_self, c]
      ring
    have low : Real.exp (-β) ≤ gibbsExpect (action w) G := by
      have h1 : gibbsExpect (action w) (fun _ => Real.exp (-β)) = Real.exp (-β) :=
        gibbsExpect_const (measurable (action w)) (bounded (action w)) _
      rw [← h1, ← sub_nonneg]
      rw [← gibbsExpect_sub (measurable (action w)) (bounded (action w)) (measurable G) (bounded G)
        measurable_const ⟨|Real.exp (-β)|, fun _ => le_rfl⟩]
      refine expect_nonneg (action w) fun U => sub_nonneg.mpr ?_
      exact Real.exp_le_exp.mpr (by
        have := neg_abs_le (H U)
        have h2 := hH U
        change -β ≤ H U
        linarith)
    have cov := cor L T hL hT w hw0 hw1 p hpm c hc K (far p (mem_insert_self p D))
    have pos : 0 < gibbsExpect (action w) G := (Real.exp_pos _).trans_le low
    have once : |gibbsExpect (action w) (origin L T) - gibbsExpect (action w₁) (origin L T)| ≤
        C * Real.exp β * a⁻¹ ^ K := by
      have t3 : gibbsExpect (action w₁) (origin L T) =
          gibbsExpect (action w) (fun U => origin L T U * G U) / gibbsExpect (action w) G := by
        rw [sum]; exact expect_tilt (action w) H (origin L T)
      have e1 : gibbsExpect (action w) (origin L T) - gibbsExpect (action w₁) (origin L T) =
          -(gibbsExpect (action w) (fun U => origin L T U * G U) -
            gibbsExpect (action w) (origin L T) * gibbsExpect (action w) G) / gibbsExpect (action w) G := by
        rw [t3]
        field_simp
        ring
      rw [e1, abs_div, abs_neg, abs_of_pos pos, div_le_iff₀ pos]
      refine cov.trans ?_
      have h2 : 1 ≤ Real.exp β * gibbsExpect (action w) G := by
        calc (1 : ℝ) = Real.exp β * Real.exp (-β) := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
          _ ≤ _ := mul_le_mul_of_nonneg_left low (Real.exp_pos _).le
      have ai : 0 ≤ a⁻¹ ^ K := pow_nonneg (inv_nonneg.mpr (by linarith)) K
      calc C * a⁻¹ ^ K ≤ C * a⁻¹ ^ K * (Real.exp β * gibbsExpect (action w) G) :=
            le_mul_of_one_le_right (mul_nonneg hC ai) h2
        _ = _ := by ring
    calc |gibbsExpect (action w) (origin L T) - gibbsExpect (action w') (origin L T)|
        ≤ |gibbsExpect (action w) (origin L T) - gibbsExpect (action w₁) (origin L T)| +
            |gibbsExpect (action w₁) (origin L T) - gibbsExpect (action w') (origin L T)| := abs_sub_le _ _ _
      _ ≤ C * Real.exp β * a⁻¹ ^ K + D.card * (C * Real.exp β * a⁻¹ ^ K) := add_le_add once rest
      _ = _ := by rw [card_insert_of_notMem hp]; push_cast; ring

theorem near_cube_of_langevin {β ρ κ A : ℝ} (hβ : 0 ≤ β) (hρ : 0 < ρ) (hκ : 0 < κ)
    (g : LangevinCell β ρ κ A) : NearCube β := by
  classical
  obtain ⟨a, C, ha, hC, sw⟩ := switching hβ hρ hκ g
  refine ⟨a, 6 * C, ha, by positivity, ?_⟩
  intro L T K _ _ hK hKL hKT x hx0 hx1
  set D := (plaqs L T).filter fun q => cubeWeight L T K x q ≠ x
  have cw := cubeWeight_cases (L := L) (T := T) K x
  have main := sw L T (by omega) (by omega) (K - 1) D (filter_subset _ _)
    (fun q hq e he => cubeWeight_far (mem_filter.mp hq).1 (mem_filter.mp hq).2 he)
    (fun q => if q ∈ plaqs L T then x else cubeWeight L T K x q) (cubeWeight L T K x)
    (fun q => by split_ifs <;> rcases cw q with h | h <;> simp [h, hx0])
    (fun q => by split_ifs <;> rcases cw q with h | h <;> simp [h, hx1, hx0.trans hx1])
    (fun q => by rcases cw q with h | h <;> simp [h, hx0])
    (fun q => by rcases cw q with h | h <;> simp [h, hx1, hx0.trans hx1])
    (fun q hq => by
      split_ifs with hm
      · by_contra hne
        exact hq (mem_filter.mpr ⟨hm, fun h => hne h.symm⟩)
      · rfl)
  rw [cube_expect hK hKL hKT, full_expect fun q hq => ite_eq_left hq] at main
  refine main.trans ?_
  have ai : 0 ≤ a⁻¹ ^ (K - 1) := pow_nonneg (inv_nonneg.mpr (by linarith)) _
  have cD : (D.card : ℝ) ≤ 6 * ((L : ℝ) ^ 3 * T) := by
    have h1 : D.card ≤ (plaqs L T).card := card_filter_le _ _
    have h2 : (plaqs L T).card = L * (L * (L * T)) * 6 := by
      unfold plaqs
      rw [card_product, card_univ]
      have : (plaqPairs4).card = 6 := by decide
      rw [this]
      simp [Fintype.card_prod]
    have h3 : (D.card : ℝ) ≤ ((L * (L * (L * T)) * 6 : ℕ) : ℝ) := by exact_mod_cast h1.trans h2.le
    push_cast at h3
    calc (D.card : ℝ) ≤ L * (L * (L * T)) * 6 := h3
      _ = _ := by ring
  calc (D.card : ℝ) * (C * a⁻¹ ^ (K - 1)) ≤ 6 * ((L : ℝ) ^ 3 * T) * (C * a⁻¹ ^ (K - 1)) :=
        mul_le_mul_of_nonneg_right cD (mul_nonneg hC ai)
    _ = _ := by ring

theorem volume_gap_of_langevin_cell {β ρ κ A a_time : ℝ} (hβ : 0 ≤ β) (hρ : 0 < ρ) (hκ : 0 < κ)
    (g : LangevinCell β ρ κ A) (ha : 0 < a_time) :
    ∃ (n₀ : ℕ) (hn₀ : 3 ≤ n₀) (m : ℝ), 0 < m ∧
      ∀ (n : ℕ) (hn : n₀ ≤ n),
        have : NeZero n := ⟨by omega⟩
        TransferGap (wilsonPhysTransfer n n n β) (wilsonPhysVac n n n β)
          (wilsonTopEig n n n β) a_time m :=
  volume_gap_of_near_cube hβ (near_cube_of_langevin hβ hρ hκ g) ha

end Gap

end Results.YMLangevinGap
