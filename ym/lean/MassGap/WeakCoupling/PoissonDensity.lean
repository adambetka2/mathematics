module

public import MassGap.WeakCoupling.PolynomialFields
public import MassGap.WeakCoupling.EulerAngles
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

open scoped BigOperators ENNReal
open Set Filter Topology Real Finset MeasureTheory
open YMMassGap YMMassGap.ScaleAnomaly

namespace YMMassGap.WeakCoupling

variable {L T : ℕ} [NeZero L] [NeZero T]

variable (L T) in
abbrev SquareIntegrable := Lp ℝ 2 (configHaar4 L T)

def embed : C(Config4 L T, ℝ) →L[ℝ] SquareIntegrable L T :=
  ContinuousMap.toLp 2 (configHaar4 L T) ℝ

lemma embed_inner (f g : C(Config4 L T, ℝ)) :
    inner ℝ (embed f) (embed g) = ∫ U, f U * g U ∂configHaar4 L T := by
  unfold embed
  rw [ContinuousMap.inner_toLp]
  exact integral_congr_ae (Eventually.of_forall fun U => mul_comm _ _)

def times (a : C(Config4 L T, ℝ)) : SquareIntegrable L T →L[ℝ] SquareIntegrable L T :=
  (ContinuousLinearMap.mul ℝ ℝ).holderL (configHaar4 L T) ∞ 2 2
    (ContinuousMap.toLp ∞ (configHaar4 L T) ℝ a)

lemma times_coe (a : C(Config4 L T, ℝ)) (h : SquareIntegrable L T) :
    times a h =ᵐ[configHaar4 L T] fun U => a U * h U := by
  have h1 := (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2)
    (ContinuousMap.toLp ∞ (configHaar4 L T) ℝ a) h
  have h2 := ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℝ) (configHaar4 L T) a
  filter_upwards [h1, h2] with U e1 e2
  rw [← e2]
  exact e1

lemma times_embed (a f : C(Config4 L T, ℝ)) : times a (embed f) = embed (a * f) := by
  apply Lp.ext
  have h1 := times_coe a (embed f)
  have h2 := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (configHaar4 L T) f
  have h3 := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (configHaar4 L T) (a * f)
  filter_upwards [h1, h2, h3] with U e1 e2 e3
  unfold embed at e1 ⊢
  rw [e1, e2, e3]
  rfl

lemma times_symm (a : C(Config4 L T, ℝ)) (h g : SquareIntegrable L T) :
    inner ℝ (times a h) g = inner ℝ h (times a g) := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [times_coe a h, times_coe a g] with U e1 e2
  rw [e1, e2]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

variable (L T) in
def level (n : ℕ) : Submodule ℝ (SquareIntegrable L T) :=
  (polynomials L T n).map (embed (L := L) (T := T)).toLinearMap

instance level_finite (n : ℕ) : FiniteDimensional ℝ (level L T n) := by
  unfold level
  infer_instance

lemma level_mono : Monotone (level L T) := fun _ _ h => Submodule.map_mono (polynomials_mono h)

instance configHaar4_regular : (configHaar4 L T).WeaklyRegular := inferInstance

lemma level_dense : ⊤ ≤ (⨆ n, level L T n).topologicalClosure := by
  have h1 : DenseRange (embed (L := L) (T := T)) :=
    ContinuousMap.toLp_denseRange ℝ (configHaar4 L T) ℝ (by norm_num)
  have h2 : Dense ((⨆ n, polynomials L T n : Submodule ℝ C(Config4 L T, ℝ)) :
      Set C(Config4 L T, ℝ)) :=
    Submodule.dense_iff_topologicalClosure_eq_top.mpr polynomials_dense
  have h3 := h1.dense_image embed.continuous h2
  have e : ⨆ n, level L T n =
      (⨆ n, polynomials L T n).map (embed (L := L) (T := T)).toLinearMap := by
    unfold level
    rw [Submodule.map_iSup]
  rw [e, top_le_iff, ← Submodule.dense_iff_topologicalClosure_eq_top]
  exact h3

lemma polynomial_projection (h : SquareIntegrable L T) :
    ∃ p : ℕ → C(Config4 L T, ℝ), (∀ n, p n ∈ polynomials L T n) ∧
      (∀ n, ∀ q ∈ polynomials L T n, inner ℝ (embed (p n)) (embed q) = inner ℝ h (embed q)) ∧
        Tendsto (fun n => embed (p n)) atTop (𝓝 h) := by
  have mem : ∀ n, (level L T n).starProjection h ∈ level L T n := fun n =>
    Submodule.starProjection_apply_mem _ _
  choose p hp e using fun n => Submodule.mem_map.mp (mem n)
  have e' : ∀ n, embed (p n) = (level L T n).starProjection h := e
  refine ⟨p, hp, fun n q hq => ?_, ?_⟩
  · have hq' : embed q ∈ level L T n := Submodule.mem_map.mpr ⟨q, hq, rfl⟩
    rw [e', Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr hq']
  · simp_rw [e']
    exact Submodule.starProjection_tendsto_self _ level_mono h level_dense

theorem constant_of_weak {h : SquareIntegrable L T}
    (weak : ∀ n, ∀ p ∈ polynomials L T n, ∀ (i : Direction L T) (q : C(Config4 L T, ℝ)),
      HasLinkLeftDeriv i.1 i.2 p q → inner ℝ h (embed q) = 0) :
    ∃ c : ℝ, h = c • embed 1 := by
  obtain ⟨p, hp, pair, lim⟩ := polynomial_projection h
  have inside : ∀ n, embed (p n) ∈ Submodule.span ℝ {embed (1 : C(Config4 L T, ℝ))} := by
    intro n
    have flat : ∀ i : Direction L T, HasLinkLeftDeriv i.1 i.2 (p n) fun _ => 0 := by
      intro i
      obtain ⟨q, hq, dq⟩ := polynomials_deriv i.1 i.2 n (hp n)
      obtain ⟨r, hr, dr⟩ := polynomials_deriv i.1 i.2 n hq
      have z := weak n q hq i r dr
      rw [← pair n r hr, embed_inner] at z
      have s : ∫ U, q U * q U ∂configHaar4 L T = 0 := by rw [link_parts dq dr, z, neg_zero]
      rwa [show (q : Config4 L T → ℝ) = fun _ => 0 from funext (zero_of_square q.continuous s)] at dq
    have c := constant_of_deriv flat
    have e : p n = (p n fun _ => 1) • (1 : C(Config4 L T, ℝ)) := by
      ext U
      simpa using c U fun _ => 1
    rw [e, map_smul]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have closed : IsClosed (Submodule.span ℝ {embed (1 : C(Config4 L T, ℝ))} :
      Set (SquareIntegrable L T)) := Submodule.isClosed_of_finiteDimensional _
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
    (closed.mem_of_tendsto lim (Eventually.of_forall inside))
  exact ⟨c, hc.symm⟩

lemma square_form {e : Link4 L T} {a : Fin 3} {p q r s s' : Config4 L T → ℝ}
    (hp : HasLinkLeftDeriv e a p q) (hq : HasLinkLeftDeriv e a q r) (hs : HasLinkLeftDeriv e a s s') :
    ∫ U, p U * (-r U + (s U ^ 2 / 4 - s' U / 2) * p U) ∂configHaar4 L T =
      ∫ U, (q U + 1 / 2 * s U * p U) * (q U + 1 / 2 * s U * p U) ∂configHaar4 L T := by
  have d := link_add (link_mul hp hq) (link_scale (1 / 2) (link_mul hs (link_mul hp hp)))
  have z := configHaar4_integral_linkLeftDeriv_eq_zero e a d
  have c1 : Continuous fun U => p U * (-r U + (s U ^ 2 / 4 - s' U / 2) * p U) :=
    hp.1.mul (hq.2.1.neg.add ((((hs.1.pow 2).div_const 4).sub (hs.2.1.div_const 2)).mul hp.1))
  have c2 : Continuous fun U => (q U + 1 / 2 * s U * p U) * (q U + 1 / 2 * s U * p U) := by
    have c : Continuous fun U => q U + 1 / 2 * s U * p U :=
      hq.1.add ((continuous_const.mul hs.1).mul hp.1)
    exact c.mul c
  have split := integral_sub (integrable_of_continuous c2) (integrable_of_continuous c1)
  have same : ∫ U, ((q U + 1 / 2 * s U * p U) * (q U + 1 / 2 * s U * p U) -
      p U * (-r U + (s U ^ 2 / 4 - s' U / 2) * p U)) ∂configHaar4 L T = 0 := by
    rw [← z]
    exact integral_congr_ae (Eventually.of_forall fun U => by dsimp only; ring)
  linarith

variable (S : Config4 L T → ℝ) (S1 : Direction L T → Config4 L T → ℝ)

def poissonImages : Submodule ℝ (SquareIntegrable L T) where
  carrier := {y | ∃ (u : Config4 L T → ℝ) (D1 D2 : Direction L T → Config4 L T → ℝ)
    (g : C(Config4 L T, ℝ)), Smooth 3 u ∧ (∀ i, HasLinkLeftDeriv i.1 i.2 u (D1 i)) ∧
      (∀ i, HasLinkLeftDeriv i.1 i.2 (D1 i) (D2 i)) ∧
        (∀ U, g U = (∑ i, (-D2 i U + S1 i U * D1 i U)) * Real.exp (-(1 / 2 * S U))) ∧ y = embed g}
  zero_mem' := ⟨fun _ => 0, fun _ _ => 0, fun _ _ => 0, 0, smooth_polynomial 3
    (Submodule.zero_mem (polynomials L T 0)), fun _ => link_const 0, fun _ => link_const 0,
      fun U => by simp, by rw [map_zero]⟩
  add_mem' := by
    rintro x y ⟨u, u1, u2, g, a1, a2, a3, a4, rfl⟩ ⟨v, v1, v2, k, b1, b2, b3, b4, rfl⟩
    refine ⟨_, _, _, g + k, smooth_add a1 b1, fun i => link_add (a2 i) (b2 i),
      fun i => link_add (a3 i) (b3 i), fun U => ?_, by rw [map_add]⟩
    rw [add_apply, a4, b4, ← add_mul, ← Finset.sum_add_distrib]
    exact congrArg (· * _) (Finset.sum_congr rfl fun i _ => by ring)
  smul_mem' := by
    rintro r x ⟨u, u1, u2, g, a1, a2, a3, a4, rfl⟩
    refine ⟨_, _, _, r • g, smooth_scale r a1, fun i => link_scale r (a2 i),
      fun i => link_scale r (a3 i), fun U => ?_, by rw [map_smul]⟩
    rw [smul_apply, a4, smul_eq_mul, ← mul_assoc, Finset.mul_sum]
    exact congrArg (· * _) (Finset.sum_congr rfl fun i _ => by ring)

variable {S S1}

theorem weak_of_orthogonal (hS : Smooth 3 S) (h1 : ∀ i, HasLinkLeftDeriv i.1 i.2 S (S1 i))
    {h : SquareIntegrable L T} (orth : h ∈ (poissonImages S S1)ᗮ) {a : C(Config4 L T, ℝ)}
    (ha : ∀ U, a U = Real.exp (1 / 2 * S U)) (j : Direction L T) {x x' : C(Config4 L T, ℝ)}
    (dx : HasLinkLeftDeriv j.1 j.2 x x') : inner ℝ (times a h) (embed x') = 0 := by
  obtain ⟨S2, h2⟩ : ∃ S2 : Direction L T → Config4 L T → ℝ,
      ∀ i, HasLinkLeftDeriv i.1 i.2 (S1 i) (S2 i) := by
    obtain ⟨D1, D2, D3, d1, d2, _⟩ := smooth_data hS
    refine ⟨fun i => D2 i i, fun i => ?_⟩
    rw [link_unique (h1 i) (d1 i)]
    exact d2 i i
  have dexp : ∀ i : Direction L T, HasLinkLeftDeriv i.1 i.2 (fun U => Real.exp (1 / 2 * S U))
      fun U => 1 / 2 * S1 i U * Real.exp (1 / 2 * S U) := fun i => link_exp (link_scale (1 / 2) (h1 i))
  obtain ⟨V, hV⟩ : ∃ V : C(Config4 L T, ℝ), ∀ U, V U = ∑ i, (S1 i U ^ 2 / 4 - S2 i U / 2) :=
    ⟨⟨_, continuous_finsetSum _ fun i _ =>
      (((h2 i).1.pow 2).div_const 4).sub ((h2 i).2.1.div_const 2)⟩, fun _ => rfl⟩
  have kill : ∀ m, ∀ p ∈ polynomials L T m, ∀ q r : Direction L T → C(Config4 L T, ℝ),
      (∀ i, HasLinkLeftDeriv i.1 i.2 p (q i)) → (∀ i, HasLinkLeftDeriv i.1 i.2 (q i) (r i)) →
        inner ℝ h (embed (-∑ i, r i + V * p)) = 0 := by
    intro m p hp q r dq dr
    refine Submodule.inner_left_of_mem_orthogonal ?_ orth
    refine ⟨fun U => Real.exp (1 / 2 * S U) * p U, _, _, _, smooth_mul (smooth_exp (smooth_scale _ hS))
      (smooth_polynomial 3 hp), fun i => link_mul (dexp i) (dq i), fun i =>
        link_add (link_mul (link_mul (link_scale (1 / 2) (h2 i)) (dexp i)) (dq i))
          (link_mul (dexp i) (dr i)), fun U => ?_, rfl⟩
    have inv : Real.exp (1 / 2 * S U) * Real.exp (-(1 / 2 * S U)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [add_apply, neg_apply, sum_apply,
      mul_apply, hV, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    linear_combination (-(-r i U + (S1 i U ^ 2 / 4 - S2 i U / 2) * p U)) * inv
  obtain ⟨p, hp, pair, lim⟩ := polynomial_projection h
  obtain ⟨m, hm, mair, mlim⟩ := polynomial_projection (times V h)
  choose q hq dq using fun k (i : Direction L T) => polynomials_deriv i.1 i.2 k (hp k)
  choose r hr dr using fun k (i : Direction L T) => polynomials_deriv i.1 i.2 k (hq k i)
  have laplace : ∀ k, embed (-∑ i, r k i) = -embed (m k) := by
    intro k
    obtain ⟨w, hw⟩ : ∃ w, w = -∑ i, r k i + m k := ⟨_, rfl⟩
    have mw : w ∈ polynomials L T k := by
      rw [hw]
      exact Submodule.add_mem _ (Submodule.neg_mem _ (Submodule.sum_mem _ fun i _ => hr k i)) (hm k)
    choose y hy dy using fun i : Direction L T => polynomials_deriv i.1 i.2 k mw
    choose z hz dz using fun i : Direction L T => polynomials_deriv i.1 i.2 k (hy i)
    have swap : inner ℝ (embed (-∑ i, r k i)) (embed w) = inner ℝ (embed (p k)) (embed (-∑ i, z i)) := by
      rw [map_neg, map_neg, map_sum, map_sum, inner_neg_left, inner_neg_right, sum_inner, inner_sum]
      refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
      rw [embed_inner, embed_inner, link_parts (dr k i) (dy i), link_parts (dq k i) (dz i), neg_neg]
    have mz : -∑ i, z i ∈ polynomials L T k :=
      Submodule.neg_mem _ (Submodule.sum_mem _ fun i _ => hz i)
    have none := kill k w mw y z dy dz
    rw [map_add, inner_add_right, ← times_embed, ← times_symm, ← pair k _ mz, ← mair k w mw,
      ← swap, ← inner_add_left, ← map_add, ← hw] at none
    have zero := inner_self_eq_zero.mp none
    rw [hw, map_add] at zero
    exact eq_neg_of_add_eq_zero_left zero
  have limit : Tendsto (fun k => embed (-∑ i, r k i + V * p k)) atTop (𝓝 0) := by
    have e : ∀ k, embed (-∑ i, r k i + V * p k) = -embed (m k) + times V (embed (p k)) := fun k => by
      rw [map_add, laplace, times_embed]
    simp_rw [e]
    have t := mlim.neg.add (((times V).continuous.tendsto h).comp lim)
    rw [neg_add_cancel] at t
    exact t
  obtain ⟨l, hl⟩ : ∃ l : ℕ → Direction L T → C(Config4 L T, ℝ),
      ∀ k i U, l k i U = q k i U + 1 / 2 * S1 i U * p k U :=
    ⟨fun k i => ⟨_, (q k i).continuous.add ((continuous_const.mul (h2 i).1).mul (p k).continuous)⟩,
      fun _ _ _ => rfl⟩
  have energy : ∀ k, inner ℝ (embed (p k)) (embed (-∑ i, r k i + V * p k)) =
      ∑ i, ‖embed (l k i)‖ ^ 2 := by
    intro k
    have e1 : ∀ U, p k U * (-∑ i, r k i + V * p k : C(Config4 L T, ℝ)) U =
        ∑ i, p k U * (-r k i U + (S1 i U ^ 2 / 4 - S2 i U / 2) * p k U) := fun U => by
      rw [add_apply, neg_apply, sum_apply,
        mul_apply, hV, Finset.sum_mul, ← Finset.sum_neg_distrib,
        ← Finset.sum_add_distrib, Finset.mul_sum]
    rw [embed_inner]
    simp_rw [e1]
    rw [integral_sum_continuous (fun (i : Direction L T) U =>
      p k U * (-r k i U + (S1 i U ^ 2 / 4 - S2 i U / 2) * p k U)) fun i => (p k).continuous.mul
        ((r k i).continuous.neg.add (((((h2 i).1.pow 2).div_const 4).sub
          ((h2 i).2.1.div_const 2)).mul (p k).continuous))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [square_form (dq k i) (dr k i) (h2 i), ← real_inner_self_eq_norm_sq, embed_inner]
    simp_rw [hl]
  have total : Tendsto (fun k => ∑ i, ‖embed (l k i)‖ ^ 2) atTop (𝓝 0) := by
    have t := lim.inner (𝕜 := ℝ) limit
    simp_rw [energy, inner_zero_right] at t
    exact t
  have small : Tendsto (fun k => embed (l k j)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have sq : Tendsto (fun k => ‖embed (l k j)‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun _ => sq_nonneg _) (fun k => Finset.single_le_sum
        (f := fun i => ‖embed (l k i)‖ ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ j)) total
    have root := (Real.continuous_sqrt.tendsto 0).comp sq
    rw [Real.sqrt_zero] at root
    exact root.congr fun k => Real.sqrt_sq (norm_nonneg _)
  have parts : ∀ k, inner ℝ (embed (p k)) (embed (a * x')) =
      -inner ℝ (embed (l k j)) (embed (a * x)) := by
    intro k
    rw [embed_inner, embed_inner]
    have w := link_parts (link_mul (dexp j) (dq k j)) dx
    have e1 : ∫ U, p k U * (a * x') U ∂configHaar4 L T =
        ∫ U, Real.exp (1 / 2 * S U) * p k U * x' U ∂configHaar4 L T :=
      integral_congr_ae (Eventually.of_forall fun U => by
        dsimp only; rw [mul_apply, ha]; ring)
    have e2 : ∫ U, l k j U * (a * x) U ∂configHaar4 L T =
        ∫ U, (1 / 2 * S1 j U * Real.exp (1 / 2 * S U) * p k U +
          Real.exp (1 / 2 * S U) * q k j U) * x U ∂configHaar4 L T :=
      integral_congr_ae (Eventually.of_forall fun U => by
        dsimp only; rw [mul_apply, ha, hl]; ring)
    rw [e1, e2, w, neg_neg]
  have left : Tendsto (fun k => inner ℝ (embed (p k)) (embed (a * x'))) atTop
      (𝓝 (inner ℝ h (embed (a * x')))) := lim.inner tendsto_const_nhds
  have right : Tendsto (fun k => inner ℝ (embed (p k)) (embed (a * x'))) atTop (𝓝 0) := by
    simp_rw [parts]
    have t := (small.inner (𝕜 := ℝ) (tendsto_const_nhds (x := embed (a * x)))).neg
    rw [inner_zero_left, neg_zero] at t
    exact t
  rw [times_symm, times_embed]
  exact tendsto_nhds_unique left right

theorem poisson_density (hS : Smooth 3 S) (h1 : ∀ i, HasLinkLeftDeriv i.1 i.2 S (S1 i))
    {G : C(Config4 L T, ℝ)} (mean : ∫ U, G U * Real.exp (-(1 / 2 * S U)) ∂configHaar4 L T = 0) :
    embed G ∈ (poissonImages S S1).topologicalClosure := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure, Submodule.mem_orthogonal]
  intro h orth
  have cS : Continuous S := (h1 (default, 0)).1
  obtain ⟨a, ha⟩ : ∃ a : C(Config4 L T, ℝ), ∀ U, a U = Real.exp (1 / 2 * S U) :=
    ⟨⟨_, Real.continuous_exp.comp (continuous_const.mul cS)⟩, fun _ => rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : C(Config4 L T, ℝ), ∀ U, b U = G U * Real.exp (-(1 / 2 * S U)) :=
    ⟨⟨_, G.continuous.mul (Real.continuous_exp.comp (continuous_const.mul cS).neg)⟩, fun _ => rfl⟩
  obtain ⟨c, hc⟩ := constant_of_weak (h := times a h) fun _ _ _ i _ dq =>
    weak_of_orthogonal hS h1 orth ha i dq
  have e : G = a * b := by
    ext U
    rw [mul_apply, ha, hb, mul_left_comm, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, mul_one]
  rw [e, ← times_embed, ← times_symm, hc, real_inner_smul_left, embed_inner]
  simp_rw [one_apply, one_mul, hb]
  rw [mean, mul_zero]

theorem gap_of_smooth_energy (hS : Smooth 3 S) (h1 : ∀ i, HasLinkLeftDeriv i.1 i.2 S (S1 i))
    {κ : ℝ} (hκ : 0 < κ)
    (energy : ∀ (u : Config4 L T → ℝ) (D1 : Direction L T → Config4 L T → ℝ)
      (D2 : Direction L T → Direction L T → Config4 L T → ℝ), Smooth 3 u →
      (∀ i, HasLinkLeftDeriv i.1 i.2 u (D1 i)) → (∀ i j, HasLinkLeftDeriv i.1 i.2 (D1 j) (D2 i j)) →
      κ * ∫ U, (∑ i, D1 i U ^ 2) * Real.exp (-S U) ∂configHaar4 L T ≤
        ∫ U, (∑ i, (-D2 i i U + S1 i U * D1 i U)) ^ 2 * Real.exp (-S U) ∂configHaar4 L T)
    {F : Config4 L T → ℝ} {XF : Link4 L T → Fin 3 → Config4 L T → ℝ}
    (hF : ∀ e a, HasLinkLeftDeriv e a F (XF e a)) :
    ∫ U, (F U - (∫ V, F V * Real.exp (-S V) ∂configHaar4 L T) /
        ∫ V, Real.exp (-S V) ∂configHaar4 L T) ^ 2 * Real.exp (-S U) ∂configHaar4 L T ≤
      (1 / κ) * ∫ U, (∑ e, ∑ a, XF e a U ^ 2) * Real.exp (-S U) ∂configHaar4 L T := by
  have cS : Continuous S := (h1 (default, 0)).1
  have cF : Continuous F := (hF default 0).1
  have cw : Continuous fun U => Real.exp (-S U) := Real.continuous_exp.comp cS.neg
  have half : ∀ U, Real.exp (-(1 / 2 * S U)) * Real.exp (-(1 / 2 * S U)) = Real.exp (-S U) := fun U => by
    rw [← Real.exp_add]; congr 1; ring
  obtain ⟨m, hm⟩ : ∃ m, m = (∫ V, F V * Real.exp (-S V) ∂configHaar4 L T) /
    ∫ V, Real.exp (-S V) ∂configHaar4 L T := ⟨_, rfl⟩
  rw [← hm]
  have mass : 0 < ∫ V, Real.exp (-S V) ∂configHaar4 L T :=
    integral_exp_pos (integrable_of_continuous cw)
  obtain ⟨G, hG⟩ : ∃ G : C(Config4 L T, ℝ), ∀ U, G U = (F U - m) * Real.exp (-(1 / 2 * S U)) :=
    ⟨⟨_, (cF.sub continuous_const).mul (Real.continuous_exp.comp (continuous_const.mul cS).neg)⟩,
      fun _ => rfl⟩
  have mean : ∫ U, G U * Real.exp (-(1 / 2 * S U)) ∂configHaar4 L T = 0 := by
    have e : ∀ U, G U * Real.exp (-(1 / 2 * S U)) = F U * Real.exp (-S U) - m * Real.exp (-S U) :=
      fun U => by rw [hG, mul_assoc, half]; ring
    have i1 : Integrable (fun U => F U * Real.exp (-S U)) (configHaar4 L T) :=
      integrable_of_continuous (cF.mul cw)
    have i2 : Integrable (fun U => m * Real.exp (-S U)) (configHaar4 L T) :=
      integrable_of_continuous (continuous_const.mul cw)
    simp_rw [e]
    rw [integral_sub i1 i2, integral_const_mul, hm, div_mul_cancel₀ _ mass.ne', sub_self]
  obtain ⟨A, hA⟩ : ∃ A, A = ∫ U, (∑ e, ∑ a, XF e a U ^ 2) * Real.exp (-S U) ∂configHaar4 L T :=
    ⟨_, rfl⟩
  have bound : ∀ y ∈ poissonImages S S1, 2 * inner ℝ (embed G) y ≤ 1 / κ * A + ‖y‖ ^ 2 := by
    rintro y ⟨u, u1, u2, g, su, d1, d2, hg, rfl⟩
    obtain ⟨D1, D2, D3, e1, e2, -⟩ := smooth_data su
    obtain rfl : u1 = D1 := funext fun i => link_unique (d1 i) (e1 i)
    have same : ∀ i, u2 i = D2 i i := fun i => link_unique (d2 i) (e2 i i)
    have low := energy u u1 D2 su d1 e2
    have norm : ‖embed g‖ ^ 2 = ∫ U, (∑ i, (-D2 i i U + S1 i U * u1 i U)) ^ 2 * Real.exp (-S U)
        ∂configHaar4 L T := by
      rw [← real_inner_self_eq_norm_sq, embed_inner]
      refine integral_congr_ae (Eventually.of_forall fun U => ?_)
      dsimp only
      rw [hg, ← half]
      simp_rw [same]
      ring
    have dG : ∀ e a, HasLinkLeftDeriv e a (fun U => F U - m) (XF e a) := fun e a =>
      ⟨(hF e a).1.sub continuous_const, (hF e a).2.1, fun U t => ((hF e a).2.2 U t).sub_const m⟩
    have pairing : inner ℝ (embed G) (embed g) =
        ∫ U, (∑ i : Direction L T, XF i.1 i.2 U * u1 i U) * Real.exp (-S U) ∂configHaar4 L T := by
      have form := dirichlet_form (S := S) (XS := fun e a => S1 (e, a)) (fun e a => h1 (e, a)) dG
        (Xu := fun e a => u1 (e, a)) (DXu := fun e a => D2 (e, a) (e, a)) fun e a => e2 (e, a) (e, a)
      rw [embed_inner]
      have e3 : ∀ U, G U * g U = (F U - m) * (∑ e, ∑ a, (-D2 (e, a) (e, a) U +
          S1 (e, a) U * u1 (e, a) U)) * Real.exp (-S U) := fun U => by
        rw [hG, hg, ← half, ← Fintype.sum_prod_type (f := fun i : Direction L T =>
          -D2 i i U + S1 i U * u1 i U)]
        simp_rw [same]
        ring
      simp_rw [e3]
      rw [form]
      refine integral_congr_ae (Eventually.of_forall fun U => ?_)
      dsimp only
      rw [← Fintype.sum_prod_type (f := fun i : Direction L T => XF i.1 i.2 U * u1 i U)]
    have c1 : Continuous fun U => ∑ i : Direction L T, XF i.1 i.2 U ^ 2 :=
      continuous_finsetSum _ fun i _ => (hF i.1 i.2).2.1.pow 2
    have c2 : Continuous fun U => ∑ i, u1 i U ^ 2 :=
      continuous_finsetSum _ fun i _ => (d1 i).2.1.pow 2
    have c3 : Continuous fun U => ∑ i : Direction L T, XF i.1 i.2 U * u1 i U :=
      continuous_finsetSum _ fun i _ => (hF i.1 i.2).2.1.mul (d1 i).2.1
    have i1 : Integrable (fun U => 1 / κ * ((∑ i : Direction L T, XF i.1 i.2 U ^ 2) *
        Real.exp (-S U))) (configHaar4 L T) :=
      integrable_of_continuous (continuous_const.mul (c1.mul cw))
    have i2 : Integrable (fun U => κ * ((∑ i, u1 i U ^ 2) * Real.exp (-S U))) (configHaar4 L T) :=
      integrable_of_continuous (continuous_const.mul (c2.mul cw))
    have i3 : Integrable (fun U => 2 * ((∑ i : Direction L T, XF i.1 i.2 U * u1 i U) *
        Real.exp (-S U))) (configHaar4 L T) :=
      integrable_of_continuous (continuous_const.mul (c3.mul cw))
    have i4 : Integrable (fun U => 1 / κ * ((∑ i : Direction L T, XF i.1 i.2 U ^ 2) *
        Real.exp (-S U)) + κ * ((∑ i, u1 i U ^ 2) * Real.exp (-S U))) (configHaar4 L T) := i1.add i2
    have young := integral_mono i3 i4 fun U => by
      have h0 : 2 * (∑ i : Direction L T, XF i.1 i.2 U * u1 i U) ≤
          1 / κ * (∑ i : Direction L T, XF i.1 i.2 U ^ 2) + κ * ∑ i, u1 i U ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ => ?_
        have e4 : 1 / κ * XF i.1 i.2 U ^ 2 + κ * u1 i U ^ 2 - 2 * (XF i.1 i.2 U * u1 i U) =
            (XF i.1 i.2 U - κ * u1 i U) ^ 2 / κ := by field_simp; ring
        have e5 : 0 ≤ (XF i.1 i.2 U - κ * u1 i U) ^ 2 / κ := by positivity
        linarith
      have h3 := mul_le_mul_of_nonneg_right h0 (Real.exp_pos (-S U)).le
      dsimp only
      linarith
    rw [integral_add i1 i2, integral_const_mul, integral_const_mul, integral_const_mul] at young
    have flat : ∫ U, (∑ i : Direction L T, XF i.1 i.2 U ^ 2) * Real.exp (-S U) ∂configHaar4 L T = A := by
      rw [hA]
      refine integral_congr_ae (Eventually.of_forall fun U => ?_)
      dsimp only
      rw [Fintype.sum_prod_type (f := fun i : Direction L T => XF i.1 i.2 U ^ 2)]
    rw [flat] at young
    rw [pairing, norm]
    linarith
  have closed : IsClosed {y : SquareIntegrable L T | 2 * inner ℝ (embed G) y ≤ 1 / κ * A + ‖y‖ ^ 2} :=
    isClosed_le (continuous_const.mul (continuous_const.inner continuous_id))
      (continuous_const.add (continuous_norm.pow 2))
  have last := closure_minimal (fun y hy => bound y hy) closed (poisson_density hS h1 mean)
  have last' : 2 * inner ℝ (embed G) (embed G) ≤ 1 / κ * A + ‖embed G‖ ^ 2 := last
  rw [real_inner_self_eq_norm_sq] at last'
  have value : ‖embed G‖ ^ 2 = ∫ U, (F U - m) ^ 2 * Real.exp (-S U) ∂configHaar4 L T := by
    rw [← real_inner_self_eq_norm_sq, embed_inner]
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    dsimp only
    rw [hG, ← half]
    ring
  rw [← value, ← hA]
  linarith

end YMMassGap.WeakCoupling
