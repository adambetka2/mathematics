module

public import MassGap.WeakCoupling.PolynomialFields

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

open scoped BigOperators
open Set Filter Topology Real Finset MeasureTheory
open YMMassGap YMMassGap.ScaleAnomaly

namespace YMMassGap.WeakCoupling

def Moves (q : ℝ → SU2) (ξ : Fin 3 → ℝ) : Prop :=
  q 0 = 1 ∧ ∀ k, HasDerivAt (fun t => (q t).1 k) (qPureIm ξ k) 0

namespace Moves

lemma one : Moves (fun _ => 1) 0 :=
  ⟨rfl, fun k => (hasDerivAt_const 0 _).congr_deriv (by fin_cases k <;> rfl)⟩

lemma mul {p q : ℝ → SU2} {ξ η : Fin 3 → ℝ} (hp : Moves p ξ) (hq : Moves q η) :
    Moves (fun t => p t * q t) (ξ + η) := by
  refine ⟨by dsimp only; rw [hp.1, hq.1, one_mul], fun k => ?_⟩
  have p0 : ∀ i, (p 0).1 i = SU2.qone i := fun i => by rw [hp.1]; rfl
  have q0 : ∀ i, (q 0).1 i = SU2.qone i := fun i => by rw [hq.1]; rfl
  have a := fun i j => (hp.2 i).mul (hq.2 j)
  change HasDerivAt (fun t => SU2.qmul (p t).1 (q t).1 k) _ 0
  fin_cases k
  · refine ((((a 0 0).sub (a 1 1)).sub (a 2 2)).sub (a 3 3)).congr_deriv ?_
    simp [p0, q0, SU2.qone, qPureIm]
  · refine ((((a 0 1).add (a 1 0)).add (a 2 3)).sub (a 3 2)).congr_deriv ?_
    simp [p0, q0, SU2.qone, qPureIm, add_comm]
  · refine ((((a 0 2).sub (a 1 3)).add (a 2 0)).add (a 3 1)).congr_deriv ?_
    simp [p0, q0, SU2.qone, qPureIm, add_comm]
  · refine ((((a 0 3).add (a 1 2)).sub (a 2 1)).add (a 3 0)).congr_deriv ?_
    simp [p0, q0, SU2.qone, qPureIm, add_comm]

lemma inv {q : ℝ → SU2} {ξ : Fin 3 → ℝ} (h : Moves q ξ) : Moves (fun t => (q t)⁻¹) (-ξ) := by
  refine ⟨by dsimp only; rw [h.1, inv_one], fun k => ?_⟩
  change HasDerivAt (fun t => SU2.qconj (q t).1 k) _ 0
  fin_cases k
  · exact (h.2 0).congr_deriv rfl
  · exact (h.2 1).neg.congr_deriv rfl
  · exact (h.2 2).neg.congr_deriv rfl
  · exact (h.2 3).neg.congr_deriv rfl

lemma continuousAt {q : ℝ → SU2} {ξ : Fin 3 → ℝ} (h : Moves q ξ) : ContinuousAt q 0 :=
  tendsto_subtype_rng.mpr (tendsto_pi_nhds.mpr fun k => (h.2 k).continuousAt)

end Moves

def turned (g : SU2) (a : Fin 3) : Fin 3 → ℝ := su2Ad g (Pi.single a 1)

lemma turned_formula (g : SU2) (a : Fin 3) (t : ℝ) (k : Fin 4) :
    (g * su2ExpAxis a t * g⁻¹).1 k = Real.cos t * SU2.qone k + Real.sin t * qPureIm (turned g a) k := by
  have n := g.2
  change SU2.qmul (SU2.qmul g.1 (su2ExpAxis a t).1) (SU2.qconj g.1) k = _
  fin_cases a <;> fin_cases k <;>
    simp [SU2.qmul, SU2.qconj, SU2.qone, su2ExpAxis, qPureIm, turned, su2Ad] <;>
    first
    | linear_combination Real.cos t * n
    | ring

lemma moves_turned (g : SU2) (a : Fin 3) :
    Moves (fun t => g * su2ExpAxis a t * g⁻¹) (turned g a) := by
  refine ⟨by dsimp only; rw [su2ExpAxis_zero, mul_one, mul_inv_cancel], fun k => ?_⟩
  simp_rw [turned_formula]
  refine (((Real.hasDerivAt_cos 0).mul_const _).fun_add
    ((Real.hasDerivAt_sin 0).mul_const _)).congr_deriv ?_
  simp

lemma turned_one (a : Fin 3) : turned 1 a = Pi.single a 1 := su2Ad_one _

lemma moves_axis (a : Fin 3) : Moves (su2ExpAxis a) (Pi.single a 1) := by
  have h := moves_turned 1 a
  simpa only [one_mul, inv_one, mul_one, turned_one] using h

lemma cos_sin_arctan {w x : ℝ} (hw : 0 < w) :
    0 < Real.cos (Real.arctan (x / w)) ∧
      Real.sin (Real.arctan (x / w)) * w = Real.cos (Real.arctan (x / w)) * x ∧
        Real.cos (Real.arctan (x / w)) ^ 2 * (w ^ 2 + x ^ 2) = w ^ 2 := by
  have c := Real.cos_arctan_pos (x / w)
  have t := Real.tan_arctan (x / w)
  rw [Real.tan_eq_sin_div_cos, div_eq_div_iff c.ne' hw.ne'] at t
  have s := Real.sin_sq_add_cos_sq (Real.arctan (x / w))
  refine ⟨c, by linarith, ?_⟩
  set C := Real.cos (Real.arctan (x / w))
  set S := Real.sin (Real.arctan (x / w))
  linear_combination (-(S * w + x * C)) * t + w ^ 2 * s

lemma two_axes (r : SU2) (hw : 0 < r.1 0) (flat : r.1 0 * r.1 3 = r.1 1 * r.1 2) :
    r = su2ExpAxis 0 (Real.arctan (r.1 1 / r.1 0)) * su2ExpAxis 1 (Real.arctan (r.1 2 / r.1 0)) := by
  obtain ⟨c1, s1, n1⟩ := cos_sin_arctan (x := r.1 1) hw
  obtain ⟨c2, s2, n2⟩ := cos_sin_arctan (x := r.1 2) hw
  have unit := r.2
  set w := r.1 0
  set x := r.1 1
  set y := r.1 2
  set z := r.1 3
  set A := Real.cos (Real.arctan (x / w))
  set B := Real.sin (Real.arctan (x / w))
  set C := Real.cos (Real.arctan (y / w))
  set D := Real.sin (Real.arctan (y / w))
  have prod : (w ^ 2 + x ^ 2) * (w ^ 2 + y ^ 2) = w ^ 2 := by
    linear_combination w ^ 2 * unit - (w * z + x * y) * flat
  have sq : (A * C) ^ 2 = w ^ 2 := by
    have p : 0 < w ^ 2 := by positivity
    refine mul_right_cancel₀ p.ne' ?_
    calc (A * C) ^ 2 * w ^ 2 = (A * C) ^ 2 * ((w ^ 2 + x ^ 2) * (w ^ 2 + y ^ 2)) := by rw [prod]
      _ = (A ^ 2 * (w ^ 2 + x ^ 2)) * (C ^ 2 * (w ^ 2 + y ^ 2)) := by ring
      _ = w ^ 2 * w ^ 2 := by rw [n1, n2]
  have ac : A * C = w := (pow_left_inj₀ (mul_pos c1 c2).le hw.le two_ne_zero).mp sq
  have bc : B * C = x := mul_right_cancel₀ hw.ne' (by linear_combination C * s1 + x * ac)
  have ad : A * D = y := mul_right_cancel₀ hw.ne' (by linear_combination A * s2 + y * ac)
  have bd : B * D = z := mul_right_cancel₀ (mul_pos hw hw).ne' (by
    linear_combination D * w * s1 + x * A * s2 + x * y * ac - w * flat)
  apply Subtype.ext; funext i
  change r.1 i = SU2.qmul (su2ExpAxis 0 (Real.arctan (x / w))).1
    (su2ExpAxis 1 (Real.arctan (y / w))).1 i
  fin_cases i <;> simp [SU2.qmul, su2ExpAxis] <;> linarith

theorem moves_axes {q : ℝ → SU2} {ξ : Fin 3 → ℝ} (h : Moves q ξ) :
    ∃ α : Fin 3 → ℝ → ℝ, (∀ a, α a 0 = 0) ∧ (∀ a, HasDerivAt (α a) (ξ a) 0) ∧
      ∀ᶠ t in 𝓝 0, q t = su2ExpAxis 0 (α 0 t) * su2ExpAxis 1 (α 1 t) * su2ExpAxis 2 (α 2 t) := by
  have q0 : ∀ i, (q 0).1 i = SU2.qone i := fun i => by rw [h.1]; rfl
  have w0 : (q 0).1 0 = 1 := q0 0
  have x0 : (q 0).1 1 = 0 := q0 1
  have y0 : (q 0).1 2 = 0 := q0 2
  have z0 : (q 0).1 3 = 0 := q0 3
  have dw : HasDerivAt (fun t => (q t).1 0) 0 0 := h.2 0
  have dx : HasDerivAt (fun t => (q t).1 1) (ξ 0) 0 := h.2 1
  have dy : HasDerivAt (fun t => (q t).1 2) (ξ 1) 0 := h.2 2
  have dz : HasDerivAt (fun t => (q t).1 3) (ξ 2) 0 := h.2 3
  obtain ⟨N, hN⟩ : ∃ N : ℝ → ℝ, N = fun t => (q t).1 0 * (q t).1 0 + (q t).1 1 * (q t).1 1 -
    (q t).1 2 * (q t).1 2 - (q t).1 3 * (q t).1 3 := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℝ → ℝ, M = fun t => 2 * ((q t).1 0 * (q t).1 3 - (q t).1 1 * (q t).1 2) :=
    ⟨_, rfl⟩
  have N0 : N 0 = 1 := by rw [hN]; simp [w0, x0, y0, z0]
  have M0 : M 0 = 0 := by rw [hM]; simp [w0, x0, y0, z0]
  have dN : HasDerivAt N 0 0 := by
    rw [hN]
    refine ((((dw.mul dw).add (dx.mul dx)).sub (dy.mul dy)).sub (dz.mul dz)).congr_deriv ?_
    simp [w0, x0, y0, z0]
  have dM : HasDerivAt M (2 * ξ 2) 0 := by
    rw [hM]
    refine (((dw.mul dz).sub (dx.mul dy)).const_mul 2).congr_deriv ?_
    simp [w0, x0, y0, z0]
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ → ℝ, γ = fun t => Real.arctan (M t / N t) / 2 := ⟨_, rfl⟩
  have γ0 : γ 0 = 0 := by rw [hγ]; simp [M0]
  have dγ : HasDerivAt γ (ξ 2) 0 := by
    rw [hγ]
    refine ((dM.div dN (by rw [N0]; norm_num)).arctan.div_const 2).congr_deriv ?_
    simp [M0, N0]
  obtain ⟨r, hr⟩ : ∃ r : ℝ → SU2, r = fun t => q t * (su2ExpAxis 2 (γ t))⁻¹ := ⟨_, rfl⟩
  have r0 : r 0 = 1 := by rw [hr]; simp [h.1, γ0, su2ExpAxis_zero]
  have rv : ∀ t, (r t).1 0 = (q t).1 0 * Real.cos (γ t) + (q t).1 3 * Real.sin (γ t) := fun t => by
    rw [hr]
    change SU2.qmul (q t).1 (SU2.qconj (su2ExpAxis 2 (γ t)).1) 0 = _
    simp [SU2.qmul, SU2.qconj, su2ExpAxis]
  have rx : ∀ t, (r t).1 1 = (q t).1 1 * Real.cos (γ t) - (q t).1 2 * Real.sin (γ t) := fun t => by
    rw [hr]
    change SU2.qmul (q t).1 (SU2.qconj (su2ExpAxis 2 (γ t)).1) 1 = _
    simp [SU2.qmul, SU2.qconj, su2ExpAxis]; ring
  have ry : ∀ t, (r t).1 2 = (q t).1 2 * Real.cos (γ t) + (q t).1 1 * Real.sin (γ t) := fun t => by
    rw [hr]
    change SU2.qmul (q t).1 (SU2.qconj (su2ExpAxis 2 (γ t)).1) 2 = _
    simp [SU2.qmul, SU2.qconj, su2ExpAxis]; ring
  have rz : ∀ t, (r t).1 3 = (q t).1 3 * Real.cos (γ t) - (q t).1 0 * Real.sin (γ t) := fun t => by
    rw [hr]
    change SU2.qmul (q t).1 (SU2.qconj (su2ExpAxis 2 (γ t)).1) 3 = _
    simp [SU2.qmul, SU2.qconj, su2ExpAxis]; ring
  have dW : HasDerivAt (fun t => (r t).1 0) 0 0 := by
    simp_rw [rv]
    refine ((dw.mul dγ.cos).add (dz.mul dγ.sin)).congr_deriv ?_
    simp [w0, z0, γ0]
  have dX : HasDerivAt (fun t => (r t).1 1) (ξ 0) 0 := by
    simp_rw [rx]
    refine ((dx.mul dγ.cos).sub (dy.mul dγ.sin)).congr_deriv ?_
    simp [x0, y0, γ0]
  have dY : HasDerivAt (fun t => (r t).1 2) (ξ 1) 0 := by
    simp_rw [ry]
    refine ((dy.mul dγ.cos).add (dx.mul dγ.sin)).congr_deriv ?_
    simp [x0, y0, γ0]
  have W0 : (r 0).1 0 = 1 := by rw [r0]; rfl
  have X0 : (r 0).1 1 = 0 := by rw [r0]; rfl
  have Y0 : (r 0).1 2 = 0 := by rw [r0]; rfl
  refine ⟨fun a t => match a with
    | 0 => Real.arctan ((r t).1 1 / (r t).1 0)
    | 1 => Real.arctan ((r t).1 2 / (r t).1 0)
    | 2 => γ t, fun a => ?_, fun a => ?_, ?_⟩
  · fin_cases a
    · simp [X0]
    · simp [Y0]
    · exact γ0
  · fin_cases a
    · refine (dX.div dW (by rw [W0]; norm_num)).arctan.congr_deriv ?_
      simp [X0, W0]
    · refine (dY.div dW (by rw [W0]; norm_num)).arctan.congr_deriv ?_
      simp [Y0, W0]
    · exact dγ
  · have e1 : ∀ᶠ t in 𝓝 0, 0 < N t :=
      dN.continuousAt.eventually (lt_mem_nhds (by rw [N0]; norm_num))
    have e2 : ∀ᶠ t in 𝓝 0, 0 < (r t).1 0 :=
      dW.continuousAt.eventually (lt_mem_nhds (by dsimp only; rw [W0]; norm_num))
    filter_upwards [e1, e2] with t n w
    have flat : (r t).1 0 * (r t).1 3 = (r t).1 1 * (r t).1 2 := by
      obtain ⟨_, s, _⟩ := cos_sin_arctan (x := M t) n
      have e3 : Real.arctan (M t / N t) = 2 * γ t := by rw [hγ]; ring
      rw [e3, Real.sin_two_mul, Real.cos_two_mul'] at s
      rw [rv, rx, ry, rz]
      rw [hM, hN] at s
      dsimp only at s
      linear_combination -(1 / 2) * s
    have e4 := two_axes (r t) w flat
    have e5 : r t * su2ExpAxis 2 (γ t) = q t := by rw [hr]; exact inv_mul_cancel_right _ _
    exact e5.symm.trans (congrArg (· * su2ExpAxis 2 (γ t)) e4)

variable {L T : ℕ} [NeZero L] [NeZero T]

def push (e : Link4 L T) (a : Fin 3) (r : ℝ) (U : Config4 L T) : Config4 L T :=
  Function.update U e (U e * su2ExpAxis a r)

lemma continuous_push (e : Link4 L T) (a : Fin 3) :
    Continuous fun p : ℝ × Config4 L T => push e a p.1 p.2 := by
  refine continuous_pi fun e' => ?_
  unfold push
  by_cases h : e' = e
  · subst h
    simp only [Function.update_self]
    exact ((continuous_apply e').comp continuous_snd).mul ((continuous_su2ExpAxis a).comp continuous_fst)
  · simp only [Function.update_of_ne h]
    exact (continuous_apply e').comp continuous_snd

lemma push_zero (e : Link4 L T) (a : Fin 3) (U : Config4 L T) : push e a 0 U = U := by
  unfold push
  rw [su2ExpAxis_zero, mul_one, Function.update_eq_self]

lemma push_add (e : Link4 L T) (a : Fin 3) (r s : ℝ) (U : Config4 L T) :
    push e a s (push e a r U) = push e a (r + s) U := by
  unfold push
  rw [Function.update_self, Function.update_idem, mul_assoc, su2ExpAxis_add]

theorem chain_step {e : Link4 L T} {a : Fin 3} {f f' : Config4 L T → ℝ}
    (h : HasLinkLeftDeriv e a f f') {W : ℝ → Config4 L T} (cW : ContinuousAt W 0) {d c : ℝ}
    (dW : HasDerivAt (fun t => f (W t)) d 0) {τ : ℝ → ℝ} (dτ : HasDerivAt τ c 0) (τ0 : τ 0 = 0) :
    HasDerivAt (fun t => f (push e a (τ t) (W t))) (d + c * f' (W 0)) 0 := by
  obtain ⟨K, hK⟩ : ∃ K : ℝ × Config4 L T → ℝ, K = fun p => ∫ s in (0 : ℝ)..1,
    f' (push e a (s * p.1) p.2) := ⟨_, rfl⟩
  have cK : Continuous K := by
    rw [hK]
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
    exact h.2.1.comp ((continuous_push e a).comp
      ((continuous_snd.mul (continuous_fst.comp continuous_fst)).prodMk
        (continuous_snd.comp continuous_fst)))
  have split : ∀ (r : ℝ) (U : Config4 L T), f (push e a r U) = f U + r * K (r, U) := by
    intro r U
    have d1 : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun s => f (push e a (s * r) U))
        (r * f' (push e a (s * r) U)) s := fun s _ => by
      have k : HasDerivAt (fun s : ℝ => s * r) r s := by simpa using (hasDerivAt_id s).mul_const r
      exact ((h.2.2 U (s * r)).comp s k).congr_deriv (mul_comm _ _)
    have c1 : Continuous fun s : ℝ => r * f' (push e a (s * r) U) :=
      continuous_const.mul (h.2.1.comp ((continuous_push e a).comp
        ((continuous_id.mul continuous_const).prodMk continuous_const)))
    have i := intervalIntegral.integral_eq_sub_of_hasDerivAt d1 (c1.intervalIntegrable 0 1)
    rw [intervalIntegral.integral_const_mul, one_mul, zero_mul, push_zero] at i
    rw [hK]
    linarith
  have cG : ContinuousAt (fun t => K (τ t, W t)) 0 :=
    cK.continuousAt.comp (dτ.continuousAt.prodMk cW)
  have K0 : K (τ 0, W 0) = f' (W 0) := by
    rw [hK, τ0]
    simp [push_zero]
  have dG : HasDerivAt (fun t => τ t * K (τ t, W t)) (c * f' (W 0)) 0 := by
    rw [hasDerivAt_iff_tendsto_slope] at dτ ⊢
    have t := dτ.mul (cG.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ)))
    rw [K0] at t
    refine t.congr fun s => ?_
    simp only [slope_def_field, τ0, zero_mul, sub_zero]
    ring
  simp_rw [split]
  exact dW.add dG

theorem chain_link {e : Link4 L T} {f : Config4 L T → ℝ} {D : Fin 3 → Config4 L T → ℝ}
    (h : ∀ a, HasLinkLeftDeriv e a f (D a)) {W : ℝ → Config4 L T} (cW : ContinuousAt W 0) {d : ℝ}
    (dW : HasDerivAt (fun t => f (W t)) d 0) {q : ℝ → SU2} {ξ : Fin 3 → ℝ} (hq : Moves q ξ) :
    HasDerivAt (fun t => f (Function.update (W t) e (W t e * q t))) (d + ∑ a, ξ a * D a (W 0)) 0 := by
  obtain ⟨α, α0, dα, near⟩ := moves_axes hq
  have s0 := chain_step (h 0) cW dW (dα 0) (α0 0)
  obtain ⟨W1, h1⟩ : ∃ W1 : ℝ → Config4 L T, ∀ t, W1 t = push e 0 (α 0 t) (W t) := ⟨_, fun _ => rfl⟩
  have c1 : ContinuousAt W1 0 := by
    rw [funext h1]
    exact (continuous_push e 0).continuousAt.comp ((dα 0).continuousAt.prodMk cW)
  have z1 : W1 0 = W 0 := by rw [h1, α0, push_zero]
  simp_rw [← h1] at s0
  have s1 := chain_step (h 1) c1 s0 (dα 1) (α0 1)
  obtain ⟨W2, h2⟩ : ∃ W2 : ℝ → Config4 L T, ∀ t, W2 t = push e 1 (α 1 t) (W1 t) := ⟨_, fun _ => rfl⟩
  have c2 : ContinuousAt W2 0 := by
    rw [funext h2]
    exact (continuous_push e 1).continuousAt.comp ((dα 1).continuousAt.prodMk c1)
  have z2 : W2 0 = W 0 := by rw [h2, α0, push_zero, z1]
  simp_rw [← h2] at s1
  have s2 := chain_step (h 2) c2 s1 (dα 2) (α0 2)
  rw [z1, z2] at s2
  have same : (fun t => f (Function.update (W t) e (W t e * q t))) =ᶠ[𝓝 0] fun t =>
      f (push e 2 (α 2 t) (W2 t)) := by
    filter_upwards [near] with t ht
    congr 1
    rw [h2, h1]
    unfold push
    rw [Function.update_self, Function.update_idem, Function.update_self, Function.update_idem, ht,
      ← mul_assoc, ← mul_assoc]
  refine (s2.congr_of_eventuallyEq same).congr_deriv ?_
  rw [Fin.sum_univ_three]
  ring

theorem chain_rule {f : Config4 L T → ℝ} {D : Direction L T → Config4 L T → ℝ}
    (h : ∀ i, HasLinkLeftDeriv i.1 i.2 f (D i)) {V : ℝ → Config4 L T} {v : Direction L T → ℝ}
    (hV : ∀ e, Moves (fun t => (V 0 e)⁻¹ * V t e) fun a => v (e, a)) :
    HasDerivAt (fun t => f (V t)) (∑ i, v i * D i (V 0)) 0 := by
  classical
  have cV : ∀ e, ContinuousAt (fun t => V t e) 0 := fun e => by
    have c := (hV e).continuousAt.const_mul (V 0 e)
    simpa only [mul_inv_cancel_left] using c
  have partly : ∀ s : Finset (Link4 L T), ContinuousAt (fun t => s.piecewise (V t) (V 0)) 0 := by
    intro s
    refine continuousAt_pi.mpr fun e => ?_
    by_cases m : e ∈ s
    · simp only [Finset.piecewise_eq_of_mem _ _ _ m]
      exact cV e
    · simp only [Finset.piecewise_eq_of_notMem _ _ _ m]
      exact continuousAt_const
  have start : ∀ s : Finset (Link4 L T), s.piecewise (V 0) (V 0) = V 0 := fun s => by
    funext e
    by_cases m : e ∈ s
    · rw [Finset.piecewise_eq_of_mem _ _ _ m]
    · rw [Finset.piecewise_eq_of_notMem _ _ _ m]
  have main : ∀ s : Finset (Link4 L T), HasDerivAt (fun t => f (s.piecewise (V t) (V 0)))
      (∑ e ∈ s, ∑ a, v (e, a) * D (e, a) (V 0)) 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.piecewise_empty, Finset.sum_empty] using hasDerivAt_const 0 (f (V 0))
    | insert e s m ih =>
      have next := chain_link (D := fun a => D (e, a)) (fun a => h (e, a)) (partly s) ih (hV e)
      have same : ∀ t, Function.update (s.piecewise (V t) (V 0)) e
          (s.piecewise (V t) (V 0) e * ((V 0 e)⁻¹ * V t e)) = (insert e s).piecewise (V t) (V 0) :=
        fun t => by
          rw [Finset.piecewise_insert, Finset.piecewise_eq_of_notMem _ _ _ m, mul_inv_cancel_left]
      simp_rw [same] at next
      refine next.congr_deriv ?_
      rw [start, Finset.sum_insert m, add_comm]
  have all := main Finset.univ
  simp only [Finset.piecewise_univ] at all
  rwa [← Fintype.sum_prod_type (f := fun i : Direction L T => v i * D i (V 0))] at all

end YMMassGap.WeakCoupling
