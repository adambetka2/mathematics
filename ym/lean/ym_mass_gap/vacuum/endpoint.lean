module

public import ym_mass_gap.vacuum.two_stars

/-! Positive-time control of the signed vacuum term. See
`notes/endpoint.md` for the analytic realization on a compact Wilson lattice.
The comparison uses a smoothed mixed derivative, never the number of links. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
open Set Filter Topology Real

namespace YMMassGap.Vacuum.Magnetic.Endpoint

/-- A Riccati upper bound at positive time independent of the initial height.
Multiplying by t² avoids any initial pole or comparison at infinite height. -/
theorem smoothing {w w' : ℝ → ℝ} {c t : ℝ} (hc : 0 ≤ c) (ht : 0 < t)
    (cont : ContinuousOn w (Icc 0 t))
    (der : ∀ s ∈ Ioo 0 t, HasDerivAt w (w' s) s)
    (diff : ∀ s ∈ Ioo 0 t, w' s ≤ 2 * (c^2 - w s ^ 2)) :
    w t ≤ c + 1 / (2*t) := by
  let F (s : ℝ) := exp (4*c*s) * (s^2 * (w s - c) - s/2)
  have decrease : AntitoneOn F (Icc 0 t) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t)
      (by unfold F; fun_prop)
      (f' := fun s => exp (4*c*s) * (4*c*(s^2 * (w s - c) - s/2) +
        2*s*(w s - c) + s^2*w' s - 1/2)) ?_ ?_
    · rw [interior_Icc]
      intro s hs
      have h := (((hasDerivAt_id' s).const_mul (4*c)).exp).mul
        ((((hasDerivAt_id' s).pow 2).mul ((der s hs).sub_const c)).sub
        ((hasDerivAt_id' s).div_const 2))
      apply HasDerivAt.hasDerivWithinAt
      convert h using 1
      simp only [Pi.mul_apply, Pi.sub_apply, Pi.pow_apply]
      ring
    · rw [interior_Icc]
      intro s hs
      apply mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le
      linarith only [mul_le_mul_of_nonneg_left (diff s hs) (sq_nonneg s),
        sq_nonneg (2*s*(w s-c)-1), mul_nonneg hc hs.1.le]
  have h := decrease (left_mem_Icc.mpr ht.le) (right_mem_Icc.mpr ht.le) ht.le
  have he : t^2 * (w t - c) - t/2 ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ (exp_pos (4*c*t))
    simpa [F] using h
  rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ ht
  linarith only [he]

/-- At a minimum of the second derivative in a Killing direction,
the generator is nonpositive. -/
theorem lower_at_minimum {m c v d : ℝ} (hc : 0 ≤ c)
    (curv : v ≤ 2*c^2) (cs : m^2 ≤ d) (minimum : -v + 2*d ≤ 0) : -c ≤ m := by
  nlinarith

/-- The polarizing directions are (L+R)/2 and (L-R)/2. They commute
between endpoints even for two rotations of one link. -/
theorem mixed_bound {p m h c t : ℝ} (hp : -c ≤ p) (hm : -c ≤ m)
    (up : p ≤ c + 1/(2*t)) (um : m ≤ c + 1/(2*t)) (mix : h = p - m) :
    |h| ≤ 2*c + 1/(2*t) := by
  rw [abs_le]
  constructor <;> linarith

/-- For a fixed derivative based at one bipartition acting against a
derivative based at the other, evolve for s with the even gauge
Laplacian removed and for R-s with the full generator. The difference
of generators on this tensor is a scalar. -/
theorem charge_transport {F : ℝ → ℝ} {a R B : ℝ} (hR : 0 ≤ R)
    (hc : ContinuousOn F (Icc 0 R))
    (hd : ∀ s ∈ Ioo 0 R, HasDerivAt F (a * F s) s)
    (hB : F R ≤ B) :
    F 0 ≤ exp (-a*R) * B := by
  let G (s : ℝ) := exp (-a*s) * F s
  have hm : MonotoneOn G (Icc 0 R) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 R)
      (by unfold G; fun_prop) (f' := fun _ => 0) ?_ (fun _ _ => le_rfl)
    rw [interior_Icc]
    intro s hs
    apply HasDerivAt.hasDerivWithinAt
    convert (((hasDerivAt_id' s).const_mul (-a)).exp.mul (hd s hs)) using 1
    ring
  have h := hm (left_mem_Icc.mpr hR) (right_mem_Icc.mpr hR) hR
  simpa [G] using h.trans (mul_le_mul_of_nonneg_left hB (exp_pos _).le)

/-- The debit at all even vertices is disjoint. Split off one sixth
of their gauge Laplacian, including when a vertex is shared by many probes. -/
theorem even_debit {I : Type} [Fintype I] (v : I → Fin 6 → ℝ) :
    0 ≤ (∑ i, ∑ j, v i j ^ 2) - (1/6:ℝ) * ∑ i, (∑ j, v i j)^2 := by
  have h (i : I) : (∑ j, v i j)^2 ≤ 6 * ∑ j, v i j ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : Fin 6 => (1:ℝ)) (v i)
  have he := Finset.sum_le_sum (s := Finset.univ) fun i _ => h i
  rw [← Finset.mul_sum] at he
  linarith only [he]

/-- Comparison applied to each polarized direction, after taking the
positive expectation for the remaining part of the heat evolution. -/
theorem window_tail {F p m p' : ℝ → ℝ} {a R c t : ℝ}
    (hc : 0 ≤ c) (ht : 0 < t) (hR : 0 ≤ R)
    (flow : ContinuousOn F (Icc 0 R))
    (charge : ∀ s ∈ Ioo 0 R, HasDerivAt F (a * F s) s)
    (mix : F R = p t - m t)
    (low : -c ≤ m t)
    (hp : ContinuousOn p (Icc 0 t))
    (dp : ∀ s ∈ Ioo 0 t, HasDerivAt p (p' s) s)
    (vp : ∀ s ∈ Ioo 0 t, p' s ≤ 2 * (c^2 - p s ^ 2)) :
    F 0 ≤ exp (-a*R) * (2*c + 1/(2*t)) := by
  apply charge_transport hR flow charge
  linarith only [mix, low, smoothing hc ht hp dp vp]

/-- Taking the electric duration logarithmic in the desired accuracy
makes the physical cost of the remainder at most ε per unit of gradient. -/
theorem choose_duration {κ B ε a : ℝ}
    (hk : 0 < κ) (hb : 0 < B) (he : 0 < ε) (ha : 0 < a) :
    let R := max 0 (log (2 * κ * B / ε) / a)
    0 ≤ R ∧ 2 * κ * (exp (-a*R) * B) ≤ ε := by
  intro R
  have h := (div_le_iff₀ ha).mp (show log (2 * κ * B / ε) / a ≤ R from le_max_right _ _)
  have h' := exp_le_exp.mpr h
  rw [exp_log (by positivity), div_le_iff₀ he] at h'
  refine ⟨le_max_left _ _, ?_⟩
  rw [neg_mul,mul_comm a R,exp_neg]
  field_simp
  nlinarith only [h']

section Ground
variable {L A : Type} [Fintype L] [CommRing A] [Algebra ℝ A]
variable {C : Core (Axis L) A}

/-- The product correction removes the quadratic term from the charged
Riccati equation. The source only contains first derivatives of ℓ. -/
theorem linear_second (Y Z : C.Direction) :
    C.H (Y.act (Z.act C.ℓ) + Y.act C.ℓ * Z.act C.ℓ) =
      -Y.act (Z.act C.V) - Y.act C.V * Z.act C.ℓ - Y.act C.ℓ * Z.act C.V := by
  have prod (f g : A) : C.H (f * g) = C.H f * g + f * C.H g -
      (grad C.X f g + grad C.X f g) := by
    have d : grad C.X C.ℓ (f*g) = grad C.X C.ℓ f * g + f * grad C.X C.ℓ g := by
      unfold grad
      rw [Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [C.product]; ring
    unfold Core.H
    rw [C.lap_product, d]
    ring
  have add (f g : A) : C.H (f+g) = C.H f + C.H g := by
    simp only [Core.H,lap,grad,map_add,mul_add,Finset.sum_add_distrib]
    ring
  rw [add,prod,Y.riccati Z,Y.source,Z.source]
  ring

/-- Polarization with the two *same-state* endpoint copies of the
deformation. The matrix entries below are contracted before averaging. -/
theorem signed_floor (C : Core (Axis L) A) (f : A)
    (positive : ∀ u : A, (∀ z : A →ₐ[ℝ] ℝ, 0 ≤ z u) → 0 ≤ C.avg u)
    (window : A) (err : ℝ)
    (estimate : ∀ z : A →ₐ[ℝ] ℝ,
      (∑ i, z (C.X i f * grad C.X (C.score i) f)) - z window ≤
        err * z (grad C.X f f)) :
    (∑ i, C.raw f i) - 2 * C.avg window - 2 * err * C.avg (grad C.X f f) ≤
      C.avg (C.H f * C.H f) := by
  have he := positive (err • grad C.X f f + window -
    ∑ i, C.X i f * grad C.X (C.score i) f) (by
      intro z
      rw [map_sub,map_add,map_smul,smul_eq_mul,map_sum]
      linarith only [estimate z])
  rw [map_sub,map_add,map_smul,smul_eq_mul,map_sum] at he
  rw [C.bochner,Finset.sum_sub_distrib,← Finset.mul_sum]
  unfold Core.mixed
  linarith only [he]

/-- Pointwise finite-time data for the mixed endpoint derivative, with
unit directions in the two frames. F interpolates the two heat flows.
A zero derivative needs no choice of normalized direction. -/
structure Window (C : Core (Axis L) A) (f w : A) (a R c t : ℝ) : Prop where
  positive : ∀ u : A, (∀ z : A →ₐ[ℝ] ℝ, 0 ≤ z u) → 0 ≤ C.avg u
  contact : ∀ z : A →ₐ[ℝ] ℝ,
    ∃ F p m p' : ℝ → ℝ,
      (∑ i, z (C.X i f * grad C.X (C.score i) f)) - z w = F 0 * z (grad C.X f f) ∧
      ContinuousOn F (Icc 0 R) ∧
      (∀ s ∈ Ioo 0 R, HasDerivAt F (a * F s) s) ∧
      F R = p t - m t ∧
      -c ≤ m t ∧
      ContinuousOn p (Icc 0 t) ∧
      (∀ s ∈ Ioo 0 t, HasDerivAt p (p' s) s) ∧
      (∀ s ∈ Ioo 0 t, p' s ≤ 2 * (c^2 - p s ^ 2))

theorem Window.floor {f w : A} {a R c t : ℝ}
    (W : Window C f w a R c t) (hc : 0 ≤ c) (ht : 0 < t) (hR : 0 ≤ R) :
    (∑ i, C.raw f i) - 2 * C.avg w -
      2 * (exp (-a*R) * (2*c + 1/(2*t))) * C.avg (grad C.X f f) ≤
      C.avg (C.H f * C.H f) := by
  apply signed_floor _ _ W.positive
  intro z
  obtain ⟨F,p,m,p',he,flow,charge,mix,low,hp,dp,vp⟩ := W.contact z
  rw [he]
  apply mul_le_mul_of_nonneg_right (window_tail hc ht hR flow charge mix low hp dp vp)
  simp only [grad,map_sum,map_mul]
  exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _

end Ground

/-- This is the signed target on the original filtered probe. The window
term is still signed. The last hypothesis is the outstanding local estimate. -/
theorem probe_bound {B : Box} (P : Probe B) {u : ℝ} (hu : P.law.cut < u)
    {w : B.Obs} {a R c t r ε : ℝ}
    (W : Window B.core (P.filtered u) w a R c t)
    (hc : 0 ≤ c) (ht : 0 < t) (hR : 0 ≤ R)
    (clock : 2 * B.κ * (exp (-a*R) * (2*c + 1/(2*t))) ≤ ε)
    (localBound : (r+ε) * B.core.avg (grad B.core.X (P.filtered u) (P.filtered u)) ≤
      B.κ * ((∑ i, B.core.raw (P.filtered u) i) - 2 * B.core.avg w)) :
    r * P.law.M u ≤ P.bend u + B.κ/2 * P.law.M u + P.vacuum u := by
  have pos : 0 ≤ B.core.avg (grad B.core.X (P.filtered u) (P.filtered u)) := by
    rw [grad,map_sum]
    exact Finset.sum_nonneg fun _ _ => B.core.pos _
  have bound := mul_le_mul_of_nonneg_left (W.floor hc ht hR) B.positive.le
  have err := mul_le_mul_of_nonneg_right clock pos
  rw [← P.split hu,Bending.Spectrum.M,P.mean hu,P.moment hu,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (P.law.pos hu).le
  have h : r * B.core.avg (grad B.core.X (P.filtered u) (P.filtered u)) ≤
      B.κ * B.core.avg (B.core.H (P.filtered u) * B.core.H (P.filtered u)) := by
    linarith only [bound,err,localBound]
  linarith only [mul_le_mul_of_nonneg_left h B.positive.le]

end YMMassGap.Vacuum.Magnetic.Endpoint
