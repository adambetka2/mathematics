import Gromov.Quantum.Interactions

noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace
open Gromov.Quantum.Interactions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

example (L : H →ₗ[ℝ] H) (V : H →L[ℝ] H) (ψ : ℝ → H) (E : ℝ → ℝ)
    (a : ℝ) (v : H) (hv : HasDerivAt ψ v 0) (ha : HasDerivAt E a 0) (h₀ : E 0 = 0)
    (h : ∀ x t, ⟪L x, ψ t⟫ - t * ⟪V x, ψ t⟫ = E t * ⟪x, ψ t⟫)
    (hs : ∀ x y, ⟪L x,y⟫ = ⟪x,L y⟫) (hs' : ∀ x y, ⟪V x,y⟫ = ⟪x,V y⟫)
    (hu : ‖ψ 0‖ = 1) (hL : L (ψ 0) = 0) :
    a = -⟪V (ψ 0),ψ 0⟫ ∧ L v = Gromov.Quantum.Transfer.center (ψ 0) (V (ψ 0)) :=
  tangent hs hs' hu hL (weak_equation V hv ha h₀ h)

example (L : H →ₗ[ℝ] H) (μ e δ : ℝ) (f w : H)
    (hs : ∀ x y, ⟪L x,y⟫ = ⟪x,L y⟫) (lo : ∀ x, e * ‖x‖^2 ≤ ⟪x,L x⟫)
    (hu : ‖f‖ = 1) (ho : ⟪f,w⟫ = 0) (hw : w ≠ 0)
    (res : L f = μ • f + w) (cost : ⟪w,L w⟫ = (μ + δ) * ‖w‖^2) :
    e < μ ∧ ‖w‖^2 ≤ (μ-e)*(δ + μ-e) :=
  strict_lowering hs lo hu ho hw res cost

example {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (r : X → X) (h₀ : r 0 = 0)
    (h : ∀ x y, ‖x‖ ≤ 1/64 → ‖y‖ ≤ 1/64 →
      ‖(x - (6:ℝ) • r x) - (y - (6:ℝ) • r y)‖ ≤ ‖x-y‖/2)
    (y : X) (hy : ‖y‖ ≤ 1/768) : ∃! x, ‖x‖ ≤ 1/64 ∧ r x = y :=
  prescribe (ρ := 1/64) (by norm_num) h₀ h (by linarith)

example (L J : H →ₗ[ℝ] H) (f z w : H)
    (sym : ∀ x y, ⟪L x,y⟫ = ⟪x,L y⟫) (pos : ∀ x, 0 ≤ ⟪x,L x⟫)
    (mirror : ∀ x y, ⟪J x,y⟫ = ⟪x,J y⟫)
    (commute : ∀ x, L (J x) = J (L x)) (solve : L z = f)
    (fold : w + J w = z + J z) (sep : ⟪w,J f⟫ = 0)
    (reflect : 0 ≤ ⟪w,L (J w)⟫) : ⟪J z,f⟫ ≤ 0 :=
  (inverse_mirror L J f z w sym pos mirror commute solve fold sep reflect).2

example (A B : H →L[ℝ] H) (sym : ∀ x y, ⟪A x,y⟫ = ⟪x,A y⟫)
    (pos : ∀ x, 0 ≤ ⟪x,A x⟫) (symB : ∀ x y, ⟪B x,y⟫ = ⟪x,B y⟫)
    (x : H) (two : 2 * ⟪x,A x⟫ = 4909/315394560)
    (three : 2 * ⟪x,A (A x)⟫ = 41237423/430021558886400)
    (pinned : 2 * ⟪x,B (B x)⟫ = 117397127/3870194029977600)
    (hs : ‖B‖^2 ≤ 19589/1103880960) (n : ℕ) :
    |⟪x,B^[n+2] x⟫| ≤ (1/3) * (7/10)^n * ⟪x,A^[n+2] x⟫ :=
  attenuation sym pos symB x two three pinned hs n

example {ι : Type*} (E : H → ℝ) (x : ι → H) (V : ι → H → ℝ)
    (v r : ι → ℝ) (m : ℝ) (hm : 0 < m) (hr : ∀ i, 0 < r i)
    (upper : ∀ i w, V i w ≤ v i * ‖w‖^2) (dense : DenseRange x) :
    (∀ w, m * ‖w‖^2 ≤ E w) ↔
      ∀ i t p, 0 < t → t < r i → 0 < p → t^2 * ‖x i‖^2 ≤ p*(m - t*v i + p) →
        ∀ (a : ℝ) (w : H), 2*t*a*⟪x i,w⟫ + t*V i w - E w ≤ p*(a^2 + ‖w‖^2) :=
  gap_iff_static hm hr upper dense

example (n : ℕ) :
    |⟪stripM, stripB^[n + 2] stripM⟫| ≤ (1 / 3) * (7 / 10) ^ n * ⟪stripM, stripA^[n + 2] stripM⟫ :=
  strip_attenuation_unconditional n

example :
    2 * moment stripA stripM 0 = 1 / 351 ∧
    2 * moment stripA stripM 1 = 4909 / 315394560 ∧
    2 * moment stripA stripM 2 = 41237423 / 430021558886400 ∧
    2 * moment stripB stripM 2 = 117397127 / 3870194029977600 ∧
    ‖stripB‖ ^ 2 ≤ 19589 / 1103880960 :=
  ⟨strip_c1, strip_c2, strip_c3, strip_h3, stripB_norm_sq⟩
