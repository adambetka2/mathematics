import Gromov.Quantum.TraceBands

noncomputable section
set_option autoImplicit false
open Gromov.Quantum.TraceBands

example {b E A C P Q : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1/10)
    (ha : 0 ≤ A) (hc : 0 ≤ C) (h : 0 < A+C)
    (hp : (1-E/3)*A ≤ P) (hq : (1-2*E/9)*C ≤ Q)
    (ht : P+Q ≤ (1-Real.sqrt (1-16*b/3))*(A+C))
    (hs : P ≤ (1-Real.sqrt (1-16*b/3) - 8*b/3)*A + (1-Real.sqrt (1-16*b/3))*C) :
    2322/1000 ≤ E :=
  tenth (U := 1-Real.sqrt (1-16*b/3)) (A := A) (C := C) (P := P) (Q := Q)
    ⟨ha,hc,h,hp,hq,ht,hs⟩ hb hb' rfl

example {κ b ev : ℝ → ℝ} {u ξ S : ℝ}
    (hk : HasDerivAt κ ((2*ξ-1)*κ u) u)
    (hb : HasDerivAt b (-4*ξ*b u) u)
    (he : HasDerivAt ev (-2*S*ev (b u)) (b u)) :
    κ u * ev (b u) + deriv (fun z => κ z * ev (b z)) u =
    ξ*(2+8*b u*S)*(κ u * ev (b u)) := trace_response hk hb he

example {E B E' B' : ℝ → ℝ} {u v : ℝ} (hu : u ≤ v)
    (he : ∀ t ∈ Set.Icc u v, HasDerivAt E (E' t) t)
    (hb : ∀ t ∈ Set.Icc u v, HasDerivAt B (B' t) t)
    (h : ∀ t ∈ Set.Icc u v, (1-B' t)*E t ≤ E t + E' t) :
    E u * Real.exp (B u - B v) ≤ E v := budget hu he hb h

example {δ R b : ℝ} (hb : 0 < b) (h : b ≤ 1/210)
    (hr : R ≤ (183808/81)*b^4 + 2^22*b^6)
    (hi : δ/3 ≤ 71/1260*b^2 + 128/9*b^2*δ + R)
    (lo : 71/1260*b^2 ≤ δ/3 + 128/9*b^2*δ + R) :
    |δ-71/420*b^2| ≤ 7220*b^4 ∧ 0 < δ :=
  quadratic_shift_bound hb h (remainder hb h hr).1 hi lo

example {E : ℝ → ℝ} {u τ A : ℝ}
    (hw : HasDerivAt E (A - E u) u) :
    HasDerivAt (fun v => Real.exp (2*τ*E v) - Real.exp (τ*E v))
      (τ*(2*Real.exp (2*τ*E u)-Real.exp (τ*E u))*(A-E u)) u :=
  threshold hw

example (n m : ℕ) :
    cgAverage n m ≤ ((n : ℝ) + 1) * ((m : ℝ) + 1) / 8 ∧
    cgAverage n m ≤ 3 / 8 * (n : ℝ) * (m : ℝ) :=
  ⟨cgAverage_le_sharp n m, cgAverage_le_three_eighths n m⟩

example : cgAverage 1 1 = 3 / 8 := cgAverage_one_one

example {b E A C P Q : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1/10)
    (h : Bands (1 - Real.sqrt (1 - 16*b/3)) (8*b/3) E A C P Q) :
    232493 / 100000 ≤ E :=
  tenth_sharp h hb hb' rfl

example : majorantU (1 / 16) < 184 / 1000 ∧ majorantH (1 / 16) < 1 / 4 :=
  majorantH_at_sixteenth
