import ym_mass_gap.overlap

noncomputable section
set_option autoImplicit false
open MeasureTheory Real YMMassGap.Overlap

example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {a w : X → H} {c : Y → H}
    (i : Integrable a μ) (k : Integrable w μ) (j : Integrable c ν)
    {s d ρ u : ℝ} (hs : 0 ≤ s) (hd : 0 < d)
    (hr : 0 ≤ ρ) (hr' : 128*ρ ≤ d) (hu : 0 ≤ u) (hu' : 128*u ≤ d)
    (n : ℕ)
    (pos : ∀ x y, 0 ≤ inner ℝ (a x) (c y))
    (test : ∀ x y, (d*(s+d)/16)^n * inner ℝ (a x) (c y) ≤ inner ℝ (w x) (c y))
    (cost : ∀ x z, inner ℝ (w x) (w z) ≤
      ((ρ*s + ρ^2/2 + u*(s+ρ) + 6*u^2)^n)^2 * inner ℝ (a x) (a z)) :
    16^n * (inner ℝ (∫ x, a x ∂μ) (∫ y, c y ∂ν))^2 ≤
      ‖∫ x, a x ∂μ‖^2 * ‖∫ y, c y ∂ν‖^2 := by
  exact separated i k j hs hd hr hr' hu hu' n pos test cost

example {x y d : ℝ} (hx : 0 ≤ x) (hx' : x ≤ π) (hy : 0 ≤ y)
    (hy' : y ≤ π) (hd : 0 ≤ d) (sep : d ≤ |x-y|) :
    d*(sin x+d)/16 ≤ |cos x-cos y| := by
  exact angle_gap hx hx' hy hy' hd sep

example {base skew rest dist z M : ℝ}
    (loss : base ≤ 1-dist^2/4)
    (odd : skew ≤ M*z*dist) (even : rest ≤ M*z^2) :
    base+skew+rest ≤ exp ((M^2+M)*z^2) := by
  exact absorb loss odd even

example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P Q : H) (first second cost : ℝ)
    (same : inner ℝ Q P = first) (pair : ‖P‖^2 = second)
    (price : ‖Q‖^2 ≤ second+cost) :
    2*(first-second)+‖Q-P‖^2 ≤ cost := by
  exact innovation P Q first second cost same pair price

example {loss Q K b A : ℝ} (hl : 0 ≤ loss) (hq : 0 ≤ Q)
    (hk : 0 ≤ K) (hb : 0 ≤ b) (cs : Q^2 ≤ loss*A) (price : A ≤ K*b*Q) :
    Q ≤ K*(b*loss) := by
  exact divergence hl hq hk hb cs price

example {b l m U : ℝ} (hb : 1 ≤ b) (hl : 0 ≤ l)
    (pack : l ≤ 13*m) (loss : 3*m ≤ (6*b+4+4*m)*U) (hu : 0 ≤ U) :
    3*l ≤ (130*b+4*l)*U := by
  exact angular_floor hb hl pack loss hu
