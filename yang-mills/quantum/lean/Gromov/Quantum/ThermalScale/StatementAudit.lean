import Gromov.Quantum.ThermalScale

noncomputable section
set_option autoImplicit false
open Gromov.Quantum Gromov.Quantum.ThermalScale Real

example (r : ℕ) :
    ∃ b > 0, defect r b = 1/1000 ∧
      ∃ f : Space (side r) → ℝ, Continuous f ∧ 0 < pairing r f f ∧
      ∀ l : ℝ, exp (-(1/1000))*Z (side r) r b ≤ l →
      ∀ u v : Space (side r) → ℝ, Continuous u → Continuous v →
      pairing r f u = 0 → pairing r f v = 0 → pairing r u v = 0 →
      (1-(1/1997)^2) * blockCost r b l u ≤ blockCost r b l (fun z => u z + v z) :=
  wilson_retention r

example (r : ℕ) :
    ∃ b > 0, defect r b = 1/1000 ∧
      ∃ f : Space (side r) → ℝ, Continuous f ∧ 0 < pairing r f f ∧
        exp (-(1/1000)) * Z (side r) r b * pairing r f f ≤ reading r b f ∧
        ∀ g : Space (side r) → ℝ, Continuous g → pairing r g g = 1 → pairing r f g = 0 →
          reading r b g ≤ (1 - exp (-(1/1000))) * Z (side r) r b :=
  wilson_scale r

example : ∃ β : ℕ → ℝ, ∀ r, 0 < β r ∧ defect r (β r) = 1/1000 :=
  choose_scale

example {r : ℕ} (hr : 1 ≤ r) {b : ℝ} (tuned : defect r b = 1/1000)
    {A : ℕ → ℕ → ℕ → ℕ → ℝ} (H : Thermal.Tori A) (matchZ : Matches A r b)
    {n : ℕ} (hn : side r ≤ n) :
    (∀ i, H.r n n n i ^ period r ≤ 98/125) ∧
    exp (H.thermal n n n n) - 1 ≤ exp (-(log (125/98)) * n / (6 * period r)) :=
  all_larger hr tuned H matchZ hn

example {r : ℕ} (hr : 1 ≤ r) {b : ℝ} (tuned : defect r b = 1/1000)
    {A : ℕ → ℕ → ℕ → ℕ → ℝ} (H : Thermal.Tori A) (matchZ : Matches A r b)
    {n : ℕ} (hn : side r ≤ n) (i : ℕ) {τ m : ℝ} (hτ : 0 < τ)
    (rate : H.r n n n i ^ period r = exp (-τ*m)) :
    log (125/98) / τ ≤ m :=
  physical_floor hr tuned H matchZ hn i hτ rate

example {r : ℕ} (hr : 1 ≤ r) {b : ℝ} (tuned : defect r b = 1/1000)
    {A : ℕ → ℕ → ℕ → ℕ → ℝ} (H : Thermal.Tori A) (matchZ : Matches A r b) :
    1/2000 ≤ exp (H.thermal (side r) (side r) (side r) (period r)) - 1 :=
  excited_weight hr tuned H matchZ

example {r : ℕ} (hr : 2 ≤ r) {b : ℝ} (tuned : defect r b = 1/1000)
    {A : ℕ → ℕ → ℕ → ℕ → ℝ} (H : Thermal.Tori A) (matchZ : Matches A r b)
    {M : ℝ} (hm : 0 < M)
    (halfBound : exp (H.thermal (side r) (side r) (side r) (r+1)) - 1 ≤ M) :
    ∃ i, 1/(4000*M) < H.r (side r) (side r) (side r) i ^ (r+1) :=
  one_survives hr tuned H matchZ hm halfBound

example {r : ℕ} (hr : 1 ≤ r)
    {R : ℕ → ℕ → ℕ → ℕ → ℝ} (H : Thermal.Tori R) (i : ℕ) :
    log (1+(H.r (side r) (side r) (side r) i ^ period r)^2) ≤ later R r :=
  later_lower hr H i

example {r : ℕ} (hr : 1 ≤ r) {b : ℝ} (tuned : defect r b = 1/1000)
    {A : ℕ → ℕ → ℕ → ℕ → ℝ} (H : Thermal.Tori A) (matchZ : Matches A r b)
    {δ : ℝ} (hd : 0 < δ) (meas : δ ≤ later A r) :
    ∃ i, 499*δ < H.r (side r) (side r) (side r) i ^ period r :=
  later_witness hr tuned H matchZ hd meas

example (n r : ℕ) [NeZero n] {q : ℝ}
    (low : 2/3 < q) (high : q < 1) :
    ∃ b > 0, Z₂ n r b = q * Z n r b ^ 2 :=
  wilson_tune n r low high

example (n r : ℕ) [NeZero n] {d : ℝ} (hd : 0 < d) (hu : d < 1/3) :
    ∃ b > 0, 2 * Real.log (Z n r b) - Real.log (Z₂ n r b) = d :=
  wilson_defect n r hd hu

example {t : ℕ} (ht : 3 ≤ t) :
    ∃ (A : ℕ → ℕ → ℕ → ℕ → ℝ) (H : Thermal.Tori A),
      2*A (3*t) (3*t) (3*t) t - A (3*t) (3*t) (3*t) (2*t) = 1/1000 ∧
      ∀ n i, (↑(3*t) : ℝ)^3 * H.r n n n i ^ t ≤ 1/500 :=
  Multiplicity.escape ht

example (n r : ℕ) [NeZero n] {q : ℝ} (low : 1/4 < q) (high : q < 1) :
    ∃ b > 0, Z₂ n r b = q * Z n r b ^ 2 :=
  wilson_tune_sharp n r low high

example (n r : ℕ) [NeZero n] {d : ℝ} (hd : 0 < d) (hu : d < Real.log 4) :
    ∃ b > 0, 2 * Real.log (Z n r b) - Real.log (Z₂ n r b) = d :=
  wilson_defect_sharp n r hd hu

example (n r : ℕ) [NeZero n] :
    ∃ x : Space n, ∃ m₁ m₂ : Mask, m₁ ≠ m₂ ∧
      Joined (action r) (twistMask m₁ x) x ∧
      Joined (action r) (twistMask m₂ x) x :=
  two_of_eight_joined r

example {r : ℕ} (hr : 1 ≤ r) {b : ℝ} (tuned : defect r b = 1/1000)
    {A : ℕ → ℕ → ℕ → ℕ → ℝ} (H : Thermal.Tori A) (matchZ : Matches A r b)
    {n : ℕ} (hn : side r ≤ n) :
    (∀ i, H.r n n n i ^ period r ≤ 32/125) ∧
    exp (H.thermal n n n n) - 1 ≤ exp (-(log (125/32)) * n / (6 * period r)) :=
  all_larger_sharp hr tuned H matchZ hn

example {t : ℕ} (ht : 3 ≤ t) :
    ∃ X : ℕ → ℕ → ℝ, Thermal.Slice X ∧ 0 < X (3 * t) t ∧ X (6 * t) t = 3 * X (3 * t) t :=
  Thermal.Slice.triple_sharp ht
