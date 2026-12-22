import MassGap.Axis

noncomputable section
set_option autoImplicit false
open Filter Topology MeasureTheory Finset YMMassGap YMMassGap.Axis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {S : ContinuousOSSystem} {N : ℕ} {s : ℝ} (ι : OSContHilbert S →ₗᵢ[ℝ] H)
  (U : Descent.Channel (H →L[ℝ] H) N)
  (p h : H →L[ℝ] H)
  (W : Local U (ι (osContVac S)) p) (R : Boost U p h) (D : Spectral S ι s U h)
  {B M : ℝ} (hb : Descent.Budget N B M) (hgen : U.Translation)
  (h1 : ‖U.cut.low 0 (U.raw 0)‖ ≤ B) (h2 : ‖U.raw 0‖ ≤ M)

include hb hgen h1 h2 in
example : Tendsto (fun j => (U.smear j).Q (Descent.bend U.raw 0)) atTop (𝓝 0) :=
  (show U.BandTest B M from ⟨hb,h1,h2,hgen⟩).charge_zero

include W R D hb hgen h1 h2 in
example (x : OSContHilbert S) (hx : inner ℝ x (osContVac S) = 0) :
    ∀ᵐ e ∂D.μ x, 1/2 < e :=
  D.exclusion (B := B) (M := M) ⟨hb,h1,h2,hgen⟩ W R hx

include W R D hb hgen h1 h2 in
example : HasContinuousGap (osContSemigroup S) (osContVac S) (s/2) ∧ OSContHasExpDecay S (s/2) :=
  ⟨D.gap (B := B) (M := M) ⟨hb,h1,h2,hgen⟩ W R,
   D.decay (B := B) (M := M) ⟨hb,h1,h2,hgen⟩ W R⟩

example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {K : H →L[ℝ] H} {z : ℕ → ℝ} (Q : Rows K z) (d : ℝ) (hd : 0 ≤ d)
    (hz : ∀ a : ℕ, ∃ n ≥ a, z n ≤ d^(4*n)) : ‖K‖ ≤ d :=
  Q.bound hd (frequently_atTop.mpr hz)

example {u : ℕ → ℝ} (hu : ∀ i, 0 ≤ u i)
    (hm : ∀ a : ℕ, ∃ n ≥ a, ∑ j ∈ range n, u j ≤ (n:ℝ) / 10^25) :
    ∀ a : ℕ, ∃ j ≥ a, (3 * 2^22 + 8) * u j +
      8 * 12^5 * (∑ r ∈ range j, u r / 2^(j-r)) ≤ 15 / 10^19 :=
  frequently_atTop.mp (common_scale hu (frequently_atTop.mpr hm))

example {H : Type*} [NormedRing H] {v : ℕ → H} (A : Ultraviolet v) :
    Tendsto (fun j => ‖v j‖) atTop (𝓝 0) := A.vanish

variable (F : Family S H) {z : ℕ → ℕ → ℝ} {d : ℕ → ℝ}
  (rr : ∀ j, Rows (F.K j) (z j)) (hd : ∀ j, 0 ≤ d j)
  (hz : ∀ j a : ℕ, ∃ n ≥ a, z j n ≤ d j ^ (4*n))
  (hm : ∀ a : ℕ, ∃ n ≥ a, ∑ j ∈ range n, d j ≤ (n:ℝ) / 10^25)

include rr hd hz hm in
example : ∃ j : ℕ, HasContinuousGap (osContSemigroup S) (osContVac S) (F.s₀ / 2^j / 2) ∧
    OSContHasExpDecay S (F.s₀ / 2^j / 2) :=
  F.of_rows rr hd (fun j => frequently_atTop.mpr (hz j)) (frequently_atTop.mpr hm)

include rr hd hz hm in
example (x : OSContHilbert S) (hx : inner ℝ x (osContVac S) = 0) (hn : x ≠ 0) :
    (∃ m, HasContinuousGap (osContSemigroup S) (osContVac S) m) ∧
    BddAbove {m | HasContinuousGap (osContSemigroup S) (osContVac S) m} ∧
    ∀ t : ℝ, 0 < t → 0 < inner ℝ x (osContSemigroup S t x) :=
  F.nontrivial rr hd (fun j => frequently_atTop.mpr (hz j)) (frequently_atTop.mpr hm) hx hn

example (hn : ¬ ∃ m, HasContinuousGap (osContSemigroup S) (osContVac S) m) :
    ∃ a : ℕ, ∀ n ≥ a, (n:ℝ) / 10^25 < ∑ j ∈ range n, ‖F.K j‖ :=
  eventually_atTop.mp (F.obstruction hn)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {V : ℕ → E →L[ℝ] E} {t : ℕ → ℕ × ℕ → ℝ}
  (P : ∀ j, Periodic (V j) (t j)) (dom : ∀ j, ‖F.K j‖ ≤ ‖V j‖)

include P dom in
example (small : ∀ a : ℕ, ∃ n ≥ a, ∀ b : ℕ, ∃ r ≥ b, ∀ c : ℕ, ∃ m ≥ c,
    ∑ j ∈ range n, t j (r,m) ≤ (n:ℝ) / 10^25) :
    ∃ j : ℕ, HasContinuousGap (osContSemigroup S) (osContVac S) (F.s₀ / 2^j / 2) ∧
      OSContHasExpDecay S (F.s₀ / 2^j / 2) :=
  F.of_periodic P dom (by simpa only [CutoffMean,frequently_atTop] using small)

include P dom in
example (hn : ¬ ∃ m, HasContinuousGap (osContSemigroup S) (osContVac S) m) :
    ∃ a : ℕ, ∀ n ≥ a, ∃ b : ℕ, ∀ r ≥ b, ∃ c : ℕ, ∀ m ≥ c,
      (n:ℝ) / 10^25 < ∑ j ∈ range n, t j (r,m) := by
  simpa only [eventually_atTop] using F.periodic_obstruction P dom hn
