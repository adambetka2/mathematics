import MassGap.AxisContinuum

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open YMMassGap YMMassGap.ContinuumTarget YMMassGap.AxisContinuum

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {g : Gauge} {S : Sector H} (F : Fields g S)

example (x : H) (h : ∀ t : ℝ, S.U (space t) x = x) :
    S.U (time 1) x = x ∧ x = inner ℂ S.Ω x • S.Ω :=
  ⟨time_fixed F h 1, vacuum_of_space F h⟩

example (T : Stress F) (P : Profiles) (A a : End F) (h : Product F A a) :
    ∀ᶠ j in atTop, ∀ w : F.D, Complex.I • (F.Φ (T.B 0 1) (P.q j) (A w)
      - A (F.Φ (T.B 0 1) (P.q j) w)) = a w :=
  (h.ward T P).mono fun _ e w => congrArg (fun L : End F => L w) e

example : Dense (Submodule.span ℂ {x : H | ∃ A a, Product F A a ∧
    (A F.vacuum : H) = x} : Set H) := total F

example (n : ℕ) (B : Fin n → g.Label) (f : Fin n → Test) (v : F.D) :
    HasDerivAt (fun t => inner ℂ (v : H)
      (S.U (space t) (word F.Φ n B f F.vacuum))) (inner ℂ (v : H)
      (∑ i, word F.Φ n B (slot f i) F.vacuum : F.D)) 0 := by
  simpa only [tangent,LinearMap.sum_apply,op_apply] using word_derivative F n B f v

variable {N : ℕ} {s B M : ℝ} (T : Stress F) (P : Profiles)
  (U : Descent.Channel (H →L[ℝ] H) N)
  (m : Match T P U s) (test : U.BandTest B M) (vol : Volume T P)

include m test vol in
example {x : H} (hx : ∀ j, U.cut.P j x = x) :
    x = inner ℂ S.Ω x • S.Ω :=
  vacuum_of_space F (space_fixed m test vol hx)

include m test vol in
example {x : H} (hx : inner ℂ S.Ω x = 0) : ∀ᵐ p ∂S.law x, s/2 < p 0 :=
  exclusion F (m.cuts.lower m.positive) (fun _ => space_fixed m test vol) hx

include m test vol in
example : 0 < s/2 ∧ ∀ x : H, S.law x {p | 0 < p 0 ∧ p 0 < s/2} = 0 :=
  S.gap_iff_open.mp (gap_of_band m test vol)

variable {R : Reference g} (Q : Theory R) (D : Family Q)
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {V : ℕ → E →L[ℝ] E} {t : ℕ → ℕ × ℕ → ℝ}
  (row : ∀ j, Axis.Periodic (V j) (t j)) (dom : ∀ j, ‖D.K j‖ ≤ ‖V j‖)

include row dom in
example (bound : ∀ b : ℕ, ∃ n ≥ b, ∀ d : ℕ, ∃ r ≥ d, ∀ c : ℕ, ∃ a ≥ c,
    ∑ j ∈ Finset.range n, t j (r,a) ≤ (n:ℝ) / 10^25) :
    (∃ j : ℕ, 0 < D.s₀ / 2^j / 2 ∧ ∀ x : Q.H,
      Q.sector.law x {p | 0 < p 0 ∧ p 0 < D.s₀ / 2^j / 2} = 0) ∧
    ∃ m : ℝ, 0 < m ∧ IsLUB {a | Q.sector.OpenGap a} m := by
  have hm : Axis.CutoffMean t := by simpa only [Axis.CutoffMean,frequently_atTop] using bound
  obtain ⟨j,hj,_,_,hmass⟩ := D.of_periodic row dom hm
  exact ⟨⟨j,hj⟩,hmass⟩
