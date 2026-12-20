import ym_mass_gap.derived

set_option autoImplicit false

section CubicIncidence
open Filter YMMassGap.Bending YMMassGap.Vacuum YMMassGap.Vacuum.Assembly.Cubic

example {n : ℕ} [NeZero n] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hn : 5 ≤ n) (H : Blocks n E) :
    incident H ≤ (if n = 5 then 47 / 8 else 41 / 7) * disjoint H :=
  row_bound hn H

example {S : Spectrum} (X : Experiment S) (B : ℕ → ℝ → Frame)
    (pos : ∀ k, 0 < X.κ k)
    (energy : ∀ k t, S.cut < t → (X.cutoff k).M t = X.κ k * (B k t).Q)
    (hessian : ∀ k t, S.cut < t →
      X.split.bend k t = X.κ k ^ 2 * ((B k t).D + (B k t).A + (B k t).F))
    (live : S.Excited) (hk : Tendsto X.κ atTop atTop) (δ : ℝ) :
    ¬ (geometry X B pos energy hessian).Test δ :=
  obstruction X B pos energy hessian live hk δ

end CubicIncidence

section WilsonMoments
open YMMassGap.Vacuum.Magnetic YMMassGap.QuantumRigidity YMMassGap.Infrared
variable {L A : Type} [Fintype L] [CommRing A] [Algebra ℝ A] {b : ℝ}

example {N : ℕ} {hN : 2 ≤ N} {C : Core (LieAxis L (N ^ 2 - 1)) A} {e : L} {rest : A}
    (W : Fin 4 → WilsonInsertion C hN e) (hV : C.V = rest - b • ∑ p, (W p).trace)
    (hrest : ∀ a, C.X (e, a) rest = 0) (hb : 0 ≤ b) :
    (∑ a, C.raw C.ℓ (e, a)) ≤ 2 * fundCasimir N * b ∧
    (∑ a, C.avg (C.score (e, a) ^ 2)) ^ 2 ≤ ((N : ℝ)^2 - 1)^2 / (4 * N) * b ∧
    (∑ a, C.avg (C.score (e, a) ^ 4)) ≤ 9 / 2 * fundCasimir N * b :=
  wilson_link_bounds W hV hrest hb

example {B : Core (Axis L) A} {P : Type} [Fintype P]
    {v : ℝ} {f : P → A} (hV : B.V = v • (1 : A) - b • ∑ p, f p)
    (hs : ∀ p, IsWilsonSquare (N := 2) B (by decide) (f p)) :
    ∃ c : ℝ, lap B.X B.V = c • (1 : A) - (B.V + B.V + B.V) :=
  su2_wilson_character hV hs

example {B : Core (Axis L) A} {e : L} {rest : A}
    (frame : LieFrame (suN 2 (by decide)) B)
    (W : Fin 4 → WilsonInsertion (N := 2) B (by decide) e)
    (hV : B.V = rest - b • ∑ p, (W p).trace)
    (hrest : ∀ a, B.X (e, a) rest = 0) (hb : 0 ≤ b) :
    linkBending B e + 1/2 * ∑ a, B.avg (B.score (e, a) ^ 2) ≤ 3/2 * b ∧
    (∑ a, B.avg (B.score (e, a) ^ 2)) ≤ 3 * b := by
  have h := (wilson_hessian_bounds (N := 2) frame W hV hrest hb).2
  norm_num [fundCasimir_su2] at h
  exact ⟨h.1, h.2.trans_eq (by ring)⟩

end WilsonMoments

section IndividualBudgets
open Filter YMMassGap YMMassGap.ContinuumTarget YMMassGap.Vacuum
open YMMassGap.QuantumRigidity.ReciprocalRigidity

example {g : Gauge} {R : Reference g} (Q : Theory R) :
    ∀ᶠ x in residual Q.H, ∃ hx : Q.sector.center x ≠ 0, ∀ d > 0,
      Q.sector.HasGap d ↔ d ≤ (detector Q.sector hx).edge :=
  generic_detector Q

example (tables : (g : Gauge) → Reference g) :
    Final.Problem tables ↔ ∀ g : Gauge, ∃ V : Theory (tables g),
      ¬ IsMeagre {x : V.H | ∀ hx : V.sector.center x ≠ 0, ∃ T I : ℝ, 0 < T ∧
        ∀ R : ℝ, ∃ u ≥ R, (∫ t in T..u, relFlex (detector V.sector hx) t) ≤ I} :=
  problem_iff_individual_budgets tables

end IndividualBudgets

section Reconstruction
open MeasureTheory Set Filter Topology YMMassGap YMMassGap.ContinuumTarget
  YMMassGap.ContinuumBridge YMMassGap.QuantumRigidity.ReciprocalRigidity

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] (S : Sector H)

example (U : X → H ≃ₗᵢ[ℂ] H) (add : ∀ a b x, U (a+b) x = U a (U b x))
    (hc : ∀ x, Continuous (fun t => U t x)) (x : H) :
    ∃ μ : Measure X, IsFiniteMeasure μ ∧ ∀ a, inner ℂ x (U a x) =
      ∫ p, Complex.exp (Complex.I * (mink p a : ℂ)) ∂μ :=
  joint_law U add hc x

example (U : X → H ≃ₗᵢ[ℂ] H) (add : ∀ a b x, U (a+b) x = U a (U b x))
    (V : Lorentz → H ≃ₗᵢ[ℂ] H) (cov : ∀ Λ a x, V Λ (U a x) = U (Λ.L a) (V Λ x))
    (hc : ∀ x, Continuous (fun Λ => V Λ x))
    (m : ℝ) (low : ∀ (x : H) (v : ℂ),
      HasDerivAt (fun t => inner ℂ x (U (AxisContinuum.time t) x)) v 0 → m * ‖x‖^2 ≤ v.im)
    (Ω : H) (unit : ‖Ω‖ = 1) (vac : ∀ a, U a Ω = Ω)
    (unique : ∀ x, (∀ a, U a x = x) → x = inner ℂ Ω x • Ω) :
    ∃ S : Sector H, S.U = U ∧ S.Ω = Ω := by
  let D : OneFrame H := ⟨U, add, ⟨V, cov, hc⟩, m, low⟩
  exact ⟨D.toTranslations.toSector unit vac unique, rfl, rfl⟩

example (D : Translations H) (Ω : H) (unit : ‖Ω‖ = 1) (vac : ∀ a, D.U a Ω = Ω)
    (unique : ∀ x, (∀ a, D.U a x = x) → x = inner ℂ Ω x • Ω) :
    ∃ V : Sector H, V.U = D.U ∧ V.Ω = Ω ∧ V.law = D.law :=
  ⟨D.toSector unit vac unique, rfl, rfl, rfl⟩

example (t : ℝ) (ht : 0 ≤ t) (x : H) :
    S.T t x = ∫ r, S.U (AxisContinuum.time (t*r)) x ∂ProbabilityTheory.cauchyMeasure 0 1 :=
  Translations.reconstruction _ cauchy_char S ht x

example (A : Set ℝ) (ha : MeasurableSet A) (x : H) :
    ‖Energy.proj S A x‖^2 = (S.law x).real {p | p 0 ∈ A} := by
  rw [Energy.sq_norm S ha, Energy.law, measureReal_def, Measure.map_apply
    (measurable_pi_apply 0) ha]
  rfl

example (A B : Set ℝ) (ha : MeasurableSet A) (hb : MeasurableSet B) :
    (Energy.proj S A).adjoint = Energy.proj S A ∧
    (Energy.proj S A).comp (Energy.proj S B) = Energy.proj S (A ∩ B) :=
  ⟨(Energy.hamiltonian S).proj_selfAdjoint ha, (Energy.hamiltonian S).proj_inter ha hb⟩

example (A : ℕ → Set ℝ) (ha : ∀ i, MeasurableSet (A i))
    (hd : Pairwise (Function.onFun Disjoint A)) (x : H) :
    HasSum (fun i => Energy.proj S (A i) x) (Energy.proj S (⋃ i, A i) x) :=
  projection_hasSum (Energy.hamiltonian S).toPreHamiltonianPVM ha hd x

example {g : Gauge} {R : Reference g} (Q : Theory R) (δ : ℝ) (h : 0 < δ) :
    Energy.proj Q.sector (Ioo 0 δ) = 0 ↔ ∃ m : ℝ, Final.AtMass Q m ∧ δ ≤ m :=
  Energy.core_mass Q h

example {g : Gauge} {R : Reference g} (Q : Theory R)
    {A : ℕ} {D : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (a : 0 < A)
    (cal : YMMassGap.Opposite.Recurrent (fun p k =>
      2000 ≤ A * D k ∧ YMMassGap.Opposite.PassAngles (b p k) (A * D k)))
    (link : YMMassGap.Opposite.Moments.Matches (Energy.core Q) A D
      (YMMassGap.Opposite.Moments.wilson b)) :
    ∃ m : ℝ, Final.AtMass Q m ∧ Real.log 5 / (2 * (A : ℝ)) ≤ m :=
  Energy.opposite_mass Q a cal link

example (tables : (g : Gauge) → Reference g) :
    Final.Problem tables ↔ ∀ g : Gauge, ∃ M : RealTimeModel (tables g),
      ¬ IsMeagre {x : M.H | ∀ hx : M.toTheory.sector.center x ≠ 0, ∃ T I : ℝ, 0 < T ∧
        ∀ R : ℝ, ∃ u ≥ R, (∫ t in T..u, relFlex (Vacuum.detector M.toTheory.sector hx) t) ≤ I} :=
  problem_iff_real_time tables

example {g : Gauge} {R : Reference g} (Q : Theory R) :
    ∀ᶠ x in residual Q.H, Q.sector.center x ≠ 0 ∧ ∀ m > 0,
      Final.AtMass Q m ↔ Tendsto (fun n : ℕ =>
        signal Q.sector.U Q.sector.Ω x (n+1) / signal Q.sector.U Q.sector.Ω x n)
        atTop (𝓝 (Real.exp (-m))) :=
  generic_mass Q

example (tables : (g : Gauge) → Reference g) :
    Final.Problem tables ↔ ∀ g : Gauge, ∃ M : RealTimeModel (tables g),
      ¬ IsMeagre {x : M.H | x - inner ℂ M.Ω x • M.Ω ≠ 0 ∧
        ¬ Tendsto (ratio M.D.U M.Ω x) atTop (𝓝 1)} :=
  problem_iff_ratio tables

end Reconstruction

section FiniteProbes
open Filter Topology Set YMMassGap YMMassGap.ContinuumTarget YMMassGap.ContinuumBridge

variable {g : Gauge} {R : Reference g} (Q : Theory R) (v : ℕ → Q.H)
  (ht : Dense (Submodule.span ℂ (range v) : Set Q.H))

example : ∃ v : ℕ → Q.H, (∀ j, v j ∈ AxisContinuum.compactStates Q.fields) ∧
    Dense (Submodule.span ℂ (range v) : Set Q.H) := compact_samples Q

include ht in
example {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) {m : ℝ} (hm : 0 < m) :
    Final.AtMass Q m ↔ Tendsto (fun n : ℕ =>
      (∑ j ∈ Finset.range (k n), (1/2 : ℝ)^j / (2 * (1 + ‖Q.sector.center (v j)‖^2)) *
        signal Q.sector.U Q.sector.Ω (v j) n) ^ (n : ℝ)⁻¹) atTop (𝓝 (Real.exp (-m))) :=
  atMass_iff_reading Q v ht hk hm

include ht in
example {a : ℕ} (ha : 0 < a) :
    Q.sector.HasGap (Real.log 2 / a) ↔ ∃ᶠ n in atTop,
      reading Q.sector.U Q.sector.Ω v (a*n) (a*(n+1)) ≤
        (1/2 : ℝ) * reading Q.sector.U Q.sector.Ω v (a*n) (a*n) := by
  simp only [gap_iff_halving Q.sector v ht ha, difference, sub_nonpos]

include ht in
example (F : ℕ → ℕ → ℕ → ℝ)
    (matchAt : ∀ a n, Tendsto (F a n) atTop (𝓝
      (reading Q.sector.U Q.sector.Ω v (a*n) (a*(n+1)) -
        (1/2 : ℝ) * reading Q.sector.U Q.sector.Ω v (a*n) (a*n)))) :
    (∃! m, Final.AtMass Q m) ↔
      ∃ a : ℕ, 0 < a ∧ ∃ᶠ n in atTop, ∃ᶠ i in atTop, F a n i < 0 :=
  (Final.unique_mass Q).symm.trans (massive_iff_regulated_halving Q v ht F matchAt)

example (tables : (g : Gauge) → Reference g) :
    Final.Problem tables ↔ ∀ g : Gauge, ∃ M : RealTimeModel (tables g),
      ∃ a : ℕ, 0 < a ∧ ∀ r : ℕ, ∃ n ≥ r,
        reading M.D.U M.Ω (samples M.toTheory) (a*n) (a*(n+1)) ≤
          (1/2 : ℝ) * reading M.D.U M.Ω (samples M.toTheory) (a*n) (a*n) := by
  simp only [problem_iff_halving, frequently_atTop, difference, sub_nonpos]

end FiniteProbes
