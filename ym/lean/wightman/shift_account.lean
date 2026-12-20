import ShiftSignal

/-!
# Accounting for finite insertions in the ordinary Wilson law

A sum of separated marked words gives a fixed finite sum of Wilson
moments. Its terms and coefficients are independent of the cutoff.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open YangMills YangMills.Wilson YangMills.Reconstruction MeasureTheory Filter Set Real
open scoped Topology
open YMMassGap.Torus YMMassGap.Shift.Cycle
namespace YMMassGap.Shift.OpenAI.TubeWave

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}
    {B : Maxwell.Reference g}
    {p : ℕ → ℕ} {m n : ℕ} {D : WilsonData B C}
    {e : EvenPeriods C}

abbrev oneTerm (t : Term C p) : Formula C p := ⟨1,fun _ => t⟩

abbrev plus (a b : Formula C p) : Formula C p :=
  ⟨a.count+b.count,Fin.append a.terms b.terms⟩

theorem plus_finite (a b : Formula C p) (u : ℕ × ℕ) :
    (plus a b).finite u = a.finite u + b.finite u := by
  simp only [Formula.finite,plus]
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right,Complex.add_re]

theorem plus_value (a b : Formula C p) (T : Hierarchy C) (χ : Option T.Character) :
    (plus a b).value T χ = a.value T χ + b.value T χ := by
  simp only [Formula.value,plus]
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right,Complex.add_re]

theorem one_value (t : Term C p) (T : Hierarchy C) (χ : Option T.Character) :
    (oneTerm t).value T χ = (t.value T χ).re := by
  simp [Formula.value,oneTerm]

theorem finite_law (C : WilsonFamily g) (l : ℕ+) (β : ℝ) :
    IsFiniteMeasure (wilsonLaw g l β C.haar) := by
  have b := (boltzmann_cont g l β).div_const (ordinaryZ g l β C.haar)
  exact isFiniteMeasure_withDensity_ofReal
    (b.integrable_of_hasCompactSupport (μ:=links C.haar _) (.of_compactSpace _)).hasFiniteIntegral

abbrev coupling (C : WilsonFamily g) (p : ℕ → ℕ) (u : ℕ × ℕ) := C.beta u.2 (p u.1)

def expectation (e : EvenPeriods C) (p : ℕ → ℕ) (u : ℕ × ℕ) (A : Reel C p u → ℝ) :=
  let := nz e p u
  mean C.haar (action g (coupling C p u)) A

theorem expect_add (e : EvenPeriods C) (p : ℕ → ℕ) (u : ℕ × ℕ)
    {A B : Reel C p u → ℝ} (a : Continuous A) (b : Continuous B) :
    expectation e p u (fun V => A V + B V) = expectation e p u A + expectation e p u B := by
  let := nz e p u
  let w := Cycle.weight (action g (coupling C p u)) (ticks C p u) (2*ticks C p u)
  have i := (w.continuous.mul a).integrable_of_hasCompactSupport
    (μ:=law C.haar _) (.of_compactSpace _)
  have j := (w.continuous.mul b).integrable_of_hasCompactSupport
    (μ:=law C.haar _) (.of_compactSpace _)
  simp only [expectation,mean,mul_add]
  erw [integral_add i j,add_div]
  rfl

def Accounts (e : EvenPeriods C) (p : ℕ → ℕ) (A : Film C p) (a : Formula C p) : Prop :=
  ∀ᶠ u in iterated, Continuous (A u) ∧ expectation e p u (fun U => (A u U).re) = a.finite u

variable {A A' : Film C p} {a b : Formula C p}

theorem Accounts.congr (h : Accounts e p A a) (eq : ∀ᶠ u in iterated, A u = A' u) :
    Accounts e p A' a := by
  filter_upwards [h,eq] with u hu he
  rwa [← he]

theorem Accounts.add (h : Accounts e p A a) (k : Accounts e p A' b) :
    Accounts e p (A+A') (plus a b) := by
  filter_upwards [h,k] with u ha hb
  refine ⟨ha.1.add hb.1,?_⟩
  simp only [Pi.add_apply,Complex.add_re,plus_finite]
  exact (expect_add e p u ha.1.re hb.1.re).trans (congrArg₂ (· + ·) ha.2 hb.2)

theorem Frame.accounts (f : Frame C n) (D : WilsonData B C) (hp : StrictMono p)
    (c : ℂ) (v : Fin n → C.Token) :
    Accounts e p (Film.scale c (f.showOn v e p)) (oneTerm (f.term hp c v)) := by
  refine Eventually.of_forall fun u => ⟨continuous_const.mul (f.show_cont v D u),?_⟩
  let := nz e p u
  let := finite_law C (periodSide C p u) (coupling C p u)
  let W := fun V => c * f.word p v u V
  have w : Continuous W := continuous_const.mul (f.word_cont D v u)
  have i := w.integrable_of_hasCompactSupport
    (μ:=wilsonLaw g (periodSide C p u) (coupling C p u) C.haar) (.of_compactSpace _)
  refine (decode_mean C (twice C e (p u.1) u.2) (coupling C p u) w.re).trans ?_
  refine (integral_re i).trans ?_
  simp only [W,integral_const_mul,Formula.finite,oneTerm,Finset.univ_unique,Finset.sum_singleton]
  rfl

theorem Poly.accounts {f : Frame C n} (h : Poly e p f A) (D : WilsonData B C)
    (hp : StrictMono p) : ∃ a : Formula C p, Accounts e p A a := by
  induction h with
  | atom c v => exact ⟨_,f.accounts D hp c v⟩
  | add _ _ h k =>
    obtain ⟨_,a⟩ := h
    obtain ⟨_,b⟩ := k
    exact ⟨_,a.add b⟩
  | congr _ eq ih =>
    obtain ⟨_,b⟩ := ih
    exact ⟨_,b.congr eq⟩

theorem Poly.real {f : Frame C n} (h : Poly e p f A) (D : WilsonData B C) :
    Poly e p f (fun u U => ((A u U).re:ℂ)) := by
  apply ((h.add (h.bar D)).scale (2:ℂ)⁻¹).congr
  exact Eventually.of_forall fun u => funext fun U => by
    simp only [Film.scale,Film.bar,Pi.add_apply,Complex.re_eq_add_conj,starRingEnd_apply]
    ring

theorem Poly.imag {f : Frame C n} (h : Poly e p f A) (D : WilsonData B C) :
    Poly e p f (fun u U => ((A u U).im:ℂ)) := by
  apply ((h.add ((h.bar D).scale (-1))).scale (2*Complex.I)⁻¹).congr
  exact Eventually.of_forall fun u => funext fun U => by
    simp only [Film.scale,Film.bar,Pi.add_apply,Complex.im_eq_sub_conj,starRingEnd_apply]
    ring

end YMMassGap.Shift.OpenAI.TubeWave
