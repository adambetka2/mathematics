import OpenAIShift
import YangMills.Existence
import Mathlib.Order.Filter.Curry

/-!
# From the Wilson construction interface to the shift test

Extract the centered, nonzero label, phase law and parity from the
published inputs. Match ordinary finite words using fixedPeriod followed
by pointwise, without an estimate uniform in the period.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
open YangMills YangMills.Wilson MeasureTheory Filter Set
open scoped Topology

namespace YMMassGap.Shift.OpenAI

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

/-- At positive separation the two points in the trace test are distinct. -/
theorem timePair_separated {r : ℝ} (hr : 0 < r) :
    Hierarchy.timePair r ∈ WilsonFamily.separated 2 := by
  have v : (Hierarchy.timePair r).ofLp 0 ≠ (Hierarchy.timePair r).ofLp 1 := by
    intro h
    have e := congrArg time h
    change -(r/2) = r/2 at e
    linarith only [e,hr]
  change Function.Injective (Hierarchy.timePair r).ofLp
  intro i j h
  fin_cases i <;> fin_cases j
  · rfl
  · exact (v h).elim
  · exact (v h.symm).elim
  · rfl

/-- Zero centered label would give the excluded empty Wick profile. -/
theorem trace_label (recn : T.Reconstructed) (tr : T.TraceTest) :
    T.toLabel 4 T.centeredTrace ≠ 0 := by
  intro h
  have z : T.centeredTrace = 0 := recn.injective 4 (h.trans (map_zero _).symm)
  apply tr.excludes []
  filter_upwards [self_mem_nhdsWithin] with r hr
  let label : T.Tag := ⟨4,T.centeredTrace⟩
  let v : Fin 1 → T.Tag := fun _ => label
  obtain ⟨L,hL⟩ := tr.linearInsertion (some T.selected) (Hierarchy.timePair r)
    (timePair_separated hr) v
  have e : (fun _ : Fin 2 => label) = Fin.cons label v := by
    funext j
    fin_cases j <;> rfl
  change T.correlation (some T.selected) (fun _ : Fin 2 => label) _ = _
  rw [e, ← hL T.centeredTrace, z, map_zero]
  rfl

theorem hierarchy_excited (recn : T.Reconstructed) (tr : T.TraceTest) :
    ∃ u : T.H.carrier, (T.theory.energyMomentum.diagonal u).map time (Ioi 0) ≠ 0 :=
  YMMassGap.OpenAIContinuumAdapter.openai_nontrivial_of_centered_trace
    T.theory recn.axioms.w0 recn.axioms.w1 recn.faithful _
    (trace_label recn tr) tr.centered

/-- A single finite word and its separated limiting points. Its
positions need converge only in the inner limit at each large period. -/
structure Term (C : WilsonFamily g) (q : ℕ → ℕ) where
  n : ℕ
  z : Points n
  sep : z ∈ WilsonFamily.separated n
  v : Fin n → C.Token
  x : ∀ p N, Fin n → Site (C.period (q p) * C.denominator N)
  loc : ∀ᶠ p in atTop, Tendsto (fun N => nodePosition C N (q p) (x p N)) atTop (𝓝 z)
  coeff : ℂ

def iterated : Filter (ℕ × ℕ) := (atTop : Filter ℕ).curry atTop

variable {q : ℕ → ℕ} {B : Maxwell.Reference g} {lat : WilsonData B C}
  {F : PeriodPointTable C}

namespace Term

def finite (b : Term C q) (i : ℕ × ℕ) :=
  b.coeff * C.finiteMoment i.2 (q i.1) b.v (b.x i.1 i.2)

def value (b : Term C q) (T : Hierarchy C) (a : Option T.Character) :=
  b.coeff * T.correlation a (T.project ∘ b.v) b.z

theorem inside (b : Term C q) (hq : StrictMono q) :
    ∀ᶠ p in atTop, b.z ∈ periodPatch C (q p) b.n := by
  have h : Tendsto (fun p => ((C.period (q p)).val:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (C.periodStrict.comp hq).tendsto_atTop
  have hh : ∀ᶠ p in atTop, ∀ i j, 2 * |b.z i j| < ((C.period (q p)).val:ℝ) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => h.eventually (eventually_gt_atTop _)
  filter_upwards [hh] with p hp
  exact ⟨b.sep,fun i j => by
    dsimp only
    constructor <;> linarith only [hp i j, neg_le_abs (b.z i j), le_abs_self (b.z i j)]⟩

theorem limit (b : Term C q) (hq : StrictMono q) (fixed : FixedPointReturns C F)
    (lim : ContinuumLimit lat F q T) :
    Tendsto b.finite iterated (𝓝 (b.value T none)) := by
  apply tendsto_const_nhds.mul
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hp := half_pos he
  have a := lim.pointwise b.n b.v {b.z} isCompact_singleton
    (singleton_subset_iff.mpr b.sep) _ hp
  rw [iterated, eventually_curry_iff]
  filter_upwards [a,b.loc,b.inside hq] with p h₁ h₂ h₃
  obtain ⟨δ,hd,k⟩ := fixed.fixedPeriod (q p) b.n b.v {b.z} isCompact_singleton
    (singleton_subset_iff.mpr h₃) _ hp
  filter_upwards [k,Metric.tendsto_nhds.mp h₂ δ hd] with N hk hn
  exact (dist_triangle _ (periodValue F (q p) b.v b.z) _).trans_lt
    (lt_of_lt_of_eq (add_lt_add (hk b.z rfl _ hn) (h₁ b.z rfl)) (add_halves ε))

theorem cont (b : Term C q) (h : T.Reconstructed) :
    Continuous (fun a => b.value T (some a)) :=
  continuous_const.mul (h.characterContinuity _ _ b.sep)

theorem mixture (b : Term C q) (h : T.Reconstructed) :
    (∫ a, b.value T (some a) ∂T.phaseMeasure) = b.value T none := by
  unfold value
  rw [integral_const_mul, h.mixture _ _ b.sep]

end Term

/-- Finite real linear readings of complex lattice moments. -/
structure Formula (C : WilsonFamily g) (q : ℕ → ℕ) where
  count : ℕ
  terms : Fin count → Term C q

namespace Formula

def finite (b : Formula C q) (i : ℕ × ℕ) := (∑ j, (b.terms j).finite i).re

def value (b : Formula C q) (T : Hierarchy C) (a : Option T.Character) :=
  (∑ j, (b.terms j).value T a).re

theorem limit (b : Formula C q) (hq : StrictMono q) (fixed : FixedPointReturns C F)
    (lim : ContinuumLimit lat F q T) :
    Tendsto b.finite iterated (𝓝 (b.value T none)) :=
  Complex.continuous_re.continuousAt.tendsto.comp
    (tendsto_finsetSum _ (fun j _ => (b.terms j).limit hq fixed lim))

theorem cont (b : Formula C q) (h : T.Reconstructed) :
    Continuous (fun a => b.value T (some a)) :=
  (continuous_finsetSum _ (fun j _ => (b.terms j).cont h)).re

theorem mixture (b : Formula C q) (h : T.Reconstructed) :
    (∫ a, b.value T (some a) ∂T.phaseMeasure) = b.value T none := by
  have := h.normalized
  have hg (j) : Integrable (fun a => (b.terms j).value T (some a)) T.phaseMeasure :=
    ((b.terms j).cont h).integrable_of_hasCompactSupport (.of_compactSpace _)
  have he := Complex.reCLM.integral_comp_comm (μ:=T.phaseMeasure)
    (integrable_finsetSum Finset.univ (fun j _ => hg j))
  rw [integral_finsetSum Finset.univ (fun j _ => hg j)] at he
  simp_rw [Term.mixture _ h] at he
  exact he

end Formula

end YMMassGap.Shift.OpenAI
