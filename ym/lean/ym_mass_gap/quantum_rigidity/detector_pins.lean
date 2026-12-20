import ym_mass_gap.quantum_rigidity.detector_coupling
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Weighted reflected measurements

In a disintegration over the two pins, let ν y be the conditional law
of one open half. The reflected other half has the same law, independently
given y. We work directly in these joint coordinates. This proves the
weighted quadratic hypotheses of weighted_drops for complex insertions.
Identifying a particular Wilson law with these coordinates is separate.
-/
noncomputable section
set_option autoImplicit false
namespace YMMassGap.DetectorCoupling
open MeasureTheory Filter
open scoped ComplexConjugate RealInnerProductSpace Topology

variable {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    (μ : Measure Y) (ν : Y → Measure X) [∀ y, IsFiniteMeasure (ν y)]

def predict (M : Y → X → ℂ) (y : Y) := ∫ x, M y x ∂ν y

def reflected (W : Y → ℝ) (M N : Y → X → ℂ) :=
  ∫ y, W y * (∫ z : X × X, conj (M y z.1) * N y z.2 ∂(ν y).prod (ν y)).re ∂μ

def moment (W : Y → ℝ) (F G : Y → ℂ) :=
  ∫ y, W y * ⟪F y, G y⟫ ∂μ

theorem reflected_eq (W : Y → ℝ) (M N : Y → X → ℂ) :
    reflected μ ν W M N = moment μ W (predict ν M) (predict ν N) := by
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [integral_prod_mul (fun x => conj (M y x)) (N y), integral_conj]
  rw [real_inner_eq_re_inner ℂ, RCLike.inner_apply']
  rfl

theorem reflected_diag (W : Y → ℝ) (M : Y → X → ℂ) :
    reflected μ ν W M M = ∫ y, W y * ‖predict ν M y‖^2 ∂μ := by
  rw [reflected_eq]
  simp only [moment, real_inner_self_eq_norm_sq]

def FinitePairs (W : Y → ℝ) (F G : Y → ℂ) : Prop :=
  Integrable (fun y => W y * ⟪F y,F y⟫) μ ∧
  Integrable (fun y => W y * ⟪F y,G y⟫) μ ∧
  Integrable (fun y => W y * ⟪G y,G y⟫) μ

def residual (W : Y → ℝ) (F G : Y → ℂ) (t : ℝ) (y : Y) :=
  W y * ‖G y - t • F y‖^2

theorem expansion {W : Y → ℝ} {F G : Y → ℂ} (h : FinitePairs μ W F G) (t : ℝ) :
    Integrable (residual W F G t) μ ∧
    (∫ y, residual W F G t y ∂μ) =
      moment μ W G G - 2*t*moment μ W F G + t^2*moment μ W F F := by
  have e : residual W F G t = fun y =>
      W y * ⟪G y,G y⟫ - 2*t*(W y * ⟪F y,G y⟫) + t^2*(W y * ⟪F y,F y⟫) := by
    funext y
    rw [residual, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_right, real_inner_comm (G y) (F y), real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq]
    ring
  obtain ⟨a,b,c⟩ := h
  have d : Integrable (fun y => W y * ⟪G y,G y⟫ - 2*t*(W y * ⟪F y,G y⟫)) μ := c.sub (b.const_mul (2*t))
  rw [e]
  refine ⟨d.add (a.const_mul (t^2)), ?_⟩
  dsimp only
  rw [integral_add d (a.const_mul (t^2)), integral_sub c (b.const_mul (2*t)),
    integral_const_mul, integral_const_mul]
  rfl

theorem reflected_order {W : Y → ℝ} {M N : Y → X → ℂ}
    (cap : ∀ᵐ y ∂μ, W y ∈ Set.Icc (0:ℝ) 1)
    (hw : FinitePairs μ W (predict ν M) (predict ν N))
    (hu : FinitePairs μ 1 (predict ν M) (predict ν N)) (t : ℝ) :
    0 ≤ reflected μ ν W N N - 2*t*reflected μ ν W M N + t^2*reflected μ ν W M M ∧
    reflected μ ν W N N - 2*t*reflected μ ν W M N + t^2*reflected μ ν W M M ≤
      reflected μ ν 1 N N - 2*t*reflected μ ν 1 M N + t^2*reflected μ ν 1 M M := by
  simp only [reflected_eq, ← (expansion μ hw t).2, ← (expansion μ hu t).2]
  constructor
  · apply integral_nonneg_of_ae
    filter_upwards [cap] with y hy
    exact mul_nonneg hy.1 (sq_nonneg _)
  · apply integral_mono_ae (expansion μ hw t).1 (expansion μ hu t).1
    filter_upwards [cap] with y hy
    exact mul_le_mul_of_nonneg_right hy.2 (sq_nonneg _)

/-- Each row can use a different volume, mesh, pin space and interior.
For a fixed n only eventually fitting stencils must satisfy the moment
identities. No identification of the finite mixed reading with a rounded
diagonal is made here. -/
theorem reflected_drops {ι : Type*} {l : Filter ι} [l.NeBot]
    {D p : ℕ → ℝ} {γ : ℝ} (pos : ∀ n, 0 < D n) (dec : Antitone D)
    (B C : ℕ → ι → ℝ)
    (diag : ∀ n, Tendsto (B n) l (𝓝 (D n)))
    (cross : ∀ n, Tendsto (C n) l (𝓝 (D (n+1))))
    {Pins Half : ι → Type*} [∀ i, MeasurableSpace (Pins i)] [∀ i, MeasurableSpace (Half i)]
    (law : ∀ i, Measure (Pins i)) (half : ∀ i, Pins i → Measure (Half i))
    [∀ i y, IsFiniteMeasure (half i y)]
    (M : ℕ → ∀ i, Pins i → Half i → ℂ)
    (fit : ∀ n, ∀ᶠ i in l,
      FinitePairs (law i) 1 (predict (half i) (M n i)) (predict (half i) (M (n+2) i)) ∧
      B n i = reflected (law i) (half i) 1 (M n i) (M n i) ∧
      C n i = reflected (law i) (half i) 1 (M n i) (M (n+2) i))
    (pins : ∀ n, ∃ᶠ i in l, ∃ W : Pins i → ℝ,
      (∀ᵐ y ∂law i, W y ∈ Set.Icc (0:ℝ) 1) ∧
      FinitePairs (law i) W (predict (half i) (M n i)) (predict (half i) (M (n+2) i)) ∧
      p n * B n i ≤ reflected (law i) (half i) W (M n i) (M n i) ∧
      reflected (law i) (half i) W (M n i) (M (n+2) i) ≤
        Real.exp (-γ) * reflected (law i) (half i) W (M n i) (M n i))
    (many : Abundant p) :
    ∃ᶠ k in atTop, Real.exp γ * D (k+1) ≤ D k := by
  refine weighted_drops pos dec B C diag cross ?_ ?_ many
  · intro n
    filter_upwards [fit n, fit (n+2)] with i hi hj
    rw [hi.2.1, hi.2.2, hj.2.1]
    have cap : ∀ᵐ y ∂law i, (1 : Pins i → ℝ) y ∈ Set.Icc (0:ℝ) 1 :=
      Eventually.of_forall fun _ => ⟨zero_le_one, le_rfl⟩
    exact (reflected_order (law i) (half i) cap hi.1 hi.1 _).1
  · intro n
    apply ((pins n).and_eventually ((fit n).and (fit (n+2)))).mono
    rintro i ⟨⟨W,cap,hw,mass,win⟩,hi,hj⟩
    refine ⟨_,_,reflected (law i) (half i) W (M (n+2) i) (M (n+2) i),mass,win,?_⟩
    intro t
    rw [hi.2.1, hi.2.2, hj.2.1]
    exact reflected_order (law i) (half i) cap hw hi.1 t

/-- A fixed positive multiple of the harmonic sequence has unbounded
sums on every tail, however small the coefficient. -/
theorem harmonic {c : ℝ} (hc : 0 < c) : Abundant (fun n => c / ((n:ℝ)+1)) := by
  intro k B
  let f := fun i : ℕ => (1 / (i + 1) : ℝ)
  have lim : Tendsto (fun n => ∑ i ∈ Finset.range n, f i) atTop atTop :=
    Real.tendsto_sum_range_one_div_nat_succ_atTop
  obtain ⟨N,h⟩ := ((tendsto_atTop.1 lim (B/c + (∑ i ∈ Finset.range k, f i) + 1)).and
    (eventually_ge_atTop k)).exists
  obtain ⟨hN,hk⟩ := h
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
  refine ⟨j,?_⟩
  rw [Finset.sum_range_add] at hN
  have b : B/c < ∑ i ∈ Finset.range j, f (k+i) := by linarith only [hN]
  rw [div_lt_iff₀ hc, Finset.sum_mul] at b
  simpa only [f, one_div, div_eq_mul_inv, one_mul, mul_comm c] using b

end YMMassGap.DetectorCoupling
