module
public import reverse_burnett.continuum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
@[expose] public section
noncomputable section

/-!
# Arbitrary-Dimension Lorentzian Null Geometry and 3+1D Non-U(1) TT Polarization Algebra

This module develops the non-`U(1)`-symmetric Lorentzian null geometry and 3+1D transverse-traceless
(TT) gravitational wave algebra for the reverse Burnett conjecture:

1. **Arbitrary-dimension `(n + 1)`-D Minkowski null covectors**:
   - `minkInner_futureNull_eq_chordal`: for any two future-directed null covectors
     `ξ, ζ ∈ ℝ^{1+n}`, `η(ξ, ζ) = -(1/2) |ξ⃗| |ζ⃗| ‖ξ̂ - ζ̂‖₂²`.
   - `minkInner_futureNull_neg_of_ne_dir` & `minkInner_futureNull_sep_bound`: strict negativity
     and explicit angular/chordal lower bound whenever `ξ̂ ≠ ζ̂`.
   - `non_u1_null_beam_separation` & `non_u1_finite_null_pairs`: direct instantiation of both
     `compact_continuum_lacunary_selection` (over arbitrary compact domains `S` with ratio `R`
     independent of beam count `N`) and `finite_interactions` in arbitrary dimension `(n + 1)`
     without `U(1)` symmetry.

2. **3+1D Transverse-Traceless (TT) polarization basis beyond `U(1)` symmetry**:
   - Explicit orthonormal screen frame `(screenE1 k, screenE2 k)` orthogonal to any `k ∈ ℝ³ \ {0}`.
   - Explicit 2D orthonormal TT polarization tensors `polPlus ξ`, `polCross ξ`, and rotated
     polarizations `polAngle ξ φ` satisfying symmetry, temporal gauge, Minkowski tracelessness,
     transversality `η^{νρ} e_{μν} ξ_ρ = 0`, unit tensor norm, and 2D linear independence.

3. **Exact 3+1D Burnett effective stress-energy realization & quantitative `O(λ)` weak limit**:
   - For any finite non-`U(1)`-symmetric family of future-directed null covectors `ξ_a ∈ ℝ^{1+3}`,
     densities `f_a ≥ 0`, and polarization angles `φ_a`, the high-frequency TT gravitational wave
     `h_λ(x) = λ ∑_a √(8 f_a) e_a cos(ξ_a · x / λ)` produces via actual Mathlib Fréchet
     derivatives the exact Burnett decomposition (`burnett_stress_energy_decomp`) whose
     non-oscillatory part is identically `∑_a f_a (ξ_a ⊗ ξ_a)`.
   - `burnett_weak_limit`: for any `ψ ∈ C_c^∞(ℝ⁴)` and pairwise distinct future-directed null
     covectors `ξ_a`, the oscillatory channels decay at explicit quantitative rate `O(λ)`,
     proving weak convergence `Q^{Burnett}_λ → ∑_a f_a (ξ_a ⊗ ξ_a)` as `λ → 0⁺`.
-/

namespace Wave3.Burnett

open Function Filter Topology Set MeasureTheory

/-! ### 1. Arbitrary-dimension `(n + 1)`-D Minkowski null covector geometry -/

/-- Covectors in `(1 + n)`-dimensional Minkowski spacetime `ℝ^{1+n}` (index `0` is time). -/
abbrev LorentzVec (n : ℕ) := Fin (n + 1) → ℝ

/-- Minkowski signature `η = diag(-1, +1, ..., +1)` in `1 + n` dimensions. -/
def minkSign (n : ℕ) (μ : Fin (n + 1)) : ℝ := if μ = 0 then -1 else 1

@[simp] lemma minkSign_zero (n : ℕ) : minkSign n 0 = -1 := by simp [minkSign]
@[simp] lemma minkSign_succ (n : ℕ) (i : Fin n) : minkSign n i.succ = 1 := by
  simp [minkSign, Fin.succ_ne_zero]

lemma minkSign_sq (n : ℕ) (μ : Fin (n + 1)) : minkSign n μ * minkSign n μ = 1 := by
  unfold minkSign; split_ifs <;> norm_num

/-- Minkowski inner product `η(ξ, ζ) = -ξ₀ ζ₀ + ∑ᵢ ξᵢ ζᵢ`. -/
def minkInner {n : ℕ} (ξ ζ : LorentzVec n) : ℝ :=
  ∑ μ : Fin (n + 1), minkSign n μ * ξ μ * ζ μ

/-- Spatial part `ξ⃗ ∈ ℝⁿ` of a `(1 + n)`-covector. -/
def spatial {n : ℕ} (ξ : LorentzVec n) : Fin n → ℝ := fun i => ξ i.succ

/-- Euclidean dot product on `ℝⁿ`. -/
def euclDot {n : ℕ} (u v : Fin n → ℝ) : ℝ := ∑ i : Fin n, u i * v i

/-- Squared Euclidean spatial norm `|ξ⃗|²`. -/
def spatialNormSq {n : ℕ} (ξ : LorentzVec n) : ℝ := euclDot (spatial ξ) (spatial ξ)

/-- Euclidean spatial norm `|ξ⃗| = √(|ξ⃗|²)`. -/
def spatialNorm {n : ℕ} (ξ : LorentzVec n) : ℝ := Real.sqrt (spatialNormSq ξ)

/-- Future-directed null covector: `ξ₀ > 0` and `η(ξ, ξ) = 0`. -/
def IsFutureNull {n : ℕ} (ξ : LorentzVec n) : Prop :=
  0 < ξ 0 ∧ minkInner ξ ξ = 0

/-- Construct the future-directed null covector `(|k|, k)` from `k ∈ ℝⁿ`. -/
def futureNull {n : ℕ} (k : Fin n → ℝ) : LorentzVec n :=
  Fin.cons (Real.sqrt (euclDot k k)) k

/-- Unit spatial direction `ξ̂ = ξ⃗ / |ξ⃗| ∈ S^{n-1}`. -/
def unitDir {n : ℕ} (ξ : LorentzVec n) : Fin n → ℝ :=
  fun i => ξ i.succ / spatialNorm ξ

/-- Minkowski inner product packaged as an ℝ-bilinear map for `Interaction.square`. -/
def minkBilin (n : ℕ) : LorentzVec n →ₗ[ℝ] LorentzVec n →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ minkInner
    (fun x y z => by
      simp only [minkInner, Pi.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun μ _ => by ring)
    (fun c x y => by
      simp only [minkInner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun μ _ => by ring)
    (fun x y z => by
      simp only [minkInner, Pi.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun μ _ => by ring)
    (fun c x y => by
      simp only [minkInner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun μ _ => by ring)

@[simp] lemma minkBilin_apply {n : ℕ} (ξ ζ : LorentzVec n) :
    minkBilin n ξ ζ = minkInner ξ ζ := rfl

lemma minkInner_comm {n : ℕ} (ξ ζ : LorentzVec n) : minkInner ξ ζ = minkInner ζ ξ := by
  unfold minkInner
  exact Finset.sum_congr rfl fun μ _ => by ring

lemma minkInner_eq_sub {n : ℕ} (ξ ζ : LorentzVec n) :
    minkInner ξ ζ = -(ξ 0 * ζ 0) + euclDot (spatial ξ) (spatial ζ) := by
  unfold minkInner euclDot spatial
  rw [Fin.sum_univ_succ]
  simp only [minkSign_zero, minkSign_succ, neg_mul, one_mul]

lemma euclDot_self_nonneg {n : ℕ} (u : Fin n → ℝ) : 0 ≤ euclDot u u :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)

lemma euclDot_self_pos_of_ne_zero {n : ℕ} {u : Fin n → ℝ} (hu : u ≠ 0) : 0 < euclDot u u := by
  have hex : ∃ i : Fin n, u i ≠ 0 := by
    by_contra h
    push Not at h
    exact hu (funext h)
  obtain ⟨i, hi⟩ := hex
  have h1 : 0 < u i * u i := mul_self_pos.mpr hi
  have h2 : u i * u i ≤ euclDot u u :=
    Finset.single_le_sum (fun j _ => mul_self_nonneg (u j)) (Finset.mem_univ i)
  linarith

lemma futureNull_isFutureNull {n : ℕ} {k : Fin n → ℝ} (hk : k ≠ 0) :
    IsFutureNull (futureNull k) := by
  have hpos : 0 < euclDot k k := euclDot_self_pos_of_ne_zero hk
  refine ⟨?_, ?_⟩
  · simpa [futureNull] using Real.sqrt_pos.mpr hpos
  · rw [minkInner_eq_sub]
    have hsp : spatial (futureNull k) = k := by funext i; simp [spatial, futureNull]
    rw [hsp]
    simp only [futureNull, Fin.cons_zero, Real.mul_self_sqrt hpos.le]
    ring

lemma isFutureNull_zero_eq_spatialNorm {n : ℕ} {ξ : LorentzVec n} (hξ : IsFutureNull ξ) :
    ξ 0 = spatialNorm ξ ∧ 0 < spatialNorm ξ := by
  have hnull := hξ.2
  rw [minkInner_eq_sub] at hnull
  have hsq : spatialNormSq ξ = ξ 0 * ξ 0 := by
    unfold spatialNormSq; linarith
  have heq : spatialNorm ξ = ξ 0 := by
    unfold spatialNorm
    rw [hsq, Real.sqrt_mul_self hξ.1.le]
  exact ⟨heq.symm, heq.symm ▸ hξ.1⟩

lemma unitDir_norm_sq {n : ℕ} {ξ : LorentzVec n} (hξ : IsFutureNull ξ) :
    euclDot (unitDir ξ) (unitDir ξ) = 1 := by
  have hpos := (isFutureNull_zero_eq_spatialNorm hξ).2
  have hsq : spatialNormSq ξ = spatialNorm ξ * spatialNorm ξ := by
    unfold spatialNorm
    exact (Real.mul_self_sqrt (euclDot_self_nonneg _)).symm
  unfold euclDot unitDir
  have hrew : ∀ i : Fin n, ξ i.succ / spatialNorm ξ * (ξ i.succ / spatialNorm ξ) =
      (ξ i.succ * ξ i.succ) / (spatialNorm ξ * spatialNorm ξ) := fun i => by ring
  simp_rw [hrew, ← Finset.sum_div]
  change spatialNormSq ξ / (spatialNorm ξ * spatialNorm ξ) = 1
  rw [hsq]
  exact div_self (mul_pos hpos hpos).ne'

/-- Exact chordal-distance identity for any two future-directed null covectors in `ℝ^{1+n}`:
`η(ξ, ζ) = -(1/2) |ξ⃗| |ζ⃗| ‖ξ̂ - ζ̂‖₂²`. -/
theorem minkInner_futureNull_eq_chordal {n : ℕ} {ξ ζ : LorentzVec n}
    (hξ : IsFutureNull ξ) (hζ : IsFutureNull ζ) :
    minkInner ξ ζ =
      -(1 / 2 : ℝ) * spatialNorm ξ * spatialNorm ζ *
        ∑ i : Fin n, (unitDir ξ i - unitDir ζ i) ^ 2 := by
  obtain ⟨hξ0, hξp⟩ := isFutureNull_zero_eq_spatialNorm hξ
  obtain ⟨hζ0, hζp⟩ := isFutureNull_zero_eq_spatialNorm hζ
  have hu1 := unitDir_norm_sq hξ
  have hu2 := unitDir_norm_sq hζ
  have hchord : ∑ i : Fin n, (unitDir ξ i - unitDir ζ i) ^ 2 =
      2 * (1 - euclDot (unitDir ξ) (unitDir ζ)) := by
    have hexp : ∑ i : Fin n, (unitDir ξ i - unitDir ζ i) ^ 2 =
        euclDot (unitDir ξ) (unitDir ξ) + euclDot (unitDir ζ) (unitDir ζ) -
          2 * euclDot (unitDir ξ) (unitDir ζ) := by
      unfold euclDot
      rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hexp, hu1, hu2]
    ring
  rw [hchord, minkInner_eq_sub, hξ0, hζ0]
  have hdot : euclDot (spatial ξ) (spatial ζ) =
      spatialNorm ξ * spatialNorm ζ * euclDot (unitDir ξ) (unitDir ζ) := by
    unfold euclDot spatial unitDir
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp [hξp.ne', hζp.ne']
  rw [hdot]
  ring

/-- Strict negativity of the Minkowski inner product for any pair of non-collinear future-directed
null covectors in arbitrary dimension `(1 + n)`. -/
theorem minkInner_futureNull_neg_of_ne_dir {n : ℕ} {ξ ζ : LorentzVec n}
    (hξ : IsFutureNull ξ) (hζ : IsFutureNull ζ) (hne : unitDir ξ ≠ unitDir ζ) :
    minkInner ξ ζ < 0 := by
  rw [minkInner_futureNull_eq_chordal hξ hζ]
  have hξp := (isFutureNull_zero_eq_spatialNorm hξ).2
  have hζp := (isFutureNull_zero_eq_spatialNorm hζ).2
  have hdiff : (fun i => unitDir ξ i - unitDir ζ i) ≠ 0 := by
    intro h
    apply hne
    funext i
    have hi : unitDir ξ i - unitDir ζ i = 0 := congrFun h i
    linarith
  have hpos : 0 < ∑ i : Fin n, (unitDir ξ i - unitDir ζ i) ^ 2 := by
    have := euclDot_self_pos_of_ne_zero hdiff
    unfold euclDot at this
    simpa [sq] using this
  nlinarith [mul_pos hξp hζp]

/-- Quantitative angular/chordal separation lower bound for the Minkowski cross-term of two
future-directed null covectors in `ℝ^{1+n}`. -/
theorem minkInner_futureNull_sep_bound {n : ℕ} {ξ ζ : LorentzVec n} {θ : ℝ}
    (hξ : IsFutureNull ξ) (hζ : IsFutureNull ζ)
    (hθ : θ ^ 2 ≤ ∑ i : Fin n, (unitDir ξ i - unitDir ζ i) ^ 2) :
    minkInner ξ ζ ≤ -(1 / 2 : ℝ) * spatialNorm ξ * spatialNorm ζ * θ ^ 2 ∧
    spatialNorm ξ * spatialNorm ζ * θ ^ 2 ≤ |minkBilin n ξ ζ + minkBilin n ζ ξ| := by
  have hξp := (isFutureNull_zero_eq_spatialNorm hξ).2
  have hζp := (isFutureNull_zero_eq_spatialNorm hζ).2
  have heq := minkInner_futureNull_eq_chordal hξ hζ
  have hle : minkInner ξ ζ ≤ -(1 / 2 : ℝ) * spatialNorm ξ * spatialNorm ζ * θ ^ 2 := by
    rw [heq]
    nlinarith [mul_pos hξp hζp]
  refine ⟨hle, ?_⟩
  have hsym : minkBilin n ξ ζ + minkBilin n ζ ξ = 2 * minkInner ξ ζ := by
    simp [minkInner_comm]; ring
  rw [hsym]
  have hneg : 2 * minkInner ξ ζ ≤ -(spatialNorm ξ * spatialNorm ζ * θ ^ 2) := by linarith
  have hnn : 0 ≤ spatialNorm ξ * spatialNorm ζ * θ ^ 2 := by positivity
  exact le_trans (by linarith) (neg_le_abs (2 * minkInner ξ ζ))

/-- **Non-`U(1)`-Symmetric Continuum Null-Beam Separation Theorem (Arbitrary Dimension `1 + n`):**
On any compact spacetime domain `S` and in any spatial dimension `n`, any finite family of
continuous pairwise non-collinear future-directed null covector fields `ξ : Fin N → K → ℝ^{1+n}`
admits a single explicit geometric lacunary weight assignment `w_a = w₀ * R ^ a` (with ratio `R`
independent of beam count `N` given uniform `δ, M`) that simultaneously separates ALL time-frequency
linear combinations AND ALL multi-beam Lorentzian null-squares across the ENTIRE continuum `S`. -/
theorem non_u1_null_beam_separation {K : Type*} [TopologicalSpace K]
    {n N : ℕ} {S : Set K} (hS : IsCompact S) {C μ : ℝ} (hC : 1 ≤ C)
    (ξ : Fin N → K → LorentzVec n)
    (hcont : ∀ a μ, ContinuousOn (fun x => ξ a x μ) S)
    (hnull : ∀ a, ∀ x ∈ S, IsFutureNull (ξ a x))
    (hdir : ∀ a b, a ≠ b → ∀ x ∈ S, unitDir (ξ a x) ≠ unitDir (ξ b x)) :
    ∃ (δ M R w₀ : ℝ), 0 < δ ∧ 0 ≤ M ∧ 2 ≤ R ∧ 1 ≤ w₀ ∧
      let w := geomWeights N w₀ R
      (∀ x ∈ S, ∀ (c : Fin N → ℝ) (m : Fin N),
        (∀ a, m < a → c a = 0) → 1 ≤ |c m| → (∀ a, |c a| ≤ C) →
        μ ≤ (δ / 2) * w m ∧ (δ / 2) * w m ≤ |∑ a : Fin N, c a * w a * ξ a x 0|) ∧
      (∀ x ∈ S, ∀ (c : Fin N → ℝ) (p m : Fin N),
        p < m → (∀ a, m < a → c a = 0) → (∀ a, p < a → a < m → c a = 0) →
        1 ≤ |c m| → 1 ≤ |c p| → (∀ a, |c a| ≤ C) →
        μ ≤ (δ / 2) * (w m * w p) ∧
          (δ / 2) * (w m * w p) ≤
            |minkInner (∑ a : Fin N, (c a * w a) • ξ a x)
                       (∑ a : Fin N, (c a * w a) • ξ a x)|) := by
  let L : Unit → K → Fin N → ℝ := fun _ x a => ξ a x 0
  let B : Unit → K → Fin N → Fin N → ℝ := fun _ x a b => minkInner (ξ a x) (ξ b x)
  have hL_cont : ∀ j a, ContinuousOn (fun x => L j x a) S := fun _ a => hcont a 0
  have hB_cont : ∀ j a b, ContinuousOn (fun x => B j x a b) S := fun _ a b => by
    unfold B minkInner
    exact continuousOn_finsetSum _ fun μ _ =>
      (continuousOn_const.mul (hcont a μ)).mul (hcont b μ)
  have hL_ne : ∀ j, ∀ x ∈ S, ∀ a, L j x a ≠ 0 := fun _ x hx a => (hnull a x hx).1.ne'
  have hB_null : ∀ j, ∀ x ∈ S, ∀ a, B j x a a = 0 := fun _ x hx a => (hnull a x hx).2
  have hB_cross : ∀ j, ∀ x ∈ S, ∀ a b, a ≠ b → B j x a b + B j x b a ≠ 0 := by
    intro _ x hx a b hab
    have hlt := minkInner_futureNull_neg_of_ne_dir (hnull a x hx) (hnull b x hx) (hdir a b hab x hx)
    have hsym : B () x a b + B () x b a = 2 * minkInner (ξ a x) (ξ b x) := by
      simp [B, minkInner_comm]; ring
    rw [hsym]
    linarith
  obtain ⟨δ, M, R, w₀, hδ, hM, hR, hw₀, hlin, hquad⟩ :=
    compact_continuum_lacunary_selection (J_L := Unit) (J_Q := Unit) hS hC L B
      hL_cont hB_cont hL_ne hB_null hB_cross
  refine ⟨δ, M, R, w₀, hδ, hM, hR, hw₀, ?_, ?_⟩
  · intro x hx c m htop hcm hc
    exact hlin x hx () c m htop hcm hc
  · intro x hx c p m hpm htop hmid hcm hcp hc
    have hq := hquad x hx () c p m hpm htop hmid hcm hcp hc
    have hbil : minkInner (∑ a : Fin N, (c a * geomWeights N w₀ R a) • ξ a x)
                          (∑ a : Fin N, (c a * geomWeights N w₀ R a) • ξ a x) =
        ∑ a : Fin N, ∑ b : Fin N,
          c a * c b * geomWeights N w₀ R a * geomWeights N w₀ R b * B () x a b := by
      change minkBilin n (∑ a : Fin N, (c a * geomWeights N w₀ R a) • ξ a x)
                         (∑ b : Fin N, (c b * geomWeights N w₀ R b) • ξ b x) = _
      rw [map_sum]
      simp only [LinearMap.sum_apply, map_smul, LinearMap.smul_apply, map_sum, smul_eq_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [minkBilin_apply, B]; ring
    rwa [← hbil] at hq

/-- Direct bridge from arbitrary `(1 + n)`-D non-collinear null covectors into `finite_interactions`:
every signed combination with two active beams satisfies `Interaction.square`. -/
theorem non_u1_interaction_square {n N : ℕ} {ξ : Fin N → LorentzVec n} {δ : ℝ}
    (c : Fin N → ℝ) (i j : Fin N)
    (hnull : IsFutureNull (ξ i))
    (hcross : δ ≤ |2 * c i * c j * minkInner (ξ i) (ξ j)|) :
    Interaction (E := LorentzVec n) δ
      (fun w : Weights (Fin N) =>
        minkInner (∑ a : Fin N, (c a * w a) • ξ a) (∑ a : Fin N, (c a * w a) • ξ a)) := by
  let A : Weights (Fin N) →ₗ[ℝ] LorentzVec n :=
    { toFun := fun w => ∑ a : Fin N, (c a * w a) • ξ a
      map_add' := fun w₁ w₂ => by
        simp only [Pi.add_apply, mul_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r w => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [smul_smul]; ring_nf }
  have hA_axis : ∀ a : Fin N, A (axis a) = c a • ξ a := fun a => by
    simp only [A, LinearMap.coe_mk, AddHom.coe_mk, axis]
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hba; simp [Pi.single_eq_of_ne hba]
    · intro ha; exact (ha (Finset.mem_univ a)).elim
  refine Interaction.square A (minkBilin n) i j ?_ ?_ (fun _ => rfl)
  · rw [hA_axis i]
    simp [map_smul, hnull.2]
  · rw [hA_axis i, hA_axis j]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, minkBilin_apply]
    have heq : c j * (c i * minkInner (ξ i) (ξ j)) + c i * (c j * minkInner (ξ j) (ξ i)) =
        2 * c i * c j * minkInner (ξ i) (ξ j) := by
      rw [minkInner_comm (ξ j) (ξ i)]; ring
    rwa [heq]

/-! ### 2. 3+1D Transverse-Traceless (TT) Polarization Basis Beyond `U(1)` Symmetry -/

/-- `(0, 2)`-tensors on 3+1D Minkowski space. -/
abbrev Tensor4 := Fin 4 → Fin 4 → ℝ

/-- Minkowski tensor inner product `⟨A, B⟩_η = ∑_{μ,ν} η^{μμ} η^{νν} A_{μν} B_{μν}`. -/
def tensorInner (A B : Tensor4) : ℝ :=
  ∑ μ : Fin 4, ∑ ν : Fin 4, minkSign 3 μ * minkSign 3 ν * A μ ν * B μ ν

/-- Minkowski trace `tr_η(A) = ∑_μ η^{μμ} A_{μμ}`. -/
def tensorTrace (A : Tensor4) : ℝ :=
  ∑ μ : Fin 4, minkSign 3 μ * A μ μ

/-- Transversality to a null covector `ξ`: `∑_ν η^{νν} A_{μν} ξ_ν = 0` for all `μ`. -/
def IsTransverse (ξ : LorentzVec 3) (A : Tensor4) : Prop :=
  ∀ μ : Fin 4, ∑ ν : Fin 4, minkSign 3 ν * A μ ν * ξ ν = 0

/-- Transverse-Traceless (TT) polarization tensor in temporal gauge for null direction `ξ`. -/
def IsTT (ξ : LorentzVec 3) (A : Tensor4) : Prop :=
  (∀ μ ν, A μ ν = A ν μ) ∧ (∀ μ, A 0 μ = 0) ∧ tensorTrace A = 0 ∧ IsTransverse ξ A

/-- 3D cross product on `Fin 3 → ℝ`. -/
def cross3 (u v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

lemma euclDot_cross3_left (u v : Fin 3 → ℝ) : euclDot (cross3 u v) u = 0 := by
  simp [euclDot, cross3, Fin.sum_univ_three]; ring

lemma euclDot_cross3_right (u v : Fin 3 → ℝ) : euclDot (cross3 u v) v = 0 := by
  simp [euclDot, cross3, Fin.sum_univ_three]; ring

lemma euclDot_cross3_self (u v : Fin 3 → ℝ) :
    euclDot (cross3 u v) (cross3 u v) =
      euclDot u u * euclDot v v - (euclDot u v) ^ 2 := by
  simp [euclDot, cross3, Fin.sum_univ_three]; ring

/-- First unit screen vector `e₁(k) ∈ ℝ³` orthogonal to `k ∈ ℝ³ \ {0}` (explicit, no `U(1)` symmetry). -/
def screenE1 (k : Fin 3 → ℝ) : Fin 3 → ℝ :=
  if k 0 = 0 ∧ k 1 = 0 then ![1, 0, 0]
  else
    let r := Real.sqrt (k 0 ^ 2 + k 1 ^ 2)
    ![-k 1 / r, k 0 / r, 0]

/-- Second unit screen vector `e₂(k) ∈ ℝ³` completing an orthonormal frame `(e₁, e₂, k̂)` in `ℝ³`. -/
def screenE2 (k : Fin 3 → ℝ) : Fin 3 → ℝ :=
  if k 0 = 0 ∧ k 1 = 0 then ![0, 1, 0]
  else
    let nk := Real.sqrt (euclDot k k)
    cross3 (fun i => k i / nk) (screenE1 k)

lemma screenFrame_orthonormal {k : Fin 3 → ℝ} (hk : k ≠ 0) :
    euclDot (screenE1 k) (screenE1 k) = 1 ∧
    euclDot (screenE2 k) (screenE2 k) = 1 ∧
    euclDot (screenE1 k) (screenE2 k) = 0 ∧
    euclDot (screenE1 k) k = 0 ∧
    euclDot (screenE2 k) k = 0 := by
  by_cases h01 : k 0 = 0 ∧ k 1 = 0
  · simp only [screenE1, screenE2, h01, and_self, ↓reduceIte, euclDot, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    norm_num
  · have hr_pos : 0 < k 0 ^ 2 + k 1 ^ 2 := by
      by_contra hle
      push Not at hle
      have h0 : k 0 = 0 := by nlinarith [sq_nonneg (k 0), sq_nonneg (k 1)]
      have h1 : k 1 = 0 := by nlinarith [sq_nonneg (k 0), sq_nonneg (k 1)]
      exact h01 ⟨h0, h1⟩
    have hr_sqrt_pos : 0 < Real.sqrt (k 0 ^ 2 + k 1 ^ 2) := Real.sqrt_pos.mpr hr_pos
    have hnk_pos : 0 < euclDot k k := euclDot_self_pos_of_ne_zero hk
    have hnk_sqrt_pos : 0 < Real.sqrt (euclDot k k) := Real.sqrt_pos.mpr hnk_pos
    have he1_norm : euclDot (screenE1 k) (screenE1 k) = 1 := by
      simp only [screenE1, h01, ↓reduceIte, euclDot, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      have hsq : Real.sqrt (k 0 ^ 2 + k 1 ^ 2) * Real.sqrt (k 0 ^ 2 + k 1 ^ 2) =
          k 0 ^ 2 + k 1 ^ 2 := Real.mul_self_sqrt hr_pos.le
      field_simp [hr_sqrt_pos.ne']
      nlinarith [hsq]
    have he1_k : euclDot (screenE1 k) k = 0 := by
      simp only [screenE1, h01, ↓reduceIte, euclDot, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      ring
    let nk := Real.sqrt (euclDot k k)
    let khat : Fin 3 → ℝ := fun i => k i / nk
    have hkhat_norm : euclDot khat khat = 1 := by
      have hsq : nk * nk = euclDot k k := Real.mul_self_sqrt hnk_pos.le
      have hrew : ∀ i : Fin 3, khat i * khat i = (k i * k i) / (nk * nk) := fun i => by
        simp only [khat]; ring
      change ∑ i : Fin 3, khat i * khat i = 1
      simp_rw [hrew, ← Finset.sum_div]
      change euclDot k k / (nk * nk) = 1
      rw [hsq]
      exact div_self hnk_pos.ne'
    have hkhat_e1 : euclDot khat (screenE1 k) = 0 := by
      have hrew : euclDot khat (screenE1 k) = euclDot (screenE1 k) k / nk := by
        change ∑ i : Fin 3, (k i / nk) * screenE1 k i = (∑ i : Fin 3, screenE1 k i * k i) / nk
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hrew, he1_k, zero_div]
    have he2_eq : screenE2 k = cross3 khat (screenE1 k) := by
      simp only [screenE2, h01, ↓reduceIte, khat, nk]
    refine ⟨he1_norm, ?_, ?_, he1_k, ?_⟩
    · rw [he2_eq, euclDot_cross3_self, hkhat_norm, he1_norm, hkhat_e1]; norm_num
    · rw [he2_eq]
      have hcomm : euclDot (screenE1 k) (cross3 khat (screenE1 k)) =
          euclDot (cross3 khat (screenE1 k)) (screenE1 k) := by
        unfold euclDot; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [hcomm, euclDot_cross3_right]
    · rw [he2_eq]
      have hsc : euclDot (cross3 khat (screenE1 k)) k =
          nk * euclDot (cross3 khat (screenE1 k)) khat := by
        have hnk_ne : nk ≠ 0 := hnk_sqrt_pos.ne'
        change ∑ i : Fin 3, cross3 khat (screenE1 k) i * k i =
          nk * ∑ i : Fin 3, cross3 khat (screenE1 k) i * (k i / nk)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        field_simp [hnk_ne]
      rw [hsc, euclDot_cross3_left, mul_zero]

/-- Spatial lift of a 3-vector to a purely spatial 4-vector `(0, v)`. -/
def liftSpatial (v : Fin 3 → ℝ) : LorentzVec 3 := Fin.cons 0 v

/-- Plus (`+`) TT gravitational-wave polarization tensor for null covector `ξ ∈ ℝ^{1+3}`. -/
def polPlus (ξ : LorentzVec 3) : Tensor4 :=
  let u₁ := liftSpatial (screenE1 (spatial ξ))
  let u₂ := liftSpatial (screenE2 (spatial ξ))
  fun μ ν => (Real.sqrt 2)⁻¹ * (u₁ μ * u₁ ν - u₂ μ * u₂ ν)

/-- Cross (`×`) TT gravitational-wave polarization tensor for null covector `ξ ∈ ℝ^{1+3}`. -/
def polCross (ξ : LorentzVec 3) : Tensor4 :=
  let u₁ := liftSpatial (screenE1 (spatial ξ))
  let u₂ := liftSpatial (screenE2 (spatial ξ))
  fun μ ν => (Real.sqrt 2)⁻¹ * (u₁ μ * u₂ ν + u₂ μ * u₁ ν)

/-- Arbitrary linear polarization `e(ξ, φ) = cos φ E_+(ξ) + sin φ E_×(ξ)` of unit norm. -/
def polAngle (ξ : LorentzVec 3) (φ : ℝ) : Tensor4 :=
  fun μ ν => Real.cos φ * polPlus ξ μ ν + Real.sin φ * polCross ξ μ ν

lemma spatial_ne_zero_of_futureNull {ξ : LorentzVec 3} (hξ : IsFutureNull ξ) :
    spatial ξ ≠ 0 := by
  intro h
  have hpos := (isFutureNull_zero_eq_spatialNorm hξ).2
  have hsq : spatialNormSq ξ = 0 := by simp [spatialNormSq, h, euclDot]
  have hn : spatialNorm ξ = 0 := by simp [spatialNorm, hsq]
  linarith

lemma minkInner_liftSpatial (u v : Fin 3 → ℝ) :
    minkInner (liftSpatial u) (liftSpatial v) = euclDot u v := by
  rw [minkInner_eq_sub]
  have hsp : ∀ w, spatial (liftSpatial w) = w := fun w => by funext i; simp [spatial, liftSpatial]
  rw [hsp, hsp]
  simp [liftSpatial]

lemma minkInner_liftSpatial_vec (u : Fin 3 → ℝ) (ξ : LorentzVec 3) :
    minkInner (liftSpatial u) ξ = euclDot u (spatial ξ) := by
  rw [minkInner_eq_sub]
  have hsp : spatial (liftSpatial u) = u := by funext i; simp [spatial, liftSpatial]
  rw [hsp]
  simp [liftSpatial]

/-- Both `polPlus ξ` and `polCross ξ` are transverse-traceless (TT) for EVERY future-directed
null covector `ξ ∈ ℝ^{1+3}`. -/
theorem polPlus_isTT {ξ : LorentzVec 3} (hξ : IsFutureNull ξ) : IsTT ξ (polPlus ξ) := by
  have hfr := screenFrame_orthonormal (spatial_ne_zero_of_futureNull hξ)
  refine ⟨fun μ ν => by unfold polPlus; ring, fun μ => by simp [polPlus, liftSpatial], ?_, ?_⟩
  · unfold tensorTrace polPlus
    have hsum : ∑ μ : Fin 4, minkSign 3 μ *
        ((Real.sqrt 2)⁻¹ * (liftSpatial (screenE1 (spatial ξ)) μ * liftSpatial (screenE1 (spatial ξ)) μ -
          liftSpatial (screenE2 (spatial ξ)) μ * liftSpatial (screenE2 (spatial ξ)) μ)) =
        (Real.sqrt 2)⁻¹ * (minkInner (liftSpatial (screenE1 (spatial ξ))) (liftSpatial (screenE1 (spatial ξ))) -
          minkInner (liftSpatial (screenE2 (spatial ξ))) (liftSpatial (screenE2 (spatial ξ)))) := by
      unfold minkInner
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun μ _ => by ring
    rw [hsum, minkInner_liftSpatial, minkInner_liftSpatial, hfr.1, hfr.2.1]
    ring
  · intro μ
    let u₁ := liftSpatial (screenE1 (spatial ξ))
    let u₂ := liftSpatial (screenE2 (spatial ξ))
    have hsum : ∑ ν : Fin 4, minkSign 3 ν * polPlus ξ μ ν * ξ ν =
        (Real.sqrt 2)⁻¹ * (u₁ μ * minkInner u₁ ξ - u₂ μ * minkInner u₂ ξ) := by
      unfold polPlus minkInner
      simp only [u₁, u₂, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun ν _ => by ring
    rw [hsum, minkInner_liftSpatial_vec, minkInner_liftSpatial_vec, hfr.2.2.2.1, hfr.2.2.2.2]
    ring

theorem polCross_isTT {ξ : LorentzVec 3} (hξ : IsFutureNull ξ) : IsTT ξ (polCross ξ) := by
  have hfr := screenFrame_orthonormal (spatial_ne_zero_of_futureNull hξ)
  refine ⟨fun μ ν => by unfold polCross; ring, fun μ => by simp [polCross, liftSpatial], ?_, ?_⟩
  · unfold tensorTrace polCross
    have hsum : ∑ μ : Fin 4, minkSign 3 μ *
        ((Real.sqrt 2)⁻¹ * (liftSpatial (screenE1 (spatial ξ)) μ * liftSpatial (screenE2 (spatial ξ)) μ +
          liftSpatial (screenE2 (spatial ξ)) μ * liftSpatial (screenE1 (spatial ξ)) μ)) =
        (Real.sqrt 2)⁻¹ * (2 * minkInner (liftSpatial (screenE1 (spatial ξ))) (liftSpatial (screenE2 (spatial ξ)))) := by
      unfold minkInner
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun μ _ => by ring
    rw [hsum, minkInner_liftSpatial, hfr.2.2.1]
    ring
  · intro μ
    let u₁ := liftSpatial (screenE1 (spatial ξ))
    let u₂ := liftSpatial (screenE2 (spatial ξ))
    have hsum : ∑ ν : Fin 4, minkSign 3 ν * polCross ξ μ ν * ξ ν =
        (Real.sqrt 2)⁻¹ * (u₁ μ * minkInner u₂ ξ + u₂ μ * minkInner u₁ ξ) := by
      unfold polCross minkInner
      simp only [u₁, u₂, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun ν _ => by ring
    rw [hsum, minkInner_liftSpatial_vec, minkInner_liftSpatial_vec, hfr.2.2.2.1, hfr.2.2.2.2]
    ring

private lemma tensorInner_outer (a b c d : LorentzVec 3) :
    tensorInner (fun μ ν => a μ * b ν) (fun μ ν => c μ * d ν) =
      minkInner a c * minkInner b d := by
  unfold tensorInner minkInner
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun ν _ => by ring

/-- Exact orthonormality of `(polPlus ξ, polCross ξ)` in the 3+1D Minkowski tensor inner product. -/
theorem polBasis_orthonormal {ξ : LorentzVec 3} (hξ : IsFutureNull ξ) :
    tensorInner (polPlus ξ) (polPlus ξ) = 1 ∧
    tensorInner (polCross ξ) (polCross ξ) = 1 ∧
    tensorInner (polPlus ξ) (polCross ξ) = 0 := by
  have hfr := screenFrame_orthonormal (spatial_ne_zero_of_futureNull hξ)
  let u₁ := liftSpatial (screenE1 (spatial ξ))
  let u₂ := liftSpatial (screenE2 (spatial ξ))
  have h11 : minkInner u₁ u₁ = 1 := by simp [u₁, minkInner_liftSpatial, hfr.1]
  have h22 : minkInner u₂ u₂ = 1 := by simp [u₂, minkInner_liftSpatial, hfr.2.1]
  have h12 : minkInner u₁ u₂ = 0 := by simp [u₁, u₂, minkInner_liftSpatial, hfr.2.2.1]
  have h21 : minkInner u₂ u₁ = 0 := by rw [minkInner_comm, h12]
  have hsqrt2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hlin : ∀ (α : ℝ) (A B C D : Tensor4),
      tensorInner (fun μ ν => α * (A μ ν + B μ ν)) (fun μ ν => α * (C μ ν + D μ ν)) =
        (α * α) * (tensorInner A C + tensorInner A D + tensorInner B C + tensorInner B D) := by
    intro α A B C D
    unfold tensorInner
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring
  refine ⟨?_, ?_, ?_⟩
  · have hp : polPlus ξ = fun μ ν => (Real.sqrt 2)⁻¹ * (u₁ μ * u₁ ν + (-u₂) μ * u₂ ν) := by
      funext μ ν; simp [polPlus, u₁, u₂, sub_eq_add_neg]
    rw [hp, hlin, hsqrt2, tensorInner_outer, tensorInner_outer, tensorInner_outer, tensorInner_outer]
    have hneg : ∀ a b : LorentzVec 3, minkInner (-a) b = -minkInner a b := fun a b => by
      unfold minkInner; rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun μ _ => by simp
    have hnegR : ∀ a b : LorentzVec 3, minkInner a (-b) = -minkInner a b := fun a b => by
      rw [minkInner_comm, hneg, minkInner_comm]
    simp only [hneg, hnegR, h11, h22, h12, h21]; norm_num
  · have hc : polCross ξ = fun μ ν => (Real.sqrt 2)⁻¹ * (u₁ μ * u₂ ν + u₂ μ * u₁ ν) := rfl
    rw [hc, hlin, hsqrt2, tensorInner_outer, tensorInner_outer, tensorInner_outer, tensorInner_outer,
      h11, h22, h12, h21]
    norm_num
  · have hp : polPlus ξ = fun μ ν => (Real.sqrt 2)⁻¹ * (u₁ μ * u₁ ν + (-u₂) μ * u₂ ν) := by
      funext μ ν; simp [polPlus, u₁, u₂, sub_eq_add_neg]
    have hc : polCross ξ = fun μ ν => (Real.sqrt 2)⁻¹ * (u₁ μ * u₂ ν + u₂ μ * u₁ ν) := rfl
    rw [hp, hc, hlin, hsqrt2, tensorInner_outer, tensorInner_outer, tensorInner_outer,
      tensorInner_outer]
    have hneg : ∀ a b : LorentzVec 3, minkInner (-a) b = -minkInner a b := fun a b => by
      unfold minkInner; rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun μ _ => by simp
    simp only [hneg, h11, h22, h12, h21]; norm_num

/-- Every rotated polarization `polAngle ξ φ` is TT and has unit tensor norm `⟨e, e⟩_η = 1`. -/
theorem polAngle_isTT_and_unit {ξ : LorentzVec 3} (hξ : IsFutureNull ξ) (φ : ℝ) :
    IsTT ξ (polAngle ξ φ) ∧ tensorInner (polAngle ξ φ) (polAngle ξ φ) = 1 := by
  have hp := polPlus_isTT hξ
  have hc := polCross_isTT hξ
  have ho := polBasis_orthonormal hξ
  refine ⟨⟨fun μ ν => by unfold polAngle; rw [hp.1 μ ν, hc.1 μ ν],
    fun μ => by unfold polAngle; rw [hp.2.1 μ, hc.2.1 μ]; ring, ?_, ?_⟩, ?_⟩
  · unfold tensorTrace polAngle
    have hsum : ∑ μ : Fin 4, minkSign 3 μ * (Real.cos φ * polPlus ξ μ μ + Real.sin φ * polCross ξ μ μ) =
        Real.cos φ * tensorTrace (polPlus ξ) + Real.sin φ * tensorTrace (polCross ξ) := by
      unfold tensorTrace
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun μ _ => by ring
    rw [hsum, hp.2.2.1, hc.2.2.1]; ring
  · intro μ
    have hsum : ∑ ν : Fin 4, minkSign 3 ν * polAngle ξ φ μ ν * ξ ν =
        Real.cos φ * (∑ ν : Fin 4, minkSign 3 ν * polPlus ξ μ ν * ξ ν) +
        Real.sin φ * (∑ ν : Fin 4, minkSign 3 ν * polCross ξ μ ν * ξ ν) := by
      unfold polAngle
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun ν _ => by ring
    rw [hsum, hp.2.2.2 μ, hc.2.2.2 μ]; ring
  · have hsum : tensorInner (polAngle ξ φ) (polAngle ξ φ) =
        (Real.cos φ) ^ 2 * tensorInner (polPlus ξ) (polPlus ξ) +
        2 * Real.cos φ * Real.sin φ * tensorInner (polPlus ξ) (polCross ξ) +
        (Real.sin φ) ^ 2 * tensorInner (polCross ξ) (polCross ξ) := by
      unfold tensorInner polAngle
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring
    rw [hsum, ho.1, ho.2.1, ho.2.2]
    have hcs := Real.cos_sq_add_sin_sq φ
    linarith

/-- The 2D TT polarization basis `(polPlus ξ, polCross ξ)` is linearly independent over `ℝ`
for every future-directed null covector `ξ ∈ ℝ^{1+3}`. -/
theorem polBasis_linearIndependent {ξ : LorentzVec 3} (hξ : IsFutureNull ξ) :
    LinearIndependent ℝ ![polPlus ξ, polCross ξ] := by
  have ho := polBasis_orthonormal hξ
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hsum : ∀ μ ν, c 0 * polPlus ξ μ ν + c 1 * polCross ξ μ ν = 0 := fun μ ν => by
    have h := congrFun (congrFun hc μ) ν
    simpa [Fin.sum_univ_two] using h
  have hinner0 : ∀ A : Tensor4,
      c 0 * tensorInner (polPlus ξ) A + c 1 * tensorInner (polCross ξ) A = 0 := fun A => by
    have heq : c 0 * tensorInner (polPlus ξ) A + c 1 * tensorInner (polCross ξ) A =
        ∑ μ : Fin 4, ∑ ν : Fin 4, minkSign 3 μ * minkSign 3 ν *
          (c 0 * polPlus ξ μ ν + c 1 * polCross ξ μ ν) * A μ ν := by
      unfold tensorInner
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring
    rw [heq]
    simp [hsum]
  have h0 := hinner0 (polPlus ξ)
  have h1 := hinner0 (polCross ξ)
  have hcomm : tensorInner (polCross ξ) (polPlus ξ) = 0 := by
    have : tensorInner (polCross ξ) (polPlus ξ) = tensorInner (polPlus ξ) (polCross ξ) := by
      unfold tensorInner
      refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring
    rw [this, ho.2.2]
  rw [ho.1, hcomm] at h0
  rw [ho.2.1, ho.2.2] at h1
  intro i
  fin_cases i
  · change c 0 = 0; linarith
  · change c 1 = 0; linarith

/-! ### 3. Exact 3+1D Non-`U(1)` Burnett Stress-Energy Realization & Quantitative `O(λ)` Weak Limit -/

/-- Coordinate pairing `ξ · x = ∑_μ ξ_μ x_μ` of a 3+1D covector `ξ` with spacetime point `x ∈ ℝ⁴`. -/
def covecDot (ξ x : Fin 4 → ℝ) : ℝ := ∑ μ : Fin 4, ξ μ * x μ

/-- Coordinate partial derivative `∂_μ g(x)` on `ℝ⁴` via Mathlib's Fréchet derivative. -/
def pd4 (μ : Fin 4) (g : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  fderiv ℝ g x (Pi.single μ 1)

/-- High-frequency 3+1D TT gravitational wave ansatz realizing `∑_a f_a (ξ_a ⊗ ξ_a)`
with arbitrary null directions `ξ_a` and polarization angles `φ_a` (no `U(1)` symmetry):
`h_λ(x)_{αβ} = λ ∑_a √(8 f_a) (polAngle (ξ_a) (φ_a))_{αβ} cos(ξ_a · x / λ)`. -/
def gwAnsatz {J : Type*} [Fintype J]
    (ξ : J → LorentzVec 3) (f φ : J → ℝ) (l : ℝ) (x : Fin 4 → ℝ) : Tensor4 :=
  fun α β =>
    l * ∑ a : J, Real.sqrt (8 * f a) * polAngle (ξ a) (φ a) α β *
      Real.cos (covecDot (ξ a) x / l)

/-- Exact Isaacson / Burnett quadratic stress-energy tensor
`Q^{Burnett}_λ(x)_{μν} = (1/4) ∑_{α,β} η^{αα} η^{ββ} ∂_μ h_{αβ}(x) ∂_ν h_{αβ}(x)`. -/
def burnettStress {J : Type*} [Fintype J]
    (ξ : J → LorentzVec 3) (f φ : J → ℝ) (l : ℝ) (x : Fin 4 → ℝ) (μ ν : Fin 4) : ℝ :=
  (1 / 4 : ℝ) * ∑ α : Fin 4, ∑ β : Fin 4,
    minkSign 3 α * minkSign 3 β *
      pd4 μ (fun y => gwAnsatz ξ f φ l y α β) x *
      pd4 ν (fun y => gwAnsatz ξ f φ l y α β) x

/-- Exact target null-dust stress-energy tensor `T^{dust}_{μν} = ∑_a f_a (ξ_a)_μ (ξ_a)_ν`. -/
def nullDustStress {J : Type*} [Fintype J]
    (ξ : J → LorentzVec 3) (f : J → ℝ) (μ ν : Fin 4) : ℝ :=
  ∑ a : J, f a * ξ a μ * ξ a ν

lemma hasFDerivAt_covecDot (ξ x : Fin 4 → ℝ) :
    HasFDerivAt (covecDot ξ)
      (∑ μ : Fin 4, (ξ μ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) μ) x := by
  unfold covecDot
  have hterm : ∀ μ : Fin 4, HasFDerivAt (fun y : Fin 4 → ℝ => ξ μ * y μ)
      ((ξ μ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) μ) x := fun μ =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) μ).hasFDerivAt.const_mul (ξ μ)
  simpa using HasFDerivAt.fun_sum (u := Finset.univ) (fun μ _ => hterm μ)

lemma hasFDerivAt_covecDot_div (ξ : Fin 4 → ℝ) (l : ℝ) (x : Fin 4 → ℝ) :
    HasFDerivAt (fun y : Fin 4 → ℝ => covecDot ξ y / l)
      ((l⁻¹) • ∑ ν : Fin 4, (ξ ν) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) ν) x := by
  have h1 := (hasFDerivAt_covecDot ξ x).const_mul (l⁻¹)
  have hfun : (fun y : Fin 4 → ℝ => l⁻¹ * covecDot ξ y) = (fun y => covecDot ξ y / l) :=
    funext fun y => by rw [div_eq_inv_mul]
  rwa [hfun] at h1

lemma pd4_cos_covecDot (ξ : Fin 4 → ℝ) (l : ℝ) (μ : Fin 4) (x : Fin 4 → ℝ) :
    pd4 μ (fun y => Real.cos (covecDot ξ y / l)) x =
      -(ξ μ / l) * Real.sin (covecDot ξ x / l) := by
  have hdiv := hasFDerivAt_covecDot_div ξ l x
  have hcos : HasFDerivAt (fun y => Real.cos (covecDot ξ y / l))
      ((-Real.sin (covecDot ξ x / l)) •
        ((l⁻¹) • ∑ ν : Fin 4, (ξ ν) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) ν)) x := by
    change HasFDerivAt (Real.cos ∘ fun y => covecDot ξ y / l) _ x
    exact (Real.hasDerivAt_cos (covecDot ξ x / l)).comp_hasFDerivAt x hdiv
  unfold pd4
  rw [hcos.fderiv]
  simp [Pi.single_apply]
  ring

/-- Exact Fréchet partial derivative of the 3+1D TT gravitational wave ansatz `gwAnsatz`. -/
theorem pd4_gwAnsatz {J : Type*} [Fintype J]
    (ξ : J → LorentzVec 3) (f φ : J → ℝ) {l : ℝ} (hl : l ≠ 0)
    (μ α β : Fin 4) (x : Fin 4 → ℝ) :
    pd4 μ (fun y => gwAnsatz ξ f φ l y α β) x =
      -∑ a : J, Real.sqrt (8 * f a) * polAngle (ξ a) (φ a) α β * ξ a μ *
        Real.sin (covecDot (ξ a) x / l) := by
  have hcos_diff : ∀ a : J, DifferentiableAt ℝ
      (fun y : Fin 4 → ℝ => Real.cos (covecDot (ξ a) y / l)) x := fun a => by
    have hc := (Real.hasDerivAt_cos (covecDot (ξ a) x / l)).comp_hasFDerivAt x
      (hasFDerivAt_covecDot_div (ξ a) l x)
    exact hc.differentiableAt
  have hterm : ∀ a : J, DifferentiableAt ℝ
      (fun y : Fin 4 → ℝ =>
        Real.sqrt (8 * f a) * polAngle (ξ a) (φ a) α β * Real.cos (covecDot (ξ a) y / l)) x :=
    fun a => (hcos_diff a).const_mul _
  have hsum_diff : DifferentiableAt ℝ
      (fun y : Fin 4 → ℝ => ∑ a : J,
        Real.sqrt (8 * f a) * polAngle (ξ a) (φ a) α β * Real.cos (covecDot (ξ a) y / l)) x :=
    DifferentiableAt.fun_sum fun a _ => hterm a
  unfold pd4 gwAnsatz
  rw [fderiv_const_mul hsum_diff, fderiv_fun_sum (fun a _ => hterm a)]
  have hclm : ∀ (a : J),
      (fderiv ℝ (fun y => Real.sqrt (8 * f a) * polAngle (ξ a) (φ a) α β *
        Real.cos (covecDot (ξ a) y / l)) x) (Pi.single μ 1) =
      Real.sqrt (8 * f a) * polAngle (ξ a) (φ a) α β *
        pd4 μ (fun y => Real.cos (covecDot (ξ a) y / l)) x := fun a => by
    rw [fderiv_const_mul (hcos_diff a)]
    rfl
  have hlin : (l • ∑ a : J,
      fderiv ℝ (fun y => Real.sqrt (8 * f a) * polAngle (ξ a) (φ a) α β *
        Real.cos (covecDot (ξ a) y / l)) x) (Pi.single μ 1) =
      l * ∑ a : J,
        (fderiv ℝ (fun y => Real.sqrt (8 * f a) * polAngle (ξ a) (φ a) α β *
          Real.cos (covecDot (ξ a) y / l)) x) (Pi.single μ 1) := by simp
  rw [hlin, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hclm a, pd4_cos_covecDot (ξ a) l μ x]
  field_simp [hl]

/-- **Exact Non-`U(1)`-Symmetric 3+1D Burnett Stress-Energy Decomposition:**
Using actual Fréchet derivatives of the TT gravitational wave `gwAnsatz`, the quadratic
Burnett stress-energy tensor splits identically into the exact target null-dust stress-energy
`∑_a f_a (ξ_a ⊗ ξ_a)` plus zero-mean oscillatory double-frequency and pair sum/difference cosines. -/
theorem burnett_stress_energy_decomp {J : Type*} [Fintype J] [DecidableEq J]
    (ξ : J → LorentzVec 3) (f φ : J → ℝ)
    (hξ : ∀ a, IsFutureNull (ξ a)) (hf : ∀ a, 0 ≤ f a)
    {l : ℝ} (hl : l ≠ 0) (x : Fin 4 → ℝ) (μ ν : Fin 4) :
    burnettStress ξ f φ l x μ ν =
      nullDustStress ξ f μ ν
      - ∑ a : J, f a * ξ a μ * ξ a ν * Real.cos (covecDot (2 • ξ a) x / l)
      + (1 / 8 : ℝ) * ∑ a : J, ∑ b ∈ Finset.univ.erase a,
          Real.sqrt (8 * f a) * Real.sqrt (8 * f b) *
          tensorInner (polAngle (ξ a) (φ a)) (polAngle (ξ b) (φ b)) *
          ξ a μ * ξ b ν *
          (Real.cos (covecDot (ξ a - ξ b) x / l) - Real.cos (covecDot (ξ a + ξ b) x / l)) := by
  unfold burnettStress
  simp_rw [pd4_gwAnsatz ξ f φ hl]
  -- Pull sums over α, β inside to recognize `tensorInner (polAngle (ξ a) (φ a)) (polAngle (ξ b) (φ b))`
  have hrearr :
      (1 / 4 : ℝ) * ∑ α : Fin 4, ∑ β : Fin 4,
        minkSign 3 α * minkSign 3 β *
          (-∑ a : J, Real.sqrt (8 * f a) * polAngle (ξ a) (φ a) α β * ξ a μ *
              Real.sin (covecDot (ξ a) x / l)) *
          (-∑ b : J, Real.sqrt (8 * f b) * polAngle (ξ b) (φ b) α β * ξ b ν *
              Real.sin (covecDot (ξ b) x / l)) =
      (1 / 4 : ℝ) * ∑ a : J, ∑ b : J,
        Real.sqrt (8 * f a) * Real.sqrt (8 * f b) *
        tensorInner (polAngle (ξ a) (φ a)) (polAngle (ξ b) (φ b)) *
        ξ a μ * ξ b ν *
        (Real.sin (covecDot (ξ a) x / l) * Real.sin (covecDot (ξ b) x / l)) := by
    congr 1
    have hstep1 : ∀ α β : Fin 4,
        minkSign 3 α * minkSign 3 β *
          (-∑ a : J, Real.sqrt (8 * f a) * polAngle (ξ a) (φ a) α β * ξ a μ *
              Real.sin (covecDot (ξ a) x / l)) *
          (-∑ b : J, Real.sqrt (8 * f b) * polAngle (ξ b) (φ b) α β * ξ b ν *
              Real.sin (covecDot (ξ b) x / l)) =
        ∑ a : J, ∑ b : J,
          (minkSign 3 α * minkSign 3 β *
            polAngle (ξ a) (φ a) α β * polAngle (ξ b) (φ b) α β) *
          (Real.sqrt (8 * f a) * Real.sqrt (8 * f b) * ξ a μ * ξ b ν *
            (Real.sin (covecDot (ξ a) x / l) * Real.sin (covecDot (ξ b) x / l))) := fun α β => by
      have hneg : ∀ p q r : ℝ, p * -q * -r = p * (q * r) := fun _ _ _ => by ring
      rw [hneg, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    simp_rw [hstep1]
    let F4 : Fin 4 → Fin 4 → J → J → ℝ := fun α β a b =>
      (minkSign 3 α * minkSign 3 β * polAngle (ξ a) (φ a) α β * polAngle (ξ b) (φ b) α β) *
      (Real.sqrt (8 * f a) * Real.sqrt (8 * f b) * ξ a μ * ξ b ν *
        (Real.sin (covecDot (ξ a) x / l) * Real.sin (covecDot (ξ b) x / l)))
    have hswap : (∑ α : Fin 4, ∑ β : Fin 4, ∑ a : J, ∑ b : J, F4 α β a b) =
        ∑ a : J, ∑ b : J, ∑ α : Fin 4, ∑ β : Fin 4, F4 α β a b := by
      calc
        ∑ α : Fin 4, ∑ β : Fin 4, ∑ a : J, ∑ b : J, F4 α β a b
          = ∑ α : Fin 4, ∑ a : J, ∑ β : Fin 4, ∑ b : J, F4 α β a b :=
            Finset.sum_congr rfl fun α _ => Finset.sum_comm
        _ = ∑ a : J, ∑ α : Fin 4, ∑ β : Fin 4, ∑ b : J, F4 α β a b := Finset.sum_comm
        _ = ∑ a : J, ∑ α : Fin 4, ∑ b : J, ∑ β : Fin 4, F4 α β a b :=
            Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun α _ => Finset.sum_comm
        _ = ∑ a : J, ∑ b : J, ∑ α : Fin 4, ∑ β : Fin 4, F4 α β a b :=
            Finset.sum_congr rfl fun a _ => Finset.sum_comm
    change (∑ α : Fin 4, ∑ β : Fin 4, ∑ a : J, ∑ b : J, F4 α β a b) = _
    rw [hswap]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    unfold F4
    have hr : Real.sqrt (8 * f a) * Real.sqrt (8 * f b) *
        tensorInner (polAngle (ξ a) (φ a)) (polAngle (ξ b) (φ b)) * ξ a μ * ξ b ν *
        (Real.sin (covecDot (ξ a) x / l) * Real.sin (covecDot (ξ b) x / l)) =
        (Real.sqrt (8 * f a) * Real.sqrt (8 * f b) * ξ a μ * ξ b ν *
          (Real.sin (covecDot (ξ a) x / l) * Real.sin (covecDot (ξ b) x / l))) *
        tensorInner (polAngle (ξ a) (φ a)) (polAngle (ξ b) (φ b)) := by ring
    rw [hr, tensorInner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => by ring
  rw [hrearr]
  -- Split diagonal a = b and off-diagonal b ≠ a
  have hsplit : ∀ a : J,
      ∑ b : J, Real.sqrt (8 * f a) * Real.sqrt (8 * f b) *
        tensorInner (polAngle (ξ a) (φ a)) (polAngle (ξ b) (φ b)) *
        ξ a μ * ξ b ν *
        (Real.sin (covecDot (ξ a) x / l) * Real.sin (covecDot (ξ b) x / l)) =
      (Real.sqrt (8 * f a) * Real.sqrt (8 * f a) *
        tensorInner (polAngle (ξ a) (φ a)) (polAngle (ξ a) (φ a)) *
        ξ a μ * ξ a ν *
        (Real.sin (covecDot (ξ a) x / l) * Real.sin (covecDot (ξ a) x / l))) +
      ∑ b ∈ Finset.univ.erase a,
        Real.sqrt (8 * f a) * Real.sqrt (8 * f b) *
        tensorInner (polAngle (ξ a) (φ a)) (polAngle (ξ b) (φ b)) *
        ξ a μ * ξ b ν *
        (Real.sin (covecDot (ξ a) x / l) * Real.sin (covecDot (ξ b) x / l)) := fun a =>
    (Finset.add_sum_erase _ _ (Finset.mem_univ a)).symm
  simp_rw [hsplit, Finset.sum_add_distrib, mul_add]
  -- Simplify diagonal term: sin²(θ) = (1 - cos(2θ))/2, √(8f)² = 8f, ⟨e_a, e_a⟩ = 1
  have hdiag : (1 / 4 : ℝ) * ∑ a : J,
      Real.sqrt (8 * f a) * Real.sqrt (8 * f a) *
      tensorInner (polAngle (ξ a) (φ a)) (polAngle (ξ a) (φ a)) *
      ξ a μ * ξ a ν *
      (Real.sin (covecDot (ξ a) x / l) * Real.sin (covecDot (ξ a) x / l)) =
      nullDustStress ξ f μ ν -
      ∑ a : J, f a * ξ a μ * ξ a ν * Real.cos (covecDot (2 • ξ a) x / l) := by
    unfold nullDustStress
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hunit := (polAngle_isTT_and_unit (hξ a) (φ a)).2
    have hsq : Real.sqrt (8 * f a) * Real.sqrt (8 * f a) = 8 * f a :=
      Real.mul_self_sqrt (by linarith [hf a])
    have h2dot : covecDot (2 • ξ a) x / l = 2 * (covecDot (ξ a) x / l) := by
      unfold covecDot
      simp only [Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat]
      rw [← mul_div_assoc, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun κ _ => by ring
    have hsin2 : Real.sin (covecDot (ξ a) x / l) * Real.sin (covecDot (ξ a) x / l) =
        (1 - Real.cos (2 * (covecDot (ξ a) x / l))) / 2 := by
      have h := Real.cos_two_mul' (covecDot (ξ a) x / l)
      have hcs := Real.cos_sq_add_sin_sq (covecDot (ξ a) x / l)
      nlinarith
    rw [hunit, hsq, h2dot, hsin2]
    ring
  -- Simplify off-diagonal term: sin(A) sin(B) = (cos(A - B) - cos(A + B)) / 2
  have hoff : (1 / 4 : ℝ) * ∑ a : J, ∑ b ∈ Finset.univ.erase a,
      Real.sqrt (8 * f a) * Real.sqrt (8 * f b) *
      tensorInner (polAngle (ξ a) (φ a)) (polAngle (ξ b) (φ b)) *
      ξ a μ * ξ b ν *
      (Real.sin (covecDot (ξ a) x / l) * Real.sin (covecDot (ξ b) x / l)) =
      (1 / 8 : ℝ) * ∑ a : J, ∑ b ∈ Finset.univ.erase a,
        Real.sqrt (8 * f a) * Real.sqrt (8 * f b) *
        tensorInner (polAngle (ξ a) (φ a)) (polAngle (ξ b) (φ b)) *
        ξ a μ * ξ b ν *
        (Real.cos (covecDot (ξ a - ξ b) x / l) - Real.cos (covecDot (ξ a + ξ b) x / l)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hsub : covecDot (ξ a - ξ b) x / l = covecDot (ξ a) x / l - covecDot (ξ b) x / l := by
      unfold covecDot
      rw [← sub_div, ← Finset.sum_sub_distrib]
      congr 1
      exact Finset.sum_congr rfl fun κ _ => by simp [sub_mul]
    have hadd : covecDot (ξ a + ξ b) x / l = covecDot (ξ a) x / l + covecDot (ξ b) x / l := by
      unfold covecDot
      rw [← add_div, ← Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_congr rfl fun κ _ => by simp [add_mul]
    rw [hsub, hadd, Real.cos_sub, Real.cos_add]
    ring
  rw [hdiag, hoff]

/-! ### 4. Quantitative `O(λ)` Riemann–Lebesgue Weak Limit on `ℝ⁴` -/

private lemma integral_pd4_eq_zero (j : Fin 4) {g : (Fin 4 → ℝ) → ℝ}
    (hg : ContDiff ℝ 1 g) (hcs : HasCompactSupport g) :
    ∫ x : Fin 4 → ℝ, pd4 j g x = 0 := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) j
  have hmp : MeasurePreserving e volume (volume.prod volume) :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) j
  have hcont_g : Continuous (pd4 j g) := by
    unfold pd4
    exact (hg.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hcs_pd : HasCompactSupport (pd4 j g) := by
    refine HasCompactSupport.of_support_subset_isCompact hcs.isCompact fun x hx => ?_
    by_contra hnot
    have hzero : g =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds hnot] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    have hfz : pd4 j g x = 0 := by unfold pd4; rw [hzero.fderiv_eq]; simp
    exact hx hfz
  have hint : Integrable (pd4 j g) volume := hcont_g.integrable_of_hasCompactSupport hcs_pd
  have hcomp := hmp.integral_comp e.measurableEmbedding (fun p : ℝ × (Fin 3 → ℝ) => pd4 j g (e.symm p))
  have hlhs : ∫ x : Fin 4 → ℝ, pd4 j g x =
      ∫ p : ℝ × (Fin 3 → ℝ), pd4 j g (e.symm p) ∂(volume.prod volume) := by
    rw [← hcomp]
    refine integral_congr_ae (Eventually.of_forall fun x => by simp)
  rw [hlhs]
  have hint_comp : Integrable ((fun p : ℝ × (Fin 3 → ℝ) => pd4 j g (e.symm p)) ∘ e) volume :=
    hint.congr (Eventually.of_forall fun x => by simp)
  have hint_prod : Integrable (fun p : ℝ × (Fin 3 → ℝ) => pd4 j g (e.symm p)) (volume.prod volume) :=
    (hmp.integrable_comp_emb e.measurableEmbedding).mp hint_comp
  rw [MeasureTheory.integral_prod_symm _ hint_prod]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
  -- Along the line t ↦ j.insertNth t y, g has compact support so ∫_{-∞}^∞ d/dt g = 0
  let φ : ℝ → ℝ := fun t => g (e.symm (t, y))
  have haff : (fun s : ℝ => e.symm (s, y)) =
      fun s => e.symm (0, y) + s • Pi.single (M := fun _ : Fin 4 => ℝ) j (1 : ℝ) := by
    funext s i
    change j.insertNth (α := fun _ : Fin 4 => ℝ) s y i =
      j.insertNth (α := fun _ : Fin 4 => ℝ) 0 y i + s * Pi.single (M := fun _ : Fin 4 => ℝ) j (1 : ℝ) i
    by_cases hi : i = j
    · subst hi; simp
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hi
      simp [Fin.insertNth_apply_succAbove]
  have hline : ∀ t : ℝ, HasDerivAt φ (pd4 j g (e.symm (t, y))) t := fun t => by
    have hins : HasDerivAt (fun s : ℝ => e.symm (s, y)) (Pi.single j (1 : ℝ)) t := by
      rw [haff]
      simpa using ((hasDerivAt_id t).smul_const (Pi.single (M := fun _ : Fin 4 => ℝ) j (1 : ℝ))).const_add (e.symm (0, y))
    exact (hg.differentiable (by norm_num) (e.symm (t, y))).hasFDerivAt.comp_hasDerivAt t hins
  -- Find R > 0 such that φ(t) = 0 for |t| ≥ R
  obtain ⟨R, hR⟩ := hcs.isBounded.subset_closedBall (0 : Fin 4 → ℝ)
  have hR' : ∃ M : ℝ, 0 < M ∧ ∀ t : ℝ, M ≤ |t| → φ t = 0 := by
    refine ⟨max R 1 + 1, by positivity, fun t ht => ?_⟩
    by_contra hne
    have hmem : e.symm (t, y) ∈ Metric.closedBall (0 : Fin 4 → ℝ) R :=
      hR (subset_closure hne)
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    have hcoord : |t| ≤ ‖e.symm (t, y)‖ := by
      have h1 := norm_le_pi_norm (e.symm (t, y)) j
      simpa [e, Real.norm_eq_abs] using h1
    have hmax : R ≤ max R 1 := le_max_left _ _
    linarith
  obtain ⟨M, hMpos, hMzero⟩ := hR'
  have hsupp_sub : ∀ t : ℝ, t ∉ Set.Icc (-M) M → pd4 j g (e.symm (t, y)) = 0 := fun t ht => by
    have hgt : M < |t| := by
      simp only [Set.mem_Icc, not_and_or, not_le] at ht
      rcases ht with h1 | h2
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    have hnear : φ =ᶠ[𝓝 t] 0 := by
      have hopen : IsOpen {s : ℝ | M < |s|} := isOpen_lt continuous_const continuous_abs
      filter_upwards [hopen.mem_nhds hgt] with s hs
      exact hMzero s hs.le
    have hd0 : deriv φ t = 0 := by rw [hnear.deriv_eq]; simp
    exact ((hline t).deriv).symm.trans hd0
  have hint_eq : ∫ t : ℝ, pd4 j g (e.symm (t, y)) =
      ∫ t in (-M)..M, pd4 j g (e.symm (t, y)) := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    rw [MeasureTheory.setIntegral_congr_set Ioc_ae_eq_Icc]
    rw [← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    by_cases ht : t ∈ Set.Icc (-M) M
    · simp [Set.indicator_of_mem ht]
    · simp [Set.indicator_of_notMem ht, hsupp_sub t ht]
  dsimp only
  rw [hint_eq]
  have hcont_line : ContinuousOn (fun t => pd4 j g (e.symm (t, y))) (Set.uIcc (-M) M) := by
    have hecont : Continuous (fun t : ℝ => e.symm (t, y)) := by
      rw [haff]
      exact continuous_const.add (continuous_id.smul continuous_const)
    exact (hcont_g.comp hecont).continuousOn
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hline t)
    (hcont_line.intervalIntegrable)]
  rw [hMzero M (by rw [abs_of_pos hMpos]), hMzero (-M) (by rw [abs_neg, abs_of_pos hMpos]), sub_self]
  rfl

/-- Quantitative `O(λ)` Riemann–Lebesgue oscillatory integral bound on `ℝ⁴` via integration by parts. -/
theorem oscillatory_integral_bound {ψ : (Fin 4 → ℝ) → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hcs : HasCompactSupport ψ)
    {v : Fin 4 → ℝ} {j : Fin 4} (hv : v j ≠ 0) {l : ℝ} (hl : 0 < l) :
    |∫ x : Fin 4 → ℝ, ψ x * Real.cos (covecDot v x / l)| ≤
      (l / |v j|) * ∫ x : Fin 4 → ℝ, |pd4 j ψ x| := by
  let g : (Fin 4 → ℝ) → ℝ := fun x => ψ x * Real.sin (covecDot v x / l)
  have hsin_cd : ContDiff ℝ 1 (fun x : Fin 4 → ℝ => Real.sin (covecDot v x / l)) := by
    have hdot : ContDiff ℝ 1 (covecDot v) := by
      unfold covecDot
      exact ContDiff.sum fun μ _ => contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) μ)
    exact (hdot.div_const l).sin
  have hg_cd : ContDiff ℝ 1 g := hψ.mul hsin_cd
  have hg_cs : HasCompactSupport g := hcs.mul_right
  have hpd_g : ∀ x : Fin 4 → ℝ,
      pd4 j g x = pd4 j ψ x * Real.sin (covecDot v x / l) +
        (v j / l) * (ψ x * Real.cos (covecDot v x / l)) := fun x => by
    have hdiv := hasFDerivAt_covecDot_div v l x
    have hsin : HasFDerivAt (fun y : Fin 4 → ℝ => Real.sin (covecDot v y / l))
        ((Real.cos (covecDot v x / l)) •
          ((l⁻¹) • ∑ ν : Fin 4, (v ν) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) ν)) x := by
      have hs := (Real.hasDerivAt_sin (covecDot v x / l)).comp_hasFDerivAt x hdiv
      simpa [Function.comp_def] using hs
    have hmul := (hψ.differentiable (by norm_num) x).hasFDerivAt.mul hsin
    change fderiv ℝ (ψ * fun y => Real.sin (covecDot v y / l)) x (Pi.single j 1) = _
    rw [hmul.fderiv]
    simp [pd4, Pi.single_apply]
    ring
  have hzero := integral_pd4_eq_zero j hg_cd hg_cs
  simp_rw [hpd_g] at hzero
  have hcont_pd : Continuous (pd4 j ψ) :=
    (hψ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hcs_pd : HasCompactSupport (pd4 j ψ) := by
    refine HasCompactSupport.of_support_subset_isCompact hcs.isCompact fun x hx => ?_
    by_contra hnot
    have hnear : ψ =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hnot] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    have hfz : pd4 j ψ x = 0 := by unfold pd4; rw [hnear.fderiv_eq]; simp
    exact hx hfz
  have hint1 : Integrable (fun x => pd4 j ψ x * Real.sin (covecDot v x / l)) volume :=
    (hcont_pd.mul hsin_cd.continuous).integrable_of_hasCompactSupport hcs_pd.mul_right
  have hint2 : Integrable (fun x => (v j / l) * (ψ x * Real.cos (covecDot v x / l))) volume := by
    have hcos_cont : Continuous (fun x : Fin 4 → ℝ => Real.cos (covecDot v x / l)) := by
      have hdot : Continuous (covecDot v) := by
        unfold covecDot
        exact continuous_finsetSum _ fun μ _ => continuous_const.mul (continuous_apply μ)
      exact Real.continuous_cos.comp (hdot.div_const l)
    exact (continuous_const.mul (hψ.continuous.mul hcos_cont)).integrable_of_hasCompactSupport
      (hcs.mul_right.mul_left)
  rw [integral_add hint1 hint2, integral_const_mul] at hzero
  have hsolve : ∫ x : Fin 4 → ℝ, ψ x * Real.cos (covecDot v x / l) =
      -(l / v j) * ∫ x : Fin 4 → ℝ, pd4 j ψ x * Real.sin (covecDot v x / l) := by
    have hne : v j / l ≠ 0 := div_ne_zero hv hl.ne'
    have h1 : (v j / l) * ∫ x : Fin 4 → ℝ, ψ x * Real.cos (covecDot v x / l) =
        -∫ x : Fin 4 → ℝ, pd4 j ψ x * Real.sin (covecDot v x / l) := by linarith
    have h2 := congrArg ((l / v j) * ·) h1
    field_simp [hv, hl.ne'] at h2 ⊢
    linarith
  rw [hsolve, abs_mul, abs_neg, abs_div, abs_of_pos hl]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hint_abs : Integrable (fun x => |pd4 j ψ x|) volume :=
    hcont_pd.abs.integrable_of_hasCompactSupport (hcs_pd.comp_left abs_zero)
  calc
    |∫ x : Fin 4 → ℝ, pd4 j ψ x * Real.sin (covecDot v x / l)|
      ≤ ∫ x : Fin 4 → ℝ, |pd4 j ψ x * Real.sin (covecDot v x / l)| := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun x : Fin 4 → ℝ => pd4 j ψ x * Real.sin (covecDot v x / l))
    _ ≤ ∫ x : Fin 4 → ℝ, |pd4 j ψ x| := by
        refine integral_mono hint1.abs hint_abs fun x => ?_
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)

private lemma oscillatory_integral_bound_exists {ψ : (Fin 4 → ℝ) → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hcs : HasCompactSupport ψ)
    {v : Fin 4 → ℝ} (hv : v ≠ 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ l : ℝ, 0 < l →
      |∫ x : Fin 4 → ℝ, ψ x * Real.cos (covecDot v x / l)| ≤ l * K := by
  have hex : ∃ j : Fin 4, v j ≠ 0 := by
    by_contra h; push Not at h; exact hv (funext h)
  obtain ⟨j, hj⟩ := hex
  refine ⟨(|v j|)⁻¹ * ∫ x : Fin 4 → ℝ, |pd4 j ψ x|,
    mul_nonneg (inv_nonneg.mpr (abs_nonneg _)) (integral_nonneg fun _ => abs_nonneg _),
    fun l hl => ?_⟩
  have hb := oscillatory_integral_bound hψ hcs hj hl
  have hrew : (l / |v j|) * ∫ x : Fin 4 → ℝ, |pd4 j ψ x| =
      l * ((|v j|)⁻¹ * ∫ x : Fin 4 → ℝ, |pd4 j ψ x|) := by ring
  rwa [hrew] at hb

/-- **Exact Quantitative `O(λ)` Weak Convergence of the 3+1D Non-`U(1)` Burnett Stress-Energy:**
For ANY finite family of pairwise distinct future-directed null covectors `ξ_a ∈ ℝ^{1+3}`,
non-negative densities `f_a ≥ 0`, arbitrary TT polarization angles `φ_a`, and ANY test function
`ψ ∈ C_c¹(ℝ⁴)`, the exact quadratic Burnett stress-energy `burnettStress ξ f φ l` converges
weakly at explicit quantitative rate `O(λ)` to the exact null-dust stress-energy
`∑_a f_a (ξ_a ⊗ ξ_a)` as `λ → 0⁺`. -/
theorem burnett_weak_limit {J : Type*} [Fintype J] [DecidableEq J]
    (ξ : J → LorentzVec 3) (f φ : J → ℝ)
    (hξ : ∀ a, IsFutureNull (ξ a))
    (hdistinct : ∀ a b, a ≠ b → ξ a ≠ ξ b)
    (hf : ∀ a, 0 ≤ f a)
    {ψ : (Fin 4 → ℝ) → ℝ} (hψ : ContDiff ℝ 1 ψ) (hcs : HasCompactSupport ψ)
    (μ ν : Fin 4) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ l : ℝ, 0 < l →
        |(∫ x : Fin 4 → ℝ, ψ x * burnettStress ξ f φ l x μ ν) -
         (∫ x : Fin 4 → ℝ, ψ x * nullDustStress ξ f μ ν)| ≤ l * C) ∧
      Tendsto (fun l => ∫ x : Fin 4 → ℝ, ψ x * burnettStress ξ f φ l x μ ν)
        (𝓝[>] 0) (𝓝 (∫ x : Fin 4 → ℝ, ψ x * nullDustStress ξ f μ ν)) := by
  have h2ne : ∀ a : J, (2 • ξ a) ≠ 0 := fun a h => by
    have h0 := congrFun h 0
    simp only [Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat, Pi.zero_apply] at h0
    linarith [(hξ a).1]
  have haddne : ∀ a b : J, ξ a + ξ b ≠ 0 := fun a b h => by
    have h0 := congrFun h 0
    simp only [Pi.add_apply, Pi.zero_apply] at h0
    linarith [(hξ a).1, (hξ b).1]
  have hsubne : ∀ a b : J, a ≠ b → ξ a - ξ b ≠ 0 := fun a b hab h =>
    hdistinct a b hab (sub_eq_zero.mp h)
  choose K2 hK2_nn hK2 using fun a => oscillatory_integral_bound_exists hψ hcs (h2ne a)
  choose Kadd hKadd_nn hKadd using fun a b => oscillatory_integral_bound_exists hψ hcs (haddne a b)
  choose Ksub hKsub_nn hKsub using fun (p : {p : J × J // p.1 ≠ p.2}) =>
    oscillatory_integral_bound_exists hψ hcs (hsubne p.1.1 p.1.2 p.2)
  let cDiag (a : J) : ℝ := f a * ξ a μ * ξ a ν
  let cOff (a b : J) : ℝ :=
    (1 / 8 : ℝ) * (Real.sqrt (8 * f a) * Real.sqrt (8 * f b) *
      tensorInner (polAngle (ξ a) (φ a)) (polAngle (ξ b) (φ b)) * ξ a μ * ξ b ν)
  let Ksub' (a b : J) : ℝ := if h : a ≠ b then Ksub ⟨(a, b), h⟩ else 0
  let C' : ℝ :=
    (∑ a : J, |cDiag a| * K2 a) +
    ∑ a : J, ∑ b ∈ Finset.univ.erase a, |cOff a b| * (Ksub' a b + Kadd a b)
  have hC'_nn : 0 ≤ C' := by
    refine add_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg (abs_nonneg _) (hK2_nn a))
      (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
        mul_nonneg (abs_nonneg _) (add_nonneg ?_ (hKadd_nn a b)))
    unfold Ksub'; split_ifs with h
    · exact hKsub_nn ⟨(a, b), h⟩
    · exact le_rfl
  have hint_cos : ∀ (v : Fin 4 → ℝ) (l : ℝ),
      Integrable (fun x : Fin 4 → ℝ => ψ x * Real.cos (covecDot v x / l)) volume := fun v l => by
    have hdot : Continuous (covecDot v) := by
      unfold covecDot
      exact continuous_finsetSum _ fun κ _ => continuous_const.mul (continuous_apply κ)
    exact (hψ.continuous.mul (Real.continuous_cos.comp (hdot.div_const l))).integrable_of_hasCompactSupport
      hcs.mul_right
  have hint_dust : Integrable (fun x : Fin 4 → ℝ => ψ x * nullDustStress ξ f μ ν) volume :=
    (hψ.continuous.mul continuous_const).integrable_of_hasCompactSupport hcs.mul_right
  have hbound : ∀ l : ℝ, 0 < l →
      |(∫ x : Fin 4 → ℝ, ψ x * burnettStress ξ f φ l x μ ν) -
       (∫ x : Fin 4 → ℝ, ψ x * nullDustStress ξ f μ ν)| ≤ l * C' := by
    intro l hl
    let fDiag : (Fin 4 → ℝ) → ℝ := fun x =>
      ∑ a : J, cDiag a * (ψ x * Real.cos (covecDot (2 • ξ a) x / l))
    let fOff : (Fin 4 → ℝ) → ℝ := fun x =>
      ∑ a : J, ∑ b ∈ Finset.univ.erase a,
        cOff a b * (ψ x * Real.cos (covecDot (ξ a - ξ b) x / l) -
                    ψ x * Real.cos (covecDot (ξ a + ξ b) x / l))
    have hpt : ∀ x : Fin 4 → ℝ,
        ψ x * burnettStress ξ f φ l x μ ν =
        ψ x * nullDustStress ξ f μ ν + (-fDiag x + fOff x) := fun x => by
      rw [burnett_stress_energy_decomp ξ f φ hξ hf hl.ne' x μ ν]
      have h1 : ψ x * ∑ a : J, f a * ξ a μ * ξ a ν * Real.cos (covecDot (2 • ξ a) x / l) = fDiag x := by
        simp only [fDiag, cDiag]
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
      have h2 : ψ x * (1 / 8 * ∑ a : J, ∑ b ∈ Finset.univ.erase a,
          Real.sqrt (8 * f a) * Real.sqrt (8 * f b) *
          tensorInner (polAngle (ξ a) (φ a)) (polAngle (ξ b) (φ b)) *
          ξ a μ * ξ b ν *
          (Real.cos (covecDot (ξ a - ξ b) x / l) - Real.cos (covecDot (ξ a + ξ b) x / l))) = fOff x := by
        simp only [fOff, cOff]
        rw [← mul_assoc, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by ring
      rw [mul_add, mul_sub, h1, h2]
      ring
    have hint_diag : Integrable fDiag volume :=
      integrable_finsetSum _ fun a _ => (hint_cos (2 • ξ a) l).const_mul (cDiag a)
    have hint_off : Integrable fOff volume :=
      integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
        ((hint_cos (ξ a - ξ b) l).sub (hint_cos (ξ a + ξ b) l)).const_mul (cOff a b)
    have hint_eq : (∫ x : Fin 4 → ℝ, ψ x * burnettStress ξ f φ l x μ ν) -
        (∫ x : Fin 4 → ℝ, ψ x * nullDustStress ξ f μ ν) =
        -(∑ a : J, cDiag a * ∫ x : Fin 4 → ℝ, ψ x * Real.cos (covecDot (2 • ξ a) x / l)) +
        ∑ a : J, ∑ b ∈ Finset.univ.erase a,
          cOff a b * ((∫ x : Fin 4 → ℝ, ψ x * Real.cos (covecDot (ξ a - ξ b) x / l)) -
                      (∫ x : Fin 4 → ℝ, ψ x * Real.cos (covecDot (ξ a + ξ b) x / l))) := by
      simp_rw [hpt]
      have hadd1 : ∫ x : Fin 4 → ℝ, (ψ x * nullDustStress ξ f μ ν + (-fDiag x + fOff x)) =
          (∫ x : Fin 4 → ℝ, ψ x * nullDustStress ξ f μ ν) +
          ∫ x : Fin 4 → ℝ, (-fDiag x + fOff x) :=
        integral_add hint_dust (hint_diag.neg.add hint_off)
      rw [hadd1, add_sub_cancel_left]
      have hadd2 : ∫ x : Fin 4 → ℝ, (-fDiag x + fOff x) =
          -(∫ x : Fin 4 → ℝ, fDiag x) + ∫ x : Fin 4 → ℝ, fOff x := by
        have h1 := integral_add (f := fun x => -fDiag x) (g := fOff) hint_diag.neg hint_off
        rw [h1, integral_neg]
      rw [hadd2]
      congr 1
      · congr 1
        unfold fDiag
        rw [integral_finsetSum _ fun a _ => (hint_cos (2 • ξ a) l).const_mul (cDiag a)]
        exact Finset.sum_congr rfl fun a _ => integral_const_mul _ _
      · unfold fOff
        have hterm_int : ∀ a : J, ∀ b : J,
            Integrable (fun x : Fin 4 → ℝ =>
              cOff a b * (ψ x * Real.cos (covecDot (ξ a - ξ b) x / l) -
                          ψ x * Real.cos (covecDot (ξ a + ξ b) x / l))) volume := fun a b =>
          ((hint_cos (ξ a - ξ b) l).sub (hint_cos (ξ a + ξ b) l)).const_mul (cOff a b)
        rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hterm_int a b]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [integral_finsetSum _ fun b _ => hterm_int a b]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [integral_const_mul, integral_sub (hint_cos (ξ a - ξ b) l) (hint_cos (ξ a + ξ b) l)]
    rw [hint_eq]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    have hb1 : |∑ a : J, cDiag a * ∫ x : Fin 4 → ℝ, ψ x * Real.cos (covecDot (2 • ξ a) x / l)| ≤
        l * ∑ a : J, |cDiag a| * K2 a := by
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
      rw [abs_mul]
      calc
        |cDiag a| * |∫ x : Fin 4 → ℝ, ψ x * Real.cos (covecDot (2 • ξ a) x / l)|
          ≤ |cDiag a| * (l * K2 a) := mul_le_mul_of_nonneg_left (hK2 a l hl) (abs_nonneg _)
        _ = l * (|cDiag a| * K2 a) := by ring
    have hb2 : |∑ a : J, ∑ b ∈ Finset.univ.erase a,
        cOff a b * ((∫ x : Fin 4 → ℝ, ψ x * Real.cos (covecDot (ξ a - ξ b) x / l)) -
                    (∫ x : Fin 4 → ℝ, ψ x * Real.cos (covecDot (ξ a + ξ b) x / l)))| ≤
        l * ∑ a : J, ∑ b ∈ Finset.univ.erase a, |cOff a b| * (Ksub' a b + Kadd a b) := by
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b hb => ?_)
      have hab : a ≠ b := (Finset.ne_of_mem_erase hb).symm
      rw [abs_mul]
      have hdiff : |(∫ x : Fin 4 → ℝ, ψ x * Real.cos (covecDot (ξ a - ξ b) x / l)) -
                    (∫ x : Fin 4 → ℝ, ψ x * Real.cos (covecDot (ξ a + ξ b) x / l))| ≤
          l * (Ksub' a b + Kadd a b) := by
        have h1 := hKsub ⟨(a, b), hab⟩ l hl
        have h2 := hKadd a b l hl
        have hk : Ksub' a b = Ksub ⟨(a, b), hab⟩ := by simp [Ksub', hab]
        rw [hk]
        calc
          |(∫ x, ψ x * Real.cos (covecDot (ξ a - ξ b) x / l)) -
           (∫ x, ψ x * Real.cos (covecDot (ξ a + ξ b) x / l))|
            ≤ |∫ x, ψ x * Real.cos (covecDot (ξ a - ξ b) x / l)| +
              |∫ x, ψ x * Real.cos (covecDot (ξ a + ξ b) x / l)| := abs_sub _ _
          _ ≤ l * Ksub ⟨(a, b), hab⟩ + l * Kadd a b := add_le_add h1 h2
          _ = l * (Ksub ⟨(a, b), hab⟩ + Kadd a b) := by ring
      calc
        |cOff a b| * |(∫ x, ψ x * Real.cos (covecDot (ξ a - ξ b) x / l)) -
                      (∫ x, ψ x * Real.cos (covecDot (ξ a + ξ b) x / l))|
          ≤ |cOff a b| * (l * (Ksub' a b + Kadd a b)) :=
            mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)
        _ = l * (|cOff a b| * (Ksub' a b + Kadd a b)) := by ring
    exact (add_le_add hb1 hb2).trans (by dsimp only [C']; rw [mul_add])
  refine ⟨C', hC'_nn, hbound, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) (show 0 < ε / (C' + 1) by positivity))] with l hl hball
  rw [Real.dist_eq]
  have hl_pos : 0 < l := hl
  have hl_lt : l < ε / (C' + 1) := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hl_pos] at hball
    exact hball
  have h1 := hbound l hl_pos
  have h2 : l * C' < l * (C' + 1) := by nlinarith
  have h3 : l * (C' + 1) < ε := (lt_div_iff₀ (by positivity : 0 < C' + 1)).mp hl_lt
  linarith

end Wave3.Burnett
