module

public import ym_mass_gap.quantum_rigidity.su2_vmf_poincare

/-!
# Exact 4D Perfect-Plaquette-Hitting Independent-Set Decimation on Literal 4D `SU(2)`:
# Breaking Past the Single-Link Obstruction Ceiling `β = 2 / 9` to `β = 139 / 500 = 0.278`

This module breaks strictly past the single-link Dobrushin obstruction ceiling `β = 2 / 9 ≈ 0.22222`
on the **literal full 4D `SU(2)` Wilson lattice** `Config4 (2 * L) (2 * T)` (all `L, T ≥ 2`, zero
axial gauge, zero Bessel functions, zero Fourier series, zero `sorry`, standard axioms only):

## Part 1: Exact 4D Perfect-Plaquette-Hitting Independent-Set Decimation
On any even 4D periodic torus `Config4 (2 * L) (2 * T)` (`L, T ≥ 1`) with arbitrary parity shift
`s : Shift4 := Fin 2 × Fin 2 × Fin 2 × Fin 2`, define the decimated link subset `DecLink4 s L T`
(1/4 of all links) via site parities `b = (x + s) mod 2`:
- `μ = 0`: `b₁ = b₃ ∧ b₂ ≠ b₃`
- `μ = 1`: `b₂ = b₃ ∧ b₀ ≠ b₃`
- `μ = 2`: `b₀ = b₃ ∧ b₁ ≠ b₃`
- `μ = 3`: `b₀ = b₁ ∧ b₁ = b₂`

We prove unconditionally:
1. `isDecimatedLink4_plaq_unique`: EVERY elementary plaquette of the 4D torus contains **EXACTLY ONE**
   link of `DecLink4 s L T` (and therefore zero pairs of decimated links share a plaquette!).
2. `wilsonAction4_eq_sum_decimated`: `wilsonAction4 β (mergeDec4 s uD uR) = ∑ e : DecLink4 s L T,
   qdot (uD e).1 (β • decStapleSum4 s uR e)` with `decStapleSum4 s uR e` completely independent of `uD`.
3. `wilsonPartition4_exact_decimation`, `wilsonExpect4_exact_decimation`, `wilsonCov4_exact_decimation`:
   integrating out `DecLink4 s L T` via `MeasureTheory.measurePreserving_piEquivPiSubtypeProd` +
   `MeasureTheory.integral_fintype_prod_eq_prod` yields the exact decimated Gibbs measure on
   `RemLink4 s L T → SU2` with effective action
   `decimatedAction4 s β uR = ∑ e : DecLink4 s L T, Real.log (su2Z (β • decStapleSum4 s uR e))`.
4. `exists_shift_avoiding_polyakov`: for EVERY pair of spatial sites `x, y`, an explicit shift
   `s = ((x₀ + x₂ + 1) % 2, (y₁ + y₂ + 1) % 2, 0, 0)` avoids EVERY timelike link in BOTH
   `polyakovLoop4 U x` and `polyakovLoop4 U y`.

## Part 2: Zero-Bessel `log su2Z` Concavity (`-(1/64) ≤ ψ'' ≤ 0`) & Holley–Stroock Contraction
1. `su2Mean_ge_concave_barrier`: applying `su2Mean_ge_of_riccati_subsolution` to
   `w(r) = r / (√(r² + 4) + 2)` yields `1 ≤ su2Mean r ^ 2 + 4 * su2Mean r / r` for ALL `r > 0`.
2. `su2Mean_le_quarter_mul`: `su2Mean r ≤ r / 4` for ALL `r ≥ 0` (from `su2_boltzmann_directional_var_le_quarter`).
3. `psiSU2_tangent_sandwich`: `ψ(s) = Real.log (su2Z (√s • e₀))` satisfies `-(1/64) ≤ ψ''(s) ≤ 0`
   on `s > 0`, giving `-(1/128) (s - s₀)² ≤ ψ(s) - ψ(s₀) - ψ'(s₀)(s - s₀) ≤ 0` for all `s₀ > 0, s ≥ 0`.
4. `holley_stroock_su2Var_le` + `su2_vmf_poincare_three_lip` + `su2_logZ_deriv_chordal_lip` give
   `decimated_singleLink_chordal_w1_bound`:
   `|E_{Φ(R')}[f] - E_{Φ(R)}[f]| ≤ (β² / 12) * exp((75 / 16) * β⁴) * ∑ k : Fin 6, ‖R' k - R k‖`
   whenever `‖R k‖², ‖R' k‖² ≤ 25`.

## Part 3: Unconditional Literal 4D `SU(2)` Exponential Clustering & Confinement Past `β = 2 / 9`
With explicit 6-plaquette decimated-staple geometry (`∑ g, decWeight4 s f g ≤ 150`, support radius
`siteDist4 f.1.1 g.1.1 ≤ 2`), the decimated Dobrushin contraction constant is
`alphaDec β := (25 / 2) * β² * Real.exp ((75 / 16) * β⁴) < 1`
for ALL `0 < β ≤ 139 / 500 = 0.278` (in particular ALL `0 < β ≤ 11 / 40 = 0.275`), strictly past
the single-link obstruction ceiling `2 / 9 ≈ 0.22222` (`1.251×` past `2 / 9`, `20.016×` past `1 / 72`):
- `wilson4D_decimated_strong_coupling_decay`
- `wilson4D_decimated_polyakov_confinement`
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

open scoped BigOperators Matrix Topology
open Set Real Filter Topology Metric MeasureTheory Matrix
open YMMassGap YMMassGap.ContinuumTarget YMMassGap.Torus YMMassGap.StripResponse
open YMMassGap.MasterAssembly.SU2SchwingerDyson
open YMMassGap.QuantumRigidity
open YMMassGap.QuantumRigidity.DobrushinParamagneticShift
open YMMassGap.QuantumRigidity.NonPerturbativeRGStep
open YMMassGap.QuantumRigidity.BKARTreeVortexBridge
open YMMassGap.QuantumRigidity.Concrete4DWeakLattice
open YMMassGap.QuantumRigidity.GTGCrossoverSimplification
open YMMassGap.QuantumRigidity.SU2VMFPoincare

namespace YMMassGap.QuantumRigidity.Exact4DDecimationPush

/-! ## Part 1: Exact 4D Perfect-Plaquette-Hitting Independent-Set Decimation -/

section ExactDecimation4D

/-- Parity shift in `(ℤ/2ℤ)⁴` selecting the decimated independent link set. -/
abbrev Shift4 := Fin 2 × Fin 2 × Fin 2 × Fin 2

/-- Bit-flip in coordinate `μ : Fin 4` on `(ℤ/2ℤ)⁴`. -/
def flipBit4 (b : Shift4) (μ : Fin 4) : Shift4 :=
  match μ with
  | 0 => (⟨(b.1.val + 1) % 2, Nat.mod_lt _ (by omega)⟩, b.2.1, b.2.2.1, b.2.2.2)
  | 1 => (b.1, ⟨(b.2.1.val + 1) % 2, Nat.mod_lt _ (by omega)⟩, b.2.2.1, b.2.2.2)
  | 2 => (b.1, b.2.1, ⟨(b.2.2.1.val + 1) % 2, Nat.mod_lt _ (by omega)⟩, b.2.2.2)
  | 3 => (b.1, b.2.1, b.2.2.1, ⟨(b.2.2.2.val + 1) % 2, Nat.mod_lt _ (by omega)⟩)

/-- Pure parity predicate on `(ℤ/2ℤ)⁴ × Fin 4` selecting 1/4 of links hitting every plaquette once. -/
def isDecBits4 (b : Shift4) (μ : Fin 4) : Bool :=
  match μ with
  | 0 => decide (b.2.1 = b.2.2.2 ∧ b.2.2.1 ≠ b.2.2.2)
  | 1 => decide (b.2.2.1 = b.2.2.2 ∧ b.1 ≠ b.2.2.2)
  | 2 => decide (b.1 = b.2.2.2 ∧ b.2.1 ≠ b.2.2.2)
  | 3 => decide (b.1 = b.2.1 ∧ b.2.1 = b.2.2.1)

/-- **Finite 96-case verification:** every 4D plaquette parity pattern `(b, μ, ν)` (`μ ≠ ν`) has
EXACTLY ONE decimated boundary link! -/
lemma isDecBits4_plaq_unique :
    ∀ (b : Shift4) (μ ν : Fin 4), μ ≠ ν →
      (if isDecBits4 b μ then (1 : ℕ) else 0) +
      (if isDecBits4 (flipBit4 b μ) ν then 1 else 0) +
      (if isDecBits4 (flipBit4 b ν) μ then 1 else 0) +
      (if isDecBits4 b ν then 1 else 0) = 1 := by
  decide

/-- Shifted site parity `(x + s) mod 2` on the even 4D periodic lattice `Site4 (2 * L) (2 * T)`. -/
def siteParity4 {L T : ℕ} (s : Shift4) (x : Site4 (2 * L) (2 * T)) : Shift4 :=
  (⟨(x.1.val + s.1.val) % 2, Nat.mod_lt _ (by omega)⟩,
   ⟨(x.2.1.val + s.2.1.val) % 2, Nat.mod_lt _ (by omega)⟩,
   ⟨(x.2.2.1.val + s.2.2.1.val) % 2, Nat.mod_lt _ (by omega)⟩,
   ⟨(x.2.2.2.val + s.2.2.2.val) % 2, Nat.mod_lt _ (by omega)⟩)

/-- Decimated link predicate on `Link4 (2 * L) (2 * T)`. -/
def isDecimatedLink4 {L T : ℕ} (s : Shift4) (e : Link4 (2 * L) (2 * T)) : Bool :=
  isDecBits4 (siteParity4 s e.1) e.2

/-- Subtype of decimated links (1/4 of all links, independent set with respect to plaquettes). -/
abbrev DecLink4 (s : Shift4) (L T : ℕ) :=
  {e : Link4 (2 * L) (2 * T) // isDecimatedLink4 s e = true}

/-- Subtype of remaining links (3/4 of all links, surviving exact decimation). -/
abbrev RemLink4 (s : Shift4) (L T : ℕ) :=
  {e : Link4 (2 * L) (2 * T) // ¬ (isDecimatedLink4 s e = true)}

private lemma continuous_finset_sum' {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have h1 : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    have hsum_int : Integrable (fun x => ∑ i ∈ s, f i x) μ :=
      integrable_finset_sum' s fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [h1, integral_add (hf a (Finset.mem_insert_self a s)) hsum_int,
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

private lemma finSuccMod_val_mod_two {n : ℕ} (_hn : 1 ≤ n) [NeZero (2 * n)] (a : Fin (2 * n)) :
    (finSuccMod a).val % 2 = (a.val + 1) % 2 := by
  simp only [finSuccMod]
  have ha := a.isLt
  by_cases h : a.val + 1 = 2 * n
  · rw [h, Nat.mod_self]; omega
  · rw [Nat.mod_eq_of_lt (by omega : a.val + 1 < 2 * n)]

private lemma finPredMod_val_mod_two {n : ℕ} (hn : 1 ≤ n) [NeZero (2 * n)] (a : Fin (2 * n)) :
    (finPredMod a).val % 2 = (a.val + 1) % 2 := by
  simp only [finPredMod]
  have ha := a.isLt
  by_cases h : a.val = 0
  · simp [h, Nat.mod_eq_of_lt (by omega : 2 * n - 1 < 2 * n)]; omega
  · have h1 : a.val + 2 * n - 1 = (a.val - 1) + 2 * n := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : a.val - 1 < 2 * n)]; omega

private lemma siteParity4_stepSite4 {L T : ℕ} (hL : 1 ≤ L) (hT : 1 ≤ T)
    [NeZero (2 * L)] [NeZero (2 * T)] (s : Shift4) (x : Site4 (2 * L) (2 * T)) (μ : Fin 4) :
    siteParity4 s (stepSite4 x μ) = flipBit4 (siteParity4 s x) μ := by
  rcases x with ⟨x0, x1, x2, x3⟩
  fin_cases μ
  · simp only [stepSite4, siteParity4, flipBit4]
    refine Prod.ext (Fin.ext ?_) rfl
    dsimp only; have h := finSuccMod_val_mod_two hL x0; omega
  · simp only [stepSite4, siteParity4, flipBit4]
    refine Prod.ext rfl (Prod.ext (Fin.ext ?_) rfl)
    dsimp only; have h := finSuccMod_val_mod_two hL x1; omega
  · simp only [stepSite4, siteParity4, flipBit4]
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext (Fin.ext ?_) rfl))
    dsimp only; have h := finSuccMod_val_mod_two hL x2; omega
  · simp only [stepSite4, siteParity4, flipBit4]
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Fin.ext ?_)))
    dsimp only; have h := finSuccMod_val_mod_two hT x3; omega

private lemma siteParity4_backSite4 {L T : ℕ} (hL : 1 ≤ L) (hT : 1 ≤ T)
    [NeZero (2 * L)] [NeZero (2 * T)] (s : Shift4) (x : Site4 (2 * L) (2 * T)) (μ : Fin 4) :
    siteParity4 s (backSite4 x μ) = flipBit4 (siteParity4 s x) μ := by
  rcases x with ⟨x0, x1, x2, x3⟩
  fin_cases μ
  · simp only [backSite4, siteParity4, flipBit4]
    refine Prod.ext (Fin.ext ?_) rfl
    dsimp only; have h := finPredMod_val_mod_two hL x0; omega
  · simp only [backSite4, siteParity4, flipBit4]
    refine Prod.ext rfl (Prod.ext (Fin.ext ?_) rfl)
    dsimp only; have h := finPredMod_val_mod_two hL x1; omega
  · simp only [backSite4, siteParity4, flipBit4]
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext (Fin.ext ?_) rfl))
    dsimp only; have h := finPredMod_val_mod_two hL x2; omega
  · simp only [backSite4, siteParity4, flipBit4]
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Fin.ext ?_)))
    dsimp only; have h := finPredMod_val_mod_two hT x3; omega

/-- **Exact Plaquette-Hitting Uniqueness on `Link4 (2 * L) (2 * T)`:**
For EVERY site `x` and EVERY distinct coordinate directions `μ ≠ ν`, EXACTLY ONE of the four
boundary links `(x, μ)`, `(x + e_μ, ν)`, `(x + e_ν, μ)`, `(x, ν)` belongs to `DecLink4 s L T`! -/
theorem isDecimatedLink4_plaq_unique {L T : ℕ} (hL : 1 ≤ L) (hT : 1 ≤ T)
    [NeZero (2 * L)] [NeZero (2 * T)] (s : Shift4)
    (x : Site4 (2 * L) (2 * T)) {μ ν : Fin 4} (hμν : μ ≠ ν) :
    (if isDecimatedLink4 s (x, μ) then (1 : ℕ) else 0) +
    (if isDecimatedLink4 s (stepSite4 x μ, ν) then 1 else 0) +
    (if isDecimatedLink4 s (stepSite4 x ν, μ) then 1 else 0) +
    (if isDecimatedLink4 s (x, ν) then 1 else 0) = 1 := by
  simp only [isDecimatedLink4, siteParity4_stepSite4 hL hT]
  exact isDecBits4_plaq_unique (siteParity4 s x) μ ν hμν

/-- Every link in a forward or backward staple around a decimated link `e` is a REMAINING link. -/
lemma not_isDecimatedLink4_of_dec_staple {L T : ℕ} (hL : 1 ≤ L) (hT : 1 ≤ T)
    [NeZero (2 * L)] [NeZero (2 * T)] (s : Shift4)
    {x : Site4 (2 * L) (2 * T)} {μ ν : Fin 4} (hμν : μ ≠ ν)
    (hdec : isDecimatedLink4 s (x, μ) = true) :
    isDecimatedLink4 s (x, ν) = false ∧
    isDecimatedLink4 s (stepSite4 x ν, μ) = false ∧
    isDecimatedLink4 s (stepSite4 x μ, ν) = false ∧
    isDecimatedLink4 s (backSite4 x ν, ν) = false ∧
    isDecimatedLink4 s (backSite4 x ν, μ) = false ∧
    isDecimatedLink4 s (stepSite4 (backSite4 x ν) μ, ν) = false := by
  have hfwd := isDecimatedLink4_plaq_unique hL hT s x hμν
  rw [hdec] at hfwd
  have hbwd := isDecimatedLink4_plaq_unique hL hT s (backSite4 x ν) hμν
  rw [stepSite4_backSite4 x ν, hdec] at hbwd
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (cases h : isDecimatedLink4 s _ <;> [rfl; (simp only [h, ↓reduceIte] at hfwd hbwd; omega)])

/-- Measurable equivalence splitting `Config4 (2 * L) (2 * T)` into decimated and remaining links. -/
def splitDecEquiv4 {L T : ℕ} (s : Shift4) :
    Config4 (2 * L) (2 * T) ≃ᵐ (DecLink4 s L T → SU2) × (RemLink4 s L T → SU2) :=
  MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Link4 (2 * L) (2 * T) => SU2)
    (fun e => isDecimatedLink4 s e = true)

/-- Merge a decimated configuration `uD` and remaining configuration `uR` into `Config4 (2 * L) (2 * T)`. -/
def mergeDec4 {L T : ℕ} (s : Shift4)
    (uD : DecLink4 s L T → SU2) (uR : RemLink4 s L T → SU2) : Config4 (2 * L) (2 * T) :=
  (splitDecEquiv4 s).symm (uD, uR)

lemma mergeDec4_apply_dec {L T : ℕ} (s : Shift4)
    (uD : DecLink4 s L T → SU2) (uR : RemLink4 s L T → SU2) (e : DecLink4 s L T) :
    mergeDec4 s uD uR e.1 = uD e := by
  simp [mergeDec4, splitDecEquiv4, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, e.2]

lemma mergeDec4_apply_rem {L T : ℕ} (s : Shift4)
    (uD : DecLink4 s L T → SU2) (uR : RemLink4 s L T → SU2) (e : RemLink4 s L T) :
    mergeDec4 s uD uR e.1 = uR e := by
  simp [mergeDec4, splitDecEquiv4, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, e.2]

lemma mergeDec4_apply_false {L T : ℕ} (s : Shift4)
    (uD : DecLink4 s L T → SU2) (uR : RemLink4 s L T → SU2)
    {e : Link4 (2 * L) (2 * T)} (he : isDecimatedLink4 s e = false) :
    mergeDec4 s uD uR e = uR ⟨e, by simp [he]⟩ :=
  mergeDec4_apply_rem s uD uR ⟨e, by simp [he]⟩

/-- Exact Haar product measure preservation under `splitDecEquiv4`. -/
theorem measurePreserving_splitDecEquiv4 {L T : ℕ} (s : Shift4) :
    MeasurePreserving (splitDecEquiv4 (L := L) (T := T) s)
      (piHaar (Link4 (2 * L) (2 * T)))
      ((piHaar (DecLink4 s L T)).prod (piHaar (RemLink4 s L T))) :=
  MeasureTheory.measurePreserving_piEquivPiSubtypeProd
    (fun _ : Link4 (2 * L) (2 * T) => su2Haar) (fun e => isDecimatedLink4 s e = true)

/-- Staple sum around a decimated link `e : DecLink4 s L T` as a function ONLY of remaining links `uR`. -/
def decStapleSum4 {L T : ℕ} [NeZero (2 * L)] [NeZero (2 * T)] (s : Shift4)
    (uR : RemLink4 s L T → SU2) (e : DecLink4 s L T) : Fin 4 → ℝ :=
  stapleSum4 (mergeDec4 s (fun _ => 1) uR) e.1

lemma stapleSum4_mergeDec4_eq_decStapleSum4 {L T : ℕ} (hL : 1 ≤ L) (hT : 1 ≤ T)
    [NeZero (2 * L)] [NeZero (2 * T)] (s : Shift4)
    (uD : DecLink4 s L T → SU2) (uR : RemLink4 s L T → SU2) (e : DecLink4 s L T) :
    stapleSum4 (mergeDec4 s uD uR) e.1 = decStapleSum4 s uR e := by
  funext k; unfold decStapleSum4 stapleSum4
  refine Finset.sum_congr rfl fun ν hν => ?_
  have hne : e.1.2 ≠ ν := (Finset.mem_filter.mp hν).2.symm
  rcases not_isDecimatedLink4_of_dec_staple hL hT s hne e.2 with ⟨h1, h2, h3, h4, h5, h6⟩
  unfold fwdStaple4 bwdStaple4
  simp only [mergeDec4_apply_false s _ uR h1, mergeDec4_apply_false s _ uR h2,
    mergeDec4_apply_false s _ uR h3, mergeDec4_apply_false s _ uR h4,
    mergeDec4_apply_false s _ uR h5, mergeDec4_apply_false s _ uR h6]

lemma continuous_decStapleSum4_coord {L T : ℕ} [NeZero (2 * L)] [NeZero (2 * T)]
    (s : Shift4) (e : DecLink4 s L T) (k : Fin 4) :
    Continuous (fun uR : RemLink4 s L T → SU2 => decStapleSum4 s uR e k) := by
  unfold decStapleSum4
  have hmerge : Continuous (fun uR : RemLink4 s L T → SU2 => mergeDec4 s (fun _ => 1) uR) :=
    continuous_pi fun l => by
      by_cases h : isDecimatedLink4 s l = true
      · have heq : (fun uR : RemLink4 s L T → SU2 => mergeDec4 s (fun _ => 1) uR l) = fun _ => 1 :=
          funext fun uR => mergeDec4_apply_dec s (fun _ => 1) uR ⟨l, h⟩
        rw [heq]; exact continuous_const
      · have heq : (fun uR : RemLink4 s L T → SU2 => mergeDec4 s (fun _ => 1) uR l) = fun uR => uR ⟨l, h⟩ :=
          funext fun uR => mergeDec4_apply_rem s (fun _ => 1) uR ⟨l, h⟩
        rw [heq]; exact continuous_apply _
  exact (continuous_stapleSum4_coord e.1 k).comp hmerge

/-- **Exact Independent-Set Factorization of the Literal 4D Wilson Action:**
`wilsonAction4 β (mergeDec4 s uD uR) = ∑ e : DecLink4 s L T, qdot (uD e).1 (β • decStapleSum4 s uR e)`. -/
theorem wilsonAction4_eq_sum_decimated {L T : ℕ} (hL : 1 ≤ L) (hT : 1 ≤ T)
    [NeZero (2 * L)] [NeZero (2 * T)] (s : Shift4) (β : ℝ)
    (uD : DecLink4 s L T → SU2) (uR : RemLink4 s L T → SU2) :
    wilsonAction4 β (mergeDec4 s uD uR) =
      ∑ e : DecLink4 s L T, qdot (uD e).1 (fun k => β * decStapleSum4 s uR e k) := by
  set U : Config4 (2 * L) (2 * T) := mergeDec4 s uD uR
  -- First prove ∑ e : DecLink4, linkPlaqSum4 U e.1 = wilsonAction4 1 U
  have hsum1 : ∑ e : DecLink4 s L T, linkPlaqSum4 U e.1 = wilsonAction4 1 U := by
    have hlink : ∀ e : Link4 (2 * L) (2 * T),
        linkPlaqSum4 U e =
          ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => ν ≠ e.2),
            (SU2.normTrace (plaquetteHol4 U e.1 e.2 ν) +
              SU2.normTrace (plaquetteHol4 U (backSite4 e.1 ν) e.2 ν)) := fun e => by
      unfold linkPlaqSum4 stapleSum4
      rw [qdot_sum_right]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [qdot_add_right, qdot_fwdStaple4, qdot_bwdStaple4]
    have hsub : ∑ e : DecLink4 s L T, linkPlaqSum4 U e.1 =
        ∑ e : Link4 (2 * L) (2 * T), if isDecimatedLink4 s e = true then linkPlaqSum4 U e else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun (e : DecLink4 s L T) _ => e.1)
        (fun e _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun e he => ⟨⟨e, (Finset.mem_filter.mp he).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    rw [hsub]
    simp_rw [hlink]
    -- Wait: write the indicator as Real factor `ind e : ℝ := if isDecimatedLink4 s e then 1 else 0`
    have hind_eq : ∀ e : Link4 (2 * L) (2 * T),
        (if isDecimatedLink4 s e = true then
          ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => ν ≠ e.2),
            (SU2.normTrace (plaquetteHol4 U e.1 e.2 ν) +
              SU2.normTrace (plaquetteHol4 U (backSite4 e.1 ν) e.2 ν)) else 0) =
        ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => ν ≠ e.2),
          ((if isDecimatedLink4 s e then (1 : ℝ) else 0) * SU2.normTrace (plaquetteHol4 U e.1 e.2 ν) +
           (if isDecimatedLink4 s e then (1 : ℝ) else 0) * SU2.normTrace (plaquetteHol4 U (backSite4 e.1 ν) e.2 ν)) := by
      intro e; split_ifs <;> simp
    simp_rw [hind_eq]
    rw [Fintype.sum_prod_type]
    have hswap :
        (∑ x : Site4 (2 * L) (2 * T), ∑ μ : Fin 4,
          ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => ν ≠ μ),
            ((if isDecimatedLink4 s (x, μ) then (1 : ℝ) else 0) * SU2.normTrace (plaquetteHol4 U x μ ν) +
             (if isDecimatedLink4 s (x, μ) then (1 : ℝ) else 0) * SU2.normTrace (plaquetteHol4 U (backSite4 x ν) μ ν))) =
        ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => ν ≠ μ),
          ∑ x : Site4 (2 * L) (2 * T),
            ((if isDecimatedLink4 s (x, μ) then (1 : ℝ) else 0) * SU2.normTrace (plaquetteHol4 U x μ ν) +
             (if isDecimatedLink4 s (x, μ) then (1 : ℝ) else 0) * SU2.normTrace (plaquetteHol4 U (backSite4 x ν) μ ν)) := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hswap]
    -- Re-index the backward term `x ↦ stepSite4 x ν`!
    have hshift : ∀ (μ ν : Fin 4),
        (∑ x : Site4 (2 * L) (2 * T),
          ((if isDecimatedLink4 s (x, μ) then (1 : ℝ) else 0) * SU2.normTrace (plaquetteHol4 U x μ ν) +
           (if isDecimatedLink4 s (x, μ) then (1 : ℝ) else 0) * SU2.normTrace (plaquetteHol4 U (backSite4 x ν) μ ν))) =
        ∑ x : Site4 (2 * L) (2 * T),
          ((if isDecimatedLink4 s (x, μ) then (1 : ℝ) else 0) +
           (if isDecimatedLink4 s (stepSite4 x ν, μ) then (1 : ℝ) else 0)) *
          SU2.normTrace (plaquetteHol4 U x μ ν) := fun μ ν => by
      rw [Finset.sum_add_distrib]
      have hre : (∑ x : Site4 (2 * L) (2 * T),
            (if isDecimatedLink4 s (x, μ) then (1 : ℝ) else 0) *
            SU2.normTrace (plaquetteHol4 U (backSite4 x ν) μ ν)) =
          ∑ x : Site4 (2 * L) (2 * T),
            (if isDecimatedLink4 s (stepSite4 x ν, μ) then (1 : ℝ) else 0) *
            SU2.normTrace (plaquetteHol4 U x μ ν) := by
        let eν : Site4 (2 * L) (2 * T) ≃ Site4 (2 * L) (2 * T) :=
          ⟨fun x => stepSite4 x ν, fun x => backSite4 x ν,
            fun x => backSite4_stepSite4 x ν, fun x => stepSite4_backSite4 x ν⟩
        rw [← Equiv.sum_comp eν]
        exact Finset.sum_congr rfl fun x _ => by simp [eν, backSite4_stepSite4]
      rw [hre, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    simp_rw [hshift]
    -- Combine `(μ, ν)` with `(ν, μ)` into `plaqPairs4` (`μ < ν`)!
    have hnorm_symm : ∀ (x : Site4 (2 * L) (2 * T)) (μ ν : Fin 4),
        SU2.normTrace (plaquetteHol4 U x ν μ) = SU2.normTrace (plaquetteHol4 U x μ ν) := fun x μ ν => by
      rw [← SU2.normTrace_inv]; congr 1; unfold plaquetteHol4; group
    have hpair :
        (∑ μ : Fin 4, ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => ν ≠ μ),
          ∑ x : Site4 (2 * L) (2 * T),
            ((if isDecimatedLink4 s (x, μ) then (1 : ℝ) else 0) +
             (if isDecimatedLink4 s (stepSite4 x ν, μ) then (1 : ℝ) else 0)) *
            SU2.normTrace (plaquetteHol4 U x μ ν)) =
        ∑ x : Site4 (2 * L) (2 * T), ∑ p ∈ plaqPairs4,
          (((if isDecimatedLink4 s (x, p.1) then (1 : ℝ) else 0) +
            (if isDecimatedLink4 s (stepSite4 x p.1, p.2) then (1 : ℝ) else 0) +
            (if isDecimatedLink4 s (stepSite4 x p.2, p.1) then (1 : ℝ) else 0) +
            (if isDecimatedLink4 s (x, p.2) then (1 : ℝ) else 0)) *
            SU2.normTrace (plaquetteHol4 U x p.1 p.2)) := by
      -- Pull `∑ x` to the outside, then expand the finite sum over `Fin 4`!
      trans (∑ x : Site4 (2 * L) (2 * T), ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => ν ≠ μ),
          ((if isDecimatedLink4 s (x, μ) then (1 : ℝ) else 0) +
           (if isDecimatedLink4 s (stepSite4 x ν, μ) then (1 : ℝ) else 0)) *
          SU2.normTrace (plaquetteHol4 U x μ ν))
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun μ _ => Finset.sum_comm
      refine Finset.sum_congr rfl fun x _ => ?_
      have hP : plaqPairs4 = {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} := by decide
      have hf0 : Finset.univ.filter (fun ν : Fin 4 => ν ≠ 0) = {1, 2, 3} := by decide
      have hf1 : Finset.univ.filter (fun ν : Fin 4 => ν ≠ 1) = {0, 2, 3} := by decide
      have hf2 : Finset.univ.filter (fun ν : Fin 4 => ν ≠ 2) = {0, 1, 3} := by decide
      have hf3 : Finset.univ.filter (fun ν : Fin 4 => ν ≠ 3) = {0, 1, 2} := by decide
      rw [hP, Fin.sum_univ_four, hf0, hf1, hf2, hf3]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        Prod.mk.injEq, Fin.reduceEq, and_self, or_self, not_false_eq_true, and_false, false_and]
      rw [hnorm_symm x 0 1, hnorm_symm x 0 2, hnorm_symm x 0 3,
          hnorm_symm x 1 2, hnorm_symm x 1 3, hnorm_symm x 2 3]
      ring
    rw [hpair]; unfold wilsonAction4; rw [one_mul]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun p hp => ?_
    have hne : p.1 ≠ p.2 := ne_of_lt (Finset.mem_filter.mp hp).2
    have h1 := isDecimatedLink4_plaq_unique hL hT s x hne
    have h1r : (if isDecimatedLink4 s (x, p.1) then (1 : ℝ) else 0) +
        (if isDecimatedLink4 s (stepSite4 x p.1, p.2) then (1 : ℝ) else 0) +
        (if isDecimatedLink4 s (stepSite4 x p.2, p.1) then (1 : ℝ) else 0) +
        (if isDecimatedLink4 s (x, p.2) then (1 : ℝ) else 0) = 1 := by
      have : ((if isDecimatedLink4 s (x, p.1) then (1 : ℕ) else 0) +
          (if isDecimatedLink4 s (stepSite4 x p.1, p.2) then 1 else 0) +
          (if isDecimatedLink4 s (stepSite4 x p.2, p.1) then 1 else 0) +
          (if isDecimatedLink4 s (x, p.2) then 1 else 0) : ℝ) = (1 : ℕ) := by exact_mod_cast h1
      simpa only [Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using this
    rw [h1r, one_mul]
  have hscale : wilsonAction4 β U = β * wilsonAction4 1 U := by unfold wilsonAction4; ring
  rw [hscale, ← hsum1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  unfold linkPlaqSum4
  dsimp only [U]
  rw [mergeDec4_apply_dec s uD uR e, stapleSum4_mergeDec4_eq_decStapleSum4 hL hT s uD uR e]
  unfold qdot; ring

/-- Exact effective action on `RemLink4 s L T → SU2` after integrating out `DecLink4 s L T`. -/
def decimatedAction4 {L T : ℕ} [NeZero (2 * L)] [NeZero (2 * T)]
    (s : Shift4) (β : ℝ) (uR : RemLink4 s L T → SU2) : ℝ :=
  ∑ e : DecLink4 s L T, Real.log (su2Z (fun k => β * decStapleSum4 s uR e k))

lemma su2Z_pos_local (V : Fin 4 → ℝ) : 0 < su2Z V := by
  unfold su2Z
  have hM : ∀ u : SU2, Real.exp (-Real.sqrt (qnormSq V)) ≤ Real.exp (qdot u.1 V) := fun u => by
    apply Real.exp_le_exp.mpr
    have hcs := qdot_sq_le u.1 V
    rw [qnormSq_su2, one_mul] at hcs
    have hsq : qdot u.1 V ^ 2 ≤ Real.sqrt (qnormSq V) ^ 2 := by rwa [Real.sq_sqrt (qnormSq_nonneg V)]
    have habs : |qdot u.1 V| ≤ Real.sqrt (qnormSq V) := by
      have h := sq_le_sq.mp hsq; rwa [abs_of_nonneg (Real.sqrt_nonneg _)] at h
    linarith [neg_abs_le (qdot u.1 V)]
  have hle : Real.exp (-Real.sqrt (qnormSq V)) ≤ ∫ u : SU2, Real.exp (qdot u.1 V) ∂su2Haar := by
    calc Real.exp (-Real.sqrt (qnormSq V))
        = ∫ _u : SU2, Real.exp (-Real.sqrt (qnormSq V)) ∂su2Haar := by simp [integral_const]
      _ ≤ ∫ u : SU2, Real.exp (qdot u.1 V) ∂su2Haar :=
          integral_mono (integrable_const _)
            ((continuous_qdot_su2 V).rexp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hM
  exact lt_of_lt_of_le (Real.exp_pos _) hle

lemma continuous_su2Z_of_continuous {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {V : X → Fin 4 → ℝ} (hV : ∀ k, Continuous (fun x => V x k)) :
    Continuous (fun x => su2Z (V x)) := by
  unfold su2Z
  rw [continuous_iff_continuousAt]; intro x₀
  have hdot_cont : Continuous (fun p : X × SU2 => Real.exp (qdot p.2.1 (V p.1))) := by
    have hq : Continuous (fun p : X × SU2 => qdot p.2.1 (V p.1)) := by
      unfold qdot
      exact (((((continuous_su2_coord 0).comp continuous_snd).mul ((hV 0).comp continuous_fst)).add
        (((continuous_su2_coord 1).comp continuous_snd).mul ((hV 1).comp continuous_fst))).add
        (((continuous_su2_coord 2).comp continuous_snd).mul ((hV 2).comp continuous_fst))).add
        (((continuous_su2_coord 3).comp continuous_snd).mul ((hV 3).comp continuous_fst))
    exact hq.rexp
  -- Neighborhood where |V x k| ≤ |V x₀ k| + 1
  have hnhds : ∀ᶠ x in 𝓝 x₀, ∀ k : Fin 4, |V x k| ≤ |V x₀ k| + 1 := by
    have h1 : ∀ k : Fin 4, ∀ᶠ x in 𝓝 x₀, |V x k| ≤ |V x₀ k| + 1 := fun k => by
      have hc := ((hV k).abs.continuousAt (x := x₀)).eventually (Iio_mem_nhds (by linarith : |V x₀ k| < |V x₀ k| + 1))
      exact hc.mono fun x hx => le_of_lt hx
    filter_upwards [h1 0, h1 1, h1 2, h1 3] with x h0 h1' h2 h3 k
    fin_cases k <;> assumption
  set R0 : ℝ := (|V x₀ 0| + 1) + (|V x₀ 1| + 1) + (|V x₀ 2| + 1) + (|V x₀ 3| + 1)
  refine continuousAt_of_dominated (bound := fun _ : SU2 => Real.exp R0)
    (Eventually.of_forall fun x => (continuous_qdot_su2 (V x)).rexp.aestronglyMeasurable)
    (hnhds.mono fun x hx => Eventually.of_forall fun u => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      apply Real.exp_le_exp.mpr
      have hb := fun k => mul_le_mul (SU2.abs_coord_le_one u k) (hx k) (abs_nonneg _) zero_le_one
      have h0 := hb 0; have h1' := hb 1; have h2 := hb 2; have h3 := hb 3
      rw [← abs_mul] at h0 h1' h2 h3
      unfold qdot; dsimp only [R0]
      linarith [le_abs_self (u.1 0 * V x 0), le_abs_self (u.1 1 * V x 1),
        le_abs_self (u.1 2 * V x 2), le_abs_self (u.1 3 * V x 3)])
    (integrable_const _)
    (Eventually.of_forall fun u => (hdot_cont.comp (continuous_id.prodMk (continuous_const (y := u)))).continuousAt)

lemma continuous_decimatedAction4 {L T : ℕ} [NeZero (2 * L)] [NeZero (2 * T)]
    (s : Shift4) (β : ℝ) : Continuous (decimatedAction4 (L := L) (T := T) s β) := by
  unfold decimatedAction4
  refine continuous_finset_sum' _ fun e _ => ?_
  refine (continuous_su2Z_of_continuous fun k => continuous_const.mul (continuous_decStapleSum4_coord s e k)).log
    fun uR => (su2Z_pos_local _).ne'

/-- **Exact Boltzmann-Weight Decimation Integral Identity:**
For every continuous observable `F : (RemLink4 s L T → SU2) → ℝ`, integrating `F (uR) * exp(S_W)`
over all 4D links equals integrating `F (uR) * exp(decimatedAction4 s β uR)` over remaining links! -/
theorem integral_wilsonWeight4_exact_decimation {L T : ℕ} (hL : 1 ≤ L) (hT : 1 ≤ T)
    [NeZero (2 * L)] [NeZero (2 * T)] (s : Shift4) (β : ℝ)
    {F : (RemLink4 s L T → SU2) → ℝ} (hF : Continuous F) :
    ∫ U : Config4 (2 * L) (2 * T),
      F (fun e : RemLink4 s L T => U e.1) * Real.exp (wilsonAction4 β U) ∂piHaar (Link4 (2 * L) (2 * T)) =
    ∫ uR : RemLink4 s L T → SU2,
      F uR * Real.exp (decimatedAction4 s β uR) ∂piHaar (RemLink4 s L T) := by
  have hmp := measurePreserving_splitDecEquiv4 (L := L) (T := T) s
  let G : (DecLink4 s L T → SU2) × (RemLink4 s L T → SU2) → ℝ :=
    fun p => F p.2 * Real.exp (wilsonAction4 β (mergeDec4 s p.1 p.2))
  have hcomp : (fun U : Config4 (2 * L) (2 * T) =>
      F (fun e : RemLink4 s L T => U e.1) * Real.exp (wilsonAction4 β U)) =
      fun U => G (splitDecEquiv4 s U) := by
    funext U; dsimp only [G, mergeDec4]
    rw [(splitDecEquiv4 s).symm_apply_apply U]; rfl
  rw [hcomp, hmp.integral_comp' (g := G)]
  have hG_cont : Continuous G := by
    dsimp only [G]
    have hmerge : Continuous (fun p : (DecLink4 s L T → SU2) × (RemLink4 s L T → SU2) => mergeDec4 s p.1 p.2) :=
      continuous_pi fun l => by
        by_cases h : isDecimatedLink4 s l = true
        · have heq : (fun p : (DecLink4 s L T → SU2) × (RemLink4 s L T → SU2) => mergeDec4 s p.1 p.2 l) =
              fun p => p.1 ⟨l, h⟩ := funext fun p => mergeDec4_apply_dec s p.1 p.2 ⟨l, h⟩
          rw [heq]; exact (continuous_apply _).comp continuous_fst
        · have heq : (fun p : (DecLink4 s L T → SU2) × (RemLink4 s L T → SU2) => mergeDec4 s p.1 p.2 l) =
              fun p => p.2 ⟨l, h⟩ := funext fun p => mergeDec4_apply_rem s p.1 p.2 ⟨l, h⟩
          rw [heq]; exact (continuous_apply _).comp continuous_snd
    exact (hF.comp continuous_snd).mul (((continuous_wilsonAction4 β).comp hmerge).rexp)
  have hG_int : Integrable G ((piHaar (DecLink4 s L T)).prod (piHaar (RemLink4 s L T))) :=
    hG_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [MeasureTheory.integral_prod_symm G hG_int]
  refine integral_congr_ae (Eventually.of_forall fun uR => ?_)
  dsimp only [G]
  simp_rw [wilsonAction4_eq_sum_decimated hL hT s β, Real.exp_sum, integral_const_mul]
  congr 1
  rw [show piHaar (DecLink4 s L T) = Measure.pi (fun _ : DecLink4 s L T => su2Haar) from rfl]
  rw [MeasureTheory.integral_fintype_prod_eq_prod
    (f := fun (e : DecLink4 s L T) (u : SU2) => Real.exp (qdot u.1 (fun k => β * decStapleSum4 s uR e k)))]
  unfold decimatedAction4
  rw [Real.exp_sum]
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [Real.exp_log (su2Z_pos_local _)]; rfl

/-- Exact partition-function equality under 4D perfect decimation. -/
theorem wilsonPartition4_exact_decimation {L T : ℕ} (hL : 1 ≤ L) (hT : 1 ≤ T)
    [NeZero (2 * L)] [NeZero (2 * T)] (s : Shift4) (β : ℝ) :
    wilsonPartition4 (2 * L) (2 * T) β = gibbsPartition (decimatedAction4 (L := L) (T := T) s β) := by
  have h := integral_wilsonWeight4_exact_decimation hL hT s β (F := fun _ => (1 : ℝ)) continuous_const
  simpa [wilsonPartition4, wilsonWeight4, configHaar4, gibbsPartition, gibbsWeight] using h

/-- Exact expectation equality under 4D perfect decimation. -/
theorem wilsonExpect4_exact_decimation {L T : ℕ} (hL : 1 ≤ L) (hT : 1 ≤ T)
    [NeZero (2 * L)] [NeZero (2 * T)] (s : Shift4) (β : ℝ)
    {F : (RemLink4 s L T → SU2) → ℝ} (hF : Continuous F) :
    wilsonExpect4 (2 * L) (2 * T) β (fun U => F (fun e : RemLink4 s L T => U e.1)) =
      gibbsExpect (decimatedAction4 (L := L) (T := T) s β) F := by
  unfold wilsonExpect4 gibbsExpect
  rw [wilsonPartition4_exact_decimation hL hT s β]
  congr 1
  exact integral_wilsonWeight4_exact_decimation hL hT s β hF

/-- Exact covariance equality under 4D perfect decimation. -/
theorem wilsonCov4_exact_decimation {L T : ℕ} (hL : 1 ≤ L) (hT : 1 ≤ T)
    [NeZero (2 * L)] [NeZero (2 * T)] (s : Shift4) (β : ℝ)
    {F G : (RemLink4 s L T → SU2) → ℝ} (hF : Continuous F) (hG : Continuous G) :
    wilsonCov4 (2 * L) (2 * T) β
        (fun U => F (fun e : RemLink4 s L T => U e.1))
        (fun U => G (fun e : RemLink4 s L T => U e.1)) =
      gibbsCov (decimatedAction4 (L := L) (T := T) s β) F G := by
  unfold wilsonCov4 gibbsCov
  dsimp only
  have hFG : Continuous (fun uR : RemLink4 s L T → SU2 => F uR * G uR) := hF.mul hG
  rw [wilsonExpect4_exact_decimation hL hT s β hFG,
      wilsonExpect4_exact_decimation hL hT s β hF,
      wilsonExpect4_exact_decimation hL hT s β hG]

/-- **Explicit 3-Line Polyakov Avoidance:**
For ANY two spatial sites `x, y`, there is an explicit shift `s : Shift4` such that EVERY timelike
link in BOTH `polyakovLoop4 U x` and `polyakovLoop4 U y` lies in `RemLink4 s L T`! -/
theorem exists_shift_avoiding_polyakov {L T : ℕ}
    (x y : Fin (2 * L) × Fin (2 * L) × Fin (2 * L)) :
    ∃ s : Shift4, ∀ t : Fin (2 * T),
      isDecimatedLink4 s ((x.1, x.2.1, x.2.2, t), 3) = false ∧
      isDecimatedLink4 s ((y.1, y.2.1, y.2.2, t), 3) = false := by
  let a : Fin 2 := ⟨(x.1.val + x.2.2.val + 1) % 2, Nat.mod_lt _ (by omega)⟩
  let b : Fin 2 := ⟨(y.2.1.val + y.2.2.val + 1) % 2, Nat.mod_lt _ (by omega)⟩
  refine ⟨(a, b, 0, 0), fun t => ⟨?_, ?_⟩⟩
  · simp only [isDecimatedLink4, isDecBits4, siteParity4, a, b, Fin.val_zero, add_zero, decide_eq_false_iff_not]
    rintro ⟨h1, h2⟩
    have h13 : (x.1.val + (x.1.val + x.2.2.val + 1) % 2) % 2 = x.2.2.val % 2 := by
      have := congrArg Fin.val (h1.trans h2); exact this
    omega
  · simp only [isDecimatedLink4, isDecBits4, siteParity4, a, b, Fin.val_zero, add_zero, decide_eq_false_iff_not]
    rintro ⟨_, h2⟩
    have h23 : (y.2.1.val + (y.2.1.val + y.2.2.val + 1) % 2) % 2 = y.2.2.val % 2 := by
      have := congrArg Fin.val h2; exact this
    omega

end ExactDecimation4D

/-! ## Part 2: Zero-Bessel `log su2Z` Concavity (`-(1/64) ≤ ψ'' ≤ 0`) & Holley–Stroock Contraction -/

section LogZConcavityAndHolleyStroock

private lemma su2Mean_zero_eq_zero : su2Mean 0 = 0 := by
  unfold su2Mean su2Expect su2Z
  have hzero : (fun k : Fin 4 => (0 : ℝ) * e0Vec k) = fun _ => 0 := by funext k; simp
  have hq : ∀ u : SU2, qdot u.1 (fun k : Fin 4 => (0 : ℝ) * e0Vec k) = 0 := fun u => by
    unfold qdot; simp
  simp_rw [hq, Real.exp_zero, mul_one, integral_const, probReal_univ, one_smul, div_one]
  let neg1 : SU2 := ⟨![-1, 0, 0, 0], by norm_num⟩
  have hmul := integral_su2Haar_mul_left neg1 (fun u : SU2 => u.1 0)
  have hneg : ∀ u : SU2, (neg1 * u).1 0 = -(u.1 0) := fun u => by
    change SU2.qmul neg1.1 u.1 0 = -(u.1 0)
    simp [neg1, SU2.qmul]
  simp_rw [hneg, integral_neg] at hmul
  linarith

/-- Elementary Mean Value Theorem bound `|f x - f y| ≤ M * |x - y|` on `[a, b]`. -/
private lemma mvt_abs_sub_le {a b M : ℝ} (hab : a ≤ b) {f f' : ℝ → ℝ}
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t) (hbd : ∀ t ∈ Icc a b, |f' t| ≤ M)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    |f x - f y| ≤ M * |x - y| := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hbd a (left_mem_Icc.mpr hab))
  have h1 : ∀ u v : ℝ, u ∈ Icc a b → v ∈ Icc a b → u ≤ v → |f v - f u| ≤ M * (v - u) := by
    intro u v hu hv huv
    rcases huv.eq_or_lt with rfl | hlt
    · simp
    · have hcont : ContinuousOn f (Icc u v) := fun t ht =>
        (hf t ⟨hu.1.trans ht.1, ht.2.trans hv.2⟩).continuousAt.continuousWithinAt
      have hdiff : DifferentiableOn ℝ f (Ioo u v) := fun t ht =>
        (hf t ⟨hu.1.trans ht.1.le, ht.2.le.trans hv.2⟩).differentiableAt.differentiableWithinAt
      obtain ⟨c, hc, hceq⟩ := exists_deriv_eq_slope f hlt hcont hdiff
      have hc_mem : c ∈ Icc a b := ⟨hu.1.trans hc.1.le, hc.2.le.trans hv.2⟩
      have hderiv_c : deriv f c = f' c := (hf c hc_mem).deriv
      rw [hderiv_c, eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hceq
      rw [← hceq, abs_mul, abs_of_pos (sub_pos.mpr hlt)]
      exact mul_le_mul_of_nonneg_right (hbd c hc_mem) (sub_nonneg.mpr huv)
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm (f x) (f y), abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact h1 x y hx hy hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact h1 y x hy hx hyx

/-- **All-$r$ Upper Slope Bound (`su2Mean r ≤ r / 4`):**
Follows in 5 lines from `su2Mean 0 = 0` and `su2Mean' r = su2Var (r • e0) (u ↦ u₀) ≤ 1 / 4`! -/
theorem su2Mean_le_quarter_mul {r : ℝ} (hr : 0 ≤ r) : su2Mean r ≤ r / 4 := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp [su2Mean_zero_eq_zero]
  · have hcont : ContinuousOn su2Mean (Icc 0 r) := by
      have hV : Continuous (fun t : ℝ => su2Z (fun k => t * e0Vec k)) :=
        continuous_su2Z_of_continuous fun k => continuous_id.mul continuous_const
      have hnum : Continuous (fun t : ℝ => ∫ u : SU2, u.1 0 * Real.exp (qdot u.1 (fun k => t * e0Vec k)) ∂su2Haar) := by
        rw [continuous_iff_continuousAt]; intro t₀
        refine continuousAt_of_dominated (bound := fun _ : SU2 => Real.exp (|t₀| + 1))
          (Eventually.of_forall fun t =>
            ((continuous_su2_coord 0).mul (continuous_qdot_su2 _).rexp).aestronglyMeasurable)
          (Filter.Eventually.mono (Metric.ball_mem_nhds t₀ one_pos) fun t ht => Eventually.of_forall fun u => by
            rw [Real.dist_eq] at ht
            have ht_le : |t| ≤ |t₀| + 1 := by linarith [abs_sub_abs_le_abs_sub t t₀]
            have hdot : qdot u.1 (fun k => t * e0Vec k) = t * u.1 0 := by unfold qdot e0Vec; simp; ring
            rw [Real.norm_eq_abs, hdot, abs_mul, abs_of_pos (Real.exp_pos _)]
            calc |u.1 0| * Real.exp (t * u.1 0) ≤ 1 * Real.exp (|t| * 1) :=
                  mul_le_mul (SU2.abs_coord_le_one u 0)
                    (Real.exp_le_exp.mpr ((le_abs_self _).trans (by
                      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (SU2.abs_coord_le_one u 0) (abs_nonneg t))))
                    (Real.exp_pos _).le zero_le_one
              _ ≤ Real.exp (|t₀| + 1) := by rw [one_mul, mul_one]; exact Real.exp_le_exp.mpr ht_le)
          (integrable_const _)
          (Eventually.of_forall fun u => by
            have hq : Continuous (fun t : ℝ => qdot u.1 (fun k => t * e0Vec k)) := by
              unfold qdot e0Vec; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
                mul_one, mul_zero, add_zero]
              exact continuous_const.mul continuous_id
            exact (continuous_const.mul hq.rexp).continuousAt)
      exact (hnum.div hV fun t => (su2Z_pos_local _).ne').continuousOn
    have hdiff : DifferentiableOn ℝ su2Mean (Ioo 0 r) := fun t ht =>
      (su2Mean_hasDerivAt_riccati ht.1).1.differentiableAt.differentiableWithinAt
    obtain ⟨c, hc, hceq⟩ := exists_deriv_eq_slope su2Mean hr_pos hcont hdiff
    have hric := su2Mean_hasDerivAt_riccati hc.1
    have hdc : deriv su2Mean c = su2Var (fun k => c * e0Vec k) (fun u => u.1 0) := hric.1.deriv
    have hvar_le : su2Var (fun k => c * e0Vec k) (fun u => u.1 0) ≤ 1 / 4 := by
      have h := su2_boltzmann_directional_var_le_quarter (fun k => c * e0Vec k) e0Vec
      have hq : (fun u : SU2 => qdot u.1 e0Vec) = fun u => u.1 0 := funext fun u => by
        unfold qdot e0Vec; simp
      have hn : qnormSq e0Vec = 1 := by unfold qnormSq qdot e0Vec; norm_num
      rw [hq, hn, mul_one] at h; exact h
    rw [hdc, su2Mean_zero_eq_zero, sub_zero, sub_zero, eq_div_iff hr_pos.ne'] at hceq
    nlinarith

/-- **Exact All-$r$ Concave Lower Barrier (`w(r) = r / (√(r² + 4) + 2) ≤ su2Mean r`):**
Proved directly from `su2Mean_ge_of_riccati_subsolution` — gives `1 ≤ u(r)² + 4 u(r) / r` for ALL `r > 0`! -/
theorem su2Mean_ge_concave_barrier {r : ℝ} (hr : 0 ≤ r) :
    r / (Real.sqrt (r ^ 2 + 4) + 2) ≤ su2Mean r := by
  let v : ℝ → ℝ := fun x => x / (Real.sqrt (x ^ 2 + 4) + 2)
  let v' : ℝ → ℝ := fun x => 2 / (Real.sqrt (x ^ 2 + 4) * (Real.sqrt (x ^ 2 + 4) + 2))
  refine su2Mean_ge_of_riccati_subsolution le_rfl v v' ?_ ?_ ?_ ?_ ?_ r hr
  · exact (continuous_id.div (((continuous_id.pow 2).add continuous_const).sqrt.add continuous_const)
      fun x => ne_of_gt (by show 0 < Real.sqrt (x ^ 2 + 4) + 2; linarith [Real.sqrt_nonneg (x ^ 2 + 4)])).continuousOn
  · intro x hx; dsimp only [v]; positivity
  · dsimp only [v]; rw [zero_div, su2Mean_zero_eq_zero]
  · intro x hx
    set s := Real.sqrt (x ^ 2 + 4)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
    have hs_sq : s ^ 2 = x ^ 2 + 4 := Real.sq_sqrt (by positivity)
    have hden_pos : 0 < s + 2 := by positivity
    have hs_d : HasDerivAt (fun t => Real.sqrt (t ^ 2 + 4) + 2) (x / s) x := by
      have h1 : HasDerivAt (fun t => t ^ 2 + 4) (2 * x) x := by
        simpa using ((hasDerivAt_id x).pow 2).add_const 4
      have h2 := (h1.sqrt (by positivity : x ^ 2 + 4 ≠ 0)).add_const 2
      have hval : 2 * x / (2 * Real.sqrt (x ^ 2 + 4)) = x / s := by
        dsimp only [s]; field_simp [hs_pos.ne']
      rwa [hval] at h2
    have hid : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
    have hdiv := hid.div hs_d hden_pos.ne'
    have hval : (1 * (Real.sqrt (x ^ 2 + 4) + 2) - x * (x / s)) / (Real.sqrt (x ^ 2 + 4) + 2) ^ 2 = v' x := by
      change (1 * (s + 2) - x * (x / s)) / (s + 2) ^ 2 = 2 / (s * (s + 2))
      field_simp [hs_pos.ne', hden_pos.ne']
      nlinarith [hs_sq]
    rw [hval] at hdiv; exact hdiv
  · intro x hx
    dsimp only [v, v']
    set s := Real.sqrt (x ^ 2 + 4)
    have hs_gt : 2 < s := by
      have hsq : (2 : ℝ) ^ 2 < x ^ 2 + 4 := by nlinarith
      exact (Real.lt_sqrt (by norm_num)).mpr hsq
    have hs_pos : 0 < s := by linarith
    have hs_sq : s ^ 2 = x ^ 2 + 4 := Real.sq_sqrt (by positivity)
    have hden_pos : 0 < s + 2 := by linarith
    have hquad : (x / (s + 2)) ^ 2 + 4 * (x / (s + 2)) / x = 1 := by
      field_simp [hx.ne', hden_pos.ne']; nlinarith [hs_sq]
    have hrhs : 1 - (x / (s + 2)) ^ 2 - 3 * (x / (s + 2)) / x = 1 / (s + 2) := by
      have hstep : (x / (s + 2)) / x = 1 / (s + 2) := by field_simp [hx.ne', hden_pos.ne']
      have h43 : 4 * (x / (s + 2)) / x - 3 * (x / (s + 2)) / x = (x / (s + 2)) / x := by ring
      linarith
    rw [hrhs]
    have hlt : 2 / s < 1 := (div_lt_one hs_pos).mpr hs_gt
    calc 2 / (s * (s + 2)) = (2 / s) * (1 / (s + 2)) := by field_simp [hs_pos.ne', hden_pos.ne']
      _ < 1 * (1 / (s + 2)) := mul_lt_mul_of_pos_right hlt (by positivity)
      _ = 1 / (s + 2) := one_mul _

/-- Exact positivity `1 ≤ su2Mean r ^ 2 + 4 * su2Mean r / r` for ALL `r > 0`. -/
lemma su2Mean_concave_ineq {r : ℝ} (hr : 0 < r) :
    1 ≤ su2Mean r ^ 2 + 4 * su2Mean r / r := by
  have hge := su2Mean_ge_concave_barrier hr.le
  set s := Real.sqrt (r ^ 2 + 4)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = r ^ 2 + 4 := Real.sq_sqrt (by positivity)
  have hden_pos : 0 < s + 2 := by positivity
  have hw_nn : 0 ≤ r / (s + 2) := by positivity
  have hquad : (r / (s + 2)) ^ 2 + 4 * (r / (s + 2)) / r = 1 := by
    field_simp [hr.ne', hden_pos.ne']; nlinarith [hs_sq]
  have hsq : (r / (s + 2)) ^ 2 ≤ su2Mean r ^ 2 := by nlinarith
  have hdiv : 4 * (r / (s + 2)) / r ≤ 4 * su2Mean r / r :=
    div_le_div_of_nonneg_right (by linarith) hr.le
  linarith

/-- Radial log-partition function `ψ(s) := Real.log (su2Z (√s • e₀))` for `s ≥ 0`. -/
def psiSU2 (s : ℝ) : ℝ := Real.log (su2Z (fun k => Real.sqrt s * e0Vec k))

/-- First derivative of `psiSU2` on `s > 0`: `ψ'(s) = su2Mean (√s) / (2 √s)`. -/
def psiSU2' (s : ℝ) : ℝ := su2Mean (Real.sqrt s) / (2 * Real.sqrt s)

/-- Exact `SO(4)` rotational invariance: `Real.log (su2Z V) = psiSU2 (qnormSq V)` for ALL `V : Fin 4 → ℝ`! -/
lemma log_su2Z_eq_psiSU2 (V : Fin 4 → ℝ) : Real.log (su2Z V) = psiSU2 (qnormSq V) := by
  unfold psiSU2; congr 1
  by_cases h0 : qnormSq V = 0
  · have hV0 : V = fun _ => 0 := funext fun k => by
      have h0' : V 0 ^ 2 + V 1 ^ 2 + V 2 ^ 2 + V 3 ^ 2 = 0 := by unfold qnormSq qdot at h0; linarith
      have hv0 : V 0 = 0 := by nlinarith [sq_nonneg (V 0), sq_nonneg (V 1), sq_nonneg (V 2), sq_nonneg (V 3)]
      have hv1 : V 1 = 0 := by nlinarith [sq_nonneg (V 0), sq_nonneg (V 1), sq_nonneg (V 2), sq_nonneg (V 3)]
      have hv2 : V 2 = 0 := by nlinarith [sq_nonneg (V 0), sq_nonneg (V 1), sq_nonneg (V 2), sq_nonneg (V 3)]
      have hv3 : V 3 = 0 := by nlinarith [sq_nonneg (V 0), sq_nonneg (V 1), sq_nonneg (V 2), sq_nonneg (V 3)]
      fin_cases k <;> assumption
    rw [h0, Real.sqrt_zero, hV0]
    congr 1; funext k; simp
  · have hpos : 0 < qnormSq V := lt_of_le_of_ne (qnormSq_nonneg V) (Ne.symm h0)
    set r : ℝ := Real.sqrt (qnormSq V)
    have hr : 0 < r := Real.sqrt_pos.mpr hpos
    have hr2 : r ^ 2 = qnormSq V := Real.sq_sqrt hpos.le
    let q : SU2 := ⟨fun k => V k / r, by
      have hq : V 0 ^ 2 + V 1 ^ 2 + V 2 ^ 2 + V 3 ^ 2 = r ^ 2 := by rw [hr2]; unfold qnormSq qdot; ring
      field_simp [hr.ne']; linarith⟩
    have hdot : ∀ u : SU2, qdot (u * q).1 V = qdot u.1 (fun k => r * e0Vec k) := fun u => by
      have h1 : qdot (u * q).1 V = r * qdot (u * q).1 q.1 := by unfold qdot; dsimp only [q]; field_simp [hr.ne']
      have h2 : qdot (u * q).1 q.1 = u.1 0 := by rw [qdot_su2_eq_normTrace_mul_inv, mul_inv_cancel_right]; rfl
      have h3 : qdot u.1 (fun k => r * e0Vec k) = r * u.1 0 := by unfold qdot e0Vec; simp; ring
      rw [h1, h2, h3]
    unfold su2Z; rw [← integral_su2Haar_mul_right q]
    exact integral_congr_ae (Eventually.of_forall fun u => by dsimp only; rw [hdot u])

private lemma hasDerivAt_log_su2Z_radial (r : ℝ) :
    HasDerivAt (fun t : ℝ => Real.log (su2Z (fun k => t * e0Vec k))) (su2Mean r) r := by
  have hZ_d : HasDerivAt (fun t : ℝ => su2Z (fun k => t * e0Vec k))
      (∫ u : SU2, u.1 0 * Real.exp (qdot u.1 (fun k => r * e0Vec k)) ∂su2Haar) r := by
    let F : ℝ → SU2 → ℝ := fun t u => Real.exp (qdot u.1 (fun k => t * e0Vec k))
    let F' : ℝ → SU2 → ℝ := fun t u => u.1 0 * Real.exp (qdot u.1 (fun k => t * e0Vec k))
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := su2Haar) (F := F) (F' := F')
      (bound := fun _ => Real.exp (|r| + 1)) (Metric.ball_mem_nhds r one_pos)
      (Eventually.of_forall fun t => (continuous_qdot_su2 _).rexp.aestronglyMeasurable)
      ((continuous_qdot_su2 _).rexp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      ((continuous_su2_coord 0).mul (continuous_qdot_su2 _).rexp).aestronglyMeasurable
      (Eventually.of_forall fun u t ht => by
        rw [Metric.mem_ball, Real.dist_eq] at ht
        have ht_le : |t| ≤ |r| + 1 := by linarith [abs_sub_abs_le_abs_sub t r]
        have hdot : qdot u.1 (fun k => t * e0Vec k) = t * u.1 0 := by unfold qdot e0Vec; simp; ring
        rw [Real.norm_eq_abs]; dsimp only [F']; rw [hdot, abs_mul, abs_of_pos (Real.exp_pos _)]
        calc |u.1 0| * Real.exp (t * u.1 0) ≤ 1 * Real.exp (|t| * 1) :=
              mul_le_mul (SU2.abs_coord_le_one u 0)
                (Real.exp_le_exp.mpr ((le_abs_self _).trans (by
                  rw [abs_mul]; exact mul_le_mul_of_nonneg_left (SU2.abs_coord_le_one u 0) (abs_nonneg t))))
                (Real.exp_pos _).le zero_le_one
          _ ≤ Real.exp (|r| + 1) := by rw [one_mul, mul_one]; exact Real.exp_le_exp.mpr ht_le)
      (integrable_const _)
      (Eventually.of_forall fun u t _ => by
        have hdot : ∀ x, qdot u.1 (fun k => x * e0Vec k) = x * u.1 0 := fun x => by unfold qdot e0Vec; simp; ring
        dsimp only [F, F']; simp_rw [hdot]
        have hd : HasDerivAt (fun x : ℝ => x * u.1 0) (u.1 0) t := by
          simpa using (hasDerivAt_id t).mul_const (u.1 0)
        simpa [mul_comm] using hd.exp)).2
  unfold su2Mean su2Expect
  exact hZ_d.log (su2Z_pos_local _).ne'

private lemma hasDerivAt_psiSU2 {s : ℝ} (hs : 0 < s) : HasDerivAt psiSU2 (psiSU2' s) s := by
  have h1 := (hasDerivAt_log_su2Z_radial (Real.sqrt s)).comp s (Real.hasDerivAt_sqrt hs.ne')
  have hval : su2Mean (Real.sqrt s) * (1 / (2 * Real.sqrt s)) = psiSU2' s := by unfold psiSU2'; ring
  rw [hval] at h1; exact h1

/-- **Exact Second-Derivative Sandwich for `ψ(s) = log su2Z(√s • e₀)` (`-(1/64) ≤ ψ''(s) ≤ 0`):** -/
theorem psiSU2_second_deriv_bounds {s : ℝ} (hs : 0 < s) :
    ∃ d2 : ℝ, HasDerivAt psiSU2' d2 s ∧ -(1 / 64 : ℝ) ≤ d2 ∧ d2 ≤ 0 := by
  set r := Real.sqrt s
  have hr : 0 < r := Real.sqrt_pos.mpr hs
  have hr2 : r ^ 2 = s := Real.sq_sqrt hs.le
  have hric := su2Mean_hasDerivAt_riccati hr
  have hu_d : HasDerivAt su2Mean (1 - su2Mean r ^ 2 - 3 * su2Mean r / r) r := by
    have h := hric.1; rwa [hric.2] at h
  have hg_d : HasDerivAt (fun x => su2Mean x / (2 * x))
      ((1 - su2Mean r ^ 2 - 4 * su2Mean r / r) / (2 * r)) r := by
    have hden : HasDerivAt (fun x : ℝ => 2 * x) 2 r := by simpa using (hasDerivAt_id r).const_mul 2
    convert hu_d.div hden (by positivity) using 1
    field_simp [hr.ne']; ring
  have hcomp := hg_d.comp s (Real.hasDerivAt_sqrt hs.ne')
  refine ⟨(1 - su2Mean r ^ 2 - 4 * su2Mean r / r) / (4 * s), ?_, ?_, ?_⟩
  · have hval : (1 - su2Mean r ^ 2 - 4 * su2Mean r / r) / (2 * r) * (1 / (2 * Real.sqrt s)) =
        (1 - su2Mean r ^ 2 - 4 * su2Mean r / r) / (4 * s) := by
      change (1 - su2Mean r ^ 2 - 4 * su2Mean r / r) / (2 * r) * (1 / (2 * r)) = _
      field_simp [hr.ne', hs.ne']; rw [hr2]; ring
    rw [hval] at hcomp; exact hcomp
  · -- Lower bound: -(1/64) ≤ (1 - u² - 4 u / r) / (4 r²)
    have hle := su2Mean_le_quarter_mul hr.le
    have hnn : 0 ≤ su2Mean r := by
      have := su2Mean_ge_concave_barrier hr.le
      exact le_trans (by positivity) this
    have hu4 : 4 * su2Mean r / r ≤ 1 := by
      rw [div_le_one hr]; linarith
    have hu2 : su2Mean r ^ 2 ≤ r ^ 2 / 16 := by nlinarith
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * s)]
    nlinarith [hr2]
  · -- Upper bound: (1 - u² - 4 u / r) / (4 s) ≤ 0
    have hconc := su2Mean_concave_ineq hr
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)

/-- **Exact Global Tangent Sandwich for `psiSU2`:**
For EVERY `s₀ > 0` and EVERY `s ≥ 0`:
`-(1 / 128) * (s - s₀) ^ 2 ≤ psiSU2 s - psiSU2 s₀ - psiSU2' s₀ * (s - s₀) ≤ 0`! -/
theorem psiSU2_tangent_sandwich {s₀ s : ℝ} (hs₀ : 0 < s₀) (hs : 0 ≤ s) :
    -(1 / 128 : ℝ) * (s - s₀) ^ 2 ≤ psiSU2 s - psiSU2 s₀ - psiSU2' s₀ * (s - s₀) ∧
    psiSU2 s - psiSU2 s₀ - psiSU2' s₀ * (s - s₀) ≤ 0 := by
  -- First prove for ALL s > 0 by applying monotonicity of h(t) := ψ(t) - ψ(s₀) - ψ'(s₀)(t - s₀)
  -- and g(t) := h(t) + (1/128)(t - s₀)²!
  have hpos : ∀ t > 0,
      -(1 / 128 : ℝ) * (t - s₀) ^ 2 ≤ psiSU2 t - psiSU2 s₀ - psiSU2' s₀ * (t - s₀) ∧
      psiSU2 t - psiSU2 s₀ - psiSU2' s₀ * (t - s₀) ≤ 0 := by
    intro t ht
    -- Monotonicity of ψ' on (0, ∞): for a ≤ b in (0, ∞), -(1/64)(b - a) ≤ ψ'(b) - ψ'(a) ≤ 0
    have hmono' : ∀ a b : ℝ, 0 < a → a ≤ b →
        -(1 / 64 : ℝ) * (b - a) ≤ psiSU2' b - psiSU2' a ∧ psiSU2' b - psiSU2' a ≤ 0 := by
      intro a b ha hab
      rcases hab.eq_or_lt with rfl | hlt
      · simp
      · have hcont' : ContinuousOn psiSU2' (Icc a b) := fun x hx =>
          let ⟨_, hd, _, _⟩ := psiSU2_second_deriv_bounds (lt_of_lt_of_le ha hx.1)
          hd.continuousAt.continuousWithinAt
        have hdiff' : DifferentiableOn ℝ psiSU2' (Ioo a b) := fun x hx =>
          let ⟨_, hd, _, _⟩ := psiSU2_second_deriv_bounds (lt_trans ha hx.1)
          hd.differentiableAt.differentiableWithinAt
        obtain ⟨c, hc, hceq⟩ := exists_deriv_eq_slope psiSU2' hlt hcont' hdiff'
        obtain ⟨d2, hd2, hlo, hhi⟩ := psiSU2_second_deriv_bounds (lt_trans ha hc.1)
        rw [hd2.deriv, eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hceq
        constructor <;> nlinarith [sub_pos.mpr hlt]
    let hU : ℝ → ℝ := fun x => psiSU2 x - psiSU2 s₀ - psiSU2' s₀ * (x - s₀)
    let hL : ℝ → ℝ := fun x => hU x + (1 / 128 : ℝ) * (x - s₀) ^ 2
    have hhU_d : ∀ x > 0, HasDerivAt hU (psiSU2' x - psiSU2' s₀) x := fun x hx => by
      have h1 := hasDerivAt_psiSU2 hx
      have h2 : HasDerivAt (fun y => psiSU2' s₀ * (y - s₀)) (psiSU2' s₀) x := by
        simpa using ((hasDerivAt_id x).sub_const s₀).const_mul (psiSU2' s₀)
      convert (h1.sub_const (psiSU2 s₀)).sub h2 using 1
    have hhL_d : ∀ x > 0, HasDerivAt hL ((psiSU2' x - psiSU2' s₀) + (1 / 64 : ℝ) * (x - s₀)) x := fun x hx => by
      have hsub : HasDerivAt (fun y : ℝ => y - s₀) 1 x := by simpa using (hasDerivAt_id x).sub_const s₀
      have h2 : HasDerivAt (fun y : ℝ => (1 / 128 : ℝ) * (y - s₀) ^ 2) ((1 / 64 : ℝ) * (x - s₀)) x := by
        have h2' : HasDerivAt (fun y : ℝ => (1 / 128 : ℝ) * (y - s₀) ^ 2)
            ((1 / 128 : ℝ) * (((2 : ℕ) : ℝ) * (x - s₀) ^ (2 - 1) * 1)) x :=
          (hsub.pow 2).const_mul (1 / 128 : ℝ)
        rw [show (1 / 128 : ℝ) * (((2 : ℕ) : ℝ) * (x - s₀) ^ (2 - 1) * 1) = (1 / 64 : ℝ) * (x - s₀) by
          norm_num; ring] at h2'
        exact h2'
      exact (hhU_d x hx).add h2
    have hU0 : hU s₀ = 0 := by simp [hU]
    have hL0 : hL s₀ = 0 := by simp [hL, hU0]
    rcases lt_trichotomy t s₀ with hlt | rfl | hgt
    · -- t < s₀: on (t, s₀), hU' ≥ 0 (so hU(t) ≤ hU(s₀) = 0) and hL' ≤ 0 (so hL(t) ≥ hL(s₀) = 0)
      have hU_le : hU t ≤ hU s₀ := by
        obtain ⟨c, hc, hceq⟩ := exists_deriv_eq_slope hU hlt
          (fun x hx => (hhU_d x (lt_of_lt_of_le ht hx.1)).continuousAt.continuousWithinAt)
          (fun x hx => (hhU_d x (lt_trans ht hx.1)).differentiableAt.differentiableWithinAt)
        rw [(hhU_d c (lt_trans ht hc.1)).deriv, eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hceq
        have hc' := (hmono' c s₀ (lt_trans ht hc.1) hc.2.le).2
        nlinarith [sub_pos.mpr hlt]
      have hL_ge : hL s₀ ≤ hL t := by
        obtain ⟨c, hc, hceq⟩ := exists_deriv_eq_slope hL hlt
          (fun x hx => (hhL_d x (lt_of_lt_of_le ht hx.1)).continuousAt.continuousWithinAt)
          (fun x hx => (hhL_d x (lt_trans ht hx.1)).differentiableAt.differentiableWithinAt)
        rw [(hhL_d c (lt_trans ht hc.1)).deriv, eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hceq
        have hc' := (hmono' c s₀ (lt_trans ht hc.1) hc.2.le).1
        nlinarith [sub_pos.mpr hlt]
      dsimp only [hL, hU] at hL_ge hU_le hL0 hU0; constructor <;> linarith
    · simp
    · -- s₀ < t: on (s₀, t), hU' ≤ 0 (so hU(t) ≤ hU(s₀) = 0) and hL' ≥ 0 (so hL(t) ≥ hL(s₀) = 0)
      have hU_le : hU t ≤ hU s₀ := by
        obtain ⟨c, hc, hceq⟩ := exists_deriv_eq_slope hU hgt
          (fun x hx => (hhU_d x (lt_of_lt_of_le hs₀ hx.1)).continuousAt.continuousWithinAt)
          (fun x hx => (hhU_d x (lt_trans hs₀ hx.1)).differentiableAt.differentiableWithinAt)
        rw [(hhU_d c (lt_trans hs₀ hc.1)).deriv, eq_div_iff (sub_ne_zero.mpr hgt.ne')] at hceq
        have hc' := (hmono' s₀ c hs₀ hc.1.le).2
        nlinarith [sub_pos.mpr hgt]
      have hL_ge : hL s₀ ≤ hL t := by
        obtain ⟨c, hc, hceq⟩ := exists_deriv_eq_slope hL hgt
          (fun x hx => (hhL_d x (lt_of_lt_of_le hs₀ hx.1)).continuousAt.continuousWithinAt)
          (fun x hx => (hhL_d x (lt_trans hs₀ hx.1)).differentiableAt.differentiableWithinAt)
        rw [(hhL_d c (lt_trans hs₀ hc.1)).deriv, eq_div_iff (sub_ne_zero.mpr hgt.ne')] at hceq
        have hc' := (hmono' s₀ c hs₀ hc.1.le).1
        nlinarith [sub_pos.mpr hgt]
      dsimp only [hL, hU] at hL_ge hU_le hL0 hU0; constructor <;> linarith
  rcases hs.eq_or_lt with rfl | hs_pos
  · -- Extend to s = 0 by continuity of psiSU2 at 0!
    have hpsi_cont : Continuous psiSU2 := by
      unfold psiSU2
      exact (continuous_su2Z_of_continuous fun k => Real.continuous_sqrt.mul continuous_const).log
        fun x => (su2Z_pos_local _).ne'
    have hlim1 : Tendsto (fun t : ℝ => -(1 / 128 : ℝ) * (t - s₀) ^ 2) (𝓝[>] 0)
        (nhds (-(1 / 128 : ℝ) * (0 - s₀) ^ 2)) :=
      ((continuous_const.mul ((continuous_id.sub continuous_const).pow 2)).continuousAt (x := 0)).tendsto.mono_left
        nhdsWithin_le_nhds
    have hlim2 : Tendsto (fun t : ℝ => psiSU2 t - psiSU2 s₀ - psiSU2' s₀ * (t - s₀)) (𝓝[>] 0)
        (nhds (psiSU2 0 - psiSU2 s₀ - psiSU2' s₀ * (0 - s₀))) :=
      (((hpsi_cont.sub continuous_const).sub (continuous_const.mul (continuous_id.sub continuous_const))).continuousAt
        (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    exact ⟨le_of_tendsto_of_tendsto hlim1 hlim2
        (Filter.Eventually.mono self_mem_nhdsWithin fun t (ht : 0 < t) => (hpos t ht).1),
      le_of_tendsto hlim2
        (Filter.Eventually.mono self_mem_nhdsWithin fun t (ht : 0 < t) => (hpos t ht).2)⟩
  · exact hpos s hs_pos

/-- General single-link tilted expectation `E_Φ[f] = (∫ f exp(Φ)) / (∫ exp(Φ))` on `SU2`. -/
def su2TiltedZ (Φ : SU2 → ℝ) : ℝ := ∫ u : SU2, Real.exp (Φ u) ∂su2Haar

def su2TiltedExpect (Φ f : SU2 → ℝ) : ℝ :=
  (∫ u : SU2, f u * Real.exp (Φ u) ∂su2Haar) / su2TiltedZ Φ

def su2TiltedVar (Φ f : SU2 → ℝ) : ℝ :=
  su2TiltedExpect Φ (fun u => (f u - su2TiltedExpect Φ f) ^ 2)

private lemma su2TiltedZ_pos {Φ : SU2 → ℝ} (hΦ : Continuous Φ) : 0 < su2TiltedZ Φ := by
  obtain ⟨u0, _, hu0⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hΦ.continuousOn
  have hle : Real.exp (Φ u0) ≤ su2TiltedZ Φ := by
    calc Real.exp (Φ u0) = ∫ _u : SU2, Real.exp (Φ u0) ∂su2Haar := by simp [integral_const]
      _ ≤ ∫ u : SU2, Real.exp (Φ u) ∂su2Haar := integral_mono (integrable_const _)
          (hΦ.rexp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          fun u => Real.exp_le_exp.mpr (hu0 (Set.mem_univ u))
  exact lt_of_lt_of_le (Real.exp_pos _) hle

/-- **Holley–Stroock Perturbation Lemma on `SU2`:**
If `Φ u = c + qdot u.1 V + δ u` with `a ≤ δ u ≤ b`, then `su2TiltedVar Φ G ≤ exp(b - a) * su2Var V G`! -/
theorem holley_stroock_su2Var_le (c a b : ℝ) (V : Fin 4 → ℝ) {Φ δ G : SU2 → ℝ}
    (hΦ : Continuous Φ) (hG : Continuous G)
    (hdec : ∀ u : SU2, Φ u = c + qdot u.1 V + δ u)
    (hδ : ∀ u : SU2, a ≤ δ u ∧ δ u ≤ b) :
    su2TiltedVar Φ G ≤ Real.exp (b - a) * su2Var V G := by
  have hZΦ : 0 < su2TiltedZ Φ := su2TiltedZ_pos hΦ
  have hZV : 0 < su2Z V := su2Z_pos_local V
  set mΦ := su2TiltedExpect Φ G
  set mV := su2Expect V G
  -- Step 1: Variance minimization: su2TiltedVar Φ G ≤ su2TiltedExpect Φ ((G - mV)²)
  have hmin : su2TiltedVar Φ G ≤ su2TiltedExpect Φ (fun u => (G u - mV) ^ 2) := by
    unfold su2TiltedVar su2TiltedExpect
    refine div_le_div_of_nonneg_right ?_ hZΦ.le
    have hpt : (fun u : SU2 => (G u - mV) ^ 2 * Real.exp (Φ u)) =
        fun u => ((G u - mΦ) ^ 2 * Real.exp (Φ u) +
          (2 * (mΦ - mV)) * ((G u - mΦ) * Real.exp (Φ u))) + (mΦ - mV) ^ 2 * Real.exp (Φ u) := by
      funext u; ring
    have hi1 : Integrable (fun u : SU2 => (G u - mΦ) ^ 2 * Real.exp (Φ u)) su2Haar :=
      (((hG.sub continuous_const).pow 2).mul hΦ.rexp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hi2 : Integrable (fun u : SU2 => (2 * (mΦ - mV)) * ((G u - mΦ) * Real.exp (Φ u))) su2Haar :=
      (continuous_const.mul ((hG.sub continuous_const).mul hΦ.rexp)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hi12 : Integrable (fun u : SU2 => (G u - mΦ) ^ 2 * Real.exp (Φ u) +
        (2 * (mΦ - mV)) * ((G u - mΦ) * Real.exp (Φ u))) su2Haar := hi1.add hi2
    have hi3 : Integrable (fun u : SU2 => (mΦ - mV) ^ 2 * Real.exp (Φ u)) su2Haar :=
      (continuous_const.mul hΦ.rexp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hzero : ∫ u : SU2, (G u - mΦ) * Real.exp (Φ u) ∂su2Haar = 0 := by
      have hG1 : Integrable (fun u : SU2 => G u * Real.exp (Φ u)) su2Haar :=
        (hG.mul hΦ.rexp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hG2 : Integrable (fun u : SU2 => mΦ * Real.exp (Φ u)) su2Haar :=
        (continuous_const.mul hΦ.rexp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [show (fun u : SU2 => (G u - mΦ) * Real.exp (Φ u)) =
            fun u => G u * Real.exp (Φ u) - mΦ * Real.exp (Φ u) by funext u; ring,
          integral_sub hG1 hG2, integral_const_mul]
      have h1 : ∫ u : SU2, G u * Real.exp (Φ u) ∂su2Haar = mΦ * su2TiltedZ Φ :=
        (div_mul_cancel₀ _ hZΦ.ne').symm
      change (∫ u : SU2, G u * Real.exp (Φ u) ∂su2Haar) - mΦ * su2TiltedZ Φ = 0; linarith
    rw [hpt, integral_add hi12 hi3, integral_add hi1 hi2, integral_const_mul, hzero, mul_zero, add_zero,
      integral_const_mul]
    have hnn : 0 ≤ (mΦ - mV) ^ 2 * su2TiltedZ Φ := mul_nonneg (sq_nonneg _) hZΦ.le
    change (∫ u : SU2, (G u - mΦ) ^ 2 * Real.exp (Φ u) ∂su2Haar) ≤
      (∫ u : SU2, (G u - mΦ) ^ 2 * Real.exp (Φ u) ∂su2Haar) + (mΦ - mV) ^ 2 * su2TiltedZ Φ
    linarith
  -- Step 2: Density sandwich: exp(c + a) * exp(qdot u V) ≤ exp(Φ u) ≤ exp(c + b) * exp(qdot u V)
  have hnum : ∫ u : SU2, (G u - mV) ^ 2 * Real.exp (Φ u) ∂su2Haar ≤
      Real.exp (c + b) * ∫ u : SU2, (G u - mV) ^ 2 * Real.exp (qdot u.1 V) ∂su2Haar := by
    rw [← integral_const_mul]
    refine integral_mono
      ((((hG.sub continuous_const).pow 2).mul hΦ.rexp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      ((continuous_const.mul (((hG.sub continuous_const).pow 2).mul (continuous_qdot_su2 V).rexp)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) fun u => ?_
    have hexp : Real.exp (Φ u) ≤ Real.exp (c + b) * Real.exp (qdot u.1 V) := by
      rw [hdec u, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [(hδ u).2])
    have hmul := mul_le_mul_of_nonneg_left hexp (sq_nonneg (G u - mV))
    linarith
  have hden : Real.exp (c + a) * su2Z V ≤ su2TiltedZ Φ := by
    unfold su2Z su2TiltedZ; rw [← integral_const_mul]
    refine integral_mono
      ((continuous_const.mul (continuous_qdot_su2 V).rexp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hΦ.rexp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) fun u => ?_
    rw [hdec u, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [(hδ u).1])
  refine hmin.trans ?_
  unfold su2TiltedExpect su2Var su2Expect
  have hnn_int : 0 ≤ ∫ u : SU2, (G u - mV) ^ 2 * Real.exp (qdot u.1 V) ∂su2Haar :=
    integral_nonneg fun u => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hrat : Real.exp (c + b) / Real.exp (c + a) = Real.exp (b - a) := by
    rw [← Real.exp_sub]; congr 1; ring
  calc (∫ u : SU2, (G u - mV) ^ 2 * Real.exp (Φ u) ∂su2Haar) / su2TiltedZ Φ
      ≤ (Real.exp (c + b) * ∫ u : SU2, (G u - mV) ^ 2 * Real.exp (qdot u.1 V) ∂su2Haar) /
          (Real.exp (c + a) * su2Z V) :=
        div_le_div₀ (by positivity) hnum (by positivity) hden
    _ = (Real.exp (c + b) / Real.exp (c + a)) *
          ((∫ u : SU2, (G u - mV) ^ 2 * Real.exp (qdot u.1 V) ∂su2Haar) / su2Z V) := by ring
    _ = Real.exp (b - a) *
          ((∫ u : SU2, (G u - mV) ^ 2 * Real.exp (qdot u.1 V) ∂su2Haar) / su2Z V) := by rw [hrat]

/-- Scaled vMF Poincaré inequality: if `|G u - G w| ≤ L * su2ChordDist u w`, then `su2Var V G ≤ (1/3) * L²`. -/
lemma su2_vmf_poincare_three_lip_scaled (V : Fin 4 → ℝ) {G : SU2 → ℝ} {L : ℝ}
    (hL : 0 ≤ L) (hG : ∀ u w : SU2, |G u - G w| ≤ L * su2ChordDist u w) :
    su2Var V G ≤ (1 / 3 : ℝ) * L ^ 2 := by
  rcases hL.eq_or_lt with rfl | hL_pos
  · have hconst : G = fun _ => G 1 := funext fun u => by
      have h0 : |G u - G 1| ≤ 0 := by simpa using hG u 1
      linarith [abs_nonpos_iff.mp h0]
    rw [hconst]; unfold su2Var su2Expect
    have hE : (∫ _u : SU2, G 1 * Real.exp (qdot _u.1 V) ∂su2Haar) / su2Z V = G 1 := by
      rw [integral_const_mul]; exact mul_div_cancel_right₀ _ (su2Z_pos_local V).ne'
    simp [hE]
  · let g : SU2 → ℝ := fun u => G u / L
    have hg : IsChordalLip1 g := fun u w => by
      dsimp only [g]; rw [← sub_div, abs_div, abs_of_pos hL_pos, div_le_iff₀ hL_pos]
      simpa [mul_comm] using hG u w
    have h1 := su2_vmf_poincare_three_lip V hg
    have hZ := su2Z_pos_local V
    have hEg : su2Expect V G = L * su2Expect V g := by
      unfold su2Expect g
      rw [show (fun u : SU2 => G u * Real.exp (qdot u.1 V)) = fun u => L * (G u / L * Real.exp (qdot u.1 V)) by
        funext u; field_simp [hL_pos.ne'], integral_const_mul, mul_div_assoc]
    have hVg : su2Var V G = L ^ 2 * su2Var V g := by
      set m : ℝ := su2Expect V g
      unfold su2Var; rw [hEg]
      change su2Expect V (fun u => (G u - L * m) ^ 2) = L ^ 2 * su2Expect V (fun u => (g u - m) ^ 2)
      unfold su2Expect; dsimp only [g]
      rw [show (fun u : SU2 => (G u - L * m) ^ 2 * Real.exp (qdot u.1 V)) =
        fun u => L ^ 2 * ((G u / L - m) ^ 2 * Real.exp (qdot u.1 V)) by
        funext u; field_simp [hL_pos.ne'], integral_const_mul, mul_div_assoc]
    rw [hVg]; nlinarith [sq_nonneg L]

/-- **Sharp Directional-Derivative Lipschitz Bound (`1/4` constant!):**
For any `V, V', W : Fin 4 → ℝ`, `|su2Expect V' (qdot · W) - su2Expect V (qdot · W)| ≤ (1 / 4) * √(qnormSq W) * √(qnormSq (V' - V))`! -/
theorem su2_expect_qdot_lip (V V' W : Fin 4 → ℝ) :
    |su2Expect V' (fun u => qdot u.1 W) - su2Expect V (fun u => qdot u.1 W)| ≤
      (1 / 4 : ℝ) * Real.sqrt (qnormSq W) * Real.sqrt (qnormSq (V' - V)) := by
  let D : Fin 4 → ℝ := V' - V
  let Vt : ℝ → Fin 4 → ℝ := fun t k => V k + t * D k
  let Φ : ℝ → ℝ := fun t => su2Expect (Vt t) (fun u => qdot u.1 W)
  have hΦ0 : Φ 0 = su2Expect V (fun u => qdot u.1 W) := by
    unfold Φ Vt; congr 1; funext k; simp
  have hΦ1 : Φ 1 = su2Expect V' (fun u => qdot u.1 W) := by
    unfold Φ Vt D; congr 1; funext k; simp
  have hdot_le : ∀ (v : Fin 4 → ℝ) (u : SU2), |qdot u.1 v| ≤ Real.sqrt (qnormSq v) := fun v u => by
    have hcs := qdot_sq_le u.1 v; rw [qnormSq_su2, one_mul] at hcs
    have hsq : qdot u.1 v ^ 2 ≤ Real.sqrt (qnormSq v) ^ 2 := by rwa [Real.sq_sqrt (qnormSq_nonneg v)]
    have habs := sq_le_sq.mp hsq; rwa [abs_of_nonneg (Real.sqrt_nonneg _)] at habs
  -- Differentiate Φ(t) = num(t) / den(t)
  have hΦ_deriv : ∀ t : ℝ, HasDerivAt Φ
      (su2Expect (Vt t) (fun u => (qdot u.1 W - su2Expect (Vt t) (fun v => qdot v.1 W)) *
        (qdot u.1 D - su2Expect (Vt t) (fun v => qdot v.1 D)))) t := by
    intro t
    have hZ_pos : 0 < su2Z (Vt t) := su2Z_pos_local (Vt t)
    set Mv := Real.sqrt (qnormSq V)
    set Md := Real.sqrt (qnormSq D)
    have hdiff_gen : ∀ (g : SU2 → ℝ), Continuous g →
        HasDerivAt (fun s => ∫ u : SU2, g u * Real.exp (qdot u.1 (Vt s)) ∂su2Haar)
          (∫ u : SU2, g u * qdot u.1 D * Real.exp (qdot u.1 (Vt t)) ∂su2Haar) t := by
      intro g hg
      obtain ⟨ug, _, hug⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hg.abs.continuousOn
      set Kg := |g ug|
      let B := Kg * Md * Real.exp (Mv + (|t| + 1) * Md)
      exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := su2Haar)
        (F := fun s u => g u * Real.exp (qdot u.1 (Vt s)))
        (F' := fun s u => g u * qdot u.1 D * Real.exp (qdot u.1 (Vt s)))
        (bound := fun _ => B) (Metric.ball_mem_nhds t one_pos)
        (Eventually.of_forall fun s => (hg.mul (continuous_qdot_su2 (Vt s)).rexp).aestronglyMeasurable)
        ((hg.mul (continuous_qdot_su2 (Vt t)).rexp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        ((hg.mul (continuous_qdot_su2 D)).mul (continuous_qdot_su2 (Vt t)).rexp).aestronglyMeasurable
        (Eventually.of_forall fun u s hs => by
          rw [Metric.mem_ball, Real.dist_eq] at hs
          have hs_le : |s| ≤ |t| + 1 := by linarith [abs_sub_abs_le_abs_sub s t]
          have hVt_le : qdot u.1 (Vt s) ≤ Mv + (|t| + 1) * Md := by
            have hlin : qdot u.1 (Vt s) = qdot u.1 V + s * qdot u.1 D := by unfold qdot Vt; ring
            rw [hlin]
            have h1 : qdot u.1 V ≤ Mv := (le_abs_self _).trans (hdot_le V u)
            have h2 : s * qdot u.1 D ≤ (|t| + 1) * Md := (le_abs_self _).trans (by
              rw [abs_mul]; exact mul_le_mul hs_le (hdot_le D u) (abs_nonneg _) (by positivity))
            linarith
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul (mul_le_mul (hug (Set.mem_univ u)) (hdot_le D u) (abs_nonneg _) (abs_nonneg _))
            (Real.exp_le_exp.mpr hVt_le) (Real.exp_pos _).le (by positivity))
        (integrable_const B)
        (Eventually.of_forall fun u s _ => by
          have hlin : ∀ x, qdot u.1 (Vt x) = qdot u.1 V + x * qdot u.1 D := fun x => by unfold qdot Vt; ring
          simp_rw [hlin]
          have hd : HasDerivAt (fun x => qdot u.1 V + x * qdot u.1 D) (qdot u.1 D) s := by
            simpa using ((hasDerivAt_id s).mul_const (qdot u.1 D)).const_add (qdot u.1 V)
          convert (hd.exp).const_mul (g u) using 1; ring)).2
    have hnum_d := hdiff_gen (fun u => qdot u.1 W) (continuous_qdot_su2 W)
    have hden_d : HasDerivAt (fun s => su2Z (Vt s))
        (∫ u : SU2, qdot u.1 D * Real.exp (qdot u.1 (Vt t)) ∂su2Haar) t := by
      simpa [su2Z] using hdiff_gen (fun _ => 1) continuous_const
    have hquot := hnum_d.div hden_d hZ_pos.ne'
    have hΦ_fun : Φ = (fun s => ∫ u : SU2, qdot u.1 W * Real.exp (qdot u.1 (Vt s)) ∂su2Haar) /
        (fun s => su2Z (Vt s)) := funext fun _ => rfl
    rw [hΦ_fun]; convert hquot using 1
    set Z := su2Z (Vt t)
    set mw := su2Expect (Vt t) (fun v => qdot v.1 W)
    set md := su2Expect (Vt t) (fun v => qdot v.1 D)
    have h1 : ∫ u : SU2, qdot u.1 W * Real.exp (qdot u.1 (Vt t)) ∂su2Haar = mw * Z := (div_mul_cancel₀ _ hZ_pos.ne').symm
    have h2 : ∫ u : SU2, qdot u.1 D * Real.exp (qdot u.1 (Vt t)) ∂su2Haar = md * Z := (div_mul_cancel₀ _ hZ_pos.ne').symm
    have hexp : ∫ u : SU2, (qdot u.1 W - mw) * (qdot u.1 D - md) * Real.exp (qdot u.1 (Vt t)) ∂su2Haar =
        (∫ u : SU2, qdot u.1 W * qdot u.1 D * Real.exp (qdot u.1 (Vt t)) ∂su2Haar) - mw * md * Z := by
      have hpt : (fun u : SU2 => (qdot u.1 W - mw) * (qdot u.1 D - md) * Real.exp (qdot u.1 (Vt t))) =
          fun u => ((qdot u.1 W * qdot u.1 D * Real.exp (qdot u.1 (Vt t)) -
            md * (qdot u.1 W * Real.exp (qdot u.1 (Vt t)))) -
            mw * (qdot u.1 D * Real.exp (qdot u.1 (Vt t)))) + (mw * md) * Real.exp (qdot u.1 (Vt t)) := by
        funext u; ring
      have hi1 : Integrable (fun u : SU2 => qdot u.1 W * qdot u.1 D * Real.exp (qdot u.1 (Vt t))) su2Haar :=
        (((continuous_qdot_su2 W).mul (continuous_qdot_su2 D)).mul (continuous_qdot_su2 (Vt t)).rexp).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hi2 : Integrable (fun u : SU2 => md * (qdot u.1 W * Real.exp (qdot u.1 (Vt t)))) su2Haar :=
        (continuous_const.mul ((continuous_qdot_su2 W).mul (continuous_qdot_su2 (Vt t)).rexp)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hi3 : Integrable (fun u : SU2 => mw * (qdot u.1 D * Real.exp (qdot u.1 (Vt t)))) su2Haar :=
        (continuous_const.mul ((continuous_qdot_su2 D).mul (continuous_qdot_su2 (Vt t)).rexp)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hi4 : Integrable (fun u : SU2 => (mw * md) * Real.exp (qdot u.1 (Vt t))) su2Haar :=
        (continuous_const.mul (continuous_qdot_su2 (Vt t)).rexp).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hi12 : Integrable (fun u : SU2 => qdot u.1 W * qdot u.1 D * Real.exp (qdot u.1 (Vt t)) -
          md * (qdot u.1 W * Real.exp (qdot u.1 (Vt t)))) su2Haar := hi1.sub hi2
      have hi123 : Integrable (fun u : SU2 => (qdot u.1 W * qdot u.1 D * Real.exp (qdot u.1 (Vt t)) -
          md * (qdot u.1 W * Real.exp (qdot u.1 (Vt t)))) -
          mw * (qdot u.1 D * Real.exp (qdot u.1 (Vt t)))) su2Haar := hi12.sub hi3
      rw [hpt, integral_add hi123 hi4, integral_sub hi12 hi3, integral_sub hi1 hi2,
        integral_const_mul, integral_const_mul, integral_const_mul, h1, h2]
      change (∫ u : SU2, qdot u.1 W * qdot u.1 D * Real.exp (qdot u.1 (Vt t)) ∂su2Haar) - md * (mw * Z) -
        mw * (md * Z) + mw * md * Z = _
      ring
    unfold su2Expect; rw [hexp, h1, h2]
    change ((∫ u : SU2, qdot u.1 W * qdot u.1 D * Real.exp (qdot u.1 (Vt t)) ∂su2Haar) - mw * md * Z) / Z =
      ((∫ u : SU2, qdot u.1 W * qdot u.1 D * Real.exp (qdot u.1 (Vt t)) ∂su2Haar) * Z - mw * Z * (md * Z)) / Z ^ 2
    field_simp [hZ_pos.ne']
  -- Cauchy–Schwarz + su2_boltzmann_directional_var_le_quarter twice!
  have hderiv_bd : ∀ t : ℝ,
      |su2Expect (Vt t) (fun u => (qdot u.1 W - su2Expect (Vt t) (fun v => qdot v.1 W)) *
        (qdot u.1 D - su2Expect (Vt t) (fun v => qdot v.1 D)))| ≤
      (1 / 4 : ℝ) * Real.sqrt (qnormSq W) * Real.sqrt (qnormSq D) := by
    intro t
    have hZ_pos : 0 < su2Z (Vt t) := su2Z_pos_local (Vt t)
    set A : SU2 → ℝ := fun u => qdot u.1 W - su2Expect (Vt t) (fun v => qdot v.1 W)
    set B : SU2 → ℝ := fun u => qdot u.1 D - su2Expect (Vt t) (fun v => qdot v.1 D)
    have hA_cont : Continuous A := (continuous_qdot_su2 W).sub continuous_const
    have hB_cont : Continuous B := (continuous_qdot_su2 D).sub continuous_const
    have hcs : (su2Expect (Vt t) (fun u => A u * B u)) ^ 2 ≤
        su2Var (Vt t) (fun u => qdot u.1 W) * su2Var (Vt t) (fun u => qdot u.1 D) := by
      have hquad : ∀ s : ℝ, 0 ≤ s ^ 2 * su2Var (Vt t) (fun u => qdot u.1 W) +
          2 * s * su2Expect (Vt t) (fun u => A u * B u) + su2Var (Vt t) (fun u => qdot u.1 D) := fun s => by
        have hnn : 0 ≤ su2Expect (Vt t) (fun u => (s * A u + B u) ^ 2) :=
          div_nonneg (integral_nonneg fun u => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) hZ_pos.le
        have hpt : (fun u : SU2 => (s * A u + B u) ^ 2 * Real.exp (qdot u.1 (Vt t))) =
            fun u => (s ^ 2 * (A u ^ 2 * Real.exp (qdot u.1 (Vt t))) +
              2 * s * (A u * B u * Real.exp (qdot u.1 (Vt t)))) + B u ^ 2 * Real.exp (qdot u.1 (Vt t)) := by
          funext u; ring
        have hi1 : Integrable (fun u : SU2 => s ^ 2 * (A u ^ 2 * Real.exp (qdot u.1 (Vt t)))) su2Haar :=
          (continuous_const.mul ((hA_cont.pow 2).mul (continuous_qdot_su2 (Vt t)).rexp)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hi2 : Integrable (fun u : SU2 => 2 * s * (A u * B u * Real.exp (qdot u.1 (Vt t)))) su2Haar :=
          (continuous_const.mul ((hA_cont.mul hB_cont).mul (continuous_qdot_su2 (Vt t)).rexp)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hi3 : Integrable (fun u : SU2 => B u ^ 2 * Real.exp (qdot u.1 (Vt t))) su2Haar :=
          ((hB_cont.pow 2).mul (continuous_qdot_su2 (Vt t)).rexp).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hi12 : Integrable (fun u : SU2 => s ^ 2 * (A u ^ 2 * Real.exp (qdot u.1 (Vt t))) +
            2 * s * (A u * B u * Real.exp (qdot u.1 (Vt t)))) su2Haar := hi1.add hi2
        unfold su2Var su2Expect at hnn ⊢
        rw [hpt, integral_add hi12 hi3, integral_add hi1 hi2, integral_const_mul, integral_const_mul] at hnn
        have hrew : (s ^ 2 * (∫ u : SU2, A u ^ 2 * Real.exp (qdot u.1 (Vt t)) ∂su2Haar) +
            2 * s * (∫ u : SU2, A u * B u * Real.exp (qdot u.1 (Vt t)) ∂su2Haar) +
            ∫ u : SU2, B u ^ 2 * Real.exp (qdot u.1 (Vt t)) ∂su2Haar) / su2Z (Vt t) =
            s ^ 2 * ((∫ u : SU2, A u ^ 2 * Real.exp (qdot u.1 (Vt t)) ∂su2Haar) / su2Z (Vt t)) +
            2 * s * ((∫ u : SU2, A u * B u * Real.exp (qdot u.1 (Vt t)) ∂su2Haar) / su2Z (Vt t)) +
            (∫ u : SU2, B u ^ 2 * Real.exp (qdot u.1 (Vt t)) ∂su2Haar) / su2Z (Vt t) := by ring
        change 0 ≤ s ^ 2 * ((∫ u : SU2, A u ^ 2 * Real.exp (qdot u.1 (Vt t)) ∂su2Haar) / su2Z (Vt t)) +
            2 * s * ((∫ u : SU2, A u * B u * Real.exp (qdot u.1 (Vt t)) ∂su2Haar) / su2Z (Vt t)) +
            (∫ u : SU2, B u ^ 2 * Real.exp (qdot u.1 (Vt t)) ∂su2Haar) / su2Z (Vt t)
        linarith
      by_cases hA0 : su2Var (Vt t) (fun u => qdot u.1 W) = 0
      · have hlin : ∀ s : ℝ, 0 ≤ 2 * s * su2Expect (Vt t) (fun u => A u * B u) +
            su2Var (Vt t) (fun u => qdot u.1 D) := fun s => by simpa [hA0] using hquad s
        have hzero : su2Expect (Vt t) (fun u => A u * B u) = 0 := by
          by_contra hne
          have := hlin (-(su2Var (Vt t) (fun u => qdot u.1 D) + 1) / (2 * su2Expect (Vt t) (fun u => A u * B u)))
          have hrew : 2 * (-(su2Var (Vt t) (fun u => qdot u.1 D) + 1) / (2 * su2Expect (Vt t) (fun u => A u * B u))) *
              su2Expect (Vt t) (fun u => A u * B u) + su2Var (Vt t) (fun u => qdot u.1 D) = -1 := by
            field_simp [hne]; ring
          linarith
        rw [hzero, hA0]; norm_num
      · have hApos : 0 < su2Var (Vt t) (fun u => qdot u.1 W) :=
          lt_of_le_of_ne (div_nonneg (integral_nonneg fun u => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) hZ_pos.le)
            (Ne.symm hA0)
        have hmin := hquad (-su2Expect (Vt t) (fun u => A u * B u) / su2Var (Vt t) (fun u => qdot u.1 W))
        have hrew : (-su2Expect (Vt t) (fun u => A u * B u) / su2Var (Vt t) (fun u => qdot u.1 W)) ^ 2 *
              su2Var (Vt t) (fun u => qdot u.1 W) +
            2 * (-su2Expect (Vt t) (fun u => A u * B u) / su2Var (Vt t) (fun u => qdot u.1 W)) *
              su2Expect (Vt t) (fun u => A u * B u) + su2Var (Vt t) (fun u => qdot u.1 D) =
            (su2Var (Vt t) (fun u => qdot u.1 W) * su2Var (Vt t) (fun u => qdot u.1 D) -
              su2Expect (Vt t) (fun u => A u * B u) ^ 2) / su2Var (Vt t) (fun u => qdot u.1 W) := by
          field_simp [hApos.ne']; ring
        rw [hrew, div_nonneg_iff] at hmin
        rcases hmin with ⟨h, _⟩ | ⟨_, h⟩ <;> linarith
    have hv1 := su2_boltzmann_directional_var_le_quarter (Vt t) W
    have hv2 := su2_boltzmann_directional_var_le_quarter (Vt t) D
    have hv2_nn : 0 ≤ su2Var (Vt t) (fun u => qdot u.1 D) :=
      div_nonneg (integral_nonneg fun u => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) hZ_pos.le
    have hsq : (su2Expect (Vt t) (fun u => A u * B u)) ^ 2 ≤
        ((1 / 4 : ℝ) * Real.sqrt (qnormSq W) * Real.sqrt (qnormSq D)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (qnormSq_nonneg W), Real.sq_sqrt (qnormSq_nonneg D)]
      have hprod := mul_le_mul hv1 hv2 hv2_nn (mul_nonneg (by norm_num) (qnormSq_nonneg W))
      linarith
    have hrhs_nn : 0 ≤ (1 / 4 : ℝ) * Real.sqrt (qnormSq W) * Real.sqrt (qnormSq D) := by positivity
    nlinarith [sq_abs (su2Expect (Vt t) (fun u => A u * B u)),
      sq_nonneg (|su2Expect (Vt t) (fun u => A u * B u)| - (1 / 4 : ℝ) * Real.sqrt (qnormSq W) * Real.sqrt (qnormSq D))]
  have hmvt := mvt_abs_sub_le zero_le_one (fun t _ => hΦ_deriv t) (fun t _ => hderiv_bd t)
    (right_mem_Icc.mpr zero_le_one) (left_mem_Icc.mpr zero_le_one)
  rw [hΦ1, hΦ0, sub_zero, abs_one, mul_one] at hmvt
  exact hmvt

/-- Corollary: `u ↦ β * su2Expect (β • (u.1 + R)) (qdot · W)` is chordal `((β²/4) * √(qnormSq W))`-Lip! -/
theorem su2_logZ_deriv_chordal_lip {β : ℝ} (hβ : 0 ≤ β) (R W : Fin 4 → ℝ) (u w : SU2) :
    |β * su2Expect (fun j => β * (u.1 j + R j)) (fun v => qdot v.1 W) -
     β * su2Expect (fun j => β * (w.1 j + R j)) (fun v => qdot v.1 W)| ≤
      (β ^ 2 / 4) * Real.sqrt (qnormSq W) * su2ChordDist u w := by
  rw [← mul_sub, abs_mul, abs_of_nonneg hβ]
  have h1 := su2_expect_qdot_lip (fun j => β * (w.1 j + R j)) (fun j => β * (u.1 j + R j)) W
  have hdiff : Real.sqrt (qnormSq ((fun j => β * (u.1 j + R j)) - (fun j => β * (w.1 j + R j)))) =
      β * su2ChordDist u w := by
    unfold su2ChordDist su2ChordSq
    have hsq : qnormSq ((fun j => β * (u.1 j + R j)) - (fun j => β * (w.1 j + R j))) =
        β ^ 2 * qnormSq (u.1 - w.1) := by
      unfold qnormSq qdot; simp only [Pi.sub_apply]; ring
    rw [hsq, Real.sqrt_mul (sq_nonneg β), Real.sqrt_sq hβ]
  rw [hdiff] at h1
  calc β * |su2Expect (fun j => β * (u.1 j + R j)) (fun v => qdot v.1 W) -
            su2Expect (fun j => β * (w.1 j + R j)) (fun v => qdot v.1 W)|
      ≤ β * ((1 / 4 : ℝ) * Real.sqrt (qnormSq W) * (β * su2ChordDist u w)) :=
        mul_le_mul_of_nonneg_left h1 hβ
    _ = (β ^ 2 / 4) * Real.sqrt (qnormSq W) * su2ChordDist u w := by ring

/-- **Master Decimated Single-Link Chordal-$W_1$ Contraction Theorem:**
For `Φ(R, u) := ∑ k : Fin 6, Real.log (su2Z (β • (u.1 + R k)))` with `∀ k, qnormSq (R k) ≤ 25`,
`qnormSq (R' k) ≤ 25`, and ANY chordal 1-Lipschitz `f : SU2 → ℝ`:
```
  |su2TiltedExpect (Φ R') f - su2TiltedExpect (Φ R) f|
    ≤ (β ^ 2 / 12) * Real.exp ((75 / 16) * β ^ 4) * ∑ k : Fin 6, Real.sqrt (qnormSq (R' k - R k)).
``` -/
theorem decimated_singleLink_chordal_w1_bound {β : ℝ} (hβ : 0 < β)
    (R R' : Fin 6 → Fin 4 → ℝ)
    (hR : ∀ k : Fin 6, qnormSq (R k) ≤ 25)
    (hR' : ∀ k : Fin 6, qnormSq (R' k) ≤ 25)
    {f : SU2 → ℝ} (hf : IsChordalLip1 f) :
    |su2TiltedExpect (fun u => ∑ k : Fin 6, Real.log (su2Z (fun j => β * (u.1 j + R' k j)))) f -
     su2TiltedExpect (fun u => ∑ k : Fin 6, Real.log (su2Z (fun j => β * (u.1 j + R k j)))) f| ≤
      (β ^ 2 / 12) * Real.exp ((75 / 16) * β ^ 4) * ∑ k : Fin 6, Real.sqrt (qnormSq (R' k - R k)) := by
  have hf_cont : Continuous f := by
    rw [Metric.continuous_iff]; intro x ε hε
    refine ⟨ε / 2, half_pos hε, fun y hy => ?_⟩
    rw [Real.dist_eq]
    have hd : su2ChordDist y x ≤ 2 * dist y x := by
      unfold su2ChordDist su2ChordSq qnormSq qdot
      rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
      have hcoord : ∀ k : Fin 4, |y.1 k - x.1 k| ≤ dist y x := fun k => by
        have h1 : dist (y.1 k) (x.1 k) ≤ dist y.1 x.1 := dist_le_pi_dist y.1 x.1 k
        simpa [Real.dist_eq, Subtype.dist_eq] using h1
      have hsq : ∀ k : Fin 4, (y.1 k - x.1 k) ^ 2 ≤ dist y x ^ 2 := fun k => by
        have := pow_le_pow_left₀ (abs_nonneg _) (hcoord k) 2; rwa [sq_abs] at this
      have h0 := hsq 0; have h1 := hsq 1; have h2 := hsq 2; have h3 := hsq 3
      simp only [Pi.sub_apply]; nlinarith
    exact (hf y x).trans_lt (by linarith)
  let W : Fin 6 → Fin 4 → ℝ := fun k => R' k - R k
  let Rt : ℝ → Fin 6 → Fin 4 → ℝ := fun t k j => R k j + t * W k j
  let Φ : ℝ → SU2 → ℝ := fun t u => ∑ k : Fin 6, Real.log (su2Z (fun j => β * (u.1 j + Rt t k j)))
  let Ψ : ℝ → ℝ := fun t => su2TiltedExpect (Φ t) f
  have hΨ0 : Ψ 0 = su2TiltedExpect (fun u => ∑ k : Fin 6, Real.log (su2Z (fun j => β * (u.1 j + R k j)))) f := by
    unfold Ψ; congr 1; funext u; dsimp only [Φ, Rt]; refine Finset.sum_congr rfl fun k _ => ?_
    congr 2; funext j; simp
  have hΨ1 : Ψ 1 = su2TiltedExpect (fun u => ∑ k : Fin 6, Real.log (su2Z (fun j => β * (u.1 j + R' k j)))) f := by
    unfold Ψ; congr 1; funext u; dsimp only [Φ, Rt, W]; refine Finset.sum_congr rfl fun k _ => ?_
    congr 2; funext j; simp
  -- Convexity: for t ∈ [0, 1] and k : Fin 6, qnormSq (Rt t k) ≤ 25!
  have hRt_bd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ k : Fin 6, qnormSq (Rt t k) ≤ 25 := by
    intro t ht k
    have hrew : Rt t k = fun j => (1 - t) * R k j + t * R' k j := funext fun j => by
      dsimp only [Rt, W]; simp only [Pi.sub_apply]; ring
    rw [hrew]
    have hexp : qnormSq (fun j => (1 - t) * R k j + t * R' k j) =
        (1 - t) ^ 2 * qnormSq (R k) + 2 * (1 - t) * t * qdot (R k) (R' k) + t ^ 2 * qnormSq (R' k) := by
      unfold qnormSq qdot; ring
    have hdot_le : qdot (R k) (R' k) ≤ 25 := by
      have hcs := qdot_sq_le (R k) (R' k)
      have h1 := hR k; have h2 := hR' k
      have hsq : qdot (R k) (R' k) ^ 2 ≤ 25 ^ 2 := hcs.trans (by nlinarith [qnormSq_nonneg (R k), qnormSq_nonneg (R' k)])
      nlinarith [sq_nonneg (25 - qdot (R k) (R' k))]
    rw [hexp]
    have h1 := hR k; have h2 := hR' k
    nlinarith [ht.1, ht.2, sq_nonneg (1 - t), sq_nonneg t, mul_nonneg (sub_nonneg.mpr ht.2) ht.1]
  have hΦ_cont : ∀ t : ℝ, Continuous (Φ t) := fun t =>
    continuous_finset_sum' _ fun k _ =>
      (continuous_su2Z_of_continuous fun j => continuous_const.mul ((continuous_su2_coord j).add continuous_const)).log
        fun u => (su2Z_pos_local _).ne'
  -- Step 1: Differentiate t ↦ Φ t u and t ↦ Ψ t on t ∈ [0, 1]
  let hterm : ℝ → Fin 6 → SU2 → ℝ := fun t k u =>
    β * su2Expect (fun j => β * (u.1 j + Rt t k j)) (fun v => qdot v.1 (W k))
  let Φ' : ℝ → SU2 → ℝ := fun t u => ∑ k : Fin 6, hterm t k u
  have hdot_le_su2 : ∀ (v : Fin 4 → ℝ) (u : SU2), |qdot u.1 v| ≤ Real.sqrt (qnormSq v) := fun v u => by
    have hcs := qdot_sq_le u.1 v; rw [qnormSq_su2, one_mul] at hcs
    have hsq : qdot u.1 v ^ 2 ≤ Real.sqrt (qnormSq v) ^ 2 := by rwa [Real.sq_sqrt (qnormSq_nonneg v)]
    have habs := sq_le_sq.mp hsq; rwa [abs_of_nonneg (Real.sqrt_nonneg _)] at habs
  have hterm_cont : ∀ t k, Continuous (hterm t k) := fun t k => by
    refine continuous_const.mul ?_
    unfold su2Expect
    refine Continuous.div ?_
      (continuous_su2Z_of_continuous fun j => continuous_const.mul ((continuous_su2_coord j).add continuous_const))
      fun u => (su2Z_pos_local _).ne'
    -- Bound numerator integrand uniformly on compact SU2 × SU2
    have hprod_cont : Continuous (fun p : SU2 × SU2 =>
        qdot p.2.1 (W k) * Real.exp (qdot p.2.1 (fun j => β * (p.1.1 j + Rt t k j)))) := by
      have hq : Continuous (fun p : SU2 × SU2 => qdot p.2.1 (fun j => β * (p.1.1 j + Rt t k j))) := by
        unfold qdot
        have hcomp : ∀ j : Fin 4, Continuous (fun p : SU2 × SU2 => p.2.1 j * (β * (p.1.1 j + Rt t k j))) := fun j =>
          ((continuous_su2_coord j).comp continuous_snd).mul
            (continuous_const.mul (((continuous_su2_coord j).comp continuous_fst).add continuous_const))
        exact (((hcomp 0).add (hcomp 1)).add (hcomp 2)).add (hcomp 3)
      exact ((continuous_qdot_su2 (W k)).comp continuous_snd).mul hq.rexp
    obtain ⟨p0, _, hp0⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hprod_cont.norm.continuousOn
    exact continuous_of_dominated
      (fun u => (hprod_cont.comp ((continuous_const (y := u)).prodMk continuous_id)).aestronglyMeasurable)
      (fun u => Eventually.of_forall fun v => hp0 (Set.mem_univ (u, v)))
      (integrable_const _)
      (Eventually.of_forall fun v => hprod_cont.comp (continuous_id.prodMk (continuous_const (y := v))))
  have hΦ'_cont : ∀ t, Continuous (Φ' t) := fun t => continuous_finset_sum' _ fun k _ => hterm_cont t k
  have hΦ_deriv : ∀ u : SU2, ∀ t : ℝ, HasDerivAt (fun s => Φ s u) (Φ' t u) t := fun u t => by
    dsimp only [Φ, Φ']
    have hsum : ∀ k : Fin 6, HasDerivAt (fun s => Real.log (su2Z (fun j => β * (u.1 j + Rt s k j)))) (hterm t k u) t := by
      intro k
      set V0 : Fin 4 → ℝ := fun j => β * (u.1 j + R k j)
      set Dk : Fin 4 → ℝ := fun j => β * W k j
      have hZ_d : HasDerivAt (fun s => su2Z (fun j => β * (u.1 j + Rt s k j)))
          (∫ v : SU2, qdot v.1 Dk * Real.exp (qdot v.1 (fun j => β * (u.1 j + Rt t k j))) ∂su2Haar) t := by
        set Mv := Real.sqrt (qnormSq V0)
        set Md := Real.sqrt (qnormSq Dk)
        exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := su2Haar)
          (F := fun s v => Real.exp (qdot v.1 (fun j => β * (u.1 j + Rt s k j))))
          (F' := fun s v => qdot v.1 Dk * Real.exp (qdot v.1 (fun j => β * (u.1 j + Rt s k j))))
          (bound := fun _ => Md * Real.exp (Mv + (|t| + 1) * Md))
          (Metric.ball_mem_nhds t one_pos)
          (Eventually.of_forall fun s => (continuous_qdot_su2 _).rexp.aestronglyMeasurable)
          ((continuous_qdot_su2 _).rexp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          ((continuous_qdot_su2 Dk).mul (continuous_qdot_su2 _).rexp).aestronglyMeasurable
          (Eventually.of_forall fun v s hs => by
            rw [Metric.mem_ball, Real.dist_eq] at hs
            have hs_le : |s| ≤ |t| + 1 := by linarith [abs_sub_abs_le_abs_sub s t]
            have hlin : qdot v.1 (fun j => β * (u.1 j + Rt s k j)) = qdot v.1 V0 + s * qdot v.1 Dk := by
              unfold qdot V0 Dk Rt; ring
            have hle : qdot v.1 (fun j => β * (u.1 j + Rt s k j)) ≤ Mv + (|t| + 1) * Md := by
              rw [hlin]
              have h1 : qdot v.1 V0 ≤ Mv := (le_abs_self _).trans (hdot_le_su2 V0 v)
              have h2 : s * qdot v.1 Dk ≤ (|t| + 1) * Md := (le_abs_self _).trans (by
                rw [abs_mul]; exact mul_le_mul hs_le (hdot_le_su2 Dk v) (abs_nonneg _) (by positivity))
              linarith
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
            exact mul_le_mul (hdot_le_su2 Dk v) (Real.exp_le_exp.mpr hle) (Real.exp_pos _).le (by positivity))
          (integrable_const _)
          (Eventually.of_forall fun v s _ => by
            have hlin : ∀ x, qdot v.1 (fun j => β * (u.1 j + Rt x k j)) = qdot v.1 V0 + x * qdot v.1 Dk := fun x => by
              unfold qdot V0 Dk Rt; ring
            simp_rw [hlin]
            have hd : HasDerivAt (fun x => qdot v.1 V0 + x * qdot v.1 Dk) (qdot v.1 Dk) s := by
              simpa using ((hasDerivAt_id s).mul_const (qdot v.1 Dk)).const_add (qdot v.1 V0)
            convert hd.exp using 1; ring)).2
      convert hZ_d.log (su2Z_pos_local _).ne' using 1
      dsimp only [hterm]; unfold su2Expect
      have hpull : (fun v : SU2 => qdot v.1 Dk * Real.exp (qdot v.1 (fun j => β * (u.1 j + Rt t k j)))) =
          fun v => β * (qdot v.1 (W k) * Real.exp (qdot v.1 (fun j => β * (u.1 j + Rt t k j)))) := by
        funext v; unfold qdot Dk; ring
      rw [hpull, integral_const_mul, mul_div_assoc]
    convert HasDerivAt.fun_sum (u := Finset.univ) (fun k _ => hsum k) using 1
  -- Differentiate Ψ(t) = (∫ f exp(Φ t)) / (∫ exp(Φ t))
  have hΨ_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt Ψ
      (su2TiltedExpect (Φ t) (fun u => (f u - su2TiltedExpect (Φ t) f) *
        (Φ' t u - su2TiltedExpect (Φ t) (Φ' t)))) t := by
    intro t _
    have hZ_pos : 0 < su2TiltedZ (Φ t) := su2TiltedZ_pos (hΦ_cont t)
    -- Uniform bounds on Φ s u and |Φ' s u| for s ∈ ball t 1
    let Mw : ℝ := ∑ k : Fin 6, Real.sqrt (qnormSq (W k))
    let MR : ℝ := ∑ k : Fin 6, Real.sqrt (qnormSq (R k))
    have hΦ_le : ∀ s ∈ Metric.ball t 1, ∀ u : SU2, Φ s u ≤ β * (6 + MR + (|t| + 1) * Mw) := fun s hs u => by
      rw [Metric.mem_ball, Real.dist_eq] at hs
      have hs_le : |s| ≤ |t| + 1 := by linarith [abs_sub_abs_le_abs_sub s t]
      dsimp only [Φ]
      have hterm_le : ∀ k : Fin 6, Real.log (su2Z (fun j => β * (u.1 j + Rt s k j))) ≤
          β * (1 + Real.sqrt (qnormSq (R k)) + (|t| + 1) * Real.sqrt (qnormSq (W k))) := fun k => by
        rw [Real.log_le_iff_le_exp (su2Z_pos_local _)]
        unfold su2Z
        calc ∫ v : SU2, Real.exp (qdot v.1 (fun j => β * (u.1 j + Rt s k j))) ∂su2Haar
            ≤ ∫ _v : SU2, Real.exp (β * (1 + Real.sqrt (qnormSq (R k)) + (|t| + 1) * Real.sqrt (qnormSq (W k)))) ∂su2Haar :=
              integral_mono
                ((continuous_qdot_su2 _).rexp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
                (integrable_const _) fun v => by
                  apply Real.exp_le_exp.mpr
                  have hlin : qdot v.1 (fun j => β * (u.1 j + Rt s k j)) =
                      β * (qdot v.1 u.1 + qdot v.1 (R k) + s * qdot v.1 (W k)) := by
                    unfold qdot Rt; ring
                  rw [hlin]
                  refine mul_le_mul_of_nonneg_left ?_ hβ.le
                  have h1 : qdot v.1 u.1 ≤ 1 := by
                    have := hdot_le_su2 u.1 v; rw [qnormSq_su2, Real.sqrt_one] at this
                    exact (le_abs_self _).trans this
                  have h2 : qdot v.1 (R k) ≤ Real.sqrt (qnormSq (R k)) := (le_abs_self _).trans (hdot_le_su2 (R k) v)
                  have h3 : s * qdot v.1 (W k) ≤ (|t| + 1) * Real.sqrt (qnormSq (W k)) := (le_abs_self _).trans (by
                    rw [abs_mul]; exact mul_le_mul hs_le (hdot_le_su2 (W k) v) (abs_nonneg _) (by positivity))
                  linarith
          _ = Real.exp (β * (1 + Real.sqrt (qnormSq (R k)) + (|t| + 1) * Real.sqrt (qnormSq (W k)))) := by
              simp [integral_const]
      calc ∑ k : Fin 6, Real.log (su2Z (fun j => β * (u.1 j + Rt s k j)))
          ≤ ∑ k : Fin 6, β * (1 + Real.sqrt (qnormSq (R k)) + (|t| + 1) * Real.sqrt (qnormSq (W k))) :=
            Finset.sum_le_sum fun k _ => hterm_le k
        _ = β * (6 + MR + (|t| + 1) * Mw) := by
            dsimp only [MR, Mw]; rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
              ← Finset.mul_sum]; simp
    have hΦ'_le : ∀ s : ℝ, ∀ u : SU2, |Φ' s u| ≤ β * Mw := fun s u => by
      dsimp only [Φ', Mw]
      calc |∑ k : Fin 6, hterm s k u| ≤ ∑ k : Fin 6, |hterm s k u| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k : Fin 6, β * Real.sqrt (qnormSq (W k)) := Finset.sum_le_sum fun k _ => by
            dsimp only [hterm]; rw [abs_mul, abs_of_pos hβ]
            refine mul_le_mul_of_nonneg_left ?_ hβ.le
            unfold su2Expect; rw [abs_div, abs_of_pos (su2Z_pos_local _), div_le_iff₀ (su2Z_pos_local _)]
            calc |∫ v : SU2, qdot v.1 (W k) * Real.exp (qdot v.1 (fun j => β * (u.1 j + Rt s k j))) ∂su2Haar|
                ≤ ∫ v : SU2, |qdot v.1 (W k) * Real.exp (qdot v.1 (fun j => β * (u.1 j + Rt s k j)))| ∂su2Haar :=
                  abs_integral_le_integral_abs
              _ ≤ ∫ v : SU2, Real.sqrt (qnormSq (W k)) * Real.exp (qdot v.1 (fun j => β * (u.1 j + Rt s k j))) ∂su2Haar :=
                  integral_mono
                    (((continuous_qdot_su2 (W k)).mul (continuous_qdot_su2 _).rexp).abs.integrable_of_hasCompactSupport
                      (HasCompactSupport.of_compactSpace _))
                    ((continuous_const.mul (continuous_qdot_su2 _).rexp).integrable_of_hasCompactSupport
                      (HasCompactSupport.of_compactSpace _))
                    fun v => by
                      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
                      exact mul_le_mul_of_nonneg_right (hdot_le_su2 (W k) v) (Real.exp_pos _).le
              _ = Real.sqrt (qnormSq (W k)) * su2Z (fun j => β * (u.1 j + Rt s k j)) := by
                  unfold su2Z; rw [integral_const_mul]
        _ = β * ∑ k : Fin 6, Real.sqrt (qnormSq (W k)) := (Finset.mul_sum _ _ _).symm
    have hdiff_gen : ∀ (g : SU2 → ℝ), Continuous g →
        HasDerivAt (fun s => ∫ u : SU2, g u * Real.exp (Φ s u) ∂su2Haar)
          (∫ u : SU2, g u * Φ' t u * Real.exp (Φ t u) ∂su2Haar) t := by
      intro g hg
      obtain ⟨ug, _, hug⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hg.abs.continuousOn
      set Kg := |g ug|
      let B := Kg * (β * Mw) * Real.exp (β * (6 + MR + (|t| + 1) * Mw))
      exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := su2Haar)
        (F := fun s u => g u * Real.exp (Φ s u))
        (F' := fun s u => g u * Φ' s u * Real.exp (Φ s u))
        (bound := fun _ => B) (Metric.ball_mem_nhds t one_pos)
        (Eventually.of_forall fun s => (hg.mul (hΦ_cont s).rexp).aestronglyMeasurable)
        ((hg.mul (hΦ_cont t).rexp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        ((hg.mul (hΦ'_cont t)).mul (hΦ_cont t).rexp).aestronglyMeasurable
        (Eventually.of_forall fun u s hs => by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul (mul_le_mul (hug (Set.mem_univ u)) (hΦ'_le s u) (abs_nonneg _) (abs_nonneg _))
            (Real.exp_le_exp.mpr (hΦ_le s hs u)) (Real.exp_pos _).le (by positivity))
        (integrable_const B)
        (Eventually.of_forall fun u s _ => by
          convert ((hΦ_deriv u s).exp).const_mul (g u) using 1; ring)).2
    have hnum_d := hdiff_gen f hf_cont
    have hden_d : HasDerivAt (fun s => su2TiltedZ (Φ s))
        (∫ u : SU2, Φ' t u * Real.exp (Φ t u) ∂su2Haar) t := by
      simpa [su2TiltedZ] using hdiff_gen (fun _ => 1) continuous_const
    have hquot := hnum_d.div hden_d hZ_pos.ne'
    have hΨ_fun : Ψ = (fun s => ∫ u : SU2, f u * Real.exp (Φ s u) ∂su2Haar) / (fun s => su2TiltedZ (Φ s)) :=
      funext fun _ => rfl
    rw [hΨ_fun]; convert hquot using 1
    set Z := su2TiltedZ (Φ t)
    set mf := su2TiltedExpect (Φ t) f
    set mφ := su2TiltedExpect (Φ t) (Φ' t)
    have h1 : ∫ u : SU2, f u * Real.exp (Φ t u) ∂su2Haar = mf * Z := (div_mul_cancel₀ _ hZ_pos.ne').symm
    have h2 : ∫ u : SU2, Φ' t u * Real.exp (Φ t u) ∂su2Haar = mφ * Z := (div_mul_cancel₀ _ hZ_pos.ne').symm
    have hexp : ∫ u : SU2, (f u - mf) * (Φ' t u - mφ) * Real.exp (Φ t u) ∂su2Haar =
        (∫ u : SU2, f u * Φ' t u * Real.exp (Φ t u) ∂su2Haar) - mf * mφ * Z := by
      have hpt : (fun u : SU2 => (f u - mf) * (Φ' t u - mφ) * Real.exp (Φ t u)) =
          fun u => ((f u * Φ' t u * Real.exp (Φ t u) - mφ * (f u * Real.exp (Φ t u))) -
            mf * (Φ' t u * Real.exp (Φ t u))) + (mf * mφ) * Real.exp (Φ t u) := by funext u; ring
      have hi1 : Integrable (fun u : SU2 => f u * Φ' t u * Real.exp (Φ t u)) su2Haar :=
        ((hf_cont.mul (hΦ'_cont t)).mul (hΦ_cont t).rexp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hi2 : Integrable (fun u : SU2 => mφ * (f u * Real.exp (Φ t u))) su2Haar :=
        (continuous_const.mul (hf_cont.mul (hΦ_cont t).rexp)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hi3 : Integrable (fun u : SU2 => mf * (Φ' t u * Real.exp (Φ t u))) su2Haar :=
        (continuous_const.mul ((hΦ'_cont t).mul (hΦ_cont t).rexp)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hi4 : Integrable (fun u : SU2 => (mf * mφ) * Real.exp (Φ t u)) su2Haar :=
        (continuous_const.mul (hΦ_cont t).rexp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hi12 : Integrable (fun u : SU2 => f u * Φ' t u * Real.exp (Φ t u) - mφ * (f u * Real.exp (Φ t u))) su2Haar :=
        hi1.sub hi2
      have hi123 : Integrable (fun u : SU2 => (f u * Φ' t u * Real.exp (Φ t u) - mφ * (f u * Real.exp (Φ t u))) -
          mf * (Φ' t u * Real.exp (Φ t u))) su2Haar := hi12.sub hi3
      rw [hpt, integral_add hi123 hi4, integral_sub hi12 hi3, integral_sub hi1 hi2,
        integral_const_mul, integral_const_mul, integral_const_mul, h1, h2]
      change (∫ u : SU2, f u * Φ' t u * Real.exp (Φ t u) ∂su2Haar) - mφ * (mf * Z) - mf * (mφ * Z) + mf * mφ * Z = _
      ring
    unfold su2TiltedExpect; rw [hexp, h1, h2]
    change ((∫ u : SU2, f u * Φ' t u * Real.exp (Φ t u) ∂su2Haar) - mf * mφ * Z) / Z =
      ((∫ u : SU2, f u * Φ' t u * Real.exp (Φ t u) ∂su2Haar) * Z - mf * Z * (mφ * Z)) / Z ^ 2
    field_simp [hZ_pos.ne']
  -- Step 2: Bound |Ψ'(t)| on t ∈ [0, 1] via Holley–Stroock + su2_vmf_poincare_three_lip + Cauchy–Schwarz!
  have hΨ'_bd : ∀ t ∈ Icc (0 : ℝ) 1,
      |su2TiltedExpect (Φ t) (fun u => (f u - su2TiltedExpect (Φ t) f) *
        (Φ' t u - su2TiltedExpect (Φ t) (Φ' t)))| ≤
      (β ^ 2 / 12) * Real.exp ((75 / 16 : ℝ) * β ^ 4) * ∑ k : Fin 6, Real.sqrt (qnormSq (W k)) := by
    intro t ht
    have hZ_pos : 0 < su2TiltedZ (Φ t) := su2TiltedZ_pos (hΦ_cont t)
    -- Tangent decomposition Φ t u = c_t + qdot u V_t + δ_t u with -(75/16) β⁴ ≤ δ_t u ≤ 0!
    let s0 : Fin 6 → ℝ := fun k => β ^ 2 * (1 + qnormSq (Rt t k))
    have hs0_pos : ∀ k : Fin 6, 0 < s0 k := fun k => by
      dsimp only [s0]; have := qnormSq_nonneg (Rt t k); positivity
    let c_t : ℝ := ∑ k : Fin 6, psiSU2 (s0 k)
    let V_t : Fin 4 → ℝ := fun j => ∑ k : Fin 6, (2 * β ^ 2 * psiSU2' (s0 k)) * Rt t k j
    let δ_k : Fin 6 → SU2 → ℝ := fun k u =>
      psiSU2 (qnormSq (fun j => β * (u.1 j + Rt t k j))) - psiSU2 (s0 k) -
        psiSU2' (s0 k) * (qnormSq (fun j => β * (u.1 j + Rt t k j)) - s0 k)
    let δ_t : SU2 → ℝ := fun u => ∑ k : Fin 6, δ_k k u
    have hdec : ∀ u : SU2, Φ t u = c_t + qdot u.1 V_t + δ_t u := fun u => by
      have hterm_eq : ∀ k : Fin 6, Real.log (su2Z (fun j => β * (u.1 j + Rt t k j))) =
          psiSU2 (s0 k) + (2 * β ^ 2 * psiSU2' (s0 k)) * qdot u.1 (Rt t k) + δ_k k u := fun k => by
        rw [log_su2Z_eq_psiSU2]
        have hs_diff : qnormSq (fun j => β * (u.1 j + Rt t k j)) - s0 k = 2 * β ^ 2 * qdot u.1 (Rt t k) := by
          dsimp only [s0]; have hu := u.2; unfold qnormSq qdot
          linear_combination β ^ 2 * hu
        dsimp only [δ_k]; rw [hs_diff]; ring
      dsimp only [Φ, c_t, V_t, δ_t]
      simp_rw [hterm_eq, Finset.sum_add_distrib]
      have hq : qdot u.1 (fun j => ∑ k : Fin 6, (2 * β ^ 2 * psiSU2' (s0 k)) * Rt t k j) =
          ∑ k : Fin 6, (2 * β ^ 2 * psiSU2' (s0 k)) * qdot u.1 (Rt t k) := by
        unfold qdot
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [hq]
    have hδ_bd : ∀ u : SU2, -((75 / 16 : ℝ) * β ^ 4) ≤ δ_t u ∧ δ_t u ≤ 0 := fun u => by
      have hk_bd : ∀ k : Fin 6, -((25 / 32 : ℝ) * β ^ 4) ≤ δ_k k u ∧ δ_k k u ≤ 0 := fun k => by
        have hts := psiSU2_tangent_sandwich (hs0_pos k) (qnormSq_nonneg (fun j => β * (u.1 j + Rt t k j)))
        have hs_diff : qnormSq (fun j => β * (u.1 j + Rt t k j)) - s0 k = 2 * β ^ 2 * qdot u.1 (Rt t k) := by
          dsimp only [s0]; have hu := u.2; unfold qnormSq qdot
          linear_combination β ^ 2 * hu
        have hsq_le : (qnormSq (fun j => β * (u.1 j + Rt t k j)) - s0 k) ^ 2 ≤ 100 * β ^ 4 := by
          rw [hs_diff]
          have hcs := qdot_sq_le u.1 (Rt t k); rw [qnormSq_su2, one_mul] at hcs
          have h25 := hRt_bd t ht k
          have hdot2 : qdot u.1 (Rt t k) ^ 2 ≤ 25 := hcs.trans h25
          have hpow : (2 * β ^ 2 * qdot u.1 (Rt t k)) ^ 2 = 4 * β ^ 4 * qdot u.1 (Rt t k) ^ 2 := by ring
          rw [hpow]; nlinarith [sq_nonneg (β ^ 2)]
        refine ⟨?_, hts.2⟩
        dsimp only [δ_k]; linarith [hts.1]
      dsimp only [δ_t]
      refine ⟨?_, Finset.sum_nonpos fun k _ => (hk_bd k).2⟩
      calc -((75 / 16 : ℝ) * β ^ 4) = ∑ _k : Fin 6, -((25 / 32 : ℝ) * β ^ 4) := by simp; ring
        _ ≤ ∑ k : Fin 6, δ_k k u := Finset.sum_le_sum fun k _ => (hk_bd k).1
    -- Holley–Stroock + vMF Poincaré for any chordal L-Lip continuous function G!
    have hHS_poinc : ∀ (G : SU2 → ℝ) (L : ℝ), Continuous G → 0 ≤ L →
        (∀ u w : SU2, |G u - G w| ≤ L * su2ChordDist u w) →
        su2TiltedVar (Φ t) G ≤ (1 / 3 : ℝ) * Real.exp ((75 / 16 : ℝ) * β ^ 4) * L ^ 2 := by
      intro G L hG hL_nn hG_lip
      have h1 := holley_stroock_su2Var_le c_t (-((75 / 16 : ℝ) * β ^ 4)) 0 V_t (hΦ_cont t) hG hdec hδ_bd
      have h2 := su2_vmf_poincare_three_lip_scaled V_t hL_nn hG_lip
      rw [zero_sub, neg_neg] at h1
      calc su2TiltedVar (Φ t) G ≤ Real.exp ((75 / 16 : ℝ) * β ^ 4) * su2Var V_t G := h1
        _ ≤ Real.exp ((75 / 16 : ℝ) * β ^ 4) * ((1 / 3 : ℝ) * L ^ 2) :=
            mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
        _ = (1 / 3 : ℝ) * Real.exp ((75 / 16 : ℝ) * β ^ 4) * L ^ 2 := by ring
    -- Linearity of covariance over k : Fin 6
    have hcov_sum : su2TiltedExpect (Φ t) (fun u => (f u - su2TiltedExpect (Φ t) f) *
          (Φ' t u - su2TiltedExpect (Φ t) (Φ' t))) =
        ∑ k : Fin 6, su2TiltedExpect (Φ t) (fun u => (f u - su2TiltedExpect (Φ t) f) *
          (hterm t k u - su2TiltedExpect (Φ t) (hterm t k))) := by
      have hm_sum : su2TiltedExpect (Φ t) (Φ' t) = ∑ k : Fin 6, su2TiltedExpect (Φ t) (hterm t k) := by
        unfold su2TiltedExpect; rw [← Finset.sum_div]; congr 1
        dsimp only [Φ']
        simp_rw [Finset.sum_mul]
        exact integral_finset_sum' Finset.univ fun k _ =>
          ((hterm_cont t k).mul (hΦ_cont t).rexp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hpt : (fun u : SU2 => (f u - su2TiltedExpect (Φ t) f) * (Φ' t u - su2TiltedExpect (Φ t) (Φ' t)) * Real.exp (Φ t u)) =
          fun u => ∑ k : Fin 6, (f u - su2TiltedExpect (Φ t) f) * (hterm t k u - su2TiltedExpect (Φ t) (hterm t k)) * Real.exp (Φ t u) := by
        funext u; rw [hm_sum]; dsimp only [Φ']
        rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
      change (∫ u : SU2, (f u - su2TiltedExpect (Φ t) f) * (Φ' t u - su2TiltedExpect (Φ t) (Φ' t)) * Real.exp (Φ t u) ∂su2Haar) / su2TiltedZ (Φ t) =
        ∑ k : Fin 6, (∫ u : SU2, (f u - su2TiltedExpect (Φ t) f) * (hterm t k u - su2TiltedExpect (Φ t) (hterm t k)) * Real.exp (Φ t u) ∂su2Haar) / su2TiltedZ (Φ t)
      rw [← Finset.sum_div]; congr 1; rw [hpt]
      exact integral_finset_sum' Finset.univ fun k _ =>
        (((hf_cont.sub continuous_const).mul ((hterm_cont t k).sub continuous_const)).mul (hΦ_cont t).rexp).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    -- Cauchy–Schwarz under Φ t for each k : Fin 6!
    have hcov_k : ∀ k : Fin 6,
        |su2TiltedExpect (Φ t) (fun u => (f u - su2TiltedExpect (Φ t) f) *
          (hterm t k u - su2TiltedExpect (Φ t) (hterm t k)))| ≤
        (β ^ 2 / 12) * Real.exp ((75 / 16 : ℝ) * β ^ 4) * Real.sqrt (qnormSq (W k)) := by
      intro k
      set A : SU2 → ℝ := fun u => f u - su2TiltedExpect (Φ t) f
      set B : SU2 → ℝ := fun u => hterm t k u - su2TiltedExpect (Φ t) (hterm t k)
      have hA_cont : Continuous A := hf_cont.sub continuous_const
      have hB_cont : Continuous B := (hterm_cont t k).sub continuous_const
      have hcs : (su2TiltedExpect (Φ t) (fun u => A u * B u)) ^ 2 ≤
          su2TiltedVar (Φ t) f * su2TiltedVar (Φ t) (hterm t k) := by
        have hquad : ∀ s : ℝ, 0 ≤ s ^ 2 * su2TiltedVar (Φ t) f +
            2 * s * su2TiltedExpect (Φ t) (fun u => A u * B u) + su2TiltedVar (Φ t) (hterm t k) := fun s => by
          have hnn : 0 ≤ su2TiltedExpect (Φ t) (fun u => (s * A u + B u) ^ 2) :=
            div_nonneg (integral_nonneg fun u => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) hZ_pos.le
          have hpt : (fun u : SU2 => (s * A u + B u) ^ 2 * Real.exp (Φ t u)) =
              fun u => (s ^ 2 * (A u ^ 2 * Real.exp (Φ t u)) + 2 * s * (A u * B u * Real.exp (Φ t u))) +
                B u ^ 2 * Real.exp (Φ t u) := by funext u; ring
          have hi1 : Integrable (fun u : SU2 => s ^ 2 * (A u ^ 2 * Real.exp (Φ t u))) su2Haar :=
            (continuous_const.mul ((hA_cont.pow 2).mul (hΦ_cont t).rexp)).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
          have hi2 : Integrable (fun u : SU2 => 2 * s * (A u * B u * Real.exp (Φ t u))) su2Haar :=
            (continuous_const.mul ((hA_cont.mul hB_cont).mul (hΦ_cont t).rexp)).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
          have hi3 : Integrable (fun u : SU2 => B u ^ 2 * Real.exp (Φ t u)) su2Haar :=
            ((hB_cont.pow 2).mul (hΦ_cont t).rexp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
          have hi12 : Integrable (fun u : SU2 => s ^ 2 * (A u ^ 2 * Real.exp (Φ t u)) +
              2 * s * (A u * B u * Real.exp (Φ t u))) su2Haar := hi1.add hi2
          unfold su2TiltedVar su2TiltedExpect at hnn ⊢
          rw [hpt, integral_add hi12 hi3, integral_add hi1 hi2, integral_const_mul, integral_const_mul] at hnn
          have hrew : (s ^ 2 * (∫ u : SU2, A u ^ 2 * Real.exp (Φ t u) ∂su2Haar) +
              2 * s * (∫ u : SU2, A u * B u * Real.exp (Φ t u) ∂su2Haar) +
              ∫ u : SU2, B u ^ 2 * Real.exp (Φ t u) ∂su2Haar) / su2TiltedZ (Φ t) =
              s ^ 2 * ((∫ u : SU2, A u ^ 2 * Real.exp (Φ t u) ∂su2Haar) / su2TiltedZ (Φ t)) +
              2 * s * ((∫ u : SU2, A u * B u * Real.exp (Φ t u) ∂su2Haar) / su2TiltedZ (Φ t)) +
              (∫ u : SU2, B u ^ 2 * Real.exp (Φ t u) ∂su2Haar) / su2TiltedZ (Φ t) := by ring
          change 0 ≤ s ^ 2 * ((∫ u : SU2, A u ^ 2 * Real.exp (Φ t u) ∂su2Haar) / su2TiltedZ (Φ t)) +
              2 * s * ((∫ u : SU2, A u * B u * Real.exp (Φ t u) ∂su2Haar) / su2TiltedZ (Φ t)) +
              (∫ u : SU2, B u ^ 2 * Real.exp (Φ t u) ∂su2Haar) / su2TiltedZ (Φ t)
          linarith
        by_cases hA0 : su2TiltedVar (Φ t) f = 0
        · have hlin : ∀ s : ℝ, 0 ≤ 2 * s * su2TiltedExpect (Φ t) (fun u => A u * B u) +
              su2TiltedVar (Φ t) (hterm t k) := fun s => by simpa [hA0] using hquad s
          have hzero : su2TiltedExpect (Φ t) (fun u => A u * B u) = 0 := by
            by_contra hne
            have := hlin (-(su2TiltedVar (Φ t) (hterm t k) + 1) / (2 * su2TiltedExpect (Φ t) (fun u => A u * B u)))
            have hrew : 2 * (-(su2TiltedVar (Φ t) (hterm t k) + 1) / (2 * su2TiltedExpect (Φ t) (fun u => A u * B u))) *
                su2TiltedExpect (Φ t) (fun u => A u * B u) + su2TiltedVar (Φ t) (hterm t k) = -1 := by
              field_simp [hne]; ring
            linarith
          rw [hzero, hA0]; norm_num
        · have hApos : 0 < su2TiltedVar (Φ t) f :=
            lt_of_le_of_ne (div_nonneg (integral_nonneg fun u => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) hZ_pos.le)
              (Ne.symm hA0)
          have hmin := hquad (-su2TiltedExpect (Φ t) (fun u => A u * B u) / su2TiltedVar (Φ t) f)
          have hrew : (-su2TiltedExpect (Φ t) (fun u => A u * B u) / su2TiltedVar (Φ t) f) ^ 2 * su2TiltedVar (Φ t) f +
              2 * (-su2TiltedExpect (Φ t) (fun u => A u * B u) / su2TiltedVar (Φ t) f) *
                su2TiltedExpect (Φ t) (fun u => A u * B u) + su2TiltedVar (Φ t) (hterm t k) =
              (su2TiltedVar (Φ t) f * su2TiltedVar (Φ t) (hterm t k) -
                su2TiltedExpect (Φ t) (fun u => A u * B u) ^ 2) / su2TiltedVar (Φ t) f := by
            field_simp [hApos.ne']; ring
          rw [hrew, div_nonneg_iff] at hmin
          rcases hmin with ⟨h, _⟩ | ⟨_, h⟩ <;> linarith
      have hv1 : su2TiltedVar (Φ t) f ≤ (1 / 3 : ℝ) * Real.exp ((75 / 16 : ℝ) * β ^ 4) := by
        simpa using hHS_poinc f 1 hf_cont zero_le_one (fun u w => by simpa using hf u w)
      have hv2 : su2TiltedVar (Φ t) (hterm t k) ≤
          (1 / 3 : ℝ) * Real.exp ((75 / 16 : ℝ) * β ^ 4) * ((β ^ 2 / 4) * Real.sqrt (qnormSq (W k))) ^ 2 :=
        hHS_poinc (hterm t k) ((β ^ 2 / 4) * Real.sqrt (qnormSq (W k))) (hterm_cont t k) (by positivity)
          (fun u w => su2_logZ_deriv_chordal_lip hβ.le (Rt t k) (W k) u w)
      have hv2_nn : 0 ≤ su2TiltedVar (Φ t) (hterm t k) :=
        div_nonneg (integral_nonneg fun u => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) hZ_pos.le
      have hsq : (su2TiltedExpect (Φ t) (fun u => A u * B u)) ^ 2 ≤
          ((β ^ 2 / 12) * Real.exp ((75 / 16 : ℝ) * β ^ 4) * Real.sqrt (qnormSq (W k))) ^ 2 := by
        have hprod := mul_le_mul hv1 hv2 hv2_nn (by positivity)
        have hrew : (1 / 3 : ℝ) * Real.exp ((75 / 16 : ℝ) * β ^ 4) *
              ((1 / 3 : ℝ) * Real.exp ((75 / 16 : ℝ) * β ^ 4) * ((β ^ 2 / 4) * Real.sqrt (qnormSq (W k))) ^ 2) =
            ((β ^ 2 / 12) * Real.exp ((75 / 16 : ℝ) * β ^ 4) * Real.sqrt (qnormSq (W k))) ^ 2 := by ring
        linarith
      have hrhs_nn : 0 ≤ (β ^ 2 / 12) * Real.exp ((75 / 16 : ℝ) * β ^ 4) * Real.sqrt (qnormSq (W k)) := by positivity
      nlinarith [sq_abs (su2TiltedExpect (Φ t) (fun u => A u * B u)),
        sq_nonneg (|su2TiltedExpect (Φ t) (fun u => A u * B u)| -
          (β ^ 2 / 12) * Real.exp ((75 / 16 : ℝ) * β ^ 4) * Real.sqrt (qnormSq (W k)))]
    rw [hcov_sum]
    calc |∑ k : Fin 6, su2TiltedExpect (Φ t) (fun u => (f u - su2TiltedExpect (Φ t) f) *
            (hterm t k u - su2TiltedExpect (Φ t) (hterm t k)))|
        ≤ ∑ k : Fin 6, |su2TiltedExpect (Φ t) (fun u => (f u - su2TiltedExpect (Φ t) f) *
            (hterm t k u - su2TiltedExpect (Φ t) (hterm t k)))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin 6, (β ^ 2 / 12) * Real.exp ((75 / 16 : ℝ) * β ^ 4) * Real.sqrt (qnormSq (W k)) :=
          Finset.sum_le_sum fun k _ => hcov_k k
      _ = (β ^ 2 / 12) * Real.exp ((75 / 16 : ℝ) * β ^ 4) * ∑ k : Fin 6, Real.sqrt (qnormSq (W k)) :=
          (Finset.mul_sum _ _ _).symm
  have hmvt := mvt_abs_sub_le zero_le_one hΨ_deriv hΨ'_bd
    (right_mem_Icc.mpr zero_le_one) (left_mem_Icc.mpr zero_le_one)
  rw [hΨ1, hΨ0, sub_zero, abs_one, mul_one] at hmvt
  exact hmvt

/-- Scaled version of `decimated_singleLink_chordal_w1_bound`. -/
lemma decimated_singleLink_chordal_w1_bound_scaled {β : ℝ} (hβ : 0 < β)
    (R R' : Fin 6 → Fin 4 → ℝ)
    (hR : ∀ k : Fin 6, qnormSq (R k) ≤ 25)
    (hR' : ∀ k : Fin 6, qnormSq (R' k) ≤ 25)
    {f : SU2 → ℝ} {c : ℝ} (hc : 0 ≤ c) (hf : ∀ u w : SU2, |f u - f w| ≤ c * su2ChordDist u w) :
    |su2TiltedExpect (fun u => ∑ k : Fin 6, Real.log (su2Z (fun j => β * (u.1 j + R' k j)))) f -
     su2TiltedExpect (fun u => ∑ k : Fin 6, Real.log (su2Z (fun j => β * (u.1 j + R k j)))) f| ≤
      (β ^ 2 / 12) * Real.exp ((75 / 16) * β ^ 4) * c * ∑ k : Fin 6, Real.sqrt (qnormSq (R' k - R k)) := by
  let Φ' : SU2 → ℝ := fun u => ∑ k : Fin 6, Real.log (su2Z (fun j => β * (u.1 j + R' k j)))
  let Φ : SU2 → ℝ := fun u => ∑ k : Fin 6, Real.log (su2Z (fun j => β * (u.1 j + R k j)))
  have hΦ_cont : ∀ S : Fin 6 → Fin 4 → ℝ, Continuous (fun u : SU2 => ∑ k : Fin 6, Real.log (su2Z (fun j => β * (u.1 j + S k j)))) :=
    fun S => continuous_finset_sum' _ fun k _ =>
      (continuous_su2Z_of_continuous fun j => continuous_const.mul ((continuous_su2_coord j).add continuous_const)).log
        fun u => (su2Z_pos_local _).ne'
  rcases hc.eq_or_lt with rfl | hc_pos
  · have hconst : f = fun _ => f 1 := funext fun u => by
      have h0 : |f u - f 1| ≤ 0 := by simpa using hf u 1
      linarith [abs_nonpos_iff.mp h0]
    rw [hconst]
    have hE : ∀ S : Fin 6 → Fin 4 → ℝ,
        su2TiltedExpect (fun u => ∑ k : Fin 6, Real.log (su2Z (fun j => β * (u.1 j + S k j)))) (fun _ => f 1) = f 1 := fun S => by
      unfold su2TiltedExpect; rw [integral_const_mul]; exact mul_div_cancel_right₀ _ (su2TiltedZ_pos (hΦ_cont S)).ne'
    rw [hE R', hE R, sub_self, abs_zero, mul_zero, zero_mul]
  · let g : SU2 → ℝ := fun u => f u / c
    have hg : IsChordalLip1 g := fun u w => by
      dsimp only [g]; rw [← sub_div, abs_div, abs_of_pos hc_pos, div_le_iff₀ hc_pos]
      simpa [mul_comm] using hf u w
    have h1 := decimated_singleLink_chordal_w1_bound hβ R R' hR hR' hg
    have hsc : ∀ S : Fin 6 → Fin 4 → ℝ,
        su2TiltedExpect (fun u => ∑ k : Fin 6, Real.log (su2Z (fun j => β * (u.1 j + S k j)))) f =
        c * su2TiltedExpect (fun u => ∑ k : Fin 6, Real.log (su2Z (fun j => β * (u.1 j + S k j)))) g := fun S => by
      unfold su2TiltedExpect g
      rw [show (fun u : SU2 => f u * Real.exp (∑ k : Fin 6, Real.log (su2Z (fun j => β * (u.1 j + S k j))))) =
        fun u => c * (f u / c * Real.exp (∑ k : Fin 6, Real.log (su2Z (fun j => β * (u.1 j + S k j))))) by
        funext u; field_simp [hc_pos.ne'], integral_const_mul, mul_div_assoc]
    rw [hsc R', hsc R, ← mul_sub, abs_mul, abs_of_pos hc_pos]
    calc c * |su2TiltedExpect Φ' g - su2TiltedExpect Φ g|
        ≤ c * ((β ^ 2 / 12) * Real.exp ((75 / 16 : ℝ) * β ^ 4) * ∑ k : Fin 6, Real.sqrt (qnormSq (R' k - R k))) :=
          mul_le_mul_of_nonneg_left h1 hc_pos.le
      _ = (β ^ 2 / 12) * Real.exp ((75 / 16 : ℝ) * β ^ 4) * c * ∑ k : Fin 6, Real.sqrt (qnormSq (R' k - R k)) := by ring

end LogZConcavityAndHolleyStroock

/-! ## Part 3: Exact 6-Plaquette Decimated Geometry & Literal 4D Decay Past `β = 2 / 9` (`0 < β ≤ 139 / 500`) -/

section Decimated4DPush

/-- Exact 4D decimated Dobrushin contraction factor `α_dec(β) = (25 / 2) β² exp((75 / 16) β⁴)`. -/
def alphaDec (β : ℝ) : ℝ := (25 / 2 : ℝ) * β ^ 2 * Real.exp ((75 / 16 : ℝ) * β ^ 4)

/-- Elementary `exp x ≤ 1 / (1 - x)` for `x < 1` (1 line from `Real.add_one_le_exp`). -/
private lemma exp_le_inv_one_sub {x : ℝ} (hx : x < 1) : Real.exp x ≤ 1 / (1 - x) := by
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have hpos : 0 < 1 - x := by linarith
  rw [Real.exp_neg] at h1
  rw [le_div_iff₀ hpos]
  have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos x).le
  rw [mul_inv_cancel₀ (Real.exp_pos x).ne'] at h2
  linarith

/-- **Unconditional Breaking of `β = 2 / 9 ≈ 0.22222` all the way to `β = 139 / 500 = 0.278` (`20.016×` `1/72`):** -/
theorem alphaDec_lt_one_of_le_139_div_500 {β : ℝ} (hβ_pos : 0 < β) (hβ_le : β ≤ 139 / 500) :
    alphaDec β < 1 := by
  unfold alphaDec
  have hb2 : β ^ 2 ≤ (139 / 500 : ℝ) ^ 2 := by nlinarith
  have hb4 : β ^ 4 ≤ (139 / 500 : ℝ) ^ 4 := by
    have : (β ^ 2) ^ 2 ≤ ((139 / 500 : ℝ) ^ 2) ^ 2 := by nlinarith [sq_nonneg β]
    linarith
  have hx_le : (75 / 16 : ℝ) * β ^ 4 ≤ (75 / 16 : ℝ) * (139 / 500 : ℝ) ^ 4 := by linarith
  have hx_lt1 : (75 / 16 : ℝ) * (139 / 500 : ℝ) ^ 4 < 1 := by norm_num
  have hexp : Real.exp ((75 / 16 : ℝ) * β ^ 4) ≤ 1 / (1 - (75 / 16 : ℝ) * (139 / 500 : ℝ) ^ 4) :=
    (Real.exp_le_exp.mpr hx_le).trans (exp_le_inv_one_sub hx_lt1)
  calc (25 / 2 : ℝ) * β ^ 2 * Real.exp ((75 / 16 : ℝ) * β ^ 4)
      ≤ (25 / 2 : ℝ) * (139 / 500 : ℝ) ^ 2 * (1 / (1 - (75 / 16 : ℝ) * (139 / 500 : ℝ) ^ 4)) :=
        mul_le_mul (by linarith) hexp (Real.exp_pos _).le (by positivity)
    _ < 1 := by norm_num

/-- Corollary for `0 < β ≤ 11 / 40 = 0.275`. -/
theorem alphaDec_lt_one_of_le_eleven_fortieths {β : ℝ} (hβ_pos : 0 < β) (hβ_le : β ≤ 11 / 40) :
    alphaDec β < 1 :=
  alphaDec_lt_one_of_le_139_div_500 hβ_pos (hβ_le.trans (by norm_num))

/-- The 3 coordinate directions orthogonal to `μ : Fin 4`. -/
def otherDir4 (μ : Fin 4) : Fin 3 → Fin 4 :=
  match μ with
  | 0 => ![1, 2, 3]
  | 1 => ![0, 2, 3]
  | 2 => ![0, 1, 3]
  | 3 => ![0, 1, 2]

lemma otherDir4_ne : ∀ (μ : Fin 4) (i : Fin 3), otherDir4 μ i ≠ μ := by decide
lemma otherDir4_inj : ∀ (μ : Fin 4) (i j : Fin 3), otherDir4 μ i = otherDir4 μ j → i = j := by decide
lemma otherDir4_surj : ∀ (μ ν : Fin 4), ν ≠ μ → ∃ i : Fin 3, otherDir4 μ i = ν := by decide

/-- Bijection between `Fin 6` and the 6 plaquette slots `(i : Fin 3, fwd : Bool)` around a link. -/
def slotDir (k : Fin 6) : Fin 3 := ⟨k.val / 2, by omega⟩
def slotFwd (k : Fin 6) : Bool := decide (k.val % 2 = 0)

private lemma slot_inj {k₁ k₂ : Fin 6} (hd : slotDir k₁ = slotDir k₂) (hf : slotFwd k₁ = slotFwd k₂) :
    k₁ = k₂ := by
  fin_cases k₁ <;> fin_cases k₂ <;> simp [slotDir, slotFwd] at hd hf ⊢

private lemma finPredMod_ne_self {n : ℕ} (hn : 2 ≤ n) [NeZero n] (a : Fin n) : finPredMod a ≠ a := by
  intro h; apply finSuccMod_ne_self hn (finPredMod a)
  rw [finSuccMod_finPredMod, h]

private lemma finSuccMod_ne_finPredMod {n : ℕ} (hn : 3 ≤ n) [NeZero n] (a : Fin n) :
    finSuccMod a ≠ finPredMod a := by
  intro h
  have hv := congrArg Fin.val h
  simp only [finSuccMod, finPredMod] at hv
  have ha := a.isLt
  by_cases h0 : a.val = 0
  · simp only [h0, zero_add] at hv
    rw [Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt (by omega : n - 1 < n)] at hv; omega
  · by_cases hlast : a.val + 1 = n
    · rw [hlast, Nat.mod_self] at hv
      have h1 : a.val + n - 1 = (a.val - 1) + n := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : a.val - 1 < n)] at hv; omega
    · rw [Nat.mod_eq_of_lt (by omega : a.val + 1 < n)] at hv
      have h1 : a.val + n - 1 = (a.val - 1) + n := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : a.val - 1 < n)] at hv; omega

/-- Helper: quaternion norm multiplicativity `qnormSq (qmul p q) = qnormSq p * qnormSq q` on `ℝ⁴`. -/
private lemma qnormSq_qmul (p q : Fin 4 → ℝ) :
    qnormSq (SU2.qmul p q) = qnormSq p * qnormSq q := by
  unfold qnormSq qdot SU2.qmul; ring

private lemma qnormSq_qconj (p : Fin 4 → ℝ) : qnormSq (SU2.qconj p) = qnormSq p := by
  unfold qnormSq qdot SU2.qconj; ring

private lemma qmul_add_right (p q r : Fin 4 → ℝ) :
    SU2.qmul p (q + r) = SU2.qmul p q + SU2.qmul p r := by
  funext k; fin_cases k <;>
    (simp [SU2.qmul, Pi.add_apply]; ring)

private lemma qmul_add_left (p q r : Fin 4 → ℝ) :
    SU2.qmul (p + q) r = SU2.qmul p r + SU2.qmul q r := by
  funext k; fin_cases k <;>
    (simp [SU2.qmul, Pi.add_apply]; ring)

private lemma qmul_sub_right (p q r : Fin 4 → ℝ) :
    SU2.qmul p (q - r) = SU2.qmul p q - SU2.qmul p r := by
  funext k; fin_cases k <;>
    (simp [SU2.qmul, Pi.sub_apply]; ring)

private lemma qmul_sub_left (p q r : Fin 4 → ℝ) :
    SU2.qmul (p - q) r = SU2.qmul p r - SU2.qmul q r := by
  funext k; fin_cases k <;>
    (simp [SU2.qmul, Pi.sub_apply]; ring)

private lemma qconj_add (p q : Fin 4 → ℝ) : SU2.qconj (p + q) = SU2.qconj p + SU2.qconj q := by
  funext k; fin_cases k <;> simp [SU2.qconj, Pi.add_apply, add_comm]

private lemma qconj_sub (p q : Fin 4 → ℝ) : SU2.qconj (p - q) = SU2.qconj p - SU2.qconj q := by
  funext k; fin_cases k <;> simp [SU2.qconj, Pi.sub_apply, sub_eq_add_neg, add_comm]

private lemma qnorm_tri (p q : Fin 4 → ℝ) :
    Real.sqrt (qnormSq (p + q)) ≤ Real.sqrt (qnormSq p) + Real.sqrt (qnormSq q) := by
  have ha := qnormSq_nonneg p; have hb := qnormSq_nonneg q
  have hcs := qdot_sq_le p q
  have hdot : qdot p q ≤ Real.sqrt (qnormSq p) * Real.sqrt (qnormSq q) := by
    have hsq : qdot p q ^ 2 ≤ (Real.sqrt (qnormSq p) * Real.sqrt (qnormSq q)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb]; exact hcs
    have habs := sq_le_sq.mp hsq
    rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] at habs
    exact (le_abs_self _).trans habs
  have hexp : qnormSq (p + q) = qnormSq p + qnormSq q + 2 * qdot p q := by
    unfold qnormSq qdot; simp only [Pi.add_apply]; ring
  rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
  rw [hexp, add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]; linarith

private lemma qnorm_sub_tri (p q r : Fin 4 → ℝ) :
    Real.sqrt (qnormSq (p - r)) ≤ Real.sqrt (qnormSq (p - q)) + Real.sqrt (qnormSq (q - r)) := by
  have hrew : p - r = (p - q) + (q - r) := by funext k; simp
  rw [hrew]; exact qnorm_tri _ _

private lemma qnormSq_su2_sub_inv (a b : SU2) : qnormSq (a⁻¹.1 - b⁻¹.1) = qnormSq (a.1 - b.1) := by
  have h : a⁻¹.1 - b⁻¹.1 = SU2.qconj (a.1 - b.1) := by
    change SU2.qconj a.1 - SU2.qconj b.1 = _; exact (qconj_sub a.1 b.1).symm
  rw [h, qnormSq_qconj]

/-- Product-of-3-quaternions chordal displacement bound:
`‖a' b' c' - a b c‖ ≤ ‖a' - a‖ + ‖b' - b‖ + ‖c' - c‖` for `a, b, c, a', b', c' ∈ SU2`. -/
private lemma su2ChordDist_mul3_le (a b c a' b' c' : SU2) :
    Real.sqrt (qnormSq ((a' * b' * c').1 - (a * b * c).1)) ≤
      su2ChordDist a' a + su2ChordDist b' b + su2ChordDist c' c := by
  have h1 : Real.sqrt (qnormSq ((a' * b' * c').1 - (a * b' * c').1)) = su2ChordDist a' a := by
    unfold su2ChordDist su2ChordSq
    have hrew : (a' * b' * c').1 - (a * b' * c').1 = SU2.qmul (a'.1 - a.1) (b' * c').1 := by
      rw [mul_assoc a', mul_assoc a]
      change SU2.qmul a'.1 (b' * c').1 - SU2.qmul a.1 (b' * c').1 = _
      exact (qmul_sub_left a'.1 a.1 (b' * c').1).symm
    rw [hrew, qnormSq_qmul, qnormSq_su2, mul_one]
  have h2 : Real.sqrt (qnormSq ((a * b' * c').1 - (a * b * c').1)) = su2ChordDist b' b := by
    unfold su2ChordDist su2ChordSq
    have hrew : (a * b' * c').1 - (a * b * c').1 = SU2.qmul (SU2.qmul a.1 (b'.1 - b.1)) c'.1 := by
      change SU2.qmul (SU2.qmul a.1 b'.1) c'.1 - SU2.qmul (SU2.qmul a.1 b.1) c'.1 = _
      rw [← qmul_sub_left, ← qmul_sub_right]
    rw [hrew, qnormSq_qmul, qnormSq_qmul, qnormSq_su2, qnormSq_su2, one_mul, mul_one]
  have h3 : Real.sqrt (qnormSq ((a * b * c').1 - (a * b * c).1)) = su2ChordDist c' c := by
    unfold su2ChordDist su2ChordSq
    have hrew : (a * b * c').1 - (a * b * c).1 = SU2.qmul (a * b).1 (c'.1 - c.1) := by
      change SU2.qmul (a * b).1 c'.1 - SU2.qmul (a * b).1 c.1 = _
      exact (qmul_sub_right (a * b).1 c'.1 c.1).symm
    rw [hrew, qnormSq_qmul, qnormSq_su2, one_mul]
  calc Real.sqrt (qnormSq ((a' * b' * c').1 - (a * b * c).1))
      ≤ Real.sqrt (qnormSq ((a' * b' * c').1 - (a * b' * c').1)) +
        Real.sqrt (qnormSq ((a * b' * c').1 - (a * b * c).1)) := qnorm_sub_tri _ _ _
    _ ≤ Real.sqrt (qnormSq ((a' * b' * c').1 - (a * b' * c').1)) +
        (Real.sqrt (qnormSq ((a * b' * c').1 - (a * b * c').1)) +
         Real.sqrt (qnormSq ((a * b * c').1 - (a * b * c).1))) :=
        add_le_add le_rfl (qnorm_sub_tri _ _ _)
    _ = su2ChordDist a' a + su2ChordDist b' b + su2ChordDist c' c := by rw [h1, h2, h3]; ring

/-- Bilinear `SU2` sandwich displacement bound:
`‖a' R' b' - a R b‖ ≤ ‖a' - a‖ * ‖R'‖ + ‖R' - R‖ + ‖R‖ * ‖b' - b‖`. -/
private lemma qnorm_sandwich_diff_le (a b a' b' : SU2) (R R' : Fin 4 → ℝ) :
    Real.sqrt (qnormSq (SU2.qmul (SU2.qmul a'.1 R') b'.1 - SU2.qmul (SU2.qmul a.1 R) b.1)) ≤
      su2ChordDist a' a * Real.sqrt (qnormSq R') + Real.sqrt (qnormSq (R' - R)) +
      Real.sqrt (qnormSq R) * su2ChordDist b' b := by
  have h1 : Real.sqrt (qnormSq (SU2.qmul (SU2.qmul a'.1 R') b'.1 - SU2.qmul (SU2.qmul a.1 R') b'.1)) =
      su2ChordDist a' a * Real.sqrt (qnormSq R') := by
    rw [← qmul_sub_left, ← qmul_sub_left, qnormSq_qmul, qnormSq_qmul, qnormSq_su2, mul_one,
      Real.sqrt_mul (qnormSq_nonneg _)]; rfl
  have h2 : Real.sqrt (qnormSq (SU2.qmul (SU2.qmul a.1 R') b'.1 - SU2.qmul (SU2.qmul a.1 R) b'.1)) =
      Real.sqrt (qnormSq (R' - R)) := by
    rw [← qmul_sub_left, ← qmul_sub_right, qnormSq_qmul, qnormSq_qmul, qnormSq_su2, qnormSq_su2, one_mul, mul_one]
  have h3 : Real.sqrt (qnormSq (SU2.qmul (SU2.qmul a.1 R) b'.1 - SU2.qmul (SU2.qmul a.1 R) b.1)) =
      Real.sqrt (qnormSq R) * su2ChordDist b' b := by
    rw [← qmul_sub_right, qnormSq_qmul, qnormSq_qmul, qnormSq_su2, one_mul,
      Real.sqrt_mul (qnormSq_nonneg _)]; rfl
  calc Real.sqrt (qnormSq (SU2.qmul (SU2.qmul a'.1 R') b'.1 - SU2.qmul (SU2.qmul a.1 R) b.1))
      ≤ Real.sqrt (qnormSq (SU2.qmul (SU2.qmul a'.1 R') b'.1 - SU2.qmul (SU2.qmul a.1 R') b'.1)) +
        Real.sqrt (qnormSq (SU2.qmul (SU2.qmul a.1 R') b'.1 - SU2.qmul (SU2.qmul a.1 R) b.1)) :=
        qnorm_sub_tri _ _ _
    _ ≤ Real.sqrt (qnormSq (SU2.qmul (SU2.qmul a'.1 R') b'.1 - SU2.qmul (SU2.qmul a.1 R') b'.1)) +
        (Real.sqrt (qnormSq (SU2.qmul (SU2.qmul a.1 R') b'.1 - SU2.qmul (SU2.qmul a.1 R) b'.1)) +
         Real.sqrt (qnormSq (SU2.qmul (SU2.qmul a.1 R) b'.1 - SU2.qmul (SU2.qmul a.1 R) b.1))) :=
        add_le_add le_rfl (qnorm_sub_tri _ _ _)
    _ = su2ChordDist a' a * Real.sqrt (qnormSq R') + Real.sqrt (qnormSq (R' - R)) +
        Real.sqrt (qnormSq R) * su2ChordDist b' b := by rw [h1, h2, h3]; ring

/-- Data describing the unique decimated link `e` on plaquette slot `k : Fin 6` around a remaining
link `f : RemLink4 s L T`, together with the exact decomposition of `decStapleSum4` at `e`! -/
structure DecSlotInfo {L T : ℕ} (s : Shift4) where
  decLink : DecLink4 s L T
  /-- Orthogonal staple direction of `decLink` whose plaquette contains `f`. -/
  stapleDir : Fin 4
  /-- `true` if `f` lies in `fwdStaple4` of `decLink` in direction `stapleDir`, `false` for `bwdStaple4`. -/
  isFwdOfDec : Bool
  /-- `true` if `u = U f` appears as `u⁻¹` inside that staple, `false` if as `u`. -/
  invU : Bool
  /-- The 2 other links of the `f`-plaquette (used to form `a, b`). -/
  other1 : Link4 (2 * L) (2 * T)
  other2 : Link4 (2 * L) (2 * T)
  /-- Whether `other1` / `other2` are inverted, and whether each goes into `a` (`true`) or `b` (`false`). -/
  aFun : Config4 (2 * L) (2 * T) → SU2
  bFun : Config4 (2 * L) (2 * T) → SU2

/-- Explicit 6-case construction of `DecSlotInfo` for every remaining link `f` and slot `k : Fin 6`. -/
def decSlotInfo {L T : ℕ} (hL : 1 ≤ L) (hT : 1 ≤ T) [NeZero (2 * L)] [NeZero (2 * T)]
    (s : Shift4) (f : RemLink4 s L T) (k : Fin 6) : DecSlotInfo (L := L) (T := T) s :=
  let x := f.1.1
  let μ := f.1.2
  let ν := otherDir4 μ (slotDir k)
  let hμν : μ ≠ ν := (otherDir4_ne μ (slotDir k)).symm
  if slotFwd k then
    let c0 : Link4 (2 * L) (2 * T) := (stepSite4 x ν, μ)
    let c1 : Link4 (2 * L) (2 * T) := (x, ν)
    let c2 : Link4 (2 * L) (2 * T) := (stepSite4 x μ, ν)
    if h0 : isDecimatedLink4 s c0 = true then
      { decLink := ⟨c0, h0⟩, stapleDir := ν, isFwdOfDec := false, invU := false,
        other1 := c1, other2 := c2,
        aFun := fun U => (U c1)⁻¹, bFun := fun U => U c2 }
    else if h1 : isDecimatedLink4 s c1 = true then
      { decLink := ⟨c1, h1⟩, stapleDir := μ, isFwdOfDec := true, invU := false,
        other1 := c2, other2 := c0,
        aFun := fun _ => 1, bFun := fun U => U c2 * (U c0)⁻¹ }
    else
      have h2 : isDecimatedLink4 s c2 = true := by
        have hu := isDecimatedLink4_plaq_unique hL hT s x hμν
        have hf : isDecimatedLink4 s (x, μ) = false := Bool.eq_false_iff.mpr f.2
        have h0' : isDecimatedLink4 s c0 = false := Bool.eq_false_iff.mpr h0
        have h1' : isDecimatedLink4 s c1 = false := Bool.eq_false_iff.mpr h1
        cases hc : isDecimatedLink4 s c2
        · simp [c0, c1, c2, hf, h0', h1', hc] at hu
        · rfl
      { decLink := ⟨c2, h2⟩, stapleDir := μ, isFwdOfDec := false, invU := true,
        other1 := c1, other2 := c0,
        aFun := fun _ => 1, bFun := fun U => U c1 * U c0 }
  else
    let bx := backSite4 x ν
    let c0 : Link4 (2 * L) (2 * T) := (bx, μ)
    let c1 : Link4 (2 * L) (2 * T) := (bx, ν)
    let c2 : Link4 (2 * L) (2 * T) := (stepSite4 bx μ, ν)
    if h0 : isDecimatedLink4 s c0 = true then
      { decLink := ⟨c0, h0⟩, stapleDir := ν, isFwdOfDec := true, invU := false,
        other1 := c1, other2 := c2,
        aFun := fun U => U c1, bFun := fun U => (U c2)⁻¹ }
    else if h1 : isDecimatedLink4 s c1 = true then
      { decLink := ⟨c1, h1⟩, stapleDir := μ, isFwdOfDec := true, invU := true,
        other1 := c0, other2 := c2,
        aFun := fun U => U c0 * U c2, bFun := fun _ => 1 }
    else
      have h2 : isDecimatedLink4 s c2 = true := by
        have hu := isDecimatedLink4_plaq_unique hL hT s bx hμν
        have hf : isDecimatedLink4 s (stepSite4 bx ν, μ) = false := by
          rw [stepSite4_backSite4 x ν]; exact Bool.eq_false_iff.mpr f.2
        have h0' : isDecimatedLink4 s c0 = false := Bool.eq_false_iff.mpr h0
        have h1' : isDecimatedLink4 s c1 = false := Bool.eq_false_iff.mpr h1
        cases hc : isDecimatedLink4 s c2
        · simp [c0, c1, c2, hf, h0', h1', hc] at hu
        · rfl
      { decLink := ⟨c2, h2⟩, stapleDir := μ, isFwdOfDec := false, invU := false,
        other1 := c0, other2 := c1,
        aFun := fun U => (U c0)⁻¹ * U c1, bFun := fun _ => 1 }

/-- The 6 decimated links touching a remaining link `f`. -/
def decTouching4 {L T : ℕ} (hL : 1 ≤ L) (hT : 1 ≤ T) [NeZero (2 * L)] [NeZero (2 * T)]
    (s : Shift4) (f : RemLink4 s L T) (k : Fin 6) : DecLink4 s L T :=
  (decSlotInfo hL hT s f k).decLink

/-- Helper: extracting the `ν`-coordinate of `Site4` for distinguishing `x`, `stepSite4 x ν`, `backSite4 x ν`. -/
private lemma stepSite4_ne_stepSite4_of_dir {L T : ℕ} (hL : 2 ≤ L) (hT : 2 ≤ T)
    [NeZero (2 * L)] [NeZero (2 * T)] (x : Site4 (2 * L) (2 * T)) {μ ν : Fin 4} (h : μ ≠ ν) :
    stepSite4 x μ ≠ stepSite4 x ν ∧ stepSite4 x μ ≠ backSite4 x ν ∧ backSite4 x μ ≠ backSite4 x ν := by
  have h2L : 2 ≤ 2 * L := by omega
  have h2T : 2 ≤ 2 * T := by omega
  have hsL : ∀ a : Fin (2 * L), a ≠ finSuccMod a := fun a => (finSuccMod_ne_self h2L a).symm
  have hsT : ∀ a : Fin (2 * T), a ≠ finSuccMod a := fun a => (finSuccMod_ne_self h2T a).symm
  have hpL : ∀ a : Fin (2 * L), a ≠ finPredMod a := fun a => (finPredMod_ne_self h2L a).symm
  have hpT : ∀ a : Fin (2 * T), a ≠ finPredMod a := fun a => (finPredMod_ne_self h2T a).symm
  rcases x with ⟨x0, x1, x2, x3⟩
  fin_cases μ <;> fin_cases ν <;> simp at h <;>
    simp [stepSite4, backSite4, finSuccMod_ne_self h2L, finSuccMod_ne_self h2T,
      finPredMod_ne_self h2L, finPredMod_ne_self h2T, hsL, hsT, hpL, hpT]

private lemma stepSite4_ne_backSite4_same {L T : ℕ} (hL : 2 ≤ L) (hT : 2 ≤ T)
    [NeZero (2 * L)] [NeZero (2 * T)] (x : Site4 (2 * L) (2 * T)) (μ : Fin 4) :
    stepSite4 x μ ≠ backSite4 x μ := by
  have h3L : 3 ≤ 2 * L := by omega
  have h3T : 3 ≤ 2 * T := by omega
  rcases x with ⟨x0, x1, x2, x3⟩
  fin_cases μ <;> simp [stepSite4, backSite4, finSuccMod_ne_finPredMod h3L, finSuccMod_ne_finPredMod h3T]

private lemma backSite4_ne_self {L T : ℕ} (hL : 2 ≤ L) (hT : 2 ≤ T)
    [NeZero (2 * L)] [NeZero (2 * T)] (x : Site4 (2 * L) (2 * T)) (μ : Fin 4) :
    backSite4 x μ ≠ x := by
  have h2L : 2 ≤ 2 * L := by omega
  have h2T : 2 ≤ 2 * T := by omega
  rcases x with ⟨x0, x1, x2, x3⟩
  fin_cases μ <;> simp [backSite4, finPredMod_ne_self h2L, finPredMod_ne_self h2T]

private lemma site_coord_eq_of_eq {L T : ℕ} (hL : 2 ≤ L) (hT : 2 ≤ T)
    [NeZero (2 * L)] [NeZero (2 * T)] (x : Site4 (2 * L) (2 * T)) {μ ν : Fin 4} (h : μ ≠ ν) :
    x ≠ backSite4 x ν ∧ x ≠ stepSite4 (backSite4 x ν) μ ∧
    stepSite4 x μ ≠ backSite4 x ν ∧ stepSite4 x μ ≠ stepSite4 (backSite4 x ν) μ := by
  have h2L : 2 ≤ 2 * L := by omega
  have h2T : 2 ≤ 2 * T := by omega
  have hpL : ∀ a : Fin (2 * L), a ≠ finPredMod a := fun a => (finPredMod_ne_self h2L a).symm
  have hpT : ∀ a : Fin (2 * T), a ≠ finPredMod a := fun a => (finPredMod_ne_self h2T a).symm
  rcases x with ⟨x0, x1, x2, x3⟩
  fin_cases μ <;> fin_cases ν <;> simp at h <;>
    simp [stepSite4, backSite4, hpL, hpT]

private lemma decSlotInfo_stapleDir_ne {L T : ℕ} (hL : 1 ≤ L) (hT : 1 ≤ T)
    [NeZero (2 * L)] [NeZero (2 * T)] (s : Shift4) (f : RemLink4 s L T) (k : Fin 6) :
    (decSlotInfo hL hT s f k).stapleDir ≠ (decSlotInfo hL hT s f k).decLink.1.2 := by
  dsimp only [decSlotInfo]
  split_ifs <;> first | exact otherDir4_ne _ _ | exact (otherDir4_ne _ _).symm

private lemma stepSite4_backSite4_comm {L T : ℕ} [NeZero L] [NeZero T]
    (x : Site4 L T) {μ ν : Fin 4} (h : μ ≠ ν) :
    stepSite4 (backSite4 x μ) ν = backSite4 (stepSite4 x ν) μ := by
  rcases x with ⟨x0, x1, x2, x3⟩
  fin_cases μ <;> fin_cases ν <;> simp at h <;> rfl

/-- **Injectivity of `decTouching4`:** For all `L, T ≥ 2`, the 6 decimated links touching a
remaining link `f` are pairwise DISTINCT! -/
lemma decTouching4_injective {L T : ℕ} (hL : 2 ≤ L) (hT : 2 ≤ T)
    [NeZero (2 * L)] [NeZero (2 * T)] (s : Shift4) (f : RemLink4 s L T) :
    Function.Injective (decTouching4 (by omega : 1 ≤ L) (by omega : 1 ≤ T) s f) := by
  rcases f with ⟨⟨x, μ⟩, hf_rem⟩
  intro k₁ k₂ heq
  have hv := congrArg Subtype.val heq
  dsimp only [decTouching4, decSlotInfo] at hv
  have hne₁ : otherDir4 μ (slotDir k₁) ≠ μ := otherDir4_ne μ (slotDir k₁)
  have hne₂ : otherDir4 μ (slotDir k₂) ≠ μ := otherDir4_ne μ (slotDir k₂)
  have hcase : slotDir k₁ = slotDir k₂ ∧ slotFwd k₁ = slotFwd k₂ := by
    cases hf₁ : slotFwd k₁ <;> cases hf₂ : slotFwd k₂ <;> simp only [hf₁, hf₂,
      Bool.false_eq_true, ↓reduceIte] at hv
    · -- both false
      split_ifs at hv <;> simp only [Prod.mk.injEq] at hv
      all_goals first
        | (rcases hv with ⟨hsite, _⟩; exact ⟨otherDir4_inj μ _ _ (by
            by_contra hne; exact (stepSite4_ne_stepSite4_of_dir hL hT x hne).2.2 hsite), rfl⟩)
        | (rcases hv with ⟨_, hdir⟩; exact absurd hdir hne₂.symm)
        | (rcases hv with ⟨_, hdir⟩; exact absurd hdir hne₁)
        | (rcases hv with ⟨_, hdir⟩; exact ⟨otherDir4_inj μ _ _ hdir, rfl⟩)
    · -- false, true
      split_ifs at hv <;> simp only [Prod.mk.injEq] at hv
      all_goals first
        | (rcases hv with ⟨hsite, _⟩
           by_cases hν : otherDir4 μ (slotDir k₁) = otherDir4 μ (slotDir k₂)
           · rw [hν] at hsite; exact absurd hsite.symm (stepSite4_ne_backSite4_same hL hT x _)
           · exact absurd hsite.symm (stepSite4_ne_stepSite4_of_dir hL hT x (Ne.symm hν)).2.1)
        | (rcases hv with ⟨_, hdir⟩; exact absurd hdir hne₂.symm)
        | (rcases hv with ⟨_, hdir⟩; exact absurd hdir hne₁)
        | (rcases hv with ⟨hsite, hdir⟩
           rw [hdir] at hsite
           have hc := site_coord_eq_of_eq hL hT x hne₂.symm
           first | exact absurd hsite.symm hc.1 | exact absurd hsite.symm hc.2.1
                 | exact absurd hsite.symm hc.2.2.1 | exact absurd hsite.symm hc.2.2.2)
    · -- true, false
      split_ifs at hv <;> simp only [Prod.mk.injEq] at hv
      all_goals first
        | (rcases hv with ⟨hsite, _⟩
           by_cases hν : otherDir4 μ (slotDir k₁) = otherDir4 μ (slotDir k₂)
           · rw [hν] at hsite; exact absurd hsite (stepSite4_ne_backSite4_same hL hT x _)
           · exact absurd hsite (stepSite4_ne_stepSite4_of_dir hL hT x hν).2.1)
        | (rcases hv with ⟨_, hdir⟩; exact absurd hdir hne₂.symm)
        | (rcases hv with ⟨_, hdir⟩; exact absurd hdir hne₁)
        | (rcases hv with ⟨hsite, _⟩
           have hc := site_coord_eq_of_eq hL hT x hne₂.symm
           first | exact absurd hsite hc.1 | exact absurd hsite hc.2.1
                 | exact absurd hsite hc.2.2.1 | exact absurd hsite hc.2.2.2)
    · -- both true
      split_ifs at hv <;> simp only [Prod.mk.injEq] at hv
      all_goals first
        | (rcases hv with ⟨hsite, _⟩; exact ⟨otherDir4_inj μ _ _ (by
            by_contra hne; exact (stepSite4_ne_stepSite4_of_dir hL hT x hne).1 hsite), rfl⟩)
        | (rcases hv with ⟨_, hdir⟩; exact absurd hdir hne₂.symm)
        | (rcases hv with ⟨_, hdir⟩; exact absurd hdir hne₁)
        | (rcases hv with ⟨_, hdir⟩; exact ⟨otherDir4_inj μ _ _ hdir, rfl⟩)
  exact slot_inj hcase.1 hcase.2

/-- Every decimated link `e` NOT in the image of `decTouching4 s f` has `decStapleSum4` INDEPENDENT of `f`! -/
lemma decStapleSum4_update_eq_of_not_touching {L T : ℕ} (hL : 1 ≤ L) (hT : 1 ≤ T)
    [NeZero (2 * L)] [NeZero (2 * T)] (s : Shift4) (f : RemLink4 s L T)
    (uR : RemLink4 s L T → SU2) (u : SU2) (e : DecLink4 s L T)
    (he : ∀ k : Fin 6, decTouching4 hL hT s f k ≠ e) :
    decStapleSum4 s (Function.update uR f u) e = decStapleSum4 s uR e := by
  -- Helper: if e.1 matches one of the 6 decimated-link positions around f, derive contradiction with `he`!
  have hnot_eq : ∀ (l : Link4 (2 * L) (2 * T)), l ≠ f.1 →
      mergeDec4 s (fun _ => 1) (Function.update uR f u) l = mergeDec4 s (fun _ => 1) uR l := fun l hl => by
    by_cases hd : isDecimatedLink4 s l = true
    · rw [mergeDec4_apply_dec s _ _ ⟨l, hd⟩, mergeDec4_apply_dec s _ _ ⟨l, hd⟩]
    · rw [mergeDec4_apply_rem s _ _ ⟨l, hd⟩, mergeDec4_apply_rem s _ _ ⟨l, hd⟩,
        Function.update_of_ne (fun h => hl (congrArg Subtype.val h))]
  -- Show that for any ν ≠ e.1.2, none of the 6 staple links of `e.1` in direction `ν` equals `f.1`!
  have hno_hit : ∀ ν : Fin 4, ν ≠ e.1.2 →
      (e.1.1, ν) ≠ f.1 ∧ (stepSite4 e.1.1 ν, e.1.2) ≠ f.1 ∧ (stepSite4 e.1.1 e.1.2, ν) ≠ f.1 ∧
      (backSite4 e.1.1 ν, ν) ≠ f.1 ∧ (backSite4 e.1.1 ν, e.1.2) ≠ f.1 ∧
      (stepSite4 (backSite4 e.1.1 ν) e.1.2, ν) ≠ f.1 := by
    intro ν hν
    -- Helper: if e and f share plaquette (px, μf, νf) with f on side μf (at x or step x νf), then e = decTouching4 f k!
    have hhit_fwd : ∀ (i : Fin 3), e.1 = (stepSite4 f.1.1 (otherDir4 f.1.2 i), f.1.2) ∨
        e.1 = (f.1.1, otherDir4 f.1.2 i) ∨ e.1 = (stepSite4 f.1.1 f.1.2, otherDir4 f.1.2 i) → False := by
      intro i hor
      let k : Fin 6 := ⟨2 * i.val, by omega⟩
      have hk_dir : slotDir k = i := by apply Fin.ext; simp [slotDir, k]
      have hk_fwd : slotFwd k = true := by simp [slotFwd, k]
      apply he k; apply Subtype.ext
      dsimp only [decTouching4, decSlotInfo]; simp only [hk_fwd, ↓reduceIte]
      have hu := isDecimatedLink4_plaq_unique hL hT s f.1.1 (otherDir4_ne f.1.2 i).symm
      have hf0 : isDecimatedLink4 s (f.1.1, f.1.2) = false := Bool.eq_false_iff.mpr f.2
      rcases hor with h0 | h1 | h2
      · have hd0 : isDecimatedLink4 s (stepSite4 f.1.1 (otherDir4 f.1.2 i), f.1.2) = true := h0 ▸ e.2
        split_ifs with ha hb
        · simp only [hk_dir, h0]
        · exact absurd (hk_dir.symm ▸ hd0) ha
        · exact absurd (hk_dir.symm ▸ hd0) ha
      · have hd1 : isDecimatedLink4 s (f.1.1, otherDir4 f.1.2 i) = true := h1 ▸ e.2
        have hd0 : isDecimatedLink4 s (stepSite4 f.1.1 (otherDir4 f.1.2 i), f.1.2) = false := by
          cases hc : isDecimatedLink4 s (stepSite4 f.1.1 (otherDir4 f.1.2 i), f.1.2) <;>
            [rfl; (simp only [hf0, hd1, hc, Bool.false_eq_true, ↓reduceIte] at hu; omega)]
        split_ifs with ha hb
        · exact absurd (hk_dir ▸ ha) (by simp [hd0])
        · simp only [hk_dir, h1]
        · exact absurd (hk_dir.symm ▸ hd1) hb
      · have hd2 : isDecimatedLink4 s (stepSite4 f.1.1 f.1.2, otherDir4 f.1.2 i) = true := h2 ▸ e.2
        have hd0 : isDecimatedLink4 s (stepSite4 f.1.1 (otherDir4 f.1.2 i), f.1.2) = false := by
          cases hc : isDecimatedLink4 s (stepSite4 f.1.1 (otherDir4 f.1.2 i), f.1.2) <;>
            [rfl; (simp only [hf0, hd2, hc, Bool.false_eq_true, ↓reduceIte] at hu; omega)]
        have hd1 : isDecimatedLink4 s (f.1.1, otherDir4 f.1.2 i) = false := by
          cases hc : isDecimatedLink4 s (f.1.1, otherDir4 f.1.2 i) <;>
            [rfl; (simp only [hf0, hd2, hc, Bool.false_eq_true, ↓reduceIte] at hu; omega)]
        split_ifs with ha hb
        · exact absurd (hk_dir ▸ ha) (by simp [hd0])
        · exact absurd (hk_dir ▸ hb) (by simp [hd1])
        · simp only [hk_dir, h2]
    have hhit_bwd : ∀ (i : Fin 3),
        e.1 = (backSite4 f.1.1 (otherDir4 f.1.2 i), f.1.2) ∨
        e.1 = (backSite4 f.1.1 (otherDir4 f.1.2 i), otherDir4 f.1.2 i) ∨
        e.1 = (stepSite4 (backSite4 f.1.1 (otherDir4 f.1.2 i)) f.1.2, otherDir4 f.1.2 i) → False := by
      intro i hor
      let k : Fin 6 := ⟨2 * i.val + 1, by omega⟩
      have hk_dir : slotDir k = i := by apply Fin.ext; simp [slotDir, k]; omega
      have hk_fwd : slotFwd k = false := by simp [slotFwd, k]
      apply he k; apply Subtype.ext
      dsimp only [decTouching4, decSlotInfo]; simp only [hk_fwd, Bool.false_eq_true, ↓reduceIte]
      have hu := isDecimatedLink4_plaq_unique hL hT s (backSite4 f.1.1 (otherDir4 f.1.2 i)) (otherDir4_ne f.1.2 i).symm
      have hf0 : isDecimatedLink4 s (stepSite4 (backSite4 f.1.1 (otherDir4 f.1.2 i)) (otherDir4 f.1.2 i), f.1.2) = false := by
        rw [stepSite4_backSite4]; exact Bool.eq_false_iff.mpr f.2
      rcases hor with h0 | h1 | h2
      · have hd0 : isDecimatedLink4 s (backSite4 f.1.1 (otherDir4 f.1.2 i), f.1.2) = true := h0 ▸ e.2
        split_ifs with ha hb
        · simp only [hk_dir, h0]
        · exact absurd (hk_dir.symm ▸ hd0) ha
        · exact absurd (hk_dir.symm ▸ hd0) ha
      · have hd1 : isDecimatedLink4 s (backSite4 f.1.1 (otherDir4 f.1.2 i), otherDir4 f.1.2 i) = true := h1 ▸ e.2
        have hd0 : isDecimatedLink4 s (backSite4 f.1.1 (otherDir4 f.1.2 i), f.1.2) = false := by
          cases hc : isDecimatedLink4 s (backSite4 f.1.1 (otherDir4 f.1.2 i), f.1.2) <;>
            [rfl; (simp only [hf0, hd1, hc, Bool.false_eq_true, ↓reduceIte] at hu; omega)]
        split_ifs with ha hb
        · exact absurd (hk_dir ▸ ha) (by simp [hd0])
        · simp only [hk_dir, h1]
        · exact absurd (hk_dir.symm ▸ hd1) hb
      · have hd2 : isDecimatedLink4 s (stepSite4 (backSite4 f.1.1 (otherDir4 f.1.2 i)) f.1.2, otherDir4 f.1.2 i) = true := h2 ▸ e.2
        have hd0 : isDecimatedLink4 s (backSite4 f.1.1 (otherDir4 f.1.2 i), f.1.2) = false := by
          cases hc : isDecimatedLink4 s (backSite4 f.1.1 (otherDir4 f.1.2 i), f.1.2) <;>
            [rfl; (simp only [hf0, hd2, hc, Bool.false_eq_true, ↓reduceIte] at hu; omega)]
        have hd1 : isDecimatedLink4 s (backSite4 f.1.1 (otherDir4 f.1.2 i), otherDir4 f.1.2 i) = false := by
          cases hc : isDecimatedLink4 s (backSite4 f.1.1 (otherDir4 f.1.2 i), otherDir4 f.1.2 i) <;>
            [rfl; (simp only [hf0, hd2, hc, Bool.false_eq_true, ↓reduceIte] at hu; omega)]
        split_ifs with ha hb
        · exact absurd (hk_dir ▸ ha) (by simp [hd0])
        · exact absurd (hk_dir ▸ hb) (by simp [hd1])
        · simp only [hk_dir, h2]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h; rcases Prod.mk.inj h with ⟨h1, h2⟩
      obtain ⟨i, hi⟩ := otherDir4_surj f.1.2 e.1.2 (h2 ▸ hν.symm)
      exact hhit_fwd i (Or.inr (Or.inl (Prod.ext h1 hi.symm)))
    · intro h; rcases Prod.mk.inj h with ⟨h1, h2⟩
      obtain ⟨i, hi⟩ := otherDir4_surj f.1.2 ν (h2 ▸ hν)
      refine hhit_bwd i (Or.inl (Prod.ext ?_ h2))
      rw [← h1, hi, backSite4_stepSite4]
    · intro h; rcases Prod.mk.inj h with ⟨h1, h2⟩
      obtain ⟨i, hi⟩ := otherDir4_surj f.1.2 e.1.2 (h2 ▸ hν.symm)
      refine hhit_bwd i (Or.inr (Or.inl (Prod.ext ?_ hi.symm)))
      rw [← h1, hi, backSite4_stepSite4]
    · intro h; rcases Prod.mk.inj h with ⟨h1, h2⟩
      obtain ⟨i, hi⟩ := otherDir4_surj f.1.2 e.1.2 (h2 ▸ hν.symm)
      refine hhit_fwd i (Or.inr (Or.inr (Prod.ext ?_ hi.symm)))
      rw [← h1, ← h2, stepSite4_backSite4]
    · intro h; rcases Prod.mk.inj h with ⟨h1, h2⟩
      obtain ⟨i, hi⟩ := otherDir4_surj f.1.2 ν (h2 ▸ hν)
      refine hhit_fwd i (Or.inl (Prod.ext ?_ h2))
      rw [← h1, hi, stepSite4_backSite4]
    · intro h; rcases Prod.mk.inj h with ⟨h1, h2⟩
      obtain ⟨i, hi⟩ := otherDir4_surj f.1.2 e.1.2 (h2 ▸ hν.symm)
      refine hhit_bwd i (Or.inr (Or.inr (Prod.ext ?_ hi.symm)))
      rw [hi, ← h1, ← h2]
      have hcomm : backSite4 (stepSite4 (backSite4 e.1.1 ν) e.1.2) e.1.2 = backSite4 e.1.1 ν :=
        backSite4_stepSite4 _ _
      rw [hcomm, stepSite4_backSite4]
  funext j; unfold decStapleSum4 stapleSum4
  refine Finset.sum_congr rfl fun ν hν => ?_
  rcases hno_hit ν (Finset.mem_filter.mp hν).2 with ⟨h1, h2, h3, h4, h5, h6⟩
  unfold fwdStaple4 bwdStaple4
  rw [hnot_eq _ h1, hnot_eq _ h2, hnot_eq _ h3, hnot_eq _ h4, hnot_eq _ h5, hnot_eq _ h6]

/-- The sum of the OTHER 5 staples around `e = decTouching4 s f k` (excluding the `f`-plaquette staple). -/
def decSlotR5 {L T : ℕ} (hL : 1 ≤ L) (hT : 1 ≤ T) [NeZero (2 * L)] [NeZero (2 * T)]
    (s : Shift4) (f : RemLink4 s L T) (uR : RemLink4 s L T → SU2) (k : Fin 6) : Fin 4 → ℝ :=
  let info := decSlotInfo hL hT s f k
  let e := info.decLink.1
  let U0 := mergeDec4 s (fun _ => 1) uR
  fun j => ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => ν ≠ e.2),
    ((if ν = info.stapleDir ∧ info.isFwdOfDec = true then 0 else (fwdStaple4 U0 e.1 e.2 ν).1 j) +
     (if ν = info.stapleDir ∧ info.isFwdOfDec = false then 0 else (bwdStaple4 U0 e.1 e.2 ν).1 j))

/-- Rotated/conjugated 5-staple field `R̃_k(uR)` such that
`qnormSq (decStapleSum4 s (update uR f u) (decTouching4 s f k)) = qnormSq (u.1 + R̃_k(uR))`! -/
def decSlotRtilde {L T : ℕ} (hL : 1 ≤ L) (hT : 1 ≤ T) [NeZero (2 * L)] [NeZero (2 * T)]
    (s : Shift4) (f : RemLink4 s L T) (uR : RemLink4 s L T → SU2) (k : Fin 6) : Fin 4 → ℝ :=
  let info := decSlotInfo hL hT s f k
  let U0 := mergeDec4 s (fun _ => 1) uR
  let a := info.aFun U0
  let b := info.bFun U0
  let R5 := decSlotR5 hL hT s f uR k
  if info.invU then SU2.qmul (SU2.qmul b.1 (SU2.qconj R5)) a.1
  else SU2.qmul (SU2.qmul a⁻¹.1 R5) b⁻¹.1

/-- `qnormSq (decSlotR5) ≤ 25` (sum of 5 unit quaternions in `ℝ⁴`). -/
lemma qnormSq_decSlotR5_le_25 {L T : ℕ} (hL : 1 ≤ L) (hT : 1 ≤ T) [NeZero (2 * L)] [NeZero (2 * T)]
    (s : Shift4) (f : RemLink4 s L T) (uR : RemLink4 s L T → SU2) (k : Fin 6) :
    qnormSq (decSlotR5 hL hT s f uR k) ≤ 25 := by
  -- Use triangle inequality on the 5 unit vectors!
  let info := decSlotInfo hL hT s f k
  let e := info.decLink.1
  let U0 := mergeDec4 s (fun _ => 1) uR
  have hdir_ne : info.stapleDir ≠ e.2 := decSlotInfo_stapleDir_ne hL hT s f k
  -- Express decSlotR5 as sum over Finset of 5 vectors of norm 1
  let S : Finset (Fin 4 × Bool) :=
    (Finset.univ.filter (fun p : Fin 4 × Bool => p.1 ≠ e.2)).erase (info.stapleDir, info.isFwdOfDec)
  have hmem : (info.stapleDir, info.isFwdOfDec) ∈ Finset.univ.filter (fun p : Fin 4 × Bool => p.1 ≠ e.2) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdir_ne⟩
  have hcard : S.card = 5 := by
    rw [Finset.card_erase_of_mem hmem]
    have h6 : (Finset.univ.filter (fun p : Fin 4 × Bool => p.1 ≠ e.2)).card = 6 := by
      generalize e.2 = μ; fin_cases μ <;> decide
    omega
  let vec : Fin 4 × Bool → Fin 4 → ℝ := fun p =>
    if p.2 then (fwdStaple4 U0 e.1 e.2 p.1).1 else (bwdStaple4 U0 e.1 e.2 p.1).1
  have hvec_norm : ∀ p, Real.sqrt (qnormSq (vec p)) = 1 := fun p => by
    dsimp only [vec]; cases p.2 <;> simp [qnormSq_su2]
  have hsum_eq : decSlotR5 hL hT s f uR k = fun j => ∑ p ∈ S, vec p j := by
    funext j; dsimp only [decSlotR5, info, e, U0]
    have hfilt : (Finset.univ.filter (fun p : Fin 4 × Bool => p.1 ≠ e.2)) =
        (Finset.univ.filter (fun ν : Fin 4 => ν ≠ e.2)) ×ˢ (Finset.univ : Finset Bool) := by
      ext ⟨ν, b⟩; simp
    have htot : ∑ p ∈ Finset.univ.filter (fun p : Fin 4 × Bool => p.1 ≠ e.2), vec p j =
        ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => ν ≠ e.2),
          ((fwdStaple4 U0 e.1 e.2 ν).1 j + (bwdStaple4 U0 e.1 e.2 ν).1 j) := by
      rw [hfilt, Finset.sum_product]
      refine Finset.sum_congr rfl fun ν _ => by simp [vec]
    have htot2 : ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => ν ≠ e.2),
          ((if ν = info.stapleDir ∧ info.isFwdOfDec = true then 0 else (fwdStaple4 U0 e.1 e.2 ν).1 j) +
           (if ν = info.stapleDir ∧ info.isFwdOfDec = false then 0 else (bwdStaple4 U0 e.1 e.2 ν).1 j)) +
        vec (info.stapleDir, info.isFwdOfDec) j =
        ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => ν ≠ e.2),
          ((fwdStaple4 U0 e.1 e.2 ν).1 j + (bwdStaple4 U0 e.1 e.2 ν).1 j) := by
      have hdir_mem : info.stapleDir ∈ Finset.univ.filter (fun ν : Fin 4 => ν ≠ e.2) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdir_ne⟩
      rw [← Finset.add_sum_erase _ _ hdir_mem, ← Finset.add_sum_erase _ _ hdir_mem]
      have hrest : ∑ ν ∈ (Finset.univ.filter (fun ν : Fin 4 => ν ≠ e.2)).erase info.stapleDir,
            ((if ν = info.stapleDir ∧ info.isFwdOfDec = true then 0 else (fwdStaple4 U0 e.1 e.2 ν).1 j) +
             (if ν = info.stapleDir ∧ info.isFwdOfDec = false then 0 else (bwdStaple4 U0 e.1 e.2 ν).1 j)) =
          ∑ ν ∈ (Finset.univ.filter (fun ν : Fin 4 => ν ≠ e.2)).erase info.stapleDir,
            ((fwdStaple4 U0 e.1 e.2 ν).1 j + (bwdStaple4 U0 e.1 e.2 ν).1 j) :=
        Finset.sum_congr rfl fun ν hν => by simp [(Finset.mem_erase.mp hν).1]
      rw [hrest]; cases info.isFwdOfDec <;> simp [vec] <;> ring
    have hsumS : (∑ p ∈ S, vec p j) + vec (info.stapleDir, info.isFwdOfDec) j =
        ∑ p ∈ Finset.univ.filter (fun p : Fin 4 × Bool => p.1 ≠ e.2), vec p j := by
      dsimp only [S]; rw [add_comm]
      exact Finset.add_sum_erase _ (fun p => vec p j) hmem
    linarith
  have hnorm_sum : ∀ (T : Finset (Fin 4 × Bool)),
      Real.sqrt (qnormSq (fun j => ∑ p ∈ T, vec p j)) ≤ (T.card : ℝ) := by
    intro T; induction T using Finset.cons_induction with
    | empty => simp [qnormSq, qdot]
    | cons a s' ha ih =>
      have hrew : (fun j => ∑ p ∈ Finset.cons a s' ha, vec p j) = vec a + (fun j => ∑ p ∈ s', vec p j) := by
        funext j; rw [Finset.sum_cons]; rfl
      rw [hrew, Finset.card_cons, Nat.cast_add, Nat.cast_one]
      calc Real.sqrt (qnormSq (vec a + fun j => ∑ p ∈ s', vec p j))
          ≤ Real.sqrt (qnormSq (vec a)) + Real.sqrt (qnormSq (fun j => ∑ p ∈ s', vec p j)) := qnorm_tri _ _
        _ ≤ 1 + (s'.card : ℝ) := by rw [hvec_norm a]; linarith
        _ = (s'.card : ℝ) + 1 := add_comm _ _
  have h5 : Real.sqrt (qnormSq (decSlotR5 hL hT s f uR k)) ≤ 5 := by
    rw [hsum_eq]; simpa [hcard] using hnorm_sum S
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h5 2
  rw [Real.sq_sqrt (qnormSq_nonneg _)] at hsq; norm_num at hsq; exact hsq

lemma qnormSq_decSlotRtilde_le_25 {L T : ℕ} (hL : 1 ≤ L) (hT : 1 ≤ T) [NeZero (2 * L)] [NeZero (2 * T)]
    (s : Shift4) (f : RemLink4 s L T) (uR : RemLink4 s L T → SU2) (k : Fin 6) :
    qnormSq (decSlotRtilde hL hT s f uR k) ≤ 25 := by
  have heq : qnormSq (decSlotRtilde hL hT s f uR k) = qnormSq (decSlotR5 hL hT s f uR k) := by
    unfold decSlotRtilde; dsimp only; split_ifs
    · rw [qnormSq_qmul, qnormSq_qmul, qnormSq_qconj, qnormSq_su2, qnormSq_su2, one_mul, mul_one]
    · rw [qnormSq_qmul, qnormSq_qmul, qnormSq_su2, qnormSq_su2, one_mul, mul_one]
  rw [heq]; exact qnormSq_decSlotR5_le_25 hL hT s f uR k

/-- Exact `su2Z` reduction for every touching decimated link `decTouching4 s f k`:
`Real.log (su2Z (β • decStapleSum4 s (update uR f u) (decTouching4 s f k))) = Real.log (su2Z (β • (u.1 + decSlotRtilde s f uR k)))`! -/
lemma log_su2Z_decTouching4_eq {L T : ℕ} (hL : 2 ≤ L) (hT : 2 ≤ T)
    [NeZero (2 * L)] [NeZero (2 * T)] (s : Shift4) (β : ℝ)
    (f : RemLink4 s L T) (uR : RemLink4 s L T → SU2) (u : SU2) (k : Fin 6) :
    Real.log (su2Z (fun j => β * decStapleSum4 s (Function.update uR f u)
        (decTouching4 (by omega) (by omega) s f k) j)) =
      Real.log (su2Z (fun j => β * (u.1 j + decSlotRtilde (by omega) (by omega) s f uR k j))) := by
  have hL1 : 1 ≤ L := by omega
  have hT1 : 1 ≤ T := by omega
  rw [log_su2Z_eq_psiSU2, log_su2Z_eq_psiSU2]
  congr 1
  -- Scale β² out of qnormSq!
  have hscale : ∀ v : Fin 4 → ℝ, qnormSq (fun j => β * v j) = β ^ 2 * qnormSq v := fun v => by
    unfold qnormSq qdot; ring
  rw [hscale, hscale]; congr 1
  set info := decSlotInfo hL1 hT1 s f k
  set e := info.decLink.1
  set U0 := mergeDec4 s (fun _ => 1) uR
  set Uu := mergeDec4 s (fun _ => 1) (Function.update uR f u)
  -- Helper: Uu l = U0 l whenever l ≠ f.1
  have hUu_ne : ∀ l : Link4 (2 * L) (2 * T), l ≠ f.1 → Uu l = U0 l := fun l hl => by
    dsimp only [Uu, U0]
    by_cases hd : isDecimatedLink4 s l = true
    · rw [mergeDec4_apply_dec s _ _ ⟨l, hd⟩, mergeDec4_apply_dec s _ _ ⟨l, hd⟩]
    · rw [mergeDec4_apply_rem s _ _ ⟨l, hd⟩, mergeDec4_apply_rem s _ _ ⟨l, hd⟩,
        Function.update_of_ne (fun h => hl (congrArg Subtype.val h))]
  have hUu_f : Uu f.1 = u := by
    dsimp only [Uu]; rw [mergeDec4_apply_rem s _ _ f, Function.update_self]
  -- Step 1: The staple at `(info.stapleDir, info.isFwdOfDec)` of `e` equals `a * (if invU then u⁻¹ else u) * b`!
  have hhit_staple :
      (if info.isFwdOfDec then fwdStaple4 Uu e.1 e.2 info.stapleDir else bwdStaple4 Uu e.1 e.2 info.stapleDir) =
        info.aFun U0 * (if info.invU then u⁻¹ else u) * info.bFun U0 := by
    have h2L : 2 ≤ 2 * L := by omega
    have h2T : 2 ≤ 2 * T := by omega
    have hne : otherDir4 f.1.2 (slotDir k) ≠ f.1.2 := otherDir4_ne f.1.2 (slotDir k)
    have hne_c1 : (f.1.1, otherDir4 f.1.2 (slotDir k)) ≠ f.1 := fun h => hne (Prod.mk.inj h).2
    have hne_c2 : (stepSite4 f.1.1 f.1.2, otherDir4 f.1.2 (slotDir k)) ≠ f.1 := fun h => hne (Prod.mk.inj h).2
    have hne_c0 : (stepSite4 f.1.1 (otherDir4 f.1.2 (slotDir k)), f.1.2) ≠ f.1 :=
      fun h => stepSite4_ne_self h2L h2T f.1.1 _ (Prod.mk.inj h).1
    have hne_b0 : (backSite4 f.1.1 (otherDir4 f.1.2 (slotDir k)), f.1.2) ≠ f.1 :=
      fun h => backSite4_ne_self hL hT f.1.1 _ (Prod.mk.inj h).1
    have hne_b1 : (backSite4 f.1.1 (otherDir4 f.1.2 (slotDir k)), otherDir4 f.1.2 (slotDir k)) ≠ f.1 :=
      fun h => hne (Prod.mk.inj h).2
    have hne_b2 : (stepSite4 (backSite4 f.1.1 (otherDir4 f.1.2 (slotDir k))) f.1.2, otherDir4 f.1.2 (slotDir k)) ≠ f.1 :=
      fun h => hne (Prod.mk.inj h).2
    dsimp only [info, e, decSlotInfo]
    by_cases hf : slotFwd k = true <;> simp only [hf, Bool.false_eq_true, ↓reduceIte]
    · by_cases h0 : isDecimatedLink4 s (stepSite4 f.1.1 (otherDir4 f.1.2 (slotDir k)), f.1.2) = true
      · simp only [h0, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, bwdStaple4, backSite4_stepSite4]
        rw [hUu_ne _ hne_c1, hUu_ne _ hne_c2, hUu_f]
      · by_cases h1 : isDecimatedLink4 s (f.1.1, otherDir4 f.1.2 (slotDir k)) = true
        · simp only [h0, h1, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, fwdStaple4, one_mul, mul_assoc]
          rw [hUu_ne _ hne_c2, hUu_ne _ hne_c0, hUu_f]
        · simp only [h0, h1, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, bwdStaple4, backSite4_stepSite4, one_mul, mul_assoc]
          rw [hUu_ne _ hne_c1, hUu_ne _ hne_c0, hUu_f]
    · by_cases h0 : isDecimatedLink4 s (backSite4 f.1.1 (otherDir4 f.1.2 (slotDir k)), f.1.2) = true
      · simp only [h0, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, fwdStaple4, stepSite4_backSite4]
        rw [hUu_ne _ hne_b1, hUu_ne _ hne_b2, hUu_f]
      · by_cases h1 : isDecimatedLink4 s (backSite4 f.1.1 (otherDir4 f.1.2 (slotDir k)), otherDir4 f.1.2 (slotDir k)) = true
        · simp only [h0, h1, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte, fwdStaple4, stepSite4_backSite4, mul_one]
          rw [hUu_ne _ hne_b0, hUu_ne _ hne_b2, hUu_f]
        · simp only [h0, h1, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, bwdStaple4, backSite4_stepSite4, stepSite4_backSite4, mul_one]
          rw [hUu_ne _ hne_b0, hUu_ne _ hne_b1, hUu_f]
  -- Step 2: None of the OTHER 5 staples around `e` contains `f.1`, so `decSlotR5` is independent of `u`!
  have hR5_eq : ∀ (ν : Fin 4), ν ≠ e.2 →
      ((if ν = info.stapleDir ∧ info.isFwdOfDec = true then 0 else (fwdStaple4 Uu e.1 e.2 ν).1) =
       (if ν = info.stapleDir ∧ info.isFwdOfDec = true then 0 else (fwdStaple4 U0 e.1 e.2 ν).1)) ∧
      ((if ν = info.stapleDir ∧ info.isFwdOfDec = false then 0 else (bwdStaple4 Uu e.1 e.2 ν).1) =
       (if ν = info.stapleDir ∧ info.isFwdOfDec = false then 0 else (bwdStaple4 U0 e.1 e.2 ν).1)) := by
    intro ν hν
    -- Every staple (e, ν, isFwd) ≠ (e, info.stapleDir, info.isFwdOfDec) is disjoint from f.1 (since 2L, 2T ≥ 4)!
    have h2L : 2 ≤ 2 * L := by omega
    have h2T : 2 ≤ 2 * T := by omega
    have hdisj_fwd : ¬(ν = info.stapleDir ∧ info.isFwdOfDec = true) →
        (e.1, ν) ≠ f.1 ∧ (stepSite4 e.1 ν, e.2) ≠ f.1 ∧ (stepSite4 e.1 e.2, ν) ≠ f.1 := by
      intro hnot
      set x := f.1.1; set μ := f.1.2; set ν₀ := otherDir4 μ (slotDir k)
      have hne₀ : ν₀ ≠ μ := otherDir4_ne μ (slotDir k)
      dsimp only [info, e, decSlotInfo] at hnot hν ⊢
      by_cases hf : slotFwd k = true <;> simp only [hf, Bool.false_eq_true, ↓reduceIte] at hnot hν ⊢
      · split_ifs at hnot hν ⊢
        · refine ⟨fun h => hν (Prod.mk.inj h).2, fun h => ?_, fun h => hν (Prod.mk.inj h).2⟩
          have hs := (Prod.mk.inj h).1
          by_cases hν_eq : ν = ν₀
          · rw [hν_eq] at hs
            have h2 := congrArg (fun y => backSite4 y ν₀) hs
            rw [backSite4_stepSite4] at h2
            exact stepSite4_ne_backSite4_same hL hT x ν₀ h2
          · have h2 : stepSite4 x ν = backSite4 x ν₀ := by
              have := congrArg (fun y => backSite4 y ν₀) hs
              rwa [stepSite4_comm, backSite4_stepSite4] at this
            exact (stepSite4_ne_stepSite4_of_dir hL hT x hν_eq).2.1 h2
        · have hν_ne : ν ≠ μ := fun h => hnot ⟨h, rfl⟩
          refine ⟨fun h => hν_ne (Prod.mk.inj h).2, fun h => hne₀ (Prod.mk.inj h).2, fun h => hν_ne (Prod.mk.inj h).2⟩
        · refine ⟨fun h => stepSite4_ne_self h2L h2T x μ (Prod.mk.inj h).1, fun h => hne₀ (Prod.mk.inj h).2, fun h => ?_⟩
          have hs := (Prod.mk.inj h).1
          have h2 : stepSite4 x ν₀ = backSite4 x μ := by
            have := congrArg (fun y => backSite4 y μ) hs
            rwa [stepSite4_comm, backSite4_stepSite4] at this
          exact (stepSite4_ne_stepSite4_of_dir hL hT x hne₀).2.1 h2
      · split_ifs at hnot hν ⊢
        · have hν_ne : ν ≠ ν₀ := fun h => hnot ⟨h, rfl⟩
          refine ⟨fun h => hν (Prod.mk.inj h).2, fun h => ?_, fun h => hν (Prod.mk.inj h).2⟩
          have hs := (Prod.mk.inj h).1
          have h1 : stepSite4 (backSite4 x ν₀) ν = x := hs
          have h2 : stepSite4 x ν = stepSite4 x ν₀ := by
            have := congrArg (fun y => stepSite4 y ν₀) h1
            rwa [stepSite4_comm, stepSite4_backSite4] at this
          exact (stepSite4_ne_stepSite4_of_dir hL hT x hν_ne).1 h2
        · have hν_ne : ν ≠ μ := fun h => hnot ⟨h, rfl⟩
          refine ⟨fun h => hν_ne (Prod.mk.inj h).2, fun h => hne₀ (Prod.mk.inj h).2, fun h => hν_ne (Prod.mk.inj h).2⟩
        · refine ⟨fun h => ?_, fun h => hne₀ (Prod.mk.inj h).2, fun h => ?_⟩
          · exact (site_coord_eq_of_eq hL hT x hne₀.symm).2.1 (Prod.mk.inj h).1.symm
          · have h2 : stepSite4 (stepSite4 (backSite4 x ν₀) μ) ν₀ = stepSite4 x μ := by
              rw [stepSite4_comm, stepSite4_backSite4]
            have hs := (Prod.mk.inj h).1; rw [h2] at hs
            exact stepSite4_ne_self h2L h2T x μ hs
    have hdisj_bwd : ¬(ν = info.stapleDir ∧ info.isFwdOfDec = false) →
        (backSite4 e.1 ν, ν) ≠ f.1 ∧ (backSite4 e.1 ν, e.2) ≠ f.1 ∧
        (stepSite4 (backSite4 e.1 ν) e.2, ν) ≠ f.1 := by
      intro hnot
      set x := f.1.1; set μ := f.1.2; set ν₀ := otherDir4 μ (slotDir k)
      have hne₀ : ν₀ ≠ μ := otherDir4_ne μ (slotDir k)
      dsimp only [info, e, decSlotInfo] at hnot hν ⊢
      by_cases hf : slotFwd k = true <;> simp only [hf, Bool.false_eq_true, ↓reduceIte] at hnot hν ⊢
      · split_ifs at hnot hν ⊢
        · have hν_ne : ν ≠ ν₀ := fun h => hnot ⟨h, rfl⟩
          refine ⟨fun h => hν (Prod.mk.inj h).2, fun h => ?_, fun h => hν (Prod.mk.inj h).2⟩
          have h2 := congrArg (fun y => stepSite4 y ν) (Prod.mk.inj h).1
          rw [stepSite4_backSite4] at h2
          exact (stepSite4_ne_stepSite4_of_dir hL hT x hν_ne.symm).1 h2
        · refine ⟨fun h => backSite4_ne_self hL hT x ν (Prod.mk.inj h).1, fun h => hne₀ (Prod.mk.inj h).2, fun h => ?_⟩
          have hν_eq : ν = μ := (Prod.mk.inj h).2
          rw [hν_eq] at h
          have h2 := congrArg (fun y => stepSite4 y μ) (Prod.mk.inj h).1
          rw [stepSite4_comm, stepSite4_backSite4] at h2
          exact (stepSite4_ne_stepSite4_of_dir hL hT x hne₀).1 h2
        · have hν_ne : ν ≠ μ := fun h => hnot ⟨h, rfl⟩
          refine ⟨fun h => hν_ne (Prod.mk.inj h).2, fun h => hne₀ (Prod.mk.inj h).2, fun h => hν_ne (Prod.mk.inj h).2⟩
      · split_ifs at hnot hν ⊢
        · refine ⟨fun h => hν (Prod.mk.inj h).2, fun h => ?_, fun h => hν (Prod.mk.inj h).2⟩
          have hs := (Prod.mk.inj h).1
          by_cases hν_eq : ν = ν₀
          · rw [hν_eq] at hs
            have h2 := congrArg (fun y => stepSite4 y ν₀) hs
            rw [stepSite4_backSite4] at h2
            exact stepSite4_ne_backSite4_same hL hT x ν₀ h2.symm
          · have h2 := congrArg (fun y => stepSite4 y ν) hs
            rw [stepSite4_backSite4] at h2
            exact (stepSite4_ne_stepSite4_of_dir hL hT x hν_eq).2.1 h2.symm
        · refine ⟨fun h => ?_, fun h => hne₀ (Prod.mk.inj h).2, fun h => ?_⟩
          · have h2 := congrArg (fun y => stepSite4 y ν) (Prod.mk.inj h).1
            rw [stepSite4_backSite4] at h2
            have hν_eq : ν = μ := (Prod.mk.inj h).2
            rw [hν_eq] at h2
            exact (stepSite4_ne_stepSite4_of_dir hL hT x hne₀.symm).2.1 h2.symm
          · have hν_eq : ν = μ := (Prod.mk.inj h).2
            rw [hν_eq] at h
            have h1 : stepSite4 (backSite4 (backSite4 x ν₀) μ) ν₀ = backSite4 x μ := by
              rw [stepSite4_backSite4_comm (backSite4 x ν₀) hne₀.symm, stepSite4_backSite4]
            rw [h1] at h; exact backSite4_ne_self hL hT x μ (Prod.mk.inj h).1
        · have hν_ne : ν ≠ μ := fun h => hnot ⟨h, rfl⟩
          refine ⟨fun h => hν_ne (Prod.mk.inj h).2, fun h => hne₀ (Prod.mk.inj h).2, fun h => hν_ne (Prod.mk.inj h).2⟩
    constructor
    · split_ifs with h
      · rfl
      · rcases hdisj_fwd h with ⟨h1, h2, h3⟩
        unfold fwdStaple4; rw [hUu_ne _ h1, hUu_ne _ h2, hUu_ne _ h3]
    · split_ifs with h
      · rfl
      · rcases hdisj_bwd h with ⟨h1, h2, h3⟩
        unfold bwdStaple4; rw [hUu_ne _ h1, hUu_ne _ h2, hUu_ne _ h3]
  -- Step 3: Combine Step 1 and Step 2: decStapleSum4 = (a * u^{±1} * b) + decSlotR5!
  have hsum_split : decStapleSum4 s (Function.update uR f u) info.decLink =
      (info.aFun U0 * (if info.invU then u⁻¹ else u) * info.bFun U0).1 + decSlotR5 hL1 hT1 s f uR k := by
    funext j
    have hdir_ne : info.stapleDir ≠ e.2 := decSlotInfo_stapleDir_ne hL1 hT1 s f k
    have hdir_mem : info.stapleDir ∈ Finset.univ.filter (fun ν : Fin 4 => ν ≠ e.2) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdir_ne⟩
    change (∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => ν ≠ e.2),
        ((fwdStaple4 Uu e.1 e.2 ν).1 j + (bwdStaple4 Uu e.1 e.2 ν).1 j)) =
      (info.aFun U0 * (if info.invU then u⁻¹ else u) * info.bFun U0).1 j +
      (∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => ν ≠ e.2),
        ((if ν = info.stapleDir ∧ info.isFwdOfDec = true then 0 else (fwdStaple4 U0 e.1 e.2 ν).1 j) +
         (if ν = info.stapleDir ∧ info.isFwdOfDec = false then 0 else (bwdStaple4 U0 e.1 e.2 ν).1 j)))
    rw [← Finset.add_sum_erase _ _ hdir_mem, ← Finset.add_sum_erase _ _ hdir_mem]
    have hrest : ∑ ν ∈ (Finset.univ.filter (fun ν : Fin 4 => ν ≠ e.2)).erase info.stapleDir,
          ((fwdStaple4 Uu e.1 e.2 ν).1 j + (bwdStaple4 Uu e.1 e.2 ν).1 j) =
        ∑ ν ∈ (Finset.univ.filter (fun ν : Fin 4 => ν ≠ e.2)).erase info.stapleDir,
          ((if ν = info.stapleDir ∧ info.isFwdOfDec = true then 0 else (fwdStaple4 U0 e.1 e.2 ν).1 j) +
           (if ν = info.stapleDir ∧ info.isFwdOfDec = false then 0 else (bwdStaple4 U0 e.1 e.2 ν).1 j)) := by
      refine Finset.sum_congr rfl fun ν hν => ?_
      have hne := (Finset.mem_erase.mp hν).1
      have hν_f := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hν)).2
      have h1 := congrFun (hR5_eq ν hν_f).1 j
      have h2 := congrFun (hR5_eq ν hν_f).2 j
      simp [hne] at h1 h2 ⊢; rw [h1, h2]
    rw [hrest, ← hhit_staple]
    have h1 := congrFun (hR5_eq info.stapleDir hdir_ne).1 j
    have h2 := congrFun (hR5_eq info.stapleDir hdir_ne).2 j
    cases hf : info.isFwdOfDec <;> simp [hf] at h1 h2 ⊢ <;> linarith
  -- Step 4: Orthogonal invariance of `qnormSq` gives `qnormSq ((a * u^{±1} * b) + R5) = qnormSq (u + R̃)`!
  change qnormSq (decStapleSum4 s (Function.update uR f u) info.decLink) =
    qnormSq (fun j => u.1 j + decSlotRtilde hL1 hT1 s f uR k j)
  rw [hsum_split]
  set a := info.aFun U0; set b := info.bFun U0; set R5 := decSlotR5 hL1 hT1 s f uR k
  dsimp only [decSlotRtilde]
  cases hi : info.invU <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · -- invU = false: qnormSq ((a * u * b).1 + R5) = qnormSq (u.1 + a⁻¹ * R5 * b⁻¹)
    change qnormSq ((a * u * b).1 + R5) = qnormSq (u.1 + SU2.qmul (SU2.qmul a⁻¹.1 R5) b⁻¹.1)
    have hrew : u.1 + SU2.qmul (SU2.qmul a⁻¹.1 R5) b⁻¹.1 =
        SU2.qmul (SU2.qmul a⁻¹.1 ((a * u * b).1 + R5)) b⁻¹.1 := by
      rw [qmul_add_right, qmul_add_left]; congr 1
      have hgrp : a⁻¹ * (a * u * b) * b⁻¹ = u := by group
      exact (congrArg Subtype.val hgrp).symm
    rw [hrew, qnormSq_qmul, qnormSq_qmul, qnormSq_su2, qnormSq_su2, one_mul, mul_one]
  · -- invU = true: qnormSq ((a * u⁻¹ * b).1 + R5) = qnormSq (u.1 + b * qconj R5 * a)
    change qnormSq ((a * u⁻¹ * b).1 + R5) = qnormSq (u.1 + SU2.qmul (SU2.qmul b.1 (SU2.qconj R5)) a.1)
    have hrew : u.1 + SU2.qmul (SU2.qmul b.1 (SU2.qconj R5)) a.1 =
        SU2.qmul (SU2.qmul b.1 (SU2.qconj ((a * u⁻¹ * b).1 + R5))) a.1 := by
      rw [qconj_add, qmul_add_right, qmul_add_left]; congr 1
      have hgrp : b * (a * u⁻¹ * b)⁻¹ * a = u := by group
      exact (congrArg Subtype.val hgrp).symm
    rw [hrew, qnormSq_qmul, qnormSq_qmul, qnormSq_qconj, qnormSq_su2, qnormSq_su2, one_mul, mul_one]

/-- Exact single-link conditional formula for `decimatedAction4 s β` at remaining link `f`:
equals `su2TiltedExpect (fun u => ∑ k : Fin 6, log su2Z (β • (u.1 + decSlotRtilde s f uR k))) (fun u => F (update uR f u))`! -/
theorem singleLinkCond_decimatedAction4_eq {L T : ℕ} (hL : 2 ≤ L) (hT : 2 ≤ T)
    [NeZero (2 * L)] [NeZero (2 * T)] (s : Shift4) (β : ℝ)
    (f : RemLink4 s L T) (F : (RemLink4 s L T → SU2) → ℝ) (uR : RemLink4 s L T → SU2) :
    singleLinkCond (decimatedAction4 s β) f F uR =
      su2TiltedExpect
        (fun u : SU2 => ∑ k : Fin 6, Real.log (su2Z (fun j => β * (u.1 j + decSlotRtilde (by omega) (by omega) s f uR k j))))
        (fun u : SU2 => F (Function.update uR f u)) := by
  have hL1 : 1 ≤ L := by omega
  have hT1 : 1 ≤ T := by omega
  let S_touch : Finset (DecLink4 s L T) := Finset.univ.image (decTouching4 hL1 hT1 s f)
  let S_rest : Finset (DecLink4 s L T) := Finset.univ \ S_touch
  let C_rest : ℝ := ∑ e ∈ S_rest, Real.log (su2Z (fun j => β * decStapleSum4 s uR e j))
  have hact_split : ∀ u : SU2, decimatedAction4 s β (Function.update uR f u) =
      C_rest + ∑ k : Fin 6, Real.log (su2Z (fun j => β * (u.1 j + decSlotRtilde hL1 hT1 s f uR k j))) := fun u => by
    unfold decimatedAction4
    have hunion : S_rest ∪ S_touch = Finset.univ := Finset.sdiff_union_of_subset (Finset.subset_univ _)
    rw [← hunion, Finset.sum_union Finset.sdiff_disjoint]
    congr 1
    · refine Finset.sum_congr rfl fun e he => ?_
      have hnot : ∀ k : Fin 6, decTouching4 hL1 hT1 s f k ≠ e := fun k hk =>
        (Finset.mem_sdiff.mp he).2 (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, hk⟩)
      rw [decStapleSum4_update_eq_of_not_touching hL1 hT1 s f uR u e hnot]
    · rw [Finset.sum_image (fun k₁ _ k₂ _ h => decTouching4_injective hL hT s f h)]
      exact Finset.sum_congr rfl fun k _ => log_su2Z_decTouching4_eq hL hT s β f uR u k
  unfold singleLinkCond singleLinkZ su2TiltedExpect su2TiltedZ
  simp_rw [hact_split, Real.exp_add]
  have hnum : (∫ u : SU2, F (Function.update uR f u) *
      (Real.exp C_rest * Real.exp (∑ k : Fin 6, Real.log (su2Z (fun j => β * (u.1 j + decSlotRtilde hL1 hT1 s f uR k j))))) ∂su2Haar) =
      Real.exp C_rest * ∫ u : SU2, F (Function.update uR f u) *
        Real.exp (∑ k : Fin 6, Real.log (su2Z (fun j => β * (u.1 j + decSlotRtilde hL1 hT1 s f uR k j)))) ∂su2Haar := by
    rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun u => by ring)
  rw [hnum, integral_const_mul]
  have hene : Real.exp C_rest ≠ 0 := (Real.exp_pos _).ne'
  rw [div_eq_inv_mul, mul_inv, mul_comm (Real.exp C_rest)⁻¹, mul_assoc, ← mul_assoc (Real.exp C_rest)⁻¹,
    inv_mul_cancel₀ hene, one_mul]

/-- Explicit integer Dobrushin weight `decWeightSlot s f k g : ℕ` for slot `k : Fin 6` and link `g : RemLink4`:
counts `5` for each of the 2 other links in the `f`-plaquette + `1` for each of the 15 link-slots in `decSlotR5`! -/
def decWeightSlot {L T : ℕ} (hL : 1 ≤ L) (hT : 1 ≤ T) [NeZero (2 * L)] [NeZero (2 * T)]
    (s : Shift4) (f : RemLink4 s L T) (k : Fin 6) (g : RemLink4 s L T) : ℕ :=
  let info := decSlotInfo hL hT s f k
  let e := info.decLink.1
  (if g.1 = info.other1 then 5 else 0) + (if g.1 = info.other2 then 5 else 0) +
  ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => ν ≠ e.2),
    ((if ν = info.stapleDir ∧ info.isFwdOfDec = true then 0 else
        (if g.1 = (e.1, ν) then 1 else 0) + (if g.1 = (stepSite4 e.1 ν, e.2) then 1 else 0) +
        (if g.1 = (stepSite4 e.1 e.2, ν) then 1 else 0)) +
     (if ν = info.stapleDir ∧ info.isFwdOfDec = false then 0 else
        (if g.1 = (backSite4 e.1 ν, ν) then 1 else 0) + (if g.1 = (backSite4 e.1 ν, e.2) then 1 else 0) +
        (if g.1 = (stepSite4 (backSite4 e.1 ν) e.2, ν) then 1 else 0)))

/-- Total decimated Dobrushin integer weight `decWeight4 s f g` (diagonal zeroed out!). -/
def decWeight4 {L T : ℕ} (hL : 1 ≤ L) (hT : 1 ≤ T) [NeZero (2 * L)] [NeZero (2 * T)]
    (s : Shift4) (f g : RemLink4 s L T) : ℕ :=
  if g = f then 0 else ∑ k : Fin 6, decWeightSlot hL hT s f k g

/-- Total weight per slot `k` is `≤ 25`, hence `∑ g, decWeight4 s f g ≤ 6 * 25 = 150`! -/
lemma sum_decWeight4_le_150 {L T : ℕ} (hL : 1 ≤ L) (hT : 1 ≤ T) [NeZero (2 * L)] [NeZero (2 * T)]
    (s : Shift4) (f : RemLink4 s L T) :
    ∑ g : RemLink4 s L T, (decWeight4 hL hT s f g : ℝ) ≤ 150 := by
  have hind_le : ∀ (l : Link4 (2 * L) (2 * T)) (c : ℕ),
      ∑ g : RemLink4 s L T, (if g.1 = l then c else 0) ≤ c := fun l c => by
    by_cases h : ¬(isDecimatedLink4 s l = true)
    · have h1 : ∑ g : RemLink4 s L T, (if g.1 = l then c else 0) =
          ∑ g : RemLink4 s L T, (if g = ⟨l, h⟩ then c else 0) :=
        Finset.sum_congr rfl fun g _ => by
          by_cases hgl : g.1 = l
          · have : g = ⟨l, h⟩ := Subtype.ext hgl; simp [this]
          · have : g ≠ ⟨l, h⟩ := fun he => hgl (congrArg Subtype.val he); simp [hgl, this]
      rw [h1, Finset.sum_ite_eq']; simp
    · have h0 : ∀ g : RemLink4 s L T, g.1 ≠ l := fun g he => g.2 (he ▸ Classical.not_not.mp h)
      simp [h0]
  have hslot : ∀ k : Fin 6, ∑ g : RemLink4 s L T, decWeightSlot hL hT s f k g ≤ 25 := fun k => by
    unfold decWeightSlot
    set info := decSlotInfo hL hT s f k
    set e := info.decLink.1
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm]
    have h1 := hind_le info.other1 5
    have h2 := hind_le info.other2 5
    have h3 : ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => ν ≠ e.2),
        ∑ g : RemLink4 s L T,
          ((if ν = info.stapleDir ∧ info.isFwdOfDec = true then 0 else
              (if g.1 = (e.1, ν) then 1 else 0) + (if g.1 = (stepSite4 e.1 ν, e.2) then 1 else 0) +
              (if g.1 = (stepSite4 e.1 e.2, ν) then 1 else 0)) +
           (if ν = info.stapleDir ∧ info.isFwdOfDec = false then 0 else
              (if g.1 = (backSite4 e.1 ν, ν) then 1 else 0) + (if g.1 = (backSite4 e.1 ν, e.2) then 1 else 0) +
              (if g.1 = (stepSite4 (backSite4 e.1 ν) e.2, ν) then 1 else 0))) ≤ 15 := by
      have hdir_ne : info.stapleDir ≠ e.2 := decSlotInfo_stapleDir_ne hL hT s f k
      have hdir_mem : info.stapleDir ∈ Finset.univ.filter (fun ν : Fin 4 => ν ≠ e.2) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdir_ne⟩
      have hcard_er : ((Finset.univ.filter (fun ν : Fin 4 => ν ≠ e.2)).erase info.stapleDir).card = 2 := by
        rw [Finset.card_erase_of_mem hdir_mem]
        have h3c : (Finset.univ.filter (fun ν : Fin 4 => ν ≠ e.2)).card = 3 := by
          generalize e.2 = μ; fin_cases μ <;> decide
        omega
      have hterm_le : ∀ ν, ∑ g : RemLink4 s L T,
            ((if ν = info.stapleDir ∧ info.isFwdOfDec = true then 0 else
                (if g.1 = (e.1, ν) then 1 else 0) + (if g.1 = (stepSite4 e.1 ν, e.2) then 1 else 0) +
                (if g.1 = (stepSite4 e.1 e.2, ν) then 1 else 0)) +
             (if ν = info.stapleDir ∧ info.isFwdOfDec = false then 0 else
                (if g.1 = (backSite4 e.1 ν, ν) then 1 else 0) + (if g.1 = (backSite4 e.1 ν, e.2) then 1 else 0) +
                (if g.1 = (stepSite4 (backSite4 e.1 ν) e.2, ν) then 1 else 0))) ≤
            (if ν = info.stapleDir ∧ info.isFwdOfDec = true then 0 else 3) +
            (if ν = info.stapleDir ∧ info.isFwdOfDec = false then 0 else 3) := fun ν => by
        rw [Finset.sum_add_distrib]
        refine Nat.add_le_add ?_ ?_
        · split_ifs
          · simp
          · rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
            have ha := hind_le (e.1, ν) 1; have hb := hind_le (stepSite4 e.1 ν, e.2) 1
            have hc := hind_le (stepSite4 e.1 e.2, ν) 1; omega
        · split_ifs
          · simp
          · rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
            have ha := hind_le (backSite4 e.1 ν, ν) 1; have hb := hind_le (backSite4 e.1 ν, e.2) 1
            have hc := hind_le (stepSite4 (backSite4 e.1 ν) e.2, ν) 1; omega
      calc _ ≤ ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => ν ≠ e.2),
              ((if ν = info.stapleDir ∧ info.isFwdOfDec = true then 0 else 3) +
               (if ν = info.stapleDir ∧ info.isFwdOfDec = false then 0 else 3)) :=
            Finset.sum_le_sum fun ν _ => hterm_le ν
        _ = ((if info.stapleDir = info.stapleDir ∧ info.isFwdOfDec = true then 0 else 3) +
             (if info.stapleDir = info.stapleDir ∧ info.isFwdOfDec = false then 0 else 3)) +
            ∑ ν ∈ (Finset.univ.filter (fun ν : Fin 4 => ν ≠ e.2)).erase info.stapleDir,
              ((if ν = info.stapleDir ∧ info.isFwdOfDec = true then 0 else 3) +
               (if ν = info.stapleDir ∧ info.isFwdOfDec = false then 0 else 3)) :=
            (Finset.add_sum_erase _ (fun ν =>
              (if ν = info.stapleDir ∧ info.isFwdOfDec = true then 0 else 3) +
              (if ν = info.stapleDir ∧ info.isFwdOfDec = false then 0 else 3)) hdir_mem).symm
        _ = 3 + 2 * 6 := by
            have h1' : (if info.stapleDir = info.stapleDir ∧ info.isFwdOfDec = true then 0 else 3) +
                (if info.stapleDir = info.stapleDir ∧ info.isFwdOfDec = false then 0 else 3) = 3 := by
              cases info.isFwdOfDec <;> simp
            have h2' : ∑ ν ∈ (Finset.univ.filter (fun ν : Fin 4 => ν ≠ e.2)).erase info.stapleDir,
                ((if ν = info.stapleDir ∧ info.isFwdOfDec = true then 0 else 3) +
                 (if ν = info.stapleDir ∧ info.isFwdOfDec = false then 0 else 3)) = 2 * 6 := by
              trans (∑ _ν ∈ (Finset.univ.filter (fun ν : Fin 4 => ν ≠ e.2)).erase info.stapleDir, 6)
              · exact Finset.sum_congr rfl fun ν hν => by simp [(Finset.mem_erase.mp hν).1]
              · rw [Finset.sum_const, hcard_er, smul_eq_mul]
            rw [h1', h2']
        _ = 15 := by norm_num
    change (∑ g : RemLink4 s L T, if g.1 = info.other1 then 5 else 0) +
      (∑ g : RemLink4 s L T, if g.1 = info.other2 then 5 else 0) +
      (∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => ν ≠ e.2),
        ∑ g : RemLink4 s L T,
          ((if ν = info.stapleDir ∧ info.isFwdOfDec = true then 0 else
              (if g.1 = (e.1, ν) then 1 else 0) + (if g.1 = (stepSite4 e.1 ν, e.2) then 1 else 0) +
              (if g.1 = (stepSite4 e.1 e.2, ν) then 1 else 0)) +
           (if ν = info.stapleDir ∧ info.isFwdOfDec = false then 0 else
              (if g.1 = (backSite4 e.1 ν, ν) then 1 else 0) + (if g.1 = (backSite4 e.1 ν, e.2) then 1 else 0) +
              (if g.1 = (stepSite4 (backSite4 e.1 ν) e.2, ν) then 1 else 0)))) ≤ 25
    omega
  have hnat : ∑ g : RemLink4 s L T, decWeight4 hL hT s f g ≤ 150 := by
    calc ∑ g : RemLink4 s L T, decWeight4 hL hT s f g
        ≤ ∑ g : RemLink4 s L T, ∑ k : Fin 6, decWeightSlot hL hT s f k g :=
          Finset.sum_le_sum fun g _ => by unfold decWeight4; split_ifs <;> simp
      _ = ∑ k : Fin 6, ∑ g : RemLink4 s L T, decWeightSlot hL hT s f k g := Finset.sum_comm
      _ ≤ ∑ _k : Fin 6, 25 := Finset.sum_le_sum fun k _ => hslot k
      _ = 150 := by norm_num
  exact_mod_cast hnat

/-- Support radius of `decWeight4`: every nonzero entry satisfies `siteDist4 f.1.1 g.1.1 ≤ 2`! -/
lemma siteDist4_le_two_of_decWeight4_ne_zero {L T : ℕ} (hL : 1 ≤ L) (hT : 1 ≤ T)
    [NeZero (2 * L)] [NeZero (2 * T)] (s : Shift4) (f g : RemLink4 s L T)
    (hne : decWeight4 hL hT s f g ≠ 0) :
    siteDist4 f.1.1 g.1.1 ≤ 2 := by
  have hstep1 : ∀ (x : Site4 (2 * L) (2 * T)) (μ : Fin 4), siteDist4 x (stepSite4 x μ) ≤ 1 :=
    fun x μ => siteDist4_stepSite4_le x μ
  have hback1 : ∀ (x : Site4 (2 * L) (2 * T)) (μ : Fin 4), siteDist4 x (backSite4 x μ) ≤ 1 := fun x μ => by
    have h := hstep1 (backSite4 x μ) μ
    rw [stepSite4_backSite4, siteDist4_comm] at h; exact h
  have hdiag : ∀ (x : Site4 (2 * L) (2 * T)) (μ ν : Fin 4), μ ≠ ν →
      siteDist4 x (stepSite4 (backSite4 x ν) μ) ≤ 1 := fun x μ ν hμν => by
    rcases x with ⟨x0, x1, x2, x3⟩
    fin_cases μ <;> fin_cases ν <;> simp at hμν <;>
      simp [stepSite4, backSite4, siteDist4, torusDist_self, torusDist_finSuccMod_le, torusDist_finPredMod_le]
  unfold decWeight4 at hne
  split_ifs at hne with hgf
  · exact absurd rfl hne
  obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  set info := decSlotInfo hL hT s f k
  set e := info.decLink.1
  -- First: siteDist4 f.1.1 e.1 ≤ 1
  have hfe : siteDist4 f.1.1 e.1 ≤ 1 := by
    dsimp only [info, e, decSlotInfo]
    have hμν : f.1.2 ≠ otherDir4 f.1.2 (slotDir k) := (otherDir4_ne f.1.2 (slotDir k)).symm
    by_cases hf : slotFwd k = true <;> simp only [hf, Bool.false_eq_true, ↓reduceIte]
    · split_ifs
      · exact hstep1 f.1.1 _
      · simp [siteDist4_self]
      · exact hstep1 f.1.1 _
    · split_ifs
      · exact hback1 f.1.1 _
      · exact hback1 f.1.1 _
      · exact hdiag f.1.1 f.1.2 _ hμν
  -- Also: siteDist4 f.1.1 info.other1.1 ≤ 1 and siteDist4 f.1.1 info.other2.1 ≤ 1
  have hfo : siteDist4 f.1.1 info.other1.1 ≤ 1 ∧ siteDist4 f.1.1 info.other2.1 ≤ 1 := by
    dsimp only [info, decSlotInfo]
    have hμν : f.1.2 ≠ otherDir4 f.1.2 (slotDir k) := (otherDir4_ne f.1.2 (slotDir k)).symm
    by_cases hf : slotFwd k = true <;> simp only [hf, Bool.false_eq_true, ↓reduceIte]
    · split_ifs
      · exact ⟨by simp [siteDist4_self], hstep1 _ _⟩
      · exact ⟨hstep1 _ _, hstep1 _ _⟩
      · exact ⟨by simp [siteDist4_self], hstep1 _ _⟩
    · split_ifs
      · exact ⟨hback1 _ _, hdiag _ _ _ hμν⟩
      · exact ⟨hback1 _ _, hdiag _ _ _ hμν⟩
      · exact ⟨hback1 _ _, hback1 _ _⟩
  unfold decWeightSlot at hk
  change ((if g.1 = info.other1 then 5 else 0) + (if g.1 = info.other2 then 5 else 0)) +
    (∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => ν ≠ e.2),
      ((if ν = info.stapleDir ∧ info.isFwdOfDec = true then 0 else
          (if g.1 = (e.1, ν) then 1 else 0) + (if g.1 = (stepSite4 e.1 ν, e.2) then 1 else 0) +
          (if g.1 = (stepSite4 e.1 e.2, ν) then 1 else 0)) +
       (if ν = info.stapleDir ∧ info.isFwdOfDec = false then 0 else
          (if g.1 = (backSite4 e.1 ν, ν) then 1 else 0) + (if g.1 = (backSite4 e.1 ν, e.2) then 1 else 0) +
          (if g.1 = (stepSite4 (backSite4 e.1 ν) e.2, ν) then 1 else 0)))) ≠ 0 at hk
  by_cases h1 : g.1 = info.other1
  · rw [h1]; exact hfo.1.trans (by omega)
  by_cases h2 : g.1 = info.other2
  · rw [h2]; exact hfo.2.trans (by omega)
  simp only [h1, h2, ↓reduceIte, zero_add] at hk
  obtain ⟨ν, hν_mem, hν_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
  have hν : ν ≠ e.2 := (Finset.mem_filter.mp hν_mem).2
  have heg : siteDist4 e.1 g.1.1 ≤ 1 := by
    by_cases ha : g.1 = (e.1, ν)
    · rw [ha]; simp [siteDist4_self]
    by_cases hb : g.1 = (stepSite4 e.1 ν, e.2)
    · rw [hb]; exact hstep1 e.1 ν
    by_cases hc : g.1 = (stepSite4 e.1 e.2, ν)
    · rw [hc]; exact hstep1 e.1 e.2
    by_cases hd : g.1 = (backSite4 e.1 ν, ν)
    · rw [hd]; exact hback1 e.1 ν
    by_cases he' : g.1 = (backSite4 e.1 ν, e.2)
    · rw [he']; exact hback1 e.1 ν
    by_cases hf' : g.1 = (stepSite4 (backSite4 e.1 ν) e.2, ν)
    · rw [hf']; exact hdiag e.1 e.2 ν hν.symm
    exfalso; apply hν_ne; simp only [ha, hb, hc, hd, he', hf', ↓reduceIte, add_zero, ite_self]
  exact (siteDist4_triangle f.1.1 e.1 g.1.1).trans (by omega)

/-- Exact chordal displacement bound of `decSlotRtilde` when `uR` changes ONLY at a single link `g ≠ f`! -/
lemma decSlotRtilde_diff_le_decWeightSlot {L T : ℕ} (hL : 1 ≤ L) (hT : 1 ≤ T)
    [NeZero (2 * L)] [NeZero (2 * T)] (s : Shift4)
    (f g : RemLink4 s L T) (_hgf : g ≠ f) (uR uR' : RemLink4 s L T → SU2)
    (hUV : ∀ l : RemLink4 s L T, l ≠ g → uR l = uR' l) (k : Fin 6) :
    Real.sqrt (qnormSq (decSlotRtilde hL hT s f uR' k - decSlotRtilde hL hT s f uR k)) ≤
      (decWeightSlot hL hT s f k g : ℝ) * su2ChordDist (uR' g) (uR g) := by
  set info := decSlotInfo hL hT s f k
  set e := info.decLink.1
  set U0 := mergeDec4 s (fun _ => 1) uR
  set U0' := mergeDec4 s (fun _ => 1) uR'
  have hlink_diff : ∀ l : Link4 (2 * L) (2 * T),
      su2ChordDist (U0' l) (U0 l) ≤ (if g.1 = l then (1 : ℝ) else 0) * su2ChordDist (uR' g) (uR g) := fun l => by
    by_cases hl : g.1 = l
    · subst hl
      have h1 : U0' g.1 = uR' g := mergeDec4_apply_rem s _ _ g
      have h2 : U0 g.1 = uR g := mergeDec4_apply_rem s _ _ g
      rw [h1, h2]; simp
    · have heq : U0' l = U0 l := by
        dsimp only [U0', U0]
        by_cases hd : isDecimatedLink4 s l = true
        · rw [mergeDec4_apply_dec s _ _ ⟨l, hd⟩, mergeDec4_apply_dec s _ _ ⟨l, hd⟩]
        · rw [mergeDec4_apply_rem s _ _ ⟨l, hd⟩, mergeDec4_apply_rem s _ _ ⟨l, hd⟩]
          exact (hUV ⟨l, hd⟩ (fun h => hl (congrArg Subtype.val h).symm)).symm
      rw [heq]; unfold su2ChordDist su2ChordSq qnormSq qdot; simp [hl]
  have hinv_chord : ∀ p q : SU2, su2ChordDist p⁻¹ q⁻¹ = su2ChordDist p q := fun p q => by
    unfold su2ChordDist su2ChordSq; rw [qnormSq_su2_sub_inv]
  have hmul2_chord : ∀ p q p' q' : SU2,
      su2ChordDist (p' * q') (p * q) ≤ su2ChordDist p' p + su2ChordDist q' q := fun p q p' q' => by
    have h := su2ChordDist_mul3_le 1 p q 1 p' q'
    have h0 : su2ChordDist (1 : SU2) 1 = 0 := by unfold su2ChordDist su2ChordSq qnormSq qdot; simp
    rw [one_mul, one_mul, h0, zero_add] at h
    exact h
  -- Bound `su2ChordDist (a' - a) + su2ChordDist (b' - b)` by `((g.1 = other1) + (g.1 = other2)) * d(uR' g, uR g)`!
  have hab_bd : su2ChordDist (info.aFun U0') (info.aFun U0) + su2ChordDist (info.bFun U0') (info.bFun U0) ≤
      ((if g.1 = info.other1 then (1 : ℝ) else 0) + (if g.1 = info.other2 then 1 else 0)) *
        su2ChordDist (uR' g) (uR g) := by
    have h0 : su2ChordDist (1 : SU2) 1 = 0 := by unfold su2ChordDist su2ChordSq qnormSq qdot; simp
    rw [add_mul]
    dsimp only [info, decSlotInfo]
    by_cases hf : slotFwd k = true <;> simp only [hf, Bool.false_eq_true, ↓reduceIte]
    · by_cases h0' : isDecimatedLink4 s (stepSite4 f.1.1 (otherDir4 f.1.2 (slotDir k)), f.1.2) = true
      · simp only [h0', ↓reduceDIte]; rw [hinv_chord]
        linarith [hlink_diff (f.1.1, otherDir4 f.1.2 (slotDir k)),
          hlink_diff (stepSite4 f.1.1 f.1.2, otherDir4 f.1.2 (slotDir k))]
      · by_cases h1' : isDecimatedLink4 s (f.1.1, otherDir4 f.1.2 (slotDir k)) = true
        · simp only [h0', h1', Bool.false_eq_true, ↓reduceDIte]; rw [h0, zero_add]
          refine (hmul2_chord _ _ _ _).trans ?_
          rw [hinv_chord]
          linarith [hlink_diff (stepSite4 f.1.1 f.1.2, otherDir4 f.1.2 (slotDir k)),
            hlink_diff (stepSite4 f.1.1 (otherDir4 f.1.2 (slotDir k)), f.1.2)]
        · simp only [h0', h1', Bool.false_eq_true, ↓reduceDIte]; rw [h0, zero_add]
          refine (hmul2_chord _ _ _ _).trans ?_
          linarith [hlink_diff (f.1.1, otherDir4 f.1.2 (slotDir k)),
            hlink_diff (stepSite4 f.1.1 (otherDir4 f.1.2 (slotDir k)), f.1.2)]
    · by_cases h0' : isDecimatedLink4 s (backSite4 f.1.1 (otherDir4 f.1.2 (slotDir k)), f.1.2) = true
      · simp only [h0', ↓reduceDIte]; rw [hinv_chord]
        linarith [hlink_diff (backSite4 f.1.1 (otherDir4 f.1.2 (slotDir k)), otherDir4 f.1.2 (slotDir k)),
          hlink_diff (stepSite4 (backSite4 f.1.1 (otherDir4 f.1.2 (slotDir k))) f.1.2, otherDir4 f.1.2 (slotDir k))]
      · by_cases h1' : isDecimatedLink4 s (backSite4 f.1.1 (otherDir4 f.1.2 (slotDir k)), otherDir4 f.1.2 (slotDir k)) = true
        · simp only [h0', h1', Bool.false_eq_true, ↓reduceDIte]; rw [h0, add_zero]
          refine (hmul2_chord _ _ _ _).trans ?_
          linarith [hlink_diff (backSite4 f.1.1 (otherDir4 f.1.2 (slotDir k)), f.1.2),
            hlink_diff (stepSite4 (backSite4 f.1.1 (otherDir4 f.1.2 (slotDir k))) f.1.2, otherDir4 f.1.2 (slotDir k))]
        · simp only [h0', h1', Bool.false_eq_true, ↓reduceDIte]; rw [h0, add_zero]
          refine (hmul2_chord _ _ _ _).trans ?_
          rw [hinv_chord]
          linarith [hlink_diff (backSite4 f.1.1 (otherDir4 f.1.2 (slotDir k)), f.1.2),
            hlink_diff (backSite4 f.1.1 (otherDir4 f.1.2 (slotDir k)), otherDir4 f.1.2 (slotDir k))]
  -- Bound `‖R5' - R5‖` by the 15-slot staple sum!
  set R5 := decSlotR5 hL hT s f uR k
  set R5' := decSlotR5 hL hT s f uR' k
  have hR5_diff : Real.sqrt (qnormSq (R5' - R5)) ≤
      (∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => ν ≠ e.2),
        ((if ν = info.stapleDir ∧ info.isFwdOfDec = true then (0 : ℝ) else
            (if g.1 = (e.1, ν) then 1 else 0) + (if g.1 = (stepSite4 e.1 ν, e.2) then 1 else 0) +
            (if g.1 = (stepSite4 e.1 e.2, ν) then 1 else 0)) +
         (if ν = info.stapleDir ∧ info.isFwdOfDec = false then 0 else
            (if g.1 = (backSite4 e.1 ν, ν) then 1 else 0) + (if g.1 = (backSite4 e.1 ν, e.2) then 1 else 0) +
            (if g.1 = (stepSite4 (backSite4 e.1 ν) e.2, ν) then 1 else 0)))) * su2ChordDist (uR' g) (uR g) := by
    let term : Fin 4 → Fin 4 → ℝ := fun ν j =>
      ((if ν = info.stapleDir ∧ info.isFwdOfDec = true then 0 else (fwdStaple4 U0' e.1 e.2 ν).1 j - (fwdStaple4 U0 e.1 e.2 ν).1 j) +
       (if ν = info.stapleDir ∧ info.isFwdOfDec = false then 0 else (bwdStaple4 U0' e.1 e.2 ν).1 j - (bwdStaple4 U0 e.1 e.2 ν).1 j))
    have hdiff_eq : R5' - R5 = fun j => ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => ν ≠ e.2), term ν j := by
      funext j; simp only [Pi.sub_apply, R5', R5, decSlotR5, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ν _ => ?_
      dsimp only [term]; split_ifs <;> ring
    have hsum_tri : ∀ (T : Finset (Fin 4)),
        Real.sqrt (qnormSq (fun j => ∑ ν ∈ T, term ν j)) ≤ ∑ ν ∈ T, Real.sqrt (qnormSq (term ν)) := by
      intro T; induction T using Finset.cons_induction with
      | empty => simp [qnormSq, qdot]
      | cons a s' ha ih =>
        have hrew : (fun j => ∑ ν ∈ Finset.cons a s' ha, term ν j) = term a + (fun j => ∑ ν ∈ s', term ν j) := by
          funext j; rw [Finset.sum_cons]; rfl
        rw [hrew, Finset.sum_cons]
        exact (qnorm_tri _ _).trans (add_le_add le_rfl ih)
    have hterm_bd : ∀ ν : Fin 4, Real.sqrt (qnormSq (term ν)) ≤
        ((if ν = info.stapleDir ∧ info.isFwdOfDec = true then (0 : ℝ) else
            (if g.1 = (e.1, ν) then 1 else 0) + (if g.1 = (stepSite4 e.1 ν, e.2) then 1 else 0) +
            (if g.1 = (stepSite4 e.1 e.2, ν) then 1 else 0)) +
         (if ν = info.stapleDir ∧ info.isFwdOfDec = false then 0 else
            (if g.1 = (backSite4 e.1 ν, ν) then 1 else 0) + (if g.1 = (backSite4 e.1 ν, e.2) then 1 else 0) +
            (if g.1 = (stepSite4 (backSite4 e.1 ν) e.2, ν) then 1 else 0))) * su2ChordDist (uR' g) (uR g) := fun ν => by
      let v1 : Fin 4 → ℝ := fun j =>
        if ν = info.stapleDir ∧ info.isFwdOfDec = true then 0 else (fwdStaple4 U0' e.1 e.2 ν).1 j - (fwdStaple4 U0 e.1 e.2 ν).1 j
      let v2 : Fin 4 → ℝ := fun j =>
        if ν = info.stapleDir ∧ info.isFwdOfDec = false then 0 else (bwdStaple4 U0' e.1 e.2 ν).1 j - (bwdStaple4 U0 e.1 e.2 ν).1 j
      have htv : term ν = v1 + v2 := rfl
      rw [htv, add_mul]
      refine (qnorm_tri v1 v2).trans (add_le_add ?_ ?_)
      · dsimp only [v1]
        by_cases hc : ν = info.stapleDir ∧ info.isFwdOfDec = true
        · simp [hc, qnormSq, qdot]
        · simp only [hc, ↓reduceIte]
          have h1 := su2ChordDist_mul3_le (U0 (e.1, ν)) (U0 (stepSite4 e.1 ν, e.2)) (U0 (stepSite4 e.1 e.2, ν))⁻¹
            (U0' (e.1, ν)) (U0' (stepSite4 e.1 ν, e.2)) (U0' (stepSite4 e.1 e.2, ν))⁻¹
          rw [hinv_chord] at h1
          refine h1.trans ?_
          rw [add_mul, add_mul]
          linarith [hlink_diff (e.1, ν), hlink_diff (stepSite4 e.1 ν, e.2), hlink_diff (stepSite4 e.1 e.2, ν)]
      · dsimp only [v2]
        by_cases hc : ν = info.stapleDir ∧ info.isFwdOfDec = false
        · simp [hc, qnormSq, qdot]
        · simp only [hc, ↓reduceIte]
          have h1 := su2ChordDist_mul3_le (U0 (backSite4 e.1 ν, ν))⁻¹ (U0 (backSite4 e.1 ν, e.2)) (U0 (stepSite4 (backSite4 e.1 ν) e.2, ν))
            (U0' (backSite4 e.1 ν, ν))⁻¹ (U0' (backSite4 e.1 ν, e.2)) (U0' (stepSite4 (backSite4 e.1 ν) e.2, ν))
          rw [hinv_chord] at h1
          refine h1.trans ?_
          rw [add_mul, add_mul]
          linarith [hlink_diff (backSite4 e.1 ν, ν), hlink_diff (backSite4 e.1 ν, e.2),
            hlink_diff (stepSite4 (backSite4 e.1 ν) e.2, ν)]
    rw [hdiff_eq]
    calc Real.sqrt (qnormSq (fun j => ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => ν ≠ e.2), term ν j))
        ≤ ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => ν ≠ e.2), Real.sqrt (qnormSq (term ν)) := hsum_tri _
      _ ≤ ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => ν ≠ e.2), _ := Finset.sum_le_sum fun ν _ => hterm_bd ν
      _ = _ := (Finset.sum_mul _ _ _).symm
  -- Combine via qnorm_sandwich_diff_le with √(qnormSq R5), √(qnormSq R5') ≤ 5!
  have h5 : Real.sqrt (qnormSq R5) ≤ 5 := by
    rw [Real.sqrt_le_iff]; exact ⟨by norm_num, by linarith [qnormSq_decSlotR5_le_25 hL hT s f uR k]⟩
  have h5' : Real.sqrt (qnormSq R5') ≤ 5 := by
    rw [Real.sqrt_le_iff]; exact ⟨by norm_num, by linarith [qnormSq_decSlotR5_le_25 hL hT s f uR' k]⟩
  have hsand : Real.sqrt (qnormSq (decSlotRtilde hL hT s f uR' k - decSlotRtilde hL hT s f uR k)) ≤
      5 * (su2ChordDist (info.aFun U0') (info.aFun U0) + su2ChordDist (info.bFun U0') (info.bFun U0)) +
      Real.sqrt (qnormSq (R5' - R5)) := by
    dsimp only [decSlotRtilde]
    cases hi : info.invU <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · have h1 := qnorm_sandwich_diff_le (info.aFun U0)⁻¹ (info.bFun U0)⁻¹ (info.aFun U0')⁻¹ (info.bFun U0')⁻¹ R5 R5'
      rw [hinv_chord, hinv_chord] at h1
      have ha_nn : 0 ≤ su2ChordDist (info.aFun U0') (info.aFun U0) := Real.sqrt_nonneg _
      have hb_nn : 0 ≤ su2ChordDist (info.bFun U0') (info.bFun U0) := Real.sqrt_nonneg _
      nlinarith
    · have h1 := qnorm_sandwich_diff_le (info.bFun U0) (info.aFun U0) (info.bFun U0') (info.aFun U0') (SU2.qconj R5) (SU2.qconj R5')
      rw [← qconj_sub, qnormSq_qconj, qnormSq_qconj, qnormSq_qconj] at h1
      have ha_nn : 0 ≤ su2ChordDist (info.aFun U0') (info.aFun U0) := Real.sqrt_nonneg _
      have hb_nn : 0 ≤ su2ChordDist (info.bFun U0') (info.bFun U0) := Real.sqrt_nonneg _
      nlinarith
  have hcast : (decWeightSlot hL hT s f k g : ℝ) =
      5 * ((if g.1 = info.other1 then (1 : ℝ) else 0) + (if g.1 = info.other2 then 1 else 0)) +
      ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => ν ≠ e.2),
        ((if ν = info.stapleDir ∧ info.isFwdOfDec = true then (0 : ℝ) else
            (if g.1 = (e.1, ν) then 1 else 0) + (if g.1 = (stepSite4 e.1 ν, e.2) then 1 else 0) +
            (if g.1 = (stepSite4 e.1 e.2, ν) then 1 else 0)) +
         (if ν = info.stapleDir ∧ info.isFwdOfDec = false then 0 else
            (if g.1 = (backSite4 e.1 ν, ν) then 1 else 0) + (if g.1 = (backSite4 e.1 ν, e.2) then 1 else 0) +
            (if g.1 = (stepSite4 (backSite4 e.1 ν) e.2, ν) then 1 else 0))) := by
    unfold decWeightSlot
    push_cast
    congr 1
    split_ifs <;> norm_num
  rw [hcast, add_mul]
  linarith [hsand, hab_bd, hR5_diff]

/-- Exact 4D decimated Dobrushin matrix on `RemLink4 s L T`:
`C_dec(β, f, g) := (β² / 12) * exp((75/16) β⁴) * decWeight4 s f g`, with row sum `≤ alphaDec β`! -/
def wilson4DDecimatedMatrix {L T : ℕ} (hL : 1 ≤ L) (hT : 1 ≤ T)
    [NeZero (2 * L)] [NeZero (2 * T)] (s : Shift4) (β : ℝ)
    (f g : RemLink4 s L T) : ℝ :=
  ((β ^ 2 / 12) * Real.exp ((75 / 16 : ℝ) * β ^ 4)) * (decWeight4 hL hT s f g : ℝ)

/-- Chordal link-Lipschitz predicate on `RemLink4 s L T → SU2`. -/
def IsChordalRemLip {L T : ℕ} (s : Shift4)
    (F : (RemLink4 s L T → SU2) → ℝ) (v : RemLink4 s L T → ℝ) : Prop :=
  (∀ e : RemLink4 s L T, 0 ≤ v e) ∧
  ∀ (U V : RemLink4 s L T → SU2) (e : RemLink4 s L T),
    (∀ l, l ≠ e → U l = V l) → |F U - F V| ≤ v e * su2ChordDist (U e) (V e)

private lemma isChordalRemLip_singleLinkCond_decimated {L T : ℕ} (hL : 2 ≤ L) (hT : 2 ≤ T)
    [NeZero (2 * L)] [NeZero (2 * T)] (s : Shift4) {β : ℝ} (hβ : 0 < β)
    {F : (RemLink4 s L T → SU2) → ℝ} (hF_cont : Continuous F)
    {v : RemLink4 s L T → ℝ} (hF_lip : IsChordalRemLip s F v) (f : RemLink4 s L T) :
    IsChordalRemLip s (singleLinkCond (decimatedAction4 s β) f F)
      (dobrushinUpdate (wilson4DDecimatedMatrix (by omega) (by omega) s β) f v) := by
  have hL1 : 1 ≤ L := by omega
  have hT1 : 1 ≤ T := by omega
  refine ⟨fun g => ?_, fun U V g hUV => ?_⟩
  · unfold dobrushinUpdate wilson4DDecimatedMatrix
    split_ifs
    · exact le_rfl
    · exact add_nonneg (hF_lip.1 g) (mul_nonneg (by positivity) (hF_lip.1 f))
  · unfold dobrushinUpdate
    by_cases hgf : g = f
    · simp only [hgf, ↓reduceIte, zero_mul]
      have hupd : ∀ u : SU2, Function.update U f u = Function.update V f u := fun u => by
        funext x; by_cases hx : x = f
        · subst hx; simp
        · simp [Function.update, hx, hUV x (hgf ▸ hx)]
      unfold singleLinkCond singleLinkZ; simp_rw [hupd]; simp
    · simp only [hgf, ↓reduceIte]
      rw [singleLinkCond_decimatedAction4_eq hL hT s β f F U,
          singleLinkCond_decimatedAction4_eq hL hT s β f F V]
      set RU : Fin 6 → Fin 4 → ℝ := decSlotRtilde hL1 hT1 s f U
      set RV : Fin 6 → Fin 4 → ℝ := decSlotRtilde hL1 hT1 s f V
      set ΦU : SU2 → ℝ := fun u => ∑ k : Fin 6, Real.log (su2Z (fun j => β * (u.1 j + RU k j)))
      set fU : SU2 → ℝ := fun u => F (Function.update U f u)
      set fV : SU2 → ℝ := fun u => F (Function.update V f u)
      have hfU_cont : Continuous fU := hF_cont.comp (continuous_pi fun x => by
        by_cases hx : x = f
        · subst hx; convert continuous_id using 1; ext u; simp
        · simpa [Function.update, hx] using continuous_const)
      have hfV_cont : Continuous fV := hF_cont.comp (continuous_pi fun x => by
        by_cases hx : x = f
        · subst hx; convert continuous_id using 1; ext u; simp
        · simpa [Function.update, hx] using continuous_const)
      have hΦU_cont : Continuous ΦU := continuous_finset_sum' _ fun k _ =>
        (continuous_su2Z_of_continuous fun j => continuous_const.mul ((continuous_su2_coord j).add continuous_const)).log
          fun u => (su2Z_pos_local _).ne'
      have hZpos : 0 < su2TiltedZ ΦU := su2TiltedZ_pos hΦU_cont
      have hterm1 : |su2TiltedExpect ΦU fU - su2TiltedExpect ΦU fV| ≤ v g * su2ChordDist (U g) (V g) := by
        unfold su2TiltedExpect
        have hiU : Integrable (fun u : SU2 => fU u * Real.exp (ΦU u)) su2Haar :=
          (hfU_cont.mul hΦU_cont.rexp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hiV : Integrable (fun u : SU2 => fV u * Real.exp (ΦU u)) su2Haar :=
          (hfV_cont.mul hΦU_cont.rexp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        rw [← sub_div, abs_div, abs_of_pos hZpos, div_le_iff₀ hZpos, ← integral_sub hiU hiV,
          show (fun u : SU2 => fU u * Real.exp (ΦU u) - fV u * Real.exp (ΦU u)) =
            fun u => (fU u - fV u) * Real.exp (ΦU u) by funext u; ring]
        calc |∫ u : SU2, (fU u - fV u) * Real.exp (ΦU u) ∂su2Haar|
            ≤ ∫ u : SU2, |(fU u - fV u) * Real.exp (ΦU u)| ∂su2Haar := abs_integral_le_integral_abs
          _ ≤ ∫ u : SU2, (v g * su2ChordDist (U g) (V g)) * Real.exp (ΦU u) ∂su2Haar :=
              integral_mono
                (((hfU_cont.sub hfV_cont).mul hΦU_cont.rexp).abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
                ((continuous_const.mul hΦU_cont.rexp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
                fun u => by
                  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
                  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
                  have := hF_lip.2 (Function.update U f u) (Function.update V f u) g fun x hx => by
                    by_cases hxf : x = f
                    · subst hxf; simp
                    · simp [Function.update, hxf, hUV x hx]
                  simpa [Function.update, hgf] using this
          _ = v g * su2ChordDist (U g) (V g) * su2TiltedZ ΦU := by unfold su2TiltedZ; rw [integral_const_mul]
      have hfV_lip : ∀ u w : SU2, |fV u - fV w| ≤ v f * su2ChordDist u w := fun u w => by
        have := hF_lip.2 (Function.update V f u) (Function.update V f w) f fun x hx => by simp [Function.update, hx]
        simpa [Function.update] using this
      have hw1 := decimated_singleLink_chordal_w1_bound_scaled hβ RV RU
        (fun k => qnormSq_decSlotRtilde_le_25 hL1 hT1 s f V k)
        (fun k => qnormSq_decSlotRtilde_le_25 hL1 hT1 s f U k) (hF_lip.1 f) hfV_lip
      have hR_sum : ∑ k : Fin 6, Real.sqrt (qnormSq (RU k - RV k)) ≤
          (decWeight4 hL1 hT1 s f g : ℝ) * su2ChordDist (U g) (V g) := by
        have hUV_symm : ∀ l : RemLink4 s L T, l ≠ g → V l = U l := fun l hl => (hUV l hl).symm
        calc ∑ k : Fin 6, Real.sqrt (qnormSq (RU k - RV k))
            ≤ ∑ k : Fin 6, (decWeightSlot hL1 hT1 s f k g : ℝ) * su2ChordDist (U g) (V g) :=
              Finset.sum_le_sum fun k _ => decSlotRtilde_diff_le_decWeightSlot hL1 hT1 s f g hgf V U hUV_symm k
          _ = (∑ k : Fin 6, (decWeightSlot hL1 hT1 s f k g : ℝ)) * su2ChordDist (U g) (V g) :=
              (Finset.sum_mul _ _ _).symm
          _ = (decWeight4 hL1 hT1 s f g : ℝ) * su2ChordDist (U g) (V g) := by
              unfold decWeight4; simp [hgf]
      have hterm2 : |su2TiltedExpect ΦU fV -
          su2TiltedExpect (fun u => ∑ k : Fin 6, Real.log (su2Z (fun j => β * (u.1 j + RV k j)))) fV| ≤
          wilson4DDecimatedMatrix hL1 hT1 s β f g * v f * su2ChordDist (U g) (V g) := by
        calc _ ≤ (β ^ 2 / 12) * Real.exp ((75 / 16 : ℝ) * β ^ 4) * v f * ∑ k : Fin 6, Real.sqrt (qnormSq (RU k - RV k)) := hw1
          _ ≤ (β ^ 2 / 12) * Real.exp ((75 / 16 : ℝ) * β ^ 4) * v f * ((decWeight4 hL1 hT1 s f g : ℝ) * su2ChordDist (U g) (V g)) :=
              mul_le_mul_of_nonneg_left hR_sum (mul_nonneg (by positivity) (hF_lip.1 f))
          _ = wilson4DDecimatedMatrix hL1 hT1 s β f g * v f * su2ChordDist (U g) (V g) := by
              unfold wilson4DDecimatedMatrix; ring
      calc |su2TiltedExpect ΦU fU -
            su2TiltedExpect (fun u => ∑ k : Fin 6, Real.log (su2Z (fun j => β * (u.1 j + RV k j)))) fV|
          = |(su2TiltedExpect ΦU fU - su2TiltedExpect ΦU fV) +
              (su2TiltedExpect ΦU fV -
                su2TiltedExpect (fun u => ∑ k : Fin 6, Real.log (su2Z (fun j => β * (u.1 j + RV k j)))) fV)| := by ring_nf
        _ ≤ |su2TiltedExpect ΦU fU - su2TiltedExpect ΦU fV| +
            |su2TiltedExpect ΦU fV -
              su2TiltedExpect (fun u => ∑ k : Fin 6, Real.log (su2Z (fun j => β * (u.1 j + RV k j)))) fV| := abs_add_le _ _
        _ ≤ (v g + wilson4DDecimatedMatrix hL1 hT1 s β f g * v f) * su2ChordDist (U g) (V g) := by linarith

private lemma continuous_singleLinkCond_rem {E : Type*} [Fintype E] [DecidableEq E]
    {S F : (E → SU2) → ℝ} (hS : Continuous S) (hF : Continuous F) (e : E) :
    Continuous (singleLinkCond S e F) := by
  have hupd : Continuous (fun p : (E → SU2) × SU2 => Function.update p.1 e p.2) :=
    continuous_pi fun x => by
      by_cases hx : x = e
      · subst hx; simpa using continuous_snd
      · convert (continuous_apply x).comp continuous_fst using 1; ext p; simp [Function.update, hx]
  have hS_upd : Continuous (fun p : (E → SU2) × SU2 => Real.exp (S (Function.update p.1 e p.2))) := (hS.comp hupd).rexp
  have hF_upd : Continuous (fun p : (E → SU2) × SU2 => F (Function.update p.1 e p.2) * Real.exp (S (Function.update p.1 e p.2))) :=
    (hF.comp hupd).mul hS_upd
  have hnum_cont : Continuous (fun U : E → SU2 =>
      ∫ u : SU2, F (Function.update U e u) * Real.exp (S (Function.update U e u)) ∂su2Haar) := by
    obtain ⟨p0, _, hp0⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hF_upd.norm.continuousOn
    exact continuous_of_dominated
      (fun U => (hF_upd.comp ((continuous_const (y := U)).prodMk continuous_id)).aestronglyMeasurable)
      (fun U => Eventually.of_forall fun u => hp0 (Set.mem_univ (U, u)))
      (integrable_const _)
      (Eventually.of_forall fun u => hF_upd.comp (continuous_id.prodMk (continuous_const (y := u))))
  have hden_cont : Continuous (singleLinkZ S e) := by
    unfold singleLinkZ
    obtain ⟨p0, _, hp0⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hS_upd.norm.continuousOn
    exact continuous_of_dominated
      (fun U => (hS_upd.comp ((continuous_const (y := U)).prodMk continuous_id)).aestronglyMeasurable)
      (fun U => Eventually.of_forall fun u => hp0 (Set.mem_univ (U, u)))
      (integrable_const _)
      (Eventually.of_forall fun u => hS_upd.comp (continuous_id.prodMk (continuous_const (y := u))))
  have hS_bd : ∃ B : ℝ, ∀ U, |S U| ≤ B := by
    obtain ⟨U0, _, hU0⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hS.abs.continuousOn
    exact ⟨|S U0|, fun U => hU0 (Set.mem_univ U)⟩
  unfold singleLinkCond
  exact (hden_cont.inv₀ fun U => (singleLinkZ_pos hS.measurable hS_bd e U).ne').mul hnum_cont

/-- **UNCONDITIONAL BREAKTHROUGH PAST `β = 2 / 9` ON LITERAL FULL 4D `SU(2)` (`0 < β ≤ 139 / 500 = 0.278`):**
For ALL `L, T ≥ 2`, ALL `β > 0` with `alphaDec β = (25/2) β² exp((75/16) β⁴) < 1`
(in particular ALL `0 < β ≤ 139 / 500 = 0.278` and ALL `0 < β ≤ 11 / 40 = 0.275`, strictly past the
single-link obstruction ceiling `2 / 9 ≈ 0.22222` and `20.0×` wider than `1 / 72`!), ANY shift `s`,
ANY chordal link-Lipschitz continuous `F` depending on `A ⊆ RemLink4 s L T`, and ANY continuous `G`
depending on `B ⊆ RemLink4 s L T` with oscillation `≤ oscG`:
```
  |wilsonCov4 (2 * L) (2 * T) β F_lift G_lift|
    ≤ 2 * (∑ e ∈ A, v e) * oscG *
      Real.exp (-((-Real.log (alphaDec β)) / 2) * (linkFinsetDist4 (A.image Subtype.val) (B.image Subtype.val) _ _ : ℝ)).
``` -/
theorem wilson4D_decimated_strong_coupling_decay (L T : ℕ) [NeZero (2 * L)] [NeZero (2 * T)]
    (hL : 2 ≤ L) (hT : 2 ≤ T) (s : Shift4)
    {β : ℝ} (hβ_pos : 0 < β) (hα_lt : alphaDec β < 1)
    (A B : Finset (RemLink4 s L T)) (hA : A.Nonempty) (hB : B.Nonempty)
    {F G : (RemLink4 s L T → SU2) → ℝ}
    (hF_cont : Continuous F)
    {v : RemLink4 s L T → ℝ} (hF_lip : IsChordalRemLip s F v) (hv_supp : ∀ e, e ∉ A → v e = 0)
    (hG_cont : Continuous G)
    (hG_dep : ∀ U V, (∀ e ∈ B, U e = V e) → G U = G V)
    {oscG : ℝ} (hoscG : ∀ U V, |G U - G V| ≤ oscG) :
    |wilsonCov4 (2 * L) (2 * T) β
        (fun U => F (fun e : RemLink4 s L T => U e.1))
        (fun U => G (fun e : RemLink4 s L T => U e.1))| ≤
      2 * (∑ e ∈ A, v e) * oscG *
        Real.exp (-((-Real.log (alphaDec β)) / 2) *
          (linkFinsetDist4 (A.image Subtype.val) (B.image Subtype.val)
            (hA.image Subtype.val) (hB.image Subtype.val) : ℝ)) := by
  have hL1 : 1 ≤ L := by omega
  have hT1 : 1 ≤ T := by omega
  rw [wilsonCov4_exact_decimation hL1 hT1 s β hF_cont hG_cont]
  set S : (RemLink4 s L T → SU2) → ℝ := decimatedAction4 s β
  have hS_cont : Continuous S := continuous_decimatedAction4 s β
  have hS_meas : Measurable S := hS_cont.measurable
  have hS_bd : ∃ B0 : ℝ, ∀ U, |S U| ≤ B0 := by
    obtain ⟨U0, _, hU0⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hS_cont.abs.continuousOn
    exact ⟨|S U0|, fun U => hU0 (Set.mem_univ U)⟩
  obtain ⟨MF, hMF⟩ : ∃ MF : ℝ, ∀ U, |F U| ≤ MF := by
    obtain ⟨U0, _, hU0⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hF_cont.abs.continuousOn
    exact ⟨|F U0|, fun U => hU0 (Set.mem_univ U)⟩
  have hG_bd : ∃ MG : ℝ, ∀ U, |G U| ≤ MG := by
    obtain ⟨U0, _, hU0⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hG_cont.abs.continuousOn
    exact ⟨|G U0|, fun U => hU0 (Set.mem_univ U)⟩
  let C : RemLink4 s L T → RemLink4 s L T → ℝ := wilson4DDecimatedMatrix hL1 hT1 s β
  let α : ℝ := alphaDec β
  have hα_pos : 0 < α := by unfold α alphaDec; positivity
  have hC_nn : ∀ e e', 0 ≤ C e e' := fun e e' => by unfold C wilson4DDecimatedMatrix; positivity
  have hC_diag : ∀ e, C e e = 0 := fun e => by unfold C wilson4DDecimatedMatrix decWeight4; simp
  have hC_sum : ∀ e, ∑ e' : RemLink4 s L T, C e e' ≤ α := fun e => by
    unfold C wilson4DDecimatedMatrix
    rw [← Finset.mul_sum]
    have h150 := sum_decWeight4_le_150 hL1 hT1 s e
    have hmul := mul_le_mul_of_nonneg_left h150 (by positivity : 0 ≤ (β ^ 2 / 12) * Real.exp ((75 / 16 : ℝ) * β ^ 4))
    have heq : (β ^ 2 / 12) * Real.exp ((75 / 16 : ℝ) * β ^ 4) * 150 = α := by unfold α alphaDec; ring
    linarith
  let A' : Finset (Link4 (2 * L) (2 * T)) := A.image Subtype.val
  let B' : Finset (Link4 (2 * L) (2 * T)) := B.image Subtype.val
  have hA' : A'.Nonempty := hA.image Subtype.val
  have hB' : B'.Nonempty := hB.image Subtype.val
  let d : RemLink4 s L T → ℝ := fun e => (linkSetDist4 A' hA' e.1 : ℝ) / 2
  have hd_lip : ∀ e e', C e e' ≠ 0 → d e' ≤ d e + 1 := fun e e' hne => by
    have hm_ne : decWeight4 hL1 hT1 s e e' ≠ 0 := by
      intro h0; apply hne; unfold C wilson4DDecimatedMatrix; simp [h0]
    have h2 : siteDist4 e.1.1 e'.1.1 ≤ 2 := siteDist4_le_two_of_decWeight4_ne_zero hL1 hT1 s e e' hm_ne
    have hnat : linkSetDist4 A' hA' e'.1 ≤ linkSetDist4 A' hA' e.1 + 2 := by
      obtain ⟨a, ha, heq⟩ := Finset.exists_mem_eq_inf' hA' (fun a => linkDist4 a e.1)
      have hle : linkSetDist4 A' hA' e'.1 ≤ linkDist4 a e'.1 := Finset.inf'_le (fun a => linkDist4 a e'.1) ha
      have htri : linkDist4 a e'.1 ≤ linkDist4 a e.1 + siteDist4 e.1.1 e'.1.1 := siteDist4_triangle a.1 e.1.1 e'.1.1
      change linkSetDist4 A' hA' e'.1 ≤ _
      have heq' : linkSetDist4 A' hA' e.1 = linkDist4 a e.1 := heq
      omega
    have hreal : (linkSetDist4 A' hA' e'.1 : ℝ) ≤ (linkSetDist4 A' hA' e.1 : ℝ) + 2 := by exact_mod_cast hnat
    dsimp only [d]; linarith
  let lam : ℝ := -Real.log α
  have hlam_pos : 0 < lam := neg_pos.mpr (Real.log_neg hα_pos hα_lt)
  let rest : Finset (RemLink4 s L T) := Finset.univ \ B
  let q : ℝ := 1 - (1 - α) / (max rest.card 1 : ℝ)
  have hq_nn : 0 ≤ q := by
    dsimp only [q]
    have h1 : (1 : ℝ) ≤ (max rest.card 1 : ℝ) := by exact_mod_cast le_max_right rest.card 1
    linarith [div_le_self (by linarith : 0 ≤ 1 - α) h1]
  have hq_lt : q < 1 := by
    dsimp only [q]
    have hpos : 0 < (max rest.card 1 : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right rest.card 1)
    linarith [div_pos (by linarith : 0 < 1 - α) hpos]
  have hsweep : ∀ n : ℕ, ∃ (Fn : (RemLink4 s L T → SU2) → ℝ) (vn : RemLink4 s L T → ℝ),
      Continuous Fn ∧ (∀ U, |Fn U| ≤ MF) ∧ IsChordalRemLip s Fn vn ∧
      (∑ e : RemLink4 s L T, Real.exp (lam * d e) * vn e ≤ ∑ e : RemLink4 s L T, Real.exp (lam * d e) * v e) ∧
      (∑ e ∈ rest, vn e ≤ q ^ n * ∑ e ∈ rest, v e) ∧ gibbsCov S F G = gibbsCov S Fn G := by
    intro n; induction n with
    | zero => exact ⟨F, v, hF_cont, hMF, hF_lip, le_rfl, by simp, rfl⟩
    | succ n ih =>
      rcases ih with ⟨Fn, vn, hFn_cont, hFn_bd, hFn_lip, hlyap, hrem, hcov⟩
      by_cases hne : rest.Nonempty
      · obtain ⟨eStar, heStar_mem, heStar_max⟩ := Finset.exists_max_image rest vn hne
        have heStar_notB : eStar ∉ B := (Finset.mem_sdiff.mp heStar_mem).2
        let Fn1 := singleLinkCond S eStar Fn
        let vn1 := dobrushinUpdate C eStar vn
        refine ⟨Fn1, vn1, continuous_singleLinkCond_rem hS_cont hFn_cont eStar,
          fun U => abs_singleLinkCond_le hS_meas hS_bd hFn_cont.measurable hFn_bd eStar U,
          isChordalRemLip_singleLinkCond_decimated hL hT s hβ_pos hFn_cont hFn_lip eStar,
          (dobrushin_lyapunov_le hα_pos hα_lt (hFn_lip.1 eStar) (hC_nn eStar) (hC_diag eStar)
            (hC_sum eStar) (hd_lip eStar)).trans hlyap, ?_, ?_⟩
        · have hstep_sum : ∑ e' ∈ rest, vn1 e' ≤ (∑ e' ∈ rest, vn e') - (1 - α) * vn eStar := by
            have hsub : ∑ e' ∈ rest, vn1 e' - ∑ e' ∈ rest, vn e' =
                vn eStar * (∑ e' ∈ rest, C eStar e') - vn eStar := by
              rw [← Finset.sum_sub_distrib]
              have hterm : ∀ e' ∈ rest, vn1 e' - vn e' =
                  (if e' = eStar then -vn eStar else C eStar e' * vn eStar) := fun e' _ => by
                by_cases h : e' = eStar <;> simp [vn1, dobrushinUpdate, h]
              rw [Finset.sum_congr rfl hterm, ← Finset.add_sum_erase _ _ heStar_mem]
              simp only [↓reduceIte]
              have hC_rest : ∑ e' ∈ rest.erase eStar, (if e' = eStar then -vn eStar else C eStar e' * vn eStar) =
                  vn eStar * ∑ e' ∈ rest, C eStar e' := by
                have h1 : ∑ e' ∈ rest.erase eStar, (if e' = eStar then -vn eStar else C eStar e' * vn eStar) =
                    ∑ e' ∈ rest.erase eStar, C eStar e' * vn eStar :=
                  Finset.sum_congr rfl fun e' he' => by simp [(Finset.mem_erase.mp he').1]
                rw [h1, Finset.mul_sum, ← Finset.add_sum_erase _ _ heStar_mem, hC_diag eStar, mul_zero, zero_add]
                exact Finset.sum_congr rfl fun e' _ => by ring
              rw [hC_rest]; ring
            have hle_sum : ∑ e' ∈ rest, C eStar e' ≤ α :=
              (Finset.sum_le_univ_sum_of_nonneg (hC_nn eStar)).trans (hC_sum eStar)
            linarith [mul_le_mul_of_nonneg_left hle_sum (hFn_lip.1 eStar)]
          have hcard_pos : (0 : ℝ) < (max rest.card 1 : ℝ) := by
            exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right rest.card 1)
          have havg : ∑ e' ∈ rest, vn e' ≤ (max rest.card 1 : ℝ) * vn eStar := by
            calc ∑ e' ∈ rest, vn e' ≤ ∑ _e' ∈ rest, vn eStar := Finset.sum_le_sum heStar_max
              _ = (rest.card : ℝ) * vn eStar := by rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (max rest.card 1 : ℝ) * vn eStar :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left rest.card 1) (hFn_lip.1 eStar)
          have hge_vn : (∑ e' ∈ rest, vn e') / (max rest.card 1 : ℝ) ≤ vn eStar :=
            (div_le_iff₀ hcard_pos).mpr (by linarith)
          have hq_step : ∑ e' ∈ rest, vn1 e' ≤ q * ∑ e' ∈ rest, vn e' := by
            have := mul_le_mul_of_nonneg_left hge_vn (by linarith : 0 ≤ 1 - α)
            dsimp only [q]
            have hrew : (1 - (1 - α) / (max rest.card 1 : ℝ)) * ∑ e' ∈ rest, vn e' =
                (∑ e' ∈ rest, vn e') - (1 - α) * ((∑ e' ∈ rest, vn e') / (max rest.card 1 : ℝ)) := by ring
            linarith
          calc ∑ e' ∈ rest, vn1 e' ≤ q * ∑ e' ∈ rest, vn e' := hq_step
            _ ≤ q * (q ^ n * ∑ e' ∈ rest, v e') := mul_le_mul_of_nonneg_left hrem hq_nn
            _ = q ^ (n + 1) * ∑ e' ∈ rest, v e' := by rw [pow_succ']; ring
        · rw [hcov]; symm
          exact gibbsCov_singleLinkCond hS_meas hS_bd hFn_cont.measurable ⟨MF, hFn_bd⟩
            hG_cont.measurable hG_bd eStar fun U u => hG_dep _ _ fun e he => by
              have hne' : e ≠ eStar := fun h => heStar_notB (h ▸ he)
              simp [Function.update, hne']
      · have hempty : rest = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        exact ⟨Fn, vn, hFn_cont, hFn_bd, hFn_lip, hlyap, by simp [hempty], hcov⟩
  let D : ℝ := (linkFinsetDist4 A' B' hA' hB' : ℝ) / 2
  have hD : ∀ e ∈ B, D ≤ d e := fun e he => by
    dsimp only [D, d]
    have hnat : linkFinsetDist4 A' B' hA' hB' ≤ linkSetDist4 A' hA' e.1 :=
      Finset.inf'_le (fun b => linkSetDist4 A' hA' b) (Finset.mem_image.mpr ⟨e, he, rfl⟩)
    have hreal : (linkFinsetDist4 A' B' hA' hB' : ℝ) ≤ (linkSetDist4 A' hA' e.1 : ℝ) := by exact_mod_cast hnat
    linarith
  have hstep_n : ∀ n : ℕ, |gibbsCov S F G| ≤
      2 * ((∑ e : RemLink4 s L T, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) +
        q ^ n * ∑ e ∈ rest, v e) * oscG := by
    intro n
    obtain ⟨Fn, vn, hFn_cont, hFn_bd, hFn_lip, hlyap, hrem, hcov⟩ := hsweep n
    let U0 : RemLink4 s L T → SU2 := fun _ => 1
    rw [hcov, gibbsCov_eq_expect_centered hS_meas hS_bd hFn_cont.measurable ⟨MF, hFn_bd⟩
      hG_cont.measurable hG_bd (Fn U0)]
    have hB_le : ∑ e ∈ B, vn e ≤ (∑ e : RemLink4 s L T, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) := by
      have hmul : Real.exp (lam * D) * ∑ e ∈ B, vn e ≤ ∑ e : RemLink4 s L T, Real.exp (lam * d e) * v e := by
        rw [Finset.mul_sum]
        calc ∑ e ∈ B, Real.exp (lam * D) * vn e
            ≤ ∑ e ∈ B, Real.exp (lam * d e) * vn e := Finset.sum_le_sum fun e he =>
              mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hD e he) hlam_pos.le))
                (hFn_lip.1 e)
          _ ≤ ∑ e : RemLink4 s L T, Real.exp (lam * d e) * vn e :=
              Finset.sum_le_univ_sum_of_nonneg fun e => mul_nonneg (Real.exp_pos _).le (hFn_lip.1 e)
          _ ≤ ∑ e : RemLink4 s L T, Real.exp (lam * d e) * v e := hlyap
      calc ∑ e ∈ B, vn e = Real.exp (-lam * D) * (Real.exp (lam * D) * ∑ e ∈ B, vn e) := by
            rw [← mul_assoc, ← Real.exp_add, show -lam * D + lam * D = 0 by ring, Real.exp_zero, one_mul]
        _ ≤ Real.exp (-lam * D) * ∑ e : RemLink4 s L T, Real.exp (lam * d e) * v e :=
            mul_le_mul_of_nonneg_left hmul (Real.exp_pos _).le
        _ = (∑ e : RemLink4 s L T, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) := mul_comm _ _
    have hsum_split : ∑ e : RemLink4 s L T, vn e = (∑ e ∈ B, vn e) + ∑ e ∈ rest, vn e := by
      dsimp only [rest]
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ B)]
    have habs_le : ∀ U : RemLink4 s L T → SU2, |Fn U - Fn U0| ≤ 2 * ∑ e : RemLink4 s L T, vn e := fun U => by
      have hlip : IsLinkLip Fn (fun e => 2 * vn e) := ⟨fun e => mul_nonneg (by norm_num) (hFn_lip.1 e),
        fun U' V' e hUV => (hFn_lip.2 U' V' e hUV).trans (by
          have h2 : su2ChordDist (U' e) (V' e) ≤ 2 := by
            unfold su2ChordDist su2ChordSq; rw [Real.sqrt_le_iff]; refine ⟨by norm_num, ?_⟩
            have hcs := qdot_sq_le (U' e).1 (V' e).1; rw [qnormSq_su2, qnormSq_su2, mul_one] at hcs
            have hge : -1 ≤ qdot (U' e).1 (V' e).1 := by nlinarith
            have hexp : qnormSq ((U' e).1 - (V' e).1) = qnormSq (U' e).1 + qnormSq (V' e).1 - 2 * qdot (U' e).1 (V' e).1 := by
              unfold qnormSq qdot; simp only [Pi.sub_apply]; ring
            rw [hexp, qnormSq_su2, qnormSq_su2]; linarith
          nlinarith [hFn_lip.1 e])⟩
      calc |Fn U - Fn U0| ≤ ∑ e : RemLink4 s L T, 2 * vn e := hlip.abs_sub_le U U0
        _ = 2 * ∑ e : RemLink4 s L T, vn e := (Finset.mul_sum _ _ _).symm
    exact abs_gibbsExpect_le hS_meas hS_bd
      ((hFn_cont.measurable.sub measurable_const).mul (hG_cont.measurable.sub measurable_const)) fun U => by
        dsimp only [Pi.mul_apply, Pi.sub_apply]; rw [abs_mul]
        refine mul_le_mul ?_ (gibbsExpect_sub_le_of_osc hS_meas hS_bd hG_cont.measurable hG_bd hoscG U)
          (abs_nonneg _) ?_
        · calc |Fn U - Fn U0| ≤ 2 * ∑ e : RemLink4 s L T, vn e := habs_le U
            _ = 2 * ((∑ e ∈ B, vn e) + ∑ e ∈ rest, vn e) := by rw [hsum_split]
            _ ≤ 2 * ((∑ e : RemLink4 s L T, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) +
                q ^ n * ∑ e ∈ rest, v e) := mul_le_mul_of_nonneg_left (add_le_add hB_le hrem) (by norm_num)
        · exact mul_nonneg (by norm_num) (add_nonneg
            (mul_nonneg (Finset.sum_nonneg fun e _ => mul_nonneg (Real.exp_pos _).le (hF_lip.1 e)) (Real.exp_pos _).le)
            (mul_nonneg (pow_nonneg hq_nn n) (Finset.sum_nonneg fun e _ => hF_lip.1 e)))
  have hlim : Tendsto
      (fun n : ℕ => 2 * ((∑ e : RemLink4 s L T, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) +
        q ^ n * ∑ e ∈ rest, v e) * oscG)
      atTop (nhds (2 * ((∑ e : RemLink4 s L T, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) +
        0 * ∑ e ∈ rest, v e) * oscG)) :=
    ((((tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt).mul_const _).const_add _).const_mul 2).mul_const _
  have hle := ge_of_tendsto' hlim hstep_n
  simp only [zero_mul, add_zero] at hle
  have hsumA : ∑ e : RemLink4 s L T, Real.exp (lam * d e) * v e = ∑ e ∈ A, v e := by
    rw [← Finset.sum_subset (Finset.subset_univ A)]
    · refine Finset.sum_congr rfl fun e he => by
        dsimp only [d]
        rw [linkSetDist4_eq_zero_of_mem hA' (Finset.mem_image.mpr ⟨e, he, rfl⟩), Nat.cast_zero, zero_div, mul_zero,
          Real.exp_zero, one_mul]
    · intro e _ he; rw [hv_supp e he, mul_zero]
  rw [hsumA] at hle
  have hexp_eq : -lam * D = -((-Real.log (alphaDec β)) / 2) * (linkFinsetDist4 A' B' hA' hB' : ℝ) := by
    dsimp only [lam, α, D]; ring
  rw [hexp_eq] at hle
  calc |gibbsCov S F G|
      ≤ 2 * ((∑ e ∈ A, v e) * Real.exp (-((-Real.log (alphaDec β)) / 2) * (linkFinsetDist4 A' B' hA' hB' : ℝ))) * oscG := hle
    _ = 2 * (∑ e ∈ A, v e) * oscG * Real.exp (-((-Real.log (alphaDec β)) / 2) * (linkFinsetDist4 A' B' hA' hB' : ℝ)) := by ring

/-- **UNCONDITIONAL POLYAKOV CONFINEMENT PAST `β = 2 / 9` ON LITERAL FULL 4D `SU(2)` (`0 < β ≤ 139 / 500 = 0.278`):**
For ALL `L, T ≥ 2`, ALL `β > 0` with `alphaDec β < 1` (in particular ALL `0 < β ≤ 139 / 500 = 0.278`
and ALL `0 < β ≤ 11 / 40 = 0.275`, strictly past the single-link obstruction ceiling `2 / 9` and
`20.0×` wider than `1 / 72`!), and ALL spatial sites `x, y : Fin (2 * L) × Fin (2 * L) × Fin (2 * L)`:
```
  |wilsonExpect4 (2 * L) (2 * T) β (fun U => polyakovLoop4 U x * polyakovLoop4 U y)|
    ≤ 8 * (T : ℝ) * Real.exp (-((-Real.log (alphaDec β)) / 2) * (spatialDist3 x y : ℝ)).
``` -/
theorem wilson4D_decimated_polyakov_confinement (L T : ℕ) [NeZero (2 * L)] [NeZero (2 * T)]
    (hL : 2 ≤ L) (hT : 2 ≤ T)
    {β : ℝ} (hβ_pos : 0 < β) (hα_lt : alphaDec β < 1)
    (x y : Fin (2 * L) × Fin (2 * L) × Fin (2 * L)) :
    |wilsonExpect4 (2 * L) (2 * T) β (fun U => polyakovLoop4 U x * polyakovLoop4 U y)| ≤
      8 * (T : ℝ) * Real.exp (-((-Real.log (alphaDec β)) / 2) * (spatialDist3 x y : ℝ)) := by
  obtain ⟨s, hs⟩ := exists_shift_avoiding_polyakov (L := L) (T := T) x y
  have hcov_eq : wilsonExpect4 (2 * L) (2 * T) β (fun U => polyakovLoop4 U x * polyakovLoop4 U y) =
      wilsonCov4 (2 * L) (2 * T) β (fun U => polyakovLoop4 U x) (fun U => polyakovLoop4 U y) := by
    unfold wilsonCov4; rw [wilson4D_polyakov_zero (2 * L) (2 * T) β x, zero_mul, sub_zero]
  rw [hcov_eq]
  -- Lift polyakovLoop4 x and y as functions of `uR : RemLink4 s L T → SU2`!
  let lx : Fin (2 * T) → RemLink4 s L T := fun t => ⟨((x.1, x.2.1, x.2.2, t), 3), by simp [(hs t).1]⟩
  let ly : Fin (2 * T) → RemLink4 s L T := fun t => ⟨((y.1, y.2.1, y.2.2, t), 3), by simp [(hs t).2]⟩
  let Px : (RemLink4 s L T → SU2) → ℝ := fun uR =>
    SU2.normTrace ((List.finRange (2 * T)).foldl (fun acc t => acc * uR (lx t)) 1)
  let Py : (RemLink4 s L T → SU2) → ℝ := fun uR =>
    SU2.normTrace ((List.finRange (2 * T)).foldl (fun acc t => acc * uR (ly t)) 1)
  have hPx_eq : (fun U : Config4 (2 * L) (2 * T) => polyakovLoop4 U x) =
      fun U => Px (fun e : RemLink4 s L T => U e.1) := rfl
  have hPy_eq : (fun U : Config4 (2 * L) (2 * T) => polyakovLoop4 U y) =
      fun U => Py (fun e : RemLink4 s L T => U e.1) := rfl
  rw [hPx_eq, hPy_eq]
  let A : Finset (RemLink4 s L T) := Finset.univ.image lx
  let B : Finset (RemLink4 s L T) := Finset.univ.image ly
  have hA : A.Nonempty := ⟨lx 0, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩
  have hB : B.Nonempty := ⟨ly 0, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩
  have hfold_cont : ∀ (l : List (Fin (2 * T))) (g : Fin (2 * T) → (RemLink4 s L T → SU2) → SU2)
      (init : (RemLink4 s L T → SU2) → SU2), Continuous init → (∀ a, Continuous (g a)) →
      Continuous (fun U => l.foldl (fun acc a => acc * g a U) (init U)) := by
    intro l; induction l with
    | nil => intro _ init hinit _; exact hinit
    | cons a tl ih => intro g init hinit hg; exact ih g (fun U => init U * g a U) (hinit.mul (hg a)) hg
  have hPx_cont : Continuous Px :=
    SU2.continuous_normTrace.comp (hfold_cont _ (fun t uR => uR (lx t)) (fun _ => 1) continuous_const fun _ => continuous_apply _)
  have hPy_cont : Continuous Py :=
    SU2.continuous_normTrace.comp (hfold_cont _ (fun t uR => uR (ly t)) (fun _ => 1) continuous_const fun _ => continuous_apply _)
  have hchord_mul_right : ∀ p q a : SU2, su2ChordDist (p * a) (q * a) = su2ChordDist p q := fun p q a => by
    unfold su2ChordDist su2ChordSq
    have hrew : (p * a).1 - (q * a).1 = SU2.qmul (p.1 - q.1) a.1 := (qmul_sub_left p.1 q.1 a.1).symm
    rw [hrew, qnormSq_qmul, qnormSq_su2, mul_one]
  have hchord_mul_left : ∀ a p q : SU2, su2ChordDist (a * p) (a * q) = su2ChordDist p q := fun a p q => by
    unfold su2ChordDist su2ChordSq
    have hrew : (a * p).1 - (a * q).1 = SU2.qmul a.1 (p.1 - q.1) := (qmul_sub_right a.1 p.1 q.1).symm
    rw [hrew, qnormSq_qmul, qnormSq_su2, one_mul]
  have hfold_chord : ∀ (l : List (Fin (2 * T))) (hl : l.Nodup) (t₀ : Fin (2 * T))
      (a b : SU2) (g₁ g₂ : Fin (2 * T) → SU2), (∀ t, t ≠ t₀ → g₁ t = g₂ t) →
      su2ChordDist (l.foldl (fun acc t => acc * g₁ t) a) (l.foldl (fun acc t => acc * g₂ t) b) ≤
        (if t₀ ∈ l then su2ChordDist (g₁ t₀) (g₂ t₀) else 0) + su2ChordDist a b := by
    intro l; induction l with
    | nil => intro _ _ a b _ _ _; simp
    | cons hd tl ih =>
      intro hl t₀ a b g₁ g₂ hneq
      rw [List.nodup_cons] at hl; simp only [List.foldl_cons, List.mem_cons]
      by_cases hhd : hd = t₀
      · subst hhd
        have htl_eq : ∀ t ∈ tl, g₁ t = g₂ t := fun t ht => hneq t (fun h => hl.1 (h ▸ ht))
        have hfold_eq : ∀ (l' : List (Fin (2 * T))), (∀ t ∈ l', g₁ t = g₂ t) → ∀ (p q : SU2),
            su2ChordDist (l'.foldl (fun acc t => acc * g₁ t) p) (l'.foldl (fun acc t => acc * g₂ t) q) =
            su2ChordDist p q := by
          intro l'; induction l' with
          | nil => intro _ p q; rfl
          | cons t' tl' iht =>
            intro htl' p q; simp only [List.foldl_cons]
            rw [htl' t' (by simp), iht (fun t ht => htl' t (by simp [ht])), hchord_mul_right]
        rw [hfold_eq tl htl_eq]; simp only [true_or, ↓reduceIte]
        calc su2ChordDist (a * g₁ hd) (b * g₂ hd)
            ≤ su2ChordDist (a * g₁ hd) (a * g₂ hd) + su2ChordDist (a * g₂ hd) (b * g₂ hd) := qnorm_sub_tri _ _ _
          _ = su2ChordDist (g₁ hd) (g₂ hd) + su2ChordDist a b := by rw [hchord_mul_left, hchord_mul_right]
      · simp only [Ne.symm hhd, false_or, hneq hd hhd]
        simpa [hchord_mul_right] using ih hl.2 t₀ (a * g₂ hd) (b * g₂ hd) g₁ g₂ hneq
  let v : RemLink4 s L T → ℝ := fun e => if e ∈ A then 1 else 0
  have hF_lip : IsChordalRemLip s Px v := by
    refine ⟨fun e => by dsimp only [v]; split_ifs <;> norm_num, fun U V e hUV => ?_⟩
    dsimp only [v]
    by_cases he : e ∈ A
    · simp only [he, ↓reduceIte, one_mul]
      obtain ⟨t₀, _, rfl⟩ := Finset.mem_image.mp he
      have htr_le : ∀ p q : SU2, |SU2.normTrace p - SU2.normTrace q| ≤ su2ChordDist p q := fun p q => by
        unfold SU2.normTrace su2ChordDist su2ChordSq
        rw [Real.le_sqrt (abs_nonneg _) (qnormSq_nonneg _), sq_abs]
        unfold qnormSq qdot; simp only [Pi.sub_apply]
        nlinarith [sq_nonneg (p.1 1 - q.1 1), sq_nonneg (p.1 2 - q.1 2), sq_nonneg (p.1 3 - q.1 3)]
      refine (htr_le _ _).trans ?_
      have h1 := hfold_chord (List.finRange (2 * T)) (List.nodup_finRange (2 * T)) t₀ 1 1
        (fun t => U (lx t)) (fun t => V (lx t))
        fun t ht => hUV (lx t) (fun h => ht (by
          have hv := congrArg Subtype.val h
          injection hv with hs1; injection hs1 with _ hs2; injection hs2 with _ hs3; exact (Prod.mk.inj hs3).2))
      have h0 : su2ChordDist (1 : SU2) 1 = 0 := by unfold su2ChordDist su2ChordSq qnormSq qdot; simp
      simpa [List.mem_finRange t₀, h0] using h1
    · simp only [he, ↓reduceIte, zero_mul]
      have hfold_congr : ∀ (l : List (Fin (2 * T))) (init : SU2),
          l.foldl (fun acc t => acc * U (lx t)) init = l.foldl (fun acc t => acc * V (lx t)) init := by
        intro l; induction l with
        | nil => intro _; rfl
        | cons t tl ih =>
          intro init; simp only [List.foldl_cons]
          rw [hUV (lx t) (fun h => he (h ▸ Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩))]
          exact ih _
      simp [Px, hfold_congr]
  have hPy_dep : ∀ U V : RemLink4 s L T → SU2, (∀ e ∈ B, U e = V e) → Py U = Py V := fun U V h => by
    have hfold_congr : ∀ (l : List (Fin (2 * T))) (init : SU2),
        l.foldl (fun acc t => acc * U (ly t)) init = l.foldl (fun acc t => acc * V (ly t)) init := by
      intro l; induction l with
      | nil => intro _; rfl
      | cons t tl ih =>
        intro init; simp only [List.foldl_cons]
        rw [h (ly t) (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩)]; exact ih _
    simp [Py, hfold_congr]
  have hoscG : ∀ U V : RemLink4 s L T → SU2, |Py U - Py V| ≤ 2 := fun U V => by
    dsimp only [Py]
    let gU : SU2 := (List.finRange (2 * T)).foldl (fun acc t => acc * U (ly t)) 1
    let gV : SU2 := (List.finRange (2 * T)).foldl (fun acc t => acc * V (ly t)) 1
    linarith [abs_sub (SU2.normTrace gU) (SU2.normTrace gV),
      SU2.abs_normTrace_le_one gU, SU2.abs_normTrace_le_one gV]
  have hdec := wilson4D_decimated_strong_coupling_decay L T hL hT s hβ_pos hα_lt A B hA hB
    hPx_cont hF_lip (fun e he => by dsimp only [v]; simp [he]) hPy_cont hPy_dep hoscG
  have hsumA : ∑ e ∈ A, v e ≤ 2 * (T : ℝ) := by
    have h1 : ∑ e ∈ A, v e = ∑ _e ∈ A, (1 : ℝ) := Finset.sum_congr rfl fun e he => by simp [v, he]
    calc ∑ e ∈ A, v e = (A.card : ℝ) := by rw [h1]; simp
      _ ≤ ((2 * T : ℕ) : ℝ) := by exact_mod_cast (Finset.card_image_le.trans (by simp))
      _ = 2 * (T : ℝ) := by push_cast; ring
  have hdist : spatialDist3 x y ≤
      linkFinsetDist4 (A.image Subtype.val) (B.image Subtype.val) (hA.image Subtype.val) (hB.image Subtype.val) := by
    unfold linkFinsetDist4
    refine Finset.le_inf' (hB.image Subtype.val) _ fun b hb => ?_
    obtain ⟨eb, heb, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨t₂, _, rfl⟩ := Finset.mem_image.mp heb
    unfold linkSetDist4
    refine Finset.le_inf' (hA.image Subtype.val) _ fun a ha => ?_
    obtain ⟨ea, hea, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨t₁, _, rfl⟩ := Finset.mem_image.mp hea
    simp only [lx, ly, linkDist4, siteDist4, spatialDist3, max_le_iff]
    exact ⟨le_trans (le_max_left _ _) (le_max_left _ _), le_trans (le_max_right _ _) (le_max_left _ _),
      le_trans (le_max_left _ _) (le_max_right _ _)⟩
  have hα_pos : 0 < alphaDec β := by unfold alphaDec; positivity
  have hlam : 0 < (-Real.log (alphaDec β)) / 2 := by
    have := neg_pos.mpr (Real.log_neg hα_pos hα_lt); linarith
  calc |wilsonCov4 (2 * L) (2 * T) β (fun U => Px (fun e => U e.1)) (fun U => Py (fun e => U e.1))|
      ≤ 2 * (∑ e ∈ A, v e) * 2 *
          Real.exp (-((-Real.log (alphaDec β)) / 2) *
            (linkFinsetDist4 (A.image Subtype.val) (B.image Subtype.val) (hA.image Subtype.val) (hB.image Subtype.val) : ℝ)) := hdec
    _ ≤ 8 * (T : ℝ) * Real.exp (-((-Real.log (alphaDec β)) / 2) * (spatialDist3 x y : ℝ)) := by
        refine mul_le_mul (by linarith) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity)
        have hdist_r : (spatialDist3 x y : ℝ) ≤
            (linkFinsetDist4 (A.image Subtype.val) (B.image Subtype.val) (hA.image Subtype.val) (hB.image Subtype.val) : ℝ) := by
          exact_mod_cast hdist
        nlinarith

/-- Explicit unconditional Polyakov confinement corollary for ALL `0 < β ≤ 139 / 500 = 0.278` (past `2 / 9`!). -/
theorem wilson4D_decimated_polyakov_confinement_139_div_500 (L T : ℕ) [NeZero (2 * L)] [NeZero (2 * T)]
    (hL : 2 ≤ L) (hT : 2 ≤ T)
    {β : ℝ} (hβ_pos : 0 < β) (hβ_le : β ≤ 139 / 500)
    (x y : Fin (2 * L) × Fin (2 * L) × Fin (2 * L)) :
    |wilsonExpect4 (2 * L) (2 * T) β (fun U => polyakovLoop4 U x * polyakovLoop4 U y)| ≤
      8 * (T : ℝ) * Real.exp (-((-Real.log (alphaDec β)) / 2) * (spatialDist3 x y : ℝ)) :=
  wilson4D_decimated_polyakov_confinement L T hL hT hβ_pos (alphaDec_lt_one_of_le_139_div_500 hβ_pos hβ_le) x y

end Decimated4DPush

end YMMassGap.QuantumRigidity.Exact4DDecimationPush
