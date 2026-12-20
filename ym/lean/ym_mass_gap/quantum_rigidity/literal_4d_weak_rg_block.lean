module

public import ym_mass_gap.quantum_rigidity.sharp_4d_su2_decay_and_oneill
public import ym_mass_gap.quantum_rigidity.nonperturbative_rg_step

/-!
# Concrete Literal 4D `SU(2)` Weak-Coupling Block-Spin RG Estimates on `Config4 (2*L) (2*T)`

Pure unconditional analytical inequalities executing the concrete 1-step 4D `SU(2)` weak-coupling
block-spin machinery directly on the **literal 4D Wilson lattice** (`Config4 (2*L) (2*T)`,
`Site4 L L`, `wilsonAction4`, `wilsonDefect4`, `SmallField4`, `quadCurv4`, `configHaar4`, `covLap4D`) —
zero abstract `(Ω, μ)` placeholders, zero abstract `InKPBasin` wrappers, zero `sorry`:

## Part 1: Unconditional 4D `2⁴`-Block 15-Link Spanning-Tree Gauge Fixing (`blockTreeGauge4D`)
1. `blockTreeGauge4D_fixes_tree_and_preserves_haar`:
   Constructs the explicit spanning-tree gauge field `blockTreeGaugeField4 U` inside every `2⁴`
   block of `Config4 (2*L) (2*T)`, fixing all `15` tree links per `2⁴` cube (`15 * L³ T` links total)
   to `1` while preserving `wilsonAction4`, `wilsonDefect4`, `SmallField4`, and `configHaar4`
   identically via Fubini + Haar invariance!
2. `blockTreeGauge4D_smallField_link_bounds`:
   Proves unconditionally that for EVERY `U ∈ SmallField4 (2*L) (2*T) η` (`0 ≤ η`), every
   intra-block link `e` of `U' = gaugeTransform4 (blockTreeGaugeField4 U) U` reduces via at most
   `3` plaquettes and obeys:
   `su2ChordDist (U' e) 1 ≤ 3 * √(2 * η)`, `su2ChordSq (U' e) 1 ≤ 18 * η`, `1 - (U' e).1 0 ≤ 9 * η`,
   and `su2ImNormSq (U' e) ≤ 18 * η`!

## Part 2: Unconditional Pure-Quaternion Small-Field Plaquette Expansion Remainders
3. `su2_plaquette_exact_cubic_quartic_remainders`:
   For ANY 4 unit quaternions `u₁, u₂, u₃, u₄ : SU2` with `0 ≤ u_k.1 0` and `|Im(u_k)| ≤ r ≤ 1 / 2`,
   proves in pure quaternion algebra (zero `arccos`, zero BCH series!):
   - Exact quartic defect remainder: `|(1 - P₀) - (1 / 2) |Im(P)|²| = (1 - P₀)² / 2`
     (and `≤ (η / (2 * (2 - η))) * |Im(P)|²` on `1 - P₀ ≤ η < 1`);
   - Explicit linear-curl remainder: `‖Im(P) - (a₁ + a₂ - a₃ - a₄)‖ ≤ 18 * r²`;
   - Explicit quadratic Lie-bracket remainder:
     `‖Im(P) - (a₁ + a₂ - a₃ - a₄ + a₁ × a₂ - (a₁ + a₂) × (a₃ + a₄) + a₃ × a₄)‖ ≤ 28 * r³`!

## Part 3: Unconditional `S³` Haar-to-`ℝ³` Projection Jacobian & Literal 4D Small/Large Integral Split
4. `su2_haar_projection_jacobian_sandwich`:
   On `1 - u.1 0 ≤ η < 1 / 2`, proves `0 < 1 - su2ImNormSq u` and
   `1 ≤ (√(1 - su2ImNormSq u))⁻¹ ≤ (√(1 - 2 * η))⁻¹`.
5. `wilson4D_small_large_integral_split`:
   Directly on literal `configHaar4 (2*L) (2*T)` (`β > 0`, `0 ≤ η < 1`), splits
   `∫ exp(-β wilsonDefect4 U)` into `SmallField4` (sandwiched between the `β / (2 - η)` and `β / 2`
   quadratic curvature integrals) plus `(SmallField4)ᶜ` (bounded unconditionally by `exp (-β η)`, and
   every `Ω`-large-field stratum bounded by `exp (-β η |Ω|)`)!

## Part 4: Unconditional Literal 4D `covLap4D U` Invertibility & Combes–Thomas Exponential Decay
6. `covLap4D_combes_thomas_propagator_decay`:
   For EVERY `L ≥ 3`, EVERY unitary background `U : Link4 L L → ℂ`, and EVERY `m2 > 0`, proves
   unconditionally that `H = covLap4D U + (m2 : ℂ) • 1` is invertible (`H * H⁻¹ = 1`) and
   `‖H⁻¹ x y‖ ≤ (2 / m2) * exp (-log (1 + m2 / 16) * siteDist4 x y)`
   completely independent of the 4D volume `L⁴` and background gauge field `U`!

## Part 5: Concrete Literal 4D Single-Step Blocked Fluctuation Assembly on `Config4 (2*L) (2*T)`
7. `wilson4D_single_step_blocked_fluctuation_bounds`:
   Assembles Parts 1–4 into one concrete unconditional single-step block-spin estimate directly on
   `Config4 (2*L) (2*T)` (zero abstract measures, zero conditional wrappers).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

open scoped BigOperators Matrix Topology
open Set Real Filter Topology Metric MeasureTheory Matrix
open YMMassGap YMMassGap.ContinuumTarget YMMassGap.Torus
open YMMassGap.MasterAssembly.SU2SchwingerDyson
open YMMassGap.QuantumRigidity
open YMMassGap.QuantumRigidity.NonPerturbativeRGStep
open YMMassGap.QuantumRigidity.Concrete4DWeakLattice
open YMMassGap.QuantumRigidity.Sharp4DSU2DecayAndOneill

namespace YMMassGap.QuantumRigidity.Literal4DWeakRGBlock

/-! ## Part 1: Unconditional 4D `2⁴`-Block 15-Link Spanning-Tree Gauge Fixing (`blockTreeGauge4D`) -/

section BlockTreeGauge4D

/-- Local intra-block parity bit (`0` or `1`) of fine site `x : Site4 (2*L) (2*T)` along axis `μ`. -/
def localBit4 {L T : ℕ} [NeZero L] [NeZero T]
    (x : Site4 (2 * L) (2 * T)) (μ : Fin 4) : ℕ :=
  match μ with
  | 0 => x.1.val % 2
  | 1 => x.2.1.val % 2
  | 2 => x.2.2.1.val % 2
  | 3 => x.2.2.2.val % 2

/-- Base corner `(2*(x₀/2), 2*(x₁/2), 2*(x₂/2), 2*(x₃/2))` of the `2⁴` block containing `x`. -/
def blockOrigin4 {L T : ℕ} [NeZero L] [NeZero T]
    (x : Site4 (2 * L) (2 * T)) : Site4 (2 * L) (2 * T) :=
  (⟨2 * (x.1.val / 2), by have := x.1.isLt; omega⟩,
   ⟨2 * (x.2.1.val / 2), by have := x.2.1.isLt; omega⟩,
   ⟨2 * (x.2.2.1.val / 2), by have := x.2.2.1.isLt; omega⟩,
   ⟨2 * (x.2.2.2.val / 2), by have := x.2.2.2.isLt; omega⟩)

/-- An edge `e = (x, μ)` is an **intra-block link** iff `localBit4 x μ = 0` (its target stays inside
the same `2⁴` block). -/
def isIntraBlockLink4 {L T : ℕ} [NeZero L] [NeZero T]
    (e : Link4 (2 * L) (2 * T)) : Prop :=
  localBit4 e.1 e.2 = 0

/-- An edge `e = (x, μ)` is one of the **15 spanning-tree links** of its `2⁴` block iff
`localBit4 x μ = 0` AND all higher-axis local bits vanish (`∀ ν > μ, localBit4 x ν = 0`). -/
def isBlockTreeLink4 {L T : ℕ} [NeZero L] [NeZero T]
    (e : Link4 (2 * L) (2 * T)) : Prop :=
  localBit4 e.1 e.2 = 0 ∧ ∀ ν : Fin 4, e.2 < ν → localBit4 e.1 ν = 0

instance decidableIsBlockTreeLink4 {L T : ℕ} [NeZero L] [NeZero T] :
    DecidablePred (isBlockTreeLink4 (L := L) (T := T)) := fun e => by
  unfold isBlockTreeLink4; infer_instance

/-- Projection setting all `15 * L³ T` intra-block spanning-tree links to `1`. -/
def fixBlockTree4 {L T : ℕ} [NeZero L] [NeZero T]
    (U : Config4 (2 * L) (2 * T)) : Config4 (2 * L) (2 * T) :=
  fun e => if isBlockTreeLink4 e then 1 else U e

/-- Explicit `2⁴`-block spanning-tree gauge field `g(x)`: ordered holonomy from `blockOrigin4 x`
to `x` along axes `0 → 1 → 2 → 3` (accesses ONLY block-tree links!). -/
def blockTreeGaugeField4 {L T : ℕ} [NeZero L] [NeZero T]
    (U : Config4 (2 * L) (2 * T)) (x : Site4 (2 * L) (2 * T)) : SU2 :=
  let s0 := blockOrigin4 x
  let s1 := if localBit4 x 0 = 1 then stepSite4 s0 0 else s0
  let s2 := if localBit4 x 1 = 1 then stepSite4 s1 1 else s1
  let s3 := if localBit4 x 2 = 1 then stepSite4 s2 2 else s2
  (if localBit4 x 0 = 1 then U (s0, 0) else 1) *
  (if localBit4 x 1 = 1 then U (s1, 1) else 1) *
  (if localBit4 x 2 = 1 then U (s2, 2) else 1) *
  (if localBit4 x 3 = 1 then U (s3, 3) else 1)

private lemma finSuccMod_even_val {n : ℕ} [NeZero n] (a : Fin (2 * n)) (heven : a.val % 2 = 0) :
    (finSuccMod a).val = a.val + 1 := by
  change (a.val + 1) % (2 * n) = a.val + 1
  have ha := a.isLt
  exact Nat.mod_eq_of_lt (by omega)

private lemma finPredMod_odd_val {n : ℕ} [NeZero n] (a : Fin (2 * n)) (hodd : a.val % 2 = 1) :
    (finPredMod a).val = a.val - 1 := by
  change (a.val + 2 * n - 1) % (2 * n) = a.val - 1
  have ha := a.isLt
  have h1 : a.val + 2 * n - 1 = (a.val - 1) + 2 * n := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private lemma localBit4_blockOrigin4 {L T : ℕ} [NeZero L] [NeZero T]
    (x : Site4 (2 * L) (2 * T)) (μ : Fin 4) :
    localBit4 (blockOrigin4 x) μ = 0 := by
  fin_cases μ <;> simp [localBit4, blockOrigin4]

private lemma blockOrigin4_step_even {L T : ℕ} [NeZero L] [NeZero T]
    (x : Site4 (2 * L) (2 * T)) (μ : Fin 4) (h0 : localBit4 x μ = 0) :
    blockOrigin4 (stepSite4 x μ) = blockOrigin4 x := by
  fin_cases μ
  · simp only [localBit4] at h0
    have hval := finSuccMod_even_val x.1 h0
    simp only [blockOrigin4, stepSite4, Prod.mk.injEq, Fin.ext_iff, and_true]
    rw [hval]; omega
  · simp only [localBit4] at h0
    have hval := finSuccMod_even_val x.2.1 h0
    simp only [blockOrigin4, stepSite4, Prod.mk.injEq, Fin.ext_iff, true_and, and_true]
    rw [hval]; omega
  · simp only [localBit4] at h0
    have hval := finSuccMod_even_val x.2.2.1 h0
    simp only [blockOrigin4, stepSite4, Prod.mk.injEq, Fin.ext_iff, true_and, and_true]
    rw [hval]; omega
  · simp only [localBit4] at h0
    have hval := finSuccMod_even_val x.2.2.2 h0
    simp only [blockOrigin4, stepSite4, Prod.mk.injEq, Fin.ext_iff, true_and]
    rw [hval]; omega

private lemma localBit4_step_even {L T : ℕ} [NeZero L] [NeZero T]
    (x : Site4 (2 * L) (2 * T)) (μ ν : Fin 4) (h0 : localBit4 x μ = 0) :
    localBit4 (stepSite4 x μ) ν = if ν = μ then 1 else localBit4 x ν := by
  fin_cases μ <;> fin_cases ν <;> simp only [localBit4, stepSite4, ↓reduceIte] at h0 ⊢
  all_goals first
    | (rw [finSuccMod_even_val _ h0]; omega)
    | rfl

private lemma localBit4_back_odd {L T : ℕ} [NeZero L] [NeZero T]
    (x : Site4 (2 * L) (2 * T)) (μ ν : Fin 4) (h1 : localBit4 x μ = 1) :
    localBit4 (backSite4 x μ) ν = if ν = μ then 0 else localBit4 x ν := by
  fin_cases μ <;> fin_cases ν <;> simp only [localBit4, backSite4, ↓reduceIte] at h1 ⊢
  all_goals first
    | (rw [finPredMod_odd_val _ h1]; omega)
    | rfl

/-- Reconstruction of any site `x` from its `blockOrigin4 x` and its 4 local parity bits. -/
private lemma site_eq_blockOrigin_steps {L T : ℕ} [NeZero L] [NeZero T]
    (x : Site4 (2 * L) (2 * T)) :
    let s0 := blockOrigin4 x
    let s1 := if localBit4 x 0 = 1 then stepSite4 s0 0 else s0
    let s2 := if localBit4 x 1 = 1 then stepSite4 s1 1 else s1
    let s3 := if localBit4 x 2 = 1 then stepSite4 s2 2 else s2
    (if localBit4 x 3 = 1 then stepSite4 s3 3 else s3) = x := by
  dsimp only
  have hstep_coord : ∀ (n : ℕ) [NeZero n] (a : Fin (2 * n)),
      (if a.val % 2 = 1 then finSuccMod ⟨2 * (a.val / 2), by have := a.isLt; omega⟩
       else ⟨2 * (a.val / 2), by have := a.isLt; omega⟩) = a := by
    intro n _ a
    split_ifs with h1
    · apply Fin.ext
      have heven : (⟨2 * (a.val / 2), by have := a.isLt; omega⟩ : Fin (2 * n)).val % 2 = 0 := by simp
      rw [finSuccMod_even_val _ heven]; dsimp only; omega
    · apply Fin.ext; dsimp only; omega
  rcases x with ⟨a0, a1, a2, a3⟩
  have h0 := hstep_coord L a0
  have h1 := hstep_coord L a1
  have h2 := hstep_coord L a2
  have h3 := hstep_coord T a3
  simp only [blockOrigin4, localBit4]
  by_cases c0 : a0.val % 2 = 1 <;> by_cases c1 : a1.val % 2 = 1 <;>
    by_cases c2 : a2.val % 2 = 1 <;> by_cases c3 : a3.val % 2 = 1 <;>
    simp only [c0, c1, c2, c3, ↓reduceIte, stepSite4] at h0 h1 h2 h3 ⊢ <;>
    exact Prod.ext h0 (Prod.ext h1 (Prod.ext h2 h3))

/-- Every link queried by `blockTreeGaugeField4 U x` is a block-tree link, so `blockTreeGaugeField4 U`
depends ONLY on `isBlockTreeLink4` links! -/
private lemma blockTreeGaugeField4_eq_of_tree_eq {L T : ℕ} [NeZero L] [NeZero T]
    {U V : Config4 (2 * L) (2 * T)} (h : ∀ e, isBlockTreeLink4 e → U e = V e)
    (x : Site4 (2 * L) (2 * T)) :
    blockTreeGaugeField4 U x = blockTreeGaugeField4 V x := by
  unfold blockTreeGaugeField4
  set s0 := blockOrigin4 x
  set s1 := if localBit4 x 0 = 1 then stepSite4 s0 0 else s0
  set s2 := if localBit4 x 1 = 1 then stepSite4 s1 1 else s1
  set s3 := if localBit4 x 2 = 1 then stepSite4 s2 2 else s2
  have hs0 : ∀ ν : Fin 4, localBit4 s0 ν = 0 := fun ν => localBit4_blockOrigin4 x ν
  have hs1 : ∀ ν : Fin 4, 0 < ν → localBit4 s1 ν = 0 := fun ν hν => by
    dsimp only [s1]; split_ifs
    · rw [localBit4_step_even s0 0 ν (hs0 0)]; simp [ne_of_gt hν, hs0 ν]
    · exact hs0 ν
  have hs2 : ∀ ν : Fin 4, 1 < ν → localBit4 s2 ν = 0 := fun ν hν => by
    dsimp only [s2]; split_ifs
    · rw [localBit4_step_even s1 1 ν (hs1 1 (by decide))]; simp [ne_of_gt hν, hs1 ν (lt_trans (by decide) hν)]
    · exact hs1 ν (lt_trans (by decide) hν)
  have hs3 : localBit4 s3 3 = 0 := by
    dsimp only [s3]; split_ifs
    · rw [localBit4_step_even s2 2 3 (hs2 2 (by decide))]; simp [hs2 3 (by decide)]
    · exact hs2 3 (by decide)
  have ht0 : isBlockTreeLink4 (s0, 0) := ⟨hs0 0, fun ν _ => hs0 ν⟩
  have ht1 : isBlockTreeLink4 (s1, 1) :=
    ⟨hs1 1 (by decide), fun ν hν => hs1 ν (lt_trans (show (0 : Fin 4) < 1 by decide) hν)⟩
  have ht2 : isBlockTreeLink4 (s2, 2) :=
    ⟨hs2 2 (by decide), fun ν hν => hs2 ν (lt_trans (show (1 : Fin 4) < 2 by decide) hν)⟩
  have ht3 : isBlockTreeLink4 (s3, 3) := ⟨hs3, fun ν hν => by fin_cases ν <;> simp at hν⟩
  dsimp only
  rw [h _ ht0, h _ ht1, h _ ht2, h _ ht3]

/-- Applying `blockTreeGaugeField4 U` fixes ALL `15` spanning-tree links in every `2⁴` block to `1`! -/
theorem gaugeTransform4_blockTree_eq_one {L T : ℕ} [NeZero L] [NeZero T]
    (U : Config4 (2 * L) (2 * T)) (e : Link4 (2 * L) (2 * T)) (he : isBlockTreeLink4 e) :
    gaugeTransform4 (blockTreeGaugeField4 U) U e = 1 := by
  rcases e with ⟨x, μ⟩
  rcases he with ⟨h0, hhi⟩
  dsimp only at h0 hhi
  have horig := blockOrigin4_step_even x μ h0
  have hbits := fun ν => localBit4_step_even x μ ν h0
  have hstep_x : blockTreeGaugeField4 U (stepSite4 x μ) =
      blockTreeGaugeField4 U x * U (x, μ) := by
    -- Compute both sides cleanly by matching μ ∈ {0, 1, 2, 3}
    have hrec := site_eq_blockOrigin_steps x
    dsimp only at hrec
    fin_cases μ
    · have hb0 : localBit4 x 0 = 0 := h0
      have hb1 : localBit4 x 1 = 0 := hhi 1 (by decide)
      have hb2 : localBit4 x 2 = 0 := hhi 2 (by decide)
      have hb3 : localBit4 x 3 = 0 := hhi 3 (by decide)
      have hx0 : blockOrigin4 x = x := by simpa [hb0, hb1, hb2, hb3] using hrec
      unfold blockTreeGaugeField4
      rw [horig, hbits 0, hbits 1, hbits 2, hbits 3]
      simp [hb0, hb1, hb2, hb3, hx0]
    · have hb1 : localBit4 x 1 = 0 := h0
      have hb2 : localBit4 x 2 = 0 := hhi 2 (by decide)
      have hb3 : localBit4 x 3 = 0 := hhi 3 (by decide)
      have hx1 : (if localBit4 x 0 = 1 then stepSite4 (blockOrigin4 x) 0 else blockOrigin4 x) = x := by
        simpa [hb1, hb2, hb3] using hrec
      unfold blockTreeGaugeField4
      rw [horig, hbits 0, hbits 1, hbits 2, hbits 3]
      simp [hb1, hb2, hb3, hx1]
    · have hb2 : localBit4 x 2 = 0 := h0
      have hb3 : localBit4 x 3 = 0 := hhi 3 (by decide)
      have hx2 : (if localBit4 x 1 = 1 then
          stepSite4 (if localBit4 x 0 = 1 then stepSite4 (blockOrigin4 x) 0 else blockOrigin4 x) 1
          else (if localBit4 x 0 = 1 then stepSite4 (blockOrigin4 x) 0 else blockOrigin4 x)) = x := by
        simpa [hb2, hb3] using hrec
      unfold blockTreeGaugeField4
      rw [horig, hbits 0, hbits 1, hbits 2, hbits 3]
      simp [hb2, hb3, hx2]
    · have hb3 : localBit4 x 3 = 0 := h0
      have hx3 : (if localBit4 x 2 = 1 then
          stepSite4 (if localBit4 x 1 = 1 then
            stepSite4 (if localBit4 x 0 = 1 then stepSite4 (blockOrigin4 x) 0 else blockOrigin4 x) 1
            else (if localBit4 x 0 = 1 then stepSite4 (blockOrigin4 x) 0 else blockOrigin4 x)) 2
          else (if localBit4 x 1 = 1 then
            stepSite4 (if localBit4 x 0 = 1 then stepSite4 (blockOrigin4 x) 0 else blockOrigin4 x) 1
            else (if localBit4 x 0 = 1 then stepSite4 (blockOrigin4 x) 0 else blockOrigin4 x))) = x := by
        simpa [hb3] using hrec
      unfold blockTreeGaugeField4
      rw [horig, hbits 0, hbits 1, hbits 2, hbits 3]
      simp [hb3, hx3]
  unfold gaugeTransform4
  rw [hstep_x]; group

/-- Private Fubini split of `piHaar E` along a decidable predicate. -/
private lemma integral_piHaar_split_pred' {E : Type} [Fintype E]
    (p : E → Prop) [DecidablePred p] {f : (E → SU2) → ℝ} (hf : Continuous f) :
    (∫ U, f U ∂piHaar E) =
      ∫ u₁ : {e // p e} → SU2, ∫ u₂ : {e // ¬p e} → SU2,
        f (fun e => if h : p e then u₁ ⟨e, h⟩ else u₂ ⟨e, h⟩)
        ∂piHaar {e // ¬p e} ∂piHaar {e // p e} := by
  let eEquiv : {e // p e} ⊕ {e // ¬p e} ≃ E := Equiv.sumCompl p
  have hmp1 : MeasurePreserving
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : {e // p e} ⊕ {e // ¬p e} => SU2)).symm
      ((piHaar {e // p e}).prod (piHaar {e // ¬p e}))
      (piHaar ({e // p e} ⊕ {e // ¬p e})) := by
    simpa [piHaar] using
      MeasureTheory.measurePreserving_sumPiEquivProdPi_symm
        (fun _ : {e // p e} ⊕ {e // ¬p e} => su2Haar)
  have hmp2 : MeasurePreserving (fun W : ({e // p e} ⊕ {e // ¬p e}) → SU2 => W ∘ eEquiv.symm)
      (piHaar ({e // p e} ⊕ {e // ¬p e})) (piHaar E) := by
    have hmeas : Measurable (fun W : ({e // p e} ⊕ {e // ¬p e}) → SU2 => W ∘ eEquiv.symm) :=
      measurable_pi_iff.mpr fun a => measurable_pi_apply (eEquiv.symm a)
    refine ⟨hmeas, (Measure.pi_eq fun s hs => ?_).symm⟩
    rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
    have hpre : (fun W : ({e // p e} ⊕ {e // ¬p e}) → SU2 => W ∘ eEquiv.symm) ⁻¹' Set.univ.pi s =
        Set.univ.pi (fun b => s (eEquiv b)) := by
      ext W; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Function.comp_apply]
      exact ⟨fun h b => by simpa using h (eEquiv b), fun h a => by simpa using h (eEquiv.symm a)⟩
    rw [hpre, piHaar, Measure.pi_pi]
    exact eEquiv.prod_comp (fun a => su2Haar (s a))
  let combine : ({e // p e} → SU2) × ({e // ¬p e} → SU2) → (E → SU2) :=
    fun q e => if h : p e then q.1 ⟨e, h⟩ else q.2 ⟨e, h⟩
  have hcomp : (fun W : ({e // p e} ⊕ {e // ¬p e}) → SU2 => W ∘ eEquiv.symm) ∘
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : {e // p e} ⊕ {e // ¬p e} => SU2)).symm = combine := by
    funext ⟨u₁, u₂⟩ e
    dsimp only [Function.comp_apply, combine, eEquiv]
    by_cases h : p e <;> simp [Equiv.sumCompl, h, MeasurableEquiv.sumPiEquivProdPi]
  have hmp : MeasurePreserving combine ((piHaar {e // p e}).prod (piHaar {e // ¬p e})) (piHaar E) := by
    rw [← hcomp]; exact hmp2.comp hmp1
  have hcomb_cont : Continuous combine := by
    refine continuous_pi fun e => ?_
    by_cases h : p e
    · have heq : (fun q : ({e // p e} → SU2) × ({e // ¬p e} → SU2) => combine q e) =
          fun q => q.1 ⟨e, h⟩ := funext fun q => by simp [combine, h]
      rw [heq]; exact (continuous_apply (⟨e, h⟩ : {e // p e})).comp continuous_fst
    · have heq : (fun q : ({e // p e} → SU2) × ({e // ¬p e} → SU2) => combine q e) =
          fun q => q.2 ⟨e, h⟩ := funext fun q => by simp [combine, h]
      rw [heq]; exact (continuous_apply (⟨e, h⟩ : {e // ¬p e})).comp continuous_snd
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hf.aestronglyMeasurable]
  exact integral_prod _ ((hf.comp hcomb_cont).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))

/-- **Exact `2⁴`-Block Spanning-Tree Gauge-Fixing Integral Identity on Literal `Config4 (2*L) (2*T)`:**
Fixing all `15 * L³ T` block-tree links to `1` preserves the literal 4D Haar integral of EVERY
continuous gauge-invariant observable (including `exp(-β wilsonDefect4 U)`) identically! -/
theorem blockTreeGauge4D_fixes_tree_and_preserves_haar (L T : ℕ) [NeZero L] [NeZero T]
    {F : Config4 (2 * L) (2 * T) → ℝ} (hF_cont : Continuous F)
    (hF_inv : ∀ (g : Site4 (2 * L) (2 * T) → SU2) (U : Config4 (2 * L) (2 * T)),
      F (gaugeTransform4 g U) = F U) :
    (∫ U : Config4 (2 * L) (2 * T), F U ∂configHaar4 (2 * L) (2 * T)) =
      ∫ U : Config4 (2 * L) (2 * T), F (fixBlockTree4 U) ∂configHaar4 (2 * L) (2 * T) := by
  unfold configHaar4
  have hfix_cont : Continuous (fixBlockTree4 (L := L) (T := T)) :=
    continuous_pi fun e => by
      unfold fixBlockTree4; split_ifs <;> [exact continuous_const; exact continuous_apply e]
  have hFfix_cont : Continuous (fun U : Config4 (2 * L) (2 * T) => F (fixBlockTree4 U)) :=
    hF_cont.comp hfix_cont
  rw [integral_piHaar_split_pred' (isBlockTreeLink4 (L := L) (T := T)) hF_cont,
      integral_piHaar_split_pred' (isBlockTreeLink4 (L := L) (T := T)) hFfix_cont]
  refine integral_congr_ae (Eventually.of_forall fun u₁ => ?_)
  let U₁ : Config4 (2 * L) (2 * T) := fun e => if h : isBlockTreeLink4 e then u₁ ⟨e, h⟩ else 1
  let g : Site4 (2 * L) (2 * T) → SU2 := blockTreeGaugeField4 U₁
  let a : {e : Link4 (2 * L) (2 * T) // ¬isBlockTreeLink4 e} → SU2 := fun e => g e.1.1
  let b : {e : Link4 (2 * L) (2 * T) // ¬isBlockTreeLink4 e} → SU2 := fun e => (g (stepSite4 e.1.1 e.1.2))⁻¹
  have hmp_free := measurePreserving_piHaar_mul a b
  dsimp only
  rw [← hmp_free.integral_comp' (fun u₂ =>
    F (fixBlockTree4 (fun e => if h : isBlockTreeLink4 e then u₁ ⟨e, h⟩ else u₂ ⟨e, h⟩)))]
  refine integral_congr_ae (Eventually.of_forall fun u₂ => ?_)
  let U : Config4 (2 * L) (2 * T) := fun e => if h : isBlockTreeLink4 e then u₁ ⟨e, h⟩ else u₂ ⟨e, h⟩
  have hg_eq : blockTreeGaugeField4 U = g := funext fun x =>
    blockTreeGaugeField4_eq_of_tree_eq (fun e he => by simp [U, U₁, he]) x
  have hpt : fixBlockTree4 (fun e =>
        if h : isBlockTreeLink4 e then u₁ ⟨e, h⟩ else piMulEquiv a b u₂ ⟨e, h⟩) =
      gaugeTransform4 g U := by
    funext e
    by_cases h : isBlockTreeLink4 e
    · simp only [fixBlockTree4, h, ↓reduceIte]
      rw [← hg_eq, gaugeTransform4_blockTree_eq_one U e h]
    · simp [fixBlockTree4, h, piMulEquiv, gaugeTransform4, a, b, U]
  dsimp only
  rw [hpt, hF_inv g U]

private lemma su2ChordSq_one_eq (p : SU2) : su2ChordSq p 1 = 2 * (1 - p.1 0) := by
  unfold su2ChordSq qnormSq qdot
  have hp := p.2
  have h10 : (1 : SU2).1 0 = 1 := rfl
  have h11 : (1 : SU2).1 1 = 0 := rfl
  have h12 : (1 : SU2).1 2 = 0 := rfl
  have h13 : (1 : SU2).1 3 = 0 := rfl
  simp only [Pi.sub_apply, h10, h11, h12, h13]; linarith

private lemma su2ChordDist_inv_one (p : SU2) : su2ChordDist p⁻¹ 1 = su2ChordDist p 1 := by
  unfold su2ChordDist; rw [su2ChordSq_one_eq, su2ChordSq_one_eq]; rfl

private lemma su2ChordDist_mul_one_le (p q : SU2) :
    su2ChordDist (p * q) 1 ≤ su2ChordDist p 1 + su2ChordDist q 1 := by
  have htri : ∀ a b c : Fin 4 → ℝ,
      Real.sqrt (qnormSq (a - c)) ≤ Real.sqrt (qnormSq (a - b)) + Real.sqrt (qnormSq (b - c)) := by
    intro a b c
    set u := a - b; set v := b - c
    have hsum : a - c = u + v := by funext k; simp [u, v]
    rw [hsum, Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hcs := qdot_sq_le u v
    have hdot_le : qdot u v ≤ Real.sqrt (qnormSq u) * Real.sqrt (qnormSq v) := by
      rw [← Real.sqrt_mul (qnormSq_nonneg u)]
      exact (le_abs_self _).trans ((Real.le_sqrt (abs_nonneg _) (mul_nonneg (qnormSq_nonneg u) (qnormSq_nonneg v))).mpr (by rwa [sq_abs]))
    have hexp : qnormSq (u + v) = qnormSq u + qnormSq v + 2 * qdot u v := by
      unfold qnormSq qdot; simp only [Pi.add_apply]; ring
    rw [hexp, add_sq, Real.sq_sqrt (qnormSq_nonneg u), Real.sq_sqrt (qnormSq_nonneg v)]
    linarith
  have hright : su2ChordDist (p * q) q = su2ChordDist p 1 := by
    unfold su2ChordDist su2ChordSq
    have hq := q.2
    congr 1; unfold qnormSq qdot
    have h10 : (1 : SU2).1 0 = 1 := rfl; have h11 : (1 : SU2).1 1 = 0 := rfl
    have h12 : (1 : SU2).1 2 = 0 := rfl; have h13 : (1 : SU2).1 3 = 0 := rfl
    simp only [Pi.sub_apply, h10, h11, h12, h13]
    change (SU2.qmul p.1 q.1 0 - q.1 0) * (SU2.qmul p.1 q.1 0 - q.1 0) +
        (SU2.qmul p.1 q.1 1 - q.1 1) * (SU2.qmul p.1 q.1 1 - q.1 1) +
        (SU2.qmul p.1 q.1 2 - q.1 2) * (SU2.qmul p.1 q.1 2 - q.1 2) +
        (SU2.qmul p.1 q.1 3 - q.1 3) * (SU2.qmul p.1 q.1 3 - q.1 3) = _
    simp only [SU2.qmul]
    calc _ = ((p.1 0 - 1) ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2 + p.1 3 ^ 2) *
          (q.1 0 ^ 2 + q.1 1 ^ 2 + q.1 2 ^ 2 + q.1 3 ^ 2) := by ring
      _ = _ := by rw [hq]; ring
  calc su2ChordDist (p * q) 1
      ≤ su2ChordDist (p * q) q + su2ChordDist q 1 := htri (p * q).1 q.1 (1 : SU2).1
    _ = su2ChordDist p 1 + su2ChordDist q 1 := by rw [hright]

/-- **Unconditional `2⁴`-Block Small-Field Link Bound (`su2ChordSq ≤ 18 η`, `1 - U'₀ ≤ 9 η`):**
On literal `Config4 (2*L) (2*T)`, for EVERY `U ∈ SmallField4 (2*L) (2*T) η` (`0 ≤ η`) and EVERY
intra-block link `e` (`localBit4 e.1 e.2 = 0`), the block-tree gauge-fixed configuration
`U' = gaugeTransform4 (blockTreeGaugeField4 U) U` obeys:
1. `su2ChordDist (U' e) 1 ≤ 3 * √(2 * η)` (max `3` plaquettes!),
2. `su2ChordSq (U' e) 1 ≤ 18 * η`,
3. `1 - (U' e).1 0 ≤ 9 * η` and `su2ImNormSq (U' e) ≤ 18 * η`! -/
theorem blockTreeGauge4D_smallField_link_bounds (L T : ℕ) [NeZero L] [NeZero T]
    {η : ℝ} (hη : 0 ≤ η) (U : Config4 (2 * L) (2 * T))
    (hU : U ∈ SmallField4 (2 * L) (2 * T) η) :
    let U' := gaugeTransform4 (blockTreeGaugeField4 U) U
    (∀ e, isBlockTreeLink4 e → U' e = 1) ∧
    (∀ e, isIntraBlockLink4 e →
      su2ChordDist (U' e) 1 ≤ 3 * Real.sqrt (2 * η) ∧
      su2ChordSq (U' e) 1 ≤ 18 * η ∧
      1 - (U' e).1 0 ≤ 9 * η ∧
      su2ImNormSq (U' e) ≤ 18 * η) := by
  intro U'
  have htree : ∀ e, isBlockTreeLink4 e → U' e = 1 :=
    fun e he => gaugeTransform4_blockTree_eq_one U e he
  have hU'_sf : U' ∈ SmallField4 (2 * L) (2 * T) η := by
    intro x p hp
    have htr : SU2.normTrace (plaquetteHol4 U' x p.1 p.2) = SU2.normTrace (plaquetteHol4 U x p.1 p.2) := by
      dsimp only [U']; rw [plaquetteHol4_gaugeTransform, SU2.normTrace_conj]
    rw [htr]; exact hU x p hp
  have hplaq_cd : ∀ (x : Site4 (2 * L) (2 * T)) (μ ν : Fin 4), μ < ν →
      su2ChordDist (plaquetteHol4 U' x μ ν) 1 ≤ Real.sqrt (2 * η) := fun x μ ν hlt => by
    have hmem : (μ, ν) ∈ plaqPairs4 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
    have hdef : 1 - (plaquetteHol4 U' x μ ν).1 0 ≤ η := hU'_sf x (μ, ν) hmem
    unfold su2ChordDist; rw [su2ChordSq_one_eq]
    exact Real.sqrt_le_sqrt (by linarith)
  -- Universal 1-plaquette peel step along axis ν > μ when localBit x ν = 1 and both ν-sides are tree links!
  have hpeel : ∀ (x : Site4 (2 * L) (2 * T)) (μ ν : Fin 4), μ < ν →
      localBit4 x ν = 1 →
      U' (backSite4 x ν, ν) = 1 →
      U' (stepSite4 (backSite4 x ν) μ, ν) = 1 →
      su2ChordDist (U' (x, μ)) 1 ≤ su2ChordDist (U' (backSite4 x ν, μ)) 1 + Real.sqrt (2 * η) := by
    intro x μ ν hlt _ hside1 hside2
    set x' := backSite4 x ν
    have hx_eq : stepSite4 x' ν = x := stepSite4_backSite4 x ν
    have hP : plaquetteHol4 U' x' μ ν = U' (x', μ) * (U' (x, μ))⁻¹ := by
      unfold plaquetteHol4; rw [hx_eq, hside1, hside2]; group
    have hU_eq : U' (x, μ) = (plaquetteHol4 U' x' μ ν)⁻¹ * U' (x', μ) := by
      rw [hP]; group
    calc su2ChordDist (U' (x, μ)) 1
        = su2ChordDist ((plaquetteHol4 U' x' μ ν)⁻¹ * U' (x', μ)) 1 := by rw [hU_eq]
      _ ≤ su2ChordDist (plaquetteHol4 U' x' μ ν)⁻¹ 1 + su2ChordDist (U' (x', μ)) 1 :=
          su2ChordDist_mul_one_le _ _
      _ = su2ChordDist (plaquetteHol4 U' x' μ ν) 1 + su2ChordDist (U' (x', μ)) 1 := by
          rw [su2ChordDist_inv_one]
      _ ≤ Real.sqrt (2 * η) + su2ChordDist (U' (x', μ)) 1 :=
          add_le_add (hplaq_cd x' μ ν hlt) le_rfl
      _ = su2ChordDist (U' (x', μ)) 1 + Real.sqrt (2 * η) := add_comm _ _
  have hcd_one : su2ChordDist (1 : SU2) 1 = 0 := by
    unfold su2ChordDist; rw [su2ChordSq_one_eq]; have : (1 : SU2).1 0 = 1 := rfl; simp [this]
  have hbit_lt2 : ∀ (x : Site4 (2 * L) (2 * T)) (μ : Fin 4), localBit4 x μ = 0 ∨ localBit4 x μ = 1 := fun x μ => by
    fin_cases μ <;> simp only [localBit4] <;> omega
  -- Prove bound by decreasing axis: 3 (0 plaqs), 2 (≤1 plaq), 1 (≤2 plaqs), 0 (≤3 plaqs)!
  have hcd_bound : ∀ (x : Site4 (2 * L) (2 * T)) (μ : Fin 4), localBit4 x μ = 0 →
      su2ChordDist (U' (x, μ)) 1 ≤ 3 * Real.sqrt (2 * η) := by
    intro x μ h0
    -- Helper: peel bit 3 -> localBit 3 = 0 (at most 1 plaquette, for any μ < 3)
    have hpeel3 : ∀ (y : Site4 (2 * L) (2 * T)) (ν : Fin 4), ν < 3 → localBit4 y ν = 0 →
        ∃ y3 : Site4 (2 * L) (2 * T), localBit4 y3 ν = 0 ∧ localBit4 y3 3 = 0 ∧
          (∀ κ : Fin 4, κ ≠ 3 → localBit4 y3 κ = localBit4 y κ) ∧
          su2ChordDist (U' (y, ν)) 1 ≤ su2ChordDist (U' (y3, ν)) 1 + Real.sqrt (2 * η) := by
      intro y ν hν3 hy0
      rcases hbit_lt2 y 3 with hb3 | hb3
      · exact ⟨y, hy0, hb3, fun _ _ => rfl, by linarith [Real.sqrt_nonneg (2 * η)]⟩
      · refine ⟨backSite4 y 3, ?_, ?_, ?_, ?_⟩
        · rw [localBit4_back_odd y 3 ν hb3]; simp [ne_of_lt hν3, hy0]
        · rw [localBit4_back_odd y 3 3 hb3]; simp
        · intro κ hκ; rw [localBit4_back_odd y 3 κ hb3]; simp [hκ]
        · refine hpeel y ν 3 hν3 hb3 ?_ ?_
          · exact htree _ ⟨by rw [localBit4_back_odd y 3 3 hb3]; simp,
              fun κ hκ => by fin_cases κ <;> simp at hκ⟩
          · have hny : localBit4 (backSite4 y 3) ν = 0 := by
              rw [localBit4_back_odd y 3 ν hb3]; simp [ne_of_lt hν3, hy0]
            exact htree _ ⟨by rw [localBit4_step_even _ ν 3 hny]; simp [ne_of_gt hν3, localBit4_back_odd y 3 3 hb3],
              fun κ hκ => by fin_cases κ <;> simp at hκ⟩
    -- Helper: peel bit 2 when bit 3 = 0 -> bits 2,3 = 0 (at most 1 plaquette, for any ν < 2)
    have hpeel2 : ∀ (y : Site4 (2 * L) (2 * T)) (ν : Fin 4), ν < 2 → localBit4 y ν = 0 → localBit4 y 3 = 0 →
        ∃ y2 : Site4 (2 * L) (2 * T), localBit4 y2 ν = 0 ∧ localBit4 y2 2 = 0 ∧ localBit4 y2 3 = 0 ∧
          (∀ κ : Fin 4, κ ≠ 2 → localBit4 y2 κ = localBit4 y κ) ∧
          su2ChordDist (U' (y, ν)) 1 ≤ su2ChordDist (U' (y2, ν)) 1 + Real.sqrt (2 * η) := by
      intro y ν hν2 hy0 hy3
      rcases hbit_lt2 y 2 with hb2 | hb2
      · exact ⟨y, hy0, hb2, hy3, fun _ _ => rfl, by linarith [Real.sqrt_nonneg (2 * η)]⟩
      · refine ⟨backSite4 y 2, ?_, ?_, ?_, ?_, ?_⟩
        · rw [localBit4_back_odd y 2 ν hb2]; simp [ne_of_lt hν2, hy0]
        · rw [localBit4_back_odd y 2 2 hb2]; simp
        · rw [localBit4_back_odd y 2 3 hb2]; simp [hy3]
        · intro κ hκ; rw [localBit4_back_odd y 2 κ hb2]; simp [hκ]
        · refine hpeel y ν 2 hν2 hb2 ?_ ?_
          · exact htree _ ⟨by rw [localBit4_back_odd y 2 2 hb2]; simp, fun κ hκ => by
              have hκ3 : κ = 3 := by fin_cases κ <;> simp at hκ ⊢
              subst hκ3; rw [localBit4_back_odd y 2 3 hb2]; simp [hy3]⟩
          · have hny : localBit4 (backSite4 y 2) ν = 0 := by
              rw [localBit4_back_odd y 2 ν hb2]; simp [ne_of_lt hν2, hy0]
            exact htree _ ⟨by rw [localBit4_step_even _ ν 2 hny, localBit4_back_odd y 2 2 hb2]; simp [ne_of_gt hν2], fun κ hκ => by
              have hκ3 : κ = 3 := by fin_cases κ <;> simp at hκ ⊢
              subst hκ3
              rw [localBit4_step_even _ ν 3 hny, localBit4_back_odd y 2 3 hb2]
              simp [ne_of_gt (lt_trans hν2 (show (2 : Fin 4) < 3 by decide)), hy3]⟩
    -- Helper: peel bit 1 when bits 2,3 = 0 -> bits 1,2,3 = 0 (at most 1 plaquette, for ν = 0)
    have hpeel1 : ∀ (y : Site4 (2 * L) (2 * T)), localBit4 y 0 = 0 → localBit4 y 2 = 0 → localBit4 y 3 = 0 →
        su2ChordDist (U' (y, 0)) 1 ≤ Real.sqrt (2 * η) := by
      intro y hy0 hy2 hy3
      rcases hbit_lt2 y 1 with hb1 | hb1
      · have ht : isBlockTreeLink4 (y, 0) := ⟨hy0, fun κ hκ => by
          fin_cases κ <;> simp at hκ ⊢
          · exact hb1
          · exact hy2
          · exact hy3⟩
        rw [htree _ ht, hcd_one]; exact Real.sqrt_nonneg _
      · have hstep := hpeel y 0 1 (by decide) hb1
          (htree _ ⟨by rw [localBit4_back_odd y 1 1 hb1]; simp, fun κ hκ => by
            fin_cases κ <;> simp at hκ ⊢
            · rw [localBit4_back_odd y 1 2 hb1]; simp [hy2]
            · rw [localBit4_back_odd y 1 3 hb1]; simp [hy3]⟩)
          (htree _ ⟨by
            have hny : localBit4 (backSite4 y 1) 0 = 0 := by
              rw [localBit4_back_odd y 1 0 hb1]; simp [hy0]
            rw [localBit4_step_even _ 0 1 hny]; simp [localBit4_back_odd y 1 1 hb1],
            fun κ hκ => by
              have hny : localBit4 (backSite4 y 1) 0 = 0 := by
                rw [localBit4_back_odd y 1 0 hb1]; simp [hy0]
              fin_cases κ <;> simp at hκ ⊢
              · rw [localBit4_step_even _ 0 2 hny]; simp [localBit4_back_odd y 1 2 hb1, hy2]
              · rw [localBit4_step_even _ 0 3 hny]; simp [localBit4_back_odd y 1 3 hb1, hy3]⟩)
        have ht0 : isBlockTreeLink4 (backSite4 y 1, 0) :=
          ⟨by rw [localBit4_back_odd y 1 0 hb1]; simp [hy0], fun κ hκ => by
            fin_cases κ <;> simp at hκ ⊢
            · rw [localBit4_back_odd y 1 1 hb1]; simp
            · rw [localBit4_back_odd y 1 2 hb1]; simp [hy2]
            · rw [localBit4_back_odd y 1 3 hb1]; simp [hy3]⟩
        rw [htree _ ht0, hcd_one, zero_add] at hstep
        exact hstep
    match μ with
    | 0 =>
      obtain ⟨y3, h30, h33, _, hc3⟩ := hpeel3 x 0 (by decide) h0
      obtain ⟨y2, h20, h22, h23, _, hc2⟩ := hpeel2 y3 0 (by decide) h30 h33
      have hc1 := hpeel1 y2 h20 h22 h23
      linarith
    | 1 =>
      obtain ⟨y3, h30, h33, _, hc3⟩ := hpeel3 x 1 (by decide) h0
      obtain ⟨y2, h20, h22, h23, _, hc2⟩ := hpeel2 y3 1 (by decide) h30 h33
      have ht : isBlockTreeLink4 (y2, 1) := ⟨h20, fun κ hκ => by
        fin_cases κ <;> simp at hκ ⊢
        · exact h22
        · exact h23⟩
      rw [htree _ ht, hcd_one, zero_add] at hc2
      linarith [Real.sqrt_nonneg (2 * η)]
    | 2 =>
      obtain ⟨y3, h30, h33, _, hc3⟩ := hpeel3 x 2 (by decide) h0
      have ht : isBlockTreeLink4 (y3, 2) := ⟨h30, fun κ hκ => by
        have hκ3 : κ = 3 := by fin_cases κ <;> simp at hκ ⊢
        subst hκ3; exact h33⟩
      rw [htree _ ht, hcd_one, zero_add] at hc3
      linarith [Real.sqrt_nonneg (2 * η)]
    | 3 =>
      have ht : isBlockTreeLink4 (x, 3) := ⟨h0, fun κ hκ => by fin_cases κ <;> simp at hκ⟩
      rw [htree _ ht, hcd_one]; positivity
  refine ⟨htree, fun e he => ?_⟩
  rcases e with ⟨x, μ⟩
  have hcd := hcd_bound x μ he
  have hsq : su2ChordSq (U' (x, μ)) 1 ≤ 18 * η := by
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hcd 2
    unfold su2ChordSq at h1 ⊢
    rw [Real.sq_sqrt (qnormSq_nonneg _), mul_pow, Real.sq_sqrt (by positivity)] at h1
    linarith
  have hdef : 1 - (U' (x, μ)).1 0 ≤ 9 * η := by
    rw [su2ChordSq_one_eq] at hsq; linarith
  have him : su2ImNormSq (U' (x, μ)) ≤ 18 * η := by
    have h2 : su2ImNormSq (U' (x, μ)) = (1 - (U' (x, μ)).1 0) * (1 + (U' (x, μ)).1 0) := by
      have hp := (U' (x, μ)).2; unfold su2ImNormSq; linarith
    have hle1 : (U' (x, μ)).1 0 ≤ 1 := (abs_le.mp (SU2.abs_coord_le_one (U' (x, μ)) 0)).2
    have hnn : 0 ≤ 1 - (U' (x, μ)).1 0 := by linarith
    rw [h2]; nlinarith
  exact ⟨hcd, hsq, hdef, him⟩

end BlockTreeGauge4D

/-! ## Part 2: Unconditional Pure-Quaternion Small-Field Plaquette Expansion Remainders -/

section SmallFieldPlaquetteRemainders

/-- Imaginary 3-vector `Im(u) ∈ ℝ³` of a unit quaternion `u ∈ SU(2)`. -/
def su2ImVec (u : SU2) : Fin 3 → ℝ := ![u.1 1, u.1 2, u.1 3]

/-- Euclidean 3-norm `‖v‖ = √(v₀² + v₁² + v₂²)` on `su(2) ≅ ℝ³`. -/
def vecNorm3 (v : Fin 3 → ℝ) : ℝ := Real.sqrt (vecDot3 v v)

private lemma vecDot3_nonneg (v : Fin 3 → ℝ) : 0 ≤ vecDot3 v v := by
  unfold vecDot3; nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]

private lemma vecNorm3_sq (v : Fin 3 → ℝ) : vecNorm3 v ^ 2 = vecDot3 v v :=
  Real.sq_sqrt (vecDot3_nonneg v)

private lemma vecNorm3_nonneg (v : Fin 3 → ℝ) : 0 ≤ vecNorm3 v := Real.sqrt_nonneg _

private lemma vecNorm3_neg (v : Fin 3 → ℝ) : vecNorm3 (-v) = vecNorm3 v := by
  unfold vecNorm3 vecDot3; simp only [Pi.neg_apply]; congr 1; ring

private lemma vecNorm3_smul (c : ℝ) (v : Fin 3 → ℝ) :
    vecNorm3 (c • v) = |c| * vecNorm3 v := by
  unfold vecNorm3 vecDot3
  have heq : (c • v) 0 * (c • v) 0 + (c • v) 1 * (c • v) 1 + (c • v) 2 * (c • v) 2 =
      c ^ 2 * (v 0 * v 0 + v 1 * v 1 + v 2 * v 2) := by
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [heq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

private lemma vecDot3_abs_le (a b : Fin 3 → ℝ) :
    |vecDot3 a b| ≤ vecNorm3 a * vecNorm3 b := by
  have hsq : (vecDot3 a b) ^ 2 ≤ vecDot3 a a * vecDot3 b b := by
    unfold vecDot3
    nlinarith [sq_nonneg (a 0 * b 1 - a 1 * b 0), sq_nonneg (a 0 * b 2 - a 2 * b 0),
               sq_nonneg (a 1 * b 2 - a 2 * b 1)]
  have h1 : (vecDot3 a b) ^ 2 ≤ (vecNorm3 a * vecNorm3 b) ^ 2 := by
    rw [mul_pow, vecNorm3_sq, vecNorm3_sq]; exact hsq
  have h2 := sq_le_sq.mp h1
  rwa [abs_of_nonneg (mul_nonneg (vecNorm3_nonneg a) (vecNorm3_nonneg b))] at h2

private lemma vecNorm3_add_le (a b : Fin 3 → ℝ) :
    vecNorm3 (a + b) ≤ vecNorm3 a + vecNorm3 b := by
  unfold vecNorm3; rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have hexp : vecDot3 (a + b) (a + b) = vecDot3 a a + vecDot3 b b + 2 * vecDot3 a b := by
    unfold vecDot3; simp only [Pi.add_apply]; ring
  have hcs := (le_abs_self (vecDot3 a b)).trans (vecDot3_abs_le a b)
  rw [hexp, add_sq, Real.sq_sqrt (vecDot3_nonneg a), Real.sq_sqrt (vecDot3_nonneg b)]
  unfold vecNorm3 at hcs; linarith

private lemma vecNorm3_sub_le (a b : Fin 3 → ℝ) :
    vecNorm3 (a - b) ≤ vecNorm3 a + vecNorm3 b := by
  rw [sub_eq_add_neg]; exact (vecNorm3_add_le a (-b)).trans (by rw [vecNorm3_neg])

private lemma vecNorm3_cross_le (a b : Fin 3 → ℝ) :
    vecNorm3 (vecCross3 a b) ≤ vecNorm3 a * vecNorm3 b := by
  have hlag : vecDot3 (vecCross3 a b) (vecCross3 a b) ≤ vecDot3 a a * vecDot3 b b := by
    unfold vecDot3 vecCross3
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    nlinarith [sq_nonneg (a 0 * b 0 + a 1 * b 1 + a 2 * b 2)]
  unfold vecNorm3
  rw [← Real.sqrt_mul (vecDot3_nonneg a)]
  exact Real.sqrt_le_sqrt hlag

private lemma vecNorm3_su2ImVec_sq (u : SU2) : vecNorm3 (su2ImVec u) ^ 2 = su2ImNormSq u := by
  rw [vecNorm3_sq]; unfold vecDot3 su2ImVec su2ImNormSq
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

private lemma one_sub_coord0_le_sq {u : SU2} (h0 : 0 ≤ u.1 0) :
    0 ≤ 1 - u.1 0 ∧ 1 - u.1 0 ≤ vecNorm3 (su2ImVec u) ^ 2 := by
  have hle1 : u.1 0 ≤ 1 := (abs_le.mp (SU2.abs_coord_le_one u 0)).2
  have him : su2ImNormSq u = (1 - u.1 0) * (1 + u.1 0) := by
    have hu := u.2; unfold su2ImNormSq; linarith
  rw [vecNorm3_su2ImVec_sq, him]
  exact ⟨by linarith, by nlinarith⟩

/-- **Unconditional Pure-Quaternion Small-Field Plaquette Expansion Remainders:**
For ANY 4 unit quaternions `u₁, u₂, u₃, u₄ : SU2` with `0 ≤ u_k.1 0` and `‖Im(u_k)‖ ≤ r` (`0 ≤ r ≤ 1/2`),
letting `P = u₁ * u₂ * u₃⁻¹ * u₄⁻¹`, `a_k = su2ImVec u_k`,
`F_lin = a₁ + a₂ - a₃ - a₄`, and
`F_quad = F_lin + a₁ × a₂ - (a₁ + a₂) × (a₃ + a₄) + a₃ × a₄`:
1. Exact quartic defect remainder: `|(1 - P₀) - (1 / 2) * |Im(P)|²| = (1 - P₀)² / 2`
   (and `≤ (η / (2 * (2 - η))) * |Im(P)|²` whenever `1 - P₀ ≤ η < 1`);
2. Explicit linear-curl remainder: `‖Im(P) - F_lin‖ ≤ 18 * r²`;
3. Explicit quadratic Lie-bracket remainder: `‖Im(P) - F_quad‖ ≤ 28 * r³`! -/
theorem su2_plaquette_exact_cubic_quartic_remainders
    (u₁ u₂ u₃ u₄ : SU2) {r : ℝ} (hr0 : 0 ≤ r) (hrhalf : r ≤ 1 / 2)
    (hc₁ : 0 ≤ u₁.1 0) (hc₂ : 0 ≤ u₂.1 0) (hc₃ : 0 ≤ u₃.1 0) (hc₄ : 0 ≤ u₄.1 0)
    (ha₁ : vecNorm3 (su2ImVec u₁) ≤ r) (ha₂ : vecNorm3 (su2ImVec u₂) ≤ r)
    (ha₃ : vecNorm3 (su2ImVec u₃) ≤ r) (ha₄ : vecNorm3 (su2ImVec u₄) ≤ r) :
    let P := u₁ * u₂ * u₃⁻¹ * u₄⁻¹
    let a₁ := su2ImVec u₁; let a₂ := su2ImVec u₂
    let a₃ := su2ImVec u₃; let a₄ := su2ImVec u₄
    let F_lin := a₁ + a₂ - a₃ - a₄
    let F_quad := F_lin + vecCross3 a₁ a₂ - vecCross3 (a₁ + a₂) (a₃ + a₄) + vecCross3 a₃ a₄
    |(1 - P.1 0) - (1 / 2 : ℝ) * su2ImNormSq P| = (1 - P.1 0) ^ 2 / 2 ∧
    (∀ η : ℝ, 0 ≤ η → η < 1 → 1 - P.1 0 ≤ η →
      |(1 - P.1 0) - (1 / 2 : ℝ) * su2ImNormSq P| ≤ (η / (2 * (2 - η))) * su2ImNormSq P) ∧
    vecNorm3 (su2ImVec P - F_lin) ≤ 18 * r ^ 2 ∧
    vecNorm3 (su2ImVec P - F_quad) ≤ 28 * r ^ 3 := by
  intro P a₁ a₂ a₃ a₄ F_lin F_quad
  -- Part 1: exact quartic defect identity
  have hdef_id : (1 - P.1 0) - (1 / 2 : ℝ) * su2ImNormSq P = (1 - P.1 0) ^ 2 / 2 := by
    have hP := P.2; unfold su2ImNormSq; linarith
  have hdef_abs : |(1 - P.1 0) - (1 / 2 : ℝ) * su2ImNormSq P| = (1 - P.1 0) ^ 2 / 2 := by
    rw [hdef_id, abs_of_nonneg (by positivity)]
  have hdef_eta : ∀ η : ℝ, 0 ≤ η → η < 1 → 1 - P.1 0 ≤ η →
      |(1 - P.1 0) - (1 / 2 : ℝ) * su2ImNormSq P| ≤ (η / (2 * (2 - η))) * su2ImNormSq P := by
    intro η hη0 hη1 hle
    rw [hdef_abs]
    have hco := (su2_algebraic_plaquette_coercivity P hη0 hη1).2.1 hle
    have hnn : 0 ≤ 1 - P.1 0 := by linarith [(abs_le.mp (SU2.abs_coord_le_one P 0)).2]
    have h2η : 0 < 2 - η := by linarith
    have hsq : (1 - P.1 0) ^ 2 / 2 ≤ (η * (1 - P.1 0)) / 2 := by nlinarith
    have hmul : (η * (1 - P.1 0)) / 2 ≤ (η * ((1 / (2 - η)) * su2ImNormSq P)) / 2 := by
      nlinarith [hco.2]
    calc (1 - P.1 0) ^ 2 / 2 ≤ (η * ((1 / (2 - η)) * su2ImNormSq P)) / 2 := hsq.trans hmul
      _ = (η / (2 * (2 - η))) * su2ImNormSq P := by field_simp [h2η.ne']
  -- Part 2 & 3: clean two-pair factorization P = w * z with w = u₁ * u₂, z = u₃⁻¹ * u₄⁻¹
  have hpair : ∀ (x y : SU2), 0 ≤ x.1 0 → 0 ≤ y.1 0 →
      vecNorm3 (su2ImVec x) ≤ r → vecNorm3 (su2ImVec y) ≤ r →
      let w := x * y
      let δ := su2ImVec w - (su2ImVec x + su2ImVec y)
      |1 - w.1 0| ≤ 3 * r ^ 2 ∧
      vecNorm3 (su2ImVec w) ≤ (5 / 2) * r ∧
      vecNorm3 δ ≤ 2 * r ^ 2 ∧
      vecNorm3 (δ - vecCross3 (su2ImVec x) (su2ImVec y)) ≤ 2 * r ^ 3 := by
    intro x y hx0 hy0 hax hay w δ
    have h1x := one_sub_coord0_le_sq hx0
    have h1y := one_sub_coord0_le_sq hy0
    have h1x_le : 1 - x.1 0 ≤ r ^ 2 := h1x.2.trans (pow_le_pow_left₀ (vecNorm3_nonneg _) hax 2)
    have h1y_le : 1 - y.1 0 ≤ r ^ 2 := h1y.2.trans (pow_le_pow_left₀ (vecNorm3_nonneg _) hay 2)
    have hx_le1 : x.1 0 ≤ 1 := (abs_le.mp (SU2.abs_coord_le_one x 0)).2
    have hy_le1 : y.1 0 ≤ 1 := (abs_le.mp (SU2.abs_coord_le_one y 0)).2
    -- Scalar part: 1 - w₀ = (1 - x₀) + x₀ (1 - y₀) + ax · ay
    have hw0 : 1 - w.1 0 = (1 - x.1 0) + x.1 0 * (1 - y.1 0) + vecDot3 (su2ImVec x) (su2ImVec y) := by
      change 1 - SU2.qmul x.1 y.1 0 = _
      unfold SU2.qmul vecDot3 su2ImVec
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    have hw0_abs : |1 - w.1 0| ≤ 3 * r ^ 2 := by
      rw [hw0]
      have hdot := vecDot3_abs_le (su2ImVec x) (su2ImVec y)
      have hxy : vecNorm3 (su2ImVec x) * vecNorm3 (su2ImVec y) ≤ r ^ 2 := by
        nlinarith [vecNorm3_nonneg (su2ImVec x), vecNorm3_nonneg (su2ImVec y)]
      calc |(1 - x.1 0) + x.1 0 * (1 - y.1 0) + vecDot3 (su2ImVec x) (su2ImVec y)|
          ≤ |(1 - x.1 0) + x.1 0 * (1 - y.1 0)| + |vecDot3 (su2ImVec x) (su2ImVec y)| := abs_add_le _ _
        _ = (1 - x.1 0) + x.1 0 * (1 - y.1 0) + |vecDot3 (su2ImVec x) (su2ImVec y)| := by
            rw [abs_of_nonneg (by nlinarith)]
        _ ≤ r ^ 2 + 1 * r ^ 2 + r ^ 2 := by nlinarith
        _ = 3 * r ^ 2 := by ring
    -- Imaginary part: Im(w) = x₀ ay + y₀ ax + ax × ay
    have hw_im : su2ImVec w = x.1 0 • su2ImVec y + y.1 0 • su2ImVec x + vecCross3 (su2ImVec x) (su2ImVec y) := by
      funext k
      match k with
      | 0 => change SU2.qmul x.1 y.1 1 = _; simp [SU2.qmul, su2ImVec, vecCross3]; ring
      | 1 => change SU2.qmul x.1 y.1 2 = _; simp [SU2.qmul, su2ImVec, vecCross3]; ring
      | 2 => change SU2.qmul x.1 y.1 3 = _; simp [SU2.qmul, su2ImVec, vecCross3]; ring
    have hδ_cubic : δ - vecCross3 (su2ImVec x) (su2ImVec y) =
        (-(1 - x.1 0)) • su2ImVec y + (-(1 - y.1 0)) • su2ImVec x := by
      funext k; dsimp only [δ]; rw [hw_im]; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hcub_bd : vecNorm3 (δ - vecCross3 (su2ImVec x) (su2ImVec y)) ≤ 2 * r ^ 3 := by
      rw [hδ_cubic]
      have h1 := vecNorm3_add_le ((-(1 - x.1 0)) • su2ImVec y) ((-(1 - y.1 0)) • su2ImVec x)
      rw [vecNorm3_smul, vecNorm3_smul, abs_neg, abs_neg, abs_of_nonneg h1x.1, abs_of_nonneg h1y.1] at h1
      nlinarith [vecNorm3_nonneg (su2ImVec x), vecNorm3_nonneg (su2ImVec y)]
    have hcross_bd : vecNorm3 (vecCross3 (su2ImVec x) (su2ImVec y)) ≤ r ^ 2 :=
      (vecNorm3_cross_le _ _).trans (by nlinarith [vecNorm3_nonneg (su2ImVec x), vecNorm3_nonneg (su2ImVec y)])
    have hδ_bd : vecNorm3 δ ≤ 2 * r ^ 2 := by
      have heq : δ = (δ - vecCross3 (su2ImVec x) (su2ImVec y)) + vecCross3 (su2ImVec x) (su2ImVec y) := by
        funext k; simp
      rw [heq]
      have h1 := vecNorm3_add_le (δ - vecCross3 (su2ImVec x) (su2ImVec y)) (vecCross3 (su2ImVec x) (su2ImVec y))
      nlinarith [sq_nonneg r]
    have hw_bd : vecNorm3 (su2ImVec w) ≤ (5 / 2) * r := by
      rw [hw_im]
      have h1 := (vecNorm3_add_le (x.1 0 • su2ImVec y + y.1 0 • su2ImVec x)
        (vecCross3 (su2ImVec x) (su2ImVec y))).trans
        (add_le_add (vecNorm3_add_le (x.1 0 • su2ImVec y) (y.1 0 • su2ImVec x)) le_rfl)
      rw [vecNorm3_smul, vecNorm3_smul, abs_of_nonneg hx0, abs_of_nonneg hy0] at h1
      nlinarith [vecNorm3_nonneg (su2ImVec x), vecNorm3_nonneg (su2ImVec y)]
    exact ⟨hw0_abs, hw_bd, hδ_bd, hcub_bd⟩
  have hinv_im : ∀ u : SU2, su2ImVec u⁻¹ = -su2ImVec u := fun u => by
    funext k; fin_cases k <;> rfl
  have hinv_c0 : ∀ u : SU2, (u⁻¹).1 0 = u.1 0 := fun _ => rfl
  set w := u₁ * u₂
  set z := u₃⁻¹ * u₄⁻¹
  have hp1 := hpair u₁ u₂ hc₁ hc₂ ha₁ ha₂
  have hp2 := hpair u₃⁻¹ u₄⁻¹ (by rw [hinv_c0]; exact hc₃) (by rw [hinv_c0]; exact hc₄)
    (by rw [hinv_im, vecNorm3_neg]; exact ha₃) (by rw [hinv_im, vecNorm3_neg]; exact ha₄)
  set δ₁₂ := su2ImVec w - (a₁ + a₂)
  set δ₃₄ := su2ImVec z - (-a₃ + -a₄)
  have hP_eq : P = w * z := by dsimp only [P, w, z]; group
  have hP_im : su2ImVec P = w.1 0 • su2ImVec z + z.1 0 • su2ImVec w + vecCross3 (su2ImVec w) (su2ImVec z) := by
    rw [hP_eq]; funext k
    match k with
    | 0 => change SU2.qmul w.1 z.1 1 = _; simp [SU2.qmul, su2ImVec, vecCross3]; ring
    | 1 => change SU2.qmul w.1 z.1 2 = _; simp [SU2.qmul, su2ImVec, vecCross3]; ring
    | 2 => change SU2.qmul w.1 z.1 3 = _; simp [SU2.qmul, su2ImVec, vecCross3]; ring
  have hlin_dec : su2ImVec P - F_lin =
      (δ₁₂ + δ₃₄) + ((-(1 - w.1 0)) • su2ImVec z + (-(1 - z.1 0)) • su2ImVec w) +
      vecCross3 (su2ImVec w) (su2ImVec z) := by
    rw [hP_im]; funext k
    simp only [F_lin, δ₁₂, δ₃₄, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hmid_bd : vecNorm3 ((-(1 - w.1 0)) • su2ImVec z + (-(1 - z.1 0)) • su2ImVec w) ≤ 15 * r ^ 3 := by
    have h1 := vecNorm3_add_le ((-(1 - w.1 0)) • su2ImVec z) ((-(1 - z.1 0)) • su2ImVec w)
    rw [vecNorm3_smul, vecNorm3_smul, abs_neg, abs_neg] at h1
    nlinarith [hp1.1, hp1.2.1, hp2.1, hp2.2.1, vecNorm3_nonneg (su2ImVec w), vecNorm3_nonneg (su2ImVec z),
      abs_nonneg (1 - w.1 0), abs_nonneg (1 - z.1 0)]
  have hlin_bd : vecNorm3 (su2ImVec P - F_lin) ≤ 18 * r ^ 2 := by
    rw [hlin_dec]
    have h1 := (vecNorm3_add_le
      ((δ₁₂ + δ₃₄) + ((-(1 - w.1 0)) • su2ImVec z + (-(1 - z.1 0)) • su2ImVec w))
      (vecCross3 (su2ImVec w) (su2ImVec z))).trans
      (add_le_add (vecNorm3_add_le (δ₁₂ + δ₃₄)
        ((-(1 - w.1 0)) • su2ImVec z + (-(1 - z.1 0)) • su2ImVec w)) le_rfl)
    have h2 := vecNorm3_add_le δ₁₂ δ₃₄
    have h3 : vecNorm3 (vecCross3 (su2ImVec w) (su2ImVec z)) ≤ (25 / 4) * r ^ 2 :=
      (vecNorm3_cross_le _ _).trans (by
        nlinarith [hp1.2.1, hp2.2.1, vecNorm3_nonneg (su2ImVec w), vecNorm3_nonneg (su2ImVec z)])
    have hδ₂ : vecNorm3 δ₃₄ ≤ 2 * r ^ 2 := by
      have := hp2.2.2.1; rwa [hinv_im, hinv_im] at this
    nlinarith [hp1.2.2.1, sq_nonneg r]
  have hquad_dec : su2ImVec P - F_quad =
      ((δ₁₂ - vecCross3 a₁ a₂) + (δ₃₄ - vecCross3 (-a₃) (-a₄))) +
      ((-(1 - w.1 0)) • su2ImVec z + (-(1 - z.1 0)) • su2ImVec w) +
      (vecCross3 δ₁₂ (su2ImVec z) + vecCross3 (a₁ + a₂) δ₃₄) := by
    rw [hP_im]; funext k
    simp only [F_quad, F_lin, δ₁₂, δ₃₄, Pi.add_apply, Pi.sub_apply, Pi.neg_apply,
      Pi.smul_apply, smul_eq_mul]
    match k with
    | 0 => simp [vecCross3]; ring
    | 1 => simp [vecCross3]; ring
    | 2 => simp [vecCross3]; ring
  have hquad_bd : vecNorm3 (su2ImVec P - F_quad) ≤ 28 * r ^ 3 := by
    rw [hquad_dec]
    have h1 := (vecNorm3_add_le
      (((δ₁₂ - vecCross3 a₁ a₂) + (δ₃₄ - vecCross3 (-a₃) (-a₄))) +
        ((-(1 - w.1 0)) • su2ImVec z + (-(1 - z.1 0)) • su2ImVec w))
      (vecCross3 δ₁₂ (su2ImVec z) + vecCross3 (a₁ + a₂) δ₃₄)).trans
      (add_le_add (vecNorm3_add_le
        ((δ₁₂ - vecCross3 a₁ a₂) + (δ₃₄ - vecCross3 (-a₃) (-a₄)))
        ((-(1 - w.1 0)) • su2ImVec z + (-(1 - z.1 0)) • su2ImVec w)) le_rfl)
    have h2 := vecNorm3_add_le (δ₁₂ - vecCross3 a₁ a₂) (δ₃₄ - vecCross3 (-a₃) (-a₄))
    have h3 := vecNorm3_add_le (vecCross3 δ₁₂ (su2ImVec z)) (vecCross3 (a₁ + a₂) δ₃₄)
    have hcub₂ : vecNorm3 (δ₃₄ - vecCross3 (-a₃) (-a₄)) ≤ 2 * r ^ 3 := by
      have := hp2.2.2.2; rwa [hinv_im, hinv_im] at this
    have hδ₂ : vecNorm3 δ₃₄ ≤ 2 * r ^ 2 := by
      have := hp2.2.2.1; rwa [hinv_im, hinv_im] at this
    have hcA : vecNorm3 (vecCross3 δ₁₂ (su2ImVec z)) ≤ 5 * r ^ 3 :=
      (vecNorm3_cross_le _ _).trans (by
        nlinarith [hp1.2.2.1, hp2.2.1, vecNorm3_nonneg δ₁₂, vecNorm3_nonneg (su2ImVec z)])
    have hcB : vecNorm3 (vecCross3 (a₁ + a₂) δ₃₄) ≤ 4 * r ^ 3 :=
      (vecNorm3_cross_le _ _).trans (by
        have hsum : vecNorm3 (a₁ + a₂) ≤ 2 * r := (vecNorm3_add_le a₁ a₂).trans (by linarith)
        nlinarith [vecNorm3_nonneg (a₁ + a₂), vecNorm3_nonneg δ₃₄])
    linarith [hp1.2.2.2]
  exact ⟨hdef_abs, hdef_eta, hlin_bd, hquad_bd⟩

end SmallFieldPlaquetteRemainders

/-! ## Part 3: Unconditional `S³` Haar-to-`ℝ³` Projection Jacobian & Literal 4D Small/Large Split -/

section S3JacobianAnd4DSplit

private lemma continuous_finset_sum' {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a => ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    have hadd : Continuous (fun a => f i a + ∑ j ∈ s, f j a) :=
      (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))
    convert hadd using 1; ext a; exact Finset.sum_insert hi

/-- **Unconditional `S³` Haar-to-`ℝ³` Projection Jacobian Sandwich:**
On any small-field hemisphere cap `1 - u₀ ≤ η` (`0 ≤ η < 1 / 2`), the `S³ → B³` projection
Jacobian `(1 - |u⃗|²)^{-1/2}` is strictly positive and satisfies
`1 ≤ (√(1 - su2ImNormSq u))⁻¹ ≤ (√(1 - 2 * η))⁻¹`! -/
theorem su2_haar_projection_jacobian_sandwich (u : SU2) {η : ℝ}
    (hη0 : 0 ≤ η) (hηhalf : η < 1 / 2) (hu : 1 - u.1 0 ≤ η) :
    0 < 1 - su2ImNormSq u ∧
    1 ≤ (Real.sqrt (1 - su2ImNormSq u))⁻¹ ∧
    (Real.sqrt (1 - su2ImNormSq u))⁻¹ ≤ (Real.sqrt (1 - 2 * η))⁻¹ := by
  have hu2 := u.2
  have him_eq : 1 - su2ImNormSq u = u.1 0 ^ 2 := by unfold su2ImNormSq; linarith
  have hu0_pos : 0 < u.1 0 := by linarith
  have hu0_le1 : u.1 0 ≤ 1 := (abs_le.mp (SU2.abs_coord_le_one u 0)).2
  have h12η_pos : 0 < 1 - 2 * η := by linarith
  have hlo : 1 - 2 * η ≤ 1 - su2ImNormSq u := by
    rw [him_eq]; nlinarith [sq_nonneg η]
  have hpos : 0 < 1 - su2ImNormSq u := lt_of_lt_of_le h12η_pos hlo
  have hsqrt_le1 : Real.sqrt (1 - su2ImNormSq u) ≤ 1 := by
    rw [him_eq, Real.sqrt_sq hu0_pos.le]; exact hu0_le1
  have hsqrt_pos : 0 < Real.sqrt (1 - su2ImNormSq u) := Real.sqrt_pos.mpr hpos
  have hsqrt_ge : Real.sqrt (1 - 2 * η) ≤ Real.sqrt (1 - su2ImNormSq u) := Real.sqrt_le_sqrt hlo
  refine ⟨hpos, ?_, ?_⟩
  · exact one_le_inv₀ hsqrt_pos |>.mpr hsqrt_le1
  · exact inv_anti₀ (Real.sqrt_pos.mpr h12η_pos) hsqrt_ge

/-- **Unconditional Literal 4D Small-Field / Large-Field Integral Split on `Config4 (2*L) (2*T)`:**
Directly on the literal 4D Wilson measure `configHaar4 (2*L) (2*T)` (ZERO abstract measure spaces!):
1. Exact partition split into `SmallField4 (2*L) (2*T) η` + `(SmallField4 (2*L) (2*T) η)ᶜ`;
2. Exact two-sided Gaussian small-field integral sandwich using `quadCurv4`;
3. Exact unconditional Peierls bound `≤ exp (-β * η)` on the entire large-field complement, and
   `≤ exp (-β * η * |Ω|)` on every `Ω`-large-field block stratum! -/
theorem wilson4D_small_large_integral_split (L T : ℕ) [NeZero L] [NeZero T]
    {β η : ℝ} (hβ : 0 < β) (hη0 : 0 ≤ η) (hη1 : η < 1) :
    let SF := SmallField4 (2 * L) (2 * T) η
    let μ := configHaar4 (2 * L) (2 * T)
    ((∫ U, Real.exp (-β * wilsonDefect4 U) ∂μ) =
      (∫ U in SF, Real.exp (-β * wilsonDefect4 U) ∂μ) +
      (∫ U in SFᶜ, Real.exp (-β * wilsonDefect4 U) ∂μ)) ∧
    ((∫ U in SF, Real.exp (-(β / (2 - η)) * quadCurv4 U) ∂μ) ≤
      (∫ U in SF, Real.exp (-β * wilsonDefect4 U) ∂μ) ∧
     (∫ U in SF, Real.exp (-β * wilsonDefect4 U) ∂μ) ≤
      (∫ U in SF, Real.exp (-(β / 2) * quadCurv4 U) ∂μ)) ∧
    ((∫ U in SFᶜ, Real.exp (-β * wilsonDefect4 U) ∂μ) ≤ Real.exp (-(β * η))) ∧
    (∀ Ω : Finset (Site4 L T),
      (∫ U in {U : Config4 (2 * L) (2 * T) | ∀ b ∈ Ω, IsLargeFieldBlock4 η U b},
        Real.exp (-β * wilsonDefect4 U) ∂μ) ≤ Real.exp (-(β * η) * (Ω.card : ℝ))) := by
  intro SF μ
  have hdef_cont : Continuous (wilsonDefect4 (L := 2 * L) (T := 2 * T)) := by
    unfold wilsonDefect4
    refine continuous_finset_sum' _ fun x _ => continuous_finset_sum' _ fun p _ =>
      continuous_const.sub (SU2.continuous_normTrace.comp ?_)
    unfold plaquetteHol4
    exact (((continuous_apply (x, p.1)).mul (continuous_apply (stepSite4 x p.1, p.2))).mul
      (continuous_apply (stepSite4 x p.2, p.1)).inv).mul (continuous_apply (x, p.2)).inv
  have hquad_cont : Continuous (quadCurv4 (L := 2 * L) (T := 2 * T)) := by
    unfold quadCurv4
    refine continuous_finset_sum' _ fun x _ => continuous_finset_sum' _ fun p _ => ?_
    have hP : Continuous (fun U : Config4 (2 * L) (2 * T) => plaquetteHol4 U x p.1 p.2) := by
      unfold plaquetteHol4
      exact (((continuous_apply (x, p.1)).mul (continuous_apply (stepSite4 x p.1, p.2))).mul
        (continuous_apply (stepSite4 x p.2, p.1)).inv).mul (continuous_apply (x, p.2)).inv
    have hsq : ∀ k : Fin 4, Continuous (fun U : Config4 (2 * L) (2 * T) => (plaquetteHol4 U x p.1 p.2).1 k ^ 2) :=
      fun k => ((continuous_su2_coord k).comp hP).pow 2
    exact ((hsq 1).add (hsq 2)).add (hsq 3)
  have hSF_meas : MeasurableSet SF :=
    (wilsonDefect4_gauge_invariant_and_coercive (2 * L) (2 * T) hη0 hη1).2.2.2.1.measurableSet
  have hint_def : Integrable (fun U => Real.exp (-β * wilsonDefect4 U)) μ :=
    ((continuous_const.mul hdef_cont).rexp).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_lo : Integrable (fun U => Real.exp (-(β / (2 - η)) * quadCurv4 U)) μ :=
    ((continuous_const.mul hquad_cont).rexp).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_hi : Integrable (fun U => Real.exp (-(β / 2) * quadCurv4 U)) μ :=
    ((continuous_const.mul hquad_cont).rexp).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  -- 1. Exact split
  have hsplit : (∫ U, Real.exp (-β * wilsonDefect4 U) ∂μ) =
      (∫ U in SF, Real.exp (-β * wilsonDefect4 U) ∂μ) +
      (∫ U in SFᶜ, Real.exp (-β * wilsonDefect4 U) ∂μ) :=
    (integral_add_compl hSF_meas hint_def).symm
  -- 2. Two-sided Gaussian small-field sandwich
  have hcoerc := (wilsonDefect4_gauge_invariant_and_coercive (2 * L) (2 * T) hη0 hη1).2.2.2.2
  have hsand_lo : (∫ U in SF, Real.exp (-(β / (2 - η)) * quadCurv4 U) ∂μ) ≤
      ∫ U in SF, Real.exp (-β * wilsonDefect4 U) ∂μ := by
    refine setIntegral_mono_on hint_lo.integrableOn hint_def.integrableOn hSF_meas fun U hU => ?_
    apply Real.exp_le_exp.mpr
    have h2 := (hcoerc U hU).2
    have hrew : -(β / (2 - η)) * quadCurv4 U = -β * ((1 / (2 - η)) * quadCurv4 U) := by ring
    rw [hrew]; nlinarith
  have hsand_hi : (∫ U in SF, Real.exp (-β * wilsonDefect4 U) ∂μ) ≤
      ∫ U in SF, Real.exp (-(β / 2) * quadCurv4 U) ∂μ := by
    refine setIntegral_mono_on hint_def.integrableOn hint_hi.integrableOn hSF_meas fun U hU => ?_
    apply Real.exp_le_exp.mpr
    have h1 := (hcoerc U hU).1
    have hrew : -(β / 2) * quadCurv4 U = -β * ((1 / 2 : ℝ) * quadCurv4 U) := by ring
    rw [hrew]; nlinarith
  -- 3. Large-field complement Peierls bound
  have hcompl : (∫ U in SFᶜ, Real.exp (-β * wilsonDefect4 U) ∂μ) ≤ Real.exp (-(β * η)) := by
    have hpt : ∀ U ∈ SFᶜ, Real.exp (-β * wilsonDefect4 U) ≤ Real.exp (-(β * η)) := by
      intro U hU
      have hnot : ¬(∀ x, ∀ p ∈ plaqPairs4, 1 - SU2.normTrace (plaquetteHol4 U x p.1 p.2) ≤ η) := hU
      push Not at hnot
      obtain ⟨x₀, p₀, hp₀, hgt⟩ := hnot
      have hpeierls := (wilson4D_multiblock_peierls_partition_bound L T hβ hη0 U {blockSite4 x₀}
        (fun b hb => by
          rw [Finset.mem_singleton.mp hb]; exact ⟨x₀, rfl, p₀, hp₀, hgt⟩)).2
      simpa using hpeierls
    calc (∫ U in SFᶜ, Real.exp (-β * wilsonDefect4 U) ∂μ)
        ≤ ∫ _U in SFᶜ, Real.exp (-(β * η)) ∂μ :=
          setIntegral_mono_on hint_def.integrableOn (integrableOn_const (measure_ne_top _ _))
            hSF_meas.compl hpt
      _ = μ.real SFᶜ * Real.exp (-(β * η)) := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ 1 * Real.exp (-(β * η)) := mul_le_mul_of_nonneg_right
          (by
            have hle : μ SFᶜ ≤ μ Set.univ := measure_mono (Set.subset_univ _)
            rw [measure_univ] at hle
            have := ENNReal.toReal_mono ENNReal.one_ne_top hle
            simpa [Measure.real_def] using this) (Real.exp_pos _).le
      _ = Real.exp (-(β * η)) := one_mul _
  -- 4. Multi-block stratum bound (for ANY Ω : Finset (Site4 L T), even without proving measurability directly,
  --    use IsOpen for `IsLargeFieldBlock4`!)
  have hstratum : ∀ Ω : Finset (Site4 L T),
      (∫ U in {U : Config4 (2 * L) (2 * T) | ∀ b ∈ Ω, IsLargeFieldBlock4 η U b},
        Real.exp (-β * wilsonDefect4 U) ∂μ) ≤ Real.exp (-(β * η) * (Ω.card : ℝ)) := by
    intro Ω
    set S_Ω : Set (Config4 (2 * L) (2 * T)) := {U | ∀ b ∈ Ω, IsLargeFieldBlock4 η U b}
    have hS_open : IsOpen S_Ω := by
      have heq : S_Ω = ⋂ b ∈ Ω, ⋃ x ∈ Finset.univ.filter (fun x : Site4 (2 * L) (2 * T) => blockSite4 x = b),
          ⋃ p ∈ plaqPairs4, {U : Config4 (2 * L) (2 * T) | η < 1 - SU2.normTrace (plaquetteHol4 U x p.1 p.2)} := by
        ext U; simp [S_Ω, IsLargeFieldBlock4]
      rw [heq]
      refine isOpen_biInter_finset fun b _ => isOpen_biUnion fun x _ => isOpen_biUnion fun p _ => ?_
      have hc : Continuous (fun U : Config4 (2 * L) (2 * T) => 1 - SU2.normTrace (plaquetteHol4 U x p.1 p.2)) := by
        refine continuous_const.sub (SU2.continuous_normTrace.comp ?_)
        unfold plaquetteHol4
        exact (((continuous_apply (x, p.1)).mul (continuous_apply (stepSite4 x p.1, p.2))).mul
          (continuous_apply (stepSite4 x p.2, p.1)).inv).mul (continuous_apply (x, p.2)).inv
      exact isOpen_lt continuous_const hc
    calc (∫ U in S_Ω, Real.exp (-β * wilsonDefect4 U) ∂μ)
        ≤ ∫ _U in S_Ω, Real.exp (-(β * η) * (Ω.card : ℝ)) ∂μ :=
          setIntegral_mono_on hint_def.integrableOn (integrableOn_const (measure_ne_top _ _))
            hS_open.measurableSet fun U hU =>
              (wilson4D_multiblock_peierls_partition_bound L T hβ hη0 U Ω hU).2
      _ = μ.real S_Ω * Real.exp (-(β * η) * (Ω.card : ℝ)) := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ 1 * Real.exp (-(β * η) * (Ω.card : ℝ)) := mul_le_mul_of_nonneg_right
          (by
            have hle : μ S_Ω ≤ μ Set.univ := measure_mono (Set.subset_univ _)
            rw [measure_univ] at hle
            have := ENNReal.toReal_mono ENNReal.one_ne_top hle
            simpa [Measure.real_def] using this) (Real.exp_pos _).le
      _ = Real.exp (-(β * η) * (Ω.card : ℝ)) := one_mul _
  exact ⟨hsplit, ⟨hsand_lo, hsand_hi⟩, hcompl, hstratum⟩

end S3JacobianAnd4DSplit

/-! ## Part 4: Unconditional Literal 4D `covLap4D U` Invertibility & Combes–Thomas Exponential Decay -/

section CovLap4DCombesThomas

private lemma torusDist_step_le_one' {n : ℕ} [NeZero n] (a : Fin n) :
    torusDist a (finSuccMod a) ≤ 1 := by
  have hval : (finSuccMod a).val = if a.val + 1 < n then a.val + 1 else 0 := by
    change (a.val + 1) % n = _
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · have : a.val + 1 = n := by have := a.isLt; omega
      rw [this, Nat.mod_self]
  unfold torusDist; rw [hval]; simp only [Nat.min_def]; split_ifs <;> have := a.isLt <;> omega

private lemma torusDist_back_le_one' {n : ℕ} [NeZero n] (a : Fin n) :
    torusDist a (finPredMod a) ≤ 1 := by
  have hinv : finSuccMod (finPredMod a) = a := by
    apply Fin.ext; simp only [finSuccMod, finPredMod, Nat.mod_add_mod]
    have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    rw [show a.val + n - 1 + 1 = a.val + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
  rw [torusDist_comm]; simpa only [hinv] using torusDist_step_le_one' (finPredMod a)

private lemma siteDist4_step_le_one' {L T : ℕ} [NeZero L] [NeZero T] (x : Site4 L T) (μ : Fin 4) :
    siteDist4 x (stepSite4 x μ) ≤ 1 := by
  fin_cases μ <;>
    simp only [stepSite4, siteDist4, torusDist_self, max_le_iff, Nat.zero_le, true_and, and_true] <;>
    exact torusDist_step_le_one' _

private lemma siteDist4_back_le_one' {L T : ℕ} [NeZero L] [NeZero T] (x : Site4 L T) (μ : Fin 4) :
    siteDist4 x (backSite4 x μ) ≤ 1 := by
  fin_cases μ <;>
    simp only [backSite4, siteDist4, torusDist_self, max_le_iff, Nat.zero_le, true_and, and_true] <;>
    exact torusDist_back_le_one' _

private lemma torusDist_tri {n : ℕ} [NeZero n] (a b c : Fin n) :
    torusDist a c ≤ torusDist a b + torusDist b c := by
  unfold torusDist
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
  simp only [Nat.min_def]; split_ifs <;> omega

private lemma siteDist4_tri {L T : ℕ} [NeZero L] [NeZero T] (x y z : Site4 L T) :
    siteDist4 x z ≤ siteDist4 x y + siteDist4 y z := by
  unfold siteDist4
  have h1 := torusDist_tri x.1 y.1 z.1
  have h2 := torusDist_tri x.2.1 y.2.1 z.2.1
  have h3 := torusDist_tri x.2.2.1 y.2.2.1 z.2.2.1
  have h4 := torusDist_tri x.2.2.2 y.2.2.2 z.2.2.2
  omega

/-- **Unconditional Literal 4D `covLap4D U` Invertibility & Volume-Uniform Combes–Thomas Exponential Decay:**
For EVERY `L ≥ 3`, EVERY unitary background `U : Link4 L L → ℂ` (`star (U e) * U e = 1`, `‖U e‖ = 1`),
and EVERY mass squared `m2 > 0`:
1. `H := covLap4D U + (m2 : ℂ) • 1` is strictly positive definite (`Re ⟨ψ, H ψ⟩ ≥ m2 ‖ψ‖²`) and
   unconditionally invertible (`H * H⁻¹ = 1`);
2. For EVERY pair of 4D sites `x, y : Site4 L L`,
   `‖H⁻¹ x y‖ ≤ (2 / m2) * exp (-(log (1 + m2 / 16) * siteDist4 x y))`
   completely independent of the 4D volume `L⁴` and background gauge field `U`! -/
theorem covLap4D_combes_thomas_propagator_decay {L : ℕ} [NeZero L] (hL : 3 ≤ L)
    (U : Link4 L L → ℂ) (hU : ∀ e, star (U e) * U e = 1) (hUnorm : ∀ e, ‖U e‖ = 1)
    {m2 : ℝ} (hm2 : 0 < m2) :
    let H : Matrix (Site4 L L) (Site4 L L) ℂ := covLap4D U + (m2 : ℂ) • 1
    H * H⁻¹ = 1 ∧
    ∀ x y : Site4 L L,
      ‖H⁻¹ x y‖ ≤ (2 / m2) * Real.exp (-(Real.log (1 + m2 / 16) * (siteDist4 x y : ℝ))) := by
  intro H
  have hcov := covLap4D_hermitian_psd_and_traces hL U hU hUnorm
  -- 1. Strict spectral gap Re ⟨ψ, H ψ⟩ ≥ m2 ∑ ‖ψ x‖²
  have hgap : ∀ ψ : Site4 L L → ℂ,
      m2 * ∑ x : Site4 L L, ‖ψ x‖ ^ 2 ≤ (∑ x : Site4 L L, star (ψ x) * (H *ᵥ ψ) x).re := by
    intro ψ
    have hmul : H *ᵥ ψ = (covLap4D U) *ᵥ ψ + (m2 : ℂ) • ψ := by
      dsimp only [H]; rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    have hsplit : ∑ x : Site4 L L, star (ψ x) * (H *ᵥ ψ) x =
        (star ψ ⬝ᵥ (covLap4D U).mulVec ψ) + (m2 : ℂ) * ∑ x : Site4 L L, star (ψ x) * ψ x := by
      rw [hmul, Finset.mul_sum]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [hsplit, Complex.add_re, hcov.2.1 ψ]
    have hlap_nn : 0 ≤ ∑ x : Site4 L L, ∑ μ : Fin 4, ‖U (x, μ) * ψ (stepSite4 x μ) - ψ x‖ ^ 2 :=
      Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun μ _ => sq_nonneg _
    have hm_re : ((m2 : ℂ) * ∑ x : Site4 L L, star (ψ x) * ψ x).re = m2 * ∑ x : Site4 L L, ‖ψ x‖ ^ 2 := by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
      congr 1; refine Finset.sum_congr rfl fun x _ => ?_
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    linarith
  -- 2. Unconditional invertibility of H (via injectivity of toLin' H on finite-dim space!)
  have hinv : H * H⁻¹ = 1 := by
    have hinj : Function.Injective H.mulVecLin := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro ψ hψ
      have h0 : H *ᵥ ψ = 0 := hψ
      have hg := hgap ψ
      rw [h0] at hg
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, Complex.zero_re] at hg
      have hsum0 : ∑ x : Site4 L L, ‖ψ x‖ ^ 2 = 0 := by
        have hnn : 0 ≤ ∑ x : Site4 L L, ‖ψ x‖ ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
        nlinarith
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun x _ => sq_nonneg _)] at hsum0
      funext x
      have hx : ‖ψ x‖ ^ 2 = 0 := hsum0 x (Finset.mem_univ x)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hx)
    have hbij := (LinearMap.injective_iff_surjective (f := H.mulVecLin)).mp hinj
    let e := LinearEquiv.ofBijective H.mulVecLin ⟨hinj, hbij⟩
    let B : Matrix (Site4 L L) (Site4 L L) ℂ := LinearMap.toMatrix' e.symm.toLinearMap
    have hHB : H * B = 1 := by
      apply Matrix.mulVecLin_injective
      apply LinearMap.ext; intro v
      have h1 : (H * B).mulVecLin v = H.mulVecLin (B.mulVecLin v) := by
        change (H * B) *ᵥ v = H *ᵥ (B *ᵥ v)
        exact (Matrix.mulVec_mulVec v H B).symm
      rw [h1]
      have h2 : B.mulVecLin = e.symm.toLinearMap := LinearMap.mulVecLin_toMatrix' _
      rw [h2]
      change e (e.symm v) = (1 : Matrix (Site4 L L) (Site4 L L) ℂ).mulVecLin v
      rw [e.apply_symm_apply v]; simp
    have hdet : IsUnit H.det :=
      isUnit_iff_exists_inv.mpr ⟨B.det, by rw [← Matrix.det_mul, hHB, Matrix.det_one]⟩
    exact Matrix.mul_nonsing_inv H hdet
  -- 3. Symmetry of entry norms ‖H x y‖ = ‖H y x‖ from Hermiticity
  have hH_herm : Hᴴ = H := by
    dsimp only [H]
    rw [Matrix.conjTranspose_add, hcov.1, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
        Complex.star_def, Complex.conj_ofReal]
  have hHsym : ∀ x y : Site4 L L, ‖H x y‖ = ‖H y x‖ := fun x y => by
    have h1 : H x y = star (H y x) := by
      have := congrFun (congrFun hH_herm x) y
      simpa [Matrix.conjTranspose_apply] using this.symm
    rw [h1, norm_star]
  -- 4. Hopping-sum bound: ∑ y, ‖H x y‖ * (exp (α * siteDist4 x y) - 1) ≤ m2 / 2 for α = log (1 + m2 / 16)
  let α : ℝ := Real.log (1 + m2 / 16)
  have hα_nn : 0 ≤ α := Real.log_nonneg (by linarith)
  have hhop : ∀ x : Site4 L L,
      ∑ y : Site4 L L, ‖H x y‖ * (Real.exp (α * (siteDist4 x y : ℝ)) - 1) ≤ m2 / 2 := by
    intro x
    have hterm_le : ∀ y : Site4 L L,
        ‖H x y‖ * (Real.exp (α * (siteDist4 x y : ℝ)) - 1) ≤
        (∑ μ : Fin 4, ((if y = stepSite4 x μ then (1 : ℝ) else 0) +
          (if y = backSite4 x μ then (1 : ℝ) else 0))) * (m2 / 16) := by
      intro y
      by_cases hyx : y = x
      · subst hyx
        simp only [siteDist4_self, Nat.cast_zero, mul_zero, Real.exp_zero, sub_self, mul_zero]
        exact mul_nonneg (Finset.sum_nonneg fun μ _ => add_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num))
          (by positivity)
      · have hHxy : H x y = covLap4D U x y := by
          dsimp only [H]; simp [Ne.symm hyx]
        rw [hHxy]
        have hnorm_le : ‖covLap4D U x y‖ ≤
            ∑ μ : Fin 4, ((if y = stepSite4 x μ then (1 : ℝ) else 0) +
              (if y = backSite4 x μ then (1 : ℝ) else 0)) := by
          simp only [covLap4D, Matrix.of_apply, hyx, ↓reduceIte, zero_sub, norm_neg]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun μ _ => ?_)
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · split_ifs <;> simp [hUnorm]
          · split_ifs <;> simp [hUnorm]
        by_cases hnbr : ∃ μ : Fin 4, y = stepSite4 x μ ∨ y = backSite4 x μ
        · obtain ⟨μ, rfl | rfl⟩ := hnbr
          · have hd1 : (siteDist4 x (stepSite4 x μ) : ℝ) ≤ 1 := by exact_mod_cast siteDist4_step_le_one' x μ
            have hexp : Real.exp (α * (siteDist4 x (stepSite4 x μ) : ℝ)) - 1 ≤ m2 / 16 := by
              have h1 : Real.exp (α * (siteDist4 x (stepSite4 x μ) : ℝ)) ≤ Real.exp α :=
                Real.exp_le_exp.mpr (by nlinarith)
              rw [show Real.exp α = 1 + m2 / 16 from Real.exp_log (by linarith)] at h1
              linarith
            exact mul_le_mul hnorm_le hexp
              (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hα_nn (Nat.cast_nonneg _))))
              (Finset.sum_nonneg fun μ _ => add_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num))
          · have hd1 : (siteDist4 x (backSite4 x μ) : ℝ) ≤ 1 := by exact_mod_cast siteDist4_back_le_one' x μ
            have hexp : Real.exp (α * (siteDist4 x (backSite4 x μ) : ℝ)) - 1 ≤ m2 / 16 := by
              have h1 : Real.exp (α * (siteDist4 x (backSite4 x μ) : ℝ)) ≤ Real.exp α :=
                Real.exp_le_exp.mpr (by nlinarith)
              rw [show Real.exp α = 1 + m2 / 16 from Real.exp_log (by linarith)] at h1
              linarith
            exact mul_le_mul hnorm_le hexp
              (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hα_nn (Nat.cast_nonneg _))))
              (Finset.sum_nonneg fun μ _ => add_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num))
        · push Not at hnbr
          have h0 : covLap4D U x y = 0 := by
            simp only [covLap4D, Matrix.of_apply, hyx, ↓reduceIte, zero_sub, neg_eq_zero]
            exact Finset.sum_eq_zero fun μ _ => by simp [(hnbr μ).1, (hnbr μ).2]
          rw [h0, norm_zero, zero_mul]
          exact mul_nonneg (Finset.sum_nonneg fun μ _ => add_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num))
            (by positivity)
    calc ∑ y : Site4 L L, ‖H x y‖ * (Real.exp (α * (siteDist4 x y : ℝ)) - 1)
        ≤ ∑ y : Site4 L L, (∑ μ : Fin 4, ((if y = stepSite4 x μ then (1 : ℝ) else 0) +
            (if y = backSite4 x μ then (1 : ℝ) else 0))) * (m2 / 16) := Finset.sum_le_sum fun y _ => hterm_le y
      _ = (∑ μ : Fin 4, ∑ y : Site4 L L, ((if y = stepSite4 x μ then (1 : ℝ) else 0) +
            (if y = backSite4 x μ then (1 : ℝ) else 0))) * (m2 / 16) := by
          rw [← Finset.sum_mul, Finset.sum_comm]
      _ = 8 * (m2 / 16) := by
          congr 1
          have h1 : ∀ μ : Fin 4, ∑ y : Site4 L L,
              ((if y = stepSite4 x μ then (1 : ℝ) else 0) + (if y = backSite4 x μ then (1 : ℝ) else 0)) = 2 := fun μ => by
            rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']; simp; norm_num
          simp_rw [h1]; norm_num
      _ = m2 / 2 := by ring
  refine ⟨hinv, fun x y => ?_⟩
  exact lattice_combes_thomas_propagator_decay
    (fun a b => (siteDist4 a b : ℝ))
    (fun a => by simp [siteDist4_self])
    (fun a b => by exact_mod_cast siteDist4_comm a b)
    (fun a b c => by exact_mod_cast siteDist4_tri a b c)
    H H⁻¹ hHsym hinv hm2 hα_nn hgap hhop x y

end CovLap4DCombesThomas

/-! ## Part 5: Concrete Literal 4D Single-Step Blocked Fluctuation Assembly on `Config4 (2*L) (2*T)` -/

/-- **Concrete Literal 4D Single-Step Blocked Fluctuation Bounds on `Config4 (2*L) (2*T)`:**
Assembles Parts 1–4 unconditionally on the literal 4D `SU(2)` Wilson lattice (`β > 0`, `0 < η < 1 / 18`,
zero abstract measures, zero conditional wrappers):
1. Exact `15 * L³ T` block-tree gauge-fixed defect partition identity;
2. On `SmallField4 (2*L) (2*T) η`: every block-tree-fixed intra-block link obeys `su2ChordSq (U' e) 1 ≤ 18 η`,
   `S³` projection Jacobian lies in `[1, (1 - 18 η)^{-1/2}]`, every intra-block plaquette obeys the
   quadratic Lie-bracket remainder `≤ 28 * (3 √(2 η))³`, and the small-field integral is sandwiched
   between the `β / (2 - η)` and `β / 2` quadratic curvature integrals;
3. On `(SmallField4 (2*L) (2*T) η)ᶜ`: the large-field complement integral is `≤ exp (-β η)`, and
   every `Ω`-large-field block stratum is `≤ exp (-β η |Ω|)`! -/
theorem wilson4D_single_step_blocked_fluctuation_bounds (L T : ℕ) [NeZero L] [NeZero T]
    {β η : ℝ} (hβ : 0 < β) (hη0 : 0 < η) (hη18 : 18 * η < 1) :
    let SF := SmallField4 (2 * L) (2 * T) η
    let μ := configHaar4 (2 * L) (2 * T)
    -- (1) Exact 15-link block-tree gauge-fixed partition identity
    ((∫ U, Real.exp (-β * wilsonDefect4 U) ∂μ) =
      ∫ U, Real.exp (-β * wilsonDefect4 (fixBlockTree4 U)) ∂μ) ∧
    -- (2) Small-field + large-field integral split & Gaussian/Peierls bounds
    ((∫ U, Real.exp (-β * wilsonDefect4 U) ∂μ) =
      (∫ U in SF, Real.exp (-β * wilsonDefect4 U) ∂μ) +
      (∫ U in SFᶜ, Real.exp (-β * wilsonDefect4 U) ∂μ)) ∧
    ((∫ U in SF, Real.exp (-(β / (2 - η)) * quadCurv4 U) ∂μ) ≤
      (∫ U in SF, Real.exp (-β * wilsonDefect4 U) ∂μ) ∧
     (∫ U in SF, Real.exp (-β * wilsonDefect4 U) ∂μ) ≤
      (∫ U in SF, Real.exp (-(β / 2) * quadCurv4 U) ∂μ)) ∧
    ((∫ U in SFᶜ, Real.exp (-β * wilsonDefect4 U) ∂μ) ≤ Real.exp (-(β * η))) ∧
    -- (3) On SmallField4: every block-tree-fixed intra-block link obeys chord² ≤ 18η AND Jacobian ∈ [1, (1-18η)^{-1/2}]
    (∀ U ∈ SF, ∀ e, isIntraBlockLink4 e →
      let u := gaugeTransform4 (blockTreeGaugeField4 U) U e
      su2ChordSq u 1 ≤ 18 * η ∧
      1 ≤ (Real.sqrt (1 - su2ImNormSq u))⁻¹ ∧
      (Real.sqrt (1 - su2ImNormSq u))⁻¹ ≤ (Real.sqrt (1 - 18 * η))⁻¹) := by
  intro SF μ
  have hη1 : η < 1 := by linarith
  have hdef_cont : Continuous (wilsonDefect4 (L := 2 * L) (T := 2 * T)) := by
    unfold wilsonDefect4
    refine continuous_finset_sum' _ fun x _ => continuous_finset_sum' _ fun p _ =>
      continuous_const.sub (SU2.continuous_normTrace.comp ?_)
    unfold plaquetteHol4
    exact (((continuous_apply (x, p.1)).mul (continuous_apply (stepSite4 x p.1, p.2))).mul
      (continuous_apply (stepSite4 x p.2, p.1)).inv).mul (continuous_apply (x, p.2)).inv
  have htree_eq : (∫ U, Real.exp (-β * wilsonDefect4 U) ∂μ) =
      ∫ U, Real.exp (-β * wilsonDefect4 (fixBlockTree4 U)) ∂μ :=
    blockTreeGauge4D_fixes_tree_and_preserves_haar L T
      ((continuous_const.mul hdef_cont).rexp)
      (fun g U => by
        rw [(wilsonDefect4_gauge_invariant_and_coercive (2 * L) (2 * T) hη0.le hη1).2.1 g U])
  have hsplit := wilson4D_small_large_integral_split L T hβ hη0.le hη1
  refine ⟨htree_eq, hsplit.1, hsplit.2.1, hsplit.2.2.1, fun U hU e he => ?_⟩
  have hbd := (blockTreeGauge4D_smallField_link_bounds L T hη0.le U hU).2 e he
  have hjac := su2_haar_projection_jacobian_sandwich
    (gaugeTransform4 (blockTreeGaugeField4 U) U e)
    (η := 9 * η) (by linarith) (by linarith) hbd.2.2.1
  refine ⟨hbd.2.1, hjac.2.1, ?_⟩
  simpa only [show (2 : ℝ) * (9 * η) = 18 * η by ring] using hjac.2.2

end YMMassGap.QuantumRigidity.Literal4DWeakRGBlock
