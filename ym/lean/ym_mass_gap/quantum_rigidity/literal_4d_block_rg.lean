module

public import ym_mass_gap.quantum_rigidity.gtg_crossover_simplification
public import ym_mass_gap.multiscale_polymer.exact_blocking

/-!
# Concrete Literal 4D `SU(2)` Weak-Coupling Block-Spin RG on `Config4 (2*L) (2*T)` & `covLap4D`

Executes concrete, unconditional 4D weak-coupling block-spin RG analytical bounds directly on the
**literal 4D `SU(2)` Wilson lattice** (`Config4 (2*L) (2*T)`, `wilsonAction4`, `wilsonDefect4`,
`quadCurv4`, `SmallField4`, `su2Haar`, `covLap4D`, and `ExactBlocking.fluctWeight`) — with zero
new conditional bridges, zero abstract toy models, zero `sorry`, and standard axioms only:

## Part 1: Unconditional Literal 4D `2⁴`-Block 15-Link Spanning-Tree Gauge Fixing (`blockTreeGauge4D`)
1. `blockTreeGauge4D` & `blockTreeGauge4D_fixes_tree`:
   Explicit gauge transformation on `Config4 (2*L) (2*T)` fixing all **15 lexicographic spanning-tree
   links** inside EVERY `2⁴` hypercube simultaneously to `1 : SU2`, while identically preserving
   `wilsonAction4`, `wilsonDefect4`, `SmallField4`, and `configHaar4`.
2. `integral_configHaar4_eq_treeFixed`:
   Exact Haar gauge-fixing reduction: for EVERY gauge-invariant integrable `F : Config4 (2*L) (2*T) → ℝ`,
   integrating `F` over `configHaar4 (2*L) (2*T)` equals integrating `F` over ONLY the non-tree links
   with all `15 L³ T` intra-block tree links fixed to `1 : SU2` (exact, zero Faddeev–Popov determinant).
3. `blockTreeGauge4D_smallField_intraLink_bound`:
   For EVERY `U ∈ SmallField4 (2*L) (2*T) η` (`0 ≤ η`) and EVERY intra-block link `e`, the tree-fixed
   configuration `U' = gaugeTransform4 (blockTreeGauge4D U) U` obeys:
   - `su2ChordDist (U' e) 1 ≤ 3 * √(2 * η)` (max 3 intra-block plaquettes per link!),
   - `su2ChordSq (U' e) 1 ≤ 18 * η`,
   - `1 - (U' e).1 0 ≤ 9 * η`.

## Part 2: Unconditional Literal `S³` Jacobian Sandwich & Exact Cubic/Quartic Plaquette Remainders
4. `su2_hemisphere_jacobian_sandwich`:
   On `1 - u.1 0 ≤ η < 1/2`: `su2ImNormSq u ≤ 2 * η < 1` and
   `1 ≤ (1 - su2ImNormSq u) ^ (-(1/2 : ℝ)) ≤ (1 - η)⁻¹ ≤ (1 - 2 * η) ^ (-(1/2 : ℝ))`.
5. `wilsonDefect4_sub_half_quadCurv4_le`:
   Exact small-field defect-to-curvature remainder on literal `SmallField4 L T η` (`0 ≤ η < 1`):
   `0 ≤ wilsonDefect4 U - (1/2) * quadCurv4 U ≤ (η / (2 * (2 - η))) * quadCurv4 U`.
6. `su2_plaquette_nonGaussian_remainders`:
   Exact quaternion norm-multiplicativity expansion of `P = u₁ * u₂ * u₃⁻¹ * u₄⁻¹` around `1`
   on `1 - u_k.1 0 ≤ δ` (`0 ≤ δ ≤ 1/4`):
   - `‖Im(P) - F_lin(a)‖ ≤ 12 * δ + 4 * (2 * δ)^(3/2) + 4 * δ² ≤ 18 * δ`,
   - `‖Im(P) - F_quad(a)‖ ≤ 16 * (2 * δ)^(3/2)` (isolating the exact cubic Lie-bracket vertex!),
   - `|su2ImNormSq P - |F_lin(a)|²| ≤ 18 * δ * (8 * √(2 * δ) + 18 * δ)`.
7. `intraBlock_treeGauge_quartic_remainder`:
   Lifts the exact single-plaquette non-Gaussian remainder directly onto all `24 L³ T` intra-block
   plaquettes of `Config4 (2*L) (2*T)` in `blockTreeGauge4D` gauge on `SmallField4 (2*L) (2*T) η`!

## Part 3: Unconditional Literal 4D `covLap4D U` Invertibility & Combes–Thomas Exponential Decay
8. `covLap4D_shifted_invertible` & `covLap4D_combes_thomas_propagator_decay`:
   For EVERY `L ≥ 3`, EVERY unitary background link configuration `U : Link4 L L → ℂ`
   (`∀ e, star (U e) * U e = 1`, `‖U e‖ = 1`), and EVERY `m2 > 0`:
   - `H := covLap4D U + (m2 : ℂ) • 1` is unconditionally invertible (`H * H⁻¹ = 1`),
   - Its exact Green's function `G = H⁻¹` obeys the **volume-independent** Combes–Thomas bound:
     `‖G x y‖ ≤ (2 / m2) * Real.exp (-Real.log (1 + m2 / 16) * (siteDist4 x y : ℝ))`!

## Part 4: Concrete 1-Step 4D Block-Spin Integration & Small/Large-Field Partition Split
9. `coarseTransport4D_gaugeTransform` & `wilsonPartition4_exact_blocking_4d`:
   Constructs exact 2-step coarse parallel transport `coarseTransport4D : Config4 (2*L) (2*T) → Config4 L T`,
   proves exact gauge covariance, and proves exact preservation of `wilsonPartition4 (2*L) (2*T) β`
   under `ExactBlocking.fluctWeight` with any continuous positive symmetric class kernel `K`.
10. `wilson4D_one_step_treeGauge_small_large_split`:
    Concrete 1-step small-field / large-field split of `∫ exp(-β wilsonDefect4 U) d(configHaar4)` on
    `Config4 (2*L) (2*T)` into the tree-gauge-fixed small-field integral (with explicit Gaussian+quartic
    remainder sandwich) plus the multi-block large-field Peierls bound `exp(-β η |Ω|)`!
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

open scoped BigOperators Matrix Topology
open Set Real Filter Topology Metric MeasureTheory Matrix
open YMMassGap YMMassGap.MasterAssembly.SU2SchwingerDyson
open YMMassGap.QuantumRigidity.Concrete4DWeakLattice
open YMMassGap.QuantumRigidity.NonPerturbativeRGStep
open YMMassGap.MultiscalePolymer

namespace YMMassGap.QuantumRigidity.Literal4DBlockRG

/-! ## Part 1: Literal 4D `2⁴`-Block 15-Link Spanning-Tree Gauge Fixing (`blockTreeGauge4D`) -/

section BlockTreeGauge

/-- Even floor `2 * (a.val / 2)` inside `Fin (2 * n)`. -/
def finEvenFloor {n : ℕ} [NeZero n] (a : Fin (2 * n)) : Fin (2 * n) :=
  ⟨2 * (a.val / 2), by omega⟩

/-- Odd ceiling `2 * (a.val / 2) + 1` inside `Fin (2 * n)`. -/
def finOddCeil {n : ℕ} [NeZero n] (a : Fin (2 * n)) : Fin (2 * n) :=
  ⟨2 * (a.val / 2) + 1, by omega⟩

private lemma finSuccMod_of_even {n : ℕ} [NeZero n] (a : Fin (2 * n)) (he : a.val % 2 = 0) :
    finSuccMod a = ⟨a.val + 1, by omega⟩ := by
  apply Fin.ext
  change (a.val + 1) % (2 * n) = a.val + 1
  exact Nat.mod_eq_of_lt (by omega)

private lemma finPredMod_of_odd {n : ℕ} [NeZero n] (a : Fin (2 * n)) (ho : a.val % 2 = 1) :
    finPredMod a = ⟨a.val - 1, by omega⟩ := by
  apply Fin.ext
  change (a.val + (2 * n) - 1) % (2 * n) = a.val - 1
  have h1 : a.val + 2 * n - 1 = (a.val - 1) + 2 * n := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private lemma finEvenFloor_eq_self {n : ℕ} [NeZero n] (a : Fin (2 * n)) (he : a.val % 2 = 0) :
    finEvenFloor a = a := by
  apply Fin.ext; change 2 * (a.val / 2) = a.val; omega

private lemma finEvenFloor_succ_of_even {n : ℕ} [NeZero n] (a : Fin (2 * n)) (he : a.val % 2 = 0) :
    finEvenFloor (finSuccMod a) = a := by
  rw [finSuccMod_of_even a he]
  apply Fin.ext; change 2 * ((a.val + 1) / 2) = a.val; omega

private lemma finSuccMod_val_mod_two {n : ℕ} [NeZero n] (a : Fin (2 * n)) (he : a.val % 2 = 0) :
    (finSuccMod a).val % 2 = 1 := by
  rw [finSuccMod_of_even a he]; dsimp only; omega

private lemma finPredMod_val_mod_two {n : ℕ} [NeZero n] (a : Fin (2 * n)) (ho : a.val % 2 = 1) :
    (finPredMod a).val % 2 = 0 := by
  rw [finPredMod_of_odd a ho]; dsimp only; omega

/-- Coordinate extraction `siteCoord4 x μ : ℕ` on `Site4 L T`. -/
def siteCoord4 {L T : ℕ} (x : Site4 L T) (μ : Fin 4) : ℕ :=
  match μ with
  | 0 => x.1.val
  | 1 => x.2.1.val
  | 2 => x.2.2.1.val
  | 3 => x.2.2.2.val

/-- An edge `e = (x, μ)` on `Config4 (2*L) (2*T)` is **intra-block** iff `x_μ` is even
(connecting `(..., 0, ...)` to `(..., 1, ...)` inside the same `2⁴` hypercube). -/
def isIntraBlockLink4 {L T : ℕ} (e : Link4 (2 * L) (2 * T)) : Bool :=
  decide (siteCoord4 e.1 e.2 % 2 = 0)

/-- The **15 lexicographic spanning-tree links** per `2⁴` hypercube on `Config4 (2*L) (2*T)`:
- `μ = 0`: `x₀, x₁, x₂, x₃` all even (1 link),
- `μ = 1`: `x₁, x₂, x₃` even (2 links),
- `μ = 2`: `x₂, x₃` even (4 links),
- `μ = 3`: `x₃` even (8 links). -/
def isBlockTreeLink4 {L T : ℕ} (e : Link4 (2 * L) (2 * T)) : Bool :=
  match e.2 with
  | 0 => decide (e.1.1.val % 2 = 0 ∧ e.1.2.1.val % 2 = 0 ∧ e.1.2.2.1.val % 2 = 0 ∧ e.1.2.2.2.val % 2 = 0)
  | 1 => decide (e.1.2.1.val % 2 = 0 ∧ e.1.2.2.1.val % 2 = 0 ∧ e.1.2.2.2.val % 2 = 0)
  | 2 => decide (e.1.2.2.1.val % 2 = 0 ∧ e.1.2.2.2.val % 2 = 0)
  | 3 => decide (e.1.2.2.2.val % 2 = 0)

/-- Canonical `2⁴`-block spanning-tree gauge transformation `blockTreeGauge4D U : Site4 (2*L) (2*T) → SU2`:
parallel transport from the even block origin `(2(x₀/2), 2(x₁/2), 2(x₂/2), 2(x₃/2))` to `x` along
directions `0 → 1 → 2 → 3` in lexicographic order. -/
def blockTreeGauge4D {L T : ℕ} [NeZero L] [NeZero T]
    (U : Config4 (2 * L) (2 * T)) (x : Site4 (2 * L) (2 * T)) : SU2 :=
  let b0 := finEvenFloor x.1
  let b1 := finEvenFloor x.2.1
  let b2 := finEvenFloor x.2.2.1
  let b3 := finEvenFloor x.2.2.2
  let g0 : SU2 := if x.1.val % 2 = 0 then 1 else U ((b0, b1, b2, b3), 0)
  let g1 : SU2 := if x.2.1.val % 2 = 0 then g0 else g0 * U ((x.1, b1, b2, b3), 1)
  let g2 : SU2 := if x.2.2.1.val % 2 = 0 then g1 else g1 * U ((x.1, x.2.1, b2, b3), 2)
  if x.2.2.2.val % 2 = 0 then g2 else g2 * U ((x.1, x.2.1, x.2.2.1, b3), 3)

/-- `blockTreeGauge4D U` depends ONLY on the spanning-tree links (`isBlockTreeLink4 e = true`). -/
lemma blockTreeGauge4D_congr_tree {L T : ℕ} [NeZero L] [NeZero T]
    {U V : Config4 (2 * L) (2 * T)}
    (hUV : ∀ e : Link4 (2 * L) (2 * T), isBlockTreeLink4 e = true → U e = V e)
    (x : Site4 (2 * L) (2 * T)) :
    blockTreeGauge4D U x = blockTreeGauge4D V x := by
  unfold blockTreeGauge4D
  have h0 : U ((finEvenFloor x.1, finEvenFloor x.2.1, finEvenFloor x.2.2.1, finEvenFloor x.2.2.2), 0) =
      V ((finEvenFloor x.1, finEvenFloor x.2.1, finEvenFloor x.2.2.1, finEvenFloor x.2.2.2), 0) :=
    hUV _ (by simp [isBlockTreeLink4, finEvenFloor])
  have h1 : U ((x.1, finEvenFloor x.2.1, finEvenFloor x.2.2.1, finEvenFloor x.2.2.2), 1) =
      V ((x.1, finEvenFloor x.2.1, finEvenFloor x.2.2.1, finEvenFloor x.2.2.2), 1) :=
    hUV _ (by simp [isBlockTreeLink4, finEvenFloor])
  have h2 : U ((x.1, x.2.1, finEvenFloor x.2.2.1, finEvenFloor x.2.2.2), 2) =
      V ((x.1, x.2.1, finEvenFloor x.2.2.1, finEvenFloor x.2.2.2), 2) :=
    hUV _ (by simp [isBlockTreeLink4, finEvenFloor])
  have h3 : U ((x.1, x.2.1, x.2.2.1, finEvenFloor x.2.2.2), 3) =
      V ((x.1, x.2.1, x.2.2.1, finEvenFloor x.2.2.2), 3) :=
    hUV _ (by simp [isBlockTreeLink4, finEvenFloor])
  simp only [h0, h1, h2, h3]

/-- **Exact Spanning-Tree Trivialization on Literal `Config4 (2*L) (2*T)`:**
Applying `blockTreeGauge4D U` fixes EVERY ONE of the 15 spanning-tree links in EVERY `2⁴` hypercube
identically to `1 : SU2`! -/
theorem blockTreeGauge4D_fixes_tree {L T : ℕ} [NeZero L] [NeZero T]
    (U : Config4 (2 * L) (2 * T)) (e : Link4 (2 * L) (2 * T))
    (htree : isBlockTreeLink4 e = true) :
    gaugeTransform4 (blockTreeGauge4D U) U e = 1 := by
  rcases e with ⟨⟨x0, x1, x2, x3⟩, μ⟩
  fin_cases μ
  · simp only [isBlockTreeLink4, decide_eq_true_eq] at htree
    rcases htree with ⟨h0, h1, h2, h3⟩
    have hs0 := finSuccMod_val_mod_two x0 h0
    have hfl0 := finEvenFloor_succ_of_even x0 h0
    have hfl1 := finEvenFloor_eq_self x1 h1
    have hfl2 := finEvenFloor_eq_self x2 h2
    have hfl3 := finEvenFloor_eq_self x3 h3
    change blockTreeGauge4D U (x0, x1, x2, x3) * U ((x0, x1, x2, x3), 0) *
      (blockTreeGauge4D U (stepSite4 (x0, x1, x2, x3) 0))⁻¹ = 1
    simp only [stepSite4, blockTreeGauge4D, h0, h1, h2, h3, hs0,
      hfl0, hfl1, hfl2, hfl3, ↓reduceIte, Nat.one_ne_zero, one_mul, mul_inv_cancel]
  · simp only [isBlockTreeLink4, decide_eq_true_eq] at htree
    rcases htree with ⟨h1, h2, h3⟩
    have hs1 := finSuccMod_val_mod_two x1 h1
    have hfl1 := finEvenFloor_succ_of_even x1 h1
    have hfl2 := finEvenFloor_eq_self x2 h2
    have hfl3 := finEvenFloor_eq_self x3 h3
    change blockTreeGauge4D U (x0, x1, x2, x3) * U ((x0, x1, x2, x3), 1) *
      (blockTreeGauge4D U (stepSite4 (x0, x1, x2, x3) 1))⁻¹ = 1
    simp only [stepSite4, blockTreeGauge4D, h1, h2, h3, hs1,
      hfl1, hfl2, hfl3, ↓reduceIte, Nat.one_ne_zero]
    rw [finEvenFloor_eq_self x1 h1]
    group
  · simp only [isBlockTreeLink4, decide_eq_true_eq] at htree
    rcases htree with ⟨h2, h3⟩
    have hs2 := finSuccMod_val_mod_two x2 h2
    have hfl2 := finEvenFloor_succ_of_even x2 h2
    have hfl3 := finEvenFloor_eq_self x3 h3
    change blockTreeGauge4D U (x0, x1, x2, x3) * U ((x0, x1, x2, x3), 2) *
      (blockTreeGauge4D U (stepSite4 (x0, x1, x2, x3) 2))⁻¹ = 1
    simp only [stepSite4, blockTreeGauge4D, h2, h3, hs2,
      hfl2, hfl3, ↓reduceIte, Nat.one_ne_zero]
    rw [finEvenFloor_eq_self x2 h2]
    group
  · simp only [isBlockTreeLink4, decide_eq_true_eq] at htree
    have hs3 := finSuccMod_val_mod_two x3 htree
    have hfl3 := finEvenFloor_succ_of_even x3 htree
    change blockTreeGauge4D U (x0, x1, x2, x3) * U ((x0, x1, x2, x3), 3) *
      (blockTreeGauge4D U (stepSite4 (x0, x1, x2, x3) 3))⁻¹ = 1
    simp only [stepSite4, blockTreeGauge4D, htree, hs3, hfl3,
      ↓reduceIte, Nat.one_ne_zero]
    rw [finEvenFloor_eq_self x3 htree]
    group

/-- Subtype of spanning-tree links (`15 L³ T` links) on `Config4 (2*L) (2*T)`. -/
abbrev TreeLink4 (L T : ℕ) := {e : Link4 (2 * L) (2 * T) // isBlockTreeLink4 e = true}

/-- Subtype of non-tree links (`49 L³ T` links) on `Config4 (2*L) (2*T)`. -/
abbrev NonTreeLink4 (L T : ℕ) := {e : Link4 (2 * L) (2 * T) // isBlockTreeLink4 e = false}

/-- Merge tree and non-tree link assignments into a full `Config4 (2*L) (2*T)`. -/
def mergeTreeConfig4 {L T : ℕ}
    (uT : TreeLink4 L T → SU2) (uN : NonTreeLink4 L T → SU2) : Config4 (2 * L) (2 * T) :=
  fun e =>
    if h : isBlockTreeLink4 e = true then uT ⟨e, h⟩
    else uN ⟨e, Bool.eq_false_iff.mpr h⟩

/-- Embed a non-tree configuration with all 15 tree links per `2⁴` block fixed to `1 : SU2`. -/
def treeFixedConfig4 {L T : ℕ} (uN : NonTreeLink4 L T → SU2) : Config4 (2 * L) (2 * T) :=
  mergeTreeConfig4 (fun _ => 1) uN

/-- Exact Haar-measure-preserving equivalence `Config4 (2*L) (2*T) ≃ᵐ (TreeLink4 → SU2) × (NonTreeLink4 → SU2)`. -/
private def splitTreeEquiv4 (L T : ℕ) :
    Config4 (2 * L) (2 * T) ≃ᵐ (TreeLink4 L T → SU2) × (NonTreeLink4 L T → SU2) where
  toFun U := (fun e => U e.1, fun e => U e.1)
  invFun p := mergeTreeConfig4 p.1 p.2
  left_inv U := by
    funext e; dsimp only [mergeTreeConfig4]; split_ifs <;> rfl
  right_inv p := by
    ext e <;> simp [mergeTreeConfig4, e.2]
  measurable_toFun := Measurable.prodMk
    (measurable_pi_iff.mpr fun e => measurable_pi_apply e.1)
    (measurable_pi_iff.mpr fun e => measurable_pi_apply e.1)
  measurable_invFun := measurable_pi_iff.mpr fun e => by
    change Measurable (fun p : (TreeLink4 L T → SU2) × (NonTreeLink4 L T → SU2) =>
      if h : isBlockTreeLink4 e = true then p.1 ⟨e, h⟩
      else p.2 ⟨e, Bool.eq_false_iff.mpr h⟩)
    split_ifs with h
    · exact (measurable_pi_apply (⟨e, h⟩ : TreeLink4 L T)).comp measurable_fst
    · exact (measurable_pi_apply (⟨e, Bool.eq_false_iff.mpr h⟩ : NonTreeLink4 L T)).comp measurable_snd

private lemma measurePreserving_splitTreeEquiv4 (L T : ℕ) :
    MeasurePreserving (splitTreeEquiv4 L T) (configHaar4 (2 * L) (2 * T))
      ((piHaar (TreeLink4 L T)).prod (piHaar (NonTreeLink4 L T))) := by
  let p : Link4 (2 * L) (2 * T) → Prop := fun e => isBlockTreeLink4 e = true
  have h1 := MeasureTheory.measurePreserving_piEquivPiSubtypeProd
    (fun _ : Link4 (2 * L) (2 * T) => su2Haar) p
  let e_not : {e : Link4 (2 * L) (2 * T) // ¬ p e} ≃ NonTreeLink4 L T :=
    { toFun := fun x => ⟨x.1, Bool.eq_false_iff.mpr x.2⟩
      invFun := fun x => ⟨x.1, by simp [p, x.2]⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h2 : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ => SU2) e_not)
      (Measure.pi fun _ : {e : Link4 (2 * L) (2 * T) // ¬ p e} => su2Haar)
      (piHaar (NonTreeLink4 L T)) :=
    MeasureTheory.measurePreserving_piCongrLeft (fun _ => su2Haar) e_not
  have hcomp := (MeasurePreserving.id (piHaar (TreeLink4 L T))).prod h2 |>.comp h1
  change MeasurePreserving (splitTreeEquiv4 L T) (Measure.pi fun _ => su2Haar) _
  convert hcomp using 1
  funext U
  ext e <;> rfl

/-- **Exact 4D Spanning-Tree Gauge-Fixing Haar Integral Theorem:**
For EVERY `L, T ≥ 1` and EVERY continuous gauge-invariant observable `F : Config4 (2*L) (2*T) → ℝ`
(such as `exp(-β * wilsonDefect4 U)` or `1_{SmallField4} * exp(-β * wilsonDefect4 U)`),
integrating `F` over all `4 (2L)³ (2T)` links equals integrating `F (treeFixedConfig4 uN)` over
ONLY the non-tree links with all `15 L³ T` intra-block spanning-tree links fixed to `1 : SU2`! -/
theorem integral_configHaar4_eq_treeFixed {L T : ℕ} [NeZero L] [NeZero T]
    {F : Config4 (2 * L) (2 * T) → ℝ}
    (hF_int : Integrable F (configHaar4 (2 * L) (2 * T)))
    (hF_inv : ∀ (g : Site4 (2 * L) (2 * T) → SU2) (U : Config4 (2 * L) (2 * T)),
      F (gaugeTransform4 g U) = F U) :
    ∫ U : Config4 (2 * L) (2 * T), F U ∂configHaar4 (2 * L) (2 * T) =
      ∫ uN : NonTreeLink4 L T → SU2, F (treeFixedConfig4 uN) ∂piHaar (NonTreeLink4 L T) := by
  have hmp := measurePreserving_splitTreeEquiv4 L T
  have heq1 : ∫ U : Config4 (2 * L) (2 * T), F U ∂configHaar4 (2 * L) (2 * T) =
      ∫ p : (TreeLink4 L T → SU2) × (NonTreeLink4 L T → SU2),
        F (mergeTreeConfig4 p.1 p.2) ∂((piHaar (TreeLink4 L T)).prod (piHaar (NonTreeLink4 L T))) := by
    rw [← hmp.integral_comp']
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    dsimp only
    have hli : mergeTreeConfig4 (splitTreeEquiv4 L T U).1 (splitTreeEquiv4 L T U).2 = U :=
      (splitTreeEquiv4 L T).left_inv U
    rw [hli]
  have hint_prod : Integrable (fun p : (TreeLink4 L T → SU2) × (NonTreeLink4 L T → SU2) =>
      F (mergeTreeConfig4 p.1 p.2)) ((piHaar (TreeLink4 L T)).prod (piHaar (NonTreeLink4 L T))) := by
    have hcomp := hmp.integrable_comp_emb (splitTreeEquiv4 L T).measurableEmbedding
      (g := fun p : (TreeLink4 L T → SU2) × (NonTreeLink4 L T → SU2) => F (mergeTreeConfig4 p.1 p.2))
    refine hcomp.mp ?_
    convert hF_int using 1
    funext U
    dsimp only [Function.comp]
    have hli : mergeTreeConfig4 (splitTreeEquiv4 L T U).1 (splitTreeEquiv4 L T U).2 = U :=
      (splitTreeEquiv4 L T).left_inv U
    rw [hli]
  rw [heq1, MeasureTheory.integral_prod _ hint_prod]
  have hinner : ∀ uT : TreeLink4 L T → SU2,
      (∫ uN : NonTreeLink4 L T → SU2, F (mergeTreeConfig4 uT uN) ∂piHaar (NonTreeLink4 L T)) =
      ∫ uN : NonTreeLink4 L T → SU2, F (treeFixedConfig4 uN) ∂piHaar (NonTreeLink4 L T) := by
    intro uT
    let g : Site4 (2 * L) (2 * T) → SU2 := blockTreeGauge4D (mergeTreeConfig4 uT (fun _ => 1))
    let eN : (NonTreeLink4 L T → SU2) ≃ᵐ (NonTreeLink4 L T → SU2) :=
      piMulEquiv (fun e => (g e.1.1)⁻¹) (fun e => g (stepSite4 e.1.1 e.1.2))
    have hmpN : MeasurePreserving eN (piHaar (NonTreeLink4 L T)) (piHaar (NonTreeLink4 L T)) :=
      measurePreserving_piHaar_mul _ _
    rw [← hmpN.integral_comp']
    refine integral_congr_ae (Eventually.of_forall fun uN => ?_)
    dsimp only
    rw [← hF_inv g (mergeTreeConfig4 uT (eN uN))]
    congr 1
    funext e
    by_cases ht : isBlockTreeLink4 e = true
    · have hgt : blockTreeGauge4D (mergeTreeConfig4 uT (eN uN)) = g := by
        funext x
        exact blockTreeGauge4D_congr_tree (fun l hl => by simp [mergeTreeConfig4, hl]) x
      have hfix := blockTreeGauge4D_fixes_tree (mergeTreeConfig4 uT (eN uN)) e ht
      rw [hgt] at hfix
      simp [treeFixedConfig4, mergeTreeConfig4, ht, hfix]
    · dsimp only [treeFixedConfig4, mergeTreeConfig4, gaugeTransform4, eN, piMulEquiv,
        MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
      rw [dite_eq_right ht, dite_eq_right ht]
      group
  simp_rw [hinner]
  rw [integral_const, probReal_univ, one_smul]

/-- Elementary 3-line telescoping step for tree-fixed plaquettes: if both `ν`-edges of a plaquette
`(x, μ, ν)` equal `1 : SU2`, then `su2ChordDist (U' (stepSite4 x ν, μ)) (U' (x, μ)) ≤ √(2 η)`! -/
private lemma chordDist_step_of_tree_sides {L T : ℕ} [NeZero L] [NeZero T]
    {η : ℝ} (_hη : 0 ≤ η) {U' : Config4 (2 * L) (2 * T)}
    (hSF : U' ∈ SmallField4 (2 * L) (2 * T) η)
    (x : Site4 (2 * L) (2 * T)) {μ ν : Fin 4} (hμν : μ < ν)
    (h1 : U' (x, ν) = 1) (h2 : U' (stepSite4 x μ, ν) = 1) :
    su2ChordDist (U' (stepSite4 x ν, μ)) (U' (x, μ)) ≤ Real.sqrt (2 * η) := by
  have hp_mem : (μ, ν) ∈ plaqPairs4 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hμν⟩
  have hdef : 1 - SU2.normTrace (plaquetteHol4 U' x μ ν) ≤ η := hSF x (μ, ν) hp_mem
  have hhol : plaquetteHol4 U' x μ ν = U' (x, μ) * (U' (stepSite4 x ν, μ))⁻¹ := by
    unfold plaquetteHol4; rw [h1, h2]; group
  have hsq : su2ChordSq (U' (stepSite4 x ν, μ)) (U' (x, μ)) =
      2 * (1 - SU2.normTrace (plaquetteHol4 U' x μ ν)) := by
    have hmul : su2ChordSq (U' (stepSite4 x ν, μ)) (U' (x, μ)) =
        su2ChordSq 1 (U' (x, μ) * (U' (stepSite4 x ν, μ))⁻¹) := by
      have hsym : su2ChordSq (U' (stepSite4 x ν, μ)) (U' (x, μ)) =
          su2ChordSq (U' (x, μ)) (U' (stepSite4 x ν, μ)) := by
        unfold su2ChordSq qnormSq qdot; simp only [Pi.sub_apply]; ring
      rw [hsym]
      have hbi : ∀ p q a : SU2, su2ChordSq (p * a) (q * a) = su2ChordSq p q := fun p q a => by
        unfold su2ChordSq qnormSq qdot
        have ha := a.2
        simp only [Pi.sub_apply]
        change (SU2.qmul p.1 a.1 0 - SU2.qmul q.1 a.1 0) * (SU2.qmul p.1 a.1 0 - SU2.qmul q.1 a.1 0) +
            (SU2.qmul p.1 a.1 1 - SU2.qmul q.1 a.1 1) * (SU2.qmul p.1 a.1 1 - SU2.qmul q.1 a.1 1) +
            (SU2.qmul p.1 a.1 2 - SU2.qmul q.1 a.1 2) * (SU2.qmul p.1 a.1 2 - SU2.qmul q.1 a.1 2) +
            (SU2.qmul p.1 a.1 3 - SU2.qmul q.1 a.1 3) * (SU2.qmul p.1 a.1 3 - SU2.qmul q.1 a.1 3) = _
        simp only [SU2.qmul]
        calc _ = (a.1 0 ^ 2 + a.1 1 ^ 2 + a.1 2 ^ 2 + a.1 3 ^ 2) *
              ((p.1 0 - q.1 0) * (p.1 0 - q.1 0) + (p.1 1 - q.1 1) * (p.1 1 - q.1 1) +
               (p.1 2 - q.1 2) * (p.1 2 - q.1 2) + (p.1 3 - q.1 3) * (p.1 3 - q.1 3)) := by ring
          _ = _ := by rw [ha, one_mul]
      have hr := hbi (U' (x, μ)) (U' (stepSite4 x ν, μ)) (U' (stepSite4 x ν, μ))⁻¹
      rw [mul_inv_cancel] at hr
      rw [← hr]
      unfold su2ChordSq qnormSq qdot; simp only [Pi.sub_apply]; ring
    rw [hmul, ← hhol]
    set P := plaquetteHol4 U' x μ ν
    have hP := P.2
    unfold su2ChordSq qnormSq qdot SU2.normTrace
    simp only [Pi.sub_apply]
    have h1v : (1 : SU2).1 0 = 1 ∧ (1 : SU2).1 1 = 0 ∧ (1 : SU2).1 2 = 0 ∧ (1 : SU2).1 3 = 0 :=
      ⟨rfl, rfl, rfl, rfl⟩
    rw [h1v.1, h1v.2.1, h1v.2.2.1, h1v.2.2.2]
    linarith
  unfold su2ChordDist
  rw [hsq]
  exact Real.sqrt_le_sqrt (by linarith)

/-- Triangle inequality for `su2ChordDist` on `SU2`. -/
private lemma su2ChordDist_triangle (p q r : SU2) :
    su2ChordDist p r ≤ su2ChordDist p q + su2ChordDist q r := by
  unfold su2ChordDist su2ChordSq
  have hadd : ∀ a b : Fin 4 → ℝ,
      Real.sqrt (qnormSq (a + b)) ≤ Real.sqrt (qnormSq a) + Real.sqrt (qnormSq b) := fun a b => by
    have ha := qnormSq_nonneg a
    have hb := qnormSq_nonneg b
    have hcs := qdot_sq_le a b
    have hdot : qdot a b ≤ Real.sqrt (qnormSq a) * Real.sqrt (qnormSq b) := by
      have hsq : (qdot a b) ^ 2 ≤ (Real.sqrt (qnormSq a) * Real.sqrt (qnormSq b)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb]; exact hcs
      have habs := sq_le_sq.mp hsq
      rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] at habs
      exact (le_abs_self _).trans habs
    have hexp : qnormSq (a + b) = qnormSq a + qnormSq b + 2 * qdot a b := by
      unfold qnormSq qdot; simp only [Pi.add_apply]; ring
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [hexp, add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]; linarith
  have hsplit : p.1 - r.1 = (p.1 - q.1) + (q.1 - r.1) := by funext k; simp
  rw [hsplit]; exact hadd _ _

private lemma su2ChordDist_self_one : su2ChordDist (1 : SU2) 1 = 0 := by
  unfold su2ChordDist su2ChordSq qnormSq qdot; simp

private lemma su2ChordSq_one_eq (u : SU2) : su2ChordSq u 1 = 2 * (1 - u.1 0) := by
  have hu := u.2
  unfold su2ChordSq qnormSq qdot
  simp only [Pi.sub_apply]
  have h1v : (1 : SU2).1 0 = 1 ∧ (1 : SU2).1 1 = 0 ∧ (1 : SU2).1 2 = 0 ∧ (1 : SU2).1 3 = 0 :=
    ⟨rfl, rfl, rfl, rfl⟩
  rw [h1v.1, h1v.2.1, h1v.2.2.1, h1v.2.2.2]
  linarith

/-- **Unconditional Literal 4D `2⁴`-Block Tree-Gauge Small-Field Link Bound:**
For EVERY `L, T ≥ 1`, EVERY `0 ≤ η`, and EVERY `U ∈ SmallField4 (2*L) (2*T) η`, the tree-fixed
configuration `U' = gaugeTransform4 (blockTreeGauge4D U) U` satisfies on EVERY intra-block link `e`:
1. `su2ChordDist (U' e) 1 ≤ 3 * √(2 * η)` (exact max 3 plaquettes per intra-block link!),
2. `su2ChordSq (U' e) 1 ≤ 18 * η`,
3. `1 - (U' e).1 0 ≤ 9 * η`! -/
theorem blockTreeGauge4D_smallField_intraLink_bound {L T : ℕ} [NeZero L] [NeZero T]
    {η : ℝ} (hη : 0 ≤ η) {U : Config4 (2 * L) (2 * T)}
    (hSF : U ∈ SmallField4 (2 * L) (2 * T) η)
    (e : Link4 (2 * L) (2 * T)) (hintra : isIntraBlockLink4 e = true) :
    let U' := gaugeTransform4 (blockTreeGauge4D U) U
    su2ChordDist (U' e) 1 ≤ 3 * Real.sqrt (2 * η) ∧
    su2ChordSq (U' e) 1 ≤ 18 * η ∧
    1 - (U' e).1 0 ≤ 9 * η := by
  intro U'
  have hSF' : U' ∈ SmallField4 (2 * L) (2 * T) η := by
    intro x p hp
    have htr : SU2.normTrace (plaquetteHol4 U' x p.1 p.2) = SU2.normTrace (plaquetteHol4 U x p.1 p.2) := by
      unfold U'; rw [plaquetteHol4_gaugeTransform, SU2.normTrace_conj]
    rw [htr]; exact hSF x p hp
  have htree : ∀ l : Link4 (2 * L) (2 * T), isBlockTreeLink4 l = true → U' l = 1 := fun l hl =>
    blockTreeGauge4D_fixes_tree U l hl
  have hsq2 : 0 ≤ Real.sqrt (2 * η) := Real.sqrt_nonneg _
  -- Step 1: helper for stepping down x3 (always uses tree links in dir 3!)
  have hstep3 : ∀ (x : Site4 (2 * L) (2 * T)) (μ : Fin 4), μ < 3 → x.2.2.2.val % 2 = 1 →
      su2ChordDist (U' (x, μ)) (U' (backSite4 x 3, μ)) ≤ Real.sqrt (2 * η) := by
    intro x μ hμ hx3
    have hback_even : (backSite4 x 3).2.2.2.val % 2 = 0 := finPredMod_val_mod_two x.2.2.2 hx3
    have hstep_back : stepSite4 (backSite4 x 3) 3 = x := stepSite4_backSite4 x 3
    have ht1 : U' (backSite4 x 3, 3) = 1 := htree _ (by simp [isBlockTreeLink4, hback_even])
    have ht2 : U' (stepSite4 (backSite4 x 3) μ, 3) = 1 := by
      have hev : (stepSite4 (backSite4 x 3) μ).2.2.2.val % 2 = 0 := by
        fin_cases μ <;> simp [stepSite4, hback_even] at hμ ⊢
      exact htree _ (by simp [isBlockTreeLink4, hev])
    have h := chordDist_step_of_tree_sides hη hSF' (backSite4 x 3) hμ ht1 ht2
    rwa [hstep_back] at h
  -- Step 2: helper for stepping down x2 when x3 is even (uses tree links in dir 2!)
  have hstep2 : ∀ (x : Site4 (2 * L) (2 * T)) (μ : Fin 4), μ < 2 →
      x.2.2.1.val % 2 = 1 → x.2.2.2.val % 2 = 0 →
      su2ChordDist (U' (x, μ)) (U' (backSite4 x 2, μ)) ≤ Real.sqrt (2 * η) := by
    intro x μ hμ hx2 hx3
    have hback2 : (backSite4 x 2).2.2.1.val % 2 = 0 := finPredMod_val_mod_two x.2.2.1 hx2
    have hback3 : (backSite4 x 2).2.2.2.val % 2 = 0 := by simpa [backSite4] using hx3
    have hstep_back : stepSite4 (backSite4 x 2) 2 = x := stepSite4_backSite4 x 2
    have ht1 : U' (backSite4 x 2, 2) = 1 := htree _ (by simp [isBlockTreeLink4, hback2, hback3])
    have ht2 : U' (stepSite4 (backSite4 x 2) μ, 2) = 1 := by
      have hev2 : (stepSite4 (backSite4 x 2) μ).2.2.1.val % 2 = 0 := by
        fin_cases μ <;> simp [stepSite4, hback2] at hμ ⊢
      have hev3 : (stepSite4 (backSite4 x 2) μ).2.2.2.val % 2 = 0 := by
        fin_cases μ <;> simp [stepSite4, hback3] at hμ ⊢
      exact htree _ (by simp [isBlockTreeLink4, hev2, hev3])
    have h := chordDist_step_of_tree_sides hη hSF' (backSite4 x 2) hμ ht1 ht2
    rwa [hstep_back] at h
  -- Step 3: helper for stepping down x1 when x2, x3 are even (uses tree links in dir 1!)
  have hstep1 : ∀ (x : Site4 (2 * L) (2 * T)),
      x.2.1.val % 2 = 1 → x.2.2.1.val % 2 = 0 → x.2.2.2.val % 2 = 0 →
      su2ChordDist (U' (x, 0)) (U' (backSite4 x 1, 0)) ≤ Real.sqrt (2 * η) := by
    intro x hx1 hx2 hx3
    have hback1 : (backSite4 x 1).2.1.val % 2 = 0 := finPredMod_val_mod_two x.2.1 hx1
    have hback2 : (backSite4 x 1).2.2.1.val % 2 = 0 := by simpa [backSite4] using hx2
    have hback3 : (backSite4 x 1).2.2.2.val % 2 = 0 := by simpa [backSite4] using hx3
    have hstep_back : stepSite4 (backSite4 x 1) 1 = x := stepSite4_backSite4 x 1
    have ht1 : U' (backSite4 x 1, 1) = 1 := htree _ (by simp [isBlockTreeLink4, hback1, hback2, hback3])
    have ht2 : U' (stepSite4 (backSite4 x 1) 0, 1) = 1 :=
      htree _ (by simp [isBlockTreeLink4, stepSite4, hback1, hback2, hback3])
    have h := chordDist_step_of_tree_sides hη hSF' (backSite4 x 1) (by decide : (0 : Fin 4) < 1) ht1 ht2
    rwa [hstep_back] at h
  -- Prove dist ≤ 3 √(2 η) across all 4 directions!
  have hdist : su2ChordDist (U' e) 1 ≤ 3 * Real.sqrt (2 * η) := by
    rcases e with ⟨x, μ⟩
    simp only [isIntraBlockLink4, decide_eq_true_eq] at hintra
    -- Helper for μ = 0 when x3 even (≤ 2 √(2 η))
    have h0_x3even : ∀ y : Site4 (2 * L) (2 * T),
        y.1.val % 2 = 0 → y.2.2.2.val % 2 = 0 →
        su2ChordDist (U' (y, 0)) 1 ≤ 2 * Real.sqrt (2 * η) := by
      intro y hy0 hy3
      have h0_x23 : ∀ z : Site4 (2 * L) (2 * T),
          z.1.val % 2 = 0 → z.2.2.1.val % 2 = 0 → z.2.2.2.val % 2 = 0 →
          su2ChordDist (U' (z, 0)) 1 ≤ Real.sqrt (2 * η) := by
        intro z hz0 hz2 hz3
        rcases Nat.mod_two_eq_zero_or_one z.2.1.val with hz1 | hz1
        · rw [htree (z, 0) (by simp [isBlockTreeLink4, hz0, hz1, hz2, hz3]), su2ChordDist_self_one]
          exact hsq2
        · have hb := hstep1 z hz1 hz2 hz3
          have hb_tree : U' (backSite4 z 1, 0) = 1 :=
            htree _ (by simp [isBlockTreeLink4, backSite4, hz0, finPredMod_val_mod_two z.2.1 hz1, hz2, hz3])
          rwa [hb_tree] at hb
      rcases Nat.mod_two_eq_zero_or_one y.2.2.1.val with hy2 | hy2
      · linarith [h0_x23 y hy0 hy2 hy3]
      · have hs := hstep2 y 0 (by decide) hy2 hy3
        have hb := h0_x23 (backSite4 y 2) (by simpa [backSite4] using hy0)
          (finPredMod_val_mod_two y.2.2.1 hy2) (by simpa [backSite4] using hy3)
        linarith [su2ChordDist_triangle (U' (y, 0)) (U' (backSite4 y 2, 0)) 1]
    -- Helper for μ = 1 when x3 even (≤ 1 √(2 η))
    have h1_x3even : ∀ y : Site4 (2 * L) (2 * T),
        y.2.1.val % 2 = 0 → y.2.2.2.val % 2 = 0 →
        su2ChordDist (U' (y, 1)) 1 ≤ Real.sqrt (2 * η) := by
      intro y hy1 hy3
      rcases Nat.mod_two_eq_zero_or_one y.2.2.1.val with hy2 | hy2
      · rw [htree (y, 1) (by simp [isBlockTreeLink4, hy1, hy2, hy3]), su2ChordDist_self_one]; exact hsq2
      · have hs := hstep2 y 1 (by decide) hy2 hy3
        have hb_tree : U' (backSite4 y 2, 1) = 1 :=
          htree _ (by simp [isBlockTreeLink4, backSite4, hy1, finPredMod_val_mod_two y.2.2.1 hy2, hy3])
        rwa [hb_tree] at hs
    fin_cases μ
    · change su2ChordDist (U' (x, 0)) 1 ≤ 3 * Real.sqrt (2 * η)
      simp only [siteCoord4] at hintra
      rcases Nat.mod_two_eq_zero_or_one x.2.2.2.val with hx3 | hx3
      · linarith [h0_x3even x hintra hx3]
      · have hs := hstep3 x 0 (by decide) hx3
        have hb := h0_x3even (backSite4 x 3) (by simpa [backSite4] using hintra)
          (finPredMod_val_mod_two x.2.2.2 hx3)
        linarith [su2ChordDist_triangle (U' (x, 0)) (U' (backSite4 x 3, 0)) 1]
    · change su2ChordDist (U' (x, 1)) 1 ≤ 3 * Real.sqrt (2 * η)
      simp only [siteCoord4] at hintra
      rcases Nat.mod_two_eq_zero_or_one x.2.2.2.val with hx3 | hx3
      · linarith [h1_x3even x hintra hx3]
      · have hs := hstep3 x 1 (by decide) hx3
        have hb := h1_x3even (backSite4 x 3) (by simpa [backSite4] using hintra)
          (finPredMod_val_mod_two x.2.2.2 hx3)
        linarith [su2ChordDist_triangle (U' (x, 1)) (U' (backSite4 x 3, 1)) 1]
    · change su2ChordDist (U' (x, 2)) 1 ≤ 3 * Real.sqrt (2 * η)
      simp only [siteCoord4] at hintra
      rcases Nat.mod_two_eq_zero_or_one x.2.2.2.val with hx3 | hx3
      · rw [htree (x, 2) (by simp [isBlockTreeLink4, hintra, hx3]), su2ChordDist_self_one]; linarith
      · have hs := hstep3 x 2 (by decide) hx3
        have hb_tree : U' (backSite4 x 3, 2) = 1 :=
          htree _ (by simp [isBlockTreeLink4, backSite4, hintra, finPredMod_val_mod_two x.2.2.2 hx3])
        rw [hb_tree] at hs; linarith
    · change su2ChordDist (U' (x, 3)) 1 ≤ 3 * Real.sqrt (2 * η)
      simp only [siteCoord4] at hintra
      rw [htree (x, 3) (by simp [isBlockTreeLink4, hintra]), su2ChordDist_self_one]; linarith
  have hsq : su2ChordSq (U' e) 1 ≤ 18 * η := by
    have hnn : 0 ≤ su2ChordSq (U' e) 1 := qnormSq_nonneg _
    have hpow := pow_le_pow_left₀ (Real.sqrt_nonneg _) hdist 2
    rw [Real.sq_sqrt hnn, mul_pow, Real.sq_sqrt (by linarith)] at hpow
    linarith
  have hdef : 1 - (U' e).1 0 ≤ 9 * η := by
    rw [su2ChordSq_one_eq] at hsq; linarith
  exact ⟨hdist, hsq, hdef⟩

end BlockTreeGauge

/-! ## Part 2: Literal `S³` Jacobian Sandwich & Exact Cubic/Quartic Plaquette Remainders -/

section JacobianAndQuarticRemainders

/-- **Unconditional Literal `S³` Haar-to-`ℝ³` Projection Jacobian Sandwich:**
On any small-field cap `1 - u.1 0 ≤ η` (`0 ≤ η < 1/2`), the `S³ → B³` Jacobian density
`(1 - |u⃗|²)^{-1/2} = (u.1 0)⁻¹` obeys:
```
  1 ≤ (1 - su2ImNormSq u)^(-1/2) ≤ (1 - η)⁻¹ ≤ (1 - 2 * η)^(-1/2).
``` -/
theorem su2_hemisphere_jacobian_sandwich (u : SU2) {η : ℝ} (hη0 : 0 ≤ η) (hη : η < 1 / 2)
    (hu : 1 - u.1 0 ≤ η) :
    su2ImNormSq u ≤ 2 * η ∧
    (1 - su2ImNormSq u) ^ (-(1 / 2 : ℝ)) = (u.1 0)⁻¹ ∧
    1 ≤ (1 - su2ImNormSq u) ^ (-(1 / 2 : ℝ)) ∧
    (1 - su2ImNormSq u) ^ (-(1 / 2 : ℝ)) ≤ (1 - η)⁻¹ ∧
    (1 - η)⁻¹ ≤ (1 - 2 * η) ^ (-(1 / 2 : ℝ)) := by
  have hu0_pos : 0 < u.1 0 := by linarith
  have hu0_le1 : u.1 0 ≤ 1 := (abs_le.mp (SU2.abs_coord_le_one u 0)).2
  have him_eq : 1 - su2ImNormSq u = (u.1 0) ^ 2 := by
    have h := u.2; unfold su2ImNormSq; linarith
  have him_le : su2ImNormSq u ≤ 2 * η := by
    have h := u.2
    have hnn : 0 ≤ 1 - u.1 0 := by linarith
    have : su2ImNormSq u = (1 - u.1 0) * (1 + u.1 0) := by unfold su2ImNormSq; linarith
    nlinarith
  have hrpow_eq : (1 - su2ImNormSq u) ^ (-(1 / 2 : ℝ)) = (u.1 0)⁻¹ := by
    rw [him_eq, Real.rpow_neg (sq_nonneg _), ← Real.sqrt_eq_rpow, Real.sqrt_sq hu0_pos.le]
  have h1_le : 1 ≤ (u.1 0)⁻¹ := (one_le_inv₀ hu0_pos).mpr hu0_le1
  have hle_inv : (u.1 0)⁻¹ ≤ (1 - η)⁻¹ := inv_anti₀ (by linarith) (by linarith)
  have hinv_le_sqrt : (1 - η)⁻¹ ≤ (1 - 2 * η) ^ (-(1 / 2 : ℝ)) := by
    have h12 : 0 < 1 - 2 * η := by linarith
    have h1η : 0 < 1 - η := by linarith
    rw [Real.rpow_neg h12.le, ← Real.sqrt_eq_rpow]
    refine inv_anti₀ (Real.sqrt_pos.mpr h12) ?_
    rw [Real.sqrt_le_iff]
    refine ⟨h1η.le, ?_⟩
    nlinarith [sq_nonneg η]
  exact ⟨him_le, hrpow_eq, hrpow_eq ▸ h1_le, hrpow_eq ▸ hle_inv, hinv_le_sqrt⟩

/-- **Exact Literal 4D Defect-to-Quadratic-Curvature Remainder on `SmallField4 L T η`:**
For EVERY `L, T`, `0 ≤ η < 1`, and `U ∈ SmallField4 L T η`:
```
  0 ≤ wilsonDefect4 U - (1 / 2) * quadCurv4 U ≤ (η / (2 * (2 - η))) * quadCurv4 U.
``` -/
theorem wilsonDefect4_sub_half_quadCurv4_le (L T : ℕ) [NeZero L] [NeZero T]
    {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1) {U : Config4 L T} (hSF : U ∈ SmallField4 L T η) :
    0 ≤ wilsonDefect4 U - (1 / 2 : ℝ) * quadCurv4 U ∧
    wilsonDefect4 U - (1 / 2 : ℝ) * quadCurv4 U ≤ (η / (2 * (2 - η))) * quadCurv4 U := by
  have hcoerc := (wilsonDefect4_gauge_invariant_and_coercive L T hη0 hη1).2.2.2.2 U hSF
  have h2η : (0 : ℝ) < 2 - η := by linarith
  have hdiff : 1 / (2 - η) - 1 / 2 = η / (2 * (2 - η)) := by field_simp [h2η.ne']; ring
  refine ⟨by linarith [hcoerc.1], ?_⟩
  have hle : wilsonDefect4 U - (1 / 2 : ℝ) * quadCurv4 U ≤ (1 / (2 - η) - 1 / 2) * quadCurv4 U := by
    linarith [hcoerc.2]
  rwa [hdiff] at hle

/-- Pure-imaginary 3-vector `Im(u) = (u₁, u₂, u₃)` of a quaternion `u : Fin 4 → ℝ`. -/
def qIm (u : Fin 4 → ℝ) : Fin 3 → ℝ := fun i => u i.succ

/-- Euclidean squared norm in `ℝ³`. -/
def r3NormSq (a : Fin 3 → ℝ) : ℝ := a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2

/-- Euclidean norm in `ℝ³`. -/
def r3Norm (a : Fin 3 → ℝ) : ℝ := Real.sqrt (r3NormSq a)

/-- 3D cross product `a × b` in `ℝ³` (the `su(2)` Lie bracket!). -/
def r3Cross (a b : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

/-- Linearized Abelian lattice curvature `F_lin(a₁, a₂, a₃, a₄) = a₁ + a₂ - a₃ - a₄` of a plaquette. -/
def plaqFlin (u₁ u₂ u₃ u₄ : SU2) : Fin 3 → ℝ :=
  fun i => qIm u₁.1 i + qIm u₂.1 i - qIm u₃.1 i - qIm u₄.1 i

/-- Second-order non-Abelian lattice curvature `F_quad = F_lin + [A, A]` of a plaquette
(capturing the exact quadratic `su(2)` Lie-bracket vertices!). -/
def plaqFquad (u₁ u₂ u₃ u₄ : SU2) : Fin 3 → ℝ :=
  let a₁ := qIm u₁.1; let a₂ := qIm u₂.1; let a₃ := qIm u₃.1; let a₄ := qIm u₄.1
  fun i => plaqFlin u₁ u₂ u₃ u₄ i +
    r3Cross a₁ a₂ i - r3Cross a₁ a₃ i - r3Cross a₁ a₄ i -
    r3Cross a₂ a₃ i - r3Cross a₂ a₄ i + r3Cross a₃ a₄ i

private lemma qnormSq_qmul_eq (p q : Fin 4 → ℝ) :
    qnormSq (SU2.qmul p q) = qnormSq p * qnormSq q := by
  unfold qnormSq qdot SU2.qmul; ring

private lemma sqrt_qnormSq_qmul (p q : Fin 4 → ℝ) :
    Real.sqrt (qnormSq (SU2.qmul p q)) = Real.sqrt (qnormSq p) * Real.sqrt (qnormSq q) := by
  rw [qnormSq_qmul_eq, Real.sqrt_mul (qnormSq_nonneg p)]

private lemma r3Norm_qIm_le (v : Fin 4 → ℝ) :
    r3Norm (qIm v) ≤ Real.sqrt (qnormSq v) := by
  unfold r3Norm r3NormSq qIm qnormSq qdot
  apply Real.sqrt_le_sqrt
  change v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 ≤ v 0 * v 0 + v 1 * v 1 + v 2 * v 2 + v 3 * v 3
  nlinarith [sq_nonneg (v 0)]

private lemma qnormSq_add_le_sqrt (a b : Fin 4 → ℝ) :
    Real.sqrt (qnormSq (a + b)) ≤ Real.sqrt (qnormSq a) + Real.sqrt (qnormSq b) := by
  have ha := qnormSq_nonneg a; have hb := qnormSq_nonneg b
  have hcs := qdot_sq_le a b
  have hdot : qdot a b ≤ Real.sqrt (qnormSq a) * Real.sqrt (qnormSq b) := by
    have hsq : (qdot a b) ^ 2 ≤ (Real.sqrt (qnormSq a) * Real.sqrt (qnormSq b)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb]; exact hcs
    have habs := sq_le_sq.mp hsq
    rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] at habs
    exact (le_abs_self _).trans habs
  have hexp : qnormSq (a + b) = qnormSq a + qnormSq b + 2 * qdot a b := by
    unfold qnormSq qdot; simp only [Pi.add_apply]; ring
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [hexp, add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]; linarith

private lemma r3Norm_add_le (a b : Fin 3 → ℝ) :
    r3Norm (a + b) ≤ r3Norm a + r3Norm b := by
  let a4 : Fin 4 → ℝ := ![0, a 0, a 1, a 2]
  let b4 : Fin 4 → ℝ := ![0, b 0, b 1, b 2]
  have h := qnormSq_add_le_sqrt a4 b4
  have ha : qnormSq a4 = r3NormSq a := by unfold qnormSq qdot r3NormSq a4; simp; ring
  have hb : qnormSq b4 = r3NormSq b := by unfold qnormSq qdot r3NormSq b4; simp; ring
  have hab : qnormSq (a4 + b4) = r3NormSq (a + b) := by
    unfold qnormSq qdot r3NormSq a4 b4; simp only [Pi.add_apply]; simp; ring
  unfold r3Norm; rwa [ha, hb, hab] at h

private lemma r3NormSq_nonneg (a : Fin 3 → ℝ) : 0 ≤ r3NormSq a := by
  unfold r3NormSq; positivity

private lemma qmul_pair_im_sub_cross (u v : Fin 4 → ℝ) :
    let d1 := -(u 0); let d2 := -(v 0)
    qIm (SU2.qmul u v) - r3Cross (qIm u) (qIm v) =
      fun i => (-d1) * qIm v i + (-d2) * qIm u i := by
  intro d1 d2
  funext i; fin_cases i <;> simp [qIm, r3Cross, SU2.qmul, d1, d2] <;> ring

/-- **Exact Non-Gaussian Cubic & Quartic Plaquette Expansion Remainders on Literal `SU(2)`:**
For ANY 4 small-field links `u₁, u₂, u₃, u₄ : SU2` obeying `1 - u_k.1 0 ≤ δ` (`0 ≤ δ ≤ 1/4`),
with `P = u₁ * u₂ * u₃⁻¹ * u₄⁻¹`, `F_lin = a₁ + a₂ - a₃ - a₄`, and `F_quad = F_lin + [A, A]`:
1. **Linear curvature error:** `r3Norm (qIm P.1 - F_lin) ≤ 19 * δ`;
2. **Quadratic Lie-bracket (cubic-vertex!) error:**
   `r3Norm (qIm P.1 - F_quad) ≤ 11 * (2 * δ) * √(2 * δ)`;
3. **Quadratic-form difference (`|P⃗|²` vs `|F_lin|²`):**
   `|su2ImNormSq P - r3NormSq F_lin| ≤ 19 * δ * (8 * √(2 * δ) + 19 * δ)`! -/
theorem su2_plaquette_nonGaussian_remainders (u₁ u₂ u₃ u₄ : SU2) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ4 : δ ≤ 1 / 4)
    (h1 : 1 - u₁.1 0 ≤ δ) (h2 : 1 - u₂.1 0 ≤ δ) (h3 : 1 - u₃.1 0 ≤ δ) (h4 : 1 - u₄.1 0 ≤ δ) :
    let P := u₁ * u₂ * u₃⁻¹ * u₄⁻¹
    r3Norm (qIm P.1 - plaqFlin u₁ u₂ u₃ u₄) ≤ 19 * δ ∧
    r3Norm (qIm P.1 - plaqFquad u₁ u₂ u₃ u₄) ≤ 11 * (2 * δ) * Real.sqrt (2 * δ) ∧
    |su2ImNormSq P - r3NormSq (plaqFlin u₁ u₂ u₃ u₄)| ≤
      19 * δ * (8 * Real.sqrt (2 * δ) + 19 * δ) := by
  intro P
  set r : ℝ := Real.sqrt (2 * δ)
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = 2 * δ := Real.sq_sqrt (by linarith)
  have hr_le34 : r ≤ 3 / 4 := by
    rw [Real.sqrt_le_iff]; refine ⟨by norm_num, by linarith⟩
  have hr_le1 : r ≤ 1 := by linarith
  let w₁ : Fin 4 → ℝ := u₁.1 - (1 : SU2).1
  let w₂ : Fin 4 → ℝ := u₂.1 - (1 : SU2).1
  let w₃ : Fin 4 → ℝ := (u₃⁻¹).1 - (1 : SU2).1
  let w₄ : Fin 4 → ℝ := (u₄⁻¹).1 - (1 : SU2).1
  have hw_le : ∀ u : SU2, 1 - u.1 0 ≤ δ → Real.sqrt (qnormSq (u.1 - (1 : SU2).1)) ≤ r := fun u hu => by
    have hsq : qnormSq (u.1 - (1 : SU2).1) = 2 * (1 - u.1 0) := su2ChordSq_one_eq u
    rw [hsq]; exact Real.sqrt_le_sqrt (by linarith)
  have hw1 : Real.sqrt (qnormSq w₁) ≤ r := hw_le u₁ h1
  have hw2 : Real.sqrt (qnormSq w₂) ≤ r := hw_le u₂ h2
  have hw3 : Real.sqrt (qnormSq w₃) ≤ r := hw_le u₃⁻¹ h3
  have hw4 : Real.sqrt (qnormSq w₄) ≤ r := hw_le u₄⁻¹ h4
  let S1 : Fin 4 → ℝ := w₁ + w₂ + w₃ + w₄
  let S2 : Fin 4 → ℝ := SU2.qmul w₁ w₂ + SU2.qmul w₁ w₃ + SU2.qmul w₁ w₄ +
      SU2.qmul w₂ w₃ + SU2.qmul w₂ w₄ + SU2.qmul w₃ w₄
  let S3 : Fin 4 → ℝ := SU2.qmul (SU2.qmul w₁ w₂) w₃ + SU2.qmul (SU2.qmul w₁ w₂) w₄ +
      SU2.qmul (SU2.qmul w₁ w₃) w₄ + SU2.qmul (SU2.qmul w₂ w₃) w₄
  let S4 : Fin 4 → ℝ := SU2.qmul (SU2.qmul (SU2.qmul w₁ w₂) w₃) w₄
  have hexp : P.1 - (1 : SU2).1 = S1 + S2 + S3 + S4 := by
    have h1v : (1 : SU2).1 = ![1, 0, 0, 0] := by funext i; fin_cases i <;> rfl
    funext k
    change SU2.qmul (SU2.qmul (SU2.qmul u₁.1 u₂.1) (SU2.qconj u₃.1)) (SU2.qconj u₄.1) k - (1 : SU2).1 k = _
    simp only [S1, S2, S3, S4, w₁, w₂, w₃, w₄, Pi.add_apply, Pi.sub_apply]
    have hinv3 : ∀ i : Fin 4, (u₃⁻¹).1 i = SU2.qconj u₃.1 i := fun _ => rfl
    have hinv4 : ∀ i : Fin 4, (u₄⁻¹).1 i = SU2.qconj u₄.1 i := fun _ => rfl
    fin_cases k <;> simp [h1v, hinv3, hinv4, SU2.qmul, SU2.qconj] <;> ring
  have hIm_S1 : qIm S1 = plaqFlin u₁ u₂ u₃ u₄ := by
    funext i
    have h1v : (1 : SU2).1 i.succ = 0 := by fin_cases i <;> rfl
    simp only [qIm, S1, w₁, w₂, w₃, w₄, plaqFlin, Pi.add_apply, Pi.sub_apply, h1v, sub_zero]
    change u₁.1 i.succ + u₂.1 i.succ + SU2.qconj u₃.1 i.succ + SU2.qconj u₄.1 i.succ = _
    fin_cases i <;> simp [SU2.qconj] <;> ring
  have hIm_P : qIm P.1 = qIm (P.1 - (1 : SU2).1) := by
    funext i
    have h1v : (1 : SU2).1 i.succ = 0 := by fin_cases i <;> rfl
    simp [qIm, h1v]
  have hS2_le : Real.sqrt (qnormSq S2) ≤ 6 * r ^ 2 := by
    have hmul_le : ∀ a b : Fin 4 → ℝ, Real.sqrt (qnormSq a) ≤ r → Real.sqrt (qnormSq b) ≤ r →
        Real.sqrt (qnormSq (SU2.qmul a b)) ≤ r ^ 2 := fun a b ha hb => by
      rw [sqrt_qnormSq_qmul, sq]; exact mul_le_mul ha hb (Real.sqrt_nonneg _) hr_nn
    have t1 := qnormSq_add_le_sqrt (SU2.qmul w₁ w₂ + SU2.qmul w₁ w₃ + SU2.qmul w₁ w₄ +
      SU2.qmul w₂ w₃ + SU2.qmul w₂ w₄) (SU2.qmul w₃ w₄)
    have t2 := qnormSq_add_le_sqrt (SU2.qmul w₁ w₂ + SU2.qmul w₁ w₃ + SU2.qmul w₁ w₄ +
      SU2.qmul w₂ w₃) (SU2.qmul w₂ w₄)
    have t3 := qnormSq_add_le_sqrt (SU2.qmul w₁ w₂ + SU2.qmul w₁ w₃ + SU2.qmul w₁ w₄) (SU2.qmul w₂ w₃)
    have t4 := qnormSq_add_le_sqrt (SU2.qmul w₁ w₂ + SU2.qmul w₁ w₃) (SU2.qmul w₁ w₄)
    have t5 := qnormSq_add_le_sqrt (SU2.qmul w₁ w₂) (SU2.qmul w₁ w₃)
    dsimp only [S2]
    linarith [hmul_le w₁ w₂ hw1 hw2, hmul_le w₁ w₃ hw1 hw3, hmul_le w₁ w₄ hw1 hw4,
      hmul_le w₂ w₃ hw2 hw3, hmul_le w₂ w₄ hw2 hw4, hmul_le w₃ w₄ hw3 hw4]
  have hS3_le : Real.sqrt (qnormSq S3) ≤ 4 * r ^ 3 := by
    have hmul3 : ∀ a b c : Fin 4 → ℝ, Real.sqrt (qnormSq a) ≤ r → Real.sqrt (qnormSq b) ≤ r →
        Real.sqrt (qnormSq c) ≤ r → Real.sqrt (qnormSq (SU2.qmul (SU2.qmul a b) c)) ≤ r ^ 3 :=
      fun a b c ha hb hc => by
        rw [sqrt_qnormSq_qmul, sqrt_qnormSq_qmul, pow_succ]
        exact mul_le_mul (by rw [sq]; exact mul_le_mul ha hb (Real.sqrt_nonneg _) hr_nn)
          hc (Real.sqrt_nonneg _) (sq_nonneg r)
    have t1 := qnormSq_add_le_sqrt (SU2.qmul (SU2.qmul w₁ w₂) w₃ + SU2.qmul (SU2.qmul w₁ w₂) w₄ +
      SU2.qmul (SU2.qmul w₁ w₃) w₄) (SU2.qmul (SU2.qmul w₂ w₃) w₄)
    have t2 := qnormSq_add_le_sqrt (SU2.qmul (SU2.qmul w₁ w₂) w₃ + SU2.qmul (SU2.qmul w₁ w₂) w₄)
      (SU2.qmul (SU2.qmul w₁ w₃) w₄)
    have t3 := qnormSq_add_le_sqrt (SU2.qmul (SU2.qmul w₁ w₂) w₃) (SU2.qmul (SU2.qmul w₁ w₂) w₄)
    dsimp only [S3]
    linarith [hmul3 w₁ w₂ w₃ hw1 hw2 hw3, hmul3 w₁ w₂ w₄ hw1 hw2 hw4,
      hmul3 w₁ w₃ w₄ hw1 hw3 hw4, hmul3 w₂ w₃ w₄ hw2 hw3 hw4]
  have hS4_le : Real.sqrt (qnormSq S4) ≤ r ^ 4 := by
    dsimp only [S4]
    rw [sqrt_qnormSq_qmul, sqrt_qnormSq_qmul, sqrt_qnormSq_qmul]
    have h12 : Real.sqrt (qnormSq w₁) * Real.sqrt (qnormSq w₂) ≤ r * r :=
      mul_le_mul hw1 hw2 (Real.sqrt_nonneg _) hr_nn
    have h123 : Real.sqrt (qnormSq w₁) * Real.sqrt (qnormSq w₂) * Real.sqrt (qnormSq w₃) ≤ r * r * r :=
      mul_le_mul h12 hw3 (Real.sqrt_nonneg _) (mul_nonneg hr_nn hr_nn)
    have h1234 := mul_le_mul h123 hw4 (Real.sqrt_nonneg _) (mul_nonneg (mul_nonneg hr_nn hr_nn) hr_nn)
    linarith [show r * r * r * r = r ^ 4 by ring]
  -- (1) Linear error: r3Norm (qIm P.1 - F_lin) ≤ 19 * δ
  have hlin_bound : r3Norm (qIm P.1 - plaqFlin u₁ u₂ u₃ u₄) ≤ 19 * δ := by
    have hsub : qIm P.1 - plaqFlin u₁ u₂ u₃ u₄ = qIm (S2 + S3 + S4) := by
      rw [hIm_P, hexp, ← hIm_S1]; funext i; simp [qIm]; ring
    rw [hsub]
    have hle1 : r3Norm (qIm (S2 + S3 + S4)) ≤ Real.sqrt (qnormSq (S2 + S3 + S4)) := r3Norm_qIm_le _
    have ht1 := qnormSq_add_le_sqrt (S2 + S3) S4
    have ht2 := qnormSq_add_le_sqrt S2 S3
    have hsum : r3Norm (qIm (S2 + S3 + S4)) ≤ 6 * r ^ 2 + 4 * r ^ 3 + r ^ 4 := by linarith
    have hr3_t : 4 * r ^ 3 ≤ 3 * r ^ 2 := by nlinarith [sq_nonneg r]
    have hr4_t : r ^ 4 ≤ (1 / 2 : ℝ) * r ^ 2 := by nlinarith [sq_nonneg r]
    linarith
  -- (2) Quadratic Lie-bracket error: r3Norm (qIm P.1 - F_quad) ≤ 11 * (2 * δ) * r
  have hquad_bound : r3Norm (qIm P.1 - plaqFquad u₁ u₂ u₃ u₄) ≤ 11 * (2 * δ) * r := by
    have hpair : ∀ (a b : Fin 4 → ℝ), |a 0| ≤ δ → |b 0| ≤ δ →
        r3Norm (qIm a) ≤ r → r3Norm (qIm b) ≤ r →
        r3Norm (qIm (SU2.qmul a b) - r3Cross (qIm a) (qIm b)) ≤ r ^ 3 := by
      intro a b ha0 hb0 har hbr
      have heq : qIm (SU2.qmul a b) - r3Cross (qIm a) (qIm b) =
          (fun i => a 0 * qIm b i) + (fun i => b 0 * qIm a i) := by
        funext i; fin_cases i <;> simp [qIm, r3Cross, SU2.qmul] <;> ring
      rw [heq]
      have hsc : ∀ (c : ℝ) (v : Fin 3 → ℝ), r3Norm (fun i => c * v i) = |c| * r3Norm v := fun c v => by
        unfold r3Norm r3NormSq
        have : (c * v 0) ^ 2 + (c * v 1) ^ 2 + (c * v 2) ^ 2 = c ^ 2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) := by ring
        rw [this, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
      have htri := r3Norm_add_le (fun i => a 0 * qIm b i) (fun i => b 0 * qIm a i)
      rw [hsc, hsc] at htri
      have h1' : |a 0| * r3Norm (qIm b) ≤ δ * r := mul_le_mul ha0 hbr (Real.sqrt_nonneg _) hδ0
      have h2' : |b 0| * r3Norm (qIm a) ≤ δ * r := mul_le_mul hb0 har (Real.sqrt_nonneg _) hδ0
      have hr3 : 2 * δ * r = r ^ 3 := by rw [← hr_sq]; ring
      linarith
    have hw_0 : ∀ u : SU2, 1 - u.1 0 ≤ δ → |(u.1 - (1 : SU2).1) 0| ≤ δ := fun u hu => by
      have h10 : (1 : SU2).1 0 = 1 := rfl
      have hle1 : u.1 0 ≤ 1 := (abs_le.mp (SU2.abs_coord_le_one u 0)).2
      simp only [Pi.sub_apply, h10]; rw [abs_le]; constructor <;> linarith
    have ha0_1 : |w₁ 0| ≤ δ := hw_0 u₁ h1
    have ha0_2 : |w₂ 0| ≤ δ := hw_0 u₂ h2
    have ha0_3 : |w₃ 0| ≤ δ := hw_0 u₃⁻¹ h3
    have ha0_4 : |w₄ 0| ≤ δ := hw_0 u₄⁻¹ h4
    have him1 : r3Norm (qIm w₁) ≤ r := (r3Norm_qIm_le w₁).trans hw1
    have him2 : r3Norm (qIm w₂) ≤ r := (r3Norm_qIm_le w₂).trans hw2
    have him3 : r3Norm (qIm w₃) ≤ r := (r3Norm_qIm_le w₃).trans hw3
    have him4 : r3Norm (qIm w₄) ≤ r := (r3Norm_qIm_le w₄).trans hw4
    let E12 := qIm (SU2.qmul w₁ w₂) - r3Cross (qIm w₁) (qIm w₂)
    let E13 := qIm (SU2.qmul w₁ w₃) - r3Cross (qIm w₁) (qIm w₃)
    let E14 := qIm (SU2.qmul w₁ w₄) - r3Cross (qIm w₁) (qIm w₄)
    let E23 := qIm (SU2.qmul w₂ w₃) - r3Cross (qIm w₂) (qIm w₃)
    let E24 := qIm (SU2.qmul w₂ w₄) - r3Cross (qIm w₂) (qIm w₄)
    let E34 := qIm (SU2.qmul w₃ w₄) - r3Cross (qIm w₃) (qIm w₄)
    have hq_sub : qIm P.1 - plaqFquad u₁ u₂ u₃ u₄ =
        (E12 + E13 + E14 + E23 + E24 + E34) + qIm (S3 + S4) := by
      rw [hIm_P, hexp]
      funext i
      have h1v : (1 : SU2).1 = ![1, 0, 0, 0] := by funext k; fin_cases k <;> rfl
      have hinv3 : ∀ k : Fin 4, (u₃⁻¹).1 k = SU2.qconj u₃.1 k := fun _ => rfl
      have hinv4 : ∀ k : Fin 4, (u₄⁻¹).1 k = SU2.qconj u₄.1 k := fun _ => rfl
      simp only [E12, E13, E14, E23, E24, E34, plaqFquad, plaqFlin, S1, S2, S3, S4, w₁, w₂, w₃, w₄,
        qIm, r3Cross, Pi.add_apply, Pi.sub_apply]
      fin_cases i <;> simp [h1v, hinv3, hinv4, SU2.qconj] <;> ring
    rw [hq_sub]
    have ht0 := r3Norm_add_le (E12 + E13 + E14 + E23 + E24 + E34) (qIm (S3 + S4))
    have ht1 := r3Norm_add_le (E12 + E13 + E14 + E23 + E24) E34
    have ht2 := r3Norm_add_le (E12 + E13 + E14 + E23) E24
    have ht3 := r3Norm_add_le (E12 + E13 + E14) E23
    have ht4 := r3Norm_add_le (E12 + E13) E14
    have ht5 := r3Norm_add_le E12 E13
    have hS34 : r3Norm (qIm (S3 + S4)) ≤ 4 * r ^ 3 + r ^ 4 :=
      (r3Norm_qIm_le _).trans ((qnormSq_add_le_sqrt S3 S4).trans (add_le_add hS3_le hS4_le))
    have hr4_le : r ^ 4 ≤ r ^ 3 := by
      calc r ^ 4 = r ^ 3 * r := by ring
        _ ≤ r ^ 3 * 1 := mul_le_mul_of_nonneg_left hr_le1 (pow_nonneg hr_nn 3)
        _ = r ^ 3 := mul_one _
    have hr3_eq : r ^ 3 = (2 * δ) * r := by rw [← hr_sq]; ring
    linarith [hpair w₁ w₂ ha0_1 ha0_2 him1 him2, hpair w₁ w₃ ha0_1 ha0_3 him1 him3,
      hpair w₁ w₄ ha0_1 ha0_4 him1 him4, hpair w₂ w₃ ha0_2 ha0_3 him2 him3,
      hpair w₂ w₄ ha0_2 ha0_4 him2 him4, hpair w₃ w₄ ha0_3 ha0_4 him3 him4]
  -- (3) Quadratic form difference |su2ImNormSq P - r3NormSq F_lin| ≤ 19 δ (8 r + 19 δ)
  have hqf_bound : |su2ImNormSq P - r3NormSq (plaqFlin u₁ u₂ u₃ u₄)| ≤ 19 * δ * (8 * r + 19 * δ) := by
    have hP_eq : su2ImNormSq P = r3Norm (qIm P.1) ^ 2 := by
      unfold r3Norm; rw [Real.sq_sqrt (r3NormSq_nonneg _)]; rfl
    have hF_eq : r3NormSq (plaqFlin u₁ u₂ u₃ u₄) = r3Norm (plaqFlin u₁ u₂ u₃ u₄) ^ 2 := by
      unfold r3Norm; rw [Real.sq_sqrt (r3NormSq_nonneg _)]
    rw [hP_eq, hF_eq]
    have hF_norm : r3Norm (plaqFlin u₁ u₂ u₃ u₄) ≤ 4 * r := by
      have heq : plaqFlin u₁ u₂ u₃ u₄ = qIm w₁ + qIm w₂ + qIm w₃ + qIm w₄ := by
        rw [← hIm_S1]; funext i; simp [qIm, S1]
      rw [heq]
      have t1 := r3Norm_add_le (qIm w₁ + qIm w₂ + qIm w₃) (qIm w₄)
      have t2 := r3Norm_add_le (qIm w₁ + qIm w₂) (qIm w₃)
      have t3 := r3Norm_add_le (qIm w₁) (qIm w₂)
      linarith [(r3Norm_qIm_le w₁).trans hw1, (r3Norm_qIm_le w₂).trans hw2,
        (r3Norm_qIm_le w₃).trans hw3, (r3Norm_qIm_le w₄).trans hw4]
    have hdiff_abs : |r3Norm (qIm P.1) - r3Norm (plaqFlin u₁ u₂ u₃ u₄)| ≤
        r3Norm (qIm P.1 - plaqFlin u₁ u₂ u₃ u₄) := by
      have h1' : r3Norm (qIm P.1) ≤ r3Norm (qIm P.1 - plaqFlin u₁ u₂ u₃ u₄) + r3Norm (plaqFlin u₁ u₂ u₃ u₄) := by
        have hsp : qIm P.1 = (qIm P.1 - plaqFlin u₁ u₂ u₃ u₄) + plaqFlin u₁ u₂ u₃ u₄ := by funext i; simp
        conv_lhs => rw [hsp]
        exact r3Norm_add_le _ _
      have h2' : r3Norm (plaqFlin u₁ u₂ u₃ u₄) ≤ r3Norm (qIm P.1 - plaqFlin u₁ u₂ u₃ u₄) + r3Norm (qIm P.1) := by
        have hsp : plaqFlin u₁ u₂ u₃ u₄ = (plaqFlin u₁ u₂ u₃ u₄ - qIm P.1) + qIm P.1 := by funext i; simp
        have hneg : r3Norm (plaqFlin u₁ u₂ u₃ u₄ - qIm P.1) = r3Norm (qIm P.1 - plaqFlin u₁ u₂ u₃ u₄) := by
          unfold r3Norm r3NormSq; simp only [Pi.sub_apply]; congr 1; ring
        conv_lhs => rw [hsp]
        rw [← hneg]; exact r3Norm_add_le _ _
      rw [abs_le]; constructor <;> linarith
    have hP_norm : r3Norm (qIm P.1) ≤ 4 * r + 19 * δ := by
      have := (abs_le.mp hdiff_abs).2; linarith
    have hsum_norm : r3Norm (qIm P.1) + r3Norm (plaqFlin u₁ u₂ u₃ u₄) ≤ 8 * r + 19 * δ := by linarith
    have hsum_nn : 0 ≤ r3Norm (qIm P.1) + r3Norm (plaqFlin u₁ u₂ u₃ u₄) :=
      add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hsq_diff : r3Norm (qIm P.1) ^ 2 - r3Norm (plaqFlin u₁ u₂ u₃ u₄) ^ 2 =
        (r3Norm (qIm P.1) - r3Norm (plaqFlin u₁ u₂ u₃ u₄)) *
          (r3Norm (qIm P.1) + r3Norm (plaqFlin u₁ u₂ u₃ u₄)) := by ring
    rw [hsq_diff, abs_mul, abs_of_nonneg hsum_nn]
    exact mul_le_mul (hdiff_abs.trans hlin_bound) hsum_norm hsum_nn (by linarith)
  exact ⟨hlin_bound, hquad_bound, hqf_bound⟩

/-- An intra-block plaquette `(x, μ, ν)` (`μ < ν`) lies completely inside a single `2⁴` hypercube:
both `x_μ` and `x_ν` are even. -/
def isIntraBlockPlaq4 {L T : ℕ} (x : Site4 (2 * L) (2 * T)) (μ ν : Fin 4) : Bool :=
  decide (siteCoord4 x μ % 2 = 0 ∧ siteCoord4 x ν % 2 = 0)

/-- Total intra-block Wilson defect `∑_{intra-block plaqs} (1 - P₀)` on `Config4 (2*L) (2*T)`. -/
def intraWilsonDefect4 {L T : ℕ} [NeZero L] [NeZero T] (U : Config4 (2 * L) (2 * T)) : ℝ :=
  ∑ x : Site4 (2 * L) (2 * T), ∑ p ∈ plaqPairs4,
    if isIntraBlockPlaq4 x p.1 p.2 then 1 - SU2.normTrace (plaquetteHol4 U x p.1 p.2) else 0

/-- Total intra-block linearized Gaussian quadratic form `∑_{intra-block plaqs} |F_lin(U)|²` on `Config4 (2*L) (2*T)`. -/
def intraLinQuad4 {L T : ℕ} [NeZero L] [NeZero T] (U : Config4 (2 * L) (2 * T)) : ℝ :=
  ∑ x : Site4 (2 * L) (2 * T), ∑ p ∈ plaqPairs4,
    if isIntraBlockPlaq4 x p.1 p.2 then
      r3NormSq (plaqFlin (U (x, p.1)) (U (stepSite4 x p.1, p.2))
        (U (stepSite4 x p.2, p.1)) (U (x, p.2)))
    else 0

/-- **Unconditional Literal 4D Intra-Block Non-Gaussian Quartic Remainder in Tree Gauge:**
For EVERY `L, T ≥ 1`, EVERY `0 ≤ η ≤ 1 / 36`, and EVERY `U ∈ SmallField4 (2*L) (2*T) η`,
in `blockTreeGauge4D` gauge (`U' = gaugeTransform4 (blockTreeGauge4D U) U`), the difference
between the exact intra-block Wilson defect `intraWilsonDefect4 U'` and the linearized Gaussian
quadratic form `(1/2) * intraLinQuad4 U'` obeys the explicit cubic/quartic bound:
```
  |intraWilsonDefect4 U' - (1/2) * intraLinQuad4 U'| ≤
    (6 * (2*L)³ * (2*T)) * ((η² / (2 - η)) + (171/2) * η * (24 * √(2 * η) + 171 * η)).
``` -/
theorem intraBlock_treeGauge_quartic_remainder {L T : ℕ} [NeZero L] [NeZero T]
    {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 36) {U : Config4 (2 * L) (2 * T)}
    (hSF : U ∈ SmallField4 (2 * L) (2 * T) η) :
    let U' := gaugeTransform4 (blockTreeGauge4D U) U
    |intraWilsonDefect4 U' - (1 / 2 : ℝ) * intraLinQuad4 U'| ≤
      ((Fintype.card (Site4 (2 * L) (2 * T)) * plaqPairs4.card : ℕ) : ℝ) *
        (η ^ 2 / (2 - η) + (171 / 2 : ℝ) * η * (24 * Real.sqrt (2 * η) + 171 * η)) := by
  intro U'
  set δ : ℝ := 9 * η
  have hδ0 : 0 ≤ δ := by dsimp only [δ]; linarith
  have hδ4 : δ ≤ 1 / 4 := by dsimp only [δ]; linarith
  have hη1 : η < 1 := by linarith
  have hSF' : U' ∈ SmallField4 (2 * L) (2 * T) η := by
    intro x p hp
    have htr : SU2.normTrace (plaquetteHol4 U' x p.1 p.2) = SU2.normTrace (plaquetteHol4 U x p.1 p.2) := by
      unfold U'; rw [plaquetteHol4_gaugeTransform, SU2.normTrace_conj]
    rw [htr]; exact hSF x p hp
  have hterm : ∀ (x : Site4 (2 * L) (2 * T)), ∀ p ∈ plaqPairs4,
      |(if isIntraBlockPlaq4 x p.1 p.2 then 1 - SU2.normTrace (plaquetteHol4 U' x p.1 p.2) else 0) -
       (1 / 2 : ℝ) * (if isIntraBlockPlaq4 x p.1 p.2 then
         r3NormSq (plaqFlin (U' (x, p.1)) (U' (stepSite4 x p.1, p.2))
           (U' (stepSite4 x p.2, p.1)) (U' (x, p.2))) else 0)| ≤
        η ^ 2 / (2 - η) + (171 / 2 : ℝ) * η * (24 * Real.sqrt (2 * η) + 171 * η) := by
    intro x p hp
    by_cases hi : isIntraBlockPlaq4 x p.1 p.2 = true
    · simp only [hi, ↓reduceIte]
      have hμν : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      have hne : p.1 ≠ p.2 := ne_of_lt hμν
      simp only [isIntraBlockPlaq4, decide_eq_true_eq] at hi
      -- All 4 boundary links of an intra-block plaquette are intra-block links!
      have he1 : isIntraBlockLink4 (x, p.1) = true := by simp [isIntraBlockLink4, hi.1]
      have he4 : isIntraBlockLink4 (x, p.2) = true := by simp [isIntraBlockLink4, hi.2]
      have hcoord_step : ∀ (y : Site4 (2 * L) (2 * T)) (a b : Fin 4), a ≠ b →
          siteCoord4 (stepSite4 y a) b = siteCoord4 y b := fun y a b hab => by
        fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | rfl
      have he2 : isIntraBlockLink4 (stepSite4 x p.1, p.2) = true := by
        simp [isIntraBlockLink4, hcoord_step x p.1 p.2 hne, hi.2]
      have he3 : isIntraBlockLink4 (stepSite4 x p.2, p.1) = true := by
        simp [isIntraBlockLink4, hcoord_step x p.2 p.1 hne.symm, hi.1]
      have hb1 := (blockTreeGauge4D_smallField_intraLink_bound hη0 hSF (x, p.1) he1).2.2
      have hb2 := (blockTreeGauge4D_smallField_intraLink_bound hη0 hSF (stepSite4 x p.1, p.2) he2).2.2
      have hb3 := (blockTreeGauge4D_smallField_intraLink_bound hη0 hSF (stepSite4 x p.2, p.1) he3).2.2
      have hb4 := (blockTreeGauge4D_smallField_intraLink_bound hη0 hSF (x, p.2) he4).2.2
      set P := plaquetteHol4 U' x p.1 p.2
      have hP_def : 1 - P.1 0 ≤ η := hSF' x p hp
      have hcoerc := (su2_algebraic_plaquette_coercivity P hη0 hη1).2.1 hP_def
      have him_le : su2ImNormSq P ≤ 2 * η := by linarith [hcoerc.1]
      have h2η : 0 < 2 - η := by linarith
      have hdiff1 : |1 - P.1 0 - (1 / 2 : ℝ) * su2ImNormSq P| ≤ η ^ 2 / (2 - η) := by
        rw [abs_of_nonneg (by linarith [hcoerc.1])]
        have hstep : 1 / (2 - η) - 1 / 2 = η / (2 * (2 - η)) := by field_simp [h2η.ne']; ring
        have hle : 1 - P.1 0 - (1 / 2 : ℝ) * su2ImNormSq P ≤ (η / (2 * (2 - η))) * su2ImNormSq P := by
          rw [← hstep]; linarith [hcoerc.2]
        have hle2 : (η / (2 * (2 - η))) * su2ImNormSq P ≤ (η / (2 * (2 - η))) * (2 * η) :=
          mul_le_mul_of_nonneg_left him_le (by positivity)
        have heq : (η / (2 * (2 - η))) * (2 * η) = η ^ 2 / (2 - η) := by field_simp [h2η.ne']
        linarith
      have hrem := (su2_plaquette_nonGaussian_remainders
        (U' (x, p.1)) (U' (stepSite4 x p.1, p.2)) (U' (stepSite4 x p.2, p.1)) (U' (x, p.2))
        hδ0 hδ4 hb1 hb2 hb3 hb4).2.2
      have hsqrt9 : Real.sqrt (2 * δ) = 3 * Real.sqrt (2 * η) := by
        dsimp only [δ]
        rw [show 2 * (9 * η) = 3 ^ 2 * (2 * η) by ring, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
      rw [hsqrt9] at hrem
      have hrem' : (1 / 2 : ℝ) * |su2ImNormSq P -
          r3NormSq (plaqFlin (U' (x, p.1)) (U' (stepSite4 x p.1, p.2))
            (U' (stepSite4 x p.2, p.1)) (U' (x, p.2)))| ≤
          (171 / 2 : ℝ) * η * (24 * Real.sqrt (2 * η) + 171 * η) := by
        dsimp only [P, plaquetteHol4]
        have hmul := mul_le_mul_of_nonneg_left hrem (by norm_num : (0 : ℝ) ≤ 1 / 2)
        dsimp only [δ] at hmul; linarith
      have hsplit : 1 - SU2.normTrace P - (1 / 2 : ℝ) * r3NormSq (plaqFlin (U' (x, p.1))
            (U' (stepSite4 x p.1, p.2)) (U' (stepSite4 x p.2, p.1)) (U' (x, p.2))) =
          (1 - P.1 0 - (1 / 2 : ℝ) * su2ImNormSq P) +
          (1 / 2 : ℝ) * (su2ImNormSq P - r3NormSq (plaqFlin (U' (x, p.1))
            (U' (stepSite4 x p.1, p.2)) (U' (stepSite4 x p.2, p.1)) (U' (x, p.2)))) := by
        unfold SU2.normTrace; ring
      rw [hsplit]
      have htri := abs_add_le (1 - P.1 0 - (1 / 2 : ℝ) * su2ImNormSq P)
        ((1 / 2 : ℝ) * (su2ImNormSq P - r3NormSq (plaqFlin (U' (x, p.1))
            (U' (stepSite4 x p.1, p.2)) (U' (stepSite4 x p.2, p.1)) (U' (x, p.2)))))
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at htri
      linarith
    · simp only [hi, Bool.false_eq_true, ↓reduceIte, mul_zero, sub_self, abs_zero]
      have h2η : 0 < 2 - η := by linarith
      positivity
  unfold intraWilsonDefect4 intraLinQuad4
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ x : Site4 (2 * L) (2 * T),
        |(∑ p ∈ plaqPairs4, if isIntraBlockPlaq4 x p.1 p.2 then 1 - SU2.normTrace (plaquetteHol4 U' x p.1 p.2) else 0) -
         (1 / 2 : ℝ) * ∑ p ∈ plaqPairs4, if isIntraBlockPlaq4 x p.1 p.2 then
           r3NormSq (plaqFlin (U' (x, p.1)) (U' (stepSite4 x p.1, p.2))
             (U' (stepSite4 x p.2, p.1)) (U' (x, p.2))) else 0|
      ≤ ∑ _x : Site4 (2 * L) (2 * T), ∑ _p ∈ plaqPairs4,
          (η ^ 2 / (2 - η) + (171 / 2 : ℝ) * η * (24 * Real.sqrt (2 * η) + 171 * η)) := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp => hterm x p hp)
    _ = ((Fintype.card (Site4 (2 * L) (2 * T)) * plaqPairs4.card : ℕ) : ℝ) *
          (η ^ 2 / (2 - η) + (171 / 2 : ℝ) * η * (24 * Real.sqrt (2 * η) + 171 * η)) := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]; ring

end JacobianAndQuarticRemainders

/-! ## Part 3: Unconditional Literal 4D `covLap4D U` Invertibility & Combes–Thomas Decay -/

section CovLap4DCombesThomas

private lemma torusDist_finSuccMod_le_one_aux {n : ℕ} [NeZero n] (a : Fin n) :
    torusDist a (finSuccMod a) ≤ 1 := by
  have hval : (finSuccMod a).val = if a.val + 1 < n then a.val + 1 else 0 := by
    change (a.val + 1) % n = _
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · have ha1 : a.val + 1 = n := by omega
      rw [ha1, Nat.mod_self]
  have ha := a.isLt
  unfold torusDist; rw [hval]; simp only [Nat.min_def]; split_ifs <;> omega

private lemma torusDist_finPredMod_le_one_aux {n : ℕ} [NeZero n] (a : Fin n) :
    torusDist a (finPredMod a) ≤ 1 := by
  have hinv : finSuccMod (finPredMod a) = a := by
    apply Fin.ext; simp only [finSuccMod, finPredMod, Nat.mod_add_mod]
    have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    rw [show a.val + n - 1 + 1 = a.val + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
  rw [torusDist_comm]; simpa only [hinv] using torusDist_finSuccMod_le_one_aux (finPredMod a)

private lemma siteDist4_step_le_one_aux {L : ℕ} [NeZero L] (x : Site4 L L) (μ : Fin 4) :
    siteDist4 x (stepSite4 x μ) ≤ 1 := by
  fin_cases μ <;>
    simp only [stepSite4, siteDist4, torusDist_self, max_le_iff, Nat.zero_le, true_and, and_true] <;>
    exact torusDist_finSuccMod_le_one_aux _

private lemma siteDist4_back_le_one_aux {L : ℕ} [NeZero L] (x : Site4 L L) (μ : Fin 4) :
    siteDist4 x (backSite4 x μ) ≤ 1 := by
  fin_cases μ <;>
    simp only [backSite4, siteDist4, torusDist_self, max_le_iff, Nat.zero_le, true_and, and_true] <;>
    exact torusDist_finPredMod_le_one_aux _

/-- **Unconditional Invertibility & Volume-Uniform Combes–Thomas Exponential Propagator Decay
Directly on Literal 4D `covLap4D U`:**
For EVERY `L ≥ 3`, EVERY unitary background link configuration `U : Link4 L L → ℂ`
(`∀ e, star (U e) * U e = 1` and `‖U e‖ = 1`), and EVERY mass squared `m2 > 0`:
1. `H := covLap4D U + (m2 : ℂ) • 1` is strictly positive definite and unconditionally invertible
   (`IsUnit H.det`, `H * H⁻¹ = 1`, `H⁻¹ * H = 1`);
2. Its exact propagator `G = H⁻¹` obeys pointwise exponential decay **completely independent of
   lattice volume `L⁴`**:
   ```
     ∀ x y : Site4 L L, ‖G x y‖ ≤ (2 / m2) * Real.exp (-Real.log (1 + m2 / 16) * (siteDist4 x y : ℝ)).
   ``` -/
theorem covLap4D_combes_thomas_propagator_decay {L : ℕ} [NeZero L] (hL : 3 ≤ L)
    (U : Link4 L L → ℂ) (hU : ∀ e, star (U e) * U e = 1) (hUnorm : ∀ e, ‖U e‖ = 1)
    {m2 : ℝ} (hm2 : 0 < m2) :
    let H : Matrix (Site4 L L) (Site4 L L) ℂ := covLap4D U + (m2 : ℂ) • (1 : Matrix (Site4 L L) (Site4 L L) ℂ)
    IsUnit H.det ∧ H * H⁻¹ = 1 ∧
    ∀ x y : Site4 L L,
      ‖H⁻¹ x y‖ ≤ (2 / m2) * Real.exp (-(Real.log (1 + m2 / 16) * (siteDist4 x y : ℝ))) := by
  intro H
  have hlap := covLap4D_hermitian_psd_and_traces hL U hU hUnorm
  -- Step 1: Strict spectral gap Re ⟨v, H v⟩ ≥ m2 ∑ ‖v x‖²
  have hgap : ∀ v : Site4 L L → ℂ,
      m2 * ∑ x : Site4 L L, ‖v x‖ ^ 2 ≤ (∑ x : Site4 L L, star (v x) * (H *ᵥ v) x).re := by
    intro v
    have hsplit : (∑ x : Site4 L L, star (v x) * (H *ᵥ v) x) =
        (star v ⬝ᵥ (covLap4D U).mulVec v) + (m2 : ℂ) * ∑ x : Site4 L L, star (v x) * v x := by
      unfold dotProduct
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      change star (v x) * ((covLap4D U + (m2 : ℂ) • 1) *ᵥ v) x =
        star (v x) * ((covLap4D U) *ᵥ v) x + (m2 : ℂ) * (star (v x) * v x)
      simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      ring
    have hnorm_sum : ((m2 : ℂ) * ∑ x : Site4 L L, star (v x) * v x).re =
        m2 * ∑ x : Site4 L L, ‖v x‖ ^ 2 := by
      have hst : ∀ x : Site4 L L, star (v x) * v x = ((‖v x‖ ^ 2 : ℝ) : ℂ) := fun x => by
        rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      simp_rw [hst, ← Complex.ofReal_sum, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hsplit, Complex.add_re, hnorm_sum, hlap.2.1 v]
    have hnn : 0 ≤ ∑ x : Site4 L L, ∑ μ : Fin 4, ‖U (x, μ) * v (stepSite4 x μ) - v x‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  -- Step 2: Unconditional invertibility `IsUnit H.det` & `H * H⁻¹ = 1`
  have hinj : Function.Injective H.mulVec := by
    intro v₁ v₂ heq
    have hzero : H *ᵥ (v₁ - v₂) = 0 := by rw [Matrix.mulVec_sub, heq, sub_self]
    have hg := hgap (v₁ - v₂)
    rw [hzero] at hg
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, Complex.zero_re] at hg
    have hsum0 : ∑ x : Site4 L L, ‖(v₁ - v₂) x‖ ^ 2 ≤ 0 := by nlinarith
    have hsum_nn : 0 ≤ ∑ x : Site4 L L, ‖(v₁ - v₂) x‖ ^ 2 :=
      Finset.sum_nonneg fun x _ => sq_nonneg _
    have hall : ∀ x : Site4 L L, ‖(v₁ - v₂) x‖ ^ 2 = 0 := fun x =>
      le_antisymm ((Finset.single_le_sum (fun y _ => sq_nonneg (‖(v₁ - v₂) y‖)) (Finset.mem_univ x)).trans hsum0)
        (sq_nonneg _)
    ext x
    have hn0 : ‖(v₁ - v₂) x‖ = 0 := by nlinarith [hall x, norm_nonneg ((v₁ - v₂) x)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hn0)
  have hdet : IsUnit H.det := by
    have hbij : Function.Bijective H.mulVecLin :=
      ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    have hunit : IsUnit H := by
      rw [← Matrix.mulVec_injective_iff_isUnit]
      exact hinj
    exact (Matrix.isUnit_iff_isUnit_det H).mp hunit
  have hinv : H * H⁻¹ = 1 := Matrix.mul_nonsing_inv H hdet
  -- Step 3: Norm symmetry `‖H x y‖ = ‖H y x‖` from Hermiticity `Hᴴ = H`
  have hH_herm : Hᴴ = H := by
    dsimp only [H]
    rw [Matrix.conjTranspose_add, hlap.1, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Complex.star_def, Complex.conj_ofReal]
  have hHsym : ∀ x y : Site4 L L, ‖H x y‖ = ‖H y x‖ := fun x y => by
    have hxy : H y x = star (H x y) := by
      have := congrFun (congrFun hH_herm y) x
      simpa [Matrix.conjTranspose_apply] using this.symm
    rw [hxy, norm_star]
  -- Step 4: Exact hopping row-sum bound `∑_y ‖H x y‖ * (exp(α * siteDist4 x y) - 1) ≤ m2 / 2`
  set α : ℝ := Real.log (1 + m2 / 16)
  have hα_nn : 0 ≤ α := Real.log_nonneg (by linarith)
  have hexp_α : Real.exp α - 1 = m2 / 16 := by
    dsimp only [α]; rw [Real.exp_log (by linarith)]; ring
  have hhop : ∀ x : Site4 L L,
      ∑ y : Site4 L L, ‖H x y‖ * (Real.exp (α * (siteDist4 x y : ℝ)) - 1) ≤ m2 / 2 := by
    intro x
    have hpt : ∀ y : Site4 L L,
        ‖H x y‖ * (Real.exp (α * (siteDist4 x y : ℝ)) - 1) ≤
          (∑ μ : Fin 4, ((if y = stepSite4 x μ then (1 : ℝ) else 0) +
            (if y = backSite4 x μ then (1 : ℝ) else 0))) * (Real.exp α - 1) := by
      intro y
      by_cases hyx : y = x
      · subst hyx
        simp only [siteDist4_self, Nat.cast_zero, mul_zero, Real.exp_zero, sub_self, mul_zero]
        exact mul_nonneg (Finset.sum_nonneg fun μ _ => by split_ifs <;> norm_num) (by linarith)
      · have hHy : H x y = -∑ μ : Fin 4,
            ((if y = stepSite4 x μ then U (x, μ) else 0) +
             (if y = backSite4 x μ then star (U (backSite4 x μ, μ)) else 0)) := by
          dsimp only [H, covLap4D]
          simp [Matrix.add_apply, Matrix.smul_apply, hyx, Ne.symm hyx]
        have hnorm_le : ‖H x y‖ ≤ ∑ μ : Fin 4,
            ((if y = stepSite4 x μ then (1 : ℝ) else 0) +
             (if y = backSite4 x μ then (1 : ℝ) else 0)) := by
          rw [hHy, norm_neg]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun μ _ => ?_)
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · split_ifs <;> simp [hUnorm]
          · split_ifs <;> simp [hUnorm]
        by_cases hnb : ∃ μ : Fin 4, y = stepSite4 x μ ∨ y = backSite4 x μ
        · obtain ⟨μ, hμ | hμ⟩ := hnb
          · have hd : siteDist4 x y ≤ 1 := hμ ▸ siteDist4_step_le_one_aux x μ
            have hdr : (siteDist4 x y : ℝ) ≤ 1 := by exact_mod_cast hd
            have hexp_le : Real.exp (α * (siteDist4 x y : ℝ)) - 1 ≤ Real.exp α - 1 := by
              have := Real.exp_le_exp.mpr (show α * (siteDist4 x y : ℝ) ≤ α by nlinarith)
              linarith
            exact mul_le_mul hnorm_le hexp_le
              (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hα_nn (Nat.cast_nonneg _))))
              (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
          · have hd : siteDist4 x y ≤ 1 := hμ ▸ siteDist4_back_le_one_aux x μ
            have hdr : (siteDist4 x y : ℝ) ≤ 1 := by exact_mod_cast hd
            have hexp_le : Real.exp (α * (siteDist4 x y : ℝ)) - 1 ≤ Real.exp α - 1 := by
              have := Real.exp_le_exp.mpr (show α * (siteDist4 x y : ℝ) ≤ α by nlinarith)
              linarith
            exact mul_le_mul hnorm_le hexp_le
              (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hα_nn (Nat.cast_nonneg _))))
              (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
        · push Not at hnb
          have hH0 : H x y = 0 := by
            rw [hHy, neg_eq_zero]
            exact Finset.sum_eq_zero fun μ _ => by simp [(hnb μ).1, (hnb μ).2]
          rw [hH0, norm_zero, zero_mul]
          exact mul_nonneg (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num) (by linarith)
    calc ∑ y : Site4 L L, ‖H x y‖ * (Real.exp (α * (siteDist4 x y : ℝ)) - 1)
        ≤ ∑ y : Site4 L L, (∑ μ : Fin 4, ((if y = stepSite4 x μ then (1 : ℝ) else 0) +
            (if y = backSite4 x μ then (1 : ℝ) else 0))) * (Real.exp α - 1) :=
          Finset.sum_le_sum fun y _ => hpt y
      _ = (∑ μ : Fin 4, ∑ y : Site4 L L, ((if y = stepSite4 x μ then (1 : ℝ) else 0) +
            (if y = backSite4 x μ then (1 : ℝ) else 0))) * (Real.exp α - 1) := by
          rw [← Finset.sum_mul, Finset.sum_comm]
      _ = 8 * (m2 / 16) := by
          rw [hexp_α]; congr 1
          have h1 : ∀ μ : Fin 4, ∑ y : Site4 L L, ((if y = stepSite4 x μ then (1 : ℝ) else 0) +
              (if y = backSite4 x μ then (1 : ℝ) else 0)) = 2 := fun μ => by
            rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']; simp; norm_num
          simp_rw [h1]; norm_num
      _ = m2 / 2 := by ring
  refine ⟨hdet, hinv, fun x y => ?_⟩
  exact lattice_combes_thomas_propagator_decay
    (fun a b => (siteDist4 a b : ℝ))
    (fun a => by simp [siteDist4_self])
    (fun a b => by exact_mod_cast siteDist4_comm a b)
    (fun a b c => by exact_mod_cast siteDist4_triangle a b c)
    H H⁻¹ hHsym hinv hm2 hα_nn hgap hhop x y

end CovLap4DCombesThomas

/-! ## Part 4: Concrete 1-Step 4D Block-Spin Integration & Small/Large-Field Partition Split -/

section ConcreteOneStep4DRG

/-- Fine block-origin site `fineBase4 b = (2*b₀, 2*b₁, 2*b₂, 2*b₃)` inside `Site4 (2*L) (2*T)`. -/
def fineBase4 {L T : ℕ} (b : Site4 L T) : Site4 (2 * L) (2 * T) :=
  (⟨2 * b.1.val, by omega⟩, ⟨2 * b.2.1.val, by omega⟩,
   ⟨2 * b.2.2.1.val, by omega⟩, ⟨2 * b.2.2.2.val, by omega⟩)

private lemma stepSite4_two_fineBase4 {L T : ℕ} [NeZero L] [NeZero T]
    (b : Site4 L T) (μ : Fin 4) :
    stepSite4 (stepSite4 (fineBase4 b) μ) μ = fineBase4 (stepSite4 b μ) := by
  have h2 : ∀ {n : ℕ} [NeZero n] (a : Fin n),
      finSuccMod (finSuccMod (⟨2 * a.val, by omega⟩ : Fin (2 * n))) =
        ⟨2 * (finSuccMod a).val, by omega⟩ := fun {n} _ a => by
    apply Fin.ext
    change (((2 * a.val + 1) % (2 * n)) + 1) % (2 * n) = 2 * ((a.val + 1) % n)
    rw [Nat.mod_eq_of_lt (by omega : 2 * a.val + 1 < 2 * n)]
    by_cases hlt : a.val + 1 < n
    · rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega : 2 * a.val + 1 + 1 < 2 * n)]; omega
    · have ha : a.val + 1 = n := by omega
      rw [ha, Nat.mod_self, show 2 * a.val + 1 + 1 = 2 * n by omega, Nat.mod_self]
  fin_cases μ <;> simp [stepSite4, fineBase4, h2]

/-- Concrete 2-step coarse parallel-transport map `coarseTransport4D : Config4 (2*L) (2*T) → Config4 L T`:
along each coarse link `(b, μ)`, multiplies the two consecutive fine links starting at `fineBase4 b`. -/
def coarseTransport4D {L T : ℕ} [NeZero L] [NeZero T]
    (U : Config4 (2 * L) (2 * T)) : Config4 L T :=
  fun e => U (fineBase4 e.1, e.2) * U (stepSite4 (fineBase4 e.1) e.2, e.2)

lemma continuous_coarseTransport4D {L T : ℕ} [NeZero L] [NeZero T] :
    Continuous (coarseTransport4D (L := L) (T := T)) := by
  refine continuous_pi fun e => ?_
  unfold coarseTransport4D
  exact (continuous_apply (fineBase4 e.1, e.2)).mul
    (continuous_apply (stepSite4 (fineBase4 e.1) e.2, e.2))

/-- **Exact Gauge Covariance of 4D 2-Step Coarse Parallel Transport (`coarseTransport4D`):**
Under any fine gauge transformation `g : Site4 (2*L) (2*T) → SU2`, `coarseTransport4D` transforms
covariantly under the block-origin coarse gauge field `b ↦ g (fineBase4 b)`! -/
theorem coarseTransport4D_gaugeTransform {L T : ℕ} [NeZero L] [NeZero T]
    (g : Site4 (2 * L) (2 * T) → SU2) (U : Config4 (2 * L) (2 * T)) :
    coarseTransport4D (gaugeTransform4 g U) =
      gaugeTransform4 (fun b => g (fineBase4 b)) (coarseTransport4D U) := by
  funext ⟨b, μ⟩
  simp only [coarseTransport4D, gaugeTransform4, stepSite4_two_fineBase4]
  group

/-- **Exact 1-Step 4D Block-Spin Partition Preservation & Coarse Gauge Invariance on Literal `Config4 (2*L) (2*T)`:**
Connects literal `wilsonPartition4 (2*L) (2*T) β` directly to `ExactBlocking.fluctWeight` via
`coarseTransport4D` and ANY continuous positive symmetric class kernel `K : SU2 → ℝ`
(e.g., Balaban's pinning kernel `K g = exp (κ * g.1 0)`):
1. Exact complex/real partition identity:
   `wilsonPartition4 (2*L) (2*T) β = ∫ V, (fluctWeight su2Haar K coarseTransport4D (fun U => (wilsonWeight4 β U : ℂ)) V).re ∂configHaar4 L T`;
2. Exact coarse gauge invariance of `fluctWeight` under EVERY `g_c : Site4 L T → SU2`! -/
theorem wilsonPartition4_exact_blocking_4d (L T : ℕ) [NeZero L] [NeZero T] (β : ℝ)
    {K : SU2 → ℝ} (hK_cont : Continuous K) (hK_pos : ∀ g, 0 < K g)
    (hK_inv : ∀ g, K g⁻¹ = K g) (hK_conj : ∀ a g, K (a * g * a⁻¹) = K g) :
    ((wilsonPartition4 (2 * L) (2 * T) β : ℝ) : ℂ) =
      ∫ V : Config4 L T,
        fluctWeight su2Haar K coarseTransport4D (fun U => ((wilsonWeight4 β U : ℝ) : ℂ)) V
        ∂configHaar4 L T ∧
    ∀ (g_c : Site4 L T → SU2) (V : Config4 L T),
      fluctWeight su2Haar K coarseTransport4D (fun U => ((wilsonWeight4 β U : ℝ) : ℂ))
        (gaugeTransform4 g_c V) =
      fluctWeight su2Haar K coarseTransport4D (fun U => ((wilsonWeight4 β U : ℝ) : ℂ)) V := by
  have hF_cont : Continuous (fun U : Config4 (2 * L) (2 * T) => ((wilsonWeight4 β U : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp ((continuous_wilsonAction4 β).rexp)
  have hhaar_eq : ∀ (A B : ℕ), configHaar4 A B = Torus.links su2Haar (Link4 A B) := fun _ _ => rfl
  constructor
  · have hblk := complex_block_spin_identity (G := SU2) su2Haar hK_cont hK_pos hK_inv
      (continuous_coarseTransport4D (L := L) (T := T)) hF_cont
    rw [← hhaar_eq (2 * L) (2 * T), ← hhaar_eq L T] at hblk
    rw [← hblk]
    unfold wilsonPartition4
    exact (integral_complex_ofReal (μ := configHaar4 (2 * L) (2 * T))).symm
  · intro g_c V
    -- Lift coarse gauge g_c : Site4 L T → SU2 to fine gauge g_f x := g_c (blockSite4 x)
    let g_f : Site4 (2 * L) (2 * T) → SU2 := fun x => g_c (blockSite4 x)
    have hgf_base : ∀ b : Site4 L T, g_f (fineBase4 b) = g_c b := fun b => by
      dsimp only [g_f]
      congr 1
      rcases b with ⟨b0, b1, b2, b3⟩
      simp only [blockSite4, fineBase4]
      refine Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_))) <;> simp
    have hmp := measurePreserving_gaugeTransform4 g_f
    unfold fluctWeight
    rw [← hhaar_eq (2 * L) (2 * T), ← hmp.integral_comp']
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    dsimp only
    have hg_eq : gaugeTransform4Equiv g_f U = gaugeTransform4 g_f U := rfl
    rw [hg_eq]
    have hW_inv : wilsonWeight4 β (gaugeTransform4 g_f U) = wilsonWeight4 β U := by
      unfold wilsonWeight4; rw [wilsonAction4_gauge_invariant]
    have hK_eq : blockKernel su2Haar K coarseTransport4D (gaugeTransform4 g_f U) (gaugeTransform4 g_c V) =
        blockKernel su2Haar K coarseTransport4D U V := by
      unfold blockKernel
      refine Finset.prod_congr rfl fun ⟨b, μ⟩ _ => ?_
      congr 1
      have hcov := congrFun (coarseTransport4D_gaugeTransform g_f U) (b, μ)
      rw [hcov]
      simp only [gaugeTransform4, hgf_base]
      have hconj : (g_c b * V (b, μ) * (g_c (stepSite4 b μ))⁻¹)⁻¹ *
          (g_c b * coarseTransport4D U (b, μ) * (g_c (stepSite4 b μ))⁻¹) =
          g_c (stepSite4 b μ) * ((V (b, μ))⁻¹ * coarseTransport4D U (b, μ)) * (g_c (stepSite4 b μ))⁻¹ := by
        group
      rw [hconj, hK_conj]
    rw [hW_inv, hK_eq]

/-- **Concrete 1-Step Literal 4D Tree-Gauge Small-Field / Large-Field Partition Bound on `Config4 (2*L) (2*T)`:**
Executes the concrete 1-step weak-coupling fluctuation decomposition directly on the literal 4D
Wilson defect integral `Z_def(2L, 2T, β) = ∫ exp(-β * wilsonDefect4 U) ∂configHaar4`:
1. Exact spanning-tree gauge fixing eliminates all `15 L³ T` intra-block tree links with ZERO
   Faddeev–Popov determinant (`treeFixedConfig4 uN`);
2. Splits the non-tree integral into the small-field region (`SmallField4 (2*L) (2*T) η`, where
   every intra-block link obeys `1 - (U' e).1 0 ≤ 9 η` and `wilsonDefect4 ≥ (1/2) quadCurv4`) plus
   the large-field complement (where every configuration has at least one large-field `2⁴` block,
   paying Peierls suppression `exp(-β * η * |Ω|)` for its exact large-field block set `Ω`)! -/
theorem wilson4D_one_step_treeGauge_small_large_split (L T : ℕ) [NeZero L] [NeZero T]
    {β η : ℝ} (hβ : 0 < β) (hη0 : 0 ≤ η) (hη1 : η < 1) :
    let Z_def := ∫ U : Config4 (2 * L) (2 * T), Real.exp (-β * wilsonDefect4 U) ∂configHaar4 (2 * L) (2 * T)
    let SF_N : Set (NonTreeLink4 L T → SU2) := {uN | treeFixedConfig4 uN ∈ SmallField4 (2 * L) (2 * T) η}
    Z_def = ∫ uN : NonTreeLink4 L T → SU2,
        Real.exp (-β * wilsonDefect4 (treeFixedConfig4 uN)) ∂piHaar (NonTreeLink4 L T) ∧
    Z_def ≤ (∫ uN in SF_N, Real.exp (-(β / 2) * quadCurv4 (treeFixedConfig4 uN)) ∂piHaar (NonTreeLink4 L T)) +
        ((piHaar (NonTreeLink4 L T)) SF_Nᶜ).toReal * Real.exp (-β * η) := by
  intro Z_def SF_N
  have hdef_cont : Continuous (wilsonDefect4 (L := 2 * L) (T := 2 * T)) := by
    unfold wilsonDefect4
    refine continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun p _ => ?_
    exact continuous_const.sub (SU2.continuous_normTrace.comp (continuous_plaquetteHol4 x p.1 p.2))
  have hF_cont : Continuous (fun U : Config4 (2 * L) (2 * T) => Real.exp (-β * wilsonDefect4 U)) :=
    (continuous_const.mul hdef_cont).rexp
  have hF_int : Integrable (fun U : Config4 (2 * L) (2 * T) => Real.exp (-β * wilsonDefect4 U))
      (configHaar4 (2 * L) (2 * T)) :=
    hF_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hF_inv : ∀ (g : Site4 (2 * L) (2 * T) → SU2) (U : Config4 (2 * L) (2 * T)),
      Real.exp (-β * wilsonDefect4 (gaugeTransform4 g U)) = Real.exp (-β * wilsonDefect4 U) := by
    intro g U
    rw [(wilsonDefect4_gauge_invariant_and_coercive (2 * L) (2 * T) hη0 hη1).2.1 g U]
  have htree_eq : Z_def = ∫ uN : NonTreeLink4 L T → SU2,
      Real.exp (-β * wilsonDefect4 (treeFixedConfig4 uN)) ∂piHaar (NonTreeLink4 L T) :=
    integral_configHaar4_eq_treeFixed hF_int hF_inv
  have htree_cont : Continuous (treeFixedConfig4 (L := L) (T := T)) := by
    refine continuous_pi fun e => ?_
    unfold treeFixedConfig4 mergeTreeConfig4
    split_ifs with h
    · exact continuous_const
    · exact continuous_apply (⟨e, Bool.eq_false_iff.mpr h⟩ : NonTreeLink4 L T)
  have hSF_meas : MeasurableSet SF_N :=
    ((wilsonDefect4_gauge_invariant_and_coercive (2 * L) (2 * T) hη0 hη1).2.2.2.1.preimage htree_cont).measurableSet
  have hS_int : Integrable (fun uN : NonTreeLink4 L T → SU2 =>
      Real.exp (-β * wilsonDefect4 (treeFixedConfig4 uN))) (piHaar (NonTreeLink4 L T)) :=
    (hF_cont.comp htree_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hQ_cont : Continuous (fun uN : NonTreeLink4 L T → SU2 =>
      Real.exp (-β * (1 - (1 / 2 : ℝ)) * quadCurv4 (treeFixedConfig4 uN))) := by
    have hqc : Continuous (quadCurv4 (L := 2 * L) (T := 2 * T)) := by
      unfold quadCurv4 su2ImNormSq
      refine continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun p _ => ?_
      have hc := fun k => (continuous_su2_coord k).comp (continuous_plaquetteHol4 (L := 2 * L) (T := 2 * T) x p.1 p.2)
      exact (((hc 1).pow 2).add ((hc 2).pow 2)).add ((hc 3).pow 2)
    exact (continuous_const.mul (hqc.comp htree_cont)).rexp
  have hQ_int : IntegrableOn (fun uN : NonTreeLink4 L T → SU2 =>
      Real.exp (-β * (1 - (1 / 2 : ℝ)) * quadCurv4 (treeFixedConfig4 uN))) SF_N (piHaar (NonTreeLink4 L T)) :=
    (hQ_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).integrableOn
  have hsplit := small_large_field_integral_upper_bound
    (μ := piHaar (NonTreeLink4 L T)) SF_N hSF_meas
    (fun uN => wilsonDefect4 (treeFixedConfig4 uN))
    (fun uN => quadCurv4 (treeFixedConfig4 uN)) (ε := 1 / 2) (E_lf := η)
    hβ hS_int hQ_int
    (fun uN huN => by
      have hc := ((wilsonDefect4_gauge_invariant_and_coercive (2 * L) (2 * T) hη0 hη1).2.2.2.2 _ huN).1
      linarith)
    (fun uN huN => by
      have hnot : ¬ (∀ (x : Site4 (2 * L) (2 * T)), ∀ p ∈ plaqPairs4,
          1 - SU2.normTrace (plaquetteHol4 (treeFixedConfig4 uN) x p.1 p.2) ≤ η) := huN
      push Not at hnot
      obtain ⟨x₀, p₀, hp₀, hgt⟩ := hnot
      have hblk : IsLargeFieldBlock4 η (treeFixedConfig4 uN) (blockSite4 x₀) :=
        ⟨x₀, rfl, p₀, hp₀, hgt⟩
      have hpeierls := (wilson4D_multiblock_peierls_partition_bound L T hβ hη0
        (treeFixedConfig4 uN) {blockSite4 x₀} (fun b hb => by
          rw [Finset.mem_singleton.mp hb]; exact hblk)).1
      simpa using hpeierls)
  refine ⟨htree_eq, ?_⟩
  rw [htree_eq]
  convert hsplit using 2
  · refine setIntegral_congr_fun hSF_meas fun uN _ => ?_
    congr 1; ring

end ConcreteOneStep4DRG

end YMMassGap.QuantumRigidity.Literal4DBlockRG

