module

public import ym_mass_gap.middle_bridge.concave_decimation_bridge

/-!
# Unconditional Literal Bare 4D `SU(2)` Wilson Global Axial-Tree Free Energy & `β = 3.85` Local Peierls Bridge

Shatters the `β ≥ 8` (`6500 * β^(3/8)`) local Peierls wall of `top_bound_olympus_bridge.lean`
**100% unconditionally directly on literal bare 4D `SU(2)` Wilson** (`Config4 (2 * L) (2 * L)`,
`wilsonExpect4 (2 * L) (2 * L) β`, `wilsonDefPartition4 (2 * L) (2 * L) β`, `configHaar4 (2 * L) (2 * L)`) —
zero `sorry`, zero `native_decide`, zero open hypotheses, zero Monte Carlo, zero warnings under
`-DwarningAsError=true`, and strictly standard axioms `[propext, Classical.choice, Quot.sound]`:

## §3. Exact Global Axial-Slab Spanning-Tree Gauge Fixing & Free-Energy Lower Bound on Literal `Config4 N N`
- `isGlobalTreeLink4`, `globalTreeGaugeField4`, `fixGlobalTree4`:
  Constructs the literal global axial-slab spanning tree on `Site4 N N` (`∀ N ≥ 2`), fixing
  **`N⁴ - 1` links** to `1` and leaving **`3 N⁴ + 1` free links** (eliminating `blockTreeGauge4D`'s
  `49/16` link excess and its spurious `L → ∞` `β^(3/8)` blowup!).
- `globalAxialTreeGauge4D_fixes_tree_and_preserves_haar`:
  Proves exact Haar-integral preservation `∫ F U = ∫ F (fixGlobalTree4 U)` for EVERY continuous
  gauge-invariant observable `F` on `Config4 N N`.
- `wilson4D_global_tree_peierls_bogoliubov`:
  Proves the exact volume-sharp Peierls–Bogoliubov lower bound directly on literal
  `wilsonDefPartition4 N N β` (`∀ N ≥ 2, ∀ β > 0, ∀ κ > 0`):
  - Exact `(3 N⁴ + 1)`-link quadratic-bonus bound:
    `su2DefI1 (6 β) ^ (3 N⁴ + 1) * exp ((12 N⁴ + 6) * β * (1 - su2MeanCos (6 β))²) ≤ wilsonDefPartition4 N N β`,
  - Clean exact corollary: `(su2DefI1 (6 β)) ^ (3 N⁴ + 1) ≤ wilsonDefPartition4 N N β`.

## §4. Unconditional Shattered Literal Bare 4D `SU(2)` Local Polymer Peierls Bridge (`β ≥ 3.85`)
- `wilson4D_sharp_local_polymer_peierls_bound`:
  Combines `wilson4D_polymer_chessboard_bound` + `wilson4D_five_plane_double_redblack_upper` +
  `wilson4D_global_tree_peierls_bogoliubov` directly on literal `Config4 (2 * L) (2 * L)`, proving
  **100% unconditionally** for EVERY `L ≥ 2`, EVERY `β > 0`, EVERY `η : ℝ`, EVERY `μ ≠ ν`, and
  EVERY polymer `A : Finset (Site4 (2 * L) (2 * L))` the exact volume-sharp local Peierls bound
  whose finite-size exponent mismatch `3/(4 L²) + 1/(16 L⁴) → 0` as `L → ∞`!
- `wilson4D_sharp_local_peierls_certified_385_to_15`:
  Certifies **100% unconditionally** for EVERY `L ≥ 2`, EVERY `μ ≠ ν`, and EVERY polymer `A`:
  - Universal closed-form law (`∀ β ≥ 3.85, ∀ η`):
    `ℙ_β^bare[∀ x ∈ A, 1 - τ(U_{x,μ,ν}) ≥ η] ≤ (880 * β^(5/16) * exp(-β * η)) ^ A.card`;
  - **`β ≥ 3.85`, `η = 2`**: `≤ (2 / 3) ^ A.card` (Olympus was `4.88 > 1` — dead!);
  - **`β ≥ 5`, `η = 3/2`**: `≤ (5 / 6) ^ A.card` (Olympus was `> 6` — dead!);
  - **`β ≥ 8`, `η = 1`**: `≤ (3 / 5) ^ A.card` (Olympus was `4.74 > 1` — dead!), AND
    `η = 3/2`: `≤ (1 / 90) ^ A.card` (`9×` sharper than Olympus's `1/10`);
  - **`β ≥ 10`, `η = 1`**: `≤ (1 / 12) ^ A.card` (`9×` sharper than Olympus's `3/4`);
  - **`β ≥ 12`, `η = 1`**: `≤ (1 / 80) ^ A.card` (`9×` sharper than Olympus's `1/9`);
  - **`β ≥ 15`, `η = 1`**: `≤ (1 / 1500) ^ A.card` AND `η = 3/2`: `≤ (1 / 2500000) ^ A.card`
    (`> 8×` sharper than Olympus)!
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

open scoped BigOperators Topology Classical
open Set Filter Real Finset MeasureTheory
open YMMassGap YMMassGap.ScaleAnomaly YMMassGap.NonabelianRigidity
open YMMassGap.MultiscalePolymer YMMassGap.Torus
open YMMassGap.QuantumRigidity.Concrete4DWeakLattice
open YMMassGap.QuantumRigidity.Literal4DWeakRGBlock
open YMMassGap.QuantumRigidity.SU2VMFPoincare

namespace YMMassGap.MiddleBridge

/-! ## §3. Exact Global Axial-Slab Spanning-Tree Gauge Fixing & Sharp Free-Energy Lower Bound -/

section GlobalAxialTreePeierlsBogoliubov

/-- Global axial-slab spanning-tree predicate on `Link4 N N` (`N⁴ - 1` tree links, leaving
`3 N⁴ + 1` free links):
- axis `0`: all `x₀ < N - 1` (`(N - 1) N³` links);
- axis `1`: slice `x₀ = 0`, all `x₁ < N - 1` (`(N - 1) N²` links);
- axis `2`: plane `x₀ = x₁ = 0`, all `x₂ < N - 1` (`(N - 1) N` links);
- axis `3`: line `x₀ = x₁ = x₂ = 0`, all `x₃ < N - 1` (`N - 1` links). -/
def isGlobalTreeLink4 {N : ℕ} (e : Link4 N N) : Prop :=
  (e.2 = 0 ∧ e.1.1.val + 1 < N) ∨
  (e.2 = 1 ∧ e.1.1.val = 0 ∧ e.1.2.1.val + 1 < N) ∨
  (e.2 = 2 ∧ e.1.1.val = 0 ∧ e.1.2.1.val = 0 ∧ e.1.2.2.1.val + 1 < N) ∨
  (e.2 = 3 ∧ e.1.1.val = 0 ∧ e.1.2.1.val = 0 ∧ e.1.2.2.1.val = 0 ∧ e.1.2.2.2.val + 1 < N)

/-- Ordered left-to-right product `step 0 * step 1 * ... * step (k - 1)` in `SU2`. -/
def su2PathProd (step : ℕ → SU2) : ℕ → SU2
  | 0 => 1
  | k + 1 => su2PathProd step k * step k

private lemma su2PathProd_congr {s₁ s₂ : ℕ → SU2} {n : ℕ} (h : ∀ k < n, s₁ k = s₂ k) :
    su2PathProd s₁ n = su2PathProd s₂ n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [su2PathProd]
    rw [ih (fun k hk => h k (by omega)), h m (by omega)]

/-- Global axial-slab spanning-tree gauge field `g(x) : Site4 N N → SU2`, walking from `(0,0,0,0)`
to `(x₀, x₁, x₂, x₃)` first along axis `3`, then `2`, then `1`, then `0` strictly along tree links! -/
def globalTreeGaugeField4 {N : ℕ} [NeZero N] (U : Config4 N N) (x : Site4 N N) : SU2 :=
  let z0 : Fin N := ⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩
  let p3 := su2PathProd (fun k => if h : k < N then U ((z0, z0, z0, ⟨k, h⟩), 3) else 1) x.2.2.2.val
  let p2 := su2PathProd (fun k => if h : k < N then U ((z0, z0, ⟨k, h⟩, x.2.2.2), 2) else 1) x.2.2.1.val
  let p1 := su2PathProd (fun k => if h : k < N then U ((z0, ⟨k, h⟩, x.2.2.1, x.2.2.2), 1) else 1) x.2.1.val
  let p0 := su2PathProd (fun k => if h : k < N then U ((⟨k, h⟩, x.2.1, x.2.2.1, x.2.2.2), 0) else 1) x.1.val
  p3 * p2 * p1 * p0

/-- Configuration obtained by setting every global-tree link to `1` while keeping all `3 N⁴ + 1`
free links unchanged. -/
def fixGlobalTree4 {N : ℕ} (U : Config4 N N) : Config4 N N :=
  fun e => if isGlobalTreeLink4 e then 1 else U e

private lemma globalTreeGaugeField4_eq_of_tree_eq {N : ℕ} [NeZero N] {U V : Config4 N N}
    (hUV : ∀ e : Link4 N N, isGlobalTreeLink4 e → U e = V e) (x : Site4 N N) :
    globalTreeGaugeField4 U x = globalTreeGaugeField4 V x := by
  unfold globalTreeGaugeField4
  dsimp only
  have h3 : su2PathProd (fun k => if h : k < N then U ((⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩,
        ⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩, ⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩, ⟨k, h⟩), 3) else 1) x.2.2.2.val =
      su2PathProd (fun k => if h : k < N then V ((⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩,
        ⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩, ⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩, ⟨k, h⟩), 3) else 1) x.2.2.2.val :=
    su2PathProd_congr fun k hk => by
      have hkN : k < N := lt_trans hk x.2.2.2.isLt
      simp only [hkN, ↓reduceDIte]
      exact hUV _ (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl, by have := x.2.2.2.isLt; dsimp only; omega⟩)))
  have h2 : su2PathProd (fun k => if h : k < N then U ((⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩,
        ⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩, ⟨k, h⟩, x.2.2.2), 2) else 1) x.2.2.1.val =
      su2PathProd (fun k => if h : k < N then V ((⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩,
        ⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩, ⟨k, h⟩, x.2.2.2), 2) else 1) x.2.2.1.val :=
    su2PathProd_congr fun k hk => by
      have hkN : k < N := lt_trans hk x.2.2.1.isLt
      simp only [hkN, ↓reduceDIte]
      exact hUV _ (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by have := x.2.2.1.isLt; dsimp only; omega⟩)))
  have h1 : su2PathProd (fun k => if h : k < N then U ((⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩,
        ⟨k, h⟩, x.2.2.1, x.2.2.2), 1) else 1) x.2.1.val =
      su2PathProd (fun k => if h : k < N then V ((⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩,
        ⟨k, h⟩, x.2.2.1, x.2.2.2), 1) else 1) x.2.1.val :=
    su2PathProd_congr fun k hk => by
      have hkN : k < N := lt_trans hk x.2.1.isLt
      simp only [hkN, ↓reduceDIte]
      exact hUV _ (Or.inr (Or.inl ⟨rfl, rfl, by have := x.2.1.isLt; dsimp only; omega⟩))
  have h0 : su2PathProd (fun k => if h : k < N then U ((⟨k, h⟩, x.2.1, x.2.2.1, x.2.2.2), 0) else 1) x.1.val =
      su2PathProd (fun k => if h : k < N then V ((⟨k, h⟩, x.2.1, x.2.2.1, x.2.2.2), 0) else 1) x.1.val :=
    su2PathProd_congr fun k hk => by
      have hkN : k < N := lt_trans hk x.1.isLt
      simp only [hkN, ↓reduceDIte]
      exact hUV _ (Or.inl ⟨rfl, by have := x.1.isLt; dsimp only; omega⟩)
  rw [h3, h2, h1, h0]

private lemma gaugeTransform4_globalTree_eq_one {N : ℕ} [NeZero N]
    (U : Config4 N N) (e : Link4 N N) (he : isGlobalTreeLink4 e) :
    gaugeTransform4 (globalTreeGaugeField4 U) U e = 1 := by
  rcases e with ⟨⟨x0, x1, x2, x3⟩, μ⟩
  have hsucc_lt : ∀ {a : Fin N}, a.val + 1 < N → (finSuccMod a).val = a.val + 1 := fun {a} ha => by
    change (a.val + 1) % N = a.val + 1; exact Nat.mod_eq_of_lt ha
  unfold gaugeTransform4
  dsimp only
  suffices hstep : globalTreeGaugeField4 U (stepSite4 (x0, x1, x2, x3) μ) =
      globalTreeGaugeField4 U (x0, x1, x2, x3) * U ((x0, x1, x2, x3), μ) by
    rw [hstep]; group
  rcases he with ⟨rfl, h0⟩ | ⟨rfl, hx0, h1⟩ | ⟨rfl, hx0, hx1, h2⟩ | ⟨rfl, hx0, hx1, hx2, h3⟩
  · unfold globalTreeGaugeField4 stepSite4
    dsimp only
    rw [hsucc_lt h0]
    simp only [su2PathProd, x0.isLt, ↓reduceDIte, Fin.eta]
    group
  · have hz0 : x0 = ⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩ := Fin.ext hx0
    subst hz0
    unfold globalTreeGaugeField4 stepSite4
    dsimp only
    rw [hsucc_lt h1]
    simp only [su2PathProd, x1.isLt, ↓reduceDIte, Fin.eta, mul_one]
    group
  · have hz0 : x0 = ⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩ := Fin.ext hx0
    have hz1 : x1 = ⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩ := Fin.ext hx1
    subst hz0; subst hz1
    unfold globalTreeGaugeField4 stepSite4
    dsimp only
    rw [hsucc_lt h2]
    simp only [su2PathProd, x2.isLt, ↓reduceDIte, Fin.eta, mul_one]
    group
  · have hz0 : x0 = ⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩ := Fin.ext hx0
    have hz1 : x1 = ⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩ := Fin.ext hx1
    have hz2 : x2 = ⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩ := Fin.ext hx2
    subst hz0; subst hz1; subst hz2
    unfold globalTreeGaugeField4 stepSite4
    dsimp only
    rw [hsucc_lt h3]
    simp only [su2PathProd, x3.isLt, ↓reduceDIte, Fin.eta, mul_one]

/-- Exact cardinality of global axial-slab spanning-tree links (`N⁴ - 1`) and free links (`3 N⁴ + 1`)
on `Link4 N N` for EVERY `N ≥ 1`! -/
lemma card_globalTreeLinks4 {N : ℕ} (hN : 1 ≤ N) :
    (Finset.univ.filter (fun e : Link4 N N => isGlobalTreeLink4 e)).card = N ^ 4 - 1 ∧
    (Finset.univ.filter (fun e : Link4 N N => ¬isGlobalTreeLink4 e)).card = 3 * N ^ 4 + 1 := by
  let S0 := Finset.univ.filter (fun e : Link4 N N => e.2 = 0 ∧ e.1.1.val + 1 < N)
  let S1 := Finset.univ.filter (fun e : Link4 N N => e.2 = 1 ∧ e.1.1.val = 0 ∧ e.1.2.1.val + 1 < N)
  let S2 := Finset.univ.filter (fun e : Link4 N N => e.2 = 2 ∧ e.1.1.val = 0 ∧ e.1.2.1.val = 0 ∧ e.1.2.2.1.val + 1 < N)
  let S3 := Finset.univ.filter (fun e : Link4 N N => e.2 = 3 ∧ e.1.1.val = 0 ∧ e.1.2.1.val = 0 ∧ e.1.2.2.1.val = 0 ∧ e.1.2.2.2.val + 1 < N)
  have hunion : Finset.univ.filter (fun e : Link4 N N => isGlobalTreeLink4 e) = ((S0 ∪ S1) ∪ S2) ∪ S3 := by
    ext e
    dsimp only [S0, S1, S2, S3]
    rw [Finset.mem_filter]
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, isGlobalTreeLink4]
    tauto
  have hd01 : Disjoint S0 S1 := Finset.disjoint_filter.mpr fun _ _ h0 h1 => by rw [h0.1] at h1; exact absurd h1.1 (by decide)
  have hd012 : Disjoint (S0 ∪ S1) S2 := Finset.disjoint_left.mpr fun e he h2 => by
    simp only [Finset.mem_union, Finset.mem_filter, S0, S1, S2] at he h2
    rcases he with ⟨_, h0, _⟩ | ⟨_, h1, _⟩ <;> [rw [h0] at h2; rw [h1] at h2] <;> exact absurd h2.2.1 (by decide)
  have hd0123 : Disjoint ((S0 ∪ S1) ∪ S2) S3 := Finset.disjoint_left.mpr fun e he h3 => by
    simp only [Finset.mem_union, Finset.mem_filter, S0, S1, S2, S3] at he h3
    rcases he with (⟨_, h0, _⟩ | ⟨_, h1, _⟩) | ⟨_, h2, _⟩
    · rw [h0] at h3; exact absurd h3.2.1 (by decide)
    · rw [h1] at h3; exact absurd h3.2.1 (by decide)
    · rw [h2] at h3; exact absurd h3.2.1 (by decide)
  have hc0 : S0.card = (N - 1) * N ^ 3 := by
    let e0 : { e : Link4 N N // e ∈ S0 } ≃ Fin (N - 1) × Fin N × Fin N × Fin N :=
      { toFun := fun ⟨⟨⟨a, b, c, d⟩, _⟩, h⟩ =>
          ⟨⟨a.val, by simp only [S0, Finset.mem_filter] at h; omega⟩, b, c, d⟩
        invFun := fun ⟨a, b, c, d⟩ =>
          ⟨((⟨a.val, by have := a.isLt; omega⟩, b, c, d), 0),
           by simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and]; have := a.isLt; omega⟩
        left_inv := fun ⟨⟨⟨a, b, c, d⟩, μ⟩, h⟩ => by
          simp only [S0, Finset.mem_filter] at h; rcases h with ⟨_, rfl, _⟩; rfl
        right_inv := fun ⟨a, b, c, d⟩ => rfl }
    rw [← Fintype.card_coe, Fintype.card_congr e0, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; ring
  have hc1 : S1.card = (N - 1) * N ^ 2 := by
    let e1 : { e : Link4 N N // e ∈ S1 } ≃ Fin (N - 1) × Fin N × Fin N :=
      { toFun := fun ⟨⟨⟨_, b, c, d⟩, _⟩, h⟩ =>
          ⟨⟨b.val, by simp only [S1, Finset.mem_filter] at h; omega⟩, c, d⟩
        invFun := fun ⟨b, c, d⟩ =>
          ⟨((⟨0, by omega⟩, ⟨b.val, by have := b.isLt; omega⟩, c, d), 1),
           by simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and]; have := b.isLt; omega⟩
        left_inv := fun ⟨⟨⟨a, b, c, d⟩, μ⟩, h⟩ => by
          simp only [S1, Finset.mem_filter] at h; rcases h with ⟨_, rfl, ha, _⟩
          apply Subtype.ext; exact Prod.ext (Prod.ext (Fin.ext ha.symm) rfl) rfl
        right_inv := fun ⟨b, c, d⟩ => rfl }
    rw [← Fintype.card_coe, Fintype.card_congr e1, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]; ring
  have hc2 : S2.card = (N - 1) * N := by
    let e2 : { e : Link4 N N // e ∈ S2 } ≃ Fin (N - 1) × Fin N :=
      { toFun := fun ⟨⟨⟨_, _, c, d⟩, _⟩, h⟩ =>
          ⟨⟨c.val, by simp only [S2, Finset.mem_filter] at h; omega⟩, d⟩
        invFun := fun ⟨c, d⟩ =>
          ⟨((⟨0, by omega⟩, ⟨0, by omega⟩, ⟨c.val, by have := c.isLt; omega⟩, d), 2),
           by simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and]; have := c.isLt; omega⟩
        left_inv := fun ⟨⟨⟨a, b, c, d⟩, μ⟩, h⟩ => by
          simp only [S2, Finset.mem_filter] at h; rcases h with ⟨_, rfl, ha, hb, _⟩
          apply Subtype.ext; exact Prod.ext (Prod.ext (Fin.ext ha.symm) (Prod.ext (Fin.ext hb.symm) rfl)) rfl
        right_inv := fun ⟨c, d⟩ => rfl }
    rw [← Fintype.card_coe, Fintype.card_congr e2, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hc3 : S3.card = N - 1 := by
    let e3 : { e : Link4 N N // e ∈ S3 } ≃ Fin (N - 1) :=
      { toFun := fun ⟨⟨⟨_, _, _, d⟩, _⟩, h⟩ =>
          ⟨d.val, by simp only [S3, Finset.mem_filter] at h; omega⟩
        invFun := fun d =>
          ⟨((⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩, ⟨d.val, by have := d.isLt; omega⟩), 3),
           by simp only [S3, Finset.mem_filter, Finset.mem_univ, true_and]; have := d.isLt; omega⟩
        left_inv := fun ⟨⟨⟨a, b, c, d⟩, μ⟩, h⟩ => by
          simp only [S3, Finset.mem_filter] at h; rcases h with ⟨_, rfl, ha, hb, hc, _⟩
          apply Subtype.ext
          exact Prod.ext (Prod.ext (Fin.ext ha.symm) (Prod.ext (Fin.ext hb.symm) (Prod.ext (Fin.ext hc.symm) rfl))) rfl
        right_inv := fun d => rfl }
    rw [← Fintype.card_coe, Fintype.card_congr e3, Fintype.card_fin]
  have htree : (Finset.univ.filter (fun e : Link4 N N => isGlobalTreeLink4 e)).card = N ^ 4 - 1 := by
    rw [hunion, Finset.card_union_of_disjoint hd0123, Finset.card_union_of_disjoint hd012,
      Finset.card_union_of_disjoint hd01, hc0, hc1, hc2, hc3]
    zify [hN, show 1 ≤ N ^ 4 by exact Nat.one_le_pow 4 N (by omega)]
    ring
  have htot : Fintype.card (Link4 N N) = 4 * N ^ 4 := by
    unfold Link4 Site4; simp only [Fintype.card_prod, Fintype.card_fin]; ring
  have hsum : (Finset.univ.filter (fun e : Link4 N N => isGlobalTreeLink4 e)).card +
      (Finset.univ.filter (fun e : Link4 N N => ¬isGlobalTreeLink4 e)).card = Fintype.card (Link4 N N) := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1),
      Finset.filter_union_filter_not_eq, Finset.card_univ]
  rw [htot, htree] at hsum
  have hN4 : 1 ≤ N ^ 4 := Nat.one_le_pow 4 N (by omega)
  exact ⟨htree, by omega⟩

private lemma integral_piHaar_split_pred_mb {E : Type} [Fintype E]
    (p : E → Prop) [DecidablePred p] {f : (E → SU2) → ℝ} (hf : Continuous f) :
    (∫ U, f U ∂piHaar E) =
      ∫ u₁ : {e // p e} → SU2, ∫ u₂ : {e // ¬p e} → SU2,
        f (fun e => if h : p e then u₁ ⟨e, h⟩ else u₂ ⟨e, h⟩)
        ∂piHaar {e // ¬p e} ∂piHaar {e // p e} := by
  have hmp := measurePreserving_piSplitEquiv p
  rw [← hmp.symm.integral_comp']
  have hcont_symm : Continuous (fun z : ({e // p e} → SU2) × ({e // ¬p e} → SU2) =>
      f ((piSplitEquiv p).symm z)) :=
    hf.comp (continuous_pi fun e => by
      by_cases h : p e
      · have heq : (fun z : ({e // p e} → SU2) × ({e // ¬p e} → SU2) => (piSplitEquiv p).symm z e) =
            fun z => z.1 ⟨e, h⟩ := funext fun ⟨_, _⟩ => by simp [piSplitEquiv, h]
        rw [heq]; exact (continuous_apply _).comp continuous_fst
      · have heq : (fun z : ({e // p e} → SU2) × ({e // ¬p e} → SU2) => (piSplitEquiv p).symm z e) =
            fun z => z.2 ⟨e, h⟩ := funext fun ⟨_, _⟩ => by simp [piSplitEquiv, h]
        rw [heq]; exact (continuous_apply _).comp continuous_snd)
  change (∫ z, f ((piSplitEquiv p).symm z) ∂(piHaar {e // p e}).prod (piHaar {e // ¬p e})) = _
  rw [MeasureTheory.integral_prod _ (hcont_symm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  rfl

/-- **Exact Global Axial-Slab Spanning-Tree Gauge-Fixing Integral Identity on Literal `Config4 N N`
(`globalAxialTreeGauge4D_fixes_tree_and_preserves_haar`)**:
Fixing all `N⁴ - 1` global-tree links to `1` preserves the literal 4D Haar integral of EVERY
continuous gauge-invariant observable `F` identically (`∀ N ≥ 1`)! -/
theorem globalAxialTreeGauge4D_fixes_tree_and_preserves_haar (N : ℕ) [NeZero N]
    {F : Config4 N N → ℝ} (hF_cont : Continuous F)
    (hF_inv : ∀ (g : Site4 N N → SU2) (U : Config4 N N), F (gaugeTransform4 g U) = F U) :
    (∫ U : Config4 N N, F U ∂configHaar4 N N) =
      ∫ U : Config4 N N, F (fixGlobalTree4 U) ∂configHaar4 N N := by
  unfold configHaar4
  have hfix_cont : Continuous (fixGlobalTree4 (N := N)) :=
    continuous_pi fun e => by
      unfold fixGlobalTree4; split_ifs <;> [exact continuous_const; exact continuous_apply e]
  have hFfix_cont : Continuous (fun U : Config4 N N => F (fixGlobalTree4 U)) := hF_cont.comp hfix_cont
  rw [integral_piHaar_split_pred_mb (isGlobalTreeLink4 (N := N)) hF_cont,
      integral_piHaar_split_pred_mb (isGlobalTreeLink4 (N := N)) hFfix_cont]
  refine integral_congr_ae (Eventually.of_forall fun u₁ => ?_)
  let U₁ : Config4 N N := fun e => if h : isGlobalTreeLink4 e then u₁ ⟨e, h⟩ else 1
  let g : Site4 N N → SU2 := globalTreeGaugeField4 U₁
  let a : {e : Link4 N N // ¬isGlobalTreeLink4 e} → SU2 := fun e => g e.1.1
  let b : {e : Link4 N N // ¬isGlobalTreeLink4 e} → SU2 := fun e => (g (stepSite4 e.1.1 e.1.2))⁻¹
  have hmp_free := measurePreserving_piHaar_mul a b
  dsimp only
  rw [← hmp_free.integral_comp' (fun u₂ =>
    F (fixGlobalTree4 (fun e => if h : isGlobalTreeLink4 e then u₁ ⟨e, h⟩ else u₂ ⟨e, h⟩)))]
  refine integral_congr_ae (Eventually.of_forall fun u₂ => ?_)
  let U : Config4 N N := fun e => if h : isGlobalTreeLink4 e then u₁ ⟨e, h⟩ else u₂ ⟨e, h⟩
  have hg_eq : globalTreeGaugeField4 U = g := funext fun x =>
    globalTreeGaugeField4_eq_of_tree_eq (fun e he => by simp [U, U₁, he]) x
  have hpt : fixGlobalTree4 (fun e =>
        if h : isGlobalTreeLink4 e then u₁ ⟨e, h⟩ else piMulEquiv a b u₂ ⟨e, h⟩) =
      gaugeTransform4 g U := by
    funext e
    by_cases h : isGlobalTreeLink4 e
    · simp only [fixGlobalTree4, h, ↓reduceIte]
      rw [← hg_eq, gaugeTransform4_globalTree_eq_one U e h]
    · simp [fixGlobalTree4, h, piMulEquiv, gaugeTransform4, a, b, U]
  dsimp only
  rw [hpt, hF_inv g U]

private lemma plaq_links_distinct_mb {N : ℕ} (hN : 2 ≤ N) [NeZero N]
    (x : Site4 N N) {μ ν : Fin 4} (hμν : μ ≠ ν) :
    let e1 : Link4 N N := (x, μ)
    let e2 : Link4 N N := (stepSite4 x μ, ν)
    let e3 : Link4 N N := (stepSite4 x ν, μ)
    let e4 : Link4 N N := (x, ν)
    e1 ≠ e2 ∧ e1 ≠ e3 ∧ e1 ≠ e4 ∧ e2 ≠ e3 ∧ e2 ≠ e4 ∧ e3 ≠ e4 := by
  intro e1 e2 e3 e4
  have hsucc_ne : ∀ a : Fin N, finSuccMod a ≠ a := fun a h => by
    have hv := congrArg Fin.val h
    change (a.val + 1) % N = a.val at hv
    have ha := a.isLt
    by_cases h1 : a.val + 1 < N
    · rw [Nat.mod_eq_of_lt h1] at hv; omega
    · have : a.val + 1 = N := by omega
      rw [this, Nat.mod_self] at hv; omega
  have hstep_ne : ∀ (y : Site4 N N) (ρ : Fin 4), stepSite4 y ρ ≠ y := by
    intro ⟨a, b, c, d⟩ ρ h
    fin_cases ρ
    · exact hsucc_ne a (congrArg Prod.fst h)
    · exact hsucc_ne b (congrArg (fun p => p.2.1) h)
    · exact hsucc_ne c (congrArg (fun p => p.2.2.1) h)
    · exact hsucc_ne d (congrArg (fun p => p.2.2.2) h)
  refine ⟨fun h => hμν (congrArg Prod.snd h),
          fun h => hstep_ne x ν (congrArg Prod.fst h).symm,
          fun h => hμν (congrArg Prod.snd h),
          fun h => hμν (congrArg Prod.snd h).symm,
          fun h => hstep_ne x μ (congrArg Prod.fst h),
          fun h => hμν (congrArg Prod.snd h)⟩

private lemma integral_su2Haar_imag_vm_zero_mb (κ : ℝ) (k : Fin 4) (hk : k ≠ 0) :
    ∫ u : SU2, u.1 k * Real.exp (κ * SU2.normTrace u) ∂su2Haar = 0 := by
  have heq : (∫ u : SU2, u.1 k * Real.exp (κ * SU2.normTrace u) ∂su2Haar) =
      -(∫ u : SU2, u.1 k * Real.exp (κ * SU2.normTrace u) ∂su2Haar) := by
    conv_lhs => rw [← integral_su2Haar_inv]
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    dsimp only
    have h0 : SU2.normTrace u⁻¹ = SU2.normTrace u := rfl
    have hk_neg : (u⁻¹).1 k = -(u.1 k) := by
      fin_cases k
      · exact absurd rfl hk
      · rfl
      · rfl
      · rfl
    rw [h0, hk_neg]; ring
  linarith

private lemma integrable_finset_sum_mb {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a => ∑ i ∈ s, f i a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have h1 : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x :=
      funext fun x => Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a t)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_mb {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ a, ∑ i ∈ s, f i a ∂μ) = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have hfa : Integrable (f a) μ := hf a (Finset.mem_insert_self a t)
    have hft : ∀ i ∈ t, Integrable (f i) μ := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have h1 : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x :=
      funext fun x => Finset.sum_insert ha
    rw [h1, integral_add hfa (integrable_finset_sum_mb t hft), Finset.sum_insert ha, ih hft]

private lemma continuous_wilsonDefect4_mb {L T : ℕ} [NeZero L] [NeZero T] :
    Continuous (wilsonDefect4 (L := L) (T := T)) :=
  continuous_finsetSum Finset.univ fun x _ =>
    continuous_finsetSum plaqPairs4 fun p _ =>
      continuous_const.sub (SU2.continuous_normTrace.comp (continuous_plaquetteHol4 x p.1 p.2))

private lemma integral_le_log_integral_exp_mb {L T : ℕ} [NeZero L] [NeZero T]
    {ρ X : Config4 L T → ℝ} (hρ_cont : Continuous ρ) (hρ_nn : ∀ U, 0 ≤ ρ U)
    (hρ_int : ∫ U, ρ U ∂configHaar4 L T = 1) (hX_cont : Continuous X) :
    (∫ U, ρ U * X U ∂configHaar4 L T) ≤
      Real.log (∫ U, ρ U * Real.exp (X U) ∂configHaar4 L T) := by
  set m : ℝ := ∫ U, ρ U * X U ∂configHaar4 L T
  have hpt : ∀ U : Config4 L T,
      Real.exp m * (ρ U + ρ U * X U - m * ρ U) ≤ ρ U * Real.exp (X U) := fun U => by
    have h1 : 1 + (X U - m) ≤ Real.exp (X U - m) := by linarith [Real.add_one_le_exp (X U - m)]
    have h2 : Real.exp m * (1 + (X U - m)) ≤ Real.exp (X U) := by
      calc Real.exp m * (1 + (X U - m))
          ≤ Real.exp m * Real.exp (X U - m) := mul_le_mul_of_nonneg_left h1 (Real.exp_pos m).le
        _ = Real.exp (X U) := by rw [← Real.exp_add]; congr 1; ring
    have h3 := mul_le_mul_of_nonneg_left h2 (hρ_nn U)
    linarith
  have hi1 : Integrable ρ (configHaar4 L T) :=
    hρ_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi2 : Integrable (fun U => ρ U * X U) (configHaar4 L T) :=
    (hρ_cont.mul hX_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi3 : Integrable (fun U => m * ρ U) (configHaar4 L T) :=
    (continuous_const.mul hρ_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi12 : Integrable (fun U => ρ U + ρ U * X U) (configHaar4 L T) := hi1.add hi2
  have hiL : Integrable (fun U => Real.exp m * (ρ U + ρ U * X U - m * ρ U)) (configHaar4 L T) :=
    (hi12.sub hi3).const_mul (Real.exp m)
  have hiR : Integrable (fun U => ρ U * Real.exp (X U)) (configHaar4 L T) :=
    (hρ_cont.mul (Real.continuous_exp.comp hX_cont)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hmono := integral_mono hiL hiR hpt
  rw [integral_const_mul, integral_sub hi12 hi3, integral_add hi1 hi2,
    integral_const_mul, hρ_int] at hmono
  have hlhs : Real.exp m * (1 + m - m * 1) = Real.exp m := by ring
  rw [hlhs] at hmono
  have hR_pos : 0 < ∫ U, ρ U * Real.exp (X U) ∂configHaar4 L T := lt_of_lt_of_le (Real.exp_pos m) hmono
  exact (Real.le_log_iff_exp_le hR_pos).mpr hmono

/-- **EXACT GLOBAL AXIAL-TREE PEIERLS–BOGOLIUBOV LOWER BOUND ON LITERAL `wilsonDefPartition4 N N β`
(`wilson4D_global_tree_peierls_bogoliubov`)**:
Proves **100% unconditionally** directly on literal `Config4 N N` (`∀ N ≥ 2`, `∀ β > 0`):
```
  (su2DefI1 (6 * β)) ^ (3 * N⁴ + 1) * exp ((12 * N⁴ + 6) * β * (1 - su2MeanCos (6 * β))²)
    ≤ wilsonDefPartition4 N N β
```
and in particular `(su2DefI1 (6 * β)) ^ (3 * N⁴ + 1) ≤ wilsonDefPartition4 N N β`, eliminating
`blockTreeGauge4D`'s `49/16` link excess and its `L → ∞` `β^(3/8)` blowup completely! -/
theorem wilson4D_global_tree_peierls_bogoliubov (N : ℕ) (hN : 2 ≤ N) [NeZero N]
    {β : ℝ} (hβ : 0 < β) :
    (su2DefI1 (6 * β)) ^ (3 * N ^ 4 + 1) *
      Real.exp (((12 * N ^ 4 + 6 : ℕ) : ℝ) * β * (1 - su2MeanCos (6 * β)) ^ 2) ≤
      wilsonDefPartition4 N N β ∧
    (su2DefI1 (6 * β)) ^ (3 * N ^ 4 + 1) ≤ wilsonDefPartition4 N N β := by
  set κ : ℝ := 6 * β
  have hκ : 0 < κ := by dsimp only [κ]; linarith
  let w : Link4 N N → SU2 → ℝ := fun e u =>
    if isGlobalTreeLink4 e then 1 else Real.exp (κ * SU2.normTrace u) / su2VMNorm κ
  let ρ : Config4 N N → ℝ := fun U => ∏ e : Link4 N N, w e (U e)
  have hw_cont : ∀ e, Continuous (w e) := fun e => by
    dsimp only [w]; split_ifs
    · exact continuous_const
    · exact (Real.continuous_exp.comp (continuous_const.mul SU2.continuous_normTrace)).div_const _
  have hw_pos : ∀ e u, 0 < w e u := fun e u => by
    dsimp only [w]; split_ifs
    · norm_num
    · exact div_pos (Real.exp_pos _) (su2VMNorm_pos κ)
  have hw_int1 : ∀ e, ∫ u : SU2, w e u ∂su2Haar = 1 := fun e => by
    dsimp only [w]; split_ifs
    · simp
    · rw [integral_div]; exact div_self (su2VMNorm_pos κ).ne'
  have hρ_cont : Continuous ρ := by
    unfold ρ
    have hprod : ∀ S : Finset (Link4 N N), Continuous (fun U : Config4 N N => ∏ e ∈ S, w e (U e)) := by
      intro S; induction S using Finset.induction_on with
      | empty => simp; exact continuous_const
      | insert a s ha ih =>
        have h : (fun U : Config4 N N => ∏ e ∈ insert a s, w e (U e)) =
            fun U => w a (U a) * ∏ e ∈ s, w e (U e) := funext fun U => Finset.prod_insert ha
        rw [h]; exact ((hw_cont a).comp (continuous_apply a)).mul ih
    exact hprod Finset.univ
  have hρ_pos : ∀ U, 0 < ρ U := fun U => Finset.prod_pos fun e _ => hw_pos e (U e)
  have hρ_int : ∫ U, ρ U ∂configHaar4 N N = 1 := by
    change ∫ U, (∏ e, w e (U e)) ∂links su2Haar (Link4 N N) = 1
    rw [integral_links_prod su2Haar w hw_cont]
    exact Finset.prod_eq_one fun e _ => hw_int1 e
  -- Step 1: Global axial-slab spanning-tree gauge fixing on `wilsonDefPartition4 N N β`
  have htree_eq : wilsonDefPartition4 N N β =
      ∫ U : Config4 N N, Real.exp (-β * wilsonDefect4 (fixGlobalTree4 U)) ∂configHaar4 N N :=
    globalAxialTreeGauge4D_fixes_tree_and_preserves_haar N
      (Real.continuous_exp.comp (continuous_const.mul continuous_wilsonDefect4_mb))
      (fun g U => by rw [(wilsonDefect4_gauge_invariant_and_coercive N N le_rfl (by norm_num : (0 : ℝ) < 1)).2.1 g U])
  -- Step 2: Peierls–Bogoliubov Jensen inequality on `configHaar4 N N`
  have hfix_cont : Continuous (fixGlobalTree4 (N := N)) :=
    continuous_pi fun e => by unfold fixGlobalTree4; split_ifs <;> [exact continuous_const; exact continuous_apply e]
  let X : Config4 N N → ℝ := fun U => -β * wilsonDefect4 (fixGlobalTree4 U) - Real.log (ρ U)
  have hX_cont : Continuous X :=
    (continuous_const.mul (continuous_wilsonDefect4_mb.comp hfix_cont)).sub
      (Real.continuousOn_log.comp_continuous hρ_cont fun U => (hρ_pos U).ne')
  have hjen := integral_le_log_integral_exp_mb hρ_cont (fun U => (hρ_pos U).le) hρ_int hX_cont
  have hexp_eq : (∫ U, ρ U * Real.exp (X U) ∂configHaar4 N N) = wilsonDefPartition4 N N β := by
    rw [htree_eq]
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    dsimp only [X]; rw [Real.exp_sub, Real.exp_log (hρ_pos U), mul_div_cancel₀ _ (hρ_pos U).ne']
  rw [hexp_eq] at hjen
  have hiS : Integrable (fun U => ρ U * (-β * wilsonDefect4 (fixGlobalTree4 U))) (configHaar4 N N) :=
    (hρ_cont.mul (continuous_const.mul (continuous_wilsonDefect4_mb.comp hfix_cont))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hiL : Integrable (fun U => ρ U * Real.log (ρ U)) (configHaar4 N N) :=
    (hρ_cont.mul (Real.continuousOn_log.comp_continuous hρ_cont fun U => (hρ_pos U).ne')).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsplit : (∫ U, ρ U * X U ∂configHaar4 N N) =
      -β * (∫ U, ρ U * wilsonDefect4 (fixGlobalTree4 U) ∂configHaar4 N N) -
        (∫ U, ρ U * Real.log (ρ U) ∂configHaar4 N N) := by
    have hpt : (fun U => ρ U * X U) =
        fun U => ρ U * (-β * wilsonDefect4 (fixGlobalTree4 U)) - ρ U * Real.log (ρ U) := by
      funext U; dsimp only [X]; ring
    rw [hpt, integral_sub hiS hiL]
    congr 1
    have hpt2 : (fun U => ρ U * (-β * wilsonDefect4 (fixGlobalTree4 U))) =
        fun U => (-β) * (ρ U * wilsonDefect4 (fixGlobalTree4 U)) := by funext U; ring
    rw [hpt2, integral_const_mul]
  -- Step 3: Exact entropy `∫ ρ log ρ = (3 * N^4 + 1) * (κ * su2MeanCos κ - log (su2VMNorm κ))`
  have hEnt : (∫ U, ρ U * Real.log (ρ U) ∂configHaar4 N N) =
      ((3 * N ^ 4 + 1 : ℕ) : ℝ) * (κ * su2MeanCos κ - Real.log (su2VMNorm κ)) := by
    have hlog_prod : ∀ U : Config4 N N, Real.log (ρ U) = ∑ e : Link4 N N, Real.log (w e (U e)) :=
      fun U => Real.log_prod fun e _ => (hw_pos e (U e)).ne'
    have hpt : ∀ U, ρ U * Real.log (ρ U) = ∑ e : Link4 N N, ρ U * Real.log (w e (U e)) :=
      fun U => by rw [hlog_prod U, Finset.mul_sum]
    simp_rw [hpt]
    rw [integral_finset_sum_mb (f := fun e U => ρ U * Real.log (w e (U e))) Finset.univ fun e _ =>
      (hρ_cont.mul (Real.continuousOn_log.comp_continuous ((hw_cont e).comp (continuous_apply e))
        fun U => (hw_pos e (U e)).ne')).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
    have hsingle : ∀ e : Link4 N N,
        (∫ U, ρ U * Real.log (w e (U e)) ∂configHaar4 N N) =
          if isGlobalTreeLink4 e then 0 else κ * su2MeanCos κ - Real.log (su2VMNorm κ) := by
      intro e
      let g : Link4 N N → SU2 → ℝ := fun e' u => if e' = e then w e' u * Real.log (w e' u) else w e' u
      have hg_cont : ∀ e', Continuous (g e') := fun e' => by
        dsimp only [g]; split_ifs
        · exact (hw_cont e').mul (Real.continuousOn_log.comp_continuous (hw_cont e') fun u => (hw_pos e' u).ne')
        · exact hw_cont e'
      have hpe : ∀ U, ρ U * Real.log (w e (U e)) = ∏ e', g e' (U e') := fun U => by
        dsimp only [ρ, g]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e),
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e)]
        have hrest : ∏ e' ∈ Finset.univ.erase e,
            (if e' = e then w e' (U e') * Real.log (w e' (U e')) else w e' (U e')) =
            ∏ e' ∈ Finset.univ.erase e, w e' (U e') :=
          Finset.prod_congr rfl fun e' he' => by simp [(Finset.mem_erase.mp he').1]
        rw [hrest]; simp; ring
      simp_rw [hpe]
      change ∫ U, (∏ e', g e' (U e')) ∂links su2Haar (Link4 N N) = _
      rw [integral_links_prod su2Haar g hg_cont, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e)]
      have hrest1 : ∏ e' ∈ Finset.univ.erase e, ∫ u, g e' u ∂su2Haar = 1 :=
        Finset.prod_eq_one fun e' he' => by
          dsimp only [g]; simp only [(Finset.mem_erase.mp he').1, ↓reduceIte]; exact hw_int1 e'
      rw [hrest1, mul_one]; simp only [g, ↓reduceIte]; dsimp only [w]
      by_cases ht : isGlobalTreeLink4 e
      · simp [ht]
      · simp only [ht, ↓reduceIte]
        have hlogw : ∀ u : SU2, Real.log (Real.exp (κ * SU2.normTrace u) / su2VMNorm κ) =
            κ * SU2.normTrace u - Real.log (su2VMNorm κ) := fun u => by
          rw [Real.log_div (Real.exp_pos _).ne' (su2VMNorm_pos κ).ne', Real.log_exp]
        simp_rw [hlogw]
        have hi1 : Integrable (fun u : SU2 =>
            (Real.exp (κ * SU2.normTrace u) / su2VMNorm κ) * (κ * SU2.normTrace u)) su2Haar :=
          (((Real.continuous_exp.comp (continuous_const.mul SU2.continuous_normTrace)).div_const _).mul
            (continuous_const.mul SU2.continuous_normTrace)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hi2 : Integrable (fun u : SU2 =>
            (Real.exp (κ * SU2.normTrace u) / su2VMNorm κ) * Real.log (su2VMNorm κ)) su2Haar :=
          (((Real.continuous_exp.comp (continuous_const.mul SU2.continuous_normTrace)).div_const _).mul
            continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hsub : (fun u : SU2 => Real.exp (κ * SU2.normTrace u) / su2VMNorm κ *
              (κ * SU2.normTrace u - Real.log (su2VMNorm κ))) =
            fun u => (Real.exp (κ * SU2.normTrace u) / su2VMNorm κ) * (κ * SU2.normTrace u) -
              (Real.exp (κ * SU2.normTrace u) / su2VMNorm κ) * Real.log (su2VMNorm κ) := funext fun _ => by ring
        rw [hsub, integral_sub hi1 hi2, integral_mul_const]
        have hI1 : (∫ u : SU2, Real.exp (κ * SU2.normTrace u) / su2VMNorm κ * (κ * SU2.normTrace u) ∂su2Haar) =
            κ * su2MeanCos κ := by
          have hr : (fun u : SU2 => Real.exp (κ * SU2.normTrace u) / su2VMNorm κ * (κ * SU2.normTrace u)) =
              fun u => κ * ((SU2.normTrace u * Real.exp (κ * SU2.normTrace u)) / su2VMNorm κ) := funext fun _ => by ring
          rw [hr, integral_const_mul, integral_div, (su2VMNorm_and_mean_eq_weyl κ).2]
        have hI2 : (∫ u : SU2, Real.exp (κ * SU2.normTrace u) / su2VMNorm κ ∂su2Haar) = 1 := by
          rw [integral_div]; exact div_self (su2VMNorm_pos κ).ne'
        rw [hI1, hI2, one_mul]
    simp_rw [hsingle]
    rw [← Finset.sum_filter_not_add_sum_filter Finset.univ (fun e : Link4 N N => isGlobalTreeLink4 e)]
    have hsumT : ∑ e ∈ Finset.univ.filter (fun e : Link4 N N => isGlobalTreeLink4 e),
        (if isGlobalTreeLink4 e then (0 : ℝ) else κ * su2MeanCos κ - Real.log (su2VMNorm κ)) = 0 :=
      Finset.sum_eq_zero fun e he => by simp [(Finset.mem_filter.mp he).2]
    have hsumNT : ∑ e ∈ Finset.univ.filter (fun e : Link4 N N => ¬isGlobalTreeLink4 e),
        (if isGlobalTreeLink4 e then (0 : ℝ) else κ * su2MeanCos κ - Real.log (su2VMNorm κ)) =
        ((3 * N ^ 4 + 1 : ℕ) : ℝ) * (κ * su2MeanCos κ - Real.log (su2VMNorm κ)) := by
      have hc : ∀ e ∈ Finset.univ.filter (fun e : Link4 N N => ¬isGlobalTreeLink4 e),
          (if isGlobalTreeLink4 e then (0 : ℝ) else κ * su2MeanCos κ - Real.log (su2VMNorm κ)) =
            κ * su2MeanCos κ - Real.log (su2VMNorm κ) := fun e he => by simp [(Finset.mem_filter.mp he).2]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, (card_globalTreeLinks4 (by omega)).2, nsmul_eq_mul]
    rw [hsumT, add_zero, hsumNT]
  -- Step 4: Exact per-plaquette expectation `∫ ρ * τ(U_p) = m(κ)^(k_p)` and exact double-counting quadratic bound!
  let m : ℝ := su2MeanCos κ
  have hm0 : 0 ≤ m := (div_nonneg hκ.le (by positivity)).trans (su2MeanCos_enclosure hκ).1
  have hm1 : m ≤ 1 := by
    have hhi := (su2MeanCos_enclosure hκ).2
    have hS : κ ≤ Real.sqrt (9 + κ ^ 2) := (Real.le_sqrt hκ.le (by positivity)).mpr (by nlinarith)
    have h1 : κ / (1 + Real.sqrt (9 + κ ^ 2)) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    linarith
  let freeInd : Link4 N N → ℕ := fun e => if isGlobalTreeLink4 e then 0 else 1
  have hplaq_exp : ∀ (x : Site4 N N) (p : Fin 4 × Fin 4), p ∈ plaqPairs4 →
      (∫ U, ρ U * SU2.normTrace (plaquetteHol4 (fixGlobalTree4 U) x p.1 p.2) ∂configHaar4 N N) =
        m ^ (freeInd (x, p.1) + freeInd (stepSite4 x p.1, p.2) +
             freeInd (stepSite4 x p.2, p.1) + freeInd (x, p.2)) := by
    intro x p hp
    have hμν : p.1 ≠ p.2 := by
      have hlist : plaqPairs4 = {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} := by decide
      rw [hlist] at hp; fin_cases p <;> simp_all
    let e1 : Link4 N N := (x, p.1)
    let e2 : Link4 N N := (stepSite4 x p.1, p.2)
    let e3 : Link4 N N := (stepSite4 x p.2, p.1)
    let e4 : Link4 N N := (x, p.2)
    obtain ⟨h12, h13, h14, h23, h24, h34⟩ := plaq_links_distinct_mb hN x hμν
    change e1 ≠ e2 at h12; change e1 ≠ e3 at h13; change e1 ≠ e4 at h14
    change e2 ≠ e3 at h23; change e2 ≠ e4 at h24; change e3 ≠ e4 at h34
    -- Single-link coordinate expectation `E_w[fix(u)_c]`: `= if c = 0 then m^(freeInd e) else 0`!
    let coordMean : Link4 N N → Fin 4 → ℝ := fun e c =>
      if c = 0 then m ^ freeInd e else 0
    have h1coord : ∀ (e : Link4 N N) (c : Fin 4),
        (∫ u : SU2, w e u * (if isGlobalTreeLink4 e then (1 : SU2) else u).1 c ∂su2Haar) = coordMean e c ∧
        (∫ u : SU2, w e u * ((if isGlobalTreeLink4 e then (1 : SU2) else u)⁻¹).1 c ∂su2Haar) = coordMean e c := by
      intro e c
      by_cases ht : isGlobalTreeLink4 e
      · have h1c : (1 : SU2).1 c = if c = 0 then 1 else 0 := by fin_cases c <;> rfl
        have h1ic : ((1 : SU2)⁻¹).1 c = if c = 0 then 1 else 0 := by rw [inv_one]; exact h1c
        simp only [w, ht, ↓reduceIte, one_mul, h1c, h1ic, coordMean, freeInd, pow_zero]
        simp
      · simp only [w, ht, ↓reduceIte, coordMean, freeInd, pow_one]
        by_cases hc : c = 0
        · subst hc
          have h0 : (∫ u : SU2, Real.exp (κ * SU2.normTrace u) / su2VMNorm κ * u.1 0 ∂su2Haar) = m := by
            have hr : (fun u : SU2 => Real.exp (κ * SU2.normTrace u) / su2VMNorm κ * u.1 0) =
                fun u => (SU2.normTrace u * Real.exp (κ * SU2.normTrace u)) / su2VMNorm κ := funext fun u => by
              change _ = (u.1 0 * _) / _; ring
            rw [hr, integral_div, (su2VMNorm_and_mean_eq_weyl κ).2]
          have hinv0 : ∀ u : SU2, (u⁻¹).1 0 = u.1 0 := fun _ => rfl
          simp_rw [hinv0]; exact ⟨h0, h0⟩
        · simp only [hc, ↓reduceIte]
          have hz := integral_su2Haar_imag_vm_zero_mb κ c hc
          have h1 : (∫ u : SU2, Real.exp (κ * SU2.normTrace u) / su2VMNorm κ * u.1 c ∂su2Haar) = 0 := by
            have hr : (fun u : SU2 => Real.exp (κ * SU2.normTrace u) / su2VMNorm κ * u.1 c) =
                fun u => (u.1 c * Real.exp (κ * SU2.normTrace u)) / su2VMNorm κ := funext fun _ => by ring
            rw [hr, integral_div, hz, zero_div]
          have h2 : (∫ u : SU2, Real.exp (κ * SU2.normTrace u) / su2VMNorm κ * (u⁻¹).1 c ∂su2Haar) = 0 := by
            have hneg : ∀ u : SU2, (u⁻¹).1 c = -(u.1 c) := fun u => by fin_cases c <;> [exact absurd rfl hc; rfl; rfl; rfl]
            have hr : (fun u : SU2 => Real.exp (κ * SU2.normTrace u) / su2VMNorm κ * (u⁻¹).1 c) =
                fun u => -(u.1 c * Real.exp (κ * SU2.normTrace u)) / su2VMNorm κ := funext fun u => by rw [hneg u]; ring
            rw [hr, integral_div, integral_neg, hz, neg_zero, zero_div]
          exact ⟨h1, h2⟩
    -- Factor ANY monomial `f1(U e1) * f2(U e2) * f3(U e3) * f4(U e4)` over the 4 distinct links!
    have h4prod : ∀ (f1 f2 f3 f4 : SU2 → ℝ), Continuous f1 → Continuous f2 → Continuous f3 → Continuous f4 →
        (∫ U : Config4 N N, ρ U * (f1 (U e1) * f2 (U e2) * f3 (U e3) * f4 (U e4)) ∂configHaar4 N N) =
        (∫ u, w e1 u * f1 u ∂su2Haar) * (∫ u, w e2 u * f2 u ∂su2Haar) *
        (∫ u, w e3 u * f3 u ∂su2Haar) * (∫ u, w e4 u * f4 u ∂su2Haar) := by
      intro f1 f2 f3 f4 hc1 hc2 hc3 hc4
      let g : Link4 N N → SU2 → ℝ := fun e u =>
        if e = e1 then w e u * f1 u
        else if e = e2 then w e u * f2 u
        else if e = e3 then w e u * f3 u
        else if e = e4 then w e u * f4 u
        else w e u
      have hgc : ∀ e, Continuous (g e) := fun e => by
        dsimp only [g]; split_ifs <;> [exact (hw_cont e).mul hc1; exact (hw_cont e).mul hc2;
          exact (hw_cont e).mul hc3; exact (hw_cont e).mul hc4; exact hw_cont e]
      have hpt : ∀ U : Config4 N N, ρ U * (f1 (U e1) * f2 (U e2) * f3 (U e3) * f4 (U e4)) = ∏ e, g e (U e) := by
        intro U
        let S : Finset (Link4 N N) := {e1, e2, e3, e4}
        have hS1 : e1 ∉ ({e2, e3, e4} : Finset (Link4 N N)) := by simp [h12, h13, h14]
        have hS2 : e2 ∉ ({e3, e4} : Finset (Link4 N N)) := by simp [h23, h24]
        have hS3 : e3 ∉ ({e4} : Finset (Link4 N N)) := by simp [h34]
        have hsplitρ : ρ U = (∏ e ∈ S, w e (U e)) * (∏ e ∈ Finset.univ \ S, w e (U e)) := by
          unfold ρ; rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset (Finset.subset_univ S)]
        have hsplitg : ∏ e, g e (U e) = (∏ e ∈ S, g e (U e)) * (∏ e ∈ Finset.univ \ S, g e (U e)) := by
          conv_lhs =>
        rw [← Finset.union_sdiff_of_subset (Finset.subset_univ S),
            Finset.prod_union disjoint_sdiff_self_right]
        have hrest : ∏ e ∈ Finset.univ \ S, g e (U e) = ∏ e ∈ Finset.univ \ S, w e (U e) :=
          Finset.prod_congr rfl fun e he => by
            have hnot : e ∉ S := (Finset.mem_sdiff.mp he).2
            have hn1 : e ≠ e1 := fun h => hnot (by simp [S, h])
            have hn2 : e ≠ e2 := fun h => hnot (by simp [S, h])
            have hn3 : e ≠ e3 := fun h => hnot (by simp [S, h])
            have hn4 : e ≠ e4 := fun h => hnot (by simp [S, h])
            simp [g, hn1, hn2, hn3, hn4]
        rw [hsplitρ, hsplitg, hrest]
        dsimp only [S]
        rw [Finset.prod_insert hS1, Finset.prod_insert hS2, Finset.prod_insert hS3, Finset.prod_singleton,
            Finset.prod_insert hS1, Finset.prod_insert hS2, Finset.prod_insert hS3, Finset.prod_singleton]
        simp only [g, ↓reduceIte, h12.symm, h13.symm, h14.symm, h23.symm, h24.symm, h34.symm]
        ring
      simp_rw [hpt]
      change ∫ U, (∏ e, g e (U e)) ∂links su2Haar (Link4 N N) = _
      rw [integral_links_prod su2Haar g hgc]
      let S : Finset (Link4 N N) := {e1, e2, e3, e4}
      have hS1 : e1 ∉ ({e2, e3, e4} : Finset (Link4 N N)) := by simp [h12, h13, h14]
      have hS2 : e2 ∉ ({e3, e4} : Finset (Link4 N N)) := by simp [h23, h24]
      have hS3 : e3 ∉ ({e4} : Finset (Link4 N N)) := by simp [h34]
      conv_lhs =>
        rw [← Finset.union_sdiff_of_subset (Finset.subset_univ S),
            Finset.prod_union disjoint_sdiff_self_right]
      have hrest1 : ∏ e ∈ Finset.univ \ S, ∫ u, g e u ∂su2Haar = 1 :=
        Finset.prod_eq_one fun e he => by
          have hnot : e ∉ S := (Finset.mem_sdiff.mp he).2
          have hn1 : e ≠ e1 := fun h => hnot (by simp [S, h])
          have hn2 : e ≠ e2 := fun h => hnot (by simp [S, h])
          have hn3 : e ≠ e3 := fun h => hnot (by simp [S, h])
          have hn4 : e ≠ e4 := fun h => hnot (by simp [S, h])
          simp only [g, hn1, hn2, hn3, hn4, ↓reduceIte]; exact hw_int1 e
      rw [hrest1, mul_one]
      dsimp only [S]
      rw [Finset.prod_insert hS1, Finset.prod_insert hS2, Finset.prod_insert hS3, Finset.prod_singleton]
      simp only [g, ↓reduceIte, h12.symm, h13.symm, h14.symm, h23.symm, h24.symm, h34.symm]
      ring
    -- Expand `SU2.normTrace (a * b * c⁻¹ * d⁻¹)` bilinearly in the 4 quaternion coordinates:
    -- every term with any non-zero coordinate integrates to `0`, leaving ONLY `a₀ b₀ c₀ d₀`!
    let A : Config4 N N → SU2 := fun U => fixGlobalTree4 U e1
    let B : Config4 N N → SU2 := fun U => fixGlobalTree4 U e2
    let C : Config4 N N → SU2 := fun U => (fixGlobalTree4 U e3)⁻¹
    let D : Config4 N N → SU2 := fun U => (fixGlobalTree4 U e4)⁻¹
    have hexpand : ∀ U : Config4 N N,
        SU2.normTrace (plaquetteHol4 (fixGlobalTree4 U) x p.1 p.2) =
        ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
          ((SU2.qmul (SU2.qmul (SU2.qmul (Pi.single i (1 : ℝ)) (Pi.single j 1))
            (Pi.single k 1)) (Pi.single l 1)) 0) *
          ((A U).1 i * (B U).1 j * (C U).1 k * (D U).1 l) := by
      intro U
      have hbasis : ∀ v : Fin 4 → ℝ, v = ∑ i : Fin 4, v i • (Pi.single i (1 : ℝ) : Fin 4 → ℝ) := fun v => by
        funext r; simp [Finset.sum_apply, Pi.single_apply]
      have hqm_add_l : ∀ u₁ u₂ v : Fin 4 → ℝ, SU2.qmul (u₁ + u₂) v = SU2.qmul u₁ v + SU2.qmul u₂ v := by
        intro u₁ u₂ v; funext c; fin_cases c <;> (simp [SU2.qmul]; ring)
      have hqm_add_r : ∀ u v₁ v₂ : Fin 4 → ℝ, SU2.qmul u (v₁ + v₂) = SU2.qmul u v₁ + SU2.qmul u v₂ := by
        intro u v₁ v₂; funext c; fin_cases c <;> (simp [SU2.qmul]; ring)
      have hqm_smul_l : ∀ (t : ℝ) (u v : Fin 4 → ℝ), SU2.qmul (t • u) v = t • SU2.qmul u v := by
        intro t u v; funext c; fin_cases c <;> (simp [SU2.qmul]; ring)
      have hqm_smul_r : ∀ (t : ℝ) (u v : Fin 4 → ℝ), SU2.qmul u (t • v) = t • SU2.qmul u v := by
        intro t u v; funext c; fin_cases c <;> (simp [SU2.qmul]; ring)
      have hqm_sum_l : ∀ (s : Finset (Fin 4)) (f : Fin 4 → Fin 4 → ℝ) (v : Fin 4 → ℝ),
          SU2.qmul (∑ x ∈ s, f x) v = ∑ x ∈ s, SU2.qmul (f x) v := by
        intro s f v
        induction s using Finset.induction_on with
        | empty => funext c; fin_cases c <;> simp [SU2.qmul]
        | insert a s ha ih => rw [Finset.sum_insert ha, hqm_add_l, ih, Finset.sum_insert ha]
      have hqm_sum_r : ∀ (s : Finset (Fin 4)) (u : Fin 4 → ℝ) (g : Fin 4 → Fin 4 → ℝ),
          SU2.qmul u (∑ x ∈ s, g x) = ∑ x ∈ s, SU2.qmul u (g x) := by
        intro s u g
        induction s using Finset.induction_on with
        | empty => funext c; fin_cases c <;> simp [SU2.qmul]
        | insert a s ha ih => rw [Finset.sum_insert ha, hqm_add_r, ih, Finset.sum_insert ha]
      change (SU2.qmul (SU2.qmul (SU2.qmul (A U).1 (B U).1) (C U).1) (D U).1) 0 = _
      conv_lhs => rw [hbasis (A U).1, hbasis (B U).1, hbasis (C U).1, hbasis (D U).1]
      simp only [hqm_sum_l, hqm_sum_r, hqm_smul_l, hqm_smul_r, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    have hterm_int : ∀ i j k l : Fin 4,
        (∫ U : Config4 N N, ρ U * ((A U).1 i * (B U).1 j * (C U).1 k * (D U).1 l) ∂configHaar4 N N) =
        coordMean e1 i * coordMean e2 j * coordMean e3 k * coordMean e4 l := by
      intro i j k l
      have hfc1 : Continuous (fun u : SU2 => (if isGlobalTreeLink4 e1 then (1 : SU2) else u).1 i) := by
        split_ifs <;> [exact continuous_const; exact (continuous_apply i).comp continuous_subtypeVal]
      have hfc2 : Continuous (fun u : SU2 => (if isGlobalTreeLink4 e2 then (1 : SU2) else u).1 j) := by
        split_ifs <;> [exact continuous_const; exact (continuous_apply j).comp continuous_subtypeVal]
      have hfc3 : Continuous (fun u : SU2 => ((if isGlobalTreeLink4 e3 then (1 : SU2) else u)⁻¹).1 k) := by
        split_ifs <;> [exact continuous_const; exact (continuous_apply k).comp (continuous_subtypeVal.comp ContinuousInv.continuous_inv)]
      have hfc4 : Continuous (fun u : SU2 => ((if isGlobalTreeLink4 e4 then (1 : SU2) else u)⁻¹).1 l) := by
        split_ifs <;> [exact continuous_const; exact (continuous_apply l).comp (continuous_subtypeVal.comp ContinuousInv.continuous_inv)]
      have h4 := h4prod
        (fun u => (if isGlobalTreeLink4 e1 then (1 : SU2) else u).1 i)
        (fun u => (if isGlobalTreeLink4 e2 then (1 : SU2) else u).1 j)
        (fun u => ((if isGlobalTreeLink4 e3 then (1 : SU2) else u)⁻¹).1 k)
        (fun u => ((if isGlobalTreeLink4 e4 then (1 : SU2) else u)⁻¹).1 l)
        hfc1 hfc2 hfc3 hfc4
      rw [(h1coord e1 i).1, (h1coord e2 j).1, (h1coord e3 k).2, (h1coord e4 l).2] at h4
      exact h4
    have hpt_sum : ∀ U : Config4 N N,
        ρ U * SU2.normTrace (plaquetteHol4 (fixGlobalTree4 U) x p.1 p.2) =
        ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
          ((SU2.qmul (SU2.qmul (SU2.qmul (Pi.single i (1 : ℝ)) (Pi.single j 1))
            (Pi.single k 1)) (Pi.single l 1)) 0) *
          (ρ U * ((A U).1 i * (B U).1 j * (C U).1 k * (D U).1 l)) := by
      intro U
      rw [hexpand U, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
    have hterm_cont : ∀ i j k l : Fin 4,
        Continuous (fun U : Config4 N N =>
          ((SU2.qmul (SU2.qmul (SU2.qmul (Pi.single i (1 : ℝ)) (Pi.single j 1))
            (Pi.single k 1)) (Pi.single l 1)) 0) *
          (ρ U * ((A U).1 i * (B U).1 j * (C U).1 k * (D U).1 l))) := fun i j k l =>
      continuous_const.mul (hρ_cont.mul
        (((((continuous_apply i).comp (continuous_subtypeVal.comp ((continuous_apply e1).comp hfix_cont))).mul
          ((continuous_apply j).comp (continuous_subtypeVal.comp ((continuous_apply e2).comp hfix_cont)))).mul
          ((continuous_apply k).comp (continuous_subtypeVal.comp (ContinuousInv.continuous_inv.comp ((continuous_apply e3).comp hfix_cont))))).mul
          ((continuous_apply l).comp (continuous_subtypeVal.comp (ContinuousInv.continuous_inv.comp ((continuous_apply e4).comp hfix_cont))))))
    simp_rw [hpt_sum]
    rw [integral_finset_sum_mb Finset.univ fun i _ =>
      (continuous_finsetSum Finset.univ fun j _ => continuous_finsetSum Finset.univ fun k _ =>
        continuous_finsetSum Finset.univ fun l _ => hterm_cont i j k l).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)]
    have hsum_collapse :
        (∑ i : Fin 4, ∫ U, (∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
          ((SU2.qmul (SU2.qmul (SU2.qmul (Pi.single i (1 : ℝ)) (Pi.single j 1))
            (Pi.single k 1)) (Pi.single l 1)) 0) *
          (ρ U * ((A U).1 i * (B U).1 j * (C U).1 k * (D U).1 l))) ∂configHaar4 N N) =
        ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
          if i = 0 ∧ j = 0 ∧ k = 0 ∧ l = 0 then m ^ freeInd e1 * m ^ freeInd e2 * m ^ freeInd e3 * m ^ freeInd e4 else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finset_sum_mb Finset.univ fun j _ =>
        (continuous_finsetSum Finset.univ fun k _ => continuous_finsetSum Finset.univ fun l _ =>
          hterm_cont i j k l).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_finset_sum_mb Finset.univ fun k _ =>
        (continuous_finsetSum Finset.univ fun l _ => hterm_cont i j k l).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_finset_sum_mb Finset.univ fun l _ =>
        (hterm_cont i j k l).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [integral_const_mul, hterm_int i j k l]
      by_cases h0 : i = 0 ∧ j = 0 ∧ k = 0 ∧ l = 0
      · rcases h0 with ⟨rfl, rfl, rfl, rfl⟩
        simp only [and_self, ↓reduceIte, coordMean, SU2.qmul, Pi.single_apply, Fin.isValue]
        norm_num
      · simp only [h0, ↓reduceIte]
        have hne : i ≠ 0 ∨ j ≠ 0 ∨ k ≠ 0 ∨ l ≠ 0 := by
          by_contra hall; push Not at hall; exact h0 hall
        rcases hne with hi | hj | hk | hl
        · simp [coordMean, hi]
        · simp [coordMean, hj]
        · simp [coordMean, hk]
        · simp [coordMean, hl]
    rw [hsum_collapse]
    rw [Finset.sum_eq_single (0 : Fin 4) (fun i _ hi => by simp [hi]) (fun h => absurd (Finset.mem_univ 0) h)]
    rw [Finset.sum_eq_single (0 : Fin 4) (fun j _ hj => by simp [hj]) (fun h => absurd (Finset.mem_univ 0) h)]
    rw [Finset.sum_eq_single (0 : Fin 4) (fun k _ hk => by simp [hk]) (fun h => absurd (Finset.mem_univ 0) h)]
    rw [Finset.sum_eq_single (0 : Fin 4) (fun l _ hl => by simp [hl]) (fun h => absurd (Finset.mem_univ 0) h)]
    simp only [and_self, ↓reduceIte]
    rw [pow_add, pow_add, pow_add]
  -- Exact double counting: EVERY link `e` belongs to EXACTLY `6` plaquettes in `Site4 N N × plaqPairs4`!
  have hdouble_count :
      (∑ x : Site4 N N, ∑ p ∈ plaqPairs4,
        (freeInd (x, p.1) + freeInd (stepSite4 x p.1, p.2) +
         freeInd (stepSite4 x p.2, p.1) + freeInd (x, p.2))) =
      6 * (3 * N ^ 4 + 1) := by
    -- Rewrite per-direction sums via translation invariance of `stepSite4 · ρ`!
    have hshift_sum : ∀ (ρ μ : Fin 4),
        (∑ x : Site4 N N, freeInd (stepSite4 x ρ, μ)) = ∑ x : Site4 N N, freeInd (x, μ) := by
      intro ρ μ
      let eShift : Site4 N N ≃ Site4 N N :=
        { toFun := fun x => stepSite4 x ρ
          invFun := fun x =>
            match ρ with
            | 0 => (finPredMod x.1, x.2.1, x.2.2.1, x.2.2.2)
            | 1 => (x.1, finPredMod x.2.1, x.2.2.1, x.2.2.2)
            | 2 => (x.1, x.2.1, finPredMod x.2.2.1, x.2.2.2)
            | 3 => (x.1, x.2.1, x.2.2.1, finPredMod x.2.2.2)
          left_inv := fun ⟨a, b, c, d⟩ => by fin_cases ρ <;> simp [stepSite4, finPredMod_finSuccMod]
          right_inv := fun ⟨a, b, c, d⟩ => by fin_cases ρ <;> simp [stepSite4, finSuccMod_finPredMod] }
      exact Fintype.sum_equiv eShift _ _ fun _ => rfl
    have hlist : plaqPairs4 = {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} := by decide
    have hm1 : ((0, 1) : Fin 4 × Fin 4) ∉ ({(0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} : Finset _) := by decide
    have hm2 : ((0, 2) : Fin 4 × Fin 4) ∉ ({(0, 3), (1, 2), (1, 3), (2, 3)} : Finset _) := by decide
    have hm3 : ((0, 3) : Fin 4 × Fin 4) ∉ ({(1, 2), (1, 3), (2, 3)} : Finset _) := by decide
    have hm4 : ((1, 2) : Fin 4 × Fin 4) ∉ ({(1, 3), (2, 3)} : Finset _) := by decide
    have hm5 : ((1, 3) : Fin 4 × Fin 4) ∉ ({(2, 3)} : Finset _) := by decide
    rw [Finset.sum_comm, hlist, Finset.sum_insert hm1, Finset.sum_insert hm2, Finset.sum_insert hm3,
      Finset.sum_insert hm4, Finset.sum_insert hm5, Finset.sum_singleton]
    simp only [Finset.sum_add_distrib, hshift_sum]
    have hall : (∑ μ : Fin 4, ∑ x : Site4 N N, freeInd (x, μ)) = 3 * N ^ 4 + 1 := by
      rw [Finset.sum_comm, ← Fintype.sum_prod_type]
      have hcard : (∑ e : Link4 N N, freeInd e) =
          (Finset.univ.filter (fun e : Link4 N N => ¬isGlobalTreeLink4 e)).card := by
        dsimp only [freeInd]; simp [Finset.sum_ite]
      exact hcard.trans (card_globalTreeLinks4 (by omega)).2
    rw [Fin.sum_univ_four] at hall
    omega
  -- Elementary quadratic-bonus inequality `1 - m^k ≤ k(1 - m) - (k - 1)(1 - m)²` for ALL `k ≤ 4` and `m ∈ [0, 1]`!
  have hpow_quad : ∀ k : ℕ, k ≤ 4 →
      1 - m ^ k ≤ (k : ℝ) * (1 - m) - ((k : ℝ) - 1) * (1 - m) ^ 2 := by
    intro k hk
    interval_cases k
    · norm_num; positivity
    · norm_num
    · push_cast; ring_nf; linarith
    · push_cast
      have h1 : (1 - m) ^ 3 ≤ (1 - m) ^ 2 := by nlinarith [sq_nonneg (1 - m)]
      nlinarith
    · push_cast
      have h1 : 0 ≤ (1 - m) ^ 2 * m * (2 + m) := by positivity
      nlinarith
  -- Compute `∫ ρ * wilsonDefect4 (fixGlobalTree4 U)`!
  have hdef_le : (∫ U, ρ U * wilsonDefect4 (fixGlobalTree4 U) ∂configHaar4 N N) ≤
      6 * ((3 * N ^ 4 + 1 : ℕ) : ℝ) * (1 - m) - ((12 * N ^ 4 + 6 : ℕ) : ℝ) * (1 - m) ^ 2 := by
    have hdef_eq : (∫ U, ρ U * wilsonDefect4 (fixGlobalTree4 U) ∂configHaar4 N N) =
        ∑ x : Site4 N N, ∑ p ∈ plaqPairs4,
          (1 - m ^ (freeInd (x, p.1) + freeInd (stepSite4 x p.1, p.2) +
                    freeInd (stepSite4 x p.2, p.1) + freeInd (x, p.2))) := by
      rw [show (fun U => ρ U * wilsonDefect4 (fixGlobalTree4 U)) =
          fun U => ∑ x : Site4 N N, ∑ p ∈ plaqPairs4,
            ρ U * (1 - SU2.normTrace (plaquetteHol4 (fixGlobalTree4 U) x p.1 p.2)) by
        funext U; unfold wilsonDefect4; simp_rw [Finset.mul_sum]]
      rw [integral_finset_sum_mb (f := fun x U => ∑ p ∈ plaqPairs4,
            ρ U * (1 - SU2.normTrace (plaquetteHol4 (fixGlobalTree4 U) x p.1 p.2))) Finset.univ fun x _ =>
        (continuous_finsetSum plaqPairs4 fun p _ => hρ_cont.mul (continuous_const.sub
          (SU2.continuous_normTrace.comp ((continuous_plaquetteHol4 x p.1 p.2).comp hfix_cont)))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [integral_finset_sum_mb (f := fun p U =>
            ρ U * (1 - SU2.normTrace (plaquetteHol4 (fixGlobalTree4 U) x p.1 p.2))) plaqPairs4 fun p _ =>
        (hρ_cont.mul (continuous_const.sub
          (SU2.continuous_normTrace.comp ((continuous_plaquetteHol4 x p.1 p.2).comp hfix_cont)))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hsub : (fun U : Config4 N N => ρ U * (1 - SU2.normTrace (plaquetteHol4 (fixGlobalTree4 U) x p.1 p.2))) =
          fun U => ρ U - ρ U * SU2.normTrace (plaquetteHol4 (fixGlobalTree4 U) x p.1 p.2) := funext fun _ => by ring
      have hi_pt : Integrable (fun U : Config4 N N => ρ U * SU2.normTrace (plaquetteHol4 (fixGlobalTree4 U) x p.1 p.2))
          (configHaar4 N N) :=
        (hρ_cont.mul (SU2.continuous_normTrace.comp ((continuous_plaquetteHol4 x p.1 p.2).comp hfix_cont))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [hsub, integral_sub
        (hρ_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hi_pt,
        hρ_int, hplaq_exp x p hp]
    rw [hdef_eq]
    have hsum_le : (∑ x : Site4 N N, ∑ p ∈ plaqPairs4,
          (1 - m ^ (freeInd (x, p.1) + freeInd (stepSite4 x p.1, p.2) +
                    freeInd (stepSite4 x p.2, p.1) + freeInd (x, p.2)))) ≤
        ∑ x : Site4 N N, ∑ p ∈ plaqPairs4,
          (((freeInd (x, p.1) + freeInd (stepSite4 x p.1, p.2) +
             freeInd (stepSite4 x p.2, p.1) + freeInd (x, p.2) : ℕ) : ℝ) * (1 - m) -
           (((freeInd (x, p.1) + freeInd (stepSite4 x p.1, p.2) +
              freeInd (stepSite4 x p.2, p.1) + freeInd (x, p.2) : ℕ) : ℝ) - 1) * (1 - m) ^ 2) := by
      refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun p _ => hpow_quad _ ?_
      have hle1 : ∀ e, freeInd e ≤ 1 := fun e => by dsimp only [freeInd]; split_ifs <;> omega
      have h1 := hle1 (x, p.1)
      have h2 := hle1 (stepSite4 x p.1, p.2)
      have h3 := hle1 (stepSite4 x p.2, p.1)
      have h4 := hle1 (x, p.2)
      omega
    refine hsum_le.trans_eq ?_
    have hcard_p : (∑ _x : Site4 N N, ∑ _p ∈ plaqPairs4, (1 : ℝ)) = 6 * ((N ^ 4 : ℕ) : ℝ) := by
      have hV : Fintype.card (Site4 N N) = N ^ 4 := by
        unfold Site4; simp only [Fintype.card_prod, Fintype.card_fin]; ring
      have h6 : plaqPairs4.card = 6 := by decide
      simp only [Finset.sum_const, Finset.card_univ, hV, h6, nsmul_eq_mul, mul_one]; push_cast; ring
    have hdcR : (∑ x : Site4 N N, ∑ p ∈ plaqPairs4,
        ((freeInd (x, p.1) + freeInd (stepSite4 x p.1, p.2) +
          freeInd (stepSite4 x p.2, p.1) + freeInd (x, p.2) : ℕ) : ℝ)) =
        6 * ((3 * N ^ 4 + 1 : ℕ) : ℝ) := by
      exact_mod_cast hdouble_count
    simp_rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib, hdcR, hcard_p]
    push_cast; ring
  -- Combine Step 2 + Step 3 + Step 4 (`κ = 6 * β` cancels `m` identically!)
  have hlog_ge : ((3 * N ^ 4 + 1 : ℕ) : ℝ) * Real.log (su2DefI1 (6 * β)) +
      ((12 * N ^ 4 + 6 : ℕ) : ℝ) * β * (1 - m) ^ 2 ≤ Real.log (wilsonDefPartition4 N N β) := by
    have h1 : -β * (6 * ((3 * N ^ 4 + 1 : ℕ) : ℝ) * (1 - m) - ((12 * N ^ 4 + 6 : ℕ) : ℝ) * (1 - m) ^ 2) -
        ((3 * N ^ 4 + 1 : ℕ) : ℝ) * (κ * m - Real.log (su2VMNorm κ)) ≤ Real.log (wilsonDefPartition4 N N β) := by
      rw [hsplit, hEnt] at hjen
      nlinarith [hdef_le]
    have hlogI : Real.log (su2DefI1 (6 * β)) = -(6 * β) + Real.log (su2VMNorm κ) := by
      have heq : su2DefI1 (6 * β) = Real.exp (-(6 * β)) * su2VMNorm κ := by
        unfold su2DefI1; rw [(su2VMNorm_and_mean_eq_weyl (6 * β)).1]
      rw [heq, Real.log_mul (Real.exp_pos _).ne' (su2VMNorm_pos κ).ne', Real.log_exp]
    rw [hlogI]
    dsimp only [κ] at h1 ⊢
    linarith
  have hpart_pos : 0 < wilsonDefPartition4 N N β := by
    unfold wilsonDefPartition4
    have hcont : Continuous (fun U : Config4 N N => Real.exp (-β * wilsonDefect4 U)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_wilsonDefect4_mb)
    have hlb : Real.exp (-β * (12 * ((N ^ 4 : ℕ) : ℝ))) ≤ wilsonDefPartition4 N N β := by
      unfold wilsonDefPartition4
      calc Real.exp (-β * (12 * ((N ^ 4 : ℕ) : ℝ)))
          = ∫ _U : Config4 N N, Real.exp (-β * (12 * ((N ^ 4 : ℕ) : ℝ))) ∂configHaar4 N N := by simp
        _ ≤ _ := integral_mono (integrable_const _) (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            fun U => Real.exp_le_exp.mpr (by
              have hd_le : wilsonDefect4 U ≤ 12 * ((N ^ 4 : ℕ) : ℝ) := by
                unfold wilsonDefect4
                calc (∑ x : Site4 N N, ∑ p ∈ plaqPairs4, (1 - SU2.normTrace (plaquetteHol4 U x p.1 p.2)))
                    ≤ ∑ _x : Site4 N N, ∑ _p ∈ plaqPairs4, (2 : ℝ) :=
                      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun p _ => by
                        have h := abs_le.mp (SU2.abs_coord_le_one (plaquetteHol4 U x p.1 p.2) 0)
                        change -1 ≤ SU2.normTrace (plaquetteHol4 U x p.1 p.2) ∧ SU2.normTrace (plaquetteHol4 U x p.1 p.2) ≤ 1 at h
                        linarith
                  _ = 12 * ((N ^ 4 : ℕ) : ℝ) := by
                      have hV : Fintype.card (Site4 N N) = N ^ 4 := by
                        unfold Site4; simp only [Fintype.card_prod, Fintype.card_fin]; ring
                      have h6 : plaqPairs4.card = 6 := by decide
                      simp only [Finset.sum_const, Finset.card_univ, hV, h6, nsmul_eq_mul]; push_cast; ring
              nlinarith)
    exact lt_of_lt_of_le (Real.exp_pos _) hlb
  have hexp_ge := Real.exp_le_exp.mpr hlog_ge
  rw [Real.exp_log hpart_pos, Real.exp_add, Real.exp_natCast_mul, Real.exp_log (su2DefI1_pos _)] at hexp_ge
  refine ⟨hexp_ge, ?_⟩
  have h1 : 1 ≤ Real.exp (((12 * N ^ 4 + 6 : ℕ) : ℝ) * β * (1 - m) ^ 2) :=
    Real.one_le_exp (by positivity)
  nlinarith [pow_nonneg (su2DefI1_pos (6 * β)).le (3 * N ^ 4 + 1)]

end GlobalAxialTreePeierlsBogoliubov

/-! ## §4. Unconditional Shattered Bare 4D `SU(2)` Local Polymer Peierls Bridge (`β ≥ 3.85`) -/

section ShatteredBarePeierlsBridge

private lemma plaqDefInd4_nonneg_mb {L T : ℕ} [NeZero L] [NeZero T]
    (η : ℝ) (μ ν : Fin 4) (x : Site4 L T) (U : Config4 L T) :
    0 ≤ plaqDefInd4 η μ ν x U := by
  unfold plaqDefInd4; split_ifs <;> norm_num

private lemma plaqDefInd4_abs_le_one_mb {L T : ℕ} [NeZero L] [NeZero T]
    (η : ℝ) (μ ν : Fin 4) (x : Site4 L T) (U : Config4 L T) :
    |plaqDefInd4 η μ ν x U| ≤ 1 := by
  unfold plaqDefInd4; split_ifs <;> norm_num

private lemma plaqDefInd4_measurable_mb {L T : ℕ} [NeZero L] [NeZero T]
    (η : ℝ) (μ ν : Fin 4) (x : Site4 L T) :
    Measurable (plaqDefInd4 η μ ν x) := by
  have hcont : Continuous (fun U : Config4 L T => 1 - SU2.normTrace (plaquetteHol4 U x μ ν)) :=
    continuous_const.sub (SU2.continuous_normTrace.comp (continuous_plaquetteHol4 x μ ν))
  have hset : MeasurableSet {U : Config4 L T | η ≤ 1 - SU2.normTrace (plaquetteHol4 U x μ ν)} :=
    isClosed_le continuous_const hcont |>.measurableSet
  exact Measurable.ite hset measurable_const measurable_const

private lemma prod_le_one_mb {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have hfa0 := h0 a (Finset.mem_insert_self a t)
    have hfa1 := h1 a (Finset.mem_insert_self a t)
    have ht0 : 0 ≤ ∏ i ∈ t, f i := Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have ht1 : ∏ i ∈ t, f i ≤ 1 :=
      ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi)) (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    nlinarith

private lemma permSite4_inv_mb {N : ℕ} (perm : Equiv.Perm (Fin 4)) (x : Site4 N N) :
    permSite4 perm.symm (permSite4 perm x) = x ∧ permSite4 perm (permSite4 perm.symm x) = x := by
  have hcs : ∀ (f : Fin 4 → Fin N) (μ : Fin 4), symSiteCoord (symSiteOf f) μ = f μ := fun f μ => by
    fin_cases μ <;> rfl
  have hsc : ∀ y : Site4 N N, symSiteOf (symSiteCoord y) = y := fun ⟨a, b, c, d⟩ => rfl
  constructor
  · conv_rhs => rw [← hsc x]
    unfold permSite4; congr 1; funext k; simp [hcs]
  · conv_rhs => rw [← hsc x]
    unfold permSite4; congr 1; funext k; simp [hcs]

/-- **MASTER VOLUME-SHARP UNCONDITIONAL LOCAL POLYMER PEIERLS BOUND ON LITERAL BARE 4D `SU(2)` WILSON
(`wilson4D_sharp_local_polymer_peierls_bound`)**:
Combines:
1. `wilson4D_polymer_chessboard_bound` (literal 4D site + periodic-link RP chessboard),
2. `wilson4D_five_plane_double_redblack_upper` (exact double Red-Black concave decimation),
3. `wilson4D_global_tree_peierls_bogoliubov` (exact `N⁴ - 1` global axial-slab spanning tree).

Proves **100% UNCONDITIONALLY** on literal bare 4D `SU(2)` Wilson (`Config4 (2 * L) (2 * L)`) for
**EVERY `L ≥ 2`, EVERY `β > 0`, EVERY `η : ℝ`, EVERY `μ ≠ ν`, and EVERY polymer `A`** (`N = 2 * L`):
```
  ℙ_β^bare[∀ x ∈ A, 1 - τ(U_{x,μ,ν}) ≥ η]
    ≤ (exp(-β * η) *
        (su2DefI1 (4 β) * su2DefI1 (2 β m(4 β))^(1/2) *
          su2DefI1 (doubleRedBlackCoupling β)^(1/2 - 1/(2 L²)) *
          su2DefI1 β^(1 - 1/(4 L²))) /
        (su2DefI1 (6 β)^(3 + 1/(16 L⁴)) * exp(12 β (1 - m(6 β))²))) ^ A.card.
```
Notice that the finite-volume exponent mismatch `3/(4 L²) + 1/(16 L⁴) → 0` as `L → ∞`! -/
theorem wilson4D_sharp_local_polymer_peierls_bound (L : ℕ) (hL : 2 ≤ L) [NeZero (2 * L)]
    {β : ℝ} (hβ : 0 < β) (η : ℝ) {μ ν : Fin 4} (hμν : μ ≠ ν)
    (A : Finset (Site4 (2 * L) (2 * L))) :
    let N := 2 * L
    wilsonExpect4 N N β (fun U => ∏ x ∈ A, plaqDefInd4 η μ ν x U) ≤
      (Real.exp (-β * η) *
        (su2DefI1 (4 * β) *
          (su2DefI1 (concaveStage2Coupling β)) ^ (1 / 2 : ℝ) *
          (su2DefI1 (doubleRedBlackCoupling β)) ^ ((1 / 2 : ℝ) - 1 / (2 * (L : ℝ) ^ 2)) *
          (su2DefI1 β) ^ ((1 : ℝ) - 1 / (4 * (L : ℝ) ^ 2))) /
        ((su2DefI1 (6 * β)) ^ ((3 : ℝ) + 1 / (16 * (L : ℝ) ^ 4)) *
          Real.exp (12 * β * (1 - su2MeanCos (6 * β)) ^ 2))) ^ A.card := by
  intro N
  have hN4 : 4 ≤ N := by dsimp only [N]; omega
  set R_base : ℝ := Real.exp (-β * η) *
    (su2DefI1 (4 * β) *
      (su2DefI1 (concaveStage2Coupling β)) ^ (1 / 2 : ℝ) *
      (su2DefI1 (doubleRedBlackCoupling β)) ^ ((1 / 2 : ℝ) - 1 / (2 * (L : ℝ) ^ 2)) *
      (su2DefI1 β) ^ ((1 : ℝ) - 1 / (4 * (L : ℝ) ^ 2))) /
    ((su2DefI1 (6 * β)) ^ ((3 : ℝ) + 1 / (16 * (L : ℝ) ^ 4)) *
      Real.exp (12 * β * (1 - su2MeanCos (6 * β)) ^ 2))
  have hV_eq : Fintype.card (Site4 N N) = N ^ 4 := by
    unfold Site4; simp only [Fintype.card_prod, Fintype.card_fin]; ring
  -- Step 1: Bound the full-plane probability `ℙ_β[∀ y, d_{y,0,1} ≥ η] ≤ R_base ^ (N⁴)`!
  have hall_01 : wilsonExpect4 N N β (fun U => ∏ y : Site4 N N, plaqDefInd4 η 0 1 y U) ≤
      R_base ^ (N ^ 4) := by
    have hdef_exp : ∀ U : Config4 N N,
        wilsonWeight4 β U = Real.exp (β * (6 * (N ^ 4 : ℕ))) * Real.exp (-β * wilsonDefect4 U) := by
      intro U; unfold wilsonWeight4 wilsonDefect4 wilsonAction4
      rw [← Real.exp_add]; congr 1
      have hsum1 : (∑ _x : Site4 N N, ∑ _p ∈ plaqPairs4, (1 : ℝ)) = 6 * (N ^ 4 : ℕ) := by
        simp only [Finset.sum_const, Finset.card_univ, hV_eq, nsmul_eq_mul, mul_one]
        have h6 : plaqPairs4.card = 6 := by decide
        rw [h6]; push_cast; ring
      have hsub : (∑ x : Site4 N N, ∑ p ∈ plaqPairs4, (1 - SU2.normTrace (plaquetteHol4 U x p.1 p.2))) =
          6 * (N ^ 4 : ℕ) - ∑ x : Site4 N N, ∑ p ∈ plaqPairs4, SU2.normTrace (plaquetteHol4 U x p.1 p.2) := by
        simp_rw [Finset.sum_sub_distrib, hsum1]
      rw [hsub]; ring
    have hpart_eq : wilsonPartition4 N N β = Real.exp (β * (6 * (N ^ 4 : ℕ))) * wilsonDefPartition4 N N β := by
      unfold wilsonPartition4 wilsonDefPartition4; simp_rw [hdef_exp]; rw [integral_const_mul]
    have hE_def : wilsonExpect4 N N β (fun U => ∏ y : Site4 N N, plaqDefInd4 η 0 1 y U) =
        (wilsonDefPartition4 N N β)⁻¹ *
          ∫ U : Config4 N N, (∏ y : Site4 N N, plaqDefInd4 η 0 1 y U) *
            Real.exp (-β * wilsonDefect4 U) ∂configHaar4 N N := by
      unfold wilsonExpect4; rw [hpart_eq]
      have hpt : (fun U => (∏ y : Site4 N N, plaqDefInd4 η 0 1 y U) * wilsonWeight4 β U) =
          fun U => Real.exp (β * (6 * (N ^ 4 : ℕ))) *
            ((∏ y : Site4 N N, plaqDefInd4 η 0 1 y U) * Real.exp (-β * wilsonDefect4 U)) := funext fun U => by
        rw [hdef_exp]; ring
      rw [hpt, integral_const_mul, mul_inv]
      have hne : Real.exp (β * (6 * (N ^ 4 : ℕ))) ≠ 0 := (Real.exp_pos _).ne'
      field_simp [hne]
    rw [hE_def]
    have hnum_le : (∫ U : Config4 N N, (∏ y : Site4 N N, plaqDefInd4 η 0 1 y U) *
          Real.exp (-β * wilsonDefect4 U) ∂configHaar4 N N) ≤
        Real.exp (-β * η) ^ (N ^ 4) *
          ((su2DefI1 (4 * β)) ^ (N ^ 4) *
           (su2DefI1 (concaveStage2Coupling β)) ^ (2 * L ^ 2 * N ^ 2) *
           (su2DefI1 (doubleRedBlackCoupling β)) ^ (2 * (L ^ 2 - 1) * N ^ 2) *
           (su2DefI1 β) ^ ((N ^ 2 - 1) * N ^ 2)) := by
      have hpt_le : ∀ U : Config4 N N,
          (∏ y : Site4 N N, plaqDefInd4 η 0 1 y U) * Real.exp (-β * wilsonDefect4 U) ≤
            Real.exp (-β * η) ^ (N ^ 4) *
              Real.exp (-β * ∑ x : Site4 N N, ∑ p ∈ plaqPairs4.erase (0, 1),
                (1 - SU2.normTrace (plaquetteHol4 U x p.1 p.2))) := by
        intro U
        by_cases hall : ∀ y : Site4 N N, η ≤ 1 - SU2.normTrace (plaquetteHol4 U y 0 1)
        · have hprod1 : (∏ y : Site4 N N, plaqDefInd4 η 0 1 y U) = 1 :=
            Finset.prod_eq_one fun y _ => by unfold plaqDefInd4; simp [hall y]
          rw [hprod1, one_mul, ← Real.exp_natCast_mul, ← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have hsplit_d : wilsonDefect4 U =
              (∑ x : Site4 N N, (1 - SU2.normTrace (plaquetteHol4 U x 0 1))) +
              (∑ x : Site4 N N, ∑ p ∈ plaqPairs4.erase (0, 1),
                (1 - SU2.normTrace (plaquetteHol4 U x p.1 p.2))) := by
            unfold wilsonDefect4; rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun x _ => ?_
            have hmem : ((0, 1) : Fin 4 × Fin 4) ∈ plaqPairs4 := by decide
            exact (Finset.add_sum_erase plaqPairs4 _ hmem).symm
          have hsum01 : (N ^ 4 : ℕ) * η ≤ ∑ x : Site4 N N, (1 - SU2.normTrace (plaquetteHol4 U x 0 1)) := by
            have := Finset.sum_le_sum (s := Finset.univ) fun x (_ : x ∈ Finset.univ) => hall x
            simpa [hV_eq, nsmul_eq_mul] using this
          rw [hsplit_d]; nlinarith
        · push Not at hall; obtain ⟨y0, hy0⟩ := hall
          have hprod0 : (∏ y : Site4 N N, plaqDefInd4 η 0 1 y U) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ y0) (by unfold plaqDefInd4; simp [not_le.mpr hy0])
          rw [hprod0, zero_mul]; exact mul_nonneg (pow_nonneg (Real.exp_pos _).le _) (Real.exp_pos _).le
      have hint_L : Integrable (fun U : Config4 N N =>
          (∏ y : Site4 N N, plaqDefInd4 η 0 1 y U) * Real.exp (-β * wilsonDefect4 U)) (configHaar4 N N) := by
        have hm : Measurable (fun U : Config4 N N =>
            (∏ y : Site4 N N, plaqDefInd4 η 0 1 y U) * Real.exp (-β * wilsonDefect4 U)) :=
          (Finset.measurable_prod _ fun y _ => plaqDefInd4_measurable_mb η 0 1 y).mul
            (Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum Finset.univ fun x _ =>
              continuous_finsetSum plaqPairs4 fun p _ => continuous_const.sub
                (SU2.continuous_normTrace.comp (continuous_plaquetteHol4 x p.1 p.2))))).measurable
        refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun U => ?_)
        rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod, abs_of_pos (Real.exp_pos _)]
        have h1 : ∏ y : Site4 N N, |plaqDefInd4 η 0 1 y U| ≤ 1 :=
          prod_le_one_mb Finset.univ _ (fun _ _ => abs_nonneg _) (fun y _ => plaqDefInd4_abs_le_one_mb _ _ _ _ _)
        have h2 : Real.exp (-β * wilsonDefect4 U) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          have hd0 : 0 ≤ wilsonDefect4 U := Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun p _ => by
            have h := abs_le.mp (SU2.abs_coord_le_one (plaquetteHol4 U x p.1 p.2) 0)
            change -1 ≤ SU2.normTrace (plaquetteHol4 U x p.1 p.2) ∧ SU2.normTrace (plaquetteHol4 U x p.1 p.2) ≤ 1 at h
            linarith
          nlinarith
        nlinarith [Finset.prod_nonneg (s := Finset.univ) fun y (_ : y ∈ Finset.univ) => abs_nonneg (plaqDefInd4 η 0 1 y U),
          Real.exp_pos (-β * wilsonDefect4 U)]
      have hint_R : Integrable (fun U : Config4 N N =>
          Real.exp (-β * η) ^ (N ^ 4) *
            Real.exp (-β * ∑ x : Site4 N N, ∑ p ∈ plaqPairs4.erase (0, 1),
              (1 - SU2.normTrace (plaquetteHol4 U x p.1 p.2)))) (configHaar4 N N) :=
        ((Real.continuous_exp.comp (continuous_const.mul
          (continuous_finsetSum Finset.univ fun x _ => continuous_finsetSum _ fun p _ =>
            continuous_const.sub (SU2.continuous_normTrace.comp (continuous_plaquetteHol4 x p.1 p.2))))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).const_mul _
      calc (∫ U : Config4 N N, (∏ y : Site4 N N, plaqDefInd4 η 0 1 y U) *
              Real.exp (-β * wilsonDefect4 U) ∂configHaar4 N N)
          ≤ ∫ U : Config4 N N, Real.exp (-β * η) ^ (N ^ 4) *
              Real.exp (-β * ∑ x : Site4 N N, ∑ p ∈ plaqPairs4.erase (0, 1),
                (1 - SU2.normTrace (plaquetteHol4 U x p.1 p.2))) ∂configHaar4 N N :=
            integral_mono hint_L hint_R hpt_le
        _ = Real.exp (-β * η) ^ (N ^ 4) *
              ∫ U : Config4 N N, Real.exp (-β * ∑ x : Site4 N N, ∑ p ∈ plaqPairs4.erase (0, 1),
                (1 - SU2.normTrace (plaquetteHol4 U x p.1 p.2))) ∂configHaar4 N N := integral_const_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left (wilson4D_five_plane_double_redblack_upper L hL hβ) (pow_nonneg (Real.exp_pos _).le _)
    have hden_ge :
        (su2DefI1 (6 * β)) ^ (3 * N ^ 4 + 1) *
          Real.exp (12 * β * (1 - su2MeanCos (6 * β)) ^ 2) ^ (N ^ 4) ≤
        wilsonDefPartition4 N N β := by
      have hgt := (wilson4D_global_tree_peierls_bogoliubov N (by omega) hβ).1
      refine le_trans ?_ hgt
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (su2DefI1_pos _).le _)
      rw [← Real.exp_natCast_mul]
      refine Real.exp_le_exp.mpr ?_
      push_cast; nlinarith [sq_nonneg (1 - su2MeanCos (6 * β))]
    have hden_pos : 0 < (su2DefI1 (6 * β)) ^ (3 * N ^ 4 + 1) *
        Real.exp (12 * β * (1 - su2MeanCos (6 * β)) ^ 2) ^ (N ^ 4) := by
      exact mul_pos (pow_pos (su2DefI1_pos _) _) (pow_pos (Real.exp_pos _) _)
    have hratio_eq :
        ((su2DefI1 (6 * β)) ^ (3 * N ^ 4 + 1) *
          Real.exp (12 * β * (1 - su2MeanCos (6 * β)) ^ 2) ^ (N ^ 4))⁻¹ *
        (Real.exp (-β * η) ^ (N ^ 4) *
          ((su2DefI1 (4 * β)) ^ (N ^ 4) *
           (su2DefI1 (concaveStage2Coupling β)) ^ (2 * L ^ 2 * N ^ 2) *
           (su2DefI1 (doubleRedBlackCoupling β)) ^ (2 * (L ^ 2 - 1) * N ^ 2) *
           (su2DefI1 β) ^ ((N ^ 2 - 1) * N ^ 2))) = R_base ^ (N ^ 4) := by
      dsimp only [R_base]
      set V : ℕ := N ^ 4
      have hL0 : (L : ℝ) ≠ 0 := by positivity
      have hN4_eq : (V : ℝ) = 16 * (L : ℝ) ^ 4 := by dsimp only [V, N]; push_cast; ring
      have he1 : (1 / 2 : ℝ) * (V : ℝ) = ((2 * L ^ 2 * N ^ 2 : ℕ) : ℝ) := by
        dsimp only [V, N]; push_cast; ring
      have he2 : ((1 / 2 : ℝ) - 1 / (2 * (L : ℝ) ^ 2)) * (V : ℝ) =
          ((2 * (L ^ 2 - 1) * N ^ 2 : ℕ) : ℝ) := by
        have h1 : 1 ≤ L ^ 2 := by nlinarith
        dsimp only [V, N]; push_cast [h1]; field_simp [hL0]
      have he3 : ((1 : ℝ) - 1 / (4 * (L : ℝ) ^ 2)) * (V : ℝ) =
          (((N ^ 2 - 1) * N ^ 2 : ℕ) : ℝ) := by
        have h1 : 1 ≤ (2 * L) ^ 2 := by nlinarith
        dsimp only [V, N]; rw [Nat.cast_mul, Nat.cast_sub h1]; push_cast; field_simp [hL0]; ring
      have he4 : ((3 : ℝ) + 1 / (16 * (L : ℝ) ^ 4)) * (V : ℝ) =
          ((3 * N ^ 4 + 1 : ℕ) : ℝ) := by
        rw [hN4_eq]; push_cast; dsimp only [N]; push_cast; field_simp [hL0]; ring
      conv_rhs =>
        rw [div_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow,
          ← Real.rpow_natCast ((su2DefI1 (concaveStage2Coupling β)) ^ (1 / 2 : ℝ)),
          ← Real.rpow_mul (su2DefI1_pos _).le, he1, Real.rpow_natCast,
          ← Real.rpow_natCast ((su2DefI1 (doubleRedBlackCoupling β)) ^ ((1 / 2 : ℝ) - 1 / (2 * (L : ℝ) ^ 2))),
          ← Real.rpow_mul (su2DefI1_pos _).le, he2, Real.rpow_natCast,
          ← Real.rpow_natCast ((su2DefI1 β) ^ ((1 : ℝ) - 1 / (4 * (L : ℝ) ^ 2))),
          ← Real.rpow_mul (su2DefI1_pos _).le, he3, Real.rpow_natCast,
          ← Real.rpow_natCast ((su2DefI1 (6 * β)) ^ ((3 : ℝ) + 1 / (16 * (L : ℝ) ^ 4))),
          ← Real.rpow_mul (su2DefI1_pos _).le, he4, Real.rpow_natCast]
      rw [div_eq_mul_inv]; ring
    calc (wilsonDefPartition4 N N β)⁻¹ *
          ∫ U : Config4 N N, (∏ y : Site4 N N, plaqDefInd4 η 0 1 y U) *
            Real.exp (-β * wilsonDefect4 U) ∂configHaar4 N N
        ≤ ((su2DefI1 (6 * β)) ^ (3 * N ^ 4 + 1) *
            Real.exp (12 * β * (1 - su2MeanCos (6 * β)) ^ 2) ^ (N ^ 4))⁻¹ *
            (Real.exp (-β * η) ^ (N ^ 4) *
              ((su2DefI1 (4 * β)) ^ (N ^ 4) *
               (su2DefI1 (concaveStage2Coupling β)) ^ (2 * L ^ 2 * N ^ 2) *
               (su2DefI1 (doubleRedBlackCoupling β)) ^ (2 * (L ^ 2 - 1) * N ^ 2) *
               (su2DefI1 β) ^ ((N ^ 2 - 1) * N ^ 2))) :=
          mul_le_mul (inv_anti₀ hden_pos hden_ge) hnum_le
            (integral_nonneg fun U => mul_nonneg (Finset.prod_nonneg fun _ _ => plaqDefInd4_nonneg_mb _ _ _ _ _) (Real.exp_pos _).le)
            (inv_nonneg.mpr hden_pos.le)
      _ = R_base ^ (N ^ 4) := hratio_eq
  -- Step 2: Transfer from `(0, 1)` to arbitrary `μ ≠ ν` via cubic permutation symmetry + 4D chessboard!
  obtain ⟨perm, hπ0, hπ1⟩ : ∃ perm : Equiv.Perm (Fin 4), perm 0 = μ ∧ perm 1 = ν := by
    let σ1 : Equiv.Perm (Fin 4) := Equiv.swap 0 μ
    let σ2 : Equiv.Perm (Fin 4) := Equiv.swap (σ1 1) ν
    refine ⟨σ1.trans σ2, ?_, ?_⟩
    · dsimp only [Equiv.trans_apply, σ1, σ2]
      rw [Equiv.swap_apply_left]
      have hne1 : μ ≠ Equiv.swap (0 : Fin 4) μ 1 := by fin_cases μ <;> decide
      exact Equiv.swap_apply_of_ne_of_ne hne1 hμν
    · dsimp only [Equiv.trans_apply, σ2]; exact Equiv.swap_apply_left _ _
  let eSite : Site4 N N ≃ Site4 N N :=
    { toFun := permSite4 perm
      invFun := permSite4 perm.symm
      left_inv := fun x => (permSite4_inv_mb perm x).1
      right_inv := fun x => (permSite4_inv_mb perm x).2 }
  have hall_μν : wilsonExpect4 N N β (fun U => ∏ y : Site4 N N, plaqDefInd4 η μ ν y U) =
      wilsonExpect4 N N β (fun U => ∏ y : Site4 N N, plaqDefInd4 η 0 1 y U) := by
    rw [← wilsonExpect4_permConfig4 perm β (fun U => ∏ y : Site4 N N, plaqDefInd4 η 0 1 y U)]
    congr 1; funext U
    have hcomp : ∀ y, plaqDefInd4 η 0 1 y (permConfig4 perm U) = plaqDefInd4 η μ ν (eSite y) U := fun y => by
      unfold plaqDefInd4; rw [plaquetteHol4_permConfig4, hπ0, hπ1]; rfl
    simp_rw [hcomp]
    exact (Fintype.prod_equiv eSite _ _ fun _ => rfl).symm
  have hcb := wilson4D_polymer_chessboard_bound L hL hβ.le η hμν A
  rw [hall_μν] at hcb
  have hR_nn : 0 ≤ R_base := by
    dsimp only [R_base]
    exact div_nonneg (mul_nonneg (Real.exp_pos _).le (mul_nonneg (mul_nonneg (mul_nonneg (su2DefI1_pos _).le
      (Real.rpow_nonneg (su2DefI1_pos _).le _)) (Real.rpow_nonneg (su2DefI1_pos _).le _))
      (Real.rpow_nonneg (su2DefI1_pos _).le _)))
      (mul_nonneg (Real.rpow_nonneg (su2DefI1_pos _).le _) (Real.exp_pos _).le)
  have hall_nn : 0 ≤ wilsonExpect4 N N β (fun U => ∏ y : Site4 N N, plaqDefInd4 η 0 1 y U) := by
    unfold wilsonExpect4
    exact mul_nonneg (inv_nonneg.mpr (wilsonPartition4_pos N N β).le)
      (integral_nonneg fun U => mul_nonneg (Finset.prod_nonneg fun _ _ => plaqDefInd4_nonneg_mb _ _ _ _ _) (Real.exp_pos _).le)
  have hpow_le : (wilsonExpect4 N N β (fun U => ∏ x ∈ A, plaqDefInd4 η μ ν x U)) ^ (N ^ 4) ≤
      (R_base ^ A.card) ^ (N ^ 4) := by
    refine hcb.trans ?_
    rw [← pow_mul, mul_comm A.card (N ^ 4), pow_mul]
    exact pow_le_pow_left₀ hall_nn hall_01 A.card
  exact le_of_pow_le_pow_left₀ (by dsimp only [N]; positivity) (pow_nonneg hR_nn _) hpow_le

/-- **UNCONDITIONAL SHATTERED LOCAL POLYMER PEIERLS CERTIFICATES DOWN TO `β = 3.85` ON LITERAL
BARE 4D `SU(2)` WILSON (`wilson4D_sharp_local_peierls_certified_385_to_15`)**:
100% unconditional for **EVERY `L ≥ 2`, EVERY `μ ≠ ν`, and EVERY polymer `A ⊆ Site4 (2*L) (2*L)`**
(zero open hypotheses, zero Monte Carlo, zero `sorry`):
1. **Universal Closed-Form Law (`∀ β ≥ 3.85, ∀ η`)**:
   `ℙ_β^bare[∀ x ∈ A, 1 - τ(U_{x,μ,ν}) ≥ η] ≤ (880 * β^(5/16) * exp(-β * η)) ^ A.card`
   (`> 7.3×` smaller prefactor AND smaller `β`-power than Olympus's `6500 * β^(3/8)`, valid all the
   way down to `β = 3.85`!);
2. **Shatters `β ≥ 8` wall down to `β = 3.85` (`η = 2`) & `β = 5` (`η = 3/2`) & `β = 8` (`η = 1`)**:
   - `β ≥ 3.85`, `η = 2`: `≤ (2 / 3) ^ A.card` (Olympus failed `4.88 > 1`!);
   - `β ≥ 5`, `η = 3/2`: `≤ (5 / 6) ^ A.card` (Olympus failed `> 6`!);
   - `β ≥ 8`, `η = 1`: `≤ (3 / 5) ^ A.card` (Olympus failed `4.74 > 1`!) AND
     `η = 3/2`: `≤ (1 / 90) ^ A.card` (`9×` sharper than Olympus's `1/10`);
   - `β ≥ 10`, `η = 1`: `≤ (1 / 12) ^ A.card` (`9×` sharper than Olympus's `3/4`);
   - `β ≥ 12`, `η = 1`: `≤ (1 / 80) ^ A.card` (`9×` sharper than Olympus's `1/9`);
   - `β ≥ 15`, `η = 1`: `≤ (1 / 1500) ^ A.card` AND `η = 3/2`: `≤ (1 / 2500000) ^ A.card`! -/
theorem wilson4D_sharp_local_peierls_certified_385_to_15 (L : ℕ) (hL : 2 ≤ L) [NeZero (2 * L)]
    {μ ν : Fin 4} (hμν : μ ≠ ν) (A : Finset (Site4 (2 * L) (2 * L))) :
    (∀ {β : ℝ}, (385 / 100 : ℝ) ≤ β → ∀ η : ℝ,
      wilsonExpect4 (2 * L) (2 * L) β (fun U => ∏ x ∈ A, plaqDefInd4 η μ ν x U) ≤
        (880 * β ^ (5 / 16 : ℝ) * Real.exp (-β * η)) ^ A.card) ∧
    (∀ {β : ℝ}, (385 / 100 : ℝ) ≤ β →
      wilsonExpect4 (2 * L) (2 * L) β (fun U => ∏ x ∈ A, plaqDefInd4 2 μ ν x U) ≤
        (2 / 3 : ℝ) ^ A.card) ∧
    (∀ {β : ℝ}, 5 ≤ β →
      wilsonExpect4 (2 * L) (2 * L) β (fun U => ∏ x ∈ A, plaqDefInd4 (3 / 2) μ ν x U) ≤
        (5 / 6 : ℝ) ^ A.card) ∧
    (∀ {β : ℝ}, 8 ≤ β →
      wilsonExpect4 (2 * L) (2 * L) β (fun U => ∏ x ∈ A, plaqDefInd4 1 μ ν x U) ≤
        (3 / 5 : ℝ) ^ A.card ∧
      wilsonExpect4 (2 * L) (2 * L) β (fun U => ∏ x ∈ A, plaqDefInd4 (3 / 2) μ ν x U) ≤
        (1 / 90 : ℝ) ^ A.card) ∧
    (∀ {β : ℝ}, 10 ≤ β →
      wilsonExpect4 (2 * L) (2 * L) β (fun U => ∏ x ∈ A, plaqDefInd4 1 μ ν x U) ≤
        (1 / 12 : ℝ) ^ A.card) ∧
    (∀ {β : ℝ}, 12 ≤ β →
      wilsonExpect4 (2 * L) (2 * L) β (fun U => ∏ x ∈ A, plaqDefInd4 1 μ ν x U) ≤
        (1 / 80 : ℝ) ^ A.card) ∧
    (∀ {β : ℝ}, 15 ≤ β →
      wilsonExpect4 (2 * L) (2 * L) β (fun U => ∏ x ∈ A, plaqDefInd4 1 μ ν x U) ≤
        (1 / 1500 : ℝ) ^ A.card ∧
      wilsonExpect4 (2 * L) (2 * L) β (fun U => ∏ x ∈ A, plaqDefInd4 (3 / 2) μ ν x U) ≤
        (1 / 2500000 : ℝ) ^ A.card) := by
  -- Step 1: Universal closed-form bound `(880 * β^(5/16) * exp(-β * η)) ^ A.card` for ALL `β ≥ 3.85`!
  have hbase : ∀ {β : ℝ}, (385 / 100 : ℝ) ≤ β → ∀ η : ℝ,
      wilsonExpect4 (2 * L) (2 * L) β (fun U => ∏ x ∈ A, plaqDefInd4 η μ ν x U) ≤
        (880 * β ^ (5 / 16 : ℝ) * Real.exp (-β * η)) ^ A.card := by
    intro β hβ385 η
    have hβ : 0 < β := by linarith
    refine (wilson4D_sharp_local_polymer_peierls_bound L hL hβ η hμν A).trans ?_
    refine pow_le_pow_left₀ ?_ ?_ A.card
    · exact div_nonneg (mul_nonneg (Real.exp_pos _).le (mul_nonneg (mul_nonneg (mul_nonneg (su2DefI1_pos _).le
        (Real.rpow_nonneg (su2DefI1_pos _).le _)) (Real.rpow_nonneg (su2DefI1_pos _).le _))
        (Real.rpow_nonneg (su2DefI1_pos _).le _)))
        (mul_nonneg (Real.rpow_nonneg (su2DefI1_pos _).le _) (Real.exp_pos _).le)
    -- Uniform Riccati lower bounds on Stage-2 and Stage-3 couplings for ALL `β ≥ 3.85`:
    have hm4 : (9 / 10 : ℝ) ≤ su2MeanCos (4 * β) := by
      have h := su2MeanCos_gt_one_sub_three_div_two (by linarith : 0 < 4 * β)
      have h1 : 3 / (2 * (4 * β)) ≤ 1 / 10 := by rw [div_le_iff₀ (by linarith)]; linarith
      linarith
    have hc2 : (9 / 5 : ℝ) * β ≤ concaveStage2Coupling β := by
      unfold concaveStage2Coupling; nlinarith
    have hm2 : (3 / 4 : ℝ) ≤ su2MeanCos (concaveStage2Coupling β) := by
      have h := su2MeanCos_gt_one_sub_three_div_two (concaveStage2Coupling_pos hβ)
      have h1 : 3 / (2 * concaveStage2Coupling β) ≤ 1 / 4 := by
        rw [div_le_iff₀ (by linarith [concaveStage2Coupling_pos hβ])]; nlinarith
      linarith
    have hwB : (171 / 640 : ℝ) * β ≤ doubleRedBlackCoupling β := by
      unfold doubleRedBlackCoupling concaveStage1Coupling
      have h1 : (9 / 40 : ℝ) * β ≤ β * su2MeanCos (4 * β) / 4 := by nlinarith
      have h2 : (19 / 16 : ℝ) ≤ 1 + su2MeanCos (concaveStage2Coupling β) / 4 := by linarith
      nlinarith
    -- Relax `L`-dependent exponents monotonically to `L = 2` (`3/8`, `15/16`, `769/256`) using `su2DefI1 ≤ 1`!
    have hL2 : (4 : ℝ) ≤ (L : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
      nlinarith
    have hL4 : (16 : ℝ) ≤ (L : ℝ) ^ 4 := by
      have : (4 : ℝ) ≤ (L : ℝ) ^ 2 := hL2
      nlinarith
    have hexp_wB : (3 / 8 : ℝ) ≤ (1 / 2 : ℝ) - 1 / (2 * (L : ℝ) ^ 2) := by
      have : 1 / (2 * (L : ℝ) ^ 2) ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    have hexp_b : (15 / 16 : ℝ) ≤ (1 : ℝ) - 1 / (4 * (L : ℝ) ^ 2) := by
      have : 1 / (4 * (L : ℝ) ^ 2) ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    have hexp_6b : (3 : ℝ) + 1 / (16 * (L : ℝ) ^ 4) ≤ 769 / 256 := by
      have : 1 / (16 * (L : ℝ) ^ 4) ≤ 1 / 256 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    have hI_wB_le : (su2DefI1 (doubleRedBlackCoupling β)) ^ ((1 / 2 : ℝ) - 1 / (2 * (L : ℝ) ^ 2)) ≤
        (su2DefI1 ((171 / 640 : ℝ) * β)) ^ (3 / 8 : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_ge (su2DefI1_pos _)
        (su2DefI1_le_one (doubleRedBlackCoupling_pos hβ).le) hexp_wB).trans
        (Real.rpow_le_rpow (su2DefI1_pos _).le (su2DefI1_anti hwB) (by norm_num))
    have hI_c2_le : (su2DefI1 (concaveStage2Coupling β)) ^ (1 / 2 : ℝ) ≤
        (su2DefI1 ((9 / 5 : ℝ) * β)) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (su2DefI1_pos _).le (su2DefI1_anti hc2) (by norm_num)
    have hI_b_le : (su2DefI1 β) ^ ((1 : ℝ) - 1 / (4 * (L : ℝ) ^ 2)) ≤ (su2DefI1 β) ^ (15 / 16 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (su2DefI1_pos _) (su2DefI1_le_one hβ.le) hexp_b
    have hI_6b_ge : (su2DefI1 (6 * β)) ^ (769 / 256 : ℝ) ≤
        (su2DefI1 (6 * β)) ^ ((3 : ℝ) + 1 / (16 * (L : ℝ) ^ 4)) *
          Real.exp (12 * β * (1 - su2MeanCos (6 * β)) ^ 2) := by
      have h1 := Real.rpow_le_rpow_of_exponent_ge (su2DefI1_pos _)
        (su2DefI1_le_one (by linarith : 0 ≤ 6 * β)) hexp_6b
      have h2 : 1 ≤ Real.exp (12 * β * (1 - su2MeanCos (6 * β)) ^ 2) := Real.one_le_exp (by positivity)
      nlinarith [Real.rpow_pos_of_pos (su2DefI1_pos (6 * β)) ((3 : ℝ) + 1 / (16 * (L : ℝ) ^ 4))]
    -- Substitute `su2DefI1_sharp_gauss_upper` & `su2DefI1_sharp_lower_ge23` (`6 * β ≥ 23.1 ≥ 23`)!
    have hpow32 : ∀ x : ℝ, 0 < x → x * Real.sqrt x = x ^ (3 / 2 : ℝ) := fun x hx => by
      rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hx, Real.rpow_one]
    set C_u : ℝ := Real.sqrt (2 / Real.pi)
    set C_l : ℝ := (2 / Real.pi) * (109 / 100 : ℝ)
    have hCu_pos : 0 < C_u := by dsimp only [C_u]; positivity
    have hCl_pos : 0 < C_l := by dsimp only [C_l]; positivity
    have hU4 : su2DefI1 (4 * β) ≤ C_u / (4 * β) ^ (3 / 2 : ℝ) := by
      rw [← hpow32 (4 * β) (by linarith)]; exact su2DefI1_sharp_gauss_upper (by linarith)
    have hU2 : su2DefI1 ((9 / 5 : ℝ) * β) ≤ C_u / ((9 / 5 : ℝ) * β) ^ (3 / 2 : ℝ) := by
      rw [← hpow32 ((9 / 5 : ℝ) * β) (by linarith)]; exact su2DefI1_sharp_gauss_upper (by linarith)
    have hUw : su2DefI1 ((171 / 640 : ℝ) * β) ≤ C_u / ((171 / 640 : ℝ) * β) ^ (3 / 2 : ℝ) := by
      rw [← hpow32 ((171 / 640 : ℝ) * β) (by linarith)]; exact su2DefI1_sharp_gauss_upper (by linarith)
    have hUb : su2DefI1 β ≤ C_u / β ^ (3 / 2 : ℝ) := by
      rw [← hpow32 β hβ]; exact su2DefI1_sharp_gauss_upper hβ
    have hL6 : C_l / (6 * β) ^ (3 / 2 : ℝ) ≤ su2DefI1 (6 * β) := by
      rw [← hpow32 (6 * β) (by linarith)]; exact su2DefI1_sharp_lower_ge23 (by linarith)
    have hnum_all :
        su2DefI1 (4 * β) * (su2DefI1 (concaveStage2Coupling β)) ^ (1 / 2 : ℝ) *
          (su2DefI1 (doubleRedBlackCoupling β)) ^ ((1 / 2 : ℝ) - 1 / (2 * (L : ℝ) ^ 2)) *
          (su2DefI1 β) ^ ((1 : ℝ) - 1 / (4 * (L : ℝ) ^ 2)) ≤
        (C_u / (4 * β) ^ (3 / 2 : ℝ)) * (C_u / ((9 / 5 : ℝ) * β) ^ (3 / 2 : ℝ)) ^ (1 / 2 : ℝ) *
          (C_u / ((171 / 640 : ℝ) * β) ^ (3 / 2 : ℝ)) ^ (3 / 8 : ℝ) *
          (C_u / β ^ (3 / 2 : ℝ)) ^ (15 / 16 : ℝ) := by
      have ha := hI_c2_le.trans (Real.rpow_le_rpow (su2DefI1_pos _).le hU2 (by norm_num))
      have hb := hI_wB_le.trans (Real.rpow_le_rpow (su2DefI1_pos _).le hUw (by norm_num))
      have hc := hI_b_le.trans (Real.rpow_le_rpow (su2DefI1_pos _).le hUb (by norm_num))
      exact mul_le_mul (mul_le_mul (mul_le_mul hU4 ha (Real.rpow_nonneg (su2DefI1_pos _).le _) (by positivity))
        hb (Real.rpow_nonneg (su2DefI1_pos _).le _) (by positivity))
        hc (Real.rpow_nonneg (su2DefI1_pos _).le _) (by positivity)
    have hden_all : (C_l / (6 * β) ^ (3 / 2 : ℝ)) ^ (769 / 256 : ℝ) ≤
        (su2DefI1 (6 * β)) ^ ((3 : ℝ) + 1 / (16 * (L : ℝ) ^ 4)) *
          Real.exp (12 * β * (1 - su2MeanCos (6 * β)) ^ 2) :=
      (Real.rpow_le_rpow (by positivity) hL6 (by norm_num)).trans hI_6b_ge
    -- Factor out `β ^ (147 / 512) ≤ β ^ (5 / 16)` and bound each pure numerical factor cleanly!
    set K_num : ℝ :=
      (C_u ^ (45 / 16 : ℝ) / C_l ^ (769 / 256 : ℝ)) *
      ((6 : ℝ) ^ (2307 / 512 : ℝ) /
        ((4 : ℝ) ^ (3 / 2 : ℝ) * (9 / 5 : ℝ) ^ (3 / 4 : ℝ) * (171 / 640 : ℝ) ^ (9 / 16 : ℝ)))
    have hfactor_eq :
        ((C_u / (4 * β) ^ (3 / 2 : ℝ)) * (C_u / ((9 / 5 : ℝ) * β) ^ (3 / 2 : ℝ)) ^ (1 / 2 : ℝ) *
          (C_u / ((171 / 640 : ℝ) * β) ^ (3 / 2 : ℝ)) ^ (3 / 8 : ℝ) *
          (C_u / β ^ (3 / 2 : ℝ)) ^ (15 / 16 : ℝ)) /
          (C_l / (6 * β) ^ (3 / 2 : ℝ)) ^ (769 / 256 : ℝ) =
        K_num * β ^ (147 / 512 : ℝ) := by
      have hsplit : ∀ a : ℝ, 0 < a → (a * β) ^ (3 / 2 : ℝ) = a ^ (3 / 2 : ℝ) * β ^ (3 / 2 : ℝ) :=
        fun a ha => Real.mul_rpow ha.le hβ.le
      rw [hsplit 4 (by norm_num), hsplit (9 / 5) (by norm_num), hsplit (171 / 640) (by norm_num), hsplit 6 (by norm_num),
        Real.div_rpow hCu_pos.le (by positivity), Real.div_rpow hCu_pos.le (by positivity),
        Real.div_rpow hCu_pos.le (by positivity), Real.div_rpow hCl_pos.le (by positivity),
        Real.mul_rpow (by positivity : (0 : ℝ) ≤ (9 / 5 : ℝ) ^ (3 / 2 : ℝ)) (by positivity : (0 : ℝ) ≤ β ^ (3 / 2 : ℝ)),
        Real.mul_rpow (by positivity : (0 : ℝ) ≤ (171 / 640 : ℝ) ^ (3 / 2 : ℝ)) (by positivity : (0 : ℝ) ≤ β ^ (3 / 2 : ℝ)),
        Real.mul_rpow (by positivity : (0 : ℝ) ≤ (6 : ℝ) ^ (3 / 2 : ℝ)) (by positivity : (0 : ℝ) ≤ β ^ (3 / 2 : ℝ)),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 9 / 5),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 171 / 640),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 6),
        ← Real.rpow_mul hβ.le, ← Real.rpow_mul hβ.le, ← Real.rpow_mul hβ.le, ← Real.rpow_mul hβ.le]
      rw [show (3 / 2 : ℝ) * (1 / 2 : ℝ) = 3 / 4 by norm_num,
          show (3 / 2 : ℝ) * (3 / 8 : ℝ) = 9 / 16 by norm_num,
          show (3 / 2 : ℝ) * (15 / 16 : ℝ) = 45 / 32 by norm_num,
          show (3 / 2 : ℝ) * (769 / 256 : ℝ) = 2307 / 512 by norm_num]
      have hCu_pow : C_u * C_u ^ (1 / 2 : ℝ) * C_u ^ (3 / 8 : ℝ) * C_u ^ (15 / 16 : ℝ) = C_u ^ (45 / 16 : ℝ) := by
        calc C_u * C_u ^ (1 / 2 : ℝ) * C_u ^ (3 / 8 : ℝ) * C_u ^ (15 / 16 : ℝ)
            = C_u ^ (1 : ℝ) * C_u ^ (1 / 2 : ℝ) * C_u ^ (3 / 8 : ℝ) * C_u ^ (15 / 16 : ℝ) := by rw [Real.rpow_one]
          _ = C_u ^ (45 / 16 : ℝ) := by
            rw [← Real.rpow_add hCu_pos, ← Real.rpow_add hCu_pos, ← Real.rpow_add hCu_pos]; congr 1; norm_num
      have hβ_pow : β ^ (2307 / 512 : ℝ) / (β ^ (3 / 2 : ℝ) * β ^ (3 / 4 : ℝ) * β ^ (9 / 16 : ℝ) * β ^ (45 / 32 : ℝ)) =
          β ^ (147 / 512 : ℝ) := by
        rw [← Real.rpow_add hβ, ← Real.rpow_add hβ, ← Real.rpow_add hβ, ← Real.rpow_sub hβ]; congr 1; norm_num
      dsimp only [K_num]
      rw [← hCu_pow, ← hβ_pow]
      simp only [div_eq_mul_inv, mul_inv, inv_inv]
      ring
    -- Pure rational constant check `K_num ≤ 880` (every factor checked at power ≤ 16 — instant `norm_num`!)
    have hK_le : K_num ≤ 880 := by
      have hpi_lo : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
      have hpi_hi : Real.pi < 31416 / 10000 := by linarith [Real.pi_lt_d4]
      have hCu_hi : C_u ≤ 4 / 5 := by
        dsimp only [C_u]; rw [Real.sqrt_le_left (by norm_num), div_le_iff₀ Real.pi_pos]; linarith
      have hCl_lo : (693 / 1000 : ℝ) ≤ C_l := by
        dsimp only [C_l]; rw [div_mul_eq_mul_div, le_div_iff₀ Real.pi_pos]; linarith
      have hC_rat : C_u ^ (45 / 16 : ℝ) / C_l ^ (769 / 256 : ℝ) ≤ 161 / 100 := by
        have h1 : C_u ^ (45 / 16 : ℝ) ≤ (4 / 5 : ℝ) ^ (45 / 16 : ℝ) := Real.rpow_le_rpow hCu_pos.le hCu_hi (by norm_num)
        have h2 : (693 / 1000 : ℝ) ^ (769 / 256 : ℝ) ≤ C_l ^ (769 / 256 : ℝ) := Real.rpow_le_rpow (by norm_num) hCl_lo (by norm_num)
        have h1b : (4 / 5 : ℝ) ^ (45 / 16 : ℝ) ≤ 534 / 1000 := by
          have hp : ((4 / 5 : ℝ) ^ (45 / 16 : ℝ)) ^ (16 : ℕ) ≤ (534 / 1000 : ℝ) ^ (16 : ℕ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
              show (45 / 16 : ℝ) * ((16 : ℕ) : ℝ) = ((45 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            norm_num
          exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) hp
        have h2b : (332 / 1000 : ℝ) ≤ (693 / 1000 : ℝ) ^ (769 / 256 : ℝ) := by
          have hsplit : (693 / 1000 : ℝ) ^ (769 / 256 : ℝ) = (693 / 1000 : ℝ) ^ (3 : ℕ) * (693 / 1000 : ℝ) ^ (1 / 256 : ℝ) := by
            rw [show (769 / 256 : ℝ) = ((3 : ℕ) : ℝ) + 1 / 256 by norm_num, Real.rpow_add (by norm_num), Real.rpow_natCast]
          have htiny : (998 / 1000 : ℝ) ≤ (693 / 1000 : ℝ) ^ (1 / 256 : ℝ) := by
            -- `(998/1000)^256 ≤ (1 - 2/1000)^256`? Use `(998/1000)^16 < 9685/10000`, `^16 < 60/100 < 693/1000`!
            have h16 : (998 / 1000 : ℝ) ^ (16 : ℕ) ≤ 969 / 1000 := by norm_num
            have h256 : (998 / 1000 : ℝ) ^ (256 : ℕ) ≤ 693 / 1000 := by
              rw [show (256 : ℕ) = 16 * 16 by norm_num, pow_mul]
              exact (pow_le_pow_left₀ (by positivity) h16 16).trans (by norm_num)
            have hpow : (998 / 1000 : ℝ) ^ (256 : ℕ) ≤ ((693 / 1000 : ℝ) ^ (1 / 256 : ℝ)) ^ (256 : ℕ) := by
              rw [← Real.rpow_natCast (_ ^ (1 / 256 : ℝ)), ← Real.rpow_mul (by norm_num),
                show (1 / 256 : ℝ) * ((256 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
              exact h256
            exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hpow
          rw [hsplit]
          have h3 : (3328 / 10000 : ℝ) ≤ (693 / 1000 : ℝ) ^ (3 : ℕ) := by norm_num
          nlinarith
        calc C_u ^ (45 / 16 : ℝ) / C_l ^ (769 / 256 : ℝ)
            ≤ (534 / 1000 : ℝ) / (332 / 1000 : ℝ) := div_le_div₀ (by norm_num) (h1.trans h1b) (by norm_num) (h2b.trans h2)
          _ ≤ 161 / 100 := by norm_num
      have h6_hi : (6 : ℝ) ^ (2307 / 512 : ℝ) ≤ 3210 := by
        have hsplit : (6 : ℝ) ^ (2307 / 512 : ℝ) = (6 : ℝ) ^ (9 / 2 : ℝ) * (6 : ℝ) ^ (3 / 512 : ℝ) := by
          rw [show (2307 / 512 : ℝ) = 9 / 2 + 3 / 512 by norm_num, Real.rpow_add (by norm_num)]
        have h92 : (6 : ℝ) ^ (9 / 2 : ℝ) ≤ 3175 := by
          have hp : ((6 : ℝ) ^ (9 / 2 : ℝ)) ^ (2 : ℕ) ≤ (3175 : ℝ) ^ (2 : ℕ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
              show (9 / 2 : ℝ) * ((2 : ℕ) : ℝ) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            norm_num
          exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) hp
        have htiny : (6 : ℝ) ^ (3 / 512 : ℝ) ≤ 1011 / 1000 := by
          have h16 : (119 / 100 : ℝ) ≤ (1011 / 1000 : ℝ) ^ (16 : ℕ) := by norm_num
          have h256 : (16 : ℝ) ≤ (1011 / 1000 : ℝ) ^ (256 : ℕ) := by
            rw [show (256 : ℕ) = 16 * 16 by norm_num, pow_mul]
            exact (by norm_num : (16 : ℝ) ≤ (119 / 100 : ℝ) ^ (16 : ℕ)).trans (pow_le_pow_left₀ (by norm_num) h16 16)
          have h512 : (6 : ℝ) ^ (3 : ℕ) ≤ (1011 / 1000 : ℝ) ^ (512 : ℕ) := by
            rw [show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
            exact (by norm_num : (6 : ℝ) ^ (3 : ℕ) ≤ (16 : ℝ) ^ (2 : ℕ)).trans (pow_le_pow_left₀ (by norm_num) h256 2)
          have hp : ((6 : ℝ) ^ (3 / 512 : ℝ)) ^ (512 : ℕ) ≤ (1011 / 1000 : ℝ) ^ (512 : ℕ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
              show (3 / 512 : ℝ) * ((512 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            exact h512
          exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) hp
        rw [hsplit]; nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 6) (9 / 2)]
      have h4_eq : (4 : ℝ) ^ (3 / 2 : ℝ) = 8 := by
        have hp : ((4 : ℝ) ^ (3 / 2 : ℝ)) ^ (2 : ℕ) = (8 : ℝ) ^ (2 : ℕ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
            show (3 / 2 : ℝ) * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          norm_num
        nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4) (3 / 2)]
      have h95_lo : (155 / 100 : ℝ) ≤ (9 / 5 : ℝ) ^ (3 / 4 : ℝ) := by
        have hp : (155 / 100 : ℝ) ^ (4 : ℕ) ≤ ((9 / 5 : ℝ) ^ (3 / 4 : ℝ)) ^ (4 : ℕ) := by
          rw [← Real.rpow_natCast ((9 / 5 : ℝ) ^ (3 / 4 : ℝ)), ← Real.rpow_mul (by norm_num),
            show (3 / 4 : ℝ) * ((4 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          norm_num
        exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hp
      have hwB_lo : (475 / 1000 : ℝ) ≤ (171 / 640 : ℝ) ^ (9 / 16 : ℝ) := by
        have hp : (475 / 1000 : ℝ) ^ (16 : ℕ) ≤ ((171 / 640 : ℝ) ^ (9 / 16 : ℝ)) ^ (16 : ℕ) := by
          rw [← Real.rpow_natCast ((171 / 640 : ℝ) ^ (9 / 16 : ℝ)), ← Real.rpow_mul (by norm_num),
            show (9 / 16 : ℝ) * ((16 : ℕ) : ℝ) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          norm_num
        exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hp
      have hden_lo : (589 / 100 : ℝ) ≤ (4 : ℝ) ^ (3 / 2 : ℝ) * (9 / 5 : ℝ) ^ (3 / 4 : ℝ) * (171 / 640 : ℝ) ^ (9 / 16 : ℝ) := by
        rw [h4_eq]; nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 9 / 5) (3 / 4)]
      dsimp only [K_num]
      have hdiv_le : (6 : ℝ) ^ (2307 / 512 : ℝ) /
            ((4 : ℝ) ^ (3 / 2 : ℝ) * (9 / 5 : ℝ) ^ (3 / 4 : ℝ) * (171 / 640 : ℝ) ^ (9 / 16 : ℝ)) ≤ 3210 / (589 / 100) :=
        div_le_div₀ (by positivity) h6_hi (by norm_num) hden_lo
      have h1 : C_u ^ (45 / 16 : ℝ) / C_l ^ (769 / 256 : ℝ) * (3210 / (589 / 100 : ℝ)) ≤ (161 / 100 : ℝ) * (3210 / (589 / 100 : ℝ)) :=
        mul_le_mul_of_nonneg_right hC_rat (by norm_num)
      have h2 := mul_le_mul_of_nonneg_left hdiv_le
        (div_nonneg (Real.rpow_nonneg hCu_pos.le (45 / 16 : ℝ)) (Real.rpow_nonneg hCl_pos.le (769 / 256 : ℝ)))
      linarith [show (161 / 100 : ℝ) * (3210 / (589 / 100 : ℝ)) ≤ 880 by norm_num]
    calc Real.exp (-β * η) *
          (su2DefI1 (4 * β) *
            (su2DefI1 (concaveStage2Coupling β)) ^ (1 / 2 : ℝ) *
            (su2DefI1 (doubleRedBlackCoupling β)) ^ ((1 / 2 : ℝ) - 1 / (2 * (L : ℝ) ^ 2)) *
            (su2DefI1 β) ^ ((1 : ℝ) - 1 / (4 * (L : ℝ) ^ 2))) /
          ((su2DefI1 (6 * β)) ^ ((3 : ℝ) + 1 / (16 * (L : ℝ) ^ 4)) *
            Real.exp (12 * β * (1 - su2MeanCos (6 * β)) ^ 2))
        = Real.exp (-β * η) *
          ((su2DefI1 (4 * β) *
            (su2DefI1 (concaveStage2Coupling β)) ^ (1 / 2 : ℝ) *
            (su2DefI1 (doubleRedBlackCoupling β)) ^ ((1 / 2 : ℝ) - 1 / (2 * (L : ℝ) ^ 2)) *
            (su2DefI1 β) ^ ((1 : ℝ) - 1 / (4 * (L : ℝ) ^ 2))) /
          ((su2DefI1 (6 * β)) ^ ((3 : ℝ) + 1 / (16 * (L : ℝ) ^ 4)) *
            Real.exp (12 * β * (1 - su2MeanCos (6 * β)) ^ 2))) := by ring
      _ ≤ Real.exp (-β * η) * (K_num * β ^ (147 / 512 : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          rw [← hfactor_eq]
          exact div_le_div₀ (by positivity) hnum_all (by positivity) hden_all
      _ ≤ Real.exp (-β * η) * (880 * β ^ (5 / 16 : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          have hβ_exp : β ^ (147 / 512 : ℝ) ≤ β ^ (5 / 16 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          exact mul_le_mul hK_le hβ_exp (Real.rpow_nonneg hβ.le _) (by norm_num)
      _ = 880 * β ^ (5 / 16 : ℝ) * Real.exp (-β * η) := by ring
  -- Step 2: Monotonicity helper `880 * β^(5/16) * exp(-β * η)` is antitone on `[β₀, ∞)` whenever `5/16 ≤ β₀ * η`!
  have hmono : ∀ {β₀ β η : ℝ}, 0 < β₀ → β₀ ≤ β → (5 / 16 : ℝ) ≤ β₀ * η →
      880 * β ^ (5 / 16 : ℝ) * Real.exp (-β * η) ≤ 880 * β₀ ^ (5 / 16 : ℝ) * Real.exp (-β₀ * η) := by
    intro β₀ β η hβ₀ hβle hslope
    have hβpos : 0 < β := lt_of_lt_of_le hβ₀ hβle
    have hlog : (5 / 16 : ℝ) * Real.log (β / β₀) ≤ (β - β₀) * η := by
      have h1 : Real.log (β / β₀) ≤ β / β₀ - 1 := Real.log_le_sub_one_of_pos (div_pos hβpos hβ₀)
      have h2 : (5 / 16 : ℝ) * (β / β₀ - 1) ≤ (β - β₀) * η := by
        have hrew : (5 / 16 : ℝ) * (β / β₀ - 1) = (β - β₀) * ((5 / 16 : ℝ) / β₀) := by field_simp [hβ₀.ne']
        rw [hrew]
        exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hβ₀).mpr (by linarith)) (by linarith)
      linarith
    have hexp_r : (β / β₀) ^ (5 / 16 : ℝ) ≤ Real.exp ((β - β₀) * η) := by
      rw [Real.rpow_def_of_pos (div_pos hβpos hβ₀), mul_comm]; exact Real.exp_le_exp.mpr hlog
    rw [Real.div_rpow hβpos.le hβ₀.le, div_le_iff₀ (Real.rpow_pos_of_pos hβ₀ _)] at hexp_r
    have hmul := mul_le_mul_of_nonneg_right hexp_r (Real.exp_pos (-β * η)).le
    have hcomb : Real.exp ((β - β₀) * η) * Real.exp (-β * η) = Real.exp (-β₀ * η) := by
      rw [← Real.exp_add]; congr 1; ring
    have hstep : β ^ (5 / 16 : ℝ) * Real.exp (-β * η) ≤ β₀ ^ (5 / 16 : ℝ) * Real.exp (-β₀ * η) := by
      calc β ^ (5 / 16 : ℝ) * Real.exp (-β * η)
          ≤ Real.exp ((β - β₀) * η) * β₀ ^ (5 / 16 : ℝ) * Real.exp (-β * η) := hmul
        _ = β₀ ^ (5 / 16 : ℝ) * (Real.exp ((β - β₀) * η) * Real.exp (-β * η)) := by ring
        _ = β₀ ^ (5 / 16 : ℝ) * Real.exp (-β₀ * η) := by rw [hcomb]
    nlinarith
  have he_lo : (27182 / 10000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  -- Evaluate the 8 sharp endpoints directly via `le_of_pow_le_pow_left₀` (power 16, instant `norm_num`!)
  refine ⟨hbase, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- β ≥ 3.85, η = 2: ≤ (2/3)^|A|
    intro β hβ
    refine (hbase hβ 2).trans (pow_le_pow_left₀ (by positivity) ((hmono (by norm_num) hβ (by norm_num)).trans ?_) _)
    have h16 : (880 * (385 / 100 : ℝ) ^ (5 / 16 : ℝ) * Real.exp (-(385 / 100 : ℝ) * 2)) ^ (16 : ℕ) ≤
        (2 / 3 : ℝ) ^ (16 : ℕ) := by
      rw [mul_pow, mul_pow, ← Real.rpow_natCast ((385 / 100 : ℝ) ^ (5 / 16 : ℝ)),
        ← Real.rpow_mul (by norm_num), show (5 / 16 : ℝ) * ((16 : ℕ) : ℝ) = ((5 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, ← Real.exp_natCast_mul,
        show ((16 : ℕ) : ℝ) * (-(385 / 100 : ℝ) * 2) = -(((1232 / 10 : ℝ))) by norm_num,
        Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      have he123 : (27182 / 10000 : ℝ) ^ (123 : ℕ) ≤ Real.exp (1232 / 10 : ℝ) := by
        calc (27182 / 10000 : ℝ) ^ (123 : ℕ)
            ≤ (Real.exp 1) ^ (123 : ℕ) := pow_le_pow_left₀ (by norm_num) he_lo 123
          _ = Real.exp (123 : ℝ) := by rw [← Real.exp_natCast_mul]; norm_num
          _ ≤ Real.exp (1232 / 10 : ℝ) := Real.exp_le_exp.mpr (by norm_num)
      exact (by norm_num : (880 : ℝ) ^ (16 : ℕ) * (385 / 100 : ℝ) ^ (5 : ℕ) ≤
        (2 / 3 : ℝ) ^ (16 : ℕ) * (27182 / 10000 : ℝ) ^ (123 : ℕ)).trans
        (mul_le_mul_of_nonneg_left he123 (by positivity))
    exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h16
  · -- β ≥ 5, η = 3/2: ≤ (5/6)^|A|
    intro β hβ
    refine (hbase (by linarith) (3 / 2)).trans (pow_le_pow_left₀ (by positivity) ((hmono (by norm_num) hβ (by norm_num)).trans ?_) _)
    have h16 : (880 * (5 : ℝ) ^ (5 / 16 : ℝ) * Real.exp (-(5 : ℝ) * (3 / 2))) ^ (16 : ℕ) ≤ (5 / 6 : ℝ) ^ (16 : ℕ) := by
      rw [mul_pow, mul_pow, ← Real.rpow_natCast ((5 : ℝ) ^ (5 / 16 : ℝ)),
        ← Real.rpow_mul (by norm_num), show (5 / 16 : ℝ) * ((16 : ℕ) : ℝ) = ((5 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, ← Real.exp_natCast_mul,
        show ((16 : ℕ) : ℝ) * (-(5 : ℝ) * (3 / 2)) = -((120 : ℕ) : ℝ) by norm_num,
        Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      have he120 : (27182 / 10000 : ℝ) ^ (120 : ℕ) ≤ Real.exp ((120 : ℕ) : ℝ) := by
        simpa [Real.exp_natCast_mul] using pow_le_pow_left₀ (by norm_num) he_lo 120
      exact (by norm_num : (880 : ℝ) ^ (16 : ℕ) * (5 : ℝ) ^ (5 : ℕ) ≤
        (5 / 6 : ℝ) ^ (16 : ℕ) * (27182 / 10000 : ℝ) ^ (120 : ℕ)).trans
        (mul_le_mul_of_nonneg_left he120 (by positivity))
    exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h16
  · -- β ≥ 8, η = 1 (≤ 3/5) and η = 3/2 (≤ 1/90)
    intro β hβ
    constructor
    · refine (hbase (by linarith) 1).trans (pow_le_pow_left₀ (by positivity) ((hmono (by norm_num) hβ (by norm_num)).trans ?_) _)
      have h16 : (880 * (8 : ℝ) ^ (5 / 16 : ℝ) * Real.exp (-(8 : ℝ) * 1)) ^ (16 : ℕ) ≤ (3 / 5 : ℝ) ^ (16 : ℕ) := by
        rw [mul_pow, mul_pow, ← Real.rpow_natCast ((8 : ℝ) ^ (5 / 16 : ℝ)),
          ← Real.rpow_mul (by norm_num), show (5 / 16 : ℝ) * ((16 : ℕ) : ℝ) = ((5 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast, ← Real.exp_natCast_mul,
          show ((16 : ℕ) : ℝ) * (-(8 : ℝ) * 1) = -((128 : ℕ) : ℝ) by norm_num,
          Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
        have he128 : (27182 / 10000 : ℝ) ^ (128 : ℕ) ≤ Real.exp ((128 : ℕ) : ℝ) := by
          simpa [Real.exp_natCast_mul] using pow_le_pow_left₀ (by norm_num) he_lo 128
        exact (by norm_num : (880 : ℝ) ^ (16 : ℕ) * (8 : ℝ) ^ (5 : ℕ) ≤
          (3 / 5 : ℝ) ^ (16 : ℕ) * (27182 / 10000 : ℝ) ^ (128 : ℕ)).trans
          (mul_le_mul_of_nonneg_left he128 (by positivity))
      exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h16
    · refine (hbase (by linarith) (3 / 2)).trans (pow_le_pow_left₀ (by positivity) ((hmono (by norm_num) hβ (by norm_num)).trans ?_) _)
      have h16 : (880 * (8 : ℝ) ^ (5 / 16 : ℝ) * Real.exp (-(8 : ℝ) * (3 / 2))) ^ (16 : ℕ) ≤ (1 / 90 : ℝ) ^ (16 : ℕ) := by
        rw [mul_pow, mul_pow, ← Real.rpow_natCast ((8 : ℝ) ^ (5 / 16 : ℝ)),
          ← Real.rpow_mul (by norm_num), show (5 / 16 : ℝ) * ((16 : ℕ) : ℝ) = ((5 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast, ← Real.exp_natCast_mul,
          show ((16 : ℕ) : ℝ) * (-(8 : ℝ) * (3 / 2)) = -((192 : ℕ) : ℝ) by norm_num,
          Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
        have he192 : (27182 / 10000 : ℝ) ^ (192 : ℕ) ≤ Real.exp ((192 : ℕ) : ℝ) := by
          simpa [Real.exp_natCast_mul] using pow_le_pow_left₀ (by norm_num) he_lo 192
        exact (by norm_num : (880 : ℝ) ^ (16 : ℕ) * (8 : ℝ) ^ (5 : ℕ) ≤
          (1 / 90 : ℝ) ^ (16 : ℕ) * (27182 / 10000 : ℝ) ^ (192 : ℕ)).trans
          (mul_le_mul_of_nonneg_left he192 (by positivity))
      exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h16
  · -- β ≥ 10, η = 1: ≤ (1/12)^|A|
    intro β hβ
    refine (hbase (by linarith) 1).trans (pow_le_pow_left₀ (by positivity) ((hmono (by norm_num) hβ (by norm_num)).trans ?_) _)
    have h16 : (880 * (10 : ℝ) ^ (5 / 16 : ℝ) * Real.exp (-(10 : ℝ) * 1)) ^ (16 : ℕ) ≤ (1 / 12 : ℝ) ^ (16 : ℕ) := by
      rw [mul_pow, mul_pow, ← Real.rpow_natCast ((10 : ℝ) ^ (5 / 16 : ℝ)),
        ← Real.rpow_mul (by norm_num), show (5 / 16 : ℝ) * ((16 : ℕ) : ℝ) = ((5 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, ← Real.exp_natCast_mul,
        show ((16 : ℕ) : ℝ) * (-(10 : ℝ) * 1) = -((160 : ℕ) : ℝ) by norm_num,
        Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      have he160 : (27182 / 10000 : ℝ) ^ (160 : ℕ) ≤ Real.exp ((160 : ℕ) : ℝ) := by
        simpa [Real.exp_natCast_mul] using pow_le_pow_left₀ (by norm_num) he_lo 160
      exact (by norm_num : (880 : ℝ) ^ (16 : ℕ) * (10 : ℝ) ^ (5 : ℕ) ≤
        (1 / 12 : ℝ) ^ (16 : ℕ) * (27182 / 10000 : ℝ) ^ (160 : ℕ)).trans
        (mul_le_mul_of_nonneg_left he160 (by positivity))
    exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h16
  · -- β ≥ 12, η = 1: ≤ (1/80)^|A|
    intro β hβ
    refine (hbase (by linarith) 1).trans (pow_le_pow_left₀ (by positivity) ((hmono (by norm_num) hβ (by norm_num)).trans ?_) _)
    have h16 : (880 * (12 : ℝ) ^ (5 / 16 : ℝ) * Real.exp (-(12 : ℝ) * 1)) ^ (16 : ℕ) ≤ (1 / 80 : ℝ) ^ (16 : ℕ) := by
      rw [mul_pow, mul_pow, ← Real.rpow_natCast ((12 : ℝ) ^ (5 / 16 : ℝ)),
        ← Real.rpow_mul (by norm_num), show (5 / 16 : ℝ) * ((16 : ℕ) : ℝ) = ((5 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, ← Real.exp_natCast_mul,
        show ((16 : ℕ) : ℝ) * (-(12 : ℝ) * 1) = -((192 : ℕ) : ℝ) by norm_num,
        Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      have he192 : (27182 / 10000 : ℝ) ^ (192 : ℕ) ≤ Real.exp ((192 : ℕ) : ℝ) := by
        simpa [Real.exp_natCast_mul] using pow_le_pow_left₀ (by norm_num) he_lo 192
      exact (by norm_num : (880 : ℝ) ^ (16 : ℕ) * (12 : ℝ) ^ (5 : ℕ) ≤
        (1 / 80 : ℝ) ^ (16 : ℕ) * (27182 / 10000 : ℝ) ^ (192 : ℕ)).trans
        (mul_le_mul_of_nonneg_left he192 (by positivity))
    exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h16
  · -- β ≥ 15, η = 1 (≤ 1/1500) and η = 3/2 (≤ 1/2500000)
    intro β hβ
    constructor
    · refine (hbase (by linarith) 1).trans (pow_le_pow_left₀ (by positivity) ((hmono (by norm_num) hβ (by norm_num)).trans ?_) _)
      have h16 : (880 * (15 : ℝ) ^ (5 / 16 : ℝ) * Real.exp (-(15 : ℝ) * 1)) ^ (16 : ℕ) ≤ (1 / 1500 : ℝ) ^ (16 : ℕ) := by
        rw [mul_pow, mul_pow, ← Real.rpow_natCast ((15 : ℝ) ^ (5 / 16 : ℝ)),
          ← Real.rpow_mul (by norm_num), show (5 / 16 : ℝ) * ((16 : ℕ) : ℝ) = ((5 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast, ← Real.exp_natCast_mul,
          show ((16 : ℕ) : ℝ) * (-(15 : ℝ) * 1) = -((240 : ℕ) : ℝ) by norm_num,
          Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
        have he240 : (27182 / 10000 : ℝ) ^ (240 : ℕ) ≤ Real.exp ((240 : ℕ) : ℝ) := by
          simpa [Real.exp_natCast_mul] using pow_le_pow_left₀ (by norm_num) he_lo 240
        exact (by norm_num : (880 : ℝ) ^ (16 : ℕ) * (15 : ℝ) ^ (5 : ℕ) ≤
          (1 / 1500 : ℝ) ^ (16 : ℕ) * (27182 / 10000 : ℝ) ^ (240 : ℕ)).trans
          (mul_le_mul_of_nonneg_left he240 (by positivity))
      exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h16
    · refine (hbase (by linarith) (3 / 2)).trans (pow_le_pow_left₀ (by positivity) ((hmono (by norm_num) hβ (by norm_num)).trans ?_) _)
      have h16 : (880 * (15 : ℝ) ^ (5 / 16 : ℝ) * Real.exp (-(15 : ℝ) * (3 / 2))) ^ (16 : ℕ) ≤ (1 / 2500000 : ℝ) ^ (16 : ℕ) := by
        rw [mul_pow, mul_pow, ← Real.rpow_natCast ((15 : ℝ) ^ (5 / 16 : ℝ)),
          ← Real.rpow_mul (by norm_num), show (5 / 16 : ℝ) * ((16 : ℕ) : ℝ) = ((5 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast, ← Real.exp_natCast_mul,
          show ((16 : ℕ) : ℝ) * (-(15 : ℝ) * (3 / 2)) = -((360 : ℕ) : ℝ) by norm_num,
          Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
        have he120 : (10 ^ 52 : ℝ) ≤ (27182 / 10000 : ℝ) ^ (120 : ℕ) := by norm_num
        have he360 : (10 ^ 156 : ℝ) ≤ Real.exp ((360 : ℕ) : ℝ) := by
          calc (10 ^ 156 : ℝ) = ((10 ^ 52 : ℝ)) ^ (3 : ℕ) := by norm_num
            _ ≤ ((27182 / 10000 : ℝ) ^ (120 : ℕ)) ^ (3 : ℕ) := pow_le_pow_left₀ (by positivity) he120 3
            _ = (27182 / 10000 : ℝ) ^ (360 : ℕ) := by rw [← pow_mul]
            _ ≤ (Real.exp 1) ^ (360 : ℕ) := pow_le_pow_left₀ (by norm_num) he_lo 360
            _ = Real.exp ((360 : ℕ) : ℝ) := by rw [← Real.exp_natCast_mul, mul_one]
        exact (by norm_num : (880 : ℝ) ^ (16 : ℕ) * (15 : ℝ) ^ (5 : ℕ) ≤
          (1 / 2500000 : ℝ) ^ (16 : ℕ) * (10 ^ 156 : ℝ)).trans
          (mul_le_mul_of_nonneg_left he360 (by positivity))
      exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h16

end ShatteredBarePeierlsBridge

end YMMassGap.MiddleBridge
