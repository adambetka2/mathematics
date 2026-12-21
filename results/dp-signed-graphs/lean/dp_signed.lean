module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# DP-Coloring and DP Color Functions of Signed Graphs, Hyperoctahedral `B_q` Covers,
  Zaslavsky Switching Gauge Invariance, and Non-Eventual-Polynomiality

Extends the extremal-cover / gauge-frame / holonomy-defect framework to **signed graphs**
`(G, s)` (Zaslavsky 1982; Jin–Kang–Steffen 2020; Mudrock–Sharbel `arXiv:2407.04807`):

1. **Signed Palette & Hyperoctahedral Cover Group `B_q` (`§1`)**:
   - Canonical negation involution `negInv q : Equiv.Perm (Fin q)` pairing colors on even `q = 2k`
     (zero-free palette `{±1, ..., ±k}`, `0` fixed points) and fixing `0` on odd `q = 2k + 1`
     (full signed palette `{0, ±1, ..., ±k}`, `1` fixed point: `fixedCount (negInv q) = q % 2`).
   - Hyperoctahedral subgroup `SignedPerm q = {π ∈ S_q | π * negInv q = negInv q * π}` (`B_⌊q/2⌋`).
   - **Parity Rigidity Lemma (`signedPerm_fixes_zero_of_odd`)**: on every odd palette `q = 2k + 1`,
     EVERY signed permutation `π ∈ B_q` fixes `0`, hence `1 ≤ fixedCount π`!
2. **Signed Graphs, Zaslavsky Chromatic Count & Switching = Central `ℤ₂`-Gauge (`§2`)**:
   - `SignedGraph V`, `signedCanonCover`, `signedChromCount` (exact Zaslavsky count `χ(G, s; q)`).
   - `switchGraph`: Zaslavsky vertex switching at any `S ⊆ V` is literally a central `ℤ₂`-gauge
     transformation `g_S(v) = (negInv q)^(v ∈ S)`, giving exact switching invariance
     `signedChromCount_switch` and `signedChromCount_of_balanced`.
   - `SignedCover G q` (`B_q`-valued DP covers), `dpCount_gaugeTransform`, `signedDpMin`,
     `signedDualDpMax`, and the universal sandwich inequality `dp_signed_sandwich`:
     `dpMin G q ≤ signedDpMin G q ≤ signedChromCount G s q ≤ signedDualDpMax G q ≤ dualDpMax G q`.
3. **Exact Signed Cycles, Unbalanced Zaslavsky Non-Polynomiality & 4-Vertex Signed DP Disproof (`§3`)**:
   - Exact closed-form cycle formula `dpCount_cycle_exact`:
     `Z(C_L, σ) = (q - 1)^L + (-1)^L * (fixedCount (cycleHol σ) - 1)` for EVERY `L ≥ 3`, `q ≥ 1`.
   - Exact Zaslavsky count `signedChromCount_unbalancedCycle` and
     `unbalanced_cycle_not_eventually_polynomial` (quasiperiod 2 for all `L ≥ 3`).
   - **Exact Signed DP Color Function of Even Cycles (`signedDpMin_evenCycle_exact`)** and
     strict odd-palette separation `dpMin_lt_signedDpMin_evenCycle_odd`.
   - **4-Vertex Non-Eventual-Polynomiality (`signedDpMin_C4_not_eventually_polynomial`)**.
   - **Exact Signed DP Color Function of Odd Cycles (`signedDpMin_oddCycle_exact`)**.
4. **Signed Dual DP & All-Negative `K_3` Bridge to Mudrock–Sharbel `2407.04807` (`§4`)**:
   - `signedChromCount_allNegK3`, `signedDualDpMax_K3_eq_allNeg`, `dualDpMax_K3_even_eq_allNeg`,
     and `signedDualDpMax_K3_not_eventually_polynomial`.
5. **Signed Paths: Exact Gauge Trivialization & Universal Equality (`§5`)**:
   - `gauge_fix_path`, `signedDpMin_path_eq_chrom`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open Finset Polynomial
open scoped Classical BigOperators

namespace DPSigned

/-! ## §1. Signed Palette Negation Involution & Hyperoctahedral Subgroup `B_q` -/

section SignedPalette

/-- Underlying negation index map on `Fin q`:
- Even `q = 2k`: pairs `2i ↔ 2i + 1` (zero fixed points).
- Odd `q = 2k + 1`: fixes `0` and pairs `2i + 1 ↔ 2i + 2` (unique fixed point `0`). -/
def negFun (q : ℕ) (x : Fin q) : Fin q :=
  if hq : q % 2 = 0 then
    if hx : x.val % 2 = 0 then
      ⟨x.val + 1, by omega⟩
    else
      ⟨x.val - 1, by omega⟩
  else
    if hx0 : x.val = 0 then
      x
    else if hx : x.val % 2 = 1 then
      ⟨x.val + 1, by omega⟩
    else
      ⟨x.val - 1, by omega⟩

lemma negFun_involutive (q : ℕ) (x : Fin q) : negFun q (negFun q x) = x := by
  unfold negFun
  by_cases hq : q % 2 = 0
  · simp only [hq, ↓reduceDIte]
    by_cases hx : x.val % 2 = 0
    · have h1 : (x.val + 1) % 2 ≠ 0 := by omega
      simp only [hx, ↓reduceDIte, h1]
      ext; simp
    · have h1 : (x.val - 1) % 2 = 0 := by omega
      simp only [hx, ↓reduceDIte, h1]
      ext; dsimp; omega
  · simp only [hq, ↓reduceDIte]
    by_cases hx0 : x.val = 0
    · simp only [hx0, ↓reduceDIte]
    · simp only [hx0, ↓reduceDIte]
      by_cases hx : x.val % 2 = 1
      · have hne : x.val + 1 ≠ 0 := by omega
        have h2 : (x.val + 1) % 2 ≠ 1 := by omega
        simp only [hx, ↓reduceDIte, hne, h2]
        ext; simp
      · have hne : x.val - 1 ≠ 0 := by omega
        have h2 : (x.val - 1) % 2 = 1 := by omega
        simp only [hx, ↓reduceDIte, hne, h2]
        ext; dsimp; omega

/-- Canonical negation involution `ι_q ∈ Equiv.Perm (Fin q)`. -/
def negInv (q : ℕ) : Equiv.Perm (Fin q) :=
  Function.Involutive.toPerm (negFun q) (negFun_involutive q)

lemma negInv_sq (q : ℕ) : negInv q * negInv q = 1 := by
  apply Equiv.Perm.ext; intro x
  exact negFun_involutive q x

lemma negInv_inv (q : ℕ) : (negInv q)⁻¹ = negInv q :=
  inv_eq_of_mul_eq_one_right (negInv_sq q)

/-- Number of fixed points of a permutation on `Fin q`. -/
def fixedCount {q : ℕ} (π : Equiv.Perm (Fin q)) : ℕ :=
  (Finset.univ.filter fun x : Fin q => π x = x).card

/-- Exact fixed-point characterization of `negInv q`:
`negInv q x = x ↔ q % 2 = 1 ∧ x.val = 0`. -/
lemma negInv_fix_iff (q : ℕ) (x : Fin q) :
    negInv q x = x ↔ q % 2 = 1 ∧ x.val = 0 := by
  change negFun q x = x ↔ _
  unfold negFun
  by_cases hq : q % 2 = 0
  · simp only [hq, ↓reduceDIte]
    constructor
    · intro h
      by_cases hx : x.val % 2 = 0
      · simp only [hx, ↓reduceDIte] at h
        have hv := congrArg Fin.val h; dsimp at hv; omega
      · simp only [hx, ↓reduceDIte] at h
        have hv := congrArg Fin.val h; dsimp at hv; omega
    · intro h; omega
  · have hq1 : q % 2 = 1 := by omega
    simp only [hq, ↓reduceDIte]
    constructor
    · intro h
      refine ⟨hq1, ?_⟩
      by_contra hx0
      simp only [hx0, ↓reduceDIte] at h
      by_cases hx : x.val % 2 = 1
      · simp only [hx, ↓reduceDIte] at h
        have hv := congrArg Fin.val h; dsimp at hv; omega
      · simp only [hx, ↓reduceDIte] at h
        have hv := congrArg Fin.val h; dsimp at hv; omega
    · intro ⟨_, hx0⟩
      simp only [hx0, ↓reduceDIte]

/-- **Exact Fixed-Point Count of `negInv q`**: `fixedCount (negInv q) = q % 2`. -/
theorem fixedCount_negInv (q : ℕ) : fixedCount (negInv q) = q % 2 := by
  unfold fixedCount
  by_cases hq : q % 2 = 0
  · rw [hq]
    apply Finset.card_eq_zero.mpr
    ext x; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
    rw [negInv_fix_iff]; omega
  · have hq1 : q % 2 = 1 := by omega
    have hq_pos : 0 < q := by omega
    rw [hq1]
    have hfilt : (Finset.univ.filter fun x : Fin q => negInv q x = x) = {⟨0, hq_pos⟩} := by
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      rw [negInv_fix_iff, Fin.ext_iff]
      simp [hq1]
    rw [hfilt, Finset.card_singleton]

/-- **Hyperoctahedral Group `B_q` (`SignedPerm q`)**:
Permutations of `Fin q` commuting with the canonical sign involution `negInv q`. -/
def SignedPerm (q : ℕ) :=
  { π : Equiv.Perm (Fin q) // π * negInv q = negInv q * π }

namespace SignedPerm

instance {q : ℕ} : One (SignedPerm q) :=
  ⟨⟨1, by simp⟩⟩

instance {q : ℕ} : Mul (SignedPerm q) :=
  ⟨fun a b => ⟨a.1 * b.1, by
    calc (a.1 * b.1) * negInv q = a.1 * (b.1 * negInv q) := mul_assoc _ _ _
      _ = a.1 * (negInv q * b.1) := by rw [b.2]
      _ = (a.1 * negInv q) * b.1 := (mul_assoc _ _ _).symm
      _ = (negInv q * a.1) * b.1 := by rw [a.2]
      _ = negInv q * (a.1 * b.1) := mul_assoc _ _ _⟩⟩

instance {q : ℕ} : Inv (SignedPerm q) :=
  ⟨fun a => ⟨a.1⁻¹, by
    calc a.1⁻¹ * negInv q = a.1⁻¹ * (negInv q * a.1) * a.1⁻¹ := by group
      _ = a.1⁻¹ * (a.1 * negInv q) * a.1⁻¹ := by rw [← a.2]
      _ = negInv q * a.1⁻¹ := by group⟩⟩

/-- Canonical sign involution as a central element of `SignedPerm q`. -/
def neg (q : ℕ) : SignedPerm q := ⟨negInv q, rfl⟩

end SignedPerm

/-- **Parity Rigidity Theorem (`signedPerm_fixes_zero_of_odd`)**:
On EVERY odd palette `q = 2k + 1`, EVERY signed permutation `π ∈ B_q` fixes `0`, and therefore
satisfies `1 ≤ fixedCount π`! -/
theorem signedPerm_fixes_zero_of_odd {q : ℕ} (hq : q % 2 = 1) (π : SignedPerm q) :
    π.1 ⟨0, by omega⟩ = ⟨0, by omega⟩ ∧ 1 ≤ fixedCount π.1 := by
  have h0_fix : negInv q ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
    (negInv_fix_iff q ⟨0, by omega⟩).mpr ⟨hq, rfl⟩
  have hcomm : negInv q (π.1 ⟨0, by omega⟩) = π.1 ⟨0, by omega⟩ := by
    have h1 := Equiv.Perm.ext_iff.mp π.2 ⟨0, by omega⟩
    simp only [Equiv.Perm.coe_mul, Function.comp_apply] at h1
    rw [h0_fix] at h1
    exact h1.symm
  have hval0 : (π.1 ⟨0, by omega⟩).val = 0 := ((negInv_fix_iff q _).mp hcomm).2
  have hfix : π.1 ⟨0, by omega⟩ = ⟨0, by omega⟩ := Fin.ext hval0
  refine ⟨hfix, ?_⟩
  unfold fixedCount
  exact Finset.card_pos.mpr ⟨⟨0, by omega⟩, mem_filter.mpr ⟨mem_univ _, hfix⟩⟩

end SignedPalette

/-! ## §2. Finite Simple Graphs, Signed Graphs, Zaslavsky Switching, and `B_q`-Covers -/

section SignedGraphCovers

/-- Finite simple graph on vertex type `V`. -/
structure FinGraph (V : Type*) where
  adj : V → V → Prop
  symm : ∀ {u v}, adj u v → adj v u
  loopless : ∀ v, ¬ adj v v

/-- Signed graph `(G, s)`: underlying simple graph `G` with edge signature `s : E → Bool`
(`true` = `+1`, `false` = `-1`). -/
structure SignedGraph (V : Type*) extends FinGraph V where
  sign : ∀ {u v}, adj u v → Bool
  sign_symm : ∀ {u v} (h : adj u v), sign (symm h) = sign h

/-- Full `q`-fold DP-cover (arbitrary `S_q` matchings). -/
structure Cover {V : Type*} (G : FinGraph V) (q : ℕ) where
  trans : ∀ {u v : V}, G.adj u v → Equiv.Perm (Fin q)
  rev : ∀ {u v : V} (h : G.adj u v), trans (G.symm h) = (trans h)⁻¹

@[ext]
theorem Cover.ext {V : Type*} {G : FinGraph V} {q : ℕ} {σ₁ σ₂ : Cover G q}
    (h : ∀ {u v : V} (e : G.adj u v), σ₁.trans e = σ₂.trans e) : σ₁ = σ₂ := by
  cases σ₁; cases σ₂
  congr
  funext u v e
  exact h e

/-- Full `q`-fold **signed** DP-cover (`B_q` hyperoctahedral matchings commuting with `negInv q`). -/
structure SignedCover {V : Type*} (G : FinGraph V) (q : ℕ) where
  trans : ∀ {u v : V}, G.adj u v → SignedPerm q
  rev : ∀ {u v : V} (h : G.adj u v), (trans (G.symm h)).1 = (trans h).1⁻¹

/-- Forgetful embedding of a signed `B_q`-cover into an ordinary `S_q`-cover. -/
def SignedCover.toCover {V : Type*} {G : FinGraph V} {q : ℕ} (σ : SignedCover G q) :
    Cover G q where
  trans h := (σ.trans h).1
  rev h := σ.rev h

/-- Canonical (all-identity) cover of `G`. -/
def canonicalCover {V : Type*} (G : FinGraph V) (q : ℕ) : Cover G q where
  trans _ := 1
  rev _ := by simp

/-- Canonical signed cover of a signed graph `(G, s)`:
`+1` edges carry `1`, `-1` edges carry `negInv q`. -/
def signedCanonCover {V : Type*} (SG : SignedGraph V) (q : ℕ) : SignedCover SG.toFinGraph q where
  trans h := if SG.sign h then 1 else SignedPerm.neg q
  rev h := by
    rw [SG.sign_symm h]
    cases SG.sign h
    · simp [SignedPerm.neg, negInv_inv]
    · change (1 : Equiv.Perm (Fin q)) = (1 : Equiv.Perm (Fin q))⁻¹; simp

/-- Proper coloring for a cover `σ`. -/
def Proper {V : Type*} {G : FinGraph V} {q : ℕ} (σ : Cover G q) (c : V → Fin q) : Prop :=
  ∀ {u v : V} (h : G.adj u v), σ.trans h (c u) ≠ c v

/-- Number of proper `σ`-colorings of `G` (using `Nat.card` for instance-independence). -/
def dpCount {V : Type*} {G : FinGraph V} {q : ℕ} (σ : Cover G q) : ℕ :=
  Nat.card { c : V → Fin q // Proper σ c }

/-- Ordinary chromatic polynomial value `P(G, q)`. -/
def chromCount {V : Type*} (G : FinGraph V) (q : ℕ) : ℕ :=
  dpCount (canonicalCover G q)

/-- Zaslavsky's signed chromatic count `χ(G, s; q)`. -/
def signedChromCount {V : Type*} (SG : SignedGraph V) (q : ℕ) : ℕ :=
  dpCount (signedCanonCover SG q).toCover

/-- Classical DP color function `P_{DP}(G, q)`. -/
def dpMin {V : Type*} (G : FinGraph V) (q : ℕ) : ℕ :=
  sInf { k : ℕ | ∃ σ : Cover G q, dpCount σ = k }

/-- Classical dual DP color function `P^*_{DP}(G, q)`. -/
def dualDpMax {V : Type*} (G : FinGraph V) (q : ℕ) : ℕ :=
  sSup { k : ℕ | ∃ σ : Cover G q, dpCount σ = k }

/-- Signed (`B_q`) DP color function `P^{sgn}_{DP}(G, q)`. -/
def signedDpMin {V : Type*} (G : FinGraph V) (q : ℕ) : ℕ :=
  sInf { k : ℕ | ∃ σ : SignedCover G q, dpCount σ.toCover = k }

/-- Signed (`B_q`) dual DP color function `P^{*,sgn}_{DP}(G, q)`. -/
def signedDualDpMax {V : Type*} (G : FinGraph V) (q : ℕ) : ℕ :=
  sSup { k : ℕ | ∃ σ : SignedCover G q, dpCount σ.toCover = k }

lemma dpCount_le_card {V : Type*} [Fintype V] {G : FinGraph V} {q : ℕ} (σ : Cover G q) :
    dpCount σ ≤ q ^ Fintype.card V := by
  unfold dpCount
  have hle : Nat.card { c : V → Fin q // Proper σ c } ≤ Nat.card (V → Fin q) := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_subtype_le _
  have hcard : Nat.card (V → Fin q) = q ^ Fintype.card V := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]
  omega

lemma Cover.trans_congr {V : Type*} {G : FinGraph V} {q : ℕ} (σ : Cover G q)
    {u₁ v₁ u₂ v₂ : V} (hu : u₁ = u₂) (hv : v₁ = v₂)
    (h₁ : G.adj u₁ v₁) (h₂ : G.adj u₂ v₂) : σ.trans h₁ = σ.trans h₂ := by
  subst hu hv; rfl

/-- Gauge transformation of a cover by vertex permutations `g : V → S_q`. -/
def gaugeTransform {V : Type*} {G : FinGraph V} {q : ℕ}
    (σ : Cover G q) (g : V → Equiv.Perm (Fin q)) : Cover G q where
  trans {u v} h := g v * σ.trans h * (g u)⁻¹
  rev {u v} h := by
    rw [σ.rev h]
    group

/-- **Exact Gauge Invariance of `dpCount`** (applies identically to `S_q`, `B_q`, and `ℤ₂` switching!). -/
theorem dpCount_gaugeTransform {V : Type*} {G : FinGraph V} {q : ℕ}
    (σ : Cover G q) (g : V → Equiv.Perm (Fin q)) :
    dpCount (gaugeTransform σ g) = dpCount σ := by
  unfold dpCount
  refine Nat.card_congr ?_
  refine
    { toFun := fun c => ⟨fun v => (g v)⁻¹ (c.1 v), ?_⟩
      invFun := fun c => ⟨fun v => g v (c.1 v), ?_⟩
      left_inv := fun c => by ext v; simp
      right_inv := fun c => by ext v; simp }
  · intro u v h heq
    have hc := c.2 h
    apply hc
    change (g v * σ.trans h * (g u)⁻¹) (c.1 u) = c.1 v
    simp only [Equiv.Perm.coe_mul, Function.comp_apply]
    rw [heq]
    exact Equiv.apply_symm_apply (g v) (c.1 v)
  · intro u v h heq
    have hc := c.2 h
    apply hc
    change (g v * σ.trans h * (g u)⁻¹) (g u (c.1 u)) = g v (c.1 v) at heq
    simp only [Equiv.Perm.coe_mul, Function.comp_apply] at heq
    rw [Equiv.Perm.inv_def, Equiv.symm_apply_apply] at heq
    exact (g v).injective heq

/-- Zaslavsky vertex switching of `(G, s)` at a vertex subset `S : V → Bool`. -/
def switchGraph {V : Type*} (SG : SignedGraph V) (S : V → Bool) : SignedGraph V where
  toFinGraph := SG.toFinGraph
  sign {u v} h := xor (SG.sign h) (xor (S u) (S v))
  sign_symm {u v} h := by
    rw [SG.sign_symm h, Bool.xor_comm (S v) (S u)]

/-- **Zaslavsky Switching = Central `ℤ₂` Gauge Transformation (`signedChromCount_switch`)**:
`χ(G, s^S; q) = χ(G, s; q)` identically for every switching subset `S`. -/
theorem signedChromCount_switch {V : Type*} (SG : SignedGraph V) (S : V → Bool) (q : ℕ) :
    signedChromCount (switchGraph SG S) q = signedChromCount SG q := by
  let g : V → Equiv.Perm (Fin q) := fun v => if S v then negInv q else 1
  have hcov : ((signedCanonCover (switchGraph SG S) q).toCover : Cover SG.toFinGraph q) =
      gaugeTransform (signedCanonCover SG q).toCover g := by
    apply Cover.ext; intro u v h
    simp only [SignedCover.toCover, signedCanonCover, switchGraph, gaugeTransform, SignedPerm.neg]
    dsimp only [g]
    have h1 : (1 : SignedPerm q).1 = 1 := rfl
    have hs : ∀ b su sv : Bool,
        (if xor b (xor su sv) then (1 : SignedPerm q) else ⟨negInv q, rfl⟩).1 =
        (if sv then negInv q else 1) * (if b then (1 : SignedPerm q) else ⟨negInv q, rfl⟩).1 *
          (if su then negInv q else 1)⁻¹ := by
      intro b su sv; cases b <;> cases su <;> cases sv <;>
        simp [h1, negInv_inv, negInv_sq]
    exact hs (SG.sign h) (S u) (S v)
  change dpCount (G := SG.toFinGraph) (signedCanonCover (switchGraph SG S) q).toCover =
    dpCount (G := SG.toFinGraph) (signedCanonCover SG q).toCover
  rw [hcov, dpCount_gaugeTransform]

/-- A signed graph is **balanced** if it is switching-equivalent to the all-positive signing. -/
def IsBalanced {V : Type*} (SG : SignedGraph V) : Prop :=
  ∃ S : V → Bool, ∀ {u v} (h : SG.adj u v), (switchGraph SG S).sign h = true

/-- **Balanced Signed Graphs Equal the Ordinary Chromatic Polynomial**. -/
theorem signedChromCount_of_balanced {V : Type*} (SG : SignedGraph V)
    (hbal : IsBalanced SG) (q : ℕ) :
    signedChromCount SG q = chromCount SG.toFinGraph q := by
  obtain ⟨S, hS⟩ := hbal
  rw [← signedChromCount_switch SG S q]
  change dpCount (G := SG.toFinGraph) (signedCanonCover (switchGraph SG S) q).toCover =
    dpCount (G := SG.toFinGraph) (canonicalCover SG.toFinGraph q)
  congr 1
  apply Cover.ext; intro u v h
  simp only [SignedCover.toCover, signedCanonCover, canonicalCover, hS h, ↓reduceIte]
  rfl

/-- **Universal Sandwich Inequality**:
`P_{DP}(G, q) ≤ P^{sgn}_{DP}(G, q) ≤ χ(G, s; q) ≤ P^{*,sgn}_{DP}(G, q) ≤ P^*_{DP}(G, q)`. -/
theorem dp_signed_sandwich {V : Type*} [Fintype V] (SG : SignedGraph V) (q : ℕ) :
    dpMin SG.toFinGraph q ≤ signedDpMin SG.toFinGraph q ∧
    signedDpMin SG.toFinGraph q ≤ signedChromCount SG q ∧
    signedChromCount SG q ≤ signedDualDpMax SG.toFinGraph q ∧
    signedDualDpMax SG.toFinGraph q ≤ dualDpMax SG.toFinGraph q := by
  have hne_s : { k : ℕ | ∃ σ : SignedCover SG.toFinGraph q, dpCount σ.toCover = k }.Nonempty :=
    ⟨signedChromCount SG q, signedCanonCover SG q, rfl⟩
  have hsub : { k : ℕ | ∃ σ : SignedCover SG.toFinGraph q, dpCount σ.toCover = k } ⊆
      { k : ℕ | ∃ σ : Cover SG.toFinGraph q, dpCount σ = k } := by
    rintro k ⟨σ, rfl⟩; exact ⟨σ.toCover, rfl⟩
  have hbdd : BddAbove { k : ℕ | ∃ σ : Cover SG.toFinGraph q, dpCount σ = k } := by
    refine ⟨q ^ Fintype.card V, ?_⟩
    rintro k ⟨σ, rfl⟩
    exact dpCount_le_card σ
  refine ⟨csInf_le_csInf (OrderBot.bddBelow _) hne_s hsub,
    Nat.sInf_le ⟨signedCanonCover SG q, rfl⟩,
    le_csSup (hbdd.mono hsub) ⟨signedCanonCover SG q, rfl⟩,
    csSup_le_csSup hbdd hne_s hsub⟩

end SignedGraphCovers

/-! ## §3. Exact Cycles, Unbalanced Zaslavsky Non-Polynomiality & 4-Vertex Signed DP Disproof -/

section SignedCycles

/-- Simple cycle graph `C_L` on `Fin L` (`L ≥ 3`). -/
def cycleGraph (L : ℕ) (hL : 3 ≤ L) : FinGraph (Fin L) where
  adj u v := (u.val + 1) % L = v.val ∨ (v.val + 1) % L = u.val
  symm := Or.symm
  loopless v h := by
    have hv := v.isLt
    have hneq : (v.val + 1) % L ≠ v.val := by
      by_cases h1 : v.val + 1 < L
      · rw [Nat.mod_eq_of_lt h1]; omega
      · have h2 : v.val + 1 = L := by omega
        rw [h2, Nat.mod_self]; omega
    rcases h with h | h <;> exact hneq h

lemma cycleGraph_step {L : ℕ} (hL : 3 ≤ L) (i : Fin L) :
    (cycleGraph L hL).adj i ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩ :=
  Or.inl rfl

/-- Ordered forward edge holonomy around `C_L`: `σ_{L-1 → 0} ∘ ⋯ ∘ σ_{0 → 1}`. -/
def cyclePrefix {L : ℕ} (hL : 3 ≤ L) {q : ℕ} (σ : Cover (cycleGraph L hL) q) :
    (k : ℕ) → k ≤ L → Equiv.Perm (Fin q)
  | 0, _ => 1
  | k + 1, hk =>
    σ.trans (cycleGraph_step hL ⟨k, by omega⟩) * cyclePrefix hL σ k (by omega)

def cycleHol {L : ℕ} (hL : 3 ≤ L) {q : ℕ} (σ : Cover (cycleGraph L hL) q) : Equiv.Perm (Fin q) :=
  cyclePrefix hL σ L le_rfl

/-- Canonical twisted cover of `C_L` with identity on edges `0→1, ..., (L-2)→(L-1)` and
permutation `π` on the closing edge `(L-1)→0`. -/
def twistedCycleCover (L : ℕ) (hL : 3 ≤ L) {q : ℕ} (π : Equiv.Perm (Fin q)) :
    Cover (cycleGraph L hL) q where
  trans {u v} _ :=
    if u.val = L - 1 ∧ v.val = 0 then π
    else if u.val = 0 ∧ v.val = L - 1 then π⁻¹
    else 1
  rev {u v} _ := by
    have hLne : L - 1 ≠ 0 := by omega
    by_cases h1 : u.val = L - 1 ∧ v.val = 0
    · simp only [h1.1, h1.2, hLne, hLne.symm, and_self, ↓reduceIte]
    · by_cases h2 : u.val = 0 ∧ v.val = L - 1
      · simp only [h2.1, h2.2, hLne, hLne.symm, and_self, ↓reduceIte, inv_inv]
      · have h1' : ¬ (v.val = L - 1 ∧ u.val = 0) := fun hx => h2 ⟨hx.2, hx.1⟩
        have h2' : ¬ (v.val = 0 ∧ u.val = L - 1) := fun hx => h1 ⟨hx.2, hx.1⟩
        simp only [h1, h2, h1', h2', ↓reduceIte, inv_one]

/-- Any `π ∈ B_q` gives a valid `SignedCover` of `C_L` via `twistedCycleCover`. -/
def twistedSignedCycleCover (L : ℕ) (hL : 3 ≤ L) {q : ℕ} (π : SignedPerm q) :
    SignedCover (cycleGraph L hL) q where
  trans {u v} _ :=
    if u.val = L - 1 ∧ v.val = 0 then π
    else if u.val = 0 ∧ v.val = L - 1 then π⁻¹
    else 1
  rev {u v} _ := by
    have hLne : L - 1 ≠ 0 := by omega
    by_cases h1 : u.val = L - 1 ∧ v.val = 0
    · simp only [h1.1, h1.2, hLne, hLne.symm, and_self, ↓reduceIte]; rfl
    · by_cases h2 : u.val = 0 ∧ v.val = L - 1
      · simp only [h2.1, h2.2, hLne, hLne.symm, and_self, ↓reduceIte]
        change π.1 = (π.1⁻¹)⁻¹; simp
      · have h1' : ¬ (v.val = L - 1 ∧ u.val = 0) := fun hx => h2 ⟨hx.2, hx.1⟩
        have h2' : ¬ (v.val = 0 ∧ u.val = L - 1) := fun hx => h1 ⟨hx.2, hx.1⟩
        simp only [h1, h2, h1', h2', ↓reduceIte]
        change (1 : Equiv.Perm (Fin q)) = (1 : Equiv.Perm (Fin q))⁻¹; simp

lemma twistedSignedCycleCover_toCover (L : ℕ) (hL : 3 ≤ L) {q : ℕ} (π : SignedPerm q) :
    (twistedSignedCycleCover L hL π).toCover = twistedCycleCover L hL π.1 := by
  apply Cover.ext; intro u v h
  simp only [SignedCover.toCover, twistedSignedCycleCover, twistedCycleCover]
  split_ifs <;> rfl

/-- Gauge-fixing any cover `σ` of `C_L` along the spanning path `0 → 1 → ⋯ → L-1` turns `σ`
into `twistedCycleCover L hL (cycleHol hL σ)`! -/
theorem gauge_fix_cycle {L : ℕ} (hL : 3 ≤ L) {q : ℕ} (σ : Cover (cycleGraph L hL) q) :
    gaugeTransform σ (fun v => (cyclePrefix hL σ v.val (le_of_lt v.isLt))⁻¹) =
      twistedCycleCover L hL (cycleHol hL σ) := by
  apply Cover.ext; intro u v h
  change (cyclePrefix hL σ v.val _)⁻¹ * σ.trans h *
      ((cyclePrefix hL σ u.val _)⁻¹)⁻¹ = _
  rw [inv_inv]
  have hstep_lt : ∀ (k : ℕ) (hk : k + 1 < L) (he : (cycleGraph L hL).adj ⟨k, by omega⟩ ⟨k + 1, hk⟩),
      (cyclePrefix hL σ (k + 1) (le_of_lt hk))⁻¹ * σ.trans he *
        cyclePrefix hL σ k (by omega) = 1 := by
    intro k hk he
    have htrans : σ.trans he = σ.trans (cycleGraph_step hL ⟨k, by omega⟩) :=
      σ.trans_congr rfl (Fin.ext (Nat.mod_eq_of_lt hk).symm) he (cycleGraph_step hL ⟨k, by omega⟩)
    simp only [cyclePrefix, htrans]
    group
  have hstep_wrap : ∀ (he : (cycleGraph L hL).adj ⟨L - 1, by omega⟩ ⟨0, by omega⟩),
      (cyclePrefix hL σ 0 (Nat.zero_le L))⁻¹ * σ.trans he *
        cyclePrefix hL σ (L - 1) (by omega) = cycleHol hL σ := by
    intro he
    unfold cycleHol
    have hmod : (L - 1 + 1) % L = 0 := by rw [show L - 1 + 1 = L by omega, Nat.mod_self]
    have hpref : cyclePrefix hL σ L le_rfl =
        σ.trans (cycleGraph_step hL ⟨L - 1, by omega⟩) * cyclePrefix hL σ (L - 1) (by omega) := by
      cases L with
      | zero => omega
      | succ m => rfl
    rw [hpref]
    simp only [cyclePrefix, inv_one, one_mul]
    have htrans : σ.trans he = σ.trans (cycleGraph_step hL ⟨L - 1, by omega⟩) :=
      σ.trans_congr rfl (Fin.ext hmod.symm) he (cycleGraph_step hL ⟨L - 1, by omega⟩)
    rw [htrans]
  have hu_lt := u.isLt; have hv_lt := v.isLt
  have hLne : L - 1 ≠ 0 := by omega
  rcases h with hfwd | hbwd
  · by_cases hu : u.val = L - 1
    · have hv : v.val = 0 := by
        have h1 : (u.val + 1) % L = 0 := by rw [hu, show L - 1 + 1 = L by omega, Nat.mod_self]
        omega
      simp only [twistedCycleCover, hu, hv, and_self, ↓reduceIte]
      have hhe : (cycleGraph L hL).adj ⟨L - 1, by omega⟩ ⟨0, by omega⟩ :=
        Or.inl (by rw [show L - 1 + 1 = L by omega, Nat.mod_self])
      have htr : σ.trans (Or.inl hfwd) = σ.trans hhe :=
        σ.trans_congr (Fin.ext hu) (Fin.ext hv) (Or.inl hfwd) hhe
      rw [htr]
      exact hstep_wrap hhe
    · have hv : v.val = u.val + 1 := by
        rw [Nat.mod_eq_of_lt (by omega)] at hfwd; exact hfwd.symm
      have h1 : ¬ (u.val = L - 1 ∧ v.val = 0) := by omega
      have h2 : ¬ (u.val = 0 ∧ v.val = L - 1) := by omega
      simp only [twistedCycleCover, h1, h2, ↓reduceIte]
      have hlt : u.val + 1 < L := by omega
      have hhe : (cycleGraph L hL).adj ⟨u.val, hu_lt⟩ ⟨u.val + 1, hlt⟩ :=
        Or.inl (by show (u.val + 1) % L = u.val + 1; exact Nat.mod_eq_of_lt hlt)
      have htr : σ.trans (Or.inl hfwd) = σ.trans hhe :=
        σ.trans_congr rfl (Fin.ext hv) (Or.inl hfwd) hhe
      have hpv : cyclePrefix hL σ v.val (le_of_lt hv_lt) = cyclePrefix hL σ (u.val + 1) (by omega) := by
        simp [hv]
      rw [htr, hpv]
      exact hstep_lt u.val (by omega) hhe
  · by_cases hv : v.val = L - 1
    · have hu : u.val = 0 := by
        have h1 : (v.val + 1) % L = 0 := by rw [hv, show L - 1 + 1 = L by omega, Nat.mod_self]
        omega
      simp only [twistedCycleCover, hu, hv, hLne, hLne.symm, and_self, ↓reduceIte]
      have hhe : (cycleGraph L hL).adj ⟨L - 1, by omega⟩ ⟨0, by omega⟩ :=
        Or.inl (by rw [show L - 1 + 1 = L by omega, Nat.mod_self])
      have hrev := σ.rev (Or.inl hbwd)
      have htr : σ.trans (Or.inl hbwd) = σ.trans hhe :=
        σ.trans_congr (Fin.ext hv) (Fin.ext hu) (Or.inl hbwd) hhe
      rw [hrev, htr]
      have hwrap := hstep_wrap hhe
      have hinv := congrArg Inv.inv hwrap
      rw [← hinv]; group
    · have hu : u.val = v.val + 1 := by
        rw [Nat.mod_eq_of_lt (by omega)] at hbwd; exact hbwd.symm
      have h1 : ¬ (u.val = L - 1 ∧ v.val = 0) := by omega
      have h2 : ¬ (u.val = 0 ∧ v.val = L - 1) := by omega
      simp only [twistedCycleCover, h1, h2, ↓reduceIte]
      have hltv : v.val + 1 < L := by omega
      have hhe : (cycleGraph L hL).adj ⟨v.val, hv_lt⟩ ⟨v.val + 1, hltv⟩ :=
        Or.inl (by show (v.val + 1) % L = v.val + 1; exact Nat.mod_eq_of_lt hltv)
      have hrev := σ.rev (Or.inl hbwd)
      have htr : σ.trans (Or.inl hbwd) = σ.trans hhe :=
        σ.trans_congr rfl (Fin.ext hu) (Or.inl hbwd) hhe
      have hpu : cyclePrefix hL σ u.val (le_of_lt hu_lt) = cyclePrefix hL σ (v.val + 1) (by omega) := by
        simp [hu]
      rw [hrev, htr, hpu]
      have hlt := hstep_lt v.val (by omega) hhe
      have hcalc : (cyclePrefix hL σ v.val (le_of_lt hv_lt))⁻¹ * (σ.trans hhe)⁻¹ *
          cyclePrefix hL σ (v.val + 1) (by omega) =
          ((cyclePrefix hL σ (v.val + 1) (by omega))⁻¹ * σ.trans hhe *
            cyclePrefix hL σ v.val (le_of_lt hv_lt))⁻¹ := by group
      rw [hcalc, hlt, inv_one]

/-- Path-coloring recurrence: number of proper `q`-colorings of a path of `k` edges from fixed
start color `a` to fixed end color `b`. -/
def pathCounts (q : ℕ) : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | k + 1 =>
    let (d, o) := pathCounts q k
    (((q : ℤ) - 1) * o, d + ((q : ℤ) - 2) * o)

lemma pathCounts_diff (q k : ℕ) :
    (pathCounts q k).1 - (pathCounts q k).2 = (-1 : ℤ) ^ k := by
  induction k with
  | zero => simp [pathCounts]
  | succ k ih =>
    simp only [pathCounts, pow_succ]
    linarith

lemma pathCounts_total (q k : ℕ) :
    (pathCounts q k).1 + ((q : ℤ) - 1) * (pathCounts q k).2 = ((q : ℤ) - 1) ^ k := by
  induction k with
  | zero => simp [pathCounts]
  | succ k ih =>
    simp only [pathCounts, pow_succ]
    nlinarith

/-- Number of sequences `x : Fin (k + 1) → Fin q` with `x 0 = a`, `x k = b`, and `x i ≠ x (i+1)`. -/
def pathCard (q k : ℕ) (a b : Fin q) : ℕ :=
  Nat.card { x : Fin (k + 1) → Fin q //
    x 0 = a ∧ x ⟨k, Nat.lt_succ_self k⟩ = b ∧
    ∀ i : Fin k, x ⟨i.val, by omega⟩ ≠ x ⟨i.val + 1, by omega⟩ }

lemma pathCard_eq (q k : ℕ) (a b : Fin q) :
    (pathCard q k a b : ℤ) = if a = b then (pathCounts q k).1 else (pathCounts q k).2 := by
  induction k generalizing b with
  | zero =>
    unfold pathCard pathCounts
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte]
      have h1 : Nat.card { x : Fin 1 → Fin q //
          x 0 = a ∧ x ⟨0, by omega⟩ = a ∧
          ∀ i : Fin 0, x ⟨i.val, by omega⟩ ≠ x ⟨i.val + 1, by omega⟩ } = 1 := by
        rw [Nat.card_eq_one_iff_unique]
        refine ⟨⟨fun ⟨x, hx0, _, _⟩ ⟨y, hy0, _, _⟩ => ?_⟩,
                ⟨⟨fun _ => a, rfl, rfl, fun i => Fin.elim0 i⟩⟩⟩
        apply Subtype.ext; funext i; fin_cases i; exact hx0.trans hy0.symm
      exact_mod_cast h1
    · simp only [hab, ↓reduceIte]
      have h0 : Nat.card { x : Fin 1 → Fin q //
          x 0 = a ∧ x ⟨0, by omega⟩ = b ∧
          ∀ i : Fin 0, x ⟨i.val, by omega⟩ ≠ x ⟨i.val + 1, by omega⟩ } = 0 := by
        rw [Nat.card_eq_zero]
        exact Or.inl ⟨fun ⟨x, hx0, hxk, _⟩ => hab (hx0.symm.trans hxk)⟩
      exact_mod_cast h0
  | succ k ih =>
    have hsplit : pathCard q (k + 1) a b =
        ∑ c ∈ Finset.univ.filter (fun c : Fin q => c ≠ b), pathCard q k a c := by
      unfold pathCard
      let f : { x : Fin (k + 2) → Fin q //
          x 0 = a ∧ x ⟨k + 1, by omega⟩ = b ∧
          ∀ i : Fin (k + 1), x ⟨i.val, by omega⟩ ≠ x ⟨i.val + 1, by omega⟩ } ≃
          Σ c : { c : Fin q // c ≠ b },
            { y : Fin (k + 1) → Fin q //
              y 0 = a ∧ y ⟨k, by omega⟩ = c.1 ∧
              ∀ i : Fin k, y ⟨i.val, by omega⟩ ≠ y ⟨i.val + 1, by omega⟩ } :=
        { toFun := fun ⟨x, hx0, hxl, hstep⟩ =>
            ⟨⟨x ⟨k, by omega⟩, by
                have hst := hstep ⟨k, by omega⟩
                rwa [hxl] at hst⟩,
             ⟨fun j => x ⟨j.val, by omega⟩, hx0, rfl, fun i => hstep ⟨i.val, by omega⟩⟩⟩
          invFun := fun ⟨⟨c, hc⟩, ⟨y, hy0, hyl, hstep⟩⟩ =>
            ⟨fun j => if hj : j.val < k + 1 then y ⟨j.val, hj⟩ else b,
             by simp [hy0],
             by simp,
             fun i => by
               have hilt := i.isLt
               by_cases hi : i.val < k
               · have hi1 : i.val + 1 < k + 1 := by omega
                 have hi0 : i.val < k + 1 := by omega
                 simp only [hi0, hi1, ↓reduceDIte]
                 exact hstep ⟨i.val, hi⟩
               · have hik : i.val = k := by omega
                 have hi0 : i.val < k + 1 := by omega
                 have hi1 : ¬ (i.val + 1 < k + 1) := by omega
                 simp only [hi0, hi1, ↓reduceDIte]
                 have hyeq : y ⟨i.val, hi0⟩ = y ⟨k, by omega⟩ := by congr 1; exact Fin.ext hik
                 rw [hyeq, hyl]; exact hc⟩
          left_inv := fun ⟨x, hx0, hxl, hstep⟩ => by
            apply Subtype.ext; funext j
            have hjlt := j.isLt
            by_cases hj : j.val < k + 1
            · change (if h : j.val < k + 1 then x ⟨j.val, by omega⟩ else b) = x j
              simp only [hj, ↓reduceDIte]
            · change (if h : j.val < k + 1 then x ⟨j.val, by omega⟩ else b) = x j
              have hjeq : j = ⟨k + 1, by omega⟩ := Fin.ext (show j.val = k + 1 by omega)
              simp only [hj, ↓reduceDIte]
              rw [hjeq, hxl]
          right_inv := fun ⟨⟨c, hc⟩, ⟨y, hy0, hyl, hstep⟩⟩ => by
            cases hyl
            have hfst : (if h : k < k + 1 then y ⟨k, h⟩ else b) = y ⟨k, by omega⟩ := by
              simp
            refine Sigma.ext (Subtype.ext hfst) ?_
            exact (Subtype.heq_iff_coe_eq (fun z => by dsimp only; rw [hfst])).mpr
              (_root_.funext fun j => by simp [j.isLt]) }
      rw [Nat.card_congr f, Nat.card_eq_fintype_card, Fintype.card_sigma]
      have hcard_eq : ∀ c : { c : Fin q // c ≠ b },
          Fintype.card { y : Fin (k + 1) → Fin q //
              y 0 = a ∧ y ⟨k, by omega⟩ = c.1 ∧
              ∀ i : Fin k, y ⟨i.val, by omega⟩ ≠ y ⟨i.val + 1, by omega⟩ } =
          Nat.card { y : Fin (k + 1) → Fin q //
              y 0 = a ∧ y ⟨k, by omega⟩ = c.1 ∧
              ∀ i : Fin k, y ⟨i.val, by omega⟩ ≠ y ⟨i.val + 1, by omega⟩ } := fun _ =>
        (Nat.card_eq_fintype_card).symm
      simp_rw [hcard_eq]
      exact (Finset.sum_subtype (Finset.univ.filter fun c : Fin q => c ≠ b)
        (fun c => by simp)
        (fun c => Nat.card { y : Fin (k + 1) → Fin q //
          y 0 = a ∧ y ⟨k, by omega⟩ = c ∧
          ∀ i : Fin k, y ⟨i.val, by omega⟩ ≠ y ⟨i.val + 1, by omega⟩ })).symm
    rw [hsplit, Nat.cast_sum]
    have hsum : ∑ c ∈ Finset.univ.filter (fun c : Fin q => c ≠ b), (pathCard q k a c : ℤ) =
        ∑ c ∈ Finset.univ.filter (fun c : Fin q => c ≠ b),
          (if a = c then (pathCounts q k).1 else (pathCounts q k).2) :=
      Finset.sum_congr rfl fun c _ => ih c
    rw [hsum]
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte, pathCounts]
      have hall : ∀ c ∈ Finset.univ.filter (fun c : Fin q => c ≠ a),
          (if a = c then (pathCounts q k).1 else (pathCounts q k).2) = (pathCounts q k).2 := by
        intro c hc
        have hne : c ≠ a := (mem_filter.mp hc).2
        simp [hne.symm]
      rw [Finset.sum_congr rfl hall, Finset.sum_const, nsmul_eq_mul]
      have hcard : (Finset.univ.filter (fun c : Fin q => c ≠ a)).card = q - 1 := by
        have h1 : (Finset.univ.filter (fun c : Fin q => c ≠ a)) = Finset.univ.erase a := by
          ext c; simp
        rw [h1, Finset.card_erase_of_mem (mem_univ a), Finset.card_univ, Fintype.card_fin]
      rw [hcard]
      have hq1 : 1 ≤ q := Nat.pos_of_ne_zero (fun h0 => Fin.elim0 (h0 ▸ a))
      rw [Nat.cast_sub hq1, Nat.cast_one]
    · simp only [hab, ↓reduceIte, pathCounts]
      have hmem : a ∈ Finset.univ.filter (fun c : Fin q => c ≠ b) :=
        mem_filter.mpr ⟨mem_univ a, hab⟩
      rw [← Finset.add_sum_erase _ _ hmem]
      simp only [↓reduceIte]
      have hrest : ∀ c ∈ (Finset.univ.filter (fun c : Fin q => c ≠ b)).erase a,
          (if a = c then (pathCounts q k).1 else (pathCounts q k).2) = (pathCounts q k).2 := by
        intro c hc
        have hne : c ≠ a := (mem_erase.mp hc).1
        simp [hne.symm]
      rw [Finset.sum_congr rfl hrest, Finset.sum_const, nsmul_eq_mul]
      have hcard : ((Finset.univ.filter (fun c : Fin q => c ≠ b)).erase a).card = q - 2 := by
        have h1 : (Finset.univ.filter (fun c : Fin q => c ≠ b)) = Finset.univ.erase b := by
          ext c; simp
        rw [h1, Finset.card_erase_of_mem (mem_erase.mpr ⟨hab, mem_univ a⟩),
          Finset.card_erase_of_mem (mem_univ b), Finset.card_univ, Fintype.card_fin]
        omega
      rw [hcard]
      have hq2 : 2 ≤ q := by
        have h1 : ({a, b} : Finset (Fin q)).card ≤ (Finset.univ : Finset (Fin q)).card :=
          Finset.card_le_univ _
        rw [Finset.card_pair hab, Finset.card_univ, Fintype.card_fin] at h1; exact h1
      rw [Nat.cast_sub hq2, Nat.cast_ofNat]

/-- **Exact Closed-Form Formula for ANY `q`-Cover of ANY Cycle `C_L` (`L ≥ 3`)**:
`(dpCount σ : ℤ) = (q - 1)^L + (-1)^L * (fixedCount (cycleHol hL σ) - 1)`! -/
theorem dpCount_cycle_exact {L : ℕ} (hL : 3 ≤ L) {q : ℕ} (σ : Cover (cycleGraph L hL) q) :
    (dpCount σ : ℤ) = ((q : ℤ) - 1) ^ L + (-1 : ℤ) ^ L * ((fixedCount (cycleHol hL σ) : ℤ) - 1) := by
  rw [← dpCount_gaugeTransform σ (fun v => (cyclePrefix hL σ v.val (le_of_lt v.isLt))⁻¹),
      gauge_fix_cycle hL σ]
  set π := cycleHol hL σ
  have hLne : L - 1 ≠ 0 := by omega
  have hcount : dpCount (twistedCycleCover L hL π) =
      ∑ a : Fin q, ∑ b ∈ Finset.univ.filter (fun b : Fin q => π b ≠ a), pathCard q (L - 1) a b := by
    unfold dpCount pathCard
    let e : { c : Fin L → Fin q // Proper (twistedCycleCover L hL π) c } ≃
        Σ (a : Fin q) (b : { b : Fin q // π b ≠ a }),
          { x : Fin (L - 1 + 1) → Fin q //
            x 0 = a ∧ x ⟨L - 1, by omega⟩ = b.1 ∧
            ∀ i : Fin (L - 1), x ⟨i.val, by omega⟩ ≠ x ⟨i.val + 1, by omega⟩ } :=
      { toFun := fun ⟨c, hc⟩ =>
          ⟨c ⟨0, by omega⟩,
           ⟨c ⟨L - 1, by omega⟩, by
              have hstep : (cycleGraph L hL).adj ⟨L - 1, by omega⟩ ⟨0, by omega⟩ :=
                Or.inl (by rw [show L - 1 + 1 = L by omega, Nat.mod_self])
              have hwrap := hc hstep
              simpa [twistedCycleCover] using hwrap⟩,
           ⟨fun j => c ⟨j.val, by omega⟩, rfl, rfl, fun i => by
              have hilt := i.isLt
              have hilt1 : i.val + 1 < L := by omega
              have hstep : (cycleGraph L hL).adj ⟨i.val, by omega⟩ ⟨i.val + 1, hilt1⟩ :=
                Or.inl (by show (i.val + 1) % L = i.val + 1; exact Nat.mod_eq_of_lt hilt1)
              have hst := hc hstep
              have hne1 : ¬ (i.val = L - 1 ∧ i.val + 1 = 0) := by omega
              have hne2 : ¬ (i.val = 0 ∧ i.val + 1 = L - 1) := by omega
              simpa [twistedCycleCover, hne1, hne2] using hst⟩⟩
        invFun := fun ⟨a, ⟨b, hba⟩, ⟨x, hx0, hxl, hstep⟩⟩ =>
          ⟨fun j => x ⟨j.val, by omega⟩, fun {u v} huv => by
            have hu_lt := u.isLt; have hv_lt := v.isLt
            rcases huv with hfwd | hbwd
            · by_cases hu : u.val = L - 1
              · have hv : v.val = 0 := by
                  have h1 : (u.val + 1) % L = 0 := by rw [hu, show L - 1 + 1 = L by omega, Nat.mod_self]
                  omega
                change (if u.val = L - 1 ∧ v.val = 0 then π else if u.val = 0 ∧ v.val = L - 1 then π⁻¹ else 1)
                  (x ⟨u.val, by omega⟩) ≠ x ⟨v.val, by omega⟩
                simp only [hu, hv, and_self, ↓reduceIte]
                change π (x ⟨L - 1, by omega⟩) ≠ x 0
                rw [hxl, hx0]; exact hba
              · have hv : v.val = u.val + 1 := by
                  rw [Nat.mod_eq_of_lt (by omega)] at hfwd; exact hfwd.symm
                have h1 : ¬ (u.val = L - 1 ∧ v.val = 0) := by omega
                have h2 : ¬ (u.val = 0 ∧ v.val = L - 1) := by omega
                change (if u.val = L - 1 ∧ v.val = 0 then π else if u.val = 0 ∧ v.val = L - 1 then π⁻¹ else 1)
                  (x ⟨u.val, by omega⟩) ≠ x ⟨v.val, by omega⟩
                simp only [h1, h2, ↓reduceIte, Equiv.Perm.coe_one, id_eq]
                have hv' : (⟨v.val, by omega⟩ : Fin (L - 1 + 1)) = ⟨u.val + 1, by omega⟩ := Fin.ext hv
                rw [hv']; exact hstep ⟨u.val, by omega⟩
            · by_cases hv : v.val = L - 1
              · have hu : u.val = 0 := by
                  have h1 : (v.val + 1) % L = 0 := by rw [hv, show L - 1 + 1 = L by omega, Nat.mod_self]
                  omega
                change (if u.val = L - 1 ∧ v.val = 0 then π else if u.val = 0 ∧ v.val = L - 1 then π⁻¹ else 1)
                  (x ⟨u.val, by omega⟩) ≠ x ⟨v.val, by omega⟩
                simp only [hu, hv, hLne, hLne.symm, and_self, ↓reduceIte]
                change π⁻¹ (x 0) ≠ x ⟨L - 1, by omega⟩
                rw [hx0, hxl]
                intro hinv
                have h1' := congrArg π hinv
                rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h1'
                exact hba h1'.symm
              · have hu : u.val = v.val + 1 := by
                  rw [Nat.mod_eq_of_lt (by omega)] at hbwd; exact hbwd.symm
                have h1 : ¬ (u.val = L - 1 ∧ v.val = 0) := by omega
                have h2 : ¬ (u.val = 0 ∧ v.val = L - 1) := by omega
                change (if u.val = L - 1 ∧ v.val = 0 then π else if u.val = 0 ∧ v.val = L - 1 then π⁻¹ else 1)
                  (x ⟨u.val, by omega⟩) ≠ x ⟨v.val, by omega⟩
                simp only [h1, h2, ↓reduceIte, Equiv.Perm.coe_one, id_eq]
                have hu' : (⟨u.val, by omega⟩ : Fin (L - 1 + 1)) = ⟨v.val + 1, by omega⟩ := Fin.ext hu
                rw [hu']; exact (hstep ⟨v.val, by omega⟩).symm⟩
        left_inv := fun ⟨c, hc⟩ => by apply Subtype.ext; funext j; rfl
        right_inv := fun ⟨a, ⟨b, hba⟩, ⟨x, hx0, hxl, hstep⟩⟩ => by
          cases hx0
          refine Sigma.ext rfl ?_
          cases hxl
          refine heq_of_eq (Sigma.ext rfl ?_)
          refine heq_of_eq (Subtype.ext (funext fun j => rfl)) }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fintype.card_sigma]
    have hcard_eq : ∀ b : { b : Fin q // π b ≠ a },
        Fintype.card { x : Fin (L - 1 + 1) → Fin q //
            x 0 = a ∧ x ⟨L - 1, by omega⟩ = b.1 ∧
            ∀ i : Fin (L - 1), x ⟨i.val, by omega⟩ ≠ x ⟨i.val + 1, by omega⟩ } =
        Nat.card { x : Fin (L - 1 + 1) → Fin q //
            x 0 = a ∧ x ⟨L - 1, by omega⟩ = b.1 ∧
            ∀ i : Fin (L - 1), x ⟨i.val, by omega⟩ ≠ x ⟨i.val + 1, by omega⟩ } := fun _ =>
      (Nat.card_eq_fintype_card).symm
    simp_rw [hcard_eq]
    exact (Finset.sum_subtype (Finset.univ.filter fun b : Fin q => π b ≠ a)
      (fun b => by simp)
      (fun b => Nat.card { x : Fin (L - 1 + 1) → Fin q //
        x 0 = a ∧ x ⟨L - 1, by omega⟩ = b ∧
        ∀ i : Fin (L - 1), x ⟨i.val, by omega⟩ ≠ x ⟨i.val + 1, by omega⟩ })).symm
  rw [hcount, Nat.cast_sum]
  have hinner : ∀ a : Fin q,
      (∑ b ∈ Finset.univ.filter (fun b : Fin q => π b ≠ a), (pathCard q (L - 1) a b : ℤ)) =
        (pathCounts q (L - 1)).1 + ((q : ℤ) - 1) * (pathCounts q (L - 1)).2 -
        (if π a = a then (pathCounts q (L - 1)).1 else (pathCounts q (L - 1)).2) := by
    intro a
    rw [Finset.sum_congr rfl (fun b _ => pathCard_eq q (L - 1) a b)]
    have hfull : ∑ b : Fin q, (if a = b then (pathCounts q (L - 1)).1 else (pathCounts q (L - 1)).2) =
        (pathCounts q (L - 1)).1 + ((q : ℤ) - 1) * (pathCounts q (L - 1)).2 := by
      rw [← Finset.add_sum_erase _ _ (mem_univ a)]
      simp only [↓reduceIte]
      have hrest : ∀ b ∈ Finset.univ.erase a,
          (if a = b then (pathCounts q (L - 1)).1 else (pathCounts q (L - 1)).2) =
            (pathCounts q (L - 1)).2 := by
        intro b hb; simp [(mem_erase.mp hb).1.symm]
      rw [Finset.sum_congr rfl hrest, Finset.sum_const, nsmul_eq_mul,
        Finset.card_erase_of_mem (mem_univ a), Finset.card_univ, Fintype.card_fin]
      have hq1 : 1 ≤ q := Nat.pos_of_ne_zero (fun h0 => Fin.elim0 (h0 ▸ a))
      rw [Nat.cast_sub hq1, Nat.cast_one]
    have hfilt : Finset.univ.filter (fun b : Fin q => π b ≠ a) = Finset.univ.erase (π⁻¹ a) := by
      ext b
      simp only [mem_filter, mem_univ, true_and, mem_erase, ne_eq, and_true]
      constructor
      · intro h heq
        apply h; rw [heq, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
      · intro h heq
        apply h
        have h1 := congrArg (fun z => π⁻¹ z) heq
        rw [Equiv.Perm.inv_def, Equiv.symm_apply_apply] at h1
        exact h1
    rw [hfilt]
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun b : Fin q => if a = b then (pathCounts q (L - 1)).1 else (pathCounts q (L - 1)).2)
      (mem_univ (π⁻¹ a))
    have hiff : a = π⁻¹ a ↔ π a = a := by
      constructor
      · intro h
        have h1 := congrArg π h
        rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h1
        exact h1
      · intro h
        have h1 := congrArg (fun z => π⁻¹ z) h
        rw [Equiv.Perm.inv_def, Equiv.symm_apply_apply] at h1
        exact h1
    have hite : (if a = π⁻¹ a then (pathCounts q (L - 1)).1 else (pathCounts q (L - 1)).2) =
        (if π a = a then (pathCounts q (L - 1)).1 else (pathCounts q (L - 1)).2) := by
      split_ifs with h1 h2 h2
      · rfl
      · exact False.elim (h2 (hiff.mp h1))
      · exact False.elim (h1 (hiff.mpr h2))
      · rfl
    linarith
  have hsum_cast :
      ∑ a : Fin q, ((∑ b ∈ Finset.univ.filter (fun b : Fin q => π b ≠ a), pathCard q (L - 1) a b : ℕ) : ℤ) =
      ∑ a : Fin q,
        ((pathCounts q (L - 1)).1 + ((q : ℤ) - 1) * (pathCounts q (L - 1)).2 -
          (if π a = a then (pathCounts q (L - 1)).1 else (pathCounts q (L - 1)).2)) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Nat.cast_sum, hinner a]
  rw [hsum_cast]
  have htot := pathCounts_total q (L - 1)
  have hdiff := pathCounts_diff q (L - 1)
  have hite_split : ∀ a : Fin q,
      (if π a = a then (pathCounts q (L - 1)).1 else (pathCounts q (L - 1)).2) =
        (pathCounts q (L - 1)).2 + (if π a = a then (-1 : ℤ) ^ (L - 1) else 0) := by
    intro a
    by_cases h : π a = a
    · simp only [h, ↓reduceIte]; linarith
    · simp only [h, ↓reduceIte, add_zero]
  have hrew :
      ∑ a : Fin q,
        ((pathCounts q (L - 1)).1 + ((q : ℤ) - 1) * (pathCounts q (L - 1)).2 -
          (if π a = a then (pathCounts q (L - 1)).1 else (pathCounts q (L - 1)).2)) =
      ∑ a : Fin q,
        (((q : ℤ) - 1) ^ (L - 1) -
          ((pathCounts q (L - 1)).2 + (if π a = a then (-1 : ℤ) ^ (L - 1) else 0))) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [htot, hite_split a]
  rw [hrew]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul,
      Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  change (q : ℤ) * ((q : ℤ) - 1) ^ (L - 1) -
      ((q : ℤ) * (pathCounts q (L - 1)).2 + (fixedCount π : ℤ) * (-1 : ℤ) ^ (L - 1)) = _
  have hqO : (q : ℤ) * (pathCounts q (L - 1)).2 =
      ((q : ℤ) - 1) ^ (L - 1) - (-1 : ℤ) ^ (L - 1) := by linarith
  have hL_eq : L = (L - 1) + 1 := by omega
  have hpow1 : ((q : ℤ) - 1) ^ L = ((q : ℤ) - 1) ^ (L - 1) * ((q : ℤ) - 1) := by
    conv_lhs => rw [hL_eq, pow_succ]
  have hpow2 : (-1 : ℤ) ^ L = -((-1 : ℤ) ^ (L - 1)) := by
    conv_lhs => rw [hL_eq, pow_succ]
    ring
  rw [hqO, hpow1, hpow2]
  ring

/-- The unbalanced (all-positive except one negative edge `(L-1)→0`) signed cycle `(C_L, -)`. -/
def unbalancedCycle (L : ℕ) (hL : 3 ≤ L) : SignedGraph (Fin L) where
  toFinGraph := cycleGraph L hL
  sign {u v} _ := !((u.val = L - 1 ∧ v.val = 0) ∨ (u.val = 0 ∧ v.val = L - 1))
  sign_symm {u v} _ := by
    have hLne : L - 1 ≠ 0 := by omega
    by_cases h1 : u.val = L - 1 ∧ v.val = 0
    · simp only [h1.1, h1.2, hLne, hLne.symm, and_self, or_false, false_or]
    · by_cases h2 : u.val = 0 ∧ v.val = L - 1
      · simp only [h2.1, h2.2, hLne, hLne.symm, and_self, or_false, false_or]
      · have h1' : ¬ (v.val = L - 1 ∧ u.val = 0) := fun hx => h2 ⟨hx.2, hx.1⟩
        have h2' : ¬ (v.val = 0 ∧ u.val = L - 1) := fun hx => h1 ⟨hx.2, hx.1⟩
        simp only [h1, h2, h1', h2', or_self]

lemma signedCanonCover_unbalancedCycle (L : ℕ) (hL : 3 ≤ L) (q : ℕ) :
    ((signedCanonCover (unbalancedCycle L hL) q).toCover : Cover (cycleGraph L hL) q) =
      twistedCycleCover L hL (negInv q) := by
  apply Cover.ext; intro u v h
  have hLne : L - 1 ≠ 0 := by omega
  simp only [SignedCover.toCover, signedCanonCover, unbalancedCycle, twistedCycleCover,
    SignedPerm.neg]
  by_cases h1 : u.val = L - 1 ∧ v.val = 0
  · simp only [h1.1, h1.2, hLne, hLne.symm, and_self, or_false, decide_true,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  · by_cases h2 : u.val = 0 ∧ v.val = L - 1
    · simp only [h2.1, h2.2, hLne, hLne.symm, and_self, false_or, decide_true,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte, negInv_inv]
    · simp only [h1, h2, or_self, decide_false, Bool.not_false, ↓reduceIte]; rfl

lemma cycleHol_twistedCycleCover (L : ℕ) (hL : 3 ≤ L) {q : ℕ} (π : Equiv.Perm (Fin q)) :
    cycleHol hL (twistedCycleCover L hL π) = π := by
  have hpref : ∀ (k : ℕ) (hk : k < L),
      cyclePrefix hL (twistedCycleCover L hL π) k (le_of_lt hk) = 1 := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      have hprev := ih (by omega)
      change (twistedCycleCover L hL π).trans (cycleGraph_step hL ⟨k, by omega⟩) *
        cyclePrefix hL (twistedCycleCover L hL π) k (by omega) = 1
      rw [hprev, mul_one]
      have h1 : ¬ (k = L - 1 ∧ (k + 1) % L = 0) := by omega
      have h2 : ¬ (k = 0 ∧ (k + 1) % L = L - 1) := by
        rw [Nat.mod_eq_of_lt hk]; omega
      simp only [twistedCycleCover, h1, h2, ↓reduceIte]
  unfold cycleHol
  cases L with
  | zero => omega
  | succ m =>
    have hprev := hpref m (by omega)
    change (twistedCycleCover (m + 1) hL π).trans (cycleGraph_step hL ⟨m, by omega⟩) *
      cyclePrefix hL (twistedCycleCover (m + 1) hL π) m (by omega) = π
    rw [hprev, mul_one]
    have h1 : m = m + 1 - 1 ∧ (m + 1) % (m + 1) = 0 := ⟨by omega, Nat.mod_self _⟩
    change (if m = m + 1 - 1 ∧ (m + 1) % (m + 1) = 0 then π else _) = π
    split_ifs
    rfl

/-- **Exact Zaslavsky Chromatic Formula for Every Unbalanced Signed Cycle `(C_L, -)`**:
`χ(C_L, -; q) = (q - 1)^L + (-1)^L * ((q % 2) - 1)`! -/
theorem signedChromCount_unbalancedCycle (L : ℕ) (hL : 3 ≤ L) (q : ℕ) :
    (signedChromCount (unbalancedCycle L hL) q : ℤ) =
      ((q : ℤ) - 1) ^ L + (-1 : ℤ) ^ L * (((q % 2 : ℕ) : ℤ) - 1) := by
  change (dpCount (G := cycleGraph L hL) (signedCanonCover (unbalancedCycle L hL) q).toCover : ℤ) = _
  rw [signedCanonCover_unbalancedCycle, dpCount_cycle_exact hL, cycleHol_twistedCycleCover,
      fixedCount_negInv]

/-- **Exact Signed DP Color Function of Every Even Cycle `C_{2r}` (`L ≥ 4` even)**:
- On even `q`: `signedDpMin (cycleGraph L) q = (q - 1)^L - 1`,
- On odd `q`: `signedDpMin (cycleGraph L) q = (q - 1)^L`. -/
theorem signedDpMin_evenCycle_exact {L : ℕ} (hL : 4 ≤ L) (heven : Even L) (q : ℕ) :
    (signedDpMin (cycleGraph L (by omega)) q : ℤ) =
      ((q : ℤ) - 1) ^ L + (((q % 2 : ℕ) : ℤ) - 1) := by
  have hneg1 : (-1 : ℤ) ^ L = 1 := heven.neg_one_pow
  have hhol_signed : ∀ (σ : SignedCover (cycleGraph L (by omega)) q),
      ∃ τ : SignedPerm q, τ.1 = cycleHol (by omega) σ.toCover := by
    intro σ
    have hpref : ∀ (k : ℕ) (hk : k ≤ L),
        ∃ τ : SignedPerm q, τ.1 = cyclePrefix (by omega) σ.toCover k hk := by
      intro k hk
      induction k with
      | zero => exact ⟨1, rfl⟩
      | succ k ih =>
        obtain ⟨τ, hτ⟩ := ih (by omega)
        refine ⟨σ.trans (cycleGraph_step (by omega) ⟨k, by omega⟩) * τ, ?_⟩
        change (σ.trans _).1 * τ.1 = _
        rw [hτ]; rfl
    exact hpref L le_rfl
  have hwit : (dpCount (twistedSignedCycleCover L (by omega) (SignedPerm.neg q)).toCover : ℤ) =
      ((q : ℤ) - 1) ^ L + (((q % 2 : ℕ) : ℤ) - 1) := by
    rw [twistedSignedCycleCover_toCover, dpCount_cycle_exact, cycleHol_twistedCycleCover, hneg1,
        one_mul, SignedPerm.neg, fixedCount_negInv]
  have hlb : ∀ σ : SignedCover (cycleGraph L (by omega)) q,
      dpCount (twistedSignedCycleCover L (by omega) (SignedPerm.neg q)).toCover ≤
        dpCount σ.toCover := by
    intro σ
    suffices h : (dpCount (twistedSignedCycleCover L (by omega) (SignedPerm.neg q)).toCover : ℤ) ≤
        (dpCount σ.toCover : ℤ) by exact_mod_cast h
    rw [hwit, dpCount_cycle_exact, hneg1, one_mul]
    obtain ⟨τ, hτ⟩ := hhol_signed σ
    rw [← hτ]
    by_cases hq : q % 2 = 0
    · simp only [hq, Nat.cast_zero]; linarith [Int.natCast_nonneg (fixedCount τ.1)]
    · have hq1 : q % 2 = 1 := by omega
      have hfix1 : (1 : ℤ) ≤ (fixedCount τ.1 : ℤ) := by
        exact_mod_cast (signedPerm_fixes_zero_of_odd hq1 τ).2
      simp only [hq1, Nat.cast_one]; linarith
  have hne : { k : ℕ | ∃ σ : SignedCover (cycleGraph L (by omega)) q, dpCount σ.toCover = k }.Nonempty :=
    ⟨_, twistedSignedCycleCover L (by omega) (SignedPerm.neg q), rfl⟩
  have heq : signedDpMin (cycleGraph L (by omega)) q =
      dpCount (twistedSignedCycleCover L (by omega) (SignedPerm.neg q)).toCover := by
    apply le_antisymm
    · exact Nat.sInf_le ⟨twistedSignedCycleCover L (by omega) (SignedPerm.neg q), rfl⟩
    · apply le_csInf hne
      rintro k ⟨σ, rfl⟩
      exact hlb σ
  rw [heq, hwit]

/-- **Strict Separation Between Classical and Signed DP Color Functions on Odd Palettes**:
For every even cycle `C_L` (`L ≥ 4`) and every odd `q ≥ 3`:
`P_{DP}(C_L, q) = (q - 1)^L - 1 < (q - 1)^L = P^{sgn}_{DP}(C_L, q)`. -/
theorem dpMin_lt_signedDpMin_evenCycle_odd {L : ℕ} (hL : 4 ≤ L) (heven : Even L)
    {q : ℕ} (hq3 : 3 ≤ q) (hodd : q % 2 = 1) :
    dpMin (cycleGraph L (by omega)) q < signedDpMin (cycleGraph L (by omega)) q := by
  let shift : Equiv.Perm (Fin q) :=
    { toFun := fun x => ⟨(x.val + 1) % q, Nat.mod_lt _ (by omega)⟩
      invFun := fun x => ⟨(x.val + q - 1) % q, Nat.mod_lt _ (by omega)⟩
      left_inv := fun x => by
        ext; dsimp
        have hx := x.isLt
        by_cases h1 : x.val + 1 < q
        · rw [Nat.mod_eq_of_lt h1, show x.val + 1 + q - 1 = x.val + q by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hx]
        · have h2 : x.val + 1 = q := by omega
          rw [h2, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
      right_inv := fun x => by
        ext; dsimp
        have hx := x.isLt
        by_cases h0 : x.val = 0
        · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : q - 1 < q),
              show q - 1 + 1 = q by omega, Nat.mod_self]
        · have h1 : x.val + q - 1 = (x.val - 1) + q := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : x.val - 1 < q),
              show x.val - 1 + 1 = x.val by omega, Nat.mod_eq_of_lt hx] }
  have hfix0 : fixedCount shift = 0 := by
    unfold fixedCount
    apply Finset.card_eq_zero.mpr
    ext x; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
    intro h
    have hv := congrArg Fin.val h; dsimp [shift] at hv
    have hx := x.isLt
    by_cases h1 : x.val + 1 < q
    · rw [Nat.mod_eq_of_lt h1] at hv; omega
    · have h2 : x.val + 1 = q := by omega
      rw [h2, Nat.mod_self] at hv; omega
  have hle : dpMin (cycleGraph L (by omega)) q ≤
      dpCount (twistedCycleCover L (by omega) shift) :=
    Nat.sInf_le ⟨twistedCycleCover L (by omega) shift, rfl⟩
  have hval : (dpCount (twistedCycleCover L (by omega) shift) : ℤ) = ((q : ℤ) - 1) ^ L - 1 := by
    rw [dpCount_cycle_exact, cycleHol_twistedCycleCover, heven.neg_one_pow, hfix0]
    ring
  have hsgn := signedDpMin_evenCycle_exact hL heven q
  rw [hodd] at hsgn
  have hlez : (dpMin (cycleGraph L (by omega)) q : ℤ) ≤ ((q : ℤ) - 1) ^ L - 1 := by
    rw [← hval]; exact_mod_cast hle
  have hltz : (dpMin (cycleGraph L (by omega)) q : ℤ) <
      (signedDpMin (cycleGraph L (by omega)) q : ℤ) := by
    rw [hsgn]; norm_num; linarith
  exact_mod_cast hltz

/-- Eventual polynomiality predicate for integer/natural color functions. -/
def EventuallyPolynomial (f : ℕ → ℕ) : Prop :=
  ∃ (P : Polynomial ℝ) (N : ℕ), ∀ q ≥ N, (f q : ℝ) = P.eval (q : ℝ)

lemma not_eventuallyPolynomial_of_parity_jump {f : ℕ → ℕ} (B : Polynomial ℝ)
    (c : ℝ) (hc : c ≠ 0) (N₀ : ℕ)
    (heven : ∀ q ≥ N₀, q % 2 = 0 → (f q : ℝ) = B.eval (q : ℝ))
    (hodd : ∀ q ≥ N₀, q % 2 = 1 → (f q : ℝ) = B.eval (q : ℝ) + c) :
    ¬ EventuallyPolynomial f := by
  rintro ⟨P, N₁, hP⟩
  let D : Polynomial ℝ := P - B
  have hroots : ∀ k : ℕ, D.eval ((2 * (N₀ + N₁ + k) : ℕ) : ℝ) = 0 := by
    intro k
    have hq : N₀ ≤ 2 * (N₀ + N₁ + k) := by omega
    have hq1 : N₁ ≤ 2 * (N₀ + N₁ + k) := by omega
    have hmod : (2 * (N₀ + N₁ + k)) % 2 = 0 := by omega
    simp only [D, Polynomial.eval_sub, ← hP _ hq1, heven _ hq hmod, sub_self]
  have hD0 : D = 0 := by
    by_contra hne
    have hcard := Polynomial.card_roots' D
    let S : Finset ℝ := (Finset.range (D.natDegree + 1)).image
      (fun k : ℕ => ((2 * (N₀ + N₁ + k) : ℕ) : ℝ))
    have hS_card : S.card = D.natDegree + 1 := by
      rw [Finset.card_image_of_injective]
      · exact Finset.card_range _
      · intro a b hab
        dsimp only at hab
        have hnat : 2 * (N₀ + N₁ + a) = 2 * (N₀ + N₁ + b) := Nat.cast_injective hab
        omega
    have hsub : S.val ⊆ D.roots := by
      intro x hx
      have hx' : x ∈ S := hx
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx'
      exact (Polynomial.mem_roots hne).mpr (hroots k)
    have hle : S.card ≤ D.roots.card :=
      Multiset.card_le_card ((Multiset.le_iff_subset S.nodup).mpr hsub)
    omega
  let q₁ : ℕ := 2 * (N₀ + N₁) + 1
  have h1 : (f q₁ : ℝ) = P.eval (q₁ : ℝ) := hP q₁ (by omega)
  have h2 : (f q₁ : ℝ) = B.eval (q₁ : ℝ) + c := hodd q₁ (by omega) (by omega)
  have hPB : P.eval (q₁ : ℝ) = B.eval (q₁ : ℝ) := by
    have h0 := congrArg (fun Q : Polynomial ℝ => Q.eval (q₁ : ℝ)) hD0
    simp only [D, Polynomial.eval_sub, Polynomial.eval_zero] at h0
    linarith
  exact hc (by linarith)

/-- **Unbalanced Zaslavsky Chromatic Function Is Not Eventually Polynomial** (for EVERY `L ≥ 3`). -/
theorem unbalanced_cycle_not_eventually_polynomial (L : ℕ) (hL : 3 ≤ L) :
    ¬ EventuallyPolynomial (fun q => signedChromCount (unbalancedCycle L hL) q) := by
  let B : Polynomial ℝ := (Polynomial.X - 1) ^ L - Polynomial.C ((-1 : ℝ) ^ L)
  have hc : ((-1 : ℝ) ^ L) ≠ 0 := pow_ne_zero L (by norm_num)
  refine not_eventuallyPolynomial_of_parity_jump B ((-1 : ℝ) ^ L) hc 1 ?_ ?_
  · intro q _ hmod
    have hz := signedChromCount_unbalancedCycle L hL q
    rw [hmod] at hz
    have hr : (signedChromCount (unbalancedCycle L hL) q : ℝ) =
        ((q : ℝ) - 1) ^ L + (-1 : ℝ) ^ L * ((0 : ℝ) - 1) := by exact_mod_cast hz
    simp only [B, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_C]
    linarith
  · intro q _ hmod
    have hz := signedChromCount_unbalancedCycle L hL q
    rw [hmod] at hz
    have hr : (signedChromCount (unbalancedCycle L hL) q : ℝ) =
        ((q : ℝ) - 1) ^ L + (-1 : ℝ) ^ L * ((1 : ℝ) - 1) := by exact_mod_cast hz
    simp only [B, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_C]
    linarith

/-- **Non-Eventual-Polynomiality of the Signed DP Color Function on Every Even Cycle `C_{2r}`**. -/
theorem signedDpMin_evenCycle_not_eventually_polynomial {L : ℕ} (hL : 4 ≤ L) (heven : Even L) :
    ¬ EventuallyPolynomial (fun q => signedDpMin (cycleGraph L (by omega)) q) := by
  let B : Polynomial ℝ := (Polynomial.X - 1) ^ L - 1
  refine not_eventuallyPolynomial_of_parity_jump B 1 one_ne_zero 1 ?_ ?_
  · intro q _ hmod
    have hz := signedDpMin_evenCycle_exact hL heven q
    rw [hmod] at hz
    have hr : (signedDpMin (cycleGraph L (by omega)) q : ℝ) = ((q : ℝ) - 1) ^ L + ((0 : ℝ) - 1) := by
      exact_mod_cast hz
    simp only [B, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    linarith
  · intro q _ hmod
    have hz := signedDpMin_evenCycle_exact hL heven q
    rw [hmod] at hz
    have hr : (signedDpMin (cycleGraph L (by omega)) q : ℝ) = ((q : ℝ) - 1) ^ L + ((1 : ℝ) - 1) := by
      exact_mod_cast hz
    simp only [B, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    linarith

/-- Concrete 4-vertex headline corollary: `signedDpMin C_4` is NOT eventually polynomial. -/
theorem signedDpMin_C4_not_eventually_polynomial :
    ¬ EventuallyPolynomial (fun q => signedDpMin (cycleGraph 4 (by omega)) q) :=
  signedDpMin_evenCycle_not_eventually_polynomial le_rfl (by decide)

/-- **Exact Signed DP Color Function of Odd Cycles `C_{2r+1}`**:
For every odd `L ≥ 3`, `signedDpMin C_L q = chromCount C_L q = (q - 1)^L - (q - 1)`. -/
theorem signedDpMin_oddCycle_exact {L : ℕ} (hL : 3 ≤ L) (hodd : Odd L) (q : ℕ) :
    signedDpMin (cycleGraph L hL) q = chromCount (cycleGraph L hL) q ∧
    (chromCount (cycleGraph L hL) q : ℤ) = ((q : ℤ) - 1) ^ L - ((q : ℤ) - 1) := by
  have hneg1 : (-1 : ℤ) ^ L = -1 := hodd.neg_one_pow
  let canonS : SignedCover (cycleGraph L hL) q :=
    { trans := fun _ => 1
      rev := fun _ => by change (1 : Equiv.Perm (Fin q)) = (1 : Equiv.Perm (Fin q))⁻¹; simp }
  have hcanon_hol : cycleHol hL (canonicalCover (cycleGraph L hL) q) = 1 := by
    have hpref : ∀ (k : ℕ) (hk : k ≤ L),
        cyclePrefix hL (canonicalCover (cycleGraph L hL) q) k hk = 1 := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ih =>
        have h1 := ih (by omega)
        change 1 * cyclePrefix hL (canonicalCover (cycleGraph L hL) q) k (by omega) = 1
        rw [h1, mul_one]
    exact hpref L le_rfl
  have hfix1 : fixedCount (1 : Equiv.Perm (Fin q)) = q := by
    unfold fixedCount; simp
  have hchrom : (chromCount (cycleGraph L hL) q : ℤ) = ((q : ℤ) - 1) ^ L - ((q : ℤ) - 1) := by
    unfold chromCount
    rw [dpCount_cycle_exact hL, hcanon_hol, hfix1, hneg1]
    ring
  refine ⟨?_, hchrom⟩
  have hne : { k : ℕ | ∃ σ : SignedCover (cycleGraph L hL) q, dpCount σ.toCover = k }.Nonempty :=
    ⟨chromCount (cycleGraph L hL) q, canonS, rfl⟩
  apply le_antisymm
  · exact Nat.sInf_le ⟨canonS, rfl⟩
  · apply le_csInf hne
    rintro k ⟨σ, rfl⟩
    suffices h : (chromCount (cycleGraph L hL) q : ℤ) ≤ (dpCount σ.toCover : ℤ) by exact_mod_cast h
    rw [hchrom, dpCount_cycle_exact hL, hneg1]
    have hfle : fixedCount (cycleHol hL σ.toCover) ≤ q := by
      unfold fixedCount
      exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin q)
    have hflez : (fixedCount (cycleHol hL σ.toCover) : ℤ) ≤ (q : ℤ) := by exact_mod_cast hfle
    linarith

end SignedCycles

/-! ## §4. Signed Dual DP & All-Negative `K_3` Bridge to Mudrock–Sharbel (`arXiv:2407.04807`) -/

section SignedDualK3

/-- `K_3` is literally `cycleGraph 3`! -/
abbrev K3 : FinGraph (Fin 3) := cycleGraph 3 le_rfl

/-- All-negative signed `K_3` (`(K_3, -)` with every edge signed `-1`, Mudrock–Sharbel `2407.04807`). -/
def allNegK3 : SignedGraph (Fin 3) where
  toFinGraph := K3
  sign _ := false
  sign_symm _ := rfl

lemma cycleHol_allNegK3 (q : ℕ) :
    cycleHol le_rfl (signedCanonCover allNegK3 q).toCover = negInv q := by
  change negInv q * (negInv q * (negInv q * 1)) = negInv q
  rw [mul_one, ← mul_assoc, negInv_sq, one_mul]

/-- **Exact Zaslavsky All-Negative `K_3` Formula**:
`χ(K_3, -; q) = q^3 - 3 q^2 + 3 q - (q % 2)` for ALL `q`! -/
theorem signedChromCount_allNegK3 (q : ℕ) :
    (signedChromCount allNegK3 q : ℤ) =
      (q : ℤ) ^ 3 - 3 * (q : ℤ) ^ 2 + 3 * (q : ℤ) - ((q % 2 : ℕ) : ℤ) := by
  let σ : Cover (cycleGraph 3 le_rfl) q := (signedCanonCover allNegK3 q).toCover
  have heq : signedChromCount allNegK3 q = dpCount σ := rfl
  rw [heq, dpCount_cycle_exact le_rfl σ, cycleHol_allNegK3, fixedCount_negInv]
  ring

/-- **Exact Signed Dual DP Color Function of `K_3` (`P^{*,sgn}_{DP}(K_3, q) = χ(K_3, -; q)`)**. -/
theorem signedDualDpMax_K3_eq_allNeg (q : ℕ) :
    signedDualDpMax K3 q = signedChromCount allNegK3 q := by
  have hhol_signed : ∀ (σ : SignedCover K3 q),
      ∃ τ : SignedPerm q, τ.1 = cycleHol le_rfl σ.toCover := by
    intro σ
    have hpref : ∀ (k : ℕ) (hk : k ≤ 3),
        ∃ τ : SignedPerm q, τ.1 = cyclePrefix le_rfl σ.toCover k hk := by
      intro k hk
      induction k with
      | zero => exact ⟨1, rfl⟩
      | succ k ih =>
        obtain ⟨τ, hτ⟩ := ih (by omega)
        refine ⟨σ.trans (cycleGraph_step le_rfl ⟨k, by omega⟩) * τ, ?_⟩
        change (σ.trans _).1 * τ.1 = _
        rw [hτ]; rfl
    exact hpref 3 le_rfl
  have hbdd : BddAbove { k : ℕ | ∃ σ : SignedCover K3 q, dpCount σ.toCover = k } := by
    refine ⟨q ^ Fintype.card (Fin 3), ?_⟩
    rintro k ⟨σ, rfl⟩
    exact dpCount_le_card σ.toCover
  have hne : { k : ℕ | ∃ σ : SignedCover K3 q, dpCount σ.toCover = k }.Nonempty :=
    ⟨signedChromCount allNegK3 q, signedCanonCover allNegK3 q, rfl⟩
  apply le_antisymm
  · apply csSup_le hne
    rintro k ⟨σ, rfl⟩
    suffices h : (dpCount σ.toCover : ℤ) ≤ (signedChromCount allNegK3 q : ℤ) by exact_mod_cast h
    rw [signedChromCount_allNegK3, dpCount_cycle_exact le_rfl]
    obtain ⟨τ, hτ⟩ := hhol_signed σ
    rw [← hτ]
    by_cases hq : q % 2 = 0
    · simp only [hq, Nat.cast_zero]
      have hnn : (0 : ℤ) ≤ (fixedCount τ.1 : ℤ) := Int.natCast_nonneg _
      linarith
    · have hq1 : q % 2 = 1 := by omega
      have hfix1 : (1 : ℤ) ≤ (fixedCount τ.1 : ℤ) := by
        exact_mod_cast (signedPerm_fixes_zero_of_odd hq1 τ).2
      simp only [hq1, Nat.cast_one]
      linarith
  · exact le_csSup hbdd ⟨signedCanonCover allNegK3 q, rfl⟩

/-- **Exact Mudrock–Sharbel Coincidence on Even Palettes (`P^*_{DP}(K_3, 2l) = χ(K_3, -; 2l)`)**. -/
theorem dualDpMax_K3_even_eq_allNeg (l : ℕ) :
    dualDpMax K3 (2 * l) = signedChromCount allNegK3 (2 * l) := by
  have hbdd : BddAbove { k : ℕ | ∃ σ : Cover K3 (2 * l), dpCount σ = k } := by
    refine ⟨(2 * l) ^ Fintype.card (Fin 3), ?_⟩
    rintro k ⟨σ, rfl⟩
    exact dpCount_le_card σ
  have hne : { k : ℕ | ∃ σ : Cover K3 (2 * l), dpCount σ = k }.Nonempty :=
    ⟨signedChromCount allNegK3 (2 * l), (signedCanonCover allNegK3 (2 * l)).toCover, rfl⟩
  apply le_antisymm
  · apply csSup_le hne
    rintro k ⟨σ, rfl⟩
    suffices h : (dpCount σ : ℤ) ≤ (signedChromCount allNegK3 (2 * l) : ℤ) by exact_mod_cast h
    rw [signedChromCount_allNegK3, dpCount_cycle_exact le_rfl]
    have hmod : (2 * l) % 2 = 0 := by omega
    rw [hmod]; simp only [Nat.cast_zero]
    have hnn : (0 : ℤ) ≤ (fixedCount (cycleHol le_rfl σ) : ℤ) := Int.natCast_nonneg _
    linarith
  · exact le_csSup hbdd ⟨(signedCanonCover allNegK3 (2 * l)).toCover, rfl⟩

/-- **Non-Eventual-Polynomiality of the Signed Dual DP Color Function on `K_3`**. -/
theorem signedDualDpMax_K3_not_eventually_polynomial :
    ¬ EventuallyPolynomial (fun q => signedDualDpMax K3 q) := by
  let B : Polynomial ℝ := Polynomial.X ^ 3 - 3 * Polynomial.X ^ 2 + 3 * Polynomial.X
  refine not_eventuallyPolynomial_of_parity_jump B (-1) (by norm_num) 1 ?_ ?_
  · intro q _ hmod
    rw [signedDualDpMax_K3_eq_allNeg]
    have hz := signedChromCount_allNegK3 q
    rw [hmod] at hz
    have hr : (signedChromCount allNegK3 q : ℝ) =
        (q : ℝ) ^ 3 - 3 * (q : ℝ) ^ 2 + 3 * (q : ℝ) - 0 := by exact_mod_cast hz
    simp only [B, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat]
    linarith
  · intro q _ hmod
    rw [signedDualDpMax_K3_eq_allNeg]
    have hz := signedChromCount_allNegK3 q
    rw [hmod] at hz
    have hr : (signedChromCount allNegK3 q : ℝ) =
        (q : ℝ) ^ 3 - 3 * (q : ℝ) ^ 2 + 3 * (q : ℝ) - 1 := by exact_mod_cast hz
    simp only [B, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat]
    linarith

end SignedDualK3

/-! ## §5. Signed Paths / Trees: Exact Gauge Trivialization & Universal Equality -/

section SignedTrees

/-- Path graph `P_n` on `Fin (n + 1)` (`n` edges: `0-1-2-⋯-n`). -/
def pathGraph (n : ℕ) : FinGraph (Fin (n + 1)) where
  adj u v := u.val + 1 = v.val ∨ v.val + 1 = u.val
  symm := Or.symm
  loopless v h := by rcases h with h | h <;> omega

lemma pathGraph_step (n : ℕ) (k : ℕ) (hk : k < n) :
    (pathGraph n).adj ⟨k, by omega⟩ ⟨k + 1, by omega⟩ :=
  Or.inl rfl

/-- Cumulative path transport along `P_n`. -/
def pathPref {n q : ℕ} (σ : Cover (pathGraph n) q) : (k : ℕ) → k ≤ n → Equiv.Perm (Fin q)
  | 0, _ => 1
  | k + 1, hk => σ.trans (pathGraph_step n k (by omega)) * pathPref σ k (by omega)

/-- Every cover of a path `P_n` is gauge-equivalent to the canonical cover! -/
theorem gauge_fix_path {n q : ℕ} (σ : Cover (pathGraph n) q) :
    gaugeTransform σ (fun v => (pathPref σ v.val (Nat.le_of_lt_succ v.isLt))⁻¹) =
      canonicalCover (pathGraph n) q := by
  apply Cover.ext; intro u v h
  change (pathPref σ v.val _)⁻¹ * σ.trans h * ((pathPref σ u.val _)⁻¹)⁻¹ = 1
  rw [inv_inv]
  rcases h with hfwd | hbwd
  · have hu_lt := u.isLt; have hv_lt := v.isLt
    have hhe : (pathGraph n).adj ⟨u.val, hu_lt⟩ ⟨u.val + 1, by omega⟩ := Or.inl rfl
    have htr : σ.trans (Or.inl hfwd) = σ.trans hhe :=
      σ.trans_congr rfl (Fin.ext hfwd.symm) (Or.inl hfwd) hhe
    have hpv : pathPref σ v.val (Nat.le_of_lt_succ hv_lt) =
        pathPref σ (u.val + 1) (by omega) := by simp [hfwd.symm]
    rw [htr, hpv]
    have htr2 : σ.trans hhe = σ.trans (pathGraph_step n u.val (by omega)) := rfl
    simp only [pathPref, htr2]
    group
  · have hu_lt := u.isLt; have hv_lt := v.isLt
    have hhe : (pathGraph n).adj ⟨v.val, hv_lt⟩ ⟨v.val + 1, by omega⟩ := Or.inl rfl
    have hrev := σ.rev (Or.inl hbwd)
    have htr : σ.trans (Or.inl hbwd) = σ.trans hhe :=
      σ.trans_congr rfl (Fin.ext hbwd.symm) (Or.inl hbwd) hhe
    have hpu : pathPref σ u.val (Nat.le_of_lt_succ hu_lt) =
        pathPref σ (v.val + 1) (by omega) := by simp [hbwd.symm]
    rw [hrev, htr, hpu]
    have htr2 : σ.trans hhe = σ.trans (pathGraph_step n v.val (by omega)) := rfl
    simp only [pathPref, htr2]
    group

/-- **Exact Signed Path Equality (`signedDpMin_path_eq_chrom`)**:
For EVERY `n, q` and EVERY signing `s` of `P_n`,
`dpMin P_n q = signedDpMin P_n q = signedChromCount (P_n, s) q = chromCount P_n q`! -/
theorem signedDpMin_path_eq_chrom (n q : ℕ) (SG : SignedGraph (Fin (n + 1)))
    (hG : SG.toFinGraph = pathGraph n) :
    dpMin (pathGraph n) q = chromCount (pathGraph n) q ∧
    signedDpMin (pathGraph n) q = chromCount (pathGraph n) q ∧
    signedChromCount SG q = chromCount (pathGraph n) q := by
  have hall : ∀ σ : Cover (pathGraph n) q, dpCount σ = chromCount (pathGraph n) q := by
    intro σ
    rw [← dpCount_gaugeTransform σ (fun v => (pathPref σ v.val (Nat.le_of_lt_succ v.isLt))⁻¹),
        gauge_fix_path σ]
    rfl
  have hne1 : { k : ℕ | ∃ σ : Cover (pathGraph n) q, dpCount σ = k }.Nonempty :=
    ⟨chromCount (pathGraph n) q, canonicalCover (pathGraph n) q, rfl⟩
  have h1 : dpMin (pathGraph n) q = chromCount (pathGraph n) q := by
    apply le_antisymm
    · exact Nat.sInf_le ⟨canonicalCover (pathGraph n) q, rfl⟩
    · apply le_csInf hne1
      rintro k ⟨σ, rfl⟩; exact (hall σ).ge
  let canonS : SignedCover (pathGraph n) q :=
    { trans := fun _ => 1
      rev := fun _ => by change (1 : Equiv.Perm (Fin q)) = (1 : Equiv.Perm (Fin q))⁻¹; simp }
  have hne2 : { k : ℕ | ∃ σ : SignedCover (pathGraph n) q, dpCount σ.toCover = k }.Nonempty :=
    ⟨chromCount (pathGraph n) q, canonS, rfl⟩
  have h2 : signedDpMin (pathGraph n) q = chromCount (pathGraph n) q := by
    apply le_antisymm
    · exact Nat.sInf_le ⟨canonS, rfl⟩
    · apply le_csInf hne2
      rintro k ⟨σ, rfl⟩; exact (hall σ.toCover).ge
  have h3 : signedChromCount SG q = chromCount (pathGraph n) q := by
    cases SG with | mk G s hs =>
    dsimp at hG; subst hG
    exact hall (signedCanonCover ⟨pathGraph n, s, hs⟩ q).toCover
  exact ⟨h1, h2, h3⟩

end SignedTrees

end DPSigned
