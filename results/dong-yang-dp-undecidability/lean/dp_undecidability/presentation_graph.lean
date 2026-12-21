import dp_undecidability.estimates

namespace DPUndecidability

open Finset
open scoped Classical
noncomputable section

/-!
# General 3-Ring Triangulated Bouquet Presentation Graph

Implements the construction from `docs/results/dp/README.md` §3 and `docs/results/dp/decision.md`
for an arbitrary finite group presentation `P : MarkedPres` with:
- `P.numLong` long generators `some i` (`i : Fin P.numLong`), each given a 7-cycle in the bouquet,
- one distinguished generator `z = none`, given a 4-cycle in the bouquet,
- `P.numRels` nonempty cyclically reduced relators, each with bouquet walk length `≥ 7`.

For every `P : MarkedPres`, constructs the finite connected simple graph `presGraph P` on
`PresV P` (`4 + 6 * numLong + ∑ r, (3 * walkLen r + 1)` vertices,
`4 + 7 * numLong + ∑ r, 10 * walkLen r` edges) and proves:
1. `presGraph_isK4Free`: `presGraph P` is `K₄`-free.
2. `presGraph_chordlessSquares`: `zSquare P` is the UNIQUE chordless 4-cycle of `presGraph P`.
3. `coverOfAction` and `exists_gauge_eq_coverOfAction`: flat covers of `presGraph P` up to gauge
   correspond bijectively to permutation actions of the presented group.
4. `isZTriv` rank-≤4 exact evaluation (giving Eq. (3) whenever `ρ_z^2 = 1`).
5. Branch-2 short-cycle triviality (`≤ 6` cycles) and chordless 7-cycle classification when `ρ_z = 1`.
-/

/-! ## Section 1: Bouquet graph, signed words, and cyclic walks -/

/-- Generator symbols: `none` is the marked generator `z` (4-cycle), `some i` is long generator `i` (7-cycle). -/
abbrev GenSym (k : ℕ) := Option (Fin k)

/-- Signed generator letter: `(g, true)` is `g`, `(g, false)` is `g⁻¹`. -/
abbrev Lit (k : ℕ) := GenSym k × Bool

def Lit.inv {k : ℕ} (l : Lit k) : Lit k := (l.1, !l.2)

@[simp] lemma Lit.inv_inv {k : ℕ} (l : Lit k) : l.inv.inv = l := by
  cases l with | mk g b => cases b <;> rfl

/-- Evaluate a single signed letter under a generator assignment `ρ`. -/
def evalLit {k q : ℕ} (ρ : GenSym k → Equiv.Perm (Lab q)) (l : Lit k) : Equiv.Perm (Lab q) :=
  if l.2 then ρ l.1 else (ρ l.1).symm

/-- Evaluate a word `w = [l₀, l₁, ...]` left-to-right (so `l₀` acts first, then `l₁`, ...). -/
def evalWord {k q : ℕ} (ρ : GenSym k → Equiv.Perm (Lab q)) : List (Lit k) → Equiv.Perm (Lab q)
  | [] => 1
  | l :: ws => evalWord ρ ws * evalLit ρ l

lemma evalWord_append {k q : ℕ} (ρ : GenSym k → Equiv.Perm (Lab q)) (w₁ w₂ : List (Lit k)) :
    evalWord ρ (w₁ ++ w₂) = evalWord ρ w₂ * evalWord ρ w₁ := by
  induction w₁ with
  | nil => simp [evalWord]
  | cons l ws ih =>
    simp only [List.cons_append, evalWord, ih, mul_assoc]

/-- Vertices of the bouquet of one 4-cycle (`z`) and `k` 7-cycles (`a₀, ..., a_{k-1}`). -/
inductive BouquetV (k : ℕ) where
  | base : BouquetV k
  | zNode : Fin 3 → BouquetV k
  | longNode : Fin k → Fin 6 → BouquetV k
  deriving DecidableEq

/-- Explicit encoding of `BouquetV k` into `Fin (4 + 6 * k)`. -/
def bouquetEquiv (k : ℕ) : BouquetV k ≃ Fin (4 + 6 * k) where
  toFun
    | .base => ⟨0, by omega⟩
    | .zNode i => ⟨1 + i.val, by omega⟩
    | .longNode g j => ⟨4 + 6 * g.val + j.val, by
        have hg := g.isLt; have hj := j.isLt; omega⟩
  invFun n :=
    if h0 : n.val = 0 then .base
    else if h4 : n.val < 4 then .zNode ⟨n.val - 1, by omega⟩
    else .longNode ⟨(n.val - 4) / 6, by
        have hn := n.isLt; omega⟩ ⟨(n.val - 4) % 6, Nat.mod_lt _ (by omega)⟩
  left_inv v := by
    cases v with
    | base => simp
    | zNode i =>
      have hi := i.isLt
      have h2 : 1 + i.val < 4 := by omega
      simp [h2]
    | longNode g j =>
      have hg := g.isLt; have hj := j.isLt
      have h1 : 4 + 6 * g.val + j.val ≠ 0 := by omega
      have h2 : ¬ (4 + 6 * g.val + j.val < 4) := by omega
      simp only [h1, h2, ↓reduceDIte]
      have hd : (4 + 6 * g.val + j.val - 4) / 6 = g.val := by omega
      have hm : (4 + 6 * g.val + j.val - 4) % 6 = j.val := by omega
      congr 1 <;> exact Fin.ext (by assumption)
  right_inv n := by
    apply Fin.ext
    by_cases h0 : n.val = 0
    · simp [h0]
    · by_cases h4 : n.val < 4
      · simp [h0, h4]; omega
      · simp only [h0, h4, ↓reduceDIte]
        have := Nat.div_add_mod (n.val - 4) 6
        omega

instance instFintypeBouquetV (k : ℕ) : Fintype (BouquetV k) :=
  Fintype.ofEquiv (Fin (4 + 6 * k)) (bouquetEquiv k).symm

lemma card_bouquetV (k : ℕ) : Fintype.card (BouquetV k) = 4 + 6 * k := by
  rw [Fintype.card_congr (bouquetEquiv k), Fintype.card_fin]

/-- Directed adjacency along the bouquet cycles (before symmetrizing). -/
def bouquetDir {k : ℕ} : BouquetV k → BouquetV k → Prop
  | .base, .zNode i => i.val = 0
  | .zNode i, .zNode i' => i'.val = i.val + 1
  | .zNode i, .base => i.val = 2
  | .base, .longNode _ j => j.val = 0
  | .longNode i j, .longNode i' j' => i = i' ∧ j'.val = j.val + 1
  | .longNode _ j, .base => j.val = 5
  | _, _ => False

def bouquetAdj {k : ℕ} (u v : BouquetV k) : Prop :=
  bouquetDir u v ∨ bouquetDir v u

lemma bouquetDir_loopless {k : ℕ} (v : BouquetV k) : ¬ bouquetDir v v := by
  cases v with
  | base => simp [bouquetDir]
  | zNode i => simp [bouquetDir]
  | longNode g j => simp [bouquetDir]

lemma bouquetAdj_symm {k : ℕ} {u v : BouquetV k} (h : bouquetAdj u v) : bouquetAdj v u :=
  h.symm

lemma bouquetAdj_loopless {k : ℕ} (v : BouquetV k) : ¬ bouquetAdj v v := by
  rintro (h | h) <;> exact bouquetDir_loopless v h

/-- Coordinate index on `BouquetV k`: `base ↦ 0`, `zNode i ↦ i + 1`, `longNode g j ↦ j + 1`. -/
def bouqIdx {k : ℕ} : BouquetV k → ℕ
  | .base => 0
  | .zNode i => i.val + 1
  | .longNode _ j => j.val + 1

lemma bouquetDir_idx {k : ℕ} {u v : BouquetV k} (h : bouquetDir u v) :
    (u = .base ∧ bouqIdx v = 1) ∨
    (v = .base ∧ (bouqIdx u = 3 ∨ bouqIdx u = 6)) ∨
    (u ≠ .base ∧ v ≠ .base ∧ bouqIdx v = bouqIdx u + 1) := by
  cases u <;> cases v <;> simp only [bouquetDir] at h
  · exact Or.inl ⟨rfl, by simp only [bouqIdx]; omega⟩
  · exact Or.inl ⟨rfl, by simp only [bouqIdx]; omega⟩
  · exact Or.inr (Or.inl ⟨rfl, Or.inl (by simp only [bouqIdx]; omega)⟩)
  · exact Or.inr (Or.inr ⟨by simp, by simp, by simp only [bouqIdx]; omega⟩)
  · exact Or.inr (Or.inl ⟨rfl, Or.inr (by simp only [bouqIdx]; omega)⟩)
  · exact Or.inr (Or.inr ⟨by simp, by simp, by simp only [bouqIdx]; omega⟩)

lemma bouquetDir_asym {k : ℕ} {u v : BouquetV k} (h1 : bouquetDir u v) (h2 : bouquetDir v u) : False := by
  have i1 := bouquetDir_idx h1
  have i2 := bouquetDir_idx h2
  rcases i1 with ⟨rfl, b1⟩ | ⟨rfl, b1⟩ | ⟨hu, hv, b1⟩
  · rcases i2 with ⟨h, _⟩ | ⟨_, b2⟩ | ⟨_, hu', _⟩
    · subst h; simp [bouqIdx] at b1
    · omega
    · exact hu' rfl
  · rcases i2 with ⟨_, b2⟩ | ⟨h, _⟩ | ⟨hv', _, _⟩
    · omega
    · subst h; simp [bouqIdx] at b1
    · exact hv' rfl
  · rcases i2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, b2⟩
    · exact hv h
    · exact hu h
    · omega

lemma bouquetAdj_idx {k : ℕ} {u v : BouquetV k} (h : bouquetAdj u v) :
    (u = .base ∧ (bouqIdx v = 1 ∨ bouqIdx v = 3 ∨ bouqIdx v = 6)) ∨
    (v = .base ∧ (bouqIdx u = 1 ∨ bouqIdx u = 3 ∨ bouqIdx u = 6)) ∨
    (u ≠ .base ∧ v ≠ .base ∧ (bouqIdx v = bouqIdx u + 1 ∨ bouqIdx u = bouqIdx v + 1)) := by
  rcases h with hd | hd
  · rcases bouquetDir_idx hd with ⟨rfl, b⟩ | ⟨rfl, b⟩ | ⟨hu, hv, b⟩
    · exact Or.inl ⟨rfl, Or.inl b⟩
    · exact Or.inr (Or.inl ⟨rfl, Or.inr b⟩)
    · exact Or.inr (Or.inr ⟨hu, hv, Or.inl b⟩)
  · rcases bouquetDir_idx hd with ⟨rfl, b⟩ | ⟨rfl, b⟩ | ⟨hv, hu, b⟩
    · exact Or.inr (Or.inl ⟨rfl, Or.inl b⟩)
    · exact Or.inl ⟨rfl, Or.inr b⟩
    · exact Or.inr (Or.inr ⟨hu, hv, Or.inr b⟩)

/-- The bouquet graph has NO triangles (`girth = 4`). -/
lemma bouquet_triangle_free {k : ℕ} (u v w : BouquetV k)
    (h1 : bouquetAdj u v) (h2 : bouquetAdj v w) (h3 : bouquetAdj w u) : False := by
  have i1 := bouquetAdj_idx h1
  have i2 := bouquetAdj_idx h2
  have i3 := bouquetAdj_idx h3
  rcases i1 with ⟨rfl, b1⟩ | ⟨rfl, b1⟩ | ⟨hu1, hv1, b1⟩
  · rcases i3 with ⟨h, _⟩ | ⟨_, b3⟩ | ⟨_, hu3, _⟩
    · subst h; exact bouquetAdj_loopless _ h3
    · rcases i2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, b2⟩
      · subst h; exact bouquetAdj_loopless _ h1
      · subst h; exact bouquetAdj_loopless _ h3
      · omega
    · exact hu3 rfl
  · rcases i2 with ⟨_, b2⟩ | ⟨h, _⟩ | ⟨hv2, _, _⟩
    · rcases i3 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, b3⟩
      · subst h; exact bouquetAdj_loopless _ h2
      · subst h; exact bouquetAdj_loopless _ h1
      · omega
    · subst h; exact bouquetAdj_loopless _ h2
    · exact hv2 rfl
  · rcases i2 with ⟨h, _⟩ | ⟨rfl, b2⟩ | ⟨_, hw2, b2⟩
    · exact hv1 h
    · rcases i3 with ⟨_, b3⟩ | ⟨h, _⟩ | ⟨hw3, _, _⟩
      · omega
      · exact hu1 h
      · exact hw3 rfl
    · rcases i3 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, b3⟩
      · exact hw2 h
      · exact hu1 h
      · omega

/-- Walk vertices around the bouquet for one signed letter (starts at `base`, ends adjacent to `base`). -/
def letterWalk {k : ℕ} : Lit k → List (BouquetV k)
  | (none, true) => [.base, .zNode ⟨0, by omega⟩, .zNode ⟨1, by omega⟩, .zNode ⟨2, by omega⟩]
  | (none, false) => [.base, .zNode ⟨2, by omega⟩, .zNode ⟨1, by omega⟩, .zNode ⟨0, by omega⟩]
  | (some i, true) => [.base, .longNode i ⟨0, by omega⟩, .longNode i ⟨1, by omega⟩,
      .longNode i ⟨2, by omega⟩, .longNode i ⟨3, by omega⟩, .longNode i ⟨4, by omega⟩,
      .longNode i ⟨5, by omega⟩]
  | (some i, false) => [.base, .longNode i ⟨5, by omega⟩, .longNode i ⟨4, by omega⟩,
      .longNode i ⟨3, by omega⟩, .longNode i ⟨2, by omega⟩, .longNode i ⟨1, by omega⟩,
      .longNode i ⟨0, by omega⟩]

lemma letterWalk_length_ge4 {k : ℕ} (l : Lit k) : 4 ≤ (letterWalk l).length := by
  rcases l with ⟨g | i, b⟩ <;> cases b <;> simp [letterWalk]

/-- Full cyclic bouquet walk of a word `w : List (Lit k)`. -/
def wordWalk {k : ℕ} (w : List (Lit k)) : List (BouquetV k) :=
  w.flatMap letterWalk

/-- A marked finite group presentation with `numLong` long generators (`7`-cycles), one marked
generator `z = none` (`4`-cycle), and `numRels` nonempty cyclically reduced relators of bouquet
walk length `≥ 7`. -/
structure MarkedPres where
  numLong : ℕ
  numRels : ℕ
  rels : Fin numRels → List (Lit numLong)
  rel_nonempty : ∀ r, 1 ≤ (rels r).length
  rel_walk_ge7 : ∀ r, 7 ≤ (wordWalk (rels r)).length
  rel_cyc_red : ∀ r (i : ℕ) (hi : i < (rels r).length),
    (rels r)[i] ≠ ((rels r)[(i + 1) % (rels r).length]'(Nat.mod_lt _ (by have := rel_nonempty r; omega))).inv

def MarkedPres.walkLen (P : MarkedPres) (r : Fin P.numRels) : ℕ :=
  (wordWalk (P.rels r)).length

lemma MarkedPres.walkLen_ge7 (P : MarkedPres) (r : Fin P.numRels) : 7 ≤ P.walkLen r :=
  P.rel_walk_ge7 r

def MarkedPres.walkVert (P : MarkedPres) (r : Fin P.numRels) (j : Fin (P.walkLen r)) :
    BouquetV P.numLong :=
  (wordWalk (P.rels r))[j.val]'j.isLt

def nextIdx {L : ℕ} (hL : 0 < L) (j : Fin L) : Fin L :=
  ⟨(j.val + 1) % L, Nat.mod_lt _ hL⟩

def prevIdx {L : ℕ} (hL : 0 < L) (j : Fin L) : Fin L :=
  ⟨(j.val + L - 1) % L, Nat.mod_lt _ hL⟩

lemma nextIdx_prevIdx {L : ℕ} (hL : 0 < L) (j : Fin L) : nextIdx hL (prevIdx hL j) = j := by
  apply Fin.ext
  dsimp only [nextIdx, prevIdx]
  have hj := j.isLt
  by_cases h0 : j.val = 0
  · rw [h0]; simp only [zero_add]
    rw [Nat.mod_eq_of_lt (by omega : L - 1 < L)]
    have : L - 1 + 1 = L := by omega
    rw [this, Nat.mod_self]
  · have h1 : j.val + L - 1 = L + (j.val - 1) := by omega
    rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : j.val - 1 < L)]
    have h2 : j.val - 1 + 1 = j.val := by omega
    rw [h2, Nat.mod_eq_of_lt hj]

lemma prevIdx_nextIdx {L : ℕ} (hL : 0 < L) (j : Fin L) : prevIdx hL (nextIdx hL j) = j := by
  apply Fin.ext
  dsimp only [nextIdx, prevIdx]
  have hj := j.isLt
  by_cases htop : j.val + 1 = L
  · rw [htop, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : L - 1 < L)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega : j.val + 1 < L)]
    have h1 : j.val + 1 + L - 1 = L + j.val := by omega
    rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt hj]

lemma nextIdx_injective {L : ℕ} (hL : 0 < L) : Function.Injective (nextIdx hL) := by
  intro a b h
  have := congrArg (prevIdx hL) h
  rwa [prevIdx_nextIdx, prevIdx_nextIdx] at this

/-- Action of a presentation `P` on `Lab q`: generator permutations satisfying every relator word. -/
def IsAction (P : MarkedPres) {q : ℕ} (ρ : GenSym P.numLong → Equiv.Perm (Lab q)) : Prop :=
  ∀ r : Fin P.numRels, evalWord ρ (P.rels r) = 1

/-- Bouquet transport on oriented edges: all edges carry `1` except the closing edge of each cycle
(`zNode 2 → base` carries `ρ none`, `longNode i 5 → base` carries `ρ (some i)`). -/
def bouquetTrans {k q : ℕ} (ρ : GenSym k → Equiv.Perm (Lab q)) :
    BouquetV k → BouquetV k → Equiv.Perm (Lab q)
  | .zNode i, .base => if i.val = 2 then ρ none else 1
  | .base, .zNode i => if i.val = 2 then (ρ none).symm else 1
  | .longNode g j, .base => if j.val = 5 then ρ (some g) else 1
  | .base, .longNode g j => if j.val = 5 then (ρ (some g)).symm else 1
  | _, _ => 1

lemma bouquetTrans_symm {k q : ℕ} (ρ : GenSym k → Equiv.Perm (Lab q)) (u v : BouquetV k) :
    bouquetTrans ρ v u = (bouquetTrans ρ u v).symm := by
  cases u <;> cases v <;> dsimp only [bouquetTrans] <;> first | rfl | (split_ifs <;> rfl)

/-- Product of `bouquetTrans ρ` along a list of vertices closing at `endV`. -/
def walkProd {k q : ℕ} (ρ : GenSym k → Equiv.Perm (Lab q)) :
    List (BouquetV k) → BouquetV k → Equiv.Perm (Lab q)
  | [], _ => 1
  | [v], endV => bouquetTrans ρ v endV
  | v :: w :: rest, endV => walkProd ρ (w :: rest) endV * bouquetTrans ρ v w

lemma walkProd_append {k q : ℕ} (ρ : GenSym k → Equiv.Perm (Lab q))
    (ws₁ ws₂ : List (BouquetV k)) (endV : BouquetV k) (h₂ : ws₂ ≠ []) :
    walkProd ρ (ws₁ ++ ws₂) endV =
      walkProd ρ ws₂ endV * walkProd ρ ws₁ (ws₂.head h₂) := by
  induction ws₁ with
  | nil => simp [walkProd]
  | cons a rest ih =>
    cases rest with
    | nil =>
      cases ws₂ with
      | nil => exact False.elim (h₂ rfl)
      | cons b bs => simp [walkProd]
    | cons b bs =>
      simp only [List.cons_append, walkProd] at ih ⊢
      rw [ih, mul_assoc]

lemma walkProd_letterWalk {k q : ℕ} (ρ : GenSym k → Equiv.Perm (Lab q)) (l : Lit k) :
    walkProd ρ (letterWalk l) .base = evalLit ρ l := by
  rcases l with ⟨g | i, b⟩ <;> cases b <;>
    simp [letterWalk, walkProd, bouquetTrans, evalLit]

lemma walkProd_wordWalk {k q : ℕ} (ρ : GenSym k → Equiv.Perm (Lab q)) (w : List (Lit k)) :
    walkProd ρ (wordWalk w) .base = evalWord ρ w := by
  induction w with
  | nil => simp [wordWalk, walkProd, evalWord]
  | cons l ws ih =>
    cases ws with
    | nil =>
      simp [wordWalk, evalWord, walkProd_letterWalk]
    | cons l' ws' =>
      have hne : wordWalk (l' :: ws') ≠ [] := by
        simp only [wordWalk, List.flatMap_cons]
        intro h
        have := List.append_eq_nil_iff.mp h
        have hlen := letterWalk_length_ge4 l'
        rw [this.1] at hlen; simp at hlen
      have hhead : (wordWalk (l' :: ws')).head hne = .base := by
        simp only [wordWalk, List.flatMap_cons]
        rcases l' with ⟨g | i, b⟩ <;> cases b <;> rfl
      change walkProd ρ (letterWalk l ++ wordWalk (l' :: ws')) .base = evalWord ρ (l' :: ws') * evalLit ρ l
      rw [walkProd_append ρ (letterWalk l) (wordWalk (l' :: ws')) .base hne, hhead, walkProd_letterWalk, ih]

/-! ## Section 2: Walk adjacency, no immediate reversal, and prefix products -/

lemma letterWalk_head_base {k : ℕ} (l : Lit k) :
    (letterWalk l)[0]'(by have := letterWalk_length_ge4 l; omega) = .base := by
  rcases l with ⟨g | i, b⟩ <;> cases b <;> rfl

lemma letterWalk_adj_inner {k : ℕ} (l : Lit k) (i : ℕ) (hi : i + 1 < (letterWalk l).length) :
    bouquetAdj ((letterWalk l)[i]'(by omega)) ((letterWalk l)[i + 1]'hi) := by
  rcases l with ⟨g | g, b⟩ <;> cases b <;> simp only [letterWalk, List.length_cons, List.length_nil] at hi
  · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      simp [letterWalk, bouquetAdj, bouquetDir]
  · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      simp [letterWalk, bouquetAdj, bouquetDir]
  · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [letterWalk, bouquetAdj, bouquetDir]
  · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [letterWalk, bouquetAdj, bouquetDir]

lemma letterWalk_last_adj_base {k : ℕ} (l : Lit k) :
    bouquetAdj ((letterWalk l)[(letterWalk l).length - 1]'(by have := letterWalk_length_ge4 l; omega)) .base := by
  rcases l with ⟨g | g, b⟩ <;> cases b <;> simp [letterWalk, bouquetAdj, bouquetDir]

lemma letterWalk_no_rev_inner {k : ℕ} (l : Lit k) (i : ℕ) (hi : i + 2 < (letterWalk l).length) :
    (letterWalk l)[i]'(by omega) ≠ (letterWalk l)[i + 2]'hi := by
  rcases l with ⟨g | g, b⟩ <;> cases b <;> simp only [letterWalk, List.length_cons, List.length_nil] at hi
  · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp [letterWalk]
  · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp [letterWalk]
  · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl <;>
      simp [letterWalk]
  · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl <;>
      simp [letterWalk]

lemma letterWalk_second_last_ne_base {k : ℕ} (l : Lit k) :
    (letterWalk l)[(letterWalk l).length - 2]'(by have := letterWalk_length_ge4 l; omega) ≠ .base := by
  rcases l with ⟨g | g, b⟩ <;> cases b <;> simp [letterWalk]

lemma letterWalk_last_ne_second_of_ne_inv {k : ℕ} {l₁ l₂ : Lit k} (hne : l₁ ≠ l₂.inv) :
    (letterWalk l₁)[(letterWalk l₁).length - 1]'(by have := letterWalk_length_ge4 l₁; omega) ≠
    (letterWalk l₂)[1]'(by have := letterWalk_length_ge4 l₂; omega) := by
  rcases l₁ with ⟨g1 | i1, b1⟩ <;> rcases l₂ with ⟨g2 | i2, b2⟩ <;> cases b1 <;> cases b2 <;>
    simp [letterWalk, Lit.inv] at hne ⊢
  · exact hne
  · exact hne

lemma wordWalk_head_base {k : ℕ} (w : List (Lit k)) (hw : 1 ≤ w.length) :
    (wordWalk w)[0]'(by
      cases w with
      | nil => simp at hw
      | cons l ws => simp only [wordWalk, List.flatMap_cons, List.length_append]; have := letterWalk_length_ge4 l; omega) = .base := by
  cases w with
  | nil => simp at hw
  | cons l ws =>
    simp only [wordWalk, List.flatMap_cons]
    rw [List.getElem_append_left (by have := letterWalk_length_ge4 l; omega)]
    exact letterWalk_head_base l

/-- Helper: cyclic indexing on `wordWalk w` satisfies bouquet adjacency at every step. -/
lemma wordWalk_cyc_adj {k : ℕ} (w : List (Lit k)) (hw : 1 ≤ w.length) :
    ∀ j (hj : j < (wordWalk w).length),
      bouquetAdj ((wordWalk w)[j]'hj)
        ((wordWalk w)[(j + 1) % (wordWalk w).length]'(Nat.mod_lt _ (by omega))) := by
  -- Prove a stronger non-cyclic statement on any `u : List (Lit k)` with final target `.base`!
  have haux : ∀ (u : List (Lit k)) (j : ℕ) (hj : j < (wordWalk u).length),
      (∀ (h1 : j + 1 < (wordWalk u).length),
        bouquetAdj ((wordWalk u)[j]'hj) ((wordWalk u)[j + 1]'h1)) ∧
      (j + 1 = (wordWalk u).length → bouquetAdj ((wordWalk u)[j]'hj) .base) := by
    intro u
    induction u with
    | nil => intro j hj; simp [wordWalk] at hj
    | cons l ws ih =>
      intro j hj
      simp only [wordWalk, List.flatMap_cons] at hj ⊢
      have hl4 := letterWalk_length_ge4 l
      by_cases hlt : j < (letterWalk l).length
      · rw [List.getElem_append_left hlt]
        constructor
        · intro h1
          by_cases hlt1 : j + 1 < (letterWalk l).length
          · rw [List.getElem_append_left hlt1]
            exact letterWalk_adj_inner l j hlt1
          · have hjeq : j = (letterWalk l).length - 1 := by omega
            have hws_pos : 1 ≤ ws.length := by
              cases ws with
              | nil => simp only [List.flatMap_nil, List.append_nil] at h1; omega
              | cons _ _ => simp
            rw [List.getElem_append_right (by omega)]
            have hidx0 : j + 1 - (letterWalk l).length = 0 := by omega
            simp only [hidx0]
            have hhead := wordWalk_head_base ws hws_pos
            unfold wordWalk at hhead
            rw [hhead]
            simpa [hjeq] using letterWalk_last_adj_base l
        · intro heq
          have hws_nil : (ws.flatMap letterWalk).length = 0 := by
            rw [List.length_append] at heq; omega
          have hjeq : j = (letterWalk l).length - 1 := by
            rw [List.length_append] at heq; omega
          simpa [hjeq] using letterWalk_last_adj_base l
      · have hj' : j - (letterWalk l).length < (wordWalk ws).length := by
          rw [List.length_append] at hj; unfold wordWalk; omega
        rw [List.getElem_append_right (by omega)]
        obtain ⟨ih1, ih2⟩ := ih (j - (letterWalk l).length) hj'
        constructor
        · intro h1
          rw [List.getElem_append_right (by omega)]
          have hsub : j + 1 - (letterWalk l).length = j - (letterWalk l).length + 1 := by omega
          have h1' : j - (letterWalk l).length + 1 < (wordWalk ws).length := by
            rw [List.length_append] at h1; unfold wordWalk; omega
          simpa [wordWalk, hsub] using ih1 h1'
        · intro heq
          rw [List.length_append] at heq
          exact ih2 (by unfold wordWalk; omega)
  intro j hj
  obtain ⟨h1, h2⟩ := haux w j hj
  by_cases htop : j + 1 < (wordWalk w).length
  · simpa [Nat.mod_eq_of_lt htop] using h1 htop
  · have heq : j + 1 = (wordWalk w).length := by omega
    simp only [heq, Nat.mod_self]
    rw [wordWalk_head_base w hw]
    exact h2 heq

/-- Cyclic no-immediate-reversal on `wordWalk w` whenever `w` is cyclically reduced. -/
lemma wordWalk_cyc_no_rev {k : ℕ} (w : List (Lit k)) (hw : 1 ≤ w.length)
    (hred : ∀ (i : ℕ) (hi : i < w.length),
      w[i] ≠ (w[(i + 1) % w.length]'(Nat.mod_lt _ (by omega))).inv) :
    ∀ j (hj : j < (wordWalk w).length),
      (wordWalk w)[j]'hj ≠
      (wordWalk w)[(j + 2) % (wordWalk w).length]'(Nat.mod_lt _ (by omega)) := by
  have hlen_ge4 : 4 ≤ (wordWalk w).length := by
    cases w with
    | nil => simp at hw
    | cons l ws =>
      simp only [wordWalk, List.flatMap_cons, List.length_append]
      have := letterWalk_length_ge4 l; omega
  -- Helper for non-wrapping steps inside any prefix `u` followed by `nextLit`:
  have haux : ∀ (u : List (Lit k)) (nextLit : Lit k),
      (∀ (i : ℕ) (hi : i + 1 < u.length), u[i]'(by omega) ≠ (u[i + 1]'hi).inv) →
      (∀ (hu : 1 ≤ u.length), u[u.length - 1]'(by omega) ≠ nextLit.inv) →
      ∀ j (hj : j < (wordWalk u).length),
        (∀ h2 : j + 2 < (wordWalk u).length, (wordWalk u)[j]'hj ≠ (wordWalk u)[j + 2]'h2) ∧
        (j + 2 = (wordWalk u).length → (wordWalk u)[j]'hj ≠ .base) ∧
        (j + 1 = (wordWalk u).length → (wordWalk u)[j]'hj ≠
          (letterWalk nextLit)[1]'(by have := letterWalk_length_ge4 nextLit; omega)) := by
    intro u
    induction u with
    | nil => intro _ _ _ j hj; simp [wordWalk] at hj
    | cons l ws ih =>
      intro nextLit hinner hlast j hj
      simp only [wordWalk, List.flatMap_cons] at hj ⊢
      have hl4 := letterWalk_length_ge4 l
      by_cases hlt : j < (letterWalk l).length
      · rw [List.getElem_append_left hlt]
        refine ⟨?_, ?_, ?_⟩
        · intro h2
          by_cases hlt2 : j + 2 < (letterWalk l).length
          · rw [List.getElem_append_left hlt2]
            exact letterWalk_no_rev_inner l j hlt2
          · rw [List.getElem_append_right (by omega)]
            by_cases hlt1 : j + 1 < (letterWalk l).length
            · have hjeq : j = (letterWalk l).length - 2 := by omega
              have hidx0 : j + 2 - (letterWalk l).length = 0 := by omega
              have hws_pos : 1 ≤ ws.length := by
                cases ws with
                | nil => simp only [List.flatMap_nil, List.append_nil] at h2; omega
                | cons _ _ => simp
              simp only [hidx0]
              have hhead := wordWalk_head_base ws hws_pos
              unfold wordWalk at hhead
              rw [hhead]
              simpa [hjeq] using letterWalk_second_last_ne_base l
            · have hjeq : j = (letterWalk l).length - 1 := by omega
              have hidx1 : j + 2 - (letterWalk l).length = 1 := by omega
              cases ws with
              | nil => simp only [List.flatMap_nil, List.append_nil] at h2; omega
              | cons l2 ws2 =>
                simp only [hidx1, List.flatMap_cons]
                rw [List.getElem_append_left (by have := letterWalk_length_ge4 l2; omega)]
                have hne_l : l ≠ l2.inv := by simpa using hinner 0 (by simp)
                simpa [hjeq] using letterWalk_last_ne_second_of_ne_inv hne_l
        · intro heq2
          rw [List.length_append] at heq2
          have hws0 : (ws.flatMap letterWalk).length = 0 := by
            cases ws with
            | nil => simp
            | cons l2 _ =>
              simp only [List.flatMap_cons, List.length_append] at heq2
              have := letterWalk_length_ge4 l2; omega
          have hjeq : j = (letterWalk l).length - 2 := by omega
          simpa [hjeq] using letterWalk_second_last_ne_base l
        · intro heq1
          rw [List.length_append] at heq1
          have hws0 : ws = [] := by
            cases ws with
            | nil => rfl
            | cons l2 _ =>
              simp only [List.flatMap_cons, List.length_append] at heq1
              have := letterWalk_length_ge4 l2; omega
          subst hws0
          have hjeq : j = (letterWalk l).length - 1 := by simp at heq1; omega
          have hne_l : l ≠ nextLit.inv := by simpa using hlast (by simp)
          simpa [hjeq] using letterWalk_last_ne_second_of_ne_inv hne_l
      · have hj' : j - (letterWalk l).length < (wordWalk ws).length := by
          rw [List.length_append] at hj; unfold wordWalk; omega
        rw [List.getElem_append_right (by omega)]
        have hinner' : ∀ i (hi : i + 1 < ws.length), ws[i]'(by omega) ≠ (ws[i + 1]'hi).inv := by
          intro i hi
          have h := hinner (i + 1) (by simp; omega)
          simpa only [List.getElem_cons_succ] using h
        have hlast' : ∀ (hws : 1 ≤ ws.length), ws[ws.length - 1]'(by omega) ≠ nextLit.inv := by
          intro hws
          have h := hlast (by simp)
          simp only [List.length_cons, Nat.add_sub_cancel] at h
          have hget : (l :: ws)[ws.length]'(by simp) = ws[ws.length - 1]'(by omega) := by
            have hws_eq : ws.length = (ws.length - 1) + 1 := by omega
            calc (l :: ws)[ws.length]'(by simp)
                = (l :: ws)[(ws.length - 1) + 1]'(by simp; omega) := by congr 1
              _ = ws[ws.length - 1]'(by omega) := List.getElem_cons_succ ..
          rwa [hget] at h
        obtain ⟨ih1, ih2, ih3⟩ := ih nextLit hinner' hlast' (j - (letterWalk l).length) hj'
        refine ⟨?_, ?_, ?_⟩
        · intro h2
          rw [List.getElem_append_right (by omega)]
          have hsub : j + 2 - (letterWalk l).length = j - (letterWalk l).length + 2 := by omega
          have h2' : j - (letterWalk l).length + 2 < (wordWalk ws).length := by
            rw [List.length_append] at h2; unfold wordWalk; omega
          simpa [wordWalk, hsub] using ih1 h2'
        · intro heq2
          rw [List.length_append] at heq2
          exact ih2 (by unfold wordWalk; omega)
        · intro heq1
          rw [List.length_append] at heq1
          exact ih3 (by unfold wordWalk; omega)
  let firstLit := w[0]'(by omega)
  have hinner : ∀ i (hi : i + 1 < w.length), w[i]'(by omega) ≠ (w[i + 1]'hi).inv := by
    intro i hi
    have h := hred i (by omega)
    simpa [Nat.mod_eq_of_lt hi] using h
  have hlast : ∀ (_ : 1 ≤ w.length), w[w.length - 1]'(by omega) ≠ firstLit.inv := by
    intro _
    have h := hred (w.length - 1) (by omega)
    have hmod : (w.length - 1 + 1) % w.length = 0 := by
      have : w.length - 1 + 1 = w.length := by omega
      rw [this, Nat.mod_self]
    simpa [firstLit, hmod] using h
  intro j hj
  obtain ⟨h1, h2, h3⟩ := haux w firstLit hinner hlast j hj
  by_cases hlt2 : j + 2 < (wordWalk w).length
  · simpa [Nat.mod_eq_of_lt hlt2] using h1 hlt2
  · by_cases heq2 : j + 2 = (wordWalk w).length
    · simp only [heq2, Nat.mod_self]
      rw [wordWalk_head_base w hw]
      exact h2 heq2
    · have heq1 : j + 1 = (wordWalk w).length := by omega
      have hmod1 : (j + 2) % (wordWalk w).length = 1 := by
        have : j + 2 = (wordWalk w).length + 1 := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      simp only [hmod1]
      have hidx1 : (wordWalk w)[1]'(by omega) =
          (letterWalk firstLit)[1]'(by have := letterWalk_length_ge4 firstLit; omega) := by
        cases w with
        | nil => simp at hw
        | cons l ws =>
          simp only [firstLit, wordWalk, List.flatMap_cons, List.getElem_cons_zero]
          rw [List.getElem_append_left (by have := letterWalk_length_ge4 l; omega)]
      rw [hidx1]
      exact h3 heq1

lemma MarkedPres.walkVert_adj (P : MarkedPres) (r : Fin P.numRels) (j : Fin (P.walkLen r)) :
    bouquetAdj (P.walkVert r j) (P.walkVert r (nextIdx (by have := P.walkLen_ge7 r; omega) j)) :=
  wordWalk_cyc_adj (P.rels r) (P.rel_nonempty r) j.val j.isLt

lemma MarkedPres.walkVert_no_rev (P : MarkedPres) (r : Fin P.numRels) (j : Fin (P.walkLen r)) :
    P.walkVert r j ≠ P.walkVert r (nextIdx (by have := P.walkLen_ge7 r; omega)
      (nextIdx (by have := P.walkLen_ge7 r; omega) j)) := by
  have h := wordWalk_cyc_no_rev (P.rels r) (P.rel_nonempty r) (P.rel_cyc_red r) j.val j.isLt
  have hmod : ((j.val + 1) % P.walkLen r + 1) % P.walkLen r = (j.val + 2) % P.walkLen r := by
    rw [Nat.mod_add_mod]
  unfold MarkedPres.walkVert nextIdx
  simpa [MarkedPres.walkLen, hmod] using h

/-! ## Section 3: The 3-ring triangulated presentation graph `presGraph P` -/

inductive PresV (P : MarkedPres) where
  | bouq : BouquetV P.numLong → PresV P
  | ring : (r : Fin P.numRels) → (layer : Fin 3) → Fin (P.walkLen r) → PresV P
  | tip : Fin P.numRels → PresV P
  deriving DecidableEq

lemma presV_ring_idx_eq {P : MarkedPres} {r : Fin P.numRels} {l : Fin 3}
    {j₁ j₂ : Fin (P.walkLen r)} (h : PresV.ring r l j₁ = PresV.ring r l j₂) : j₁ = j₂ := by
  cases h; rfl

/-- Equivalence packaging `PresV P` as a finite sum + sigma type. -/
def presVEquiv (P : MarkedPres) :
    PresV P ≃ BouquetV P.numLong ⊕ ((r : Fin P.numRels) × (Fin 3 × Fin (P.walkLen r))) ⊕ Fin P.numRels where
  toFun
    | .bouq v => Sum.inl v
    | .ring r l j => Sum.inr (Sum.inl ⟨r, l, j⟩)
    | .tip r => Sum.inr (Sum.inr r)
  invFun
    | Sum.inl v => .bouq v
    | Sum.inr (Sum.inl ⟨r, l, j⟩) => .ring r l j
    | Sum.inr (Sum.inr r) => .tip r
  left_inv v := by cases v <;> rfl
  right_inv x := by rcases x with v | (⟨r, l, j⟩ | r) <;> rfl

instance instFintypePresV (P : MarkedPres) : Fintype (PresV P) :=
  Fintype.ofEquiv _ (presVEquiv P).symm

noncomputable instance instLinearOrderPresV (P : MarkedPres) : LinearOrder (PresV P) :=
  let L := LinearOrder.lift' (Fintype.equivFin (PresV P)) (Fintype.equivFin (PresV P)).injective
  { L with
    toDecidableEq := inferInstance
    compare := fun a b => @compareOfLessAndEq (PresV P) a b L.toLT (L.toDecidableLT a b) inferInstance
    compare_eq_compareOfLessAndEq := fun _ _ => rfl }

theorem card_presV (P : MarkedPres) :
    Fintype.card (PresV P) = 4 + 6 * P.numLong + ∑ r : Fin P.numRels, (3 * P.walkLen r + 1) := by
  rw [Fintype.card_congr (presVEquiv P), Fintype.card_sum, Fintype.card_sum,
      card_bouquetV, Fintype.card_sigma, Fintype.card_fin]
  have hsum : ∑ r : Fin P.numRels, Fintype.card (Fin 3 × Fin (P.walkLen r)) + P.numRels =
      ∑ r : Fin P.numRels, (3 * P.walkLen r + 1) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    congr 1
    apply Finset.sum_congr rfl
    intro r _
    simp [Fintype.card_prod]
  omega

/-- Layer depth: bouquet = 0, rings = 1, 2, 3, tips = 4. -/
def presDepth {P : MarkedPres} : PresV P → ℕ
  | .bouq _ => 0
  | .ring _ l _ => l.val + 1
  | .tip _ => 4

/-- Downward map from ring layer `l` to the layer immediately below it. -/
def presDown (P : MarkedPres) (r : Fin P.numRels) : (l : Fin 3) → Fin (P.walkLen r) → PresV P
  | ⟨0, _⟩, j => .bouq (P.walkVert r j)
  | ⟨1, _⟩, j => .ring r ⟨0, by omega⟩ j
  | ⟨2, _⟩, j => .ring r ⟨1, by omega⟩ j

lemma presDepth_down (P : MarkedPres) (r : Fin P.numRels) (l : Fin 3) (j : Fin (P.walkLen r)) :
    presDepth (presDown P r l j) = l.val := by
  fin_cases l <;> rfl

/-- Directed adjacency of `presGraph P` (asymmetric: each undirected edge appears once). -/
def presDir (P : MarkedPres) : PresV P → PresV P → Prop
  | .bouq u, .bouq v => bouquetDir u v
  | .ring r l j, .ring r' l' j' =>
      (r = r' ∧ l = l' ∧ j'.val = (j.val + 1) % P.walkLen r) ∨
      (.ring r' l' j' = presDown P r l j) ∨
      (.ring r' l' j' = presDown P r l (nextIdx (by have := P.walkLen_ge7 r; omega) j))
  | .ring r l j, .bouq v =>
      .bouq v = presDown P r l j ∨
      .bouq v = presDown P r l (nextIdx (by have := P.walkLen_ge7 r; omega) j)
  | .tip r, .ring r' l' _ => r = r' ∧ l'.val = 2
  | _, _ => False

def presAdj (P : MarkedPres) (u v : PresV P) : Prop :=
  presDir P u v ∨ presDir P v u

lemma presDir_loopless (P : MarkedPres) (v : PresV P) : ¬ presDir P v v := by
  cases v with
  | bouq u => exact bouquetDir_loopless u
  | tip r => simp [presDir]
  | ring r l j =>
    simp only [presDir, not_or]
    have hL := P.walkLen_ge7 r
    have hj := j.isLt
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨_, _, hmod⟩
      by_cases htop : j.val + 1 = P.walkLen r
      · rw [htop, Nat.mod_self] at hmod; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hmod; omega
    · intro heq
      have := congrArg presDepth heq
      rw [presDepth_down] at this
      simp [presDepth] at this
    · intro heq
      have := congrArg presDepth heq
      rw [presDepth_down] at this
      simp [presDepth] at this

/-- The finite simple presentation graph `presGraph P`. -/
def presGraph (P : MarkedPres) : FinGraph (PresV P) where
  adj := presAdj P
  symm h := h.symm
  loopless v h := by rcases h with h | h <;> exact presDir_loopless P v h

lemma presDown_adj_next (P : MarkedPres) (r : Fin P.numRels) (l : Fin 3) (j : Fin (P.walkLen r)) :
    (presGraph P).adj (presDown P r l j)
      (presDown P r l (nextIdx (by have := P.walkLen_ge7 r; omega) j)) := by
  fin_cases l
  · -- `l = 0`: bouquet adjacency
    have ha := P.walkVert_adj r j
    rcases ha with h | h
    · exact Or.inl h
    · exact Or.inr h
  · -- `l = 1`: ring 0 adjacency
    left; exact Or.inl ⟨rfl, rfl, rfl⟩
  · -- `l = 2`: ring 1 adjacency
    left; exact Or.inl ⟨rfl, rfl, rfl⟩

lemma presDown_ne_next (P : MarkedPres) (r : Fin P.numRels) (l : Fin 3) (j : Fin (P.walkLen r)) :
    presDown P r l j ≠ presDown P r l (nextIdx (by have := P.walkLen_ge7 r; omega) j) :=
  fun h => (presGraph P).loopless _ (h ▸ presDown_adj_next P r l j)

lemma presDown_no_rev (P : MarkedPres) (r : Fin P.numRels) (l : Fin 3) (j : Fin (P.walkLen r)) :
    presDown P r l j ≠
      presDown P r l (nextIdx (by have := P.walkLen_ge7 r; omega)
        (nextIdx (by have := P.walkLen_ge7 r; omega) j)) := by
  have hL := P.walkLen_ge7 r
  fin_cases l
  · intro h
    exact P.walkVert_no_rev r j (PresV.bouq.inj h)
  · intro h
    have hfj : j = nextIdx (by omega) (nextIdx (by omega) j) := presV_ring_idx_eq h
    have hval := congrArg Fin.val hfj
    dsimp only [nextIdx] at hval
    rw [Nat.mod_add_mod] at hval
    have hj := j.isLt
    by_cases h1 : j.val + 2 < P.walkLen r
    · rw [Nat.mod_eq_of_lt h1] at hval; omega
    · have h2 : j.val + 2 - P.walkLen r < P.walkLen r := by omega
      have h3 : (j.val + 2) % P.walkLen r = j.val + 2 - P.walkLen r := by
        conv_lhs => rw [show j.val + 2 = P.walkLen r + (j.val + 2 - P.walkLen r) by omega]
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt h2]
      rw [h3] at hval; omega
  · intro h
    have hfj : j = nextIdx (by omega) (nextIdx (by omega) j) := presV_ring_idx_eq h
    have hval := congrArg Fin.val hfj
    dsimp only [nextIdx] at hval
    rw [Nat.mod_add_mod] at hval
    have hj := j.isLt
    by_cases h1 : j.val + 2 < P.walkLen r
    · rw [Nat.mod_eq_of_lt h1] at hval; omega
    · have h2 : j.val + 2 - P.walkLen r < P.walkLen r := by omega
      have h3 : (j.val + 2) % P.walkLen r = j.val + 2 - P.walkLen r := by
        conv_lhs => rw [show j.val + 2 = P.walkLen r + (j.val + 2 - P.walkLen r) by omega]
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt h2]
      rw [h3] at hval; omega

/-- Every edge in `presGraph P` changes `presDepth` by at most 1. -/
lemma presAdj_depth_diff {P : MarkedPres} {u v : PresV P} (h : (presGraph P).adj u v) :
    presDepth u ≤ presDepth v + 1 ∧ presDepth v ≤ presDepth u + 1 := by
  have hdir : ∀ x y, presDir P x y → presDepth x ≤ presDepth y + 1 ∧ presDepth y ≤ presDepth x + 1 := by
    intro x y hd
    cases x <;> cases y <;> simp only [presDir] at hd
    · simp [presDepth]
    · rcases hd with heq | heq <;> rw [heq, presDepth_down] <;> simp only [presDepth] <;> omega
    · rcases hd with ⟨_, rfl, _⟩ | heq | heq
      · simp [presDepth]
      · rw [heq, presDepth_down]; simp only [presDepth]; omega
      · rw [heq, presDepth_down]; simp only [presDepth]; omega
    · obtain ⟨_, hl⟩ := hd
      simp [presDepth, hl]
  rcases h with h1 | h2
  · exact hdir u v h1
  · exact (hdir v u h2).symm

/-- Adjacent vertices at the same depth in `presGraph P` are either bouquet-adjacent or consecutive
in the same ring. -/
lemma presAdj_same_depth_ring {P : MarkedPres} {r r' : Fin P.numRels} {l l' : Fin 3}
    {j : Fin (P.walkLen r)} {j' : Fin (P.walkLen r')} (hl : l = l')
    (h : (presGraph P).adj (.ring r l j) (.ring r' l' j')) :
    r = r' ∧
      (j'.val = (j.val + 1) % P.walkLen r ∨ j.val = (j'.val + 1) % P.walkLen r') := by
  subst hl
  rcases h with hd | hd <;> simp only [presDir] at hd
  · rcases hd with ⟨rfl, _, hm⟩ | heq | heq
    · exact ⟨rfl, Or.inl hm⟩
    · have := congrArg presDepth heq; rw [presDepth_down] at this; simp [presDepth] at this
    · have := congrArg presDepth heq; rw [presDepth_down] at this; simp [presDepth] at this
  · rcases hd with ⟨rfl, _, hm⟩ | heq | heq
    · exact ⟨rfl, Or.inr hm⟩
    · have := congrArg presDepth heq; rw [presDepth_down] at this; simp [presDepth] at this
    · have := congrArg presDepth heq; rw [presDepth_down] at this; simp [presDepth] at this

/-- Every depth level of `presGraph P` is internally triangle-free. -/
lemma presGraph_same_depth_triangle_free (P : MarkedPres) {u v w : PresV P}
    (huv : (presGraph P).adj u v) (hvw : (presGraph P).adj v w) (hwu : (presGraph P).adj w u)
    (hd1 : presDepth u = presDepth v) (hd2 : presDepth v = presDepth w) : False := by
  cases u with
  | bouq a =>
    cases v with
    | bouq b =>
      cases w with
      | bouq c => exact bouquet_triangle_free a b c huv hvw hwu
      | ring _ _ _ => simp [presDepth] at hd2
      | tip _ => simp [presDepth] at hd2
    | ring _ _ _ => simp [presDepth] at hd1
    | tip _ => simp [presDepth] at hd1
  | tip r =>
    cases v with
    | tip r' => rcases huv with h | h <;> simp [presDir] at h
    | bouq _ => simp [presDepth] at hd1
    | ring _ l _ => simp [presDepth] at hd1; have := l.isLt; omega
  | ring r1 l1 j1 =>
    cases v with
    | bouq _ => simp [presDepth] at hd1
    | tip _ => simp [presDepth] at hd1; have := l1.isLt; omega
    | ring r2 l2 j2 =>
      have hl12 : l1 = l2 := Fin.ext (by simp [presDepth] at hd1; omega)
      subst hl12
      cases w with
      | bouq _ => simp [presDepth] at hd2
      | tip _ => simp [presDepth] at hd2; have := l1.isLt; omega
      | ring r3 l3 j3 =>
        have hl23 : l1 = l3 := Fin.ext (by simp [presDepth] at hd2; omega)
        subst hl23
        obtain ⟨rfl, h12⟩ := presAdj_same_depth_ring rfl huv
        obtain ⟨rfl, h23⟩ := presAdj_same_depth_ring rfl hvw
        obtain ⟨_, h31⟩ := presAdj_same_depth_ring rfl hwu
        have hL := P.walkLen_ge7 r1
        have h1 := j1.isLt; have h2 := j2.isLt; have h3 := j3.isLt
        have hstep : ∀ a b : ℕ, a < P.walkLen r1 → b < P.walkLen r1 →
            (b = (a + 1) % P.walkLen r1 ∨ a = (b + 1) % P.walkLen r1) →
            b = a + 1 ∨ a = b + 1 ∨ (a = 0 ∧ b + 1 = P.walkLen r1) ∨ (b = 0 ∧ a + 1 = P.walkLen r1) := by
          intro a b ha hb h
          rcases h with h | h
          · by_cases ht : a + 1 = P.walkLen r1
            · rw [ht, Nat.mod_self] at h; right; right; right; exact ⟨h, ht⟩
            · rw [Nat.mod_eq_of_lt (by omega)] at h; left; exact h
          · by_cases ht : b + 1 = P.walkLen r1
            · rw [ht, Nat.mod_self] at h; right; right; left; exact ⟨h, ht⟩
            · rw [Nat.mod_eq_of_lt (by omega)] at h; right; left; exact h
        have s12 := hstep j1.val j2.val h1 h2 h12
        have s23 := hstep j2.val j3.val h2 h3 h23
        have s31 := hstep j3.val j1.val h3 h1 h31
        omega

/-- Downward neighbors of `ring r l j` are exclusively `presDown P r l j` and `presDown P r l (nextIdx j)`. -/
lemma presAdj_down_of_ring {P : MarkedPres} {r : Fin P.numRels} {l : Fin 3} {j : Fin (P.walkLen r)}
    {v : PresV P} (hadj : (presGraph P).adj (.ring r l j) v) (hdep : presDepth v < l.val + 1) :
    v = presDown P r l j ∨ v = presDown P r l (nextIdx (by have := P.walkLen_ge7 r; omega) j) := by
  rcases hadj with hd | hd
  · cases v with
    | bouq b => exact hd
    | ring r' l' j' =>
      rcases hd with ⟨_, rfl, _⟩ | h1 | h2
      · simp [presDepth] at hdep
      · exact Or.inl h1
      · exact Or.inr h2
    | tip _ => simp [presDir] at hd
  · cases v with
    | bouq _ => simp [presDir] at hd
    | tip _ => simp [presDepth] at hdep; have := l.isLt; omega
    | ring r' l' j' =>
      rcases hd with ⟨_, rfl, _⟩ | h1 | h2
      · simp [presDepth] at hdep
      · have := congrArg presDepth h1; rw [presDepth_down] at this; simp [presDepth] at this hdep; omega
      · have := congrArg presDepth h2; rw [presDepth_down] at this; simp [presDepth] at this hdep; omega

/-- **Theorem (`presGraph_isK4Free`):** Every 3-ring triangulated presentation graph is `K₄`-free. -/
theorem presGraph_isK4Free (P : MarkedPres) : IsK4Free (presGraph P) := by
  intro a b c d hab hac had hbc hbd hcd ⟨e_ab, e_ac, e_ad, e_bc, e_bd, e_cd⟩
  -- Helper: any two adjacent vertices `u, v` at depth `d + 1` have at most 1 common neighbor at depth `d`!
  have hcommon_down : ∀ (u v x y : PresV P),
      u ≠ v → x ≠ y →
      presDepth u = presDepth v → presDepth x = presDepth y → presDepth u = presDepth x + 1 →
      (presGraph P).adj u v → (presGraph P).adj u x → (presGraph P).adj u y →
      (presGraph P).adj v x → (presGraph P).adj v y → False := by
    intro u v x y huv hxy hduv hdxy hstep auv aux auy avx avy
    cases u with
    | bouq _ => simp [presDepth] at hstep
    | tip _ =>
      cases v with
      | tip _ => rcases auv with h | h <;> simp [presDir] at h
      | bouq _ => simp [presDepth] at hduv
      | ring _ l' _ => simp [presDepth] at hduv; have := l'.isLt; omega
    | ring r l j =>
      cases v with
      | bouq _ => simp [presDepth] at hduv
      | tip _ => simp [presDepth] at hduv; have := l.isLt; omega
      | ring r' l' j' =>
        have hl : l = l' := Fin.ext (by simp [presDepth] at hduv; omega)
        subst hl
        obtain ⟨rfl, hjj'⟩ := presAdj_same_depth_ring rfl auv
        have hL := P.walkLen_ge7 r
        have hL0 : 0 < P.walkLen r := by omega
        have hstep' : l.val + 1 = presDepth x + 1 := hstep
        have hdx : presDepth x < l.val + 1 := by omega
        have hdy : presDepth y < l.val + 1 := by omega
        have hux := presAdj_down_of_ring aux hdx
        have huy := presAdj_down_of_ring auy hdy
        have hvx := presAdj_down_of_ring avx hdx
        have hvy := presAdj_down_of_ring avy hdy
        have hpair : ∀ (j₁ : Fin (P.walkLen r)),
            let j₂ := nextIdx hL0 j₁
            (x = presDown P r l j₁ ∨ x = presDown P r l j₂) →
            (y = presDown P r l j₁ ∨ y = presDown P r l j₂) →
            (x = presDown P r l j₂ ∨ x = presDown P r l (nextIdx hL0 j₂)) →
            (y = presDown P r l j₂ ∨ y = presDown P r l (nextIdx hL0 j₂)) → False := by
          intro j₁ j₂ hx1 hy1 hx2 hy2
          have hne := presDown_no_rev P r l j₁
          have hx_eq : x = presDown P r l j₂ := by
            rcases hx1 with h1 | h1
            · rcases hx2 with h2 | h2
              · exact h2
              · exact False.elim (hne (h1.symm.trans h2))
            · exact h1
          have hy_eq : y = presDown P r l j₂ := by
            rcases hy1 with h1 | h1
            · rcases hy2 with h2 | h2
              · exact h2
              · exact False.elim (hne (h1.symm.trans h2))
            · exact h1
          exact hxy (hx_eq.trans hy_eq.symm)
        rcases hjj' with h1 | h2
        · have hj'_eq : j' = nextIdx hL0 j := Fin.ext h1
          rw [hj'_eq] at hvx hvy
          exact hpair j hux huy hvx hvy
        · have hj_eq : j = nextIdx hL0 j' := Fin.ext h2
          rw [hj_eq] at hux huy
          exact hpair j' hvx hvy hux huy
  -- Since every edge changes depth by ≤ 1, all 4 depths lie in `{m, m+1}` where `m = min`.
  -- By pigeonhole (since no 3 vertices have the same depth by `same_depth_triangle_free`),
  -- exactly 2 vertices have depth `m` and 2 have depth `m + 1`!
  have d_ab := presAdj_depth_diff e_ab; have d_ac := presAdj_depth_diff e_ac
  have d_ad := presAdj_depth_diff e_ad; have d_bc := presAdj_depth_diff e_bc
  have d_bd := presAdj_depth_diff e_bd; have d_cd := presAdj_depth_diff e_cd
  -- Case split on which pairs share the same depth among the 4 vertices:
  by_cases h1 : presDepth a = presDepth b
  · by_cases h2 : presDepth a = presDepth c
    · exact presGraph_same_depth_triangle_free P e_ab e_bc (presGraph P |>.symm e_ac) h1 (h1.symm.trans h2)
    · by_cases h3 : presDepth a = presDepth d
      · exact presGraph_same_depth_triangle_free P e_ab e_bd (presGraph P |>.symm e_ad) h1 (h1.symm.trans h3)
      · have hcd_eq : presDepth c = presDepth d := by omega
        by_cases hgt : presDepth a = presDepth c + 1
        · exact hcommon_down a b c d hab hcd h1 hcd_eq hgt e_ab e_ac e_ad e_bc e_bd
        · exact hcommon_down c d a b hcd hab hcd_eq h1 (by omega) e_cd
            ((presGraph P).symm e_ac) ((presGraph P).symm e_bc)
            ((presGraph P).symm e_ad) ((presGraph P).symm e_bd)
  · by_cases h2 : presDepth a = presDepth c
    · by_cases h3 : presDepth a = presDepth d
      · exact presGraph_same_depth_triangle_free P e_ac e_cd (presGraph P |>.symm e_ad) h2 (h2.symm.trans h3)
      · have hbd_eq : presDepth b = presDepth d := by omega
        by_cases hgt : presDepth a = presDepth b + 1
        · exact hcommon_down a c b d hac hbd h2 hbd_eq hgt e_ac e_ab e_ad ((presGraph P).symm e_bc) e_cd
        · exact hcommon_down b d a c hbd hac hbd_eq h2 (by omega) e_bd
            ((presGraph P).symm e_ab) e_bc ((presGraph P).symm e_ad) ((presGraph P).symm e_cd)
    · have hbc_eq : presDepth b = presDepth c := by omega
      by_cases h3 : presDepth b = presDepth d
      · exact presGraph_same_depth_triangle_free P e_bc e_cd (presGraph P |>.symm e_bd) hbc_eq (hbc_eq.symm.trans h3)
      · have had_eq : presDepth a = presDepth d := by omega
        by_cases hgt : presDepth a = presDepth b + 1
        · exact hcommon_down a d b c had hbc had_eq hbc_eq hgt e_ad e_ab e_ac
            ((presGraph P).symm e_bd) ((presGraph P).symm e_cd)
        · exact hcommon_down b c a d hbc had hbc_eq had_eq (by omega) e_bc
            ((presGraph P).symm e_ab) e_bd ((presGraph P).symm e_ac) e_cd

/-! ## Section 4: Uniqueness of the chordless 4-cycle `zSquare P` -/

/-- The unique essential 4-cycle in `presGraph P` (the `z`-cycle in the bouquet). -/
def zSquare (P : MarkedPres) : Finset (PresV P × PresV P) :=
  {ordEdge (.bouq .base) (.bouq (.zNode ⟨0, by omega⟩)),
   ordEdge (.bouq (.zNode ⟨0, by omega⟩)) (.bouq (.zNode ⟨1, by omega⟩)),
   ordEdge (.bouq (.zNode ⟨1, by omega⟩)) (.bouq (.zNode ⟨2, by omega⟩)),
   ordEdge (.bouq (.zNode ⟨2, by omega⟩)) (.bouq .base)}

/-- General graph-theory characterization: any chordless square `A ∈ chordlessSquares G` is a
4-cycle on 4 pairwise distinct vertices `x₀, x₁, x₂, x₃` with no chord in `G`. -/
lemma chordlessSquare_vertices {V : Type*} [Fintype V] [LinearOrder V] (G : FinGraph V)
    {A : Finset (V × V)} (hA : A ∈ chordlessSquares G) :
    ∃ x0 x1 x2 x3 : V,
      x0 ≠ x1 ∧ x0 ≠ x2 ∧ x0 ≠ x3 ∧ x1 ≠ x2 ∧ x1 ≠ x3 ∧ x2 ≠ x3 ∧
      G.adj x0 x1 ∧ G.adj x1 x2 ∧ G.adj x2 x3 ∧ G.adj x3 x0 ∧
      ¬ G.adj x0 x2 ∧ ¬ G.adj x1 x3 ∧
      A = {ordEdge x0 x1, ordEdge x1 x2, ordEdge x2 x3, ordEdge x3 x0} := by
  obtain ⟨hAsq, hnoCh⟩ := mem_filter.mp hA
  obtain ⟨hApow, hAcard, hArank, hnoTri⟩ := mem_filter.mp hAsq
  have hAsub : A ⊆ edges G := mem_powerset.mp hApow
  -- Must have a component `C₀` of card 4: else every `C` has card ≤ 3, so some `C` has
  -- `|compEdges| > C.card - 1`, forcing `C.card = 3, |compEdges| = 3` (a triangle `⊆ A`!)
  have hex4 : ∃ C₀ ∈ comps A, 4 ≤ C₀.card := by
    by_contra hall
    push Not at hall
    have hex_cyc : ∃ C ∈ comps A, C.card - 1 < (compEdges A C).card := by
      by_contra hle_all
      push Not at hle_all
      have hsum : ∑ C ∈ comps A, (compEdges A C).card ≤ ∑ C ∈ comps A, (C.card - 1) :=
        Finset.sum_le_sum hle_all
      rw [sum_compEdges_card, ← rank_eq_sum] at hsum
      omega
    obtain ⟨C, hC, hlt⟩ := hex_cyc
    have hle3 : C.card ≤ 3 := Nat.lt_succ_iff.mp (hall C hC)
    have h2 := two_mul_compEdges_le G hAsub hC
    have hge1 := comps_nonempty hC
    have hC3 : C.card = 3 := by
      have : C.card = 1 ∨ C.card = 2 ∨ C.card = 3 := by omega
      rcases this with h | h | h <;> rw [h] at h2 hlt ⊢ <;> omega
    have hce3 : (compEdges A C).card = 3 := by rw [hC3] at h2 hlt; omega
    obtain ⟨a, b, c, hab, hbc, hCeq⟩ := finset_card_three_ordered hC3
    have hsub_tri : compEdges A C ⊆ triOf a b c := by
      intro e he
      obtain ⟨h1, h2'⟩ := compEdges_both_mem hC he
      rw [hCeq] at h1 h2'
      have hlt_e := lt_of_mem_edges G (hAsub (mem_filter.mp he).1)
      simp only [mem_insert, mem_singleton] at h1 h2'
      simp only [triOf, mem_insert, mem_singleton]
      rcases e with ⟨u, v⟩; dsimp only at h1 h2' hlt_e
      rcases h1 with rfl | rfl | rfl <;> rcases h2' with rfl | rfl | rfl
      · exact False.elim (lt_irrefl _ hlt_e)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr rfl)
      · exact False.elim (lt_asymm hab hlt_e)
      · exact False.elim (lt_irrefl _ hlt_e)
      · exact Or.inr (Or.inl rfl)
      · exact False.elim (lt_asymm (lt_trans hab hbc) hlt_e)
      · exact False.elim (lt_asymm hbc hlt_e)
      · exact False.elim (lt_irrefl _ hlt_e)
    have hne1 : (a, b) ≠ (b, c) := fun h => ne_of_lt hab (Prod.mk.inj h).1
    have hne2 : (a, b) ≠ (a, c) := fun h => ne_of_lt hbc (Prod.mk.inj h).2
    have hne3 : (b, c) ≠ (a, c) := fun h => ne_of_lt hab (Prod.mk.inj h).1.symm
    have htri_c : (triOf a b c).card = 3 := by
      unfold triOf
      rw [card_insert_of_notMem (by simp [hne1, hne2]),
          card_insert_of_notMem (by simp [hne3]), card_singleton]
    have hce_eq : compEdges A C = triOf a b c :=
      Finset.eq_of_subset_of_card_le hsub_tri (by omega)
    have hTsubA : triOf a b c ⊆ A := hce_eq ▸ filter_subset _ _
    have habA : (a, b) ∈ A := hTsubA (by simp [triOf])
    have hbcA : (b, c) ∈ A := hTsubA (by simp [triOf])
    have hacA : (a, c) ∈ A := hTsubA (by simp [triOf])
    have e1 : G.adj a b := adj_of_mem_edges G (hAsub habA)
    have e2 : G.adj b c := adj_of_mem_edges G (hAsub hbcA)
    have e3 : G.adj a c := adj_of_mem_edges G (hAsub hacA)
    exact hnoTri (triOf a b c) (triOf_mem_triangles G hab hbc e1 e2 e3) hTsubA
  obtain ⟨C₀, hC₀, hC₀_ge⟩ := hex4
  have hC₀_le : C₀.card - 1 ≤ rank A := by
    rw [rank_eq_sum]
    exact Finset.single_le_sum (f := fun X : Finset V => X.card - 1) (fun _ _ => Nat.zero_le _) hC₀
  have hC₀_card : C₀.card = 4 := by omega
  have hother : ∀ C ∈ comps A, C ≠ C₀ → C.card = 1 := by
    intro C hC hne
    have hsum : (C₀.card - 1) + ∑ X ∈ (comps A).erase C₀, (X.card - 1) = 3 := by
      rw [Finset.add_sum_erase (comps A) (fun X : Finset V => X.card - 1) hC₀, ← rank_eq_sum, hArank]
    have hle : C.card - 1 ≤ ∑ X ∈ (comps A).erase C₀, (X.card - 1) :=
      Finset.single_le_sum (f := fun X : Finset V => X.card - 1) (fun _ _ => Nat.zero_le _)
        (mem_erase.mpr ⟨hne, hC⟩)
    have h1 := comps_nonempty hC
    omega
  obtain ⟨v0, v1, v2, v3, h01, h12, h23, hC0eq⟩ := finset_card_four_ordered hC₀_card
  have h02 : v0 < v2 := lt_trans h01 h12
  have h03 : v0 < v3 := lt_trans h02 h23
  have h13 : v1 < v3 := lt_trans h12 h23
  let K : Finset (V × V) := {(v0, v1), (v0, v2), (v0, v3), (v1, v2), (v1, v3), (v2, v3)}
  have hKcard : K.card = 6 := by
    unfold K
    rw [card_insert_of_notMem (by simp [ne_of_lt h01, ne_of_lt h12, ne_of_lt h13]),
        card_insert_of_notMem (by simp [ne_of_lt h01, ne_of_lt h02, ne_of_lt h23]),
        card_insert_of_notMem (by simp [ne_of_lt h01, ne_of_lt h02]),
        card_insert_of_notMem (by simp [ne_of_lt h12, ne_of_lt h23]),
        card_insert_of_notMem (by simp [ne_of_lt h12]),
        card_singleton]
  have hA_sub_K : A ⊆ K := by
    intro e he
    have hC1 : compOf A e.1 ∈ comps A := mem_image_of_mem _ (mem_univ e.1)
    have h1C0 : e.1 ∈ C₀ := by
      by_cases heq : compOf A e.1 = C₀
      · exact heq ▸ mem_compOf_self A e.1
      · exfalso
        have hc1 := hother _ hC1 heq
        have h1 : e.1 ∈ compOf A e.1 := mem_compOf_self A e.1
        have h2 : e.2 ∈ compOf A e.1 := mem_compOf_iff.mpr (.single (Or.inl he))
        have hne : e.1 ≠ e.2 := ne_of_lt (lt_of_mem_edges G (hAsub he))
        have hs : ({e.1, e.2} : Finset V) ⊆ compOf A e.1 := by
          intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
        have := (card_pair hne) ▸ card_le_card hs
        omega
    obtain ⟨h1, h2⟩ := compEdges_both_mem hC₀ (mem_filter.mpr ⟨he, h1C0⟩)
    rw [hC0eq] at h1 h2
    have hlt := lt_of_mem_edges G (hAsub he)
    simp only [mem_insert, mem_singleton] at h1 h2
    simp only [K, mem_insert, mem_singleton]
    rcases e with ⟨a, b⟩; dsimp only at h1 h2 hlt
    rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl | rfl
    · exact False.elim (lt_irrefl _ hlt)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact False.elim (lt_asymm h01 hlt)
    · exact False.elim (lt_irrefl _ hlt)
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact False.elim (lt_asymm h02 hlt)
    · exact False.elim (lt_asymm h12 hlt)
    · exact False.elim (lt_irrefl _ hlt)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    · exact False.elim (lt_asymm h03 hlt)
    · exact False.elim (lt_asymm h13 hlt)
    · exact False.elim (lt_asymm h23 hlt)
    · exact False.elim (lt_irrefl _ hlt)
  -- Helper: if any edge `(a, b) ∈ K` is NOT in `A`, then `¬ G.adj a b` (else chord!)
  have hnot_adj_of_not_mem : ∀ a b : V, a ∈ C₀ → b ∈ C₀ → a < b → (a, b) ∉ A → ¬ G.adj a b := by
    intro a b ha hb hab hnot hadj
    apply hnoCh
    refine ⟨(a, b), (mem_edges_iff G).mpr ⟨hab, hadj⟩, hnot, ?_⟩
    obtain ⟨u, _, hu⟩ := mem_image.mp hC₀
    rw [← hu] at ha hb
    exact (reachA_symm (mem_compOf_iff.mp ha)).trans (mem_compOf_iff.mp hb)
  -- Helper: no 3-element subset of `{v0, v1, v2, v3}` can have all 3 edges in `A`
  have hno_tri3 : ∀ a b c : V, a < b → b < c →
      ¬ ((a, b) ∈ A ∧ (b, c) ∈ A ∧ (a, c) ∈ A) := by
    rintro a b c hab hbc ⟨h1, h2, h3⟩
    have hTsub : triOf a b c ⊆ A := by
      intro p hp; simp only [triOf, mem_insert, mem_singleton] at hp; rcases hp with rfl | rfl | rfl <;> assumption
    exact hnoTri (triOf a b c)
      (triOf_mem_triangles G hab hbc (adj_of_mem_edges G (hAsub h1))
        (adj_of_mem_edges G (hAsub h2)) (adj_of_mem_edges G (hAsub h3))) hTsub
  -- Count `A ⊆ K` using the 6 Booleans `b_ij := decide ((vi, vj) ∈ A)`!
  have hcard_sum : (if (v0, v1) ∈ A then 1 else 0) + (if (v0, v2) ∈ A then 1 else 0) +
      (if (v0, v3) ∈ A then 1 else 0) + (if (v1, v2) ∈ A then 1 else 0) +
      (if (v1, v3) ∈ A then 1 else 0) + (if (v2, v3) ∈ A then 1 else 0) = 4 := by
    have h1 : A = K.filter (· ∈ A) := by
      ext p; simp only [mem_filter]; exact ⟨fun h => ⟨hA_sub_K h, h⟩, fun h => h.2⟩
    have h2 : A.card = ∑ p ∈ K, if p ∈ A then 1 else 0 := by
      conv_lhs => rw [h1]
      exact Finset.card_filter _ _
    rw [hAcard] at h2
    unfold K at h2
    rw [Finset.sum_insert (by simp [ne_of_lt h01, ne_of_lt h12, ne_of_lt h13]),
        Finset.sum_insert (by simp [ne_of_lt h01, ne_of_lt h02, ne_of_lt h23]),
        Finset.sum_insert (by simp [ne_of_lt h01, ne_of_lt h02]),
        Finset.sum_insert (by simp [ne_of_lt h12, ne_of_lt h23]),
        Finset.sum_insert (by simp [ne_of_lt h12]),
        Finset.sum_singleton] at h2
    omega
  have hord01 : ordEdge v0 v1 = (v0, v1) := by simp [ordEdge, h01]
  have hord02 : ordEdge v0 v2 = (v0, v2) := by simp [ordEdge, h02]
  have hord03 : ordEdge v0 v3 = (v0, v3) := by simp [ordEdge, h03]
  have hord12 : ordEdge v1 v2 = (v1, v2) := by simp [ordEdge, h12]
  have hord13 : ordEdge v1 v3 = (v1, v3) := by simp [ordEdge, h13]
  have hord23 : ordEdge v2 v3 = (v2, v3) := by simp [ordEdge, h23]
  have h0_mem : v0 ∈ C₀ := hC0eq ▸ by simp
  have h1_mem : v1 ∈ C₀ := hC0eq ▸ by simp
  have h2_mem : v2 ∈ C₀ := hC0eq ▸ by simp
  have h3_mem : v3 ∈ C₀ := hC0eq ▸ by simp
  by_cases m01 : (v0, v1) ∈ A <;> by_cases m02 : (v0, v2) ∈ A <;>
    by_cases m03 : (v0, v3) ∈ A <;> by_cases m12 : (v1, v2) ∈ A <;>
    by_cases m13 : (v1, v3) ∈ A <;> by_cases m23 : (v2, v3) ∈ A <;>
    simp only [m01, m02, m03, m12, m13, m23, ↓reduceIte] at hcard_sum
  all_goals try omega
  all_goals try exact False.elim (hno_tri3 v0 v1 v2 h01 h12 ⟨m01, m12, m02⟩)
  all_goals try exact False.elim (hno_tri3 v0 v1 v3 h01 h13 ⟨m01, m13, m03⟩)
  all_goals try exact False.elim (hno_tri3 v0 v2 v3 h02 h23 ⟨m02, m23, m03⟩)
  all_goals try exact False.elim (hno_tri3 v1 v2 v3 h12 h23 ⟨m12, m23, m13⟩)
  · -- Case 1: missing `(v0, v3)` and `(v1, v2)` → cycle `v0 - v1 - v3 - v2 - v0`
    refine ⟨v0, v1, v3, v2, ne_of_lt h01, ne_of_lt h03, ne_of_lt h02,
      ne_of_lt h13, ne_of_lt h12, ne_of_gt h23,
      adj_of_mem_edges G (hAsub m01), adj_of_mem_edges G (hAsub m13),
      G.symm (adj_of_mem_edges G (hAsub m23)), G.symm (adj_of_mem_edges G (hAsub m02)),
      hnot_adj_of_not_mem v0 v3 h0_mem h3_mem h03 m03,
      hnot_adj_of_not_mem v1 v2 h1_mem h2_mem h12 m12, ?_⟩
    rw [ordEdge_symm v3 v2, ordEdge_symm v2 v0, hord01, hord13, hord23, hord02]
    ext p; constructor
    · intro hp; have hK := hA_sub_K hp; simp only [K, mem_insert, mem_singleton] at hK
      rcases hK with rfl | rfl | rfl | rfl | rfl | rfl <;> (try contradiction) <;> simp
    · intro hp; simp only [mem_insert, mem_singleton] at hp; rcases hp with rfl | rfl | rfl | rfl <;> assumption
  · -- Case 2: missing `(v0, v2)` and `(v1, v3)` → cycle `v0 - v1 - v2 - v3 - v0`
    refine ⟨v0, v1, v2, v3, ne_of_lt h01, ne_of_lt h02, ne_of_lt h03,
      ne_of_lt h12, ne_of_lt h13, ne_of_lt h23,
      adj_of_mem_edges G (hAsub m01), adj_of_mem_edges G (hAsub m12),
      adj_of_mem_edges G (hAsub m23), G.symm (adj_of_mem_edges G (hAsub m03)),
      hnot_adj_of_not_mem v0 v2 h0_mem h2_mem h02 m02,
      hnot_adj_of_not_mem v1 v3 h1_mem h3_mem h13 m13, ?_⟩
    rw [ordEdge_symm v3 v0, hord01, hord12, hord23, hord03]
    ext p; constructor
    · intro hp; have hK := hA_sub_K hp; simp only [K, mem_insert, mem_singleton] at hK
      rcases hK with rfl | rfl | rfl | rfl | rfl | rfl <;> (try contradiction) <;> simp
    · intro hp; simp only [mem_insert, mem_singleton] at hp; rcases hp with rfl | rfl | rfl | rfl <;> assumption
  · -- Case 3: missing `(v0, v1)` and `(v2, v3)` → cycle `v0 - v2 - v1 - v3 - v0`
    refine ⟨v0, v2, v1, v3, ne_of_lt h02, ne_of_lt h01, ne_of_lt h03,
      ne_of_gt h12, ne_of_lt h23, ne_of_lt h13,
      adj_of_mem_edges G (hAsub m02), G.symm (adj_of_mem_edges G (hAsub m12)),
      adj_of_mem_edges G (hAsub m13), G.symm (adj_of_mem_edges G (hAsub m03)),
      hnot_adj_of_not_mem v0 v1 h0_mem h1_mem h01 m01,
      hnot_adj_of_not_mem v2 v3 h2_mem h3_mem h23 m23, ?_⟩
    rw [ordEdge_symm v2 v1, ordEdge_symm v3 v0, hord02, hord12, hord13, hord03]
    ext p; constructor
    · intro hp; have hK := hA_sub_K hp; simp only [K, mem_insert, mem_singleton] at hK
      rcases hK with rfl | rfl | rfl | rfl | rfl | rfl <;> (try contradiction) <;> simp
    · intro hp; simp only [mem_insert, mem_singleton] at hp; rcases hp with rfl | rfl | rfl | rfl <;> assumption

/-- Helper: in `presGraph P`, a vertex `a` of positive depth cannot be the maximum-depth vertex
of a chordless 4-cycle `a - b - c - d - a`. -/
lemma presGraph_no_chordless_4cycle_max_pos (P : MarkedPres) (a b c d : PresV P)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (e1 : (presGraph P).adj a b) (e2 : (presGraph P).adj b c)
    (e3 : (presGraph P).adj c d) (e4 : (presGraph P).adj d a)
    (hnc1 : ¬ (presGraph P).adj a c) (hnc2 : ¬ (presGraph P).adj b d)
    (hmax_b : presDepth b ≤ presDepth a) (hmax_c : presDepth c ≤ presDepth a)
    (hmax_d : presDepth d ≤ presDepth a) (hpos : 0 < presDepth a) : False := by
  have hstep_ring : ∀ (r : Fin P.numRels) (l : Fin 3) (j : Fin (P.walkLen r)) (v : PresV P),
      (presGraph P).adj (.ring r l j) v → presDepth v ≤ l.val + 1 →
      v = .ring r l (prevIdx (by have := P.walkLen_ge7 r; omega) j) ∨
      v = .ring r l (nextIdx (by have := P.walkLen_ge7 r; omega) j) ∨
      v = presDown P r l j ∨
      v = presDown P r l (nextIdx (by have := P.walkLen_ge7 r; omega) j) := by
    intro r l j v hadj hdep
    have hL := P.walkLen_ge7 r
    by_cases hlt : presDepth v < l.val + 1
    · rcases presAdj_down_of_ring hadj hlt with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    · have heq : presDepth v = l.val + 1 := by omega
      cases v with
      | bouq _ => simp [presDepth] at heq
      | tip _ => simp [presDepth] at heq; omega
      | ring r' l' j' =>
        have hl : l = l' := Fin.ext (by simp [presDepth] at heq; omega)
        subst hl
        obtain ⟨rfl, hjj'⟩ := presAdj_same_depth_ring rfl hadj
        rcases hjj' with h1 | h2
        · right; left; congr 1; exact Fin.ext h1
        · left; congr 1
          have hj_eq : j = nextIdx (by omega) j' := Fin.ext h2
          rw [hj_eq, prevIdx_nextIdx]
  cases a with
  | bouq _ => simp [presDepth] at hpos
  | tip r =>
    -- `b` and `d` must be in `ring r 2` (since neighbors of `tip r`)
    have hnb_tip : ∀ v, (presGraph P).adj (.tip r) v → ∃ j : Fin (P.walkLen r), v = .ring r ⟨2, Nat.lt_succ_self 2⟩ j := by
      intro v hv
      rcases hv with hd | hd
      · cases v with
        | bouq _ => simp [presDir] at hd
        | tip _ => simp [presDir] at hd
        | ring r' l' j' =>
          obtain ⟨rfl, hl2⟩ := hd
          exact ⟨j', by congr 1; exact Fin.ext hl2⟩
      · cases v <;> simp [presDir] at hd
    obtain ⟨jb, hjb⟩ := hnb_tip b e1
    obtain ⟨jd, hjd⟩ := hnb_tip d ((presGraph P).symm e4)
    rw [hjb] at e2 hbd
    rw [hjd] at e3 hbd hnc2
    rw [hjb] at hnc2
    have hL := P.walkLen_ge7 r
    have hL0 : 0 < P.walkLen r := by omega
    have hdc : presDepth c < 3 := by
      cases c with
      | bouq _ => simp [presDepth]
      | tip r' =>
        have hr' : r' = r := by
          rcases e2 with hd | hd <;> simp [presDir] at hd
          exact hd
        subst hr'; exact False.elim (hac rfl)
      | ring r' l' j' =>
        by_cases hl2 : l'.val = 2
        · exfalso
          have hr' : r' = r := by
            obtain ⟨hr', _⟩ := presAdj_same_depth_ring (Fin.ext hl2.symm) e2
            exact hr'.symm
          subst hr'
          exact hnc1 (Or.inl ⟨rfl, hl2⟩)
        · simp [presDepth]; have := l'.isLt; omega
    have hc_b := presAdj_down_of_ring e2 hdc
    have hc_d := presAdj_down_of_ring ((presGraph P).symm e3) hdc
    rcases hc_b with h1 | h1 <;> rcases hc_d with h2 | h2
    · have h := h1.symm.trans h2; simp [presDown] at h; exact hbd (by subst h; rfl)
    · have h := h1.symm.trans h2; simp [presDown] at h
      exact hnc2 (Or.inr (Or.inl ⟨rfl, rfl, congrArg Fin.val h⟩))
    · have h := h1.symm.trans h2; simp [presDown] at h
      exact hnc2 (Or.inl (Or.inl ⟨rfl, rfl, congrArg Fin.val h.symm⟩))
    · have h := h1.symm.trans h2; simp [presDown] at h
      have h' := nextIdx_injective hL0 h
      exact hbd (by subst h'; rfl)
  | ring r l j =>
    have hL := P.walkLen_ge7 r
    have hL0 : 0 < P.walkLen r := by omega
    let jm := prevIdx hL0 j
    let jp := nextIdx hL0 j
    let jmm := prevIdx hL0 jm
    let jpp := nextIdx hL0 jp
    have hnb_b := hstep_ring r l j b e1 hmax_b
    have hnb_d := hstep_ring r l j d ((presGraph P).symm e4) hmax_d
    -- Basic adjacency among the 4 neighbors of `ring r l j`:
    have hadj_jm_dj : (presGraph P).adj (.ring r l jm) (presDown P r l j) := by
      have h1 : nextIdx hL0 jm = j := nextIdx_prevIdx hL0 j
      rw [← h1]; left
      cases hdj : presDown P r l (nextIdx hL0 jm) with
      | bouq _ => exact Or.inr hdj.symm
      | ring _ _ _ => exact Or.inr (Or.inr hdj.symm)
      | tip _ => have := congrArg presDepth hdj; rw [presDepth_down] at this; simp [presDepth] at this; omega
    have hadj_jp_djp : (presGraph P).adj (.ring r l jp) (presDown P r l jp) := by
      left
      cases hdjp : presDown P r l jp with
      | bouq _ => exact Or.inl hdjp.symm
      | ring _ _ _ => exact Or.inr (Or.inl hdjp.symm)
      | tip _ => have := congrArg presDepth hdjp; rw [presDepth_down] at this; simp [presDepth] at this; omega
    have hadj_dj_djp : (presGraph P).adj (presDown P r l j) (presDown P r l jp) :=
      presDown_adj_next P r l j
    have hadj_a_dj : (presGraph P).adj (.ring r l j) (presDown P r l j) := by
      left
      cases hdj : presDown P r l j with
      | bouq _ => exact Or.inl hdj.symm
      | ring _ _ _ => exact Or.inr (Or.inl hdj.symm)
      | tip _ => have := congrArg presDepth hdj; rw [presDepth_down] at this; simp [presDepth] at this; omega
    have hadj_a_djp : (presGraph P).adj (.ring r l j) (presDown P r l jp) := by
      left
      cases hdjp : presDown P r l jp with
      | bouq _ => exact Or.inr hdjp.symm
      | ring _ _ _ => exact Or.inr (Or.inr hdjp.symm)
      | tip _ => have := congrArg presDepth hdjp; rw [presDepth_down] at this; simp [presDepth] at this; omega
    have hadj_a_jm : (presGraph P).adj (.ring r l j) (.ring r l jm) :=
      Or.inr (Or.inl ⟨rfl, rfl, congrArg Fin.val (nextIdx_prevIdx hL0 j).symm⟩)
    have hadj_a_jp : (presGraph P).adj (.ring r l j) (.ring r l jp) :=
      Or.inl (Or.inl ⟨rfl, rfl, rfl⟩)
    -- Helper: no common non-adjacent-to-`a` neighbor for `(ring r l jm, ring r l jp)`:
    have hcase_jm_jp : ∀ (x : PresV P), x ≠ .ring r l j → ¬ (presGraph P).adj (.ring r l j) x →
        presDepth x ≤ l.val + 1 →
        (presGraph P).adj (.ring r l jm) x → (presGraph P).adj (.ring r l jp) x → False := by
      intro x hxne hxn hxd h1 h2
      have hx1 := hstep_ring r l jm x h1 hxd
      have hx2 := hstep_ring r l jp x h2 hxd
      rw [nextIdx_prevIdx] at hx1
      rw [prevIdx_nextIdx] at hx2
      have hne_m_p : jmm ≠ jpp := by
        intro heq
        -- Apply `nextIdx` twice to both sides: `j = next (next jpp)`, i.e. `j = (j + 4) % L`, impossible for `L ≥ 7`!
        have h4 : j = nextIdx hL0 (nextIdx hL0 jpp) := by
          have h1' := congrArg (nextIdx hL0) (congrArg (nextIdx hL0) heq)
          simpa [jmm, jm, nextIdx_prevIdx] using h1'
        have hval := congrArg Fin.val h4
        dsimp only [jpp, jp, nextIdx] at hval
        simp only [Nat.mod_add_mod] at hval
        have hj := j.isLt
        by_cases hlt4 : j.val + 4 < P.walkLen r
        · rw [Nat.mod_eq_of_lt hlt4] at hval; omega
        · have hsub : j.val + 4 = P.walkLen r + (j.val + 4 - P.walkLen r) := by omega
          rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hval
          omega
      rcases hx1 with rfl | rfl | rfl | rfl
      · rcases hx2 with h | h | h | h
        · exact hxne h
        · exact hne_m_p (presV_ring_idx_eq h)
        · have := congrArg presDepth h; rw [presDepth_down] at this; simp [presDepth] at this
        · have := congrArg presDepth h; rw [presDepth_down] at this; simp [presDepth] at this
      · exact hxne rfl
      · rcases hx2 with h | h | h | h
        · have := congrArg presDepth h; rw [presDepth_down] at this; simp [presDepth] at this
        · have := congrArg presDepth h; rw [presDepth_down] at this; simp [presDepth] at this
        · exact hxn (h ▸ hadj_a_djp)
        · have ha1 : (presGraph P).adj (presDown P r l jm) (presDown P r l j) := by
            have := presDown_adj_next P r l jm
            have heq : nextIdx (by have := P.walkLen_ge7 r; omega) jm = j := nextIdx_prevIdx hL0 j
            rwa [heq] at this
          have ha2 : (presGraph P).adj (presDown P r l j) (presDown P r l jp) := presDown_adj_next P r l j
          have ha3 : (presGraph P).adj (presDown P r l jp) (presDown P r l jm) := by
            rw [h]; exact presDown_adj_next P r l jp
          exact presGraph_same_depth_triangle_free P ha1 ha2 ha3
            (by rw [presDepth_down, presDepth_down]) (by rw [presDepth_down, presDepth_down])
      · exact hxn hadj_a_dj
    -- Helper: no common non-adjacent-to-`a` neighbor for `(ring r l jm, presDown P r l jp)`:
    have hcase_jm_djp : ∀ (x : PresV P), x ≠ .ring r l j → ¬ (presGraph P).adj (.ring r l j) x →
        presDepth x ≤ l.val + 1 →
        (presGraph P).adj (.ring r l jm) x → (presGraph P).adj (presDown P r l jp) x → False := by
      intro x hxne hxn hxd h1 h2
      have hx1 := hstep_ring r l jm x h1 hxd
      rw [nextIdx_prevIdx] at hx1
      rcases hx1 with rfl | rfl | rfl | rfl
      · have hd_djp : presDepth (presDown P r l jp) < l.val + 1 := by rw [presDepth_down]; omega
        rcases presAdj_down_of_ring ((presGraph P).symm h2) hd_djp with h | h
        · have ha1 : (presGraph P).adj (presDown P r l jmm) (presDown P r l jm) := by
            have := presDown_adj_next P r l jmm
            have heq : nextIdx (by have := P.walkLen_ge7 r; omega) jmm = jm := nextIdx_prevIdx hL0 jm
            rwa [heq] at this
          have ha2 : (presGraph P).adj (presDown P r l jm) (presDown P r l j) := by
            have := presDown_adj_next P r l jm
            have heq : nextIdx (by have := P.walkLen_ge7 r; omega) jm = j := nextIdx_prevIdx hL0 j
            rwa [heq] at this
          have ha3 : (presGraph P).adj (presDown P r l j) (presDown P r l jmm) := by
            rw [← h]; exact presDown_adj_next P r l j
          exact presGraph_same_depth_triangle_free P ha1 ha2 ha3
            (by rw [presDepth_down, presDepth_down]) (by rw [presDepth_down, presDepth_down])
        · have heq : nextIdx (by have := P.walkLen_ge7 r; omega) jmm = jm := nextIdx_prevIdx hL0 jm
          rw [heq] at h
          have hnr := presDown_no_rev P r l jm
          have heq2 : nextIdx (by have := P.walkLen_ge7 r; omega) jm = j := nextIdx_prevIdx hL0 j
          rw [heq2] at hnr
          exact hnr h.symm
      · exact hxne rfl
      · have ha1 : (presGraph P).adj (presDown P r l jm) (presDown P r l j) := by
          have := presDown_adj_next P r l jm
          have heq : nextIdx (by have := P.walkLen_ge7 r; omega) jm = j := nextIdx_prevIdx hL0 j
          rwa [heq] at this
        have ha2 : (presGraph P).adj (presDown P r l j) (presDown P r l jp) := presDown_adj_next P r l j
        exact presGraph_same_depth_triangle_free P ha1 ha2 h2
          (by rw [presDepth_down, presDepth_down]) (by rw [presDepth_down, presDepth_down])
      · exact hxn hadj_a_dj
    -- Helper: no common non-adjacent-to-`a` neighbor for `(ring r l jp, presDown P r l j)`:
    have hcase_jp_dj : ∀ (x : PresV P), x ≠ .ring r l j → ¬ (presGraph P).adj (.ring r l j) x →
        presDepth x ≤ l.val + 1 →
        (presGraph P).adj (.ring r l jp) x → (presGraph P).adj (presDown P r l j) x → False := by
      intro x hxne hxn hxd h1 h2
      have hx1 := hstep_ring r l jp x h1 hxd
      rw [prevIdx_nextIdx] at hx1
      rcases hx1 with rfl | rfl | rfl | rfl
      · exact hxne rfl
      · have hd_dj : presDepth (presDown P r l j) < l.val + 1 := by rw [presDepth_down]; omega
        rcases presAdj_down_of_ring ((presGraph P).symm h2) hd_dj with h | h
        · exact presDown_no_rev P r l j h
        · have ha1 : (presGraph P).adj (presDown P r l j) (presDown P r l jp) := presDown_adj_next P r l j
          have ha2 : (presGraph P).adj (presDown P r l jp) (presDown P r l jpp) := presDown_adj_next P r l jp
          have ha3 : (presGraph P).adj (presDown P r l jpp) (presDown P r l j) := by
            rw [h]; exact presDown_adj_next P r l jpp
          exact presGraph_same_depth_triangle_free P ha1 ha2 ha3
            (by rw [presDepth_down, presDepth_down]) (by rw [presDepth_down, presDepth_down])
      · exact hxn hadj_a_djp
      · have ha1 : (presGraph P).adj (presDown P r l j) (presDown P r l jp) := presDown_adj_next P r l j
        have ha2 : (presGraph P).adj (presDown P r l jp) (presDown P r l jpp) := presDown_adj_next P r l jp
        exact presGraph_same_depth_triangle_free P ha1 ha2 ((presGraph P).symm h2)
          (by rw [presDepth_down, presDepth_down]) (by rw [presDepth_down, presDepth_down])
    -- Dispatch all 4 × 4 pairs `(b, d)` via `rw` (no `subst` dependency issue!):
    rcases hnb_b with hb | hb | hb | hb <;> rcases hnb_d with hd | hd | hd | hd <;>
      (rw [hb] at hbd hnc2 e2; rw [hd] at hbd hnc2 e3)
    · exact hbd rfl
    · exact hcase_jm_jp c hac.symm hnc1 hmax_c e2 ((presGraph P).symm e3)
    · exact hnc2 hadj_jm_dj
    · exact hcase_jm_djp c hac.symm hnc1 hmax_c e2 ((presGraph P).symm e3)
    · exact hcase_jm_jp c hac.symm hnc1 hmax_c ((presGraph P).symm e3) e2
    · exact hbd rfl
    · exact hcase_jp_dj c hac.symm hnc1 hmax_c e2 ((presGraph P).symm e3)
    · exact hnc2 hadj_jp_djp
    · exact hnc2 ((presGraph P).symm hadj_jm_dj)
    · exact hcase_jp_dj c hac.symm hnc1 hmax_c ((presGraph P).symm e3) e2
    · exact hbd rfl
    · exact hnc2 hadj_dj_djp
    · exact hcase_jm_djp c hac.symm hnc1 hmax_c ((presGraph P).symm e3) e2
    · exact hnc2 ((presGraph P).symm hadj_jp_djp)
    · exact hnc2 ((presGraph P).symm hadj_dj_djp)
    · exact hbd rfl

/-- In `bouquetGraph k`, the only 4-cycle is `base - zNode 0 - zNode 1 - zNode 2 - base`. -/
lemma bouquet_unique_4cycle {k : ℕ} (a b c d : BouquetV k)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (e1 : bouquetAdj a b) (e2 : bouquetAdj b c) (e3 : bouquetAdj c d) (e4 : bouquetAdj d a) :
    ({a, b, c, d} : Finset (BouquetV k)) =
      {.base, .zNode ⟨0, by omega⟩, .zNode ⟨1, by omega⟩, .zNode ⟨2, by omega⟩} := by
  have hnb_nonbase : ∀ u v : BouquetV k, u ≠ .base → v ≠ .base → bouquetAdj u v →
      (∃ iu iv : Fin 3, u = .zNode iu ∧ v = .zNode iv ∧ (iv.val = iu.val + 1 ∨ iu.val = iv.val + 1)) ∨
      (∃ g : Fin k, ∃ ju jv : Fin 6, u = .longNode g ju ∧ v = .longNode g jv ∧ (jv.val = ju.val + 1 ∨ ju.val = jv.val + 1)) := by
    intro u v hu hv huv
    cases u with
    | base => exact False.elim (hu rfl)
    | zNode iu =>
      cases v with
      | base => exact False.elim (hv rfl)
      | zNode iv => exact Or.inl ⟨iu, iv, rfl, rfl, by simpa [bouquetAdj, bouquetDir] using huv⟩
      | longNode _ _ => simp [bouquetAdj, bouquetDir] at huv
    | longNode gu ju =>
      cases v with
      | base => exact False.elim (hv rfl)
      | zNode _ => simp [bouquetAdj, bouquetDir] at huv
      | longNode gv jv =>
        rcases huv with ⟨rfl, h⟩ | ⟨rfl, h⟩
        · exact Or.inr ⟨gu, ju, jv, rfl, rfl, Or.inl h⟩
        · exact Or.inr ⟨gv, ju, jv, rfl, rfl, Or.inr h⟩
  have hfrom_base : ∀ (x y z : BouquetV k),
      x ≠ y → x ≠ z → y ≠ z → x ≠ .base → y ≠ .base → z ≠ .base →
      bouquetAdj .base x → bouquetAdj x y → bouquetAdj y z → bouquetAdj z .base →
      ({.base, x, y, z} : Finset (BouquetV k)) =
        {.base, .zNode ⟨0, by omega⟩, .zNode ⟨1, by omega⟩, .zNode ⟨2, by omega⟩} := by
    intro x y z hxy hxz hyz hxb hyb hzb a1 a2 a3 a4
    rcases hnb_nonbase x y hxb hyb a2 with ⟨ix, iy, rfl, rfl, h12⟩ | ⟨g, jx, jy, rfl, rfl, h12⟩
    · rcases hnb_nonbase (.zNode iy) z hyb hzb a3 with ⟨iy', iz, heq, rfl, h23⟩ | ⟨_, _, _, heq, _, _⟩
      · cases heq
        have hix : ix.val = 0 ∨ ix.val = 2 := by
          rcases a1 with h | h <;> simp only [bouquetDir] at h
          · exact Or.inl h
          · exact Or.inr h
        have hiz : iz.val = 0 ∨ iz.val = 2 := by
          rcases a4 with h | h <;> simp only [bouquetDir] at h
          · exact Or.inr h
          · exact Or.inl h
        have hne_xz : ix.val ≠ iz.val := fun h => hxz (congrArg _ (Fin.ext h))
        have hiy_lt := iy.isLt
        have hiy_val : iy.val = 1 := by omega
        have hiy1 : iy = ⟨1, by decide⟩ := Fin.ext hiy_val
        rw [hiy1]
        rcases hix with hx0 | hx2
        · have hx' : ix = ⟨0, by decide⟩ := Fin.ext hx0
          have hz' : iz = ⟨2, by decide⟩ := Fin.ext (by dsimp; omega)
          rw [hx', hz']
        · have hx' : ix = ⟨2, by decide⟩ := Fin.ext hx2
          have hz' : iz = ⟨0, by decide⟩ := Fin.ext (by dsimp; omega)
          rw [hx', hz']; ext v; simp only [mem_insert, mem_singleton]; tauto
      · cases heq
    · rcases hnb_nonbase (.longNode g jy) z hyb hzb a3 with ⟨_, _, heq, _, _⟩ | ⟨g', jy', jz, heq, rfl, h23⟩
      · cases heq
      · cases heq
        have hjx : jx.val = 0 ∨ jx.val = 5 := by
          rcases a1 with h | h <;> simp only [bouquetDir] at h
          · exact Or.inl h
          · exact Or.inr h
        have hjz : jz.val = 0 ∨ jz.val = 5 := by
          rcases a4 with h | h <;> simp only [bouquetDir] at h
          · exact Or.inr h
          · exact Or.inl h
        have hne_xz : jx.val ≠ jz.val := fun h => hxz (congrArg _ (Fin.ext h))
        omega
  by_cases ha : a = .base
  · subst ha; exact hfrom_base b c d hbc hbd hcd hab.symm hac.symm had.symm e1 e2 e3 e4
  · by_cases hb : b = .base
    · subst hb
      have := hfrom_base c d a hcd hac.symm had.symm hbc.symm hbd.symm hab e2 e3 e4 e1
      rw [← this]; ext v; simp only [mem_insert, mem_singleton]; tauto
    · by_cases hc : c = .base
      · subst hc
        have := hfrom_base d a b had.symm hbd.symm hab hcd.symm hac hbc e3 e4 e1 e2
        rw [← this]; ext v; simp only [mem_insert, mem_singleton]; tauto
      · by_cases hd : d = .base
        · subst hd
          have := hfrom_base a b c hab hac hbc had hbd hcd e4 e1 e2 e3
          rw [← this]; ext v; simp only [mem_insert, mem_singleton]; tauto
        · exfalso
          rcases hnb_nonbase a b ha hb e1 with ⟨ia, ib, rfl, rfl, h1⟩ | ⟨g, ja, jb, rfl, rfl, h1⟩
          · rcases hnb_nonbase (.zNode ib) c hb hc e2 with ⟨ib', ic, hbb, rfl, h2⟩ | ⟨_, _, _, hbb, _, _⟩
            · cases hbb
              rcases hnb_nonbase (.zNode ic) d hc hd e3 with ⟨ic', id', hcc, rfl, h3⟩ | ⟨_, _, _, hcc, _, _⟩
              · cases hcc
                rcases hnb_nonbase (.zNode id') (.zNode ia) hd ha e4 with ⟨id'', ia', hdd, haa, h4⟩ | ⟨_, _, _, hdd, _, _⟩
                · cases hdd; cases haa
                  have hne_ac : ia.val ≠ ic.val := fun h => hac (congrArg _ (Fin.ext h))
                  have hne_bd : ib.val ≠ id'.val := fun h => hbd (congrArg _ (Fin.ext h))
                  omega
                · cases hdd
              · cases hcc
            · cases hbb
          · rcases hnb_nonbase (.longNode g jb) c hb hc e2 with ⟨_, _, hbb, _, _⟩ | ⟨g2, jb', jc, hbb, rfl, h2⟩
            · cases hbb
            · cases hbb
              rcases hnb_nonbase (.longNode g jc) d hc hd e3 with ⟨_, _, hcc, _, _⟩ | ⟨g3, jc', jd, hcc, rfl, h3⟩
              · cases hcc
              · cases hcc
                rcases hnb_nonbase (.longNode g jd) (.longNode g ja) hd ha e4 with ⟨_, _, hdd, _, _⟩ | ⟨g4, jd', ja', hdd, haa, h4⟩
                · cases hdd
                · cases hdd; cases haa
                  have hne_ac : ja.val ≠ jc.val := fun h => hac (congrArg _ (Fin.ext h))
                  have hne_bd : jb.val ≠ jd.val := fun h => hbd (congrArg _ (Fin.ext h))
                  omega

lemma ordEdge_ne_of_ne {P : MarkedPres} {a b c d : PresV P}
    (hnot : ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c))) :
    ordEdge a b ≠ ordEdge c d := by
  intro heq
  unfold ordEdge at heq
  split_ifs at heq <;> rcases Prod.mk.inj heq with ⟨h1, h2⟩
  · exact hnot (Or.inl ⟨h1, h2⟩)
  · exact hnot (Or.inr ⟨h1, h2⟩)
  · exact hnot (Or.inr ⟨h2, h1⟩)
  · exact hnot (Or.inl ⟨h2, h1⟩)

lemma zSquare_card (P : MarkedPres) : (zSquare P).card = 4 := by
  unfold zSquare
  rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
  · simp only [mem_singleton]; exact ordEdge_ne_of_ne (by simp)
  · simp only [mem_insert, mem_singleton, not_or]
    exact ⟨ordEdge_ne_of_ne (by simp), ordEdge_ne_of_ne (by simp)⟩
  · simp only [mem_insert, mem_singleton, not_or]
    exact ⟨ordEdge_ne_of_ne (by simp),
           ordEdge_ne_of_ne (by simp),
           ordEdge_ne_of_ne (by simp)⟩

/-- **Theorem (`presGraph_chordlessSquares_subset`):** Every chordless 4-cycle of `presGraph P`
is equal to `zSquare P`, so `(chordlessSquares (presGraph P)).card ≤ 1`! -/
theorem presGraph_chordlessSquares_subset (P : MarkedPres) :
    chordlessSquares (presGraph P) ⊆ {zSquare P} := by
  intro A hA
  rw [mem_singleton]
  obtain ⟨x0, x1, x2, x3, h01, h02, h03, h12, h13, h23, e1, e2, e3, e4, hnc1, hnc2, hAeq⟩ :=
    chordlessSquare_vertices (presGraph P) hA
  -- All 4 vertices must have `presDepth = 0` (else the maximum-depth vertex gives a contradiction!)
  have hd_zero : presDepth x0 = 0 ∧ presDepth x1 = 0 ∧ presDepth x2 = 0 ∧ presDepth x3 = 0 := by
    by_contra hpos
    have hex : 0 < presDepth x0 ∨ 0 < presDepth x1 ∨ 0 < presDepth x2 ∨ 0 < presDepth x3 := by omega
    by_cases h0 : presDepth x1 ≤ presDepth x0 ∧ presDepth x2 ≤ presDepth x0 ∧ presDepth x3 ≤ presDepth x0
    · exact presGraph_no_chordless_4cycle_max_pos P x0 x1 x2 x3 h01 h02 h03 h12 h13 h23
        e1 e2 e3 e4 hnc1 hnc2 h0.1 h0.2.1 h0.2.2 (by omega)
    · by_cases h1 : presDepth x0 ≤ presDepth x1 ∧ presDepth x2 ≤ presDepth x1 ∧ presDepth x3 ≤ presDepth x1
      · exact presGraph_no_chordless_4cycle_max_pos P x1 x2 x3 x0 h12 h13 h01.symm h23 h02.symm h03.symm
          e2 e3 e4 e1 hnc2 (fun h => hnc1 ((presGraph P).symm h)) h1.2.1 h1.2.2 h1.1 (by omega)
      · by_cases h2 : presDepth x0 ≤ presDepth x2 ∧ presDepth x1 ≤ presDepth x2 ∧ presDepth x3 ≤ presDepth x2
        · exact presGraph_no_chordless_4cycle_max_pos P x2 x3 x0 x1 h23 h02.symm h12.symm h03.symm h13.symm h01
            e3 e4 e1 e2 (fun h => hnc1 ((presGraph P).symm h)) (fun h => hnc2 ((presGraph P).symm h))
            h2.2.2 h2.1 h2.2.1 (by omega)
        · exact presGraph_no_chordless_4cycle_max_pos P x3 x0 x1 x2 h03.symm h13.symm h23.symm h01 h02 h12
            e4 e1 e2 e3 (fun h => hnc2 ((presGraph P).symm h)) hnc1
            (by omega) (by omega) (by omega) (by omega)
  cases x0 with
  | ring _ _ _ => simp [presDepth] at hd_zero
  | tip _ => simp [presDepth] at hd_zero
  | bouq a =>
    cases x1 with
    | ring _ _ _ => simp [presDepth] at hd_zero
    | tip _ => simp [presDepth] at hd_zero
    | bouq b =>
      cases x2 with
      | ring _ _ _ => simp [presDepth] at hd_zero
      | tip _ => simp [presDepth] at hd_zero
      | bouq c =>
        cases x3 with
        | ring _ _ _ => simp [presDepth] at hd_zero
        | tip _ => simp [presDepth] at hd_zero
        | bouq d =>
          have hset := bouquet_unique_4cycle a b c d
            (fun h => h01 (congrArg PresV.bouq h)) (fun h => h02 (congrArg PresV.bouq h))
            (fun h => h03 (congrArg PresV.bouq h)) (fun h => h12 (congrArg PresV.bouq h))
            (fun h => h13 (congrArg PresV.bouq h)) (fun h => h23 (congrArg PresV.bouq h))
            e1 e2 e3 e4
          -- Every edge of `A` is an edge of `bouquetGraph` between vertices in `{base, z0, z1, z2}`,
          -- and `A` has card 4 while `{base, z0, z1, z2}` induces ONLY the 4 edges of `zSquare P`!
          have hsub : A ⊆ zSquare P := by
            rw [hAeq]
            have hadj_z : ∀ u v : BouquetV P.numLong,
                u ∈ ({.base, .zNode ⟨0, by omega⟩, .zNode ⟨1, by omega⟩, .zNode ⟨2, by omega⟩} : Finset (BouquetV P.numLong)) →
                v ∈ ({.base, .zNode ⟨0, by omega⟩, .zNode ⟨1, by omega⟩, .zNode ⟨2, by omega⟩} : Finset (BouquetV P.numLong)) →
                bouquetAdj u v → ordEdge (PresV.bouq u) (PresV.bouq v) ∈ zSquare P := by
              have hdir : ∀ x y : BouquetV P.numLong,
                  x ∈ ({.base, .zNode ⟨0, by omega⟩, .zNode ⟨1, by omega⟩, .zNode ⟨2, by omega⟩} : Finset _) →
                  y ∈ ({.base, .zNode ⟨0, by omega⟩, .zNode ⟨1, by omega⟩, .zNode ⟨2, by omega⟩} : Finset _) →
                  bouquetDir x y → ordEdge (PresV.bouq x) (PresV.bouq y) ∈ zSquare P := by
                intro x y hx hy hxy
                cases x with
                | base =>
                  cases y with
                  | base => exact False.elim hxy
                  | zNode i =>
                    have hi : i = ⟨0, by decide⟩ := Fin.ext hxy
                    rw [hi]; exact mem_insert_self _ _
                  | longNode _ _ => simp at hy
                | zNode i =>
                  cases y with
                  | base =>
                    have hi : i = ⟨2, by decide⟩ := Fin.ext hxy
                    rw [hi]; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
                  | zNode j =>
                    have hi := i.isLt; have hj := j.isLt
                    have hxy' : j.val = i.val + 1 := hxy
                    have h01 : i.val = 0 ∨ i.val = 1 := by omega
                    rcases h01 with h0 | h1
                    · have hi' : i = ⟨0, by decide⟩ := Fin.ext h0
                      have hj' : j = ⟨1, by decide⟩ := Fin.ext (by dsimp; omega)
                      rw [hi', hj']; exact mem_insert_of_mem (mem_insert_self _ _)
                    · have hi' : i = ⟨1, by decide⟩ := Fin.ext h1
                      have hj' : j = ⟨2, by decide⟩ := Fin.ext (by dsimp; omega)
                      rw [hi', hj']; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))
                  | longNode _ _ => simp at hy
                | longNode _ _ => simp at hx
              intro u v hu hv huv
              rcases huv with h | h
              · exact hdir u v hu hv h
              · rw [ordEdge_symm]; exact hdir v u hv hu h
            have haZ : a ∈ ({.base, .zNode ⟨0, by omega⟩, .zNode ⟨1, by omega⟩, .zNode ⟨2, by omega⟩} : Finset _) :=
              hset ▸ by simp
            have hbZ : b ∈ ({.base, .zNode ⟨0, by omega⟩, .zNode ⟨1, by omega⟩, .zNode ⟨2, by omega⟩} : Finset _) :=
              hset ▸ by simp
            have hcZ : c ∈ ({.base, .zNode ⟨0, by omega⟩, .zNode ⟨1, by omega⟩, .zNode ⟨2, by omega⟩} : Finset _) :=
              hset ▸ by simp
            have hdZ : d ∈ ({.base, .zNode ⟨0, by omega⟩, .zNode ⟨1, by omega⟩, .zNode ⟨2, by omega⟩} : Finset _) :=
              hset ▸ by simp
            intro p hp
            simp only [mem_insert, mem_singleton] at hp
            rcases hp with rfl | rfl | rfl | rfl
            · exact hadj_z a b haZ hbZ e1
            · exact hadj_z b c hbZ hcZ e2
            · exact hadj_z c d hcZ hdZ e3
            · exact hadj_z d a hdZ haZ e4
          have hAcard : A.card = 4 := by
            rw [hAeq]
            have hne1 : ordEdge (PresV.bouq a) (PresV.bouq b) ≠ ordEdge (PresV.bouq b) (PresV.bouq c) :=
              ordEdge_ne_of_ne (by tauto)
            have hne2 : ordEdge (PresV.bouq a) (PresV.bouq b) ≠ ordEdge (PresV.bouq c) (PresV.bouq d) :=
              ordEdge_ne_of_ne (by tauto)
            have hne3 : ordEdge (PresV.bouq a) (PresV.bouq b) ≠ ordEdge (PresV.bouq d) (PresV.bouq a) :=
              ordEdge_ne_of_ne (by tauto)
            have hne4 : ordEdge (PresV.bouq b) (PresV.bouq c) ≠ ordEdge (PresV.bouq c) (PresV.bouq d) :=
              ordEdge_ne_of_ne (by tauto)
            have hne5 : ordEdge (PresV.bouq b) (PresV.bouq c) ≠ ordEdge (PresV.bouq d) (PresV.bouq a) :=
              ordEdge_ne_of_ne (by tauto)
            have hne6 : ordEdge (PresV.bouq c) (PresV.bouq d) ≠ ordEdge (PresV.bouq d) (PresV.bouq a) :=
              ordEdge_ne_of_ne (by tauto)
            rw [card_insert_of_notMem (by simp [hne1, hne2, hne3]),
                card_insert_of_notMem (by simp [hne4, hne5]),
                card_insert_of_notMem (by simp [hne6]), card_singleton]
          have hzcard : (zSquare P).card = 4 := zSquare_card P
          exact Finset.eq_of_subset_of_card_le hsub (by omega)

theorem presGraph_chordlessSquares_card_le_one (P : MarkedPres) :
    (chordlessSquares (presGraph P)).card ≤ 1 :=
  (card_le_card (presGraph_chordlessSquares_subset P)).trans (by simp)

/-- `zSquare P` has 4 distinct edges inside `edges (presGraph P)`. -/
lemma zSquare_sub_edges (P : MarkedPres) : zSquare P ⊆ edges (presGraph P) := by
  intro p hp
  simp only [zSquare, mem_insert, mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl
  all_goals exact ordEdge_mem_edges (presGraph P) (Or.inl rfl)

/-- `presGraph P` is connected: every vertex reaches `.bouq .base` via `edges (presGraph P)`. -/
theorem presGraph_connected (P : MarkedPres) :
    ∀ u v : PresV P, Relation.ReflTransGen (presGraph P).adj u v := by
  have hto_base : ∀ u : PresV P, Relation.ReflTransGen (presGraph P).adj u (.bouq .base) := by
    have hbouq : ∀ b : BouquetV P.numLong,
        Relation.ReflTransGen (presGraph P).adj (.bouq b) (.bouq .base) := by
      intro b
      cases b with
      | base => exact .refl
      | zNode i =>
        have hz0b : (presGraph P).adj (.bouq (.zNode ⟨0, by decide⟩)) (.bouq .base) := Or.inr rfl
        have hz10 : (presGraph P).adj (.bouq (.zNode ⟨1, by decide⟩)) (.bouq (.zNode ⟨0, by decide⟩)) := Or.inr rfl
        have hz2b : (presGraph P).adj (.bouq (.zNode ⟨2, by decide⟩)) (.bouq .base) := Or.inl rfl
        fin_cases i
        · exact Relation.ReflTransGen.single hz0b
        · exact (Relation.ReflTransGen.single hz10).trans (Relation.ReflTransGen.single hz0b)
        · exact Relation.ReflTransGen.single hz2b
      | longNode g j =>
        have hl0b : (presGraph P).adj (.bouq (.longNode g ⟨0, by decide⟩)) (.bouq .base) := Or.inr rfl
        have hl10 : (presGraph P).adj (.bouq (.longNode g ⟨1, by decide⟩)) (.bouq (.longNode g ⟨0, by decide⟩)) := Or.inr ⟨rfl, rfl⟩
        have hl21 : (presGraph P).adj (.bouq (.longNode g ⟨2, by decide⟩)) (.bouq (.longNode g ⟨1, by decide⟩)) := Or.inr ⟨rfl, rfl⟩
        have hl34 : (presGraph P).adj (.bouq (.longNode g ⟨3, by decide⟩)) (.bouq (.longNode g ⟨4, by decide⟩)) := Or.inl ⟨rfl, rfl⟩
        have hl45 : (presGraph P).adj (.bouq (.longNode g ⟨4, by decide⟩)) (.bouq (.longNode g ⟨5, by decide⟩)) := Or.inl ⟨rfl, rfl⟩
        have hl5b : (presGraph P).adj (.bouq (.longNode g ⟨5, by decide⟩)) (.bouq .base) := Or.inl rfl
        fin_cases j
        · exact Relation.ReflTransGen.single hl0b
        · exact (Relation.ReflTransGen.single hl10).trans (Relation.ReflTransGen.single hl0b)
        · exact ((Relation.ReflTransGen.single hl21).trans (Relation.ReflTransGen.single hl10)).trans
            (Relation.ReflTransGen.single hl0b)
        · exact ((Relation.ReflTransGen.single hl34).trans (Relation.ReflTransGen.single hl45)).trans
            (Relation.ReflTransGen.single hl5b)
        · exact (Relation.ReflTransGen.single hl45).trans (Relation.ReflTransGen.single hl5b)
        · exact Relation.ReflTransGen.single hl5b
    have hring_down : ∀ (r : Fin P.numRels) (l : Fin 3) (j : Fin (P.walkLen r)),
        (presGraph P).adj (.ring r l j) (presDown P r l j) := by
      intro r l j; fin_cases l
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr (Or.inl rfl))
      · exact Or.inl (Or.inr (Or.inl rfl))
    intro u
    cases u with
    | bouq b => exact hbouq b
    | ring r l j =>
      fin_cases l
      · exact (Relation.ReflTransGen.single (hring_down r ⟨0, by omega⟩ j)).trans (hbouq _)
      · exact ((Relation.ReflTransGen.single (hring_down r ⟨1, by omega⟩ j)).tail (hring_down r ⟨0, by omega⟩ j)).trans (hbouq _)
      · exact (((Relation.ReflTransGen.single (hring_down r ⟨2, by omega⟩ j)).tail (hring_down r ⟨1, by omega⟩ j)).tail
          (hring_down r ⟨0, by omega⟩ j)).trans (hbouq _)
    | tip r =>
      have h0 : 0 < P.walkLen r := by have := P.walkLen_ge7 r; omega
      let j0 : Fin (P.walkLen r) := ⟨0, h0⟩
      have hsp : (presGraph P).adj (.tip r) (.ring r ⟨2, by omega⟩ j0) := Or.inl ⟨rfl, rfl⟩
      exact ((((Relation.ReflTransGen.single hsp).tail (hring_down r ⟨2, by omega⟩ j0)).tail
        (hring_down r ⟨1, by omega⟩ j0)).tail (hring_down r ⟨0, by omega⟩ j0)).trans (hbouq _)
  have hsymm : ∀ {a b : PresV P}, Relation.ReflTransGen (presGraph P).adj a b →
      Relation.ReflTransGen (presGraph P).adj b a := by
    intro a b h
    induction h with
    | refl => exact .refl
    | tail _ hs ih => exact (Relation.ReflTransGen.single ((presGraph P).symm hs)).trans ih
  intro u v
  exact (hto_base u).trans (hsymm (hto_base v))

/-- Exact edge count of `presGraph P`: `4 + 7 * numLong + ∑ r, 10 * walkLen r`. -/
theorem card_edges_presGraph (P : MarkedPres) :
    (edges (presGraph P)).card = 4 + 7 * P.numLong + ∑ r : Fin P.numRels, 10 * P.walkLen r := by
  -- First show `presDir P` is asymmetric, so `edges (presGraph P)` bijects with `{p // presDir P p.1 p.2}`!
  have hasym : ∀ u v : PresV P, presDir P u v → ¬ presDir P v u := by
    intro u v huv hvu
    cases u with
    | bouq a =>
      cases v with
      | bouq b => exact bouquetDir_asym huv hvu
      | ring _ _ _ => simp [presDir] at huv
      | tip _ => simp [presDir] at huv
    | tip r =>
      cases v <;> simp [presDir] at hvu
    | ring r l j =>
      cases v with
      | bouq _ => simp [presDir] at hvu
      | tip _ => simp [presDir] at huv
      | ring r' l' j' =>
        rcases huv with ⟨rfl, rfl, hm1⟩ | h1 | h1
        · rcases hvu with ⟨_, _, hm2⟩ | h2 | h2
          · have hL := P.walkLen_ge7 r
            have hj := j.isLt; have hj' := j'.isLt
            have h2step : j.val = (j.val + 2) % P.walkLen r := by
              calc j.val = (j'.val + 1) % P.walkLen r := hm2
                _ = ((j.val + 1) % P.walkLen r + 1) % P.walkLen r := by rw [hm1]
                _ = (j.val + 2) % P.walkLen r := by rw [Nat.mod_add_mod]
            by_cases hlt2 : j.val + 2 < P.walkLen r
            · rw [Nat.mod_eq_of_lt hlt2] at h2step; omega
            · have hsub : j.val + 2 = P.walkLen r + (j.val + 2 - P.walkLen r) := by omega
              rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at h2step; omega
          · have := congrArg presDepth h2; rw [presDepth_down] at this; simp [presDepth] at this
          · have := congrArg presDepth h2; rw [presDepth_down] at this; simp [presDepth] at this
        · have hd1 : l'.val + 1 = l.val := by
            have := congrArg presDepth h1; rw [presDepth_down] at this; simpa [presDepth] using this
          rcases hvu with ⟨_, rfl, _⟩ | h2 | h2
          · omega
          · have := congrArg presDepth h2; rw [presDepth_down] at this; simp [presDepth] at this; omega
          · have := congrArg presDepth h2; rw [presDepth_down] at this; simp [presDepth] at this; omega
        · have hd1 : l'.val + 1 = l.val := by
            have := congrArg presDepth h1; rw [presDepth_down] at this; simpa [presDepth] using this
          rcases hvu with ⟨_, rfl, _⟩ | h2 | h2
          · omega
          · have := congrArg presDepth h2; rw [presDepth_down] at this; simp [presDepth] at this; omega
          · have := congrArg presDepth h2; rw [presDepth_down] at this; simp [presDepth] at this; omega
  -- Bijection between `edges (presGraph P)` and `dirEdges := univ.filter (fun p => presDir P p.1 p.2)`!
  let dirEdges : Finset (PresV P × PresV P) := Finset.univ.filter (fun p => presDir P p.1 p.2)
  have hcard_eq : (edges (presGraph P)).card = dirEdges.card := by
    refine Finset.card_bij (fun e he => if presDir P e.1 e.2 then e else e.swap) ?_ ?_ ?_
    · intro e he
      have hadj := adj_of_mem_edges (presGraph P) he
      by_cases hd : presDir P e.1 e.2
      · simp only [hd, ↓reduceIte, dirEdges, mem_filter, mem_univ, true_and]
      · simp only [hd, ↓reduceIte, dirEdges, mem_filter, mem_univ, true_and, Prod.swap]
        exact hadj.resolve_left hd
    · intro e1 he1 e2 he2 heq
      have hlt1 := lt_of_mem_edges (presGraph P) he1
      have hlt2 := lt_of_mem_edges (presGraph P) he2
      by_cases h1 : presDir P e1.1 e1.2 <;> by_cases h2 : presDir P e2.1 e2.2 <;>
        simp only [h1, h2, ↓reduceIte] at heq
      · exact heq
      · exfalso; rw [heq] at hlt1; exact lt_asymm hlt1 hlt2
      · exfalso; rw [← heq] at hlt2; exact lt_asymm hlt1 hlt2
      · exact Prod.swap_injective heq
    · intro p hp
      have hdp : presDir P p.1 p.2 := (mem_filter.mp hp).2
      have hne : p.1 ≠ p.2 := fun h => presDir_loopless P p.1 (h ▸ hdp)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine ⟨p, (mem_edges_iff (presGraph P)).mpr ⟨hlt, Or.inl hdp⟩, ?_⟩
        simp [hdp]
      · refine ⟨p.swap, (mem_edges_iff (presGraph P)).mpr ⟨hgt, Or.inr hdp⟩, ?_⟩
        have hnot : ¬ presDir P p.2 p.1 := hasym p.1 p.2 hdp
        simp [Prod.swap, hnot]
  rw [hcard_eq]
  -- Count `dirEdges` by summing out-degree `outDeg u` over `u : PresV P`!
  let outDeg : PresV P → ℕ := fun u => (Finset.univ.filter (fun v => presDir P u v)).card
  have hsum : dirEdges.card = ∑ u : PresV P, outDeg u := by
    have h1 : dirEdges = Finset.univ.biUnion (fun u : PresV P =>
        (Finset.univ.filter (fun v => presDir P u v)).map
          ⟨fun v => (u, v), fun _ _ h => (Prod.mk.inj h).2⟩) := by
      ext ⟨u, v⟩
      simp only [dirEdges, mem_filter, mem_univ, true_and, mem_biUnion, mem_map]
      constructor
      · intro h; exact ⟨u, v, h, rfl⟩
      · rintro ⟨a, b, h, heq⟩; rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact h
    rw [h1, Finset.card_biUnion]
    · apply Finset.sum_congr rfl; intro u _; rw [card_map]
    · intro u1 _ u2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [mem_map] at hp1 hp2
      obtain ⟨_, _, rfl⟩ := hp1
      obtain ⟨_, _, h2⟩ := hp2
      exact hne (Prod.mk.inj h2).1.symm
  rw [hsum]
  -- Compute out-degree of each vertex type!
  have hout_bouq_base : outDeg (.bouq .base) = 1 + P.numLong := by
    dsimp only [outDeg]
    let S : Finset (PresV P) :=
      insert (.bouq (.zNode ⟨0, by omega⟩))
        (Finset.univ.image (fun g : Fin P.numLong => PresV.bouq (.longNode g ⟨0, by omega⟩)))
    have hEq : Finset.univ.filter (fun v : PresV P => presDir P (.bouq .base) v) = S := by
      ext v; simp only [S, mem_filter, mem_univ, true_and, mem_insert, mem_image]
      cases v with
      | ring _ _ _ => simp [presDir]
      | tip _ => simp [presDir]
      | bouq b =>
        cases b with
        | base => simp [presDir, bouquetDir]
        | zNode i =>
          simp only [presDir, bouquetDir, PresV.bouq.injEq, BouquetV.zNode.injEq, reduceCtorEq,
            exists_false, or_false]
          exact ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
        | longNode g j =>
          simp only [presDir, bouquetDir, PresV.bouq.injEq, BouquetV.longNode.injEq, reduceCtorEq,
            false_or]
          exact ⟨fun h => ⟨g, rfl, Fin.ext h.symm⟩, by rintro ⟨_, rfl, rfl⟩; rfl⟩
    rw [hEq, card_insert_of_notMem (by simp), card_image_of_injective _ (fun g1 g2 h => by cases h; rfl),
        Finset.card_univ, Fintype.card_fin]
    omega
  have hout_bouq_z : ∀ i : Fin 3, outDeg (.bouq (.zNode i)) = 1 := by
    intro i; dsimp only [outDeg]
    by_cases hlt : i.val < 2
    · have h : Finset.univ.filter (fun v : PresV P => presDir P (.bouq (.zNode i)) v) =
          {.bouq (.zNode ⟨i.val + 1, by omega⟩)} := by
        ext v; simp only [mem_filter, mem_univ, true_and, mem_singleton]
        cases v with
        | ring _ _ _ => simp [presDir]
        | tip _ => simp [presDir]
        | bouq b => cases b with
          | base => simp [presDir, bouquetDir]; omega
          | zNode j =>
            simp only [presDir, bouquetDir, PresV.bouq.injEq, BouquetV.zNode.injEq]
            exact ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
          | longNode _ _ => simp [presDir, bouquetDir]
      rw [h, card_singleton]
    · have h : Finset.univ.filter (fun v : PresV P => presDir P (.bouq (.zNode i)) v) = {.bouq .base} := by
        ext v; simp only [mem_filter, mem_univ, true_and, mem_singleton]
        cases v with
        | ring _ _ _ => simp [presDir]
        | tip _ => simp [presDir]
        | bouq b => cases b with
          | base => simp [presDir, bouquetDir]; have := i.isLt; omega
          | zNode j => simp [presDir, bouquetDir]; have := i.isLt; have := j.isLt; omega
          | longNode _ _ => simp [presDir, bouquetDir]
      rw [h, card_singleton]
  have hout_bouq_long : ∀ (g : Fin P.numLong) (j : Fin 6), outDeg (.bouq (.longNode g j)) = 1 := by
    intro g j; dsimp only [outDeg]
    by_cases hlt : j.val < 5
    · have h : Finset.univ.filter (fun v : PresV P => presDir P (.bouq (.longNode g j)) v) =
          {.bouq (.longNode g ⟨j.val + 1, by omega⟩)} := by
        ext v; simp only [mem_filter, mem_univ, true_and, mem_singleton]
        cases v with
        | ring _ _ _ => simp [presDir]
        | tip _ => simp [presDir]
        | bouq b => cases b with
          | base => simp [presDir, bouquetDir]; omega
          | zNode _ => simp [presDir, bouquetDir]
          | longNode g' j' =>
            simp only [presDir, bouquetDir, PresV.bouq.injEq, BouquetV.longNode.injEq]
            exact ⟨fun ⟨hg, hj⟩ => ⟨hg.symm, Fin.ext hj⟩, fun ⟨hg, hj⟩ => ⟨hg.symm, congrArg Fin.val hj⟩⟩
      rw [h, card_singleton]
    · have h : Finset.univ.filter (fun v : PresV P => presDir P (.bouq (.longNode g j)) v) = {.bouq .base} := by
        ext v; simp only [mem_filter, mem_univ, true_and, mem_singleton]
        cases v with
        | ring _ _ _ => simp [presDir]
        | tip _ => simp [presDir]
        | bouq b => cases b with
          | base => simp [presDir, bouquetDir]; have := j.isLt; omega
          | zNode _ => simp [presDir, bouquetDir]
          | longNode _ j' => simp [presDir, bouquetDir]; have := j.isLt; have := j'.isLt; omega
      rw [h, card_singleton]
  have hout_ring : ∀ (r : Fin P.numRels) (l : Fin 3) (j : Fin (P.walkLen r)), outDeg (.ring r l j) = 3 := by
    intro r l j; dsimp only [outDeg]
    have hL := P.walkLen_ge7 r
    let jp := nextIdx (by omega) j
    have hEq : Finset.univ.filter (fun v : PresV P => presDir P (.ring r l j) v) =
        {.ring r l jp, presDown P r l j, presDown P r l jp} := by
      ext v; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      cases v with
      | tip _ =>
        simp only [presDir, false_iff, not_or]
        refine ⟨by simp, ?_, ?_⟩
        · intro h; have := congrArg presDepth h; rw [presDepth_down] at this; simp [presDepth] at this; omega
        · intro h; have := congrArg presDepth h; rw [presDepth_down] at this; simp [presDepth] at this; omega
      | bouq b =>
        simp only [presDir]
        constructor
        · rintro (h | h)
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
        · rintro (h | h | h)
          · cases h
          · exact Or.inl h
          · exact Or.inr h
      | ring r' l' j' =>
        simp only [presDir]
        constructor
        · rintro (⟨rfl, rfl, hm⟩ | h | h)
          · left; congr 1; exact Fin.ext hm
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
        · rintro (h | h | h)
          · left; cases h; exact ⟨rfl, rfl, rfl⟩
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
    rw [hEq]
    have hne1 : PresV.ring r l jp ≠ presDown P r l j := fun h => by
      have := congrArg presDepth h; rw [presDepth_down] at this; simp [presDepth] at this
    have hne2 : PresV.ring r l jp ≠ presDown P r l jp := fun h => by
      have := congrArg presDepth h; rw [presDepth_down] at this; simp [presDepth] at this
    have hne3 : presDown P r l j ≠ presDown P r l jp := presDown_ne_next P r l j
    rw [card_insert_of_notMem (by simp [hne1, hne2]), card_insert_of_notMem (by simp [hne3]), card_singleton]
  have hout_tip : ∀ r : Fin P.numRels, outDeg (.tip r) = P.walkLen r := by
    intro r; dsimp only [outDeg]
    have hEq : Finset.univ.filter (fun v : PresV P => presDir P (.tip r) v) =
        Finset.univ.image (fun j : Fin (P.walkLen r) => PresV.ring r ⟨2, by omega⟩ j) := by
      ext v; simp only [mem_filter, mem_univ, true_and, mem_image]
      cases v with
      | bouq _ => simp [presDir]
      | tip _ => simp [presDir]
      | ring r' l' j' =>
        simp only [presDir]
        constructor
        · rintro ⟨rfl, hl2⟩; exact ⟨j', by congr 1; exact Fin.ext hl2.symm⟩
        · rintro ⟨j, h⟩; cases h; exact ⟨rfl, rfl⟩
    rw [hEq, card_image_of_injective _ (fun j1 j2 h => by cases h; rfl), Finset.card_univ, Fintype.card_fin]
  -- Sum over `PresV P` via `presVEquiv P`!
  rw [← Equiv.sum_comp (presVEquiv P).symm]
  simp only [Fintype.sum_sum_type, presVEquiv, Equiv.coe_fn_symm_mk]
  have hsum_bouq : ∑ b : BouquetV P.numLong, outDeg (.bouq b) = 4 + 7 * P.numLong := by
    let eB : BouquetV P.numLong ≃ Unit ⊕ Fin 3 ⊕ (Fin P.numLong × Fin 6) :=
      { toFun := fun | .base => Sum.inl () | .zNode i => Sum.inr (Sum.inl i) | .longNode g j => Sum.inr (Sum.inr (g, j))
        invFun := fun | Sum.inl () => .base | Sum.inr (Sum.inl i) => .zNode i | Sum.inr (Sum.inr (g, j)) => .longNode g j
        left_inv := fun b => by cases b <;> rfl
        right_inv := fun x => by rcases x with ⟨⟩ | (i | ⟨g, j⟩) <;> rfl }
    rw [← Equiv.sum_comp eB.symm]
    simp only [Fintype.sum_sum_type, eB, Equiv.coe_fn_symm_mk,
      hout_bouq_base, hout_bouq_z, hout_bouq_long, Finset.sum_const, Finset.card_univ,
      Fintype.card_unit, Fintype.card_prod, Fintype.card_fin, smul_eq_mul, mul_one, one_mul]
    omega
  have hsum_rings : ∑ x : (r : Fin P.numRels) × (Fin 3 × Fin (P.walkLen r)),
      outDeg (.ring x.1 x.2.1 x.2.2) = ∑ r : Fin P.numRels, 9 * P.walkLen r := by
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro r _
    simp only [hout_ring, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      smul_eq_mul]
    ring
  have hsum_tips : ∑ r : Fin P.numRels, outDeg (.tip r) = ∑ r : Fin P.numRels, P.walkLen r := by
    apply Finset.sum_congr rfl; intro r _; exact hout_tip r
  rw [hsum_bouq, hsum_rings, hsum_tips, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  omega

end
end DPUndecidability
