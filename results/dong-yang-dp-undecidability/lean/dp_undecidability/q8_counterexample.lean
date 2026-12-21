import dp_undecidability.undecidability

namespace DPUndecidability

open Finset
open scoped Classical
noncomputable section

/-!
# The 248-Vertex, 778-Edge `Q₈` Presentation Graph Counterexample

Formalizes `docs/results/dp/README.md` §3 completely:

1. `q8Pres : MarkedPres` for `⟨a, b, z | z² = 1, a² = z, b² = z, a b a⁻¹ b⁻¹ = z⟩` (`Q₈`),
   with `presGraph q8Pres` connected, `K₄`-free, `248` vertices, `778` edges.
2. **Exact orbit-size-8 divisibility (`q8_eight_dvd_moved_z`):** in every finite `Q₈` action,
   `8 ∣ moved (ρ none)`, forcing `f = q - moved (ρ none) ≥ q % 8` with `f ≡ q % 8 [MOD 8]`.
3. **Residual polynomiality on every residue class mod 8 (`q8_eventually_quasipolynomial_8`):**
   for each `u : Fin 8`, there is a real polynomial `P_u` such that `(dpMin G q : ℝ) = P_u.eval q`
   for all sufficiently large `q` with `q % 8 = u`.
4. **Exact least eventual quasiperiod 8 (`q8_least_quasiperiod_8`):** for ANY eventual
   quasipolynomial representation of `dpMin G` of period `d ≥ 1`, `8 ∣ d` (hence `8 ≤ d`).
   In particular `¬ EventuallyPolynomial (dpMin G)`.
5. **Forced noncommutation (`q8_eventual_minimizer_noncommuting`):** for all sufficiently large `q`,
   every minimizing full cover `σ` of `presGraph q8Pres` is flat and has noncommuting based loop
   permutations `a * b ≠ b * a` (invariant under arbitrary gauge transformations).
-/

/-! ## Section 1: The `Q₈` presentation `q8Pres` and its vertex / edge counts -/

def q8RelList : List (List (Lit 2)) :=
  [ [(none, true), (none, true)],
    [(some ⟨0, by decide⟩, true), (some ⟨0, by decide⟩, true), (none, false)],
    [(some ⟨1, by decide⟩, true), (some ⟨1, by decide⟩, true), (none, false)],
    [(some ⟨0, by decide⟩, true), (some ⟨1, by decide⟩, true),
     (some ⟨0, by decide⟩, false), (some ⟨1, by decide⟩, false), (none, false)] ]

def q8Pres : MarkedPres where
  numLong := 2
  numRels := 4
  rels r := q8RelList[r.val]'r.isLt
  rel_nonempty r := by fin_cases r <;> decide
  rel_walk_ge7 r := by fin_cases r <;> decide
  rel_cyc_red r := by
    fin_cases r
    · intro i hi; simp [q8RelList] at hi ⊢
      have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl <;> simp [Lit.inv]
    · intro i hi; simp [q8RelList] at hi ⊢
      have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl <;> simp [Lit.inv]
    · intro i hi; simp [q8RelList] at hi ⊢
      have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl <;> simp [Lit.inv]
    · intro i hi; simp [q8RelList] at hi ⊢
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> simp [Lit.inv]

abbrev q8Graph : FinGraph (PresV q8Pres) := presGraph q8Pres

lemma q8Pres_walkLen :
    q8Pres.walkLen ⟨0, by decide⟩ = 8 ∧
    q8Pres.walkLen ⟨1, by decide⟩ = 18 ∧
    q8Pres.walkLen ⟨2, by decide⟩ = 18 ∧
    q8Pres.walkLen ⟨3, by decide⟩ = 32 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

theorem card_q8Graph_vertices : Fintype.card (PresV q8Pres) = 248 := by
  rw [card_presV]
  have hsum : ∑ r : Fin q8Pres.numRels, (3 * q8Pres.walkLen r + 1) = 232 := by
    change ∑ r : Fin 4, (3 * q8Pres.walkLen r + 1) = 232
    rw [Fin.sum_univ_four]
    obtain ⟨h0, h1, h2, h3⟩ := q8Pres_walkLen
    change (3 * q8Pres.walkLen ⟨0, by decide⟩ + 1) + (3 * q8Pres.walkLen ⟨1, by decide⟩ + 1) +
      (3 * q8Pres.walkLen ⟨2, by decide⟩ + 1) + (3 * q8Pres.walkLen ⟨3, by decide⟩ + 1) = 232
    omega
  rw [hsum]
  rfl

theorem card_q8Graph_edges : (edges q8Graph).card = 778 := by
  rw [card_edges_presGraph]
  have hsum : ∑ r : Fin q8Pres.numRels, 10 * q8Pres.walkLen r = 760 := by
    change ∑ r : Fin 4, 10 * q8Pres.walkLen r = 760
    rw [Fin.sum_univ_four]
    obtain ⟨h0, h1, h2, h3⟩ := q8Pres_walkLen
    change 10 * q8Pres.walkLen ⟨0, by decide⟩ + 10 * q8Pres.walkLen ⟨1, by decide⟩ +
      10 * q8Pres.walkLen ⟨2, by decide⟩ + 10 * q8Pres.walkLen ⟨3, by decide⟩ = 760
    omega
  rw [hsum]
  rfl

theorem q8Graph_connected : ∀ u v : PresV q8Pres, Relation.ReflTransGen q8Graph.adj u v :=
  presGraph_connected q8Pres

theorem q8Graph_isK4Free : IsK4Free q8Graph :=
  presGraph_isK4Free q8Pres

/-! ## Section 2: Abstract 8-element quaternion group `Q8Elem` and `IsAction q8Pres` -/

lemma isAction_q8Pres_iff {q : ℕ} (ρ : GenSym q8Pres.numLong → Equiv.Perm (Lab q)) :
    IsAction q8Pres ρ ↔
      let a := ρ (some ⟨0, by decide⟩)
      let b := ρ (some ⟨1, by decide⟩)
      let z := ρ none
      z * z = 1 ∧ a * a = z ∧ b * b = z ∧ z = b⁻¹ * a⁻¹ * b * a := by
  dsimp only
  let a := ρ (some ⟨0, by decide⟩)
  let b := ρ (some ⟨1, by decide⟩)
  let z := ρ none
  have hr0 : evalWord ρ (q8Pres.rels ⟨0, by decide⟩) = 1 ↔ z * z = 1 := by
    simp [q8Pres, q8RelList, evalWord, evalLit, z]
  have hr1 : evalWord ρ (q8Pres.rels ⟨1, by decide⟩) = 1 ↔ a * a = z := by
    change evalWord ρ [(some ⟨0, by decide⟩, true), (some ⟨0, by decide⟩, true), (none, false)] = 1 ↔ _
    simp only [evalWord, evalLit, Bool.false_eq_true, ↓reduceIte, one_mul, ← Equiv.Perm.inv_def]
    change z⁻¹ * a * a = 1 ↔ a * a = z
    constructor
    · intro h
      have h1 := congrArg (fun x => z * x) h
      simpa [mul_assoc] using h1
    · intro h
      rw [mul_assoc, h, inv_mul_cancel]
  have hr2 : evalWord ρ (q8Pres.rels ⟨2, by decide⟩) = 1 ↔ b * b = z := by
    change evalWord ρ [(some ⟨1, by decide⟩, true), (some ⟨1, by decide⟩, true), (none, false)] = 1 ↔ _
    simp only [evalWord, evalLit, Bool.false_eq_true, ↓reduceIte, one_mul, ← Equiv.Perm.inv_def]
    change z⁻¹ * b * b = 1 ↔ b * b = z
    constructor
    · intro h
      have h1 := congrArg (fun x => z * x) h
      simpa [mul_assoc] using h1
    · intro h
      rw [mul_assoc, h, inv_mul_cancel]
  have hr3 : evalWord ρ (q8Pres.rels ⟨3, by decide⟩) = 1 ↔ z = b⁻¹ * a⁻¹ * b * a := by
    change evalWord ρ [(some ⟨0, by decide⟩, true), (some ⟨1, by decide⟩, true),
      (some ⟨0, by decide⟩, false), (some ⟨1, by decide⟩, false), (none, false)] = 1 ↔ _
    simp only [evalWord, evalLit, Bool.false_eq_true, ↓reduceIte, one_mul, ← Equiv.Perm.inv_def]
    change z⁻¹ * b⁻¹ * a⁻¹ * b * a = 1 ↔ z = b⁻¹ * a⁻¹ * b * a
    constructor
    · intro h
      have h1 := congrArg (fun x => z * x) h
      simpa [mul_assoc] using h1.symm
    · intro h
      have h2 : z⁻¹ * (b⁻¹ * a⁻¹ * b * a) = 1 := by rw [← h, inv_mul_cancel]
      simpa [mul_assoc] using h2
  constructor
  · intro hact
    exact ⟨hr0.mp (hact ⟨0, by decide⟩), hr1.mp (hact ⟨1, by decide⟩),
           hr2.mp (hact ⟨2, by decide⟩), hr3.mp (hact ⟨3, by decide⟩)⟩
  · rintro ⟨h0, h1, h2, h3⟩ r
    fin_cases r
    · exact hr0.mpr h0
    · exact hr1.mpr h1
    · exact hr2.mpr h2
    · exact hr3.mpr h3

/-- Abstract 8-element quaternion group `Q₈ = {1, -1, i, -i, j, -j, k, -k}`. -/
inductive Q8Elem where
  | one | negOne | i | negI | j | negJ | k | negK
  deriving DecidableEq

def Q8Elem.toFin8 : Q8Elem → Fin 8
  | .one => 0 | .negOne => 1 | .i => 2 | .negI => 3
  | .j => 4 | .negJ => 5 | .k => 6 | .negK => 7

def Q8Elem.ofFin8 : Fin 8 → Q8Elem
  | ⟨0, _⟩ => .one | ⟨1, _⟩ => .negOne | ⟨2, _⟩ => .i | ⟨3, _⟩ => .negI
  | ⟨4, _⟩ => .j | ⟨5, _⟩ => .negJ | ⟨6, _⟩ => .k | ⟨7, _⟩ => .negK

def Q8Elem.equivFin8 : Q8Elem ≃ Fin 8 where
  toFun := Q8Elem.toFin8
  invFun := Q8Elem.ofFin8
  left_inv x := by cases x <;> rfl
  right_inv n := by fin_cases n <;> rfl

instance : Fintype Q8Elem := Fintype.ofEquiv (Fin 8) Q8Elem.equivFin8.symm

def Q8Elem.mul : Q8Elem → Q8Elem → Q8Elem
  | .one, x => x
  | x, .one => x
  | .negOne, .negOne => .one
  | .negOne, .i => .negI
  | .negOne, .negI => .i
  | .negOne, .j => .negJ
  | .negOne, .negJ => .j
  | .negOne, .k => .negK
  | .negOne, .negK => .k
  | .i, .negOne => .negI
  | .negI, .negOne => .i
  | .j, .negOne => .negJ
  | .negJ, .negOne => .j
  | .k, .negOne => .negK
  | .negK, .negOne => .k
  | .i, .i => .negOne
  | .i, .negI => .one
  | .i, .j => .k
  | .i, .negJ => .negK
  | .i, .k => .negJ
  | .i, .negK => .j
  | .negI, .i => .one
  | .negI, .negI => .negOne
  | .negI, .j => .negK
  | .negI, .negJ => .k
  | .negI, .k => .j
  | .negI, .negK => .negJ
  | .j, .i => .negK
  | .j, .negI => .k
  | .j, .j => .negOne
  | .j, .negJ => .one
  | .j, .k => .i
  | .j, .negK => .negI
  | .negJ, .i => .k
  | .negJ, .negI => .negK
  | .negJ, .j => .one
  | .negJ, .negJ => .negOne
  | .negJ, .k => .negI
  | .negJ, .negK => .i
  | .k, .i => .j
  | .k, .negI => .negJ
  | .k, .j => .negI
  | .k, .negJ => .i
  | .k, .k => .negOne
  | .k, .negK => .one
  | .negK, .i => .negJ
  | .negK, .negI => .j
  | .negK, .j => .i
  | .negK, .negJ => .negI
  | .negK, .k => .one
  | .negK, .negK => .negOne

def Q8Elem.inv : Q8Elem → Q8Elem
  | .one => .one
  | .negOne => .negOne
  | .i => .negI
  | .negI => .i
  | .j => .negJ
  | .negJ => .j
  | .k => .negK
  | .negK => .k

instance : Group Q8Elem where
  mul := Q8Elem.mul
  one := Q8Elem.one
  inv := Q8Elem.inv
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  inv_mul_cancel a := by cases a <;> rfl

lemma card_Q8Elem : Fintype.card Q8Elem = 8 := by
  rw [Fintype.card_congr Q8Elem.equivFin8, Fintype.card_fin]

/-- Every non-identity element `g ≠ 1` of `Q₈` is either `-1` or squares to `-1`. -/
lemma q8Elem_ne_one_pow (g : Q8Elem) (hg : g ≠ 1) : g = .negOne ∨ g * g = .negOne := by
  cases g
  · exact absurd rfl hg
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inr rfl
  · exact Or.inr rfl
  · exact Or.inr rfl
  · exact Or.inr rfl
  · exact Or.inr rfl

/-- Canonical group homomorphism `Q8Elem →* Equiv.Perm (Lab q)` induced by any `IsAction q8Pres ρ`. -/
def q8HomVal {q : ℕ} (ρ : GenSym q8Pres.numLong → Equiv.Perm (Lab q)) : Q8Elem → Equiv.Perm (Lab q)
  | .one => 1
  | .negOne => ρ none
  | .i => ρ (some ⟨0, by decide⟩)
  | .negI => ρ none * ρ (some ⟨0, by decide⟩)
  | .j => ρ (some ⟨1, by decide⟩)
  | .negJ => ρ none * ρ (some ⟨1, by decide⟩)
  | .k => ρ (some ⟨0, by decide⟩) * ρ (some ⟨1, by decide⟩)
  | .negK => ρ none * (ρ (some ⟨0, by decide⟩) * ρ (some ⟨1, by decide⟩))

def q8Hom {q : ℕ} {ρ : GenSym q8Pres.numLong → Equiv.Perm (Lab q)} (hρ : IsAction q8Pres ρ) :
    Q8Elem →* Equiv.Perm (Lab q) where
  toFun := q8HomVal ρ
  map_one' := rfl
  map_mul' := by
    obtain ⟨hz2, ha2, hb2, hcomm⟩ := (isAction_q8Pres_iff ρ).mp hρ
    let a := ρ (some ⟨0, by decide⟩)
    let b := ρ (some ⟨1, by decide⟩)
    let z := ρ none
    have hza : z * a = a * z := by
      have : a * a = z := ha2
      calc z * a = (a * a) * a := by rw [← this]
        _ = a * (a * a) := mul_assoc a a a
        _ = a * z := by rw [this]
    have hzb : z * b = b * z := by
      have : b * b = z := hb2
      calc z * b = (b * b) * b := by rw [← this]
        _ = b * (b * b) := mul_assoc b b b
        _ = b * z := by rw [this]
    have hba : b * a = z * (a * b) := by
      have h1 : a * b * z = b * a := by
        have hcomm' : z = b⁻¹ * a⁻¹ * b * a := hcomm
        calc a * b * z = a * b * (b⁻¹ * a⁻¹ * b * a) := by rw [hcomm']
          _ = a * (b * b⁻¹) * a⁻¹ * b * a := by simp only [mul_assoc]
          _ = (a * a⁻¹) * b * a := by simp only [mul_inv_cancel, mul_one, mul_assoc]
          _ = b * a := by simp only [mul_inv_cancel, one_mul]
      calc b * a = a * b * z := h1.symm
        _ = a * (b * z) := mul_assoc a b z
        _ = a * (z * b) := by rw [hzb]
        _ = (a * z) * b := (mul_assoc a z b).symm
        _ = (z * a) * b := by rw [hza]
        _ = z * (a * b) := mul_assoc z a b
    -- Left-associated confluent rewriting system for `Q₈` relations:
    have hzz : z * z = 1 := hz2
    have haa : a * a = z := ha2
    have hbb : b * b = z := hb2
    have haz : a * z = z * a := hza.symm
    have hbz : b * z = z * b := hzb.symm
    have hbaL : b * a = z * a * b := by rw [hba, mul_assoc]
    have hzzL : ∀ x, x * z * z = x := fun x => by rw [mul_assoc, hzz, mul_one]
    have haaL : ∀ x, x * a * a = x * z := fun x => by rw [mul_assoc, haa]
    have hbbL : ∀ x, x * b * b = x * z := fun x => by rw [mul_assoc, hbb]
    have hazL : ∀ x, x * a * z = x * z * a := fun x => by rw [mul_assoc, haz, ← mul_assoc]
    have hbzL : ∀ x, x * b * z = x * z * b := fun x => by rw [mul_assoc, hbz, ← mul_assoc]
    have hbaLL : ∀ x, x * b * a = x * z * a * b := fun x => by
      rw [mul_assoc, hbaL, ← mul_assoc, ← mul_assoc]
    dsimp only [a, b, z] at hzz hzzL haz hazL hbz hbzL haa haaL hbb hbbL hbaL hbaLL
    intro x y
    change q8HomVal ρ (Q8Elem.mul x y) = q8HomVal ρ x * q8HomVal ρ y
    cases x <;> cases y <;>
      dsimp only [Q8Elem.mul, q8HomVal] <;>
      simp only [one_mul, mul_one, ← mul_assoc, hzz, haz, hazL, hbz, hbzL,
        haa, haaL, hbb, hbbL, hbaL, hbaLL]

@[simp] lemma q8Hom_apply {q : ℕ} {ρ : GenSym q8Pres.numLong → Equiv.Perm (Lab q)}
    (hρ : IsAction q8Pres ρ) (g : Q8Elem) :
    q8Hom hρ g = q8HomVal ρ g := rfl

/-! ## Section 3: Orbit-size-8 divisibility (`8 ∣ moved (ρ none)`) -/

/-- In ANY finite `Q₈`-action `ρ` on `Lab q`, every element `g ≠ 1` in `Q₈` acts without fixed
points on the set `S = {x | ρ none x ≠ x}`, and consequently `8 ∣ moved (ρ none)`! -/
theorem q8_eight_dvd_moved_z {q : ℕ} {ρ : GenSym q8Pres.numLong → Equiv.Perm (Lab q)}
    (hρ : IsAction q8Pres ρ) :
    8 ∣ moved (ρ none) ∧
    (∀ (g : Q8Elem) (x : Lab q), g ≠ 1 → ρ none x ≠ x → q8Hom hρ g x ≠ x) := by
  let φ := q8Hom hρ
  have hnofix : ∀ (g : Q8Elem) (x : Lab q), g ≠ 1 → ρ none x ≠ x → φ g x ≠ x := by
    intro g x hg hzx hgx
    rcases q8Elem_ne_one_pow g hg with rfl | hg2
    · exact hzx hgx
    · have h1 : φ (g * g) x = x := by
        rw [map_mul, Equiv.Perm.coe_mul, Function.comp_apply, hgx, hgx]
      rw [hg2] at h1
      exact hzx h1
  refine ⟨?_, hnofix⟩
  let S : Finset (Lab q) := Finset.univ.filter (fun x => ρ none x ≠ x)
  let orb : Lab q → Finset (Lab q) := fun x => Finset.univ.image (fun g : Q8Elem => φ g x)
  have horb_card : ∀ x ∈ S, (orb x).card = 8 := by
    intro x hx
    have hzx : ρ none x ≠ x := (mem_filter.mp hx).2
    rw [card_image_of_injective]
    · exact card_Q8Elem
    · intro g₁ g₂ heq
      by_contra hne
      have hinv_ne : g₂⁻¹ * g₁ ≠ 1 := by
        intro h1
        have := congrArg (fun t => g₂ * t) h1
        simp only [mul_inv_cancel_left, mul_one] at this
        exact hne this
      have hfix : φ (g₂⁻¹ * g₁) x = x := by
        dsimp only at heq
        rw [map_mul, map_inv, Equiv.Perm.coe_mul, Function.comp_apply, heq]
        exact Equiv.symm_apply_apply (φ g₂) x
      exact hnofix _ x hinv_ne hzx hfix
  have horb_sub : ∀ x ∈ S, orb x ⊆ S := by
    intro x hx y hy
    have hzx : ρ none x ≠ x := (mem_filter.mp hx).2
    obtain ⟨g, _, rfl⟩ := mem_image.mp hy
    rw [mem_filter]
    refine ⟨mem_univ _, fun hfix => hzx ?_⟩
    have hcomm : Q8Elem.negOne * g = g * Q8Elem.negOne := by cases g <;> rfl
    have h1 : φ (Q8Elem.negOne * g) x = φ g x := by
      rw [map_mul, Equiv.Perm.coe_mul, Function.comp_apply]; exact hfix
    rw [hcomm, map_mul, Equiv.Perm.coe_mul, Function.comp_apply] at h1
    exact (φ g).injective h1
  have horb_eq_or_disj : ∀ x ∈ S, ∀ y ∈ S, orb x = orb y ∨ Disjoint (orb x) (orb y) := by
    intro x _ y _
    by_cases h : Disjoint (orb x) (orb y)
    · exact Or.inr h
    · left
      rw [Finset.not_disjoint_iff] at h
      obtain ⟨z, hz1, hz2⟩ := h
      obtain ⟨g₁, _, rfl⟩ := mem_image.mp hz1
      obtain ⟨g₂, _, heq⟩ := mem_image.mp hz2
      have hxy : y = φ (g₂⁻¹ * g₁) x := by
        rw [map_mul, map_inv, Equiv.Perm.coe_mul, Function.comp_apply, ← heq]
        exact (Equiv.symm_apply_apply (φ g₂) y).symm
      ext w
      simp only [orb, mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨g, rfl⟩
        refine ⟨g * (g₂⁻¹ * g₁)⁻¹, ?_⟩
        rw [hxy, ← Equiv.Perm.mul_apply, ← map_mul, mul_assoc, inv_mul_cancel, mul_one]
      · rintro ⟨g, rfl⟩
        refine ⟨g * (g₂⁻¹ * g₁), ?_⟩
        rw [hxy, ← Equiv.Perm.mul_apply, ← map_mul]
  let O := S.image orb
  have hbi : O.biUnion id = S := by
    ext x
    simp only [O, mem_biUnion, mem_image, id_eq]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, hx⟩; exact horb_sub y hy hx
    · intro hx
      exact ⟨orb x, ⟨x, hx, rfl⟩, mem_image.mpr ⟨1, mem_univ 1, by simp [φ, q8HomVal]⟩⟩
  have hcard : S.card = ∑ B ∈ O, B.card := by
    rw [← hbi, Finset.card_biUnion]
    · rfl
    · intro B₁ hB₁ B₂ hB₂ hne
      obtain ⟨x₁, hx₁, rfl⟩ := mem_image.mp hB₁
      obtain ⟨x₂, hx₂, rfl⟩ := mem_image.mp hB₂
      exact (horb_eq_or_disj x₁ hx₁ x₂ hx₂).resolve_left hne
  have hconst : ∑ B ∈ O, B.card = O.card * 8 := by
    have : ∀ B ∈ O, B.card = 8 := by
      intro B hB
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hB
      exact horb_card x hx
    rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul]
  exact ⟨O.card, by unfold moved; rw [hcard, hconst, mul_comm]⟩

/-- The faithful left-regular `Q₈` action on `Lab 8` (`Q8Elem ≃ Lab 8`), with `moved (ρ none) = 8`. -/
def q8RegAction : GenSym q8Pres.numLong → Equiv.Perm (Lab 8) :=
  fun
  | none => Q8Elem.equivFin8.permCongr (Equiv.mulLeft Q8Elem.negOne)
  | some ⟨0, _⟩ => Q8Elem.equivFin8.permCongr (Equiv.mulLeft Q8Elem.i)
  | some ⟨1, _⟩ => Q8Elem.equivFin8.permCongr (Equiv.mulLeft Q8Elem.j)

lemma q8RegAction_isAction : IsAction q8Pres q8RegAction := by
  let leftP : Q8Elem →* Equiv.Perm (Lab 8) :=
    { toFun := fun x => Q8Elem.equivFin8.permCongr (Equiv.mulLeft x)
      map_one' := by ext y; simp [Equiv.permCongr]
      map_mul' := fun x y => by ext z; simp [Equiv.permCongr] }
  rw [isAction_q8Pres_iff]
  have hz : q8RegAction none = leftP Q8Elem.negOne := rfl
  have ha : q8RegAction (some ⟨0, by decide⟩) = leftP Q8Elem.i := rfl
  have hb : q8RegAction (some ⟨1, by decide⟩) = leftP Q8Elem.j := rfl
  rw [hz, ha, hb]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← map_mul]; exact map_one leftP
  · rw [← map_mul]; rfl
  · rw [← map_mul]; rfl
  · rw [← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul]; rfl

lemma q8RegAction_z_nofix : ∀ x : Lab 8, q8RegAction none x ≠ x := by
  intro x hfix
  have := congrArg Q8Elem.equivFin8.symm hfix
  simp [q8RegAction, Equiv.permCongr] at this

/-! ## Section 4: Exact residual polynomial decomposition on each residue class mod 8 -/

/-- Abstract `Q₈` bouquet transport (`zNode 2 → base` carries `-1`, `long 0,5 → base` carries `i`,
`long 1,5 → base` carries `j`). -/
def q8BouquetTrans : BouquetV q8Pres.numLong → BouquetV q8Pres.numLong → Q8Elem
  | .zNode l, .base => if l.val = 2 then .negOne else 1
  | .base, .zNode l => if l.val = 2 then .negOne else 1
  | .longNode g l, .base => if l.val = 5 then (if g.val = 0 then .i else .j) else 1
  | .base, .longNode g l => if l.val = 5 then (if g.val = 0 then .negI else .negJ) else 1
  | _, _ => 1

lemma map_q8BouquetTrans {q : ℕ} {ρ : GenSym q8Pres.numLong → Equiv.Perm (Lab q)}
    (hρ : IsAction q8Pres ρ) (u v : BouquetV q8Pres.numLong) :
    q8Hom hρ (q8BouquetTrans u v) = bouquetTrans ρ u v := by
  have hz_inv : (ρ none).symm = ρ none := by
    have hz2 := ((isAction_q8Pres_iff ρ).mp hρ).1
    rw [← Equiv.Perm.inv_def]
    exact (eq_inv_of_mul_eq_one_left hz2).symm
  have ha_inv : (ρ (some ⟨0, by decide⟩)).symm = ρ none * ρ (some ⟨0, by decide⟩) := by
    obtain ⟨hz2, ha2, _, _⟩ := (isAction_q8Pres_iff ρ).mp hρ
    rw [← Equiv.Perm.inv_def]
    symm; apply eq_inv_of_mul_eq_one_left
    rw [mul_assoc, ha2, hz2]
  have hb_inv : (ρ (some ⟨1, by decide⟩)).symm = ρ none * ρ (some ⟨1, by decide⟩) := by
    obtain ⟨hz2, _, hb2, _⟩ := (isAction_q8Pres_iff ρ).mp hρ
    rw [← Equiv.Perm.inv_def]
    symm; apply eq_inv_of_mul_eq_one_left
    rw [mul_assoc, hb2, hz2]
  cases u with
  | base =>
    cases v with
    | base => rfl
    | zNode l =>
      dsimp only [q8BouquetTrans, bouquetTrans]
      split_ifs
      · exact hz_inv.symm
      · rfl
    | longNode g l =>
      fin_cases g
      · dsimp only [q8BouquetTrans, bouquetTrans]
        simp only [↓reduceIte]
        split_ifs
        · exact ha_inv.symm
        · rfl
      · dsimp only [q8BouquetTrans, bouquetTrans]
        simp only [one_ne_zero, ↓reduceIte]
        split_ifs
        · exact hb_inv.symm
        · rfl
  | zNode l =>
    cases v with
    | base =>
      dsimp only [q8BouquetTrans, bouquetTrans]
      split_ifs <;> rfl
    | _ => rfl
  | longNode g l =>
    cases v with
    | base =>
      fin_cases g
      · dsimp only [q8BouquetTrans, bouquetTrans]
        simp only [↓reduceIte]
        split_ifs <;> rfl
      · dsimp only [q8BouquetTrans, bouquetTrans]
        simp only [one_ne_zero, ↓reduceIte]
        split_ifs <;> rfl
    | _ => rfl

/-- Abstract `Q₈` prefix transport along relator `r` up to index `m`. -/
def q8PrefixTrans (r : Fin q8Pres.numRels) : ℕ → Q8Elem
  | 0 => 1
  | m + 1 =>
    if h : m < q8Pres.walkLen r then
      q8BouquetTrans (q8Pres.walkVert r ⟨m, h⟩)
        (q8Pres.walkVert r (nextIdx (by have := q8Pres.walkLen_ge7 r; omega) ⟨m, h⟩)) *
      q8PrefixTrans r m
    else q8PrefixTrans r m

lemma map_q8PrefixTrans {q : ℕ} {ρ : GenSym q8Pres.numLong → Equiv.Perm (Lab q)}
    (hρ : IsAction q8Pres ρ) (r : Fin q8Pres.numRels) (m : ℕ) :
    q8Hom hρ (q8PrefixTrans r m) = prefixTrans q8Pres ρ r m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    dsimp only [q8PrefixTrans, prefixTrans]
    split_ifs with h
    · rw [map_mul, ih, map_q8BouquetTrans]
      rfl
    · exact ih

/-- Abstract `Q₈` edge transport on `q8Graph`: every `coverOfAction q8Pres ρ` is the homomorphic
image of this single graph-only `Q8Elem` connection! -/
def q8EdgeTrans : PresV q8Pres → PresV q8Pres → Q8Elem
  | .tip r, .ring _ _ j => q8PrefixTrans r j.val
  | .ring r _ j, .tip _ => (q8PrefixTrans r j.val)⁻¹
  | u, v => q8BouquetTrans (presRetract u) (presRetract v)

lemma map_q8EdgeTrans {q : ℕ} {ρ : GenSym q8Pres.numLong → Equiv.Perm (Lab q)}
    (hρ : IsAction q8Pres ρ) {u v : PresV q8Pres} (h : q8Graph.adj u v) :
    q8Hom hρ (q8EdgeTrans u v) = (coverOfAction q8Pres ρ).trans h := by
  change q8Hom hρ (q8EdgeTrans u v) = coverOfActionMap q8Pres ρ u v
  cases u with
  | bouq a =>
    cases v with
    | tip r => rcases h with hd | hd <;> simp [presDir] at hd
    | bouq b => exact map_q8BouquetTrans hρ a b
    | ring r l j => exact map_q8BouquetTrans hρ a (q8Pres.walkVert r j)
  | ring r l j =>
    cases v with
    | bouq b => exact map_q8BouquetTrans hρ (q8Pres.walkVert r j) b
    | ring r' l' j' => exact map_q8BouquetTrans hρ (q8Pres.walkVert r j) (q8Pres.walkVert r' j')
    | tip r' =>
      have hr : r = r' := by rcases h with hd | hd <;> simp [presDir] at hd; exact hd.1.symm
      subst hr
      simp only [q8EdgeTrans, coverOfActionMap, map_inv, map_q8PrefixTrans, Equiv.Perm.inv_def]
  | tip r =>
    cases v with
    | bouq _ => rcases h with hd | hd <;> simp [presDir] at hd
    | tip _ => rcases h with hd | hd <;> simp [presDir] at hd
    | ring r' l' j' =>
      have hr : r = r' := by rcases h with hd | hd <;> simp [presDir] at hd; exact hd.1
      subst hr
      simp only [q8EdgeTrans, coverOfActionMap, map_q8PrefixTrans]

/-- Named generators `0` and `1` of `q8Pres` and case split (declared before marking `q8Pres`
irreducible so Lean never unfolds the 248-vertex `Finset` during unification). -/
def q8Gen0 : Fin q8Pres.numLong := ⟨0, by decide⟩
def q8Gen1 : Fin q8Pres.numLong := ⟨1, by decide⟩

lemma q8Pres_fin_cases {P : Fin q8Pres.numLong → Prop} (h0 : P q8Gen0) (h1 : P q8Gen1) :
    ∀ g : Fin q8Pres.numLong, P g := fun g => by
  fin_cases g
  · exact h0
  · exact h1

lemma q8Hom_i {q : ℕ} {ρ : GenSym q8Pres.numLong → Equiv.Perm (Lab q)} (hρ : IsAction q8Pres ρ) :
    q8Hom hρ .i = ρ (some q8Gen0) := rfl

lemma q8Hom_j {q : ℕ} {ρ : GenSym q8Pres.numLong → Equiv.Perm (Lab q)} (hρ : IsAction q8Pres ρ) :
    q8Hom hρ .j = ρ (some q8Gen1) := rfl

lemma q8Hom_negOne {q : ℕ} {ρ : GenSym q8Pres.numLong → Equiv.Perm (Lab q)} (hρ : IsAction q8Pres ρ) :
    q8Hom hρ .negOne = ρ none := rfl

lemma q8RegAction_negOne : q8RegAction none = Q8Elem.equivFin8.permCongr (Equiv.mulLeft .negOne) := rfl
lemma q8RegAction_i : q8RegAction (some q8Gen0) = Q8Elem.equivFin8.permCongr (Equiv.mulLeft .i) := rfl
lemma q8RegAction_j : q8RegAction (some q8Gen1) = Q8Elem.equivFin8.permCongr (Equiv.mulLeft .j) := rfl

lemma isAction_q8Pres_iff' {q : ℕ} (ρ : GenSym q8Pres.numLong → Equiv.Perm (Lab q)) :
    IsAction q8Pres ρ ↔
      let a := ρ (some q8Gen0)
      let b := ρ (some q8Gen1)
      let z := ρ none
      z * z = 1 ∧ a * a = z ∧ b * b = z ∧ z = b⁻¹ * a⁻¹ * b * a :=
  isAction_q8Pres_iff ρ

attribute [local irreducible] q8Pres

/-- Graph-only predicate: component `C` of `A ⊆ edges q8Graph` has trivial `Q₈` monodromy
(equivalently `compN (coverOfAction q8Pres q8RegAction) A C = 8`). -/
def isQ8TrivComp (A : Finset (PresV q8Pres × PresV q8Pres)) (C : Finset (PresV q8Pres)) : Prop :=
  ∃ ψ : PresV q8Pres → Q8Elem,
    ∀ e ∈ compEdges A C, q8EdgeTrans e.1 e.2 * ψ e.1 = ψ e.2

/-- Exact `compN` formula for ANY `Q₈` action `ρ` on `Lab q` decomposing into `q - f` regular-orbit
points (where `ρ none x ≠ x`) and `f` residual points (where `ρ none x = x`) carrying residual
action `ρ_res` on `Lab f`! -/
lemma compN_q8_split {q f : ℕ}
    {ρ : GenSym q8Pres.numLong → Equiv.Perm (Lab q)} (hρ : IsAction q8Pres ρ)
    {ρ_res : GenSym q8Pres.numLong → Equiv.Perm (Lab f)} (hρ_res : IsAction q8Pres ρ_res)
    (heqv : ∃ eF : {x : Lab q // ρ none x = x} ≃ Lab f,
      ∀ (s : GenSym q8Pres.numLong) (x : {x : Lab q // ρ none x = x}),
        (eF.symm (ρ_res s (eF x))).val = ρ s x.val)
    {A : Finset (PresV q8Pres × PresV q8Pres)} (hA : A ⊆ edges q8Graph)
    {C : Finset (PresV q8Pres)} (hC : C ∈ comps A) :
    compN q8Graph (coverOfAction q8Pres ρ) A C =
      if isQ8TrivComp A C then q
      else compN q8Graph (coverOfAction q8Pres ρ_res) A C := by
  obtain ⟨eF, heF⟩ := heqv
  have heF_hom : ∀ (g : Q8Elem) (x : {x : Lab q // ρ none x = x}),
      (eF.symm (q8Hom hρ_res g (eF x))).val = q8Hom hρ g x.val := by
    have hmul_F : ∀ (g₁ g₂ : Q8Elem),
        (∀ x, (eF.symm (q8Hom hρ_res g₁ (eF x))).val = q8Hom hρ g₁ x.val) →
        (∀ x, (eF.symm (q8Hom hρ_res g₂ (eF x))).val = q8Hom hρ g₂ x.val) →
        ∀ x, (eF.symm (q8Hom hρ_res (g₁ * g₂) (eF x))).val = q8Hom hρ (g₁ * g₂) x.val := by
      intro g₁ g₂ h₁ h₂ x
      rw [map_mul, map_mul, Equiv.Perm.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply,
          Function.comp_apply, ← h₂ x]
      have := h₁ (eF.symm (q8Hom hρ_res g₂ (eF x)))
      simpa using this
    intro g
    cases g with
    | one => intro x; simp only [q8Hom_apply, q8HomVal, Equiv.Perm.coe_one, id_eq, Equiv.symm_apply_apply]
    | negOne => simpa only [q8Hom_negOne] using heF none
    | i => simpa only [q8Hom_i] using heF (some q8Gen0)
    | negI =>
      exact hmul_F .negOne .i (by simpa only [q8Hom_negOne] using heF none)
        (by simpa only [q8Hom_i] using heF (some q8Gen0))
    | j => simpa only [q8Hom_j] using heF (some q8Gen1)
    | negJ =>
      exact hmul_F .negOne .j (by simpa only [q8Hom_negOne] using heF none)
        (by simpa only [q8Hom_j] using heF (some q8Gen1))
    | k =>
      exact hmul_F .i .j (by simpa only [q8Hom_i] using heF (some q8Gen0))
        (by simpa only [q8Hom_j] using heF (some q8Gen1))
    | negK =>
      exact hmul_F .negOne .k (by simpa only [q8Hom_negOne] using heF none)
        (hmul_F .i .j (by simpa only [q8Hom_i] using heF (some q8Gen0))
          (by simpa only [q8Hom_j] using heF (some q8Gen1)))
  obtain ⟨r, hr⟩ := Finset.card_pos.mp (comps_nonempty hC)
  let e8 : Q8Elem ≃ Lab 8 := Q8Elem.equivFin8
  have hreg_mul : ∀ g : Q8Elem, q8Hom q8RegAction_isAction g = e8.permCongr (Equiv.mulLeft g) := by
    let leftP : Q8Elem →* Equiv.Perm (Lab 8) :=
      { toFun := fun x => e8.permCongr (Equiv.mulLeft x)
        map_one' := by ext y; simp [Equiv.permCongr]
        map_mul' := fun x y => by ext z; simp [Equiv.permCongr] }
    intro g
    have hz : q8Hom q8RegAction_isAction .negOne = leftP .negOne := by
      rw [q8Hom_negOne, q8RegAction_negOne]; rfl
    have hi : q8Hom q8RegAction_isAction .i = leftP .i := by
      rw [q8Hom_i, q8RegAction_i]; rfl
    have hj : q8Hom q8RegAction_isAction .j = leftP .j := by
      rw [q8Hom_j, q8RegAction_j]; rfl
    cases g with
    | one => exact (map_one leftP).symm
    | negOne => exact hz
    | i => exact hi
    | j => exact hj
    | negI => change q8Hom q8RegAction_isAction (.negOne * .i) = _; rw [map_mul, hz, hi, ← map_mul]; rfl
    | negJ => change q8Hom q8RegAction_isAction (.negOne * .j) = _; rw [map_mul, hz, hj, ← map_mul]; rfl
    | k => change q8Hom q8RegAction_isAction (.i * .j) = _; rw [map_mul, hi, hj, ← map_mul]; rfl
    | negK => change q8Hom q8RegAction_isAction (.negOne * (.i * .j)) = _
              rw [map_mul, map_mul, hz, hi, hj, ← map_mul, ← map_mul]; rfl
  have htreeQ8 : ∃ φQ : PresV q8Pres → Q8Elem, φQ r = 1 ∧
      ∀ {q' : ℕ} {ρ' : GenSym q8Pres.numLong → Equiv.Perm (Lab q')} (hρ' : IsAction q8Pres ρ')
        (c : {v : PresV q8Pres // v ∈ C} → Lab q'),
        compMatch q8Graph (coverOfAction q8Pres ρ') A C c →
        ∀ v : {v : PresV q8Pres // v ∈ C}, c v = q8Hom hρ' (φQ v.val) (c ⟨r, hr⟩) := by
    suffices hgrow : ∀ (k : ℕ) (S : Finset (PresV q8Pres)), S ⊆ C → r ∈ S → C.card - S.card ≤ k →
        (∃ φS : PresV q8Pres → Q8Elem, φS r = 1 ∧
          ∀ {q' : ℕ} {ρ' : GenSym q8Pres.numLong → Equiv.Perm (Lab q')} (hρ' : IsAction q8Pres ρ')
            (c : {v : PresV q8Pres // v ∈ C} → Lab q'),
            compMatch q8Graph (coverOfAction q8Pres ρ') A C c →
            ∀ v : {v : PresV q8Pres // v ∈ C}, v.val ∈ S → c v = q8Hom hρ' (φS v.val) (c ⟨r, hr⟩)) →
        ∃ φQ : PresV q8Pres → Q8Elem, φQ r = 1 ∧
          ∀ {q' : ℕ} {ρ' : GenSym q8Pres.numLong → Equiv.Perm (Lab q')} (hρ' : IsAction q8Pres ρ')
            (c : {v : PresV q8Pres // v ∈ C} → Lab q'),
            compMatch q8Graph (coverOfAction q8Pres ρ') A C c →
            ∀ v : {v : PresV q8Pres // v ∈ C}, c v = q8Hom hρ' (φQ v.val) (c ⟨r, hr⟩) by
      refine hgrow C.card {r} (singleton_subset_iff.mpr hr) (mem_singleton_self r) (by omega) ?_
      refine ⟨fun _ => 1, rfl, fun hρ' c _ v hv => ?_⟩
      have hvr : v = ⟨r, hr⟩ := Subtype.ext (mem_singleton.mp hv)
      rw [hvr]; change c ⟨r, hr⟩ = q8Hom hρ' 1 (c ⟨r, hr⟩); rw [map_one]; rfl
    intro k
    induction k with
    | zero =>
      intro S hSC hrS h0 ⟨φS, hφr, hdet⟩
      have hSeq : S = C := Finset.eq_of_subset_of_card_le hSC (by omega)
      exact ⟨φS, hφr, fun hρ' c hc v => hdet hρ' c hc v (hSeq ▸ v.property)⟩
    | succ k ih =>
      intro S hSC hrS hle ⟨φS, hφr, hdet⟩
      by_cases hSeq : S = C
      · exact ⟨φS, hφr, fun hρ' c hc v => hdet hρ' c hc v (hSeq ▸ v.property)⟩
      · have hcross : ∃ e ∈ compEdges A C, (e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.2 ∈ S ∧ e.1 ∉ S) := by
          obtain ⟨w, hwC, hwnS⟩ : ∃ w ∈ C, w ∉ S := by
            by_contra hall; push Not at hall
            exact hSeq (Finset.Subset.antisymm hSC hall)
          have hreach : reachA A r w := by
            obtain ⟨u, _, rfl⟩ := mem_image.mp hC
            exact (reachA_symm (mem_compOf_iff.mp hr)).trans (mem_compOf_iff.mp hwC)
          unfold reachA at hreach
          have haux : ∀ y, Relation.ReflTransGen (adjA A) r y → y ∉ S →
              ∃ e ∈ compEdges A C, (e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.2 ∈ S ∧ e.1 ∉ S) := by
            intro y hy
            induction hy with
            | refl => intro hnr; exact False.elim (hnr hrS)
            | @tail a b hab hstep ih' =>
              intro hbnS
              by_cases haS : a ∈ S
              · rcases hstep with h1 | h2
                · exact ⟨(a, b), mem_filter.mpr ⟨h1, hSC haS⟩, Or.inl ⟨haS, hbnS⟩⟩
                · have hbC : b ∈ C := by
                    obtain ⟨u, _, rfl⟩ := mem_image.mp hC
                    exact mem_compOf_iff.mpr ((mem_compOf_iff.mp (hSC haS)).tail (Or.inr h2))
                  exact ⟨(b, a), mem_filter.mpr ⟨h2, hbC⟩, Or.inr ⟨haS, hbnS⟩⟩
              · exact ih' haS
          exact haux w hreach hwnS
        obtain ⟨e, he, hdir⟩ := hcross
        obtain ⟨he1C, he2C⟩ := compEdges_both_mem hC he
        have heA : e ∈ A := (mem_filter.mp he).1
        have hadj := adj_of_mem_edges q8Graph (hA heA)
        rcases hdir with ⟨h1S, h2nS⟩ | ⟨h2S, h1nS⟩
        · let S' := insert e.2 S
          let φS' : PresV q8Pres → Q8Elem := fun v =>
            if v = e.2 then q8EdgeTrans e.1 e.2 * φS e.1 else φS v
          refine ih S' (insert_subset_iff.mpr ⟨he2C, hSC⟩) (mem_insert_of_mem hrS)
            (by rw [card_insert_of_notMem h2nS]; omega) ⟨φS', ?_, ?_⟩
          · have hrne : r ≠ e.2 := fun h => h2nS (h ▸ hrS)
            simp [φS', hrne, hφr]
          · intro q' ρ' hρ' c hc v hv
            rcases mem_insert.mp hv with hv2 | hvS
            · have hveq : v = ⟨e.2, he2C⟩ := Subtype.ext hv2
              rw [hveq]; simp only [φS', ↓reduceIte, map_mul, Equiv.Perm.coe_mul, Function.comp_apply]
              rw [map_q8EdgeTrans hρ' hadj, ← hdet hρ' c hc ⟨e.1, he1C⟩ h1S]
              exact (hc e he hadj he1C he2C).symm
            · have hvne : v.val ≠ e.2 := fun h => h2nS (h ▸ hvS)
              simp only [φS', hvne, ↓reduceIte]
              exact hdet hρ' c hc v hvS
        · let S' := insert e.1 S
          let φS' : PresV q8Pres → Q8Elem := fun v =>
            if v = e.1 then (q8EdgeTrans e.1 e.2)⁻¹ * φS e.2 else φS v
          refine ih S' (insert_subset_iff.mpr ⟨he1C, hSC⟩) (mem_insert_of_mem hrS)
            (by rw [card_insert_of_notMem h1nS]; omega) ⟨φS', ?_, ?_⟩
          · have hrne : r ≠ e.1 := fun h => h1nS (h ▸ hrS)
            simp [φS', hrne, hφr]
          · intro q' ρ' hρ' c hc v hv
            rcases mem_insert.mp hv with hv1 | hvS
            · have hveq : v = ⟨e.1, he1C⟩ := Subtype.ext hv1
              rw [hveq]; simp only [φS', ↓reduceIte, map_mul, map_inv, Equiv.Perm.coe_mul,
                Function.comp_apply, map_q8EdgeTrans hρ' hadj, ← hdet hρ' c hc ⟨e.2, he2C⟩ h2S]
              rw [← hc e he hadj he1C he2C]
              exact (Equiv.symm_apply_apply _ _).symm
            · have hvne : v.val ≠ e.1 := fun h => h1nS (h ▸ hvS)
              simp only [φS', hvne, ↓reduceIte]
              exact hdet hρ' c hc v hvS
  obtain ⟨φQ, hφQr, hφQ_det⟩ := htreeQ8
  let loops : Finset Q8Elem := (compEdges A C).image fun e =>
    (φQ e.2)⁻¹ * (q8EdgeTrans e.1 e.2 * φQ e.1)
  have hcompN_eq : ∀ {q' : ℕ} {ρ' : GenSym q8Pres.numLong → Equiv.Perm (Lab q')} (hρ' : IsAction q8Pres ρ'),
      compN q8Graph (coverOfAction q8Pres ρ') A C =
        (Finset.univ.filter (fun x : Lab q' => ∀ g ∈ loops, q8Hom hρ' g x = x)).card := by
    intro q' ρ' hρ'
    let φ' : PresV q8Pres → Equiv.Perm (Lab q') := fun v => q8Hom hρ' (φQ v)
    have hφ'r : φ' r = 1 := by simp only [φ', hφQr, map_one]
    rw [compN_eq_fixSet_of_tree q8Graph (coverOfAction q8Pres ρ') hA hC r hr φ' hφ'r
        (fun c hc v => hφQ_det hρ' c hc v)]
    congr 1
    ext x
    simp only [fixSet, mem_filter, mem_univ, true_and, mem_image, mem_attach, true_and,
      Subtype.exists, loops]
    constructor
    · intro h g hg
      obtain ⟨e, he, rfl⟩ := hg
      have hadj := adj_of_mem_edges q8Graph (hA (mem_filter.mp he).1)
      have hx := h _ ⟨e, he, rfl⟩
      simpa only [φ', map_mul, map_inv, map_q8EdgeTrans hρ' hadj, Equiv.Perm.inv_def] using hx
    · intro h π hπ
      obtain ⟨e, he, rfl⟩ := hπ
      have hadj := adj_of_mem_edges q8Graph (hA (mem_filter.mp he).1)
      have hx := h _ ⟨e, he, rfl⟩
      simpa only [φ', map_mul, map_inv, map_q8EdgeTrans hρ' hadj, Equiv.Perm.inv_def] using hx
  -- Characterize `isQ8TrivComp A C` by `∀ g ∈ loops, g = 1`:
  have htriv_iff : isQ8TrivComp A C ↔ ∀ g ∈ loops, g = 1 := by
    constructor
    · rintro ⟨ψ, hψ⟩ g hg
      obtain ⟨e, he, rfl⟩ := mem_image.mp hg
      let c : {v : PresV q8Pres // v ∈ C} → Lab 8 := fun v => e8 (ψ v.val)
      have hc : compMatch q8Graph (coverOfAction q8Pres q8RegAction) A C c := by
        intro e' he' hadj' _ _
        rw [← map_q8EdgeTrans q8RegAction_isAction hadj', hreg_mul]
        simp only [c, Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.coe_mulLeft]
        exact congrArg e8 (hψ e' he')
      have h1 := hφQ_det q8RegAction_isAction c hc ⟨e.1, (compEdges_both_mem hC he).1⟩
      have h2 := hφQ_det q8RegAction_isAction c hc ⟨e.2, (compEdges_both_mem hC he).2⟩
      rw [hreg_mul] at h1 h2
      have hψ1 : ψ e.1 = φQ e.1 * ψ r := by
        have := congrArg e8.symm h1; simpa [c, Equiv.permCongr] using this
      have hψ2 : ψ e.2 = φQ e.2 * ψ r := by
        have := congrArg e8.symm h2; simpa [c, Equiv.permCongr] using this
      have hmul := hψ e he
      rw [hψ1, hψ2, ← mul_assoc] at hmul
      have hcancel := mul_right_cancel hmul
      rw [hcancel, inv_mul_cancel]
    · intro hall
      refine ⟨φQ, fun e he => ?_⟩
      have h1 := hall _ (mem_image.mpr ⟨e, he, rfl⟩)
      have h2 := congrArg (fun t => φQ e.2 * t) h1
      simpa [mul_assoc] using h2
  split_ifs with htriv
  · rw [hcompN_eq hρ]
    have hall : ∀ g ∈ loops, g = 1 := htriv_iff.mp htriv
    have hfilt : Finset.univ.filter (fun x : Lab q => ∀ g ∈ loops, q8Hom hρ g x = x) = Finset.univ := by
      ext x; simp only [mem_filter, mem_univ, true_and, iff_true]
      intro g hg; rw [hall g hg, map_one]; rfl
    rw [hfilt, Finset.card_univ, Fintype.card_fin]
  · rw [hcompN_eq hρ, hcompN_eq hρ_res]
    have hex_ne : ∃ g₀ ∈ loops, g₀ ≠ 1 := by
      by_contra hall; push Not at hall; exact htriv (htriv_iff.mpr hall)
    obtain ⟨g₀, hg₀, hg₀_ne⟩ := hex_ne
    -- Every `x : Lab q` fixed by all `g ∈ loops` MUST satisfy `ρ none x = x` (by `q8_eight_dvd_moved_z`)!
    have hfix_z : ∀ x : Lab q, (∀ g ∈ loops, q8Hom hρ g x = x) → ρ none x = x := by
      intro x hx
      by_contra hzx
      exact (q8_eight_dvd_moved_z hρ).2 g₀ x hg₀_ne hzx (hx g₀ hg₀)
    refine Finset.card_bij (fun x hx => eF ⟨x, hfix_z x (mem_filter.mp hx).2⟩) ?_ ?_ ?_
    · intro x hx
      rw [mem_filter]
      refine ⟨mem_univ _, fun g hg => ?_⟩
      have h1 := heF_hom g ⟨x, hfix_z x (mem_filter.mp hx).2⟩
      rw [(mem_filter.mp hx).2 g hg] at h1
      exact eF.symm.injective (Subtype.ext (by simpa only [Equiv.symm_apply_apply] using h1))
    · intro x₁ hx₁ x₂ hx₂ heq
      have hsub := eF.injective heq
      exact congrArg Subtype.val hsub
    · intro y hy
      let xsub := eF.symm y
      refine ⟨xsub.val, ?_, by simp [xsub]⟩
      rw [mem_filter]
      refine ⟨mem_univ _, fun g hg => ?_⟩
      have h1 := heF_hom g xsub
      have h2 := (mem_filter.mp hy).2 g hg
      simp only [xsub, Equiv.apply_symm_apply, h2] at h1
      exact h1.symm

/-- The exact polynomial `dpPolyQ8 u ρ_res` associated to a residual `Q₈`-action `ρ_res` on `Lab u`! -/
def dpPolyQ8 (u : ℕ) (ρ_res : GenSym q8Pres.numLong → Equiv.Perm (Lab u)) : Polynomial ℝ :=
  ∑ A ∈ (edges q8Graph).powerset,
    Polynomial.C ((-1 : ℝ) ^ A.card) *
      ∏ C ∈ comps A,
        if isQ8TrivComp A C then Polynomial.X
        else Polynomial.C (compN q8Graph (coverOfAction q8Pres ρ_res) A C : ℝ)

lemma dpCount_eq_dpPolyQ8 {q f : ℕ}
    {ρ : GenSym q8Pres.numLong → Equiv.Perm (Lab q)} (hρ : IsAction q8Pres ρ)
    {ρ_res : GenSym q8Pres.numLong → Equiv.Perm (Lab f)} (hρ_res : IsAction q8Pres ρ_res)
    (heqv : ∃ eF : {x : Lab q // ρ none x = x} ≃ Lab f,
      ∀ (s : GenSym q8Pres.numLong) (x : {x : Lab q // ρ none x = x}),
        (eF.symm (ρ_res s (eF x))).val = ρ s x.val) :
    (dpCount (coverOfAction q8Pres ρ) : ℝ) = (dpPolyQ8 f ρ_res).eval (q : ℝ) := by
  rw [dpCount_eq_sum_powerset]
  unfold dpPolyQ8
  rw [← Polynomial.coe_evalRingHom, map_sum]
  apply Finset.sum_congr rfl
  intro A hA
  rw [map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C, N_eq_prod_compN, Nat.cast_prod,
      ← Polynomial.coe_evalRingHom, map_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro C hC
  rw [compN_q8_split hρ hρ_res heqv (mem_powerset.mp hA) hC]
  split_ifs <;> simp

lemma card_fixed_add_moved {q : ℕ} (π : Equiv.Perm (Lab q)) :
    (Finset.univ.filter (fun x : Lab q => π x = x)).card + moved π = q := by
  unfold moved
  have hdisj : Disjoint (Finset.univ.filter (fun x : Lab q => π x = x))
      (Finset.univ.filter (fun x : Lab q => π x ≠ x)) := by
    rw [Finset.disjoint_left]
    intro x h1 h2; exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
  have hunion : Finset.univ.filter (fun x : Lab q => π x = x) ∪
      Finset.univ.filter (fun x : Lab q => π x ≠ x) = Finset.univ := by
    ext x; simp [em]
  have := congrArg Finset.card hunion
  rw [card_union_of_disjoint hdisj, Finset.card_univ, Fintype.card_fin] at this
  exact this

/-- Every `Q₈` action `ρ` on `Lab q` with `q - moved (ρ none) = u` restricts to a residual action
`ρ_res` on `Lab u` with `ρ_res none = 1`, satisfying `dpCount (coverOfAction q8Pres ρ) = dpPolyQ8 u ρ_res`. -/
lemma exists_residual_action_of_q8 {q u : ℕ} {ρ : GenSym q8Pres.numLong → Equiv.Perm (Lab q)}
    (hρ : IsAction q8Pres ρ) (hfu : q - moved (ρ none) = u) :
    ∃ ρ_res : GenSym q8Pres.numLong → Equiv.Perm (Lab u),
      IsAction q8Pres ρ_res ∧ ρ_res none = 1 ∧
      (dpCount (coverOfAction q8Pres ρ) : ℝ) = (dpPolyQ8 u ρ_res).eval (q : ℝ) := by
  have hFcard : Fintype.card {x : Lab q // ρ none x = x} = u := by
    rw [Fintype.card_subtype]
    have hsplit := card_fixed_add_moved (ρ none)
    omega
  let eF : {x : Lab q // ρ none x = x} ≃ Lab u :=
    Fintype.equivOfCardEq (by rw [hFcard, Fintype.card_fin])
  have hcomm_z : ∀ s : GenSym q8Pres.numLong, ρ none * ρ s = ρ s * ρ none := by
    obtain ⟨_, ha2, hb2, _⟩ := (isAction_q8Pres_iff' ρ).mp hρ
    intro s
    cases s with
    | none => rfl
    | some g =>
      refine q8Pres_fin_cases (P := fun g => ρ none * ρ (some g) = ρ (some g) * ρ none) ?_ ?_ g
      · calc ρ none * ρ (some q8Gen0) = (ρ (some q8Gen0) * ρ (some q8Gen0)) * ρ (some q8Gen0) := by rw [ha2]
          _ = ρ (some q8Gen0) * (ρ (some q8Gen0) * ρ (some q8Gen0)) := mul_assoc _ _ _
          _ = ρ (some q8Gen0) * ρ none := by rw [ha2]
      · calc ρ none * ρ (some q8Gen1) = (ρ (some q8Gen1) * ρ (some q8Gen1)) * ρ (some q8Gen1) := by rw [hb2]
          _ = ρ (some q8Gen1) * (ρ (some q8Gen1) * ρ (some q8Gen1)) := mul_assoc _ _ _
          _ = ρ (some q8Gen1) * ρ none := by rw [hb2]
  have hpres : ∀ (s : GenSym q8Pres.numLong) (x : Lab q), ρ none x = x → ρ none (ρ s x) = ρ s x := by
    intro s x hx
    have h1 := Equiv.Perm.ext_iff.mp (hcomm_z s) x
    simpa [Equiv.Perm.coe_mul, hx] using h1
  have hpres_inv : ∀ (s : GenSym q8Pres.numLong) (x : Lab q), ρ none x = x → ρ none ((ρ s).symm x) = (ρ s).symm x := by
    intro s x hx
    apply (ρ s).injective
    have h2 := Equiv.Perm.ext_iff.mp (hcomm_z s) ((ρ s).symm x)
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.apply_symm_apply] at h2
    rw [← h2, hx, Equiv.apply_symm_apply]
  let subPerm : GenSym q8Pres.numLong → Equiv.Perm {x : Lab q // ρ none x = x} := fun s =>
    { toFun := fun x => ⟨ρ s x.val, hpres s x.val x.property⟩
      invFun := fun x => ⟨(ρ s).symm x.val, hpres_inv s x.val x.property⟩
      left_inv := fun x => Subtype.ext (Equiv.symm_apply_apply (ρ s) x.val)
      right_inv := fun x => Subtype.ext (Equiv.apply_symm_apply (ρ s) x.val) }
  let ρ_res : GenSym q8Pres.numLong → Equiv.Perm (Lab u) := fun s => permCongrHom eF (subPerm s)
  have hheF : ∀ (s : GenSym q8Pres.numLong) (x : {x : Lab q // ρ none x = x}),
      (eF.symm (ρ_res s (eF x))).val = ρ s x.val := by
    intro s x; simp [ρ_res, permCongrHom, subPerm, Equiv.permCongr]
  have hheF_inv : ∀ (s : GenSym q8Pres.numLong) (x : {x : Lab q // ρ none x = x}),
      (eF.symm ((ρ_res s).symm (eF x))).val = (ρ s).symm x.val := by
    intro s x
    have h1 : (ρ_res s).symm = permCongrHom eF (subPerm s).symm := by
      simp only [ρ_res, ← Equiv.Perm.inv_def, map_inv]
    rw [h1]
    simp [permCongrHom, subPerm, Equiv.permCongr]
  have heval_res : ∀ w : List (Lit q8Pres.numLong), ∀ x : {x : Lab q // ρ none x = x},
      (eF.symm (evalWord ρ_res w (eF x))).val = evalWord ρ w x.val := by
    intro w
    induction w with
    | nil => intro x; simp [evalWord]
    | cons l ws ih =>
      intro x
      simp only [evalWord, Equiv.Perm.coe_mul, Function.comp_apply]
      have hl : (eF.symm (evalLit ρ_res l (eF x))).val = evalLit ρ l x.val := by
        rcases l with ⟨s, b⟩
        cases b with
        | true => exact hheF s x
        | false => exact hheF_inv s x
      have h2 := ih (eF.symm (evalLit ρ_res l (eF x)))
      simp only [Equiv.apply_symm_apply, hl] at h2
      exact h2
  have hact_res : IsAction q8Pres ρ_res := by
    intro r
    apply Equiv.Perm.ext
    intro y
    apply eF.symm.injective
    apply Subtype.ext
    have h1 := heval_res (q8Pres.rels r) (eF.symm y)
    simp only [Equiv.apply_symm_apply, hρ r, Equiv.Perm.coe_one, id_eq] at h1 ⊢
    exact h1
  have hz1_res : ρ_res none = 1 := by
    apply Equiv.Perm.ext
    intro y
    apply eF.symm.injective
    apply Subtype.ext
    have h1 := hheF none (eF.symm y)
    simp only [Equiv.apply_symm_apply, Equiv.Perm.coe_one, id_eq] at h1 ⊢
    rw [h1, (eF.symm y).property]
  exact ⟨ρ_res, hact_res, hz1_res, dpCount_eq_dpPolyQ8 hρ hact_res ⟨eF, hheF⟩⟩

/-- Conversely, for ANY residual action `ρ_res` on `Lab u` with `ρ_res none = 1` and ANY `q` with
`q % 8 = u`, taking `q / 8` copies of `q8RegAction` plus `ρ_res` yields a `Q₈`-action `ρ` on `Lab q`
with `q - moved (ρ none) = u` and `(dpCount (coverOfAction q8Pres ρ) : ℝ) = (dpPolyQ8 u ρ_res).eval q`! -/
lemma exists_q8_action_of_residual {u : ℕ} {ρ_res : GenSym q8Pres.numLong → Equiv.Perm (Lab u)}
    (hρ_res : IsAction q8Pres ρ_res) (hz1 : ρ_res none = 1)
    {q : ℕ} (hqmod : q % 8 = u) :
    ∃ ρ : GenSym q8Pres.numLong → Equiv.Perm (Lab q),
      IsAction q8Pres ρ ∧ q - moved (ρ none) = u ∧
      (dpCount (coverOfAction q8Pres ρ) : ℝ) = (dpPolyQ8 u ρ_res).eval (q : ℝ) := by
  let k := q / 8
  have hdiv : k * 8 + u = q := by
    have := Nat.div_add_mod q 8
    rw [mul_comm, hqmod] at this; exact this
  let eqv : (Fin k × Lab 8) ⊕ Lab u ≃ Lab q :=
    { toFun := fun
        | Sum.inl (i, x) => ⟨i.val * 8 + x.val, by have := i.isLt; have := x.isLt; omega⟩
        | Sum.inr r => ⟨k * 8 + r.val, by have := r.isLt; omega⟩
      invFun := fun n =>
        if hlt : n.val < k * 8 then
          Sum.inl (⟨n.val / 8, by omega⟩, ⟨n.val % 8, by omega⟩)
        else
          Sum.inr ⟨n.val - k * 8, by have := n.isLt; omega⟩
      left_inv := fun s => by
        rcases s with ⟨i, x⟩ | r
        · have hi := i.isLt; have hx := x.isLt
          have hlt : i.val * 8 + x.val < k * 8 := by omega
          simp only [hlt, ↓reduceDIte, Sum.inl.injEq, Prod.mk.injEq]
          exact ⟨Fin.ext (by dsimp; omega), Fin.ext (by dsimp; omega)⟩
        · have hnot : ¬ (k * 8 + r.val < k * 8) := by omega
          simp only [hnot, ↓reduceDIte, Sum.inr.injEq]
          exact Fin.ext (by dsimp; omega)
      right_inv := fun n => by
        apply Fin.ext
        by_cases hlt : n.val < k * 8 <;> simp only [hlt, ↓reduceDIte] <;> omega }
  let sumP : GenSym q8Pres.numLong → Equiv.Perm ((Fin k × Lab 8) ⊕ Lab u) := fun s =>
    { toFun := fun
        | Sum.inl (i, x) => Sum.inl (i, q8RegAction s x)
        | Sum.inr r => Sum.inr (ρ_res s r)
      invFun := fun
        | Sum.inl (i, x) => Sum.inl (i, (q8RegAction s).symm x)
        | Sum.inr r => Sum.inr ((ρ_res s).symm r)
      left_inv := fun s' => by rcases s' with ⟨i, x⟩ | r <;> simp
      right_inv := fun s' => by rcases s' with ⟨i, x⟩ | r <;> simp }
  let ρ : GenSym q8Pres.numLong → Equiv.Perm (Lab q) := fun s => permCongrHom eqv (sumP s)
  have heval_sum : ∀ w : List (Lit q8Pres.numLong), ∀ s' : (Fin k × Lab 8) ⊕ Lab u,
      eqv.symm (evalWord ρ w (eqv s')) =
        match s' with
        | Sum.inl (i, x) => Sum.inl (i, evalWord q8RegAction w x)
        | Sum.inr r => Sum.inr (evalWord ρ_res w r) := by
    intro w
    induction w with
    | nil => intro s'; rcases s' with ⟨i, x⟩ | r <;> simp [evalWord]
    | cons l ws ih =>
      intro s'
      simp only [evalWord, Equiv.Perm.coe_mul, Function.comp_apply]
      have hl : eqv.symm (evalLit ρ l (eqv s')) =
          match s' with
          | Sum.inl (i, x) => Sum.inl (i, evalLit q8RegAction l x)
          | Sum.inr r => Sum.inr (evalLit ρ_res l r) := by
        rcases l with ⟨sym, b⟩
        cases b with
        | true =>
          rcases s' with ⟨i, x⟩ | r <;> simp [evalLit, ρ, permCongrHom, sumP, Equiv.permCongr]
        | false =>
          have hinv : (ρ sym).symm = permCongrHom eqv (sumP sym).symm := by
            simp only [ρ, ← Equiv.Perm.inv_def, map_inv]
          rcases s' with ⟨i, x⟩ | r <;>
            simp [evalLit, hinv, permCongrHom, sumP, Equiv.permCongr]
      have h2 := ih (eqv.symm (evalLit ρ l (eqv s')))
      simp only [Equiv.apply_symm_apply] at h2
      rw [h2, hl]
      rcases s' with ⟨i, x⟩ | r <;> rfl
  have hact : IsAction q8Pres ρ := by
    intro r
    apply Equiv.Perm.ext
    intro n
    apply eqv.symm.injective
    have h1 := heval_sum (q8Pres.rels r) (eqv.symm n)
    simp only [Equiv.apply_symm_apply, q8RegAction_isAction r, hρ_res r, Equiv.Perm.coe_one, id_eq] at h1 ⊢
    rw [h1]
    rcases eqv.symm n with ⟨i, x⟩ | y <;> rfl
  -- Identify `{x : Lab q // ρ none x = x} ≃ Lab u`:
  have hfix_iff : ∀ n : Lab q, ρ none n = n ↔ ∃ r : Lab u, eqv.symm n = Sum.inr r := by
    intro n
    constructor
    · intro hfix
      have h1 := congrArg eqv.symm hfix
      simp only [ρ, permCongrHom, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.permCongr_apply,
        Equiv.symm_apply_apply] at h1
      cases hs : eqv.symm n with
      | inr r => exact ⟨r, rfl⟩
      | inl p =>
        rw [hs] at h1
        exact False.elim (q8RegAction_z_nofix p.2 (Prod.mk.inj (Sum.inl.inj h1)).2)
    · rintro ⟨r, hr⟩
      apply eqv.symm.injective
      simp only [ρ, permCongrHom, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.permCongr_apply,
        Equiv.symm_apply_apply, hr, sumP, Equiv.coe_fn_mk, hz1, Equiv.Perm.coe_one, id_eq]
  let eF : {x : Lab q // ρ none x = x} ≃ Lab u :=
    { toFun := fun x => match h : eqv.symm x.val with
        | Sum.inr r => r
        | Sum.inl _ => False.elim (by
            obtain ⟨r, hr⟩ := (hfix_iff x.val).mp x.property
            rw [hr] at h; cases h)
      invFun := fun r => ⟨eqv (Sum.inr r), (hfix_iff _).mpr ⟨r, by simp⟩⟩
      left_inv := fun x => by
        apply Subtype.ext
        obtain ⟨r, hr⟩ := (hfix_iff x.val).mp x.property
        change eqv (Sum.inr (match h : eqv.symm x.val with | Sum.inr r' => r' | Sum.inl _ => _)) = x.val
        split
        · next r' hr' =>
          rw [hr] at hr'; cases hr'
          exact (eqv.apply_symm_apply x.val).symm ▸ (congrArg eqv hr).symm
        · next p hp => rw [hr] at hp; cases hp
      right_inv := fun r => by
        dsimp only
        split
        · next r' hr' => simp only [Equiv.symm_apply_apply, Sum.inr.injEq] at hr'; exact hr'.symm
        · next p hp => simp only [Equiv.symm_apply_apply, reduceCtorEq] at hp }
  have hcard_f : q - moved (ρ none) = u := by
    have h1 : (Finset.univ.filter (fun n : Lab q => ρ none n = n)).card = u := by
      have h2 := Fintype.card_congr eF
      rw [Fintype.card_subtype, Fintype.card_fin] at h2
      exact h2
    have hsplit := card_fixed_add_moved (ρ none)
    omega
  have heF_prop : ∀ (s : GenSym q8Pres.numLong) (x : {x : Lab q // ρ none x = x}),
      (eF.symm (ρ_res s (eF x))).val = ρ s x.val := by
    intro s x
    obtain ⟨r, hr⟩ := (hfix_iff x.val).mp x.property
    have hx : x.val = eqv (Sum.inr r) := by
      have := congrArg eqv hr; simpa using this
    have heFx : eF x = r := by
      change (match h : eqv.symm x.val with | Sum.inr r' => r' | Sum.inl _ => _) = r
      split
      · next r' hr' => rw [hr] at hr'; cases hr'; rfl
      · next p hp => rw [hr] at hp; cases hp
    rw [heFx]
    change eqv (Sum.inr (ρ_res s r)) = ρ s x.val
    simp only [ρ, permCongrHom, MonoidHom.coe_mk, OneHom.coe_mk,
      hx, Equiv.permCongr_apply, Equiv.symm_apply_apply, sumP, Equiv.coe_fn_mk]
  exact ⟨ρ, hact, hcard_f, dpCount_eq_dpPolyQ8 hact hρ_res ⟨eF, heF_prop⟩⟩

/-! ## Section 5: Eventual quasipolynomiality of period 8, exact least period 8, and noncommutation -/

/-- Every flat cover `σ` of `q8Graph` with `f > q % 8` is strictly suboptimal for all `q > 20 * 2^778`! -/
lemma q8_optimal_f_eq_mod8 {q : ℕ} (hq : 20 * 2 ^ (edges q8Graph).card < q)
    (σ : Cover q8Graph q) (hmin : dpCount σ = dpMin q8Graph q) :
    IsFlat q8Graph σ ∧ q - moved (actionOfCover q8Pres σ none) = q % 8 := by
  let E := (edges q8Graph).card
  let C : ℝ := (2 ^ E : ℝ)
  let B : Polynomial ℝ := basePoly q8Graph (isZTriv q8Pres)
  have hn : Fintype.card (PresV q8Pres) = 248 := card_q8Graph_vertices
  have hn4 : 4 ≤ Fintype.card (PresV q8Pres) := by omega
  have hn5 : 5 ≤ Fintype.card (PresV q8Pres) := by omega
  have hq1 : 1 ≤ q := by omega
  have hCpos : 1 ≤ C := by
    dsimp only [C]
    have : 1 ≤ 2 ^ E := Nat.one_le_pow E 2 (by omega)
    exact_mod_cast this
  let u := q % 8
  have hu8 : u < 8 := Nat.mod_lt q (by omega)
  have htriv_res : IsAction q8Pres (fun _ => (1 : Equiv.Perm (Lab u))) := by
    rw [isAction_q8Pres_iff]; simp
  obtain ⟨ρ₀, hact₀, hf₀, _⟩ := exists_q8_action_of_residual htriv_res rfl (q := q) rfl
  have hinv₀ : ρ₀ none * ρ₀ none = 1 := ((isAction_q8Pres_iff ρ₀).mp hact₀).1
  have hle₀ : (dpCount σ : ℝ) ≤ (dpCount (coverOfAction q8Pres ρ₀) : ℝ) := by
    rw [hmin]; exact_mod_cast dpMin_le (coverOfAction q8Pres ρ₀)
  have hest₀ := (abs_le.mp (flat_rank4_of_involution q8Pres hn5 hq1 hact₀ hinv₀)).2
  rw [hf₀] at hest₀
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hpow5_pos : (0 : ℝ) < (q : ℝ) ^ (Fintype.card (PresV q8Pres) - 5) := pow_pos hqpos _
  have hpow4 : (q : ℝ) ^ (Fintype.card (PresV q8Pres) - 4) =
      (q : ℝ) * (q : ℝ) ^ (Fintype.card (PresV q8Pres) - 5) := by
    conv_lhs => rw [show Fintype.card (PresV q8Pres) - 4 = (Fintype.card (PresV q8Pres) - 5) + 1 by omega, pow_succ']
  have hq20C : 20 * C < (q : ℝ) := by dsimp only [C, E]; exact_mod_cast hq
  have hu_le : (u : ℝ) ≤ 7 := by exact_mod_cast (by omega : u ≤ 7)
  have hu0 : (0 : ℝ) ≤ (u : ℝ) := Nat.cast_nonneg u
  -- Step 1: `σ` MUST be flat!
  have hflat : IsFlat q8Graph σ := by
    by_contra hnf
    have hgt : (chromCount q8Graph q : ℝ) < (dpCount σ : ℝ) := by
      exact_mod_cast uniform_nonflat_exclusion q8Graph q8Graph_isK4Free hn4
        (presGraph_chordlessSquares_card_le_one q8Pres) σ hnf (by omega)
    have hact1 : IsAction q8Pres (fun _ => (1 : Equiv.Perm (Lab q))) := by
      rw [isAction_q8Pres_iff]; simp
    have hch := (abs_le.mp (flat_rank4_of_involution q8Pres hn5 hq1 hact1 (by simp))).1
    rw [coverOfAction_one_eq_canonical, moved_one, Nat.sub_zero] at hch
    have hgap : (u : ℝ) * (q : ℝ) + C * ((u : ℝ) + 1) < (q : ℝ) * (q : ℝ) - C * ((q : ℝ) + 1) := by
      nlinarith only [hCpos, hq20C, hu_le, hu0]
    have hmul := mul_lt_mul_of_pos_right hgap hpow5_pos
    rw [hpow4] at hest₀ hch
    linarith only [hle₀, hgt, hest₀, hch, hmul]
  refine ⟨hflat, ?_⟩
  -- Step 2: By `q8_eight_dvd_moved_z`, `f = u + 8 * m`; if `m ≥ 1` then `dpCount σ > dpCount (coverOfAction ρ₀)`!
  obtain ⟨hact, _⟩ := gauge_eq_coverOfAction q8Pres σ hflat
  have hinv : actionOfCover q8Pres σ none * actionOfCover q8Pres σ none = 1 :=
    ((isAction_q8Pres_iff _).mp hact).1
  obtain ⟨⟨m', hm'⟩, _⟩ := q8_eight_dvd_moved_z hact
  let f := q - moved (actionOfCover q8Pres σ none)
  have hmov_le : moved (actionOfCover q8Pres σ none) ≤ q := moved_le _
  have hmod_f : f % 8 = u := by
    have : f + 8 * m' = q := by omega
    have hq_eq : u = q % 8 := rfl
    rw [hq_eq, ← this, Nat.add_mul_mod_self_left]
  by_contra hne
  have hf_ge : u + 8 ≤ f := by omega
  have hest := (abs_le.mp (flat_rank4_of_involution q8Pres hn5 hq1 hact hinv)).1
  rw [← dpCount_eq_coverOfAction q8Pres σ hflat] at hest
  have hfgap : (u : ℝ) + 8 ≤ (f : ℝ) := by exact_mod_cast hf_ge
  have hgap : (u : ℝ) * (q : ℝ) + C * ((u : ℝ) + 1) < (f : ℝ) * (q : ℝ) - C * ((f : ℝ) + 1) := by
    nlinarith only [hCpos, hq20C, hu_le, hu0, hfgap]
  have hmul := mul_lt_mul_of_pos_right hgap hpow5_pos
  rw [hpow4] at hest hest₀
  linarith only [hle₀, hest₀, hest, hmul]

/-- **Main Theorem 1 (`q8_eventually_quasipolynomial_8`):**
`dpMin q8Graph` (and `dpMinPartial q8Graph`) is eventually quasipolynomial of period 8! -/
theorem q8_eventually_quasipolynomial_8 :
    EventuallyQuasipolynomial (dpMin q8Graph) 8 ∧
    EventuallyQuasipolynomial (dpMinPartial q8Graph) 8 := by
  have hpart : dpMinPartial q8Graph = dpMin q8Graph := by
    funext q; exact dpMinPartial_eq_dpMin q8Graph q
  suffices h : EventuallyQuasipolynomial (dpMin q8Graph) 8 by
    exact ⟨h, hpart ▸ h⟩
  have hres_poly : ∀ u : Fin 8, ∃ (P : Polynomial ℝ) (Q_u : ℕ),
      ∀ q ≥ Q_u, q % 8 = u.val → (dpMin q8Graph q : ℝ) = P.eval (q : ℝ) := by
    intro u
    let S_u : Finset (GenSym q8Pres.numLong → Equiv.Perm (Lab u.val)) :=
      Finset.univ.filter (fun ρ => IsAction q8Pres ρ ∧ ρ none = 1)
    have htriv_mem : (fun _ => (1 : Equiv.Perm (Lab u.val))) ∈ S_u := by
      simp only [S_u, mem_filter, mem_univ, true_and, isAction_q8Pres_iff]; simp
    let Ps : List (Polynomial ℝ) := S_u.toList.map (dpPolyQ8 u.val)
    have hPs_ne : Ps ≠ [] := by
      intro hemp
      have h1 : S_u.toList = [] := List.map_eq_nil_iff.mp hemp
      have h2 : (fun _ => (1 : Equiv.Perm (Lab u.val))) ∈ S_u.toList := Finset.mem_toList.mpr htriv_mem
      rw [h1] at h2; simp at h2
    obtain ⟨P, hP_mem, Q₁, hQ₁⟩ := eventually_min_poly_list Ps hPs_ne
    obtain ⟨ρ_best, hρ_best_list, rfl⟩ := List.mem_map.mp hP_mem
    obtain ⟨hact_best, hz1_best⟩ := (mem_filter.mp (Finset.mem_toList.mp hρ_best_list)).2
    refine ⟨dpPolyQ8 u.val ρ_best, max Q₁ (20 * 2 ^ (edges q8Graph).card + 1), fun q hq hqmod => ?_⟩
    have hqQ₁ : Q₁ ≤ q := le_trans (le_max_left _ _) hq
    have hqbig : 20 * 2 ^ (edges q8Graph).card < q := by
      have := le_trans (le_max_right _ _) hq; omega
    apply le_antisymm
    · obtain ⟨ρ, _, _, hdp⟩ := exists_q8_action_of_residual hact_best hz1_best hqmod
      have hle : (dpMin q8Graph q : ℝ) ≤ (dpCount (coverOfAction q8Pres ρ) : ℝ) := by
        exact_mod_cast dpMin_le (coverOfAction q8Pres ρ)
      linarith
    · obtain ⟨σ, hσ_min⟩ := exists_minimizer q8Graph q
      obtain ⟨hflat, hf_eq⟩ := q8_optimal_f_eq_mod8 hqbig σ hσ_min
      obtain ⟨hact, _⟩ := gauge_eq_coverOfAction q8Pres σ hflat
      have hfeq : q - moved (actionOfCover q8Pres σ none) = u.val := by rw [hf_eq, hqmod]
      obtain ⟨ρ_res, hact_res, hz1_res, hdp_res⟩ := exists_residual_action_of_q8 hact hfeq
      rw [← hσ_min, dpCount_eq_coverOfAction q8Pres σ hflat, hdp_res]
      have hmem_S : ρ_res ∈ S_u := mem_filter.mpr ⟨mem_univ _, hact_res, hz1_res⟩
      have hmem_Ps : dpPolyQ8 u.val ρ_res ∈ Ps :=
        List.mem_map.mpr ⟨ρ_res, Finset.mem_toList.mpr hmem_S, rfl⟩
      exact hQ₁ q hqQ₁ _ hmem_Ps
  choose Ps Qs hPs using hres_poly
  let Q₀ := (Finset.univ : Finset (Fin 8)).sup Qs
  refine ⟨by omega, Ps, Q₀, fun q hq => ?_⟩
  let u : Fin 8 := ⟨q % 8, Nat.mod_lt q (by omega)⟩
  have hqu : Qs u ≤ q := (Finset.le_sup (f := Qs) (mem_univ u)).trans hq
  exact hPs u q hqu rfl

/-- **Main Theorem 2 (`q8_least_quasiperiod_8`):**
If `dpMin q8Graph` is eventually quasipolynomial of ANY period `d ≥ 1`, then `8 ∣ d` (and in
particular `8 ≤ d` and `¬ EventuallyPolynomial (dpMin q8Graph)`). -/
theorem q8_least_quasiperiod_8 :
    (∀ d : ℕ, EventuallyQuasipolynomial (dpMin q8Graph) d → 8 ∣ d) ∧
    ¬ EventuallyPolynomial (dpMin q8Graph) := by
  have hdvd : ∀ d : ℕ, EventuallyQuasipolynomial (dpMin q8Graph) d → 8 ∣ d := by
    intro d ⟨hd1, Ps, Q₀, hPs⟩
    by_contra hndvd
    let r := d % 8
    have hr_pos : 1 ≤ r := by omega
    have hr_lt : r < 8 := Nat.mod_lt d (by omega)
    let P₀ : Polynomial ℝ := Ps ⟨0, by omega⟩
    let B : Polynomial ℝ := basePoly q8Graph (isZTriv q8Pres)
    let E := (edges q8Graph).card
    let C : ℝ := (2 ^ E : ℝ)
    have hn : Fintype.card (PresV q8Pres) = 248 := card_q8Graph_vertices
    have hn5 : 5 ≤ Fintype.card (PresV q8Pres) := by omega
    -- Show `P₀` cannot exist by applying `not_poly_of_two_asymptotics` to `fun q => dpMin q8Graph (q * d)`?
    -- Even simpler: `P₀` itself agrees with `dpMin` on ALL `q = m * d` (`m ≥ Q₀`), giving
    -- `|P₀(q) - B(q)| ≤ C * q^243` on `q = 8*m*d` AND `P₀(q) - B(q) ≥ (1/2) * q^244` on `q = (8*m + 1)*d`!
    -- Feed `f := fun q => if q % d = 0 then dpMin q8Graph q else ...` — no, just use `P₀` directly via `not_poly_of_two_asymptotics` on `dpMin q8Graph` restricted? No, `not_poly_of_two_asymptotics` proves `¬ EventuallyPolynomial f` for ANY `f`!
    -- Define `f : ℕ → ℕ := fun q => dpMin q8Graph (q * d)`? No, `P₀(q * d)` IS a polynomial in `q`!
    -- Even cleaner: define `g : ℕ → ℕ` such that `g q = dpMin q8Graph q` on `d ∣ q` and `...`?
    -- Wait: why not just use `not_poly_of_two_asymptotics` on `f q := dpMin q8Graph (q * d)` with
    -- `B' := B.comp (Polynomial.C (d : ℝ) * Polynomial.X)`?
    -- EVEN SIMPLER: prove `P₀` fails directly in 15 lines using `not_poly_of_two_asymptotics` on `f := fun q => if q % d = 0 then dpMin q8Graph q else Nat.floor (max 0 (P₀.eval q))`? No, `P₀` might not be integer-valued off `d ∣ q`!
    -- Just apply `not_poly_of_two_asymptotics` to `f : ℕ → ℕ := fun m => dpMin q8Graph (m * d)`!
    -- Wait: `(m * d : ℝ)^k = d^k * m^k`! Let `B_d := B.comp (Polynomial.C (d : ℝ) * Polynomial.X)`!
    let B_d : Polynomial ℝ := B.comp (Polynomial.C (d : ℝ) * Polynomial.X)
    let P_d : Polynomial ℝ := P₀.comp (Polynomial.C (d : ℝ) * Polynomial.X)
    have hpoly_d : EventuallyPolynomial (fun m => dpMin q8Graph (m * d)) := by
      refine ⟨P_d, Q₀, fun m hm => ?_⟩
      have hmd : Q₀ ≤ m * d := by
        calc Q₀ ≤ m := hm
          _ = m * 1 := (mul_one m).symm
          _ ≤ m * d := Nat.mul_le_mul_left m (by omega)
      have hmod : (m * d) % d = 0 := Nat.mul_mod_left m d
      have h1 := hPs (m * d) hmd
      simp only [hmod] at h1
      rw [h1]
      simp [P_d, P₀, Polynomial.eval_comp, mul_comm]
    have hnot_d : ¬ EventuallyPolynomial (fun m => dpMin q8Graph (m * d)) := by
      have hd_pos_real : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
      refine not_poly_of_two_asymptotics
        (f := fun m => dpMin q8Graph (m * d)) (B := B_d) (k := 243)
        (C := C * (d : ℝ) ^ 243) (c := (1 : ℝ) / 2 * (d : ℝ) ^ 244)
        (by positivity) ?_ ?_
      · -- `m = 8 * t` (`q = 8 * t * d ≡ 0 mod 8`): `|dpMin q - B(q)| ≤ C * q^243`!
        intro M
        let t := max M (20 * 2 ^ E + 10)
        let m := 8 * t
        let q := m * d
        have hmM : M ≤ m := by have : M ≤ t := le_max_left _ _; omega
        have hqbig : 20 * 2 ^ E < q := by
          have h1 : 20 * 2 ^ E + 10 ≤ t := le_max_right _ _
          have h2 : t ≤ m := by omega
          have h3 : m ≤ m * d := Nat.le_mul_of_pos_right m (by omega)
          omega
        have hq1 : 1 ≤ q := by omega
        have hqmod0 : q % 8 = 0 := by
          change (8 * t * d) % 8 = 0
          rw [mul_assoc]; exact Nat.mul_mod_right 8 (t * d)
        refine ⟨m, hmM, ?_⟩
        obtain ⟨σ, hσ_min⟩ := exists_minimizer q8Graph q
        obtain ⟨hflat, hf_eq⟩ := q8_optimal_f_eq_mod8 hqbig σ hσ_min
        obtain ⟨hact, _⟩ := gauge_eq_coverOfAction q8Pres σ hflat
        have hinv := ((isAction_q8Pres_iff _).mp hact).1
        have hest := flat_rank4_of_involution q8Pres hn5 hq1 hact hinv
        rw [← dpCount_eq_coverOfAction q8Pres σ hflat, hσ_min, hf_eq, hqmod0, hn] at hest
        have hBeval : B_d.eval (m : ℝ) = B.eval (q : ℝ) := by
          simp [B_d, q, Polynomial.eval_comp, mul_comm]
        rw [hBeval]
        have hqcast : (q : ℝ) = (m : ℝ) * (d : ℝ) := by simp [q]
        have hpow : (q : ℝ) ^ 243 = (d : ℝ) ^ 243 * (m : ℝ) ^ 243 := by
          rw [hqcast, mul_pow, mul_comm]
        simpa [C, hpow, mul_assoc] using hest
      · -- `m = 8 * t + 1` (`q = (8 * t + 1) * d ≡ r mod 8`, `r ≥ 1`): `dpMin q - B(q) ≥ (1/2) * q^244`!
        intro M
        let t := max M (20 * 2 ^ E + 10)
        let m := 8 * t + 1
        let q := m * d
        have hmM : M ≤ m := by have : M ≤ t := le_max_left _ _; omega
        have hqbig : 20 * 2 ^ E < q := by
          have h1 : 20 * 2 ^ E + 10 ≤ t := le_max_right _ _
          have h2 : t ≤ m := by omega
          have h3 : m ≤ m * d := Nat.le_mul_of_pos_right m (by omega)
          omega
        have hq1 : 1 ≤ q := by omega
        have hqmodr : q % 8 = r := by
          change ((8 * t + 1) * d) % 8 = d % 8
          rw [add_mul, one_mul, mul_assoc, Nat.mul_add_mod]
        refine ⟨m, hmM, ?_⟩
        obtain ⟨σ, hσ_min⟩ := exists_minimizer q8Graph q
        obtain ⟨hflat, hf_eq⟩ := q8_optimal_f_eq_mod8 hqbig σ hσ_min
        obtain ⟨hact, _⟩ := gauge_eq_coverOfAction q8Pres σ hflat
        have hinv := ((isAction_q8Pres_iff _).mp hact).1
        have hest := (abs_le.mp (flat_rank4_of_involution q8Pres hn5 hq1 hact hinv)).1
        rw [← dpCount_eq_coverOfAction q8Pres σ hflat, hσ_min, hf_eq, hqmodr, hn] at hest
        have hBeval : B_d.eval (m : ℝ) = B.eval (q : ℝ) := by
          simp [B_d, q, Polynomial.eval_comp, mul_comm]
        rw [hBeval]
        have hqcast : (q : ℝ) = (m : ℝ) * (d : ℝ) := by simp [q]
        have hpow244 : (q : ℝ) ^ 244 = (d : ℝ) ^ 244 * (m : ℝ) ^ 244 := by
          rw [hqcast, mul_pow, mul_comm]
        have hpow_step : (q : ℝ) ^ 244 = (q : ℝ) * (q : ℝ) ^ 243 := by rw [pow_succ']
        have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
        have hpow243_pos : (0 : ℝ) < (q : ℝ) ^ 243 := by positivity
        have hq20C : 20 * C < (q : ℝ) := by dsimp only [C, E]; exact_mod_cast hqbig
        have hCpos : 1 ≤ C := by
          dsimp only [C]
          have : 1 ≤ 2 ^ E := Nat.one_le_pow E 2 (by omega)
          exact_mod_cast this
        have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_pos
        have hcoeff : (1 : ℝ) / 2 * (q : ℝ) ≤ (r : ℝ) * (q : ℝ) - C * ((r : ℝ) + 1) := by
          nlinarith only [hq20C, hCpos, hr1]
        have hmul := mul_le_mul_of_nonneg_right hcoeff hpow243_pos.le
        rw [show (243 + 1 : ℕ) = 244 from rfl, mul_assoc ((1 : ℝ) / 2), ← hpow244]
        rw [hpow_step] at hest ⊢
        change -(C * ((r : ℝ) + 1) * (q : ℝ) ^ 243) ≤
          (dpMin q8Graph (m * d) : ℝ) - (B.eval (q : ℝ) + (r : ℝ) * ((q : ℝ) * (q : ℝ) ^ 243)) at hest
        linarith only [hest, hmul]
    exact hnot_d hpoly_d
  refine ⟨hdvd, fun hpoly => ?_⟩
  obtain ⟨P, Q₀, hP⟩ := hpoly
  have h1 : EventuallyQuasipolynomial (dpMin q8Graph) 1 :=
    ⟨by omega, fun _ => P, Q₀, fun q hq => hP q hq⟩
  have h81 : 8 ∣ 1 := hdvd 1 h1
  omega

/-- **Main Theorem 3 (Removal Test — Forced Noncommutation, `q8_eventual_minimizer_noncommuting`):**
For every `q > 20 * 2^778` (in particular `q ≥ 8`), EVERY minimizing full cover `σ` of `q8Graph`
is flat and its extracted based loop permutations `a = actionOfCover q8Pres σ (some 0)` and
`b = actionOfCover q8Pres σ (some 1)` DO NOT COMMUTE (`a * b ≠ b * a`), and remain noncommuting
under any vertex gauge relabeling! -/
theorem q8_eventual_minimizer_noncommuting {q : ℕ}
    (hq : 20 * 2 ^ (edges q8Graph).card < q)
    (σ : Cover q8Graph q) (hmin : dpCount σ = dpMin q8Graph q) :
    IsFlat q8Graph σ ∧
    let a := actionOfCover q8Pres σ (some q8Gen0)
    let b := actionOfCover q8Pres σ (some q8Gen1)
    a * b ≠ b * a ∧
    ∀ g : Equiv.Perm (Lab q),
      (g * a * g⁻¹) * (g * b * g⁻¹) ≠ (g * b * g⁻¹) * (g * a * g⁻¹) := by
  obtain ⟨hflat, hf_eq⟩ := q8_optimal_f_eq_mod8 hq σ hmin
  obtain ⟨hact, _⟩ := gauge_eq_coverOfAction q8Pres σ hflat
  have hcomm := ((isAction_q8Pres_iff' _).mp hact).2.2.2
  have hq8 : 8 ≤ q := by
    have : 1 ≤ 2 ^ (edges q8Graph).card := Nat.one_le_pow _ 2 (by omega)
    omega
  have hzne : actionOfCover q8Pres σ none ≠ 1 := by
    intro hz1
    rw [hz1, moved_one, Nat.sub_zero] at hf_eq
    have : q % 8 < 8 := Nat.mod_lt q (by omega)
    omega
  have hne : actionOfCover q8Pres σ (some q8Gen0) *
      actionOfCover q8Pres σ (some q8Gen1) ≠
      actionOfCover q8Pres σ (some q8Gen1) *
      actionOfCover q8Pres σ (some q8Gen0) := by
    intro heq
    apply hzne
    rw [hcomm]
    simp only [mul_assoc]
    rw [← heq]
    simp only [← mul_assoc, inv_mul_cancel, mul_one]
  refine ⟨hflat, hne, fun g hconj => hne ?_⟩
  have h1 : g * (actionOfCover q8Pres σ (some q8Gen0) *
      actionOfCover q8Pres σ (some q8Gen1)) * g⁻¹ =
      g * (actionOfCover q8Pres σ (some q8Gen1) *
      actionOfCover q8Pres σ (some q8Gen0)) * g⁻¹ := by
    simpa only [mul_assoc, inv_mul_cancel_left] using hconj
  exact mul_left_cancel (mul_right_cancel h1)

end
end DPUndecidability
