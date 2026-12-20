module

public import gromov.curved.syzygy.criterion
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

@[expose] public section

/-! # Flattening-Surviving Universal Adjoint Syzygies & Cubic Obstruction

This module investigates the universal adjoint syzygy criterion
`Syzygy.SymbolAt (Dilation.zeroPrime n q)` from `syzygy/criterion.lean`:

1. **Exact simplex expansion (`simplexMatrix`)**: derives the exact Leibniz formula for
   `Syzygy.jetRow (r, α)` (`deg α ≤ D`) over the full curved ring `Pol n q` in the
   finite basis `SimplexCol n D = (SymSlot n × SimplexMI n D) ⊕ (Fin n × TopMI n D)`.
2. **General Cramer Rank-Preservation Theorem (`symbolAt_zeroPrime_of_minor`)**:
   any square minor of `simplexMatrix n q D` avoiding a top-order row `r₀` (`deg r₀.2 = D`)
   whose flat specialization (`Dilation.project`, `γ ↦ 0`) has nonzero determinant yields
   `Syzygy.SymbolAt (Dilation.zeroPrime n q)`, hence `Dilation.Lift n q` and
   `¬Coisotropic.Persistent n q`.
3. **Symbolic universal flat-surviving syzygy for all `n ≥ 1`, `q ≥ slots n + n`**
   (`symbolAt_zeroPrime_of_ge_slots_add_n`): an explicit `D = 1` triangular flat witness
   proving `Syzygy.SymbolAt (Dilation.zeroPrime n q)` symbolically in every dimension
   `q ≥ slots n + n` (strictly below the free-map threshold `slots n + 2n`).
4. **First non-free (`q = slots n + 1`) surviving syzygy at `2 → 4` (`D = 3`)**
   (`symbolAt_zeroPrime_two_four`): kernel-verified (`decide` on `ℤ`, zero `native_decide`)
   full-rank `38 × 38` minor from a sparse 8-entry integer jet with `V * M_sub = 2 • I_38`.
5. **Explicit cubic flat-adjoint injectivity (`cubic_flat_adjoint_injective`)**:
   proves `ker(K_m) = 0` for all `n ≥ 1` and `m : ℕ` on the homogeneous cubic family
   `C^{(a,b)}(x) = x_0 x_a x_b`, showing why mixed-degree jets are strictly required for
   flat-surviving syzygies at `q = slots n + 1`.
-/

set_option autoImplicit false
noncomputable section

open Gromov.Jets Gromov.Jets.RealChart Gromov.Curved.Descent Gromov.Curved.Stack
  Gromov.Curved.Conormal Gromov.Curved.Conormal.Ambient
  Gromov.Curved.Conormal.Ambient.Graded Gromov.Curved.Conormal.Syzygy MvPolynomial

namespace Gromov.CurvedNonlinear.SyzygyFlat

/-! ### 1. Multi-index simplex, multinomial coefficients, and commuting derivatives -/

section Simplex

variable {n q : ℕ}

/-- Coordinate box `[0, D]^n` containing all multi-indices of degree `≤ D`. -/
def miBox (n D : ℕ) : Finset (MI n) :=
  Fintype.piFinset fun _ : Fin n => Finset.range (D + 1)

/-- All multi-indices `α : MI n` with `deg α ≤ D`. -/
def simplexMIFinset (n D : ℕ) : Finset (MI n) :=
  (miBox n D).filter fun α => deg α ≤ D

/-- All multi-indices `α : MI n` with `deg α = D`. -/
def topMIFinset (n D : ℕ) : Finset (MI n) :=
  (miBox n D).filter fun α => deg α = D

lemma mem_miBox_of_deg_le {D : ℕ} {α : MI n} (h : deg α ≤ D) : α ∈ miBox n D := by
  simp only [miBox, Fintype.mem_piFinset, Finset.mem_range]
  intro i
  have hi : α i ≤ deg α :=
    Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

lemma mem_simplexMIFinset {D : ℕ} {α : MI n} : α ∈ simplexMIFinset n D ↔ deg α ≤ D := by
  simp only [simplexMIFinset, Finset.mem_filter, and_iff_right_iff_imp]
  exact mem_miBox_of_deg_le

lemma mem_topMIFinset {D : ℕ} {α : MI n} : α ∈ topMIFinset n D ↔ deg α = D := by
  simp only [topMIFinset, Finset.mem_filter, and_iff_right_iff_imp]
  intro h; exact mem_miBox_of_deg_le h.le

abbrev SimplexMI (n D : ℕ) := {α : MI n // deg α ≤ D}
abbrev TopMI (n D : ℕ) := {α : MI n // deg α = D}

instance instFintypeSimplexMI (n D : ℕ) : Fintype (SimplexMI n D) :=
  Fintype.ofEquiv (simplexMIFinset n D)
    ⟨fun x => ⟨x.1, mem_simplexMIFinset.mp x.2⟩,
     fun x => ⟨x.1, mem_simplexMIFinset.mpr x.2⟩,
     fun _ => rfl, fun _ => rfl⟩

instance instFintypeTopMI (n D : ℕ) : Fintype (TopMI n D) :=
  Fintype.ofEquiv (topMIFinset n D)
    ⟨fun x => ⟨x.1, mem_topMIFinset.mp x.2⟩,
     fun x => ⟨x.1, mem_topMIFinset.mpr x.2⟩,
     fun _ => rfl, fun _ => rfl⟩

/-- All multi-indices `γ ≤ α` (pointwise). -/
def subMIs (α : MI n) : Finset (MI n) :=
  Fintype.piFinset fun k : Fin n => Finset.range (α k + 1)

lemma mem_subMIs {α γ : MI n} : γ ∈ subMIs α ↔ γ ≤ α := by
  simp only [subMIs, Fintype.mem_piFinset, Finset.mem_range, Pi.le_def]
  exact forall_congr' fun _ => Nat.lt_succ_iff

lemma deg_sub_of_le {α γ : MI n} (h : γ ≤ α) : deg (α - γ) + deg γ = deg α := by
  simp only [deg, ← Finset.sum_add_distrib, Pi.sub_apply]
  exact Finset.sum_congr rfl fun k _ => Nat.sub_add_cancel (h k)

lemma deg_le_of_le {α β : MI n} (h : α ≤ β) : deg α ≤ deg β :=
  Finset.sum_le_sum fun k _ => h k

lemma eq_zero_of_deg_eq_zero {γ : MI n} (h : deg γ = 0) : γ = 0 := by
  funext k
  have hk : γ k ≤ deg γ :=
    Finset.single_le_sum (f := γ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
  change γ k = 0
  omega

/-- Multi-index binomial coefficient `∏ k, (α k).choose (γ k)`. -/
def multiChoose (α γ : MI n) : ℕ :=
  ∏ k : Fin n, (α k).choose (γ k)

lemma multiChoose_zero (α : MI n) : multiChoose α 0 = 1 := by
  simp [multiChoose]

lemma multiChoose_eq_zero_of_not_le {α γ : MI n} (h : ¬ γ ≤ α) : multiChoose α γ = 0 := by
  rw [Pi.le_def] at h
  push Not at h
  obtain ⟨k, hk⟩ := h
  exact Finset.prod_eq_zero (Finset.mem_univ k) (Nat.choose_eq_zero_of_lt hk)

lemma multiChoose_add_unit_zero (α : MI n) (i : Fin n) {γ : MI n} (hγ : γ i = 0) :
    multiChoose (α + unitMI i) γ = multiChoose α γ := by
  refine Finset.prod_congr rfl fun k _ => ?_
  by_cases hk : k = i
  · subst hk; simp [hγ]
  · simp [unitMI, hk]

lemma multiChoose_add_unit_pos (α : MI n) (i : Fin n) {γ : MI n} (hγ : 0 < γ i) :
    multiChoose (α + unitMI i) γ =
      multiChoose α γ + multiChoose α (γ - unitMI i) := by
  classical
  have hsplit (β δ : MI n) :
      multiChoose β δ = (β i).choose (δ i) * ∏ k ∈ Finset.univ.erase i, (β k).choose (δ k) := by
    unfold multiChoose
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hrest₁ : ∏ k ∈ Finset.univ.erase i, ((α + unitMI i) k).choose (γ k) =
      ∏ k ∈ Finset.univ.erase i, (α k).choose (γ k) := by
    refine Finset.prod_congr rfl fun k hk => ?_
    have hki : k ≠ i := (Finset.mem_erase.mp hk).1
    simp [unitMI, hki]
  have hrest₂ : ∏ k ∈ Finset.univ.erase i, (α k).choose ((γ - unitMI i) k) =
      ∏ k ∈ Finset.univ.erase i, (α k).choose (γ k) := by
    refine Finset.prod_congr rfl fun k hk => ?_
    have hki : k ≠ i := (Finset.mem_erase.mp hk).1
    simp [unitMI, hki]
  rw [hsplit (α + unitMI i) γ, hsplit α γ, hsplit α (γ - unitMI i), hrest₁, hrest₂, ← add_mul]
  congr 1
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hγ)
  have h1 : (α + unitMI i) i = α i + 1 := by simp [unitMI]
  have h2 : (γ - unitMI i) i = m := by simp [unitMI, hm]
  rw [h1, h2, hm, Nat.choose_succ_succ, add_comm]

/-- Iterated total horizontal differentiation along a word `l : List (Fin n)`. -/
def diffWord (q : ℕ) : List (Fin n) → Pol n q → Pol n q
  | [], f => f
  | i :: l, f => total q i (diffWord q l f)

lemma diffWord_add (l : List (Fin n)) (f g : Pol n q) :
    diffWord q l (f + g) = diffWord q l f + diffWord q l g := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [diffWord, ih, map_add]

lemma diffWord_zero (l : List (Fin n)) : diffWord (n := n) q l 0 = 0 := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [diffWord, ih, map_zero]

lemma diffWord_perm {l₁ l₂ : List (Fin n)} (hp : l₁.Perm l₂) (f : Pol n q) :
    diffWord q l₁ f = diffWord q l₂ f := by
  induction hp with
  | nil => rfl
  | cons i _ ih => simp only [diffWord, ih]
  | swap i j l =>
    simp only [diffWord]
    exact Ambient.commute j i (diffWord q l f)
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

lemma diffWord_eq_of_order {l₁ l₂ : List (Fin n)} (ho : order l₁ = order l₂) (f : Pol n q) :
    diffWord q l₁ f = diffWord q l₂ f :=
  diffWord_perm (List.perm_iff_count.mpr fun i => congrFun ho i) f

/-- Order-independent horizontal derivative `D^γ f` in `Pol n q`. -/
def diffMI (q : ℕ) (γ : MI n) (f : Pol n q) : Pol n q :=
  diffWord q (word_exists γ).choose f

lemma diffMI_eq_diffWord {l : List (Fin n)} {γ : MI n} (hl : order l = γ) (f : Pol n q) :
    diffMI q γ f = diffWord q l f :=
  diffWord_eq_of_order ((funext (word_exists γ).choose_spec).trans hl.symm) f

lemma diffMI_zero (f : Pol n q) : diffMI q (0 : MI n) f = f := by
  rw [diffMI_eq_diffWord (l := []) (by funext i; simp [order])]
  rfl

lemma diffMI_add_unit (γ : MI n) (i : Fin n) (f : Pol n q) :
    diffMI q (γ + unitMI i) f = total q i (diffMI q γ f) := by
  let l := (word_exists γ).choose
  have hl : order l = γ := funext (word_exists γ).choose_spec
  have hl' : order (i :: l) = γ + unitMI i := by rw [order_cons, hl]
  rw [diffMI_eq_diffWord hl', diffWord, diffMI_eq_diffWord hl]

lemma diffMI_add (γ : MI n) (f g : Pol n q) :
    diffMI q γ (f + g) = diffMI q γ f + diffMI q γ g :=
  diffWord_add _ f g

lemma project_diffWord (l : List (Fin n)) {f : Pol n q} (hf : Dilation.project f = 0) :
    Dilation.project (diffWord q l f) = 0 := by
  induction l with
  | nil => exact hf
  | cons i l ih => rw [diffWord, Dilation.project_total, ih, map_zero]

lemma project_diffMI_zero (γ : MI n) {f : Pol n q} (hf : Dilation.project f = 0) :
    Dilation.project (diffMI q γ f) = 0 :=
  project_diffWord _ hf

lemma mi_sub_zero (α : MI n) : α - 0 = α := funext fun _ => Nat.sub_zero _

lemma mi_sub_self (α : MI n) : α - α = 0 := funext fun _ => Nat.sub_self _

lemma diffMI_coord (γ : MI n) (r : Fin q) (β : MI n) :
    diffMI q γ (Ambient.coord r β) = Ambient.coord r (β + γ) := by
  have hword (l : List (Fin n)) :
      diffWord q l (Ambient.coord r β) = Ambient.coord r (β + order l) := by
    induction l with
    | nil =>
      have h0 : order ([] : List (Fin n)) = 0 := funext fun _ => rfl
      rw [h0, add_zero]; rfl
    | cons i l ih =>
      simp only [diffWord, ih, map_coord, order_cons, add_assoc]
  have hl : order (word_exists γ).choose = γ := funext (word_exists γ).choose_spec
  rw [diffMI, hword, hl]

lemma project_Γ (r : Fin q) (i j : Fin n) : Dilation.project (Γ r i j) = 0 := by
  simp [Γ, Dilation.project, Ambient.gamma]

lemma project_diffMI_H (γ : MI n) (r : Fin q) (i j : Fin n) :
    Dilation.project (diffMI q γ (H r i j)) =
      MvPolynomial.X (r, γ + unitMI i + unitMI j) := by
  rw [H, diffMI_add, map_add, project_diffMI_zero γ (project_Γ r i j), add_zero,
    diffMI_coord]
  have hadd : unitMI i + unitMI j + γ = γ + unitMI i + unitMI j := by abel
  rw [hadd]
  simp [Dilation.project, Ambient.coord]

lemma project_diffMI_U (γ : MI n) (r : Fin q) (j : Fin n) :
    Dilation.project (diffMI q γ (U r j)) =
      MvPolynomial.X (r, γ + unitMI j) := by
  rw [U, diffMI_coord, add_comm]
  simp [Dilation.project, Ambient.coord]

/-- Exact Leibniz formula for applying `Gromov.Curved.Descent.word (next q) l` to `f • cell q s β`. -/
lemma word_next_smul_cell (l : List (Fin n)) (f : Pol n q) (s : SymSlot n) (β : MI n) :
    word (next q) l (f • cell q s β) =
      ∑ γ ∈ subMIs (order l),
        ((multiChoose (order l) γ : ℝ) • diffMI q γ f) • cell q s (β + (order l - γ)) := by
  induction l with
  | nil =>
    have h0 : order ([] : List (Fin n)) = 0 := funext fun _ => rfl
    have hs0 : subMIs (0 : MI n) = {0} := by
      ext γ
      rw [mem_subMIs, Finset.mem_singleton, Pi.le_def]
      constructor
      · intro h; funext k; exact Nat.eq_zero_of_le_zero (h k)
      · rintro rfl k; exact le_rfl
    simp [word, h0, hs0, multiChoose_zero, diffMI_zero, mi_sub_zero]
  | cons i l ih =>
    let α := order l
    rw [word, ih, map_sum, order_cons]
    have hstep (γ : MI n) :
        next q i (((multiChoose α γ : ℝ) • diffMI q γ f) • cell q s (β + (α - γ))) =
          ((multiChoose α γ : ℝ) • diffMI q (γ + unitMI i) f) • cell q s (β + (α - γ)) +
          ((multiChoose α γ : ℝ) • diffMI q γ f) • cell q s (β + (α - γ) + unitMI i) := by
      rw [next_product]
      have hhc : horizontal q i ((multiChoose α γ : ℝ) • diffMI q γ f) =
          (multiChoose α γ : ℝ) • diffMI q (γ + unitMI i) f := by
        change total q i ((multiChoose α γ : ℝ) • diffMI q γ f) = _
        rw [(total q i).map_smul, diffMI_add_unit]
      have hnc : next q i (cell q s (β + (α - γ))) = cell q s (β + (α - γ) + unitMI i) := by
        simp only [cell, next_single, Universal.inc, Derivation.map_one_eq_zero,
          Finsupp.single_zero, zero_add]
      rw [hhc, hnc]
    have hsum_step : ∑ γ ∈ subMIs (order l),
        next q i (((multiChoose (order l) γ : ℝ) • diffMI q γ f) • cell q s (β + (order l - γ))) =
        (∑ γ ∈ subMIs α, ((multiChoose α γ : ℝ) • diffMI q (γ + unitMI i) f) • cell q s (β + (α - γ))) +
        (∑ γ ∈ subMIs α, ((multiChoose α γ : ℝ) • diffMI q γ f) • cell q s (β + (α - γ) + unitMI i)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun γ _ => hstep γ
    rw [hsum_step]
    have hsub : subMIs α ⊆ subMIs (α + unitMI i) := by
      intro γ hγ
      rw [mem_subMIs] at hγ ⊢
      exact hγ.trans (le_add_of_nonneg_right fun _ => Nat.zero_le _)
    have hS1 : ∑ γ ∈ subMIs α,
          ((multiChoose α γ : ℝ) • diffMI q (γ + unitMI i) f) • cell q s (β + (α - γ)) =
        ∑ δ ∈ subMIs (α + unitMI i),
          if 0 < δ i then
            ((multiChoose α (δ - unitMI i) : ℝ) • diffMI q δ f) •
              cell q s (β + ((α + unitMI i) - δ))
          else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_nbij' (fun γ => γ + unitMI i) (fun δ => δ - unitMI i) ?_ ?_ ?_ ?_ ?_
      · intro γ hγ
        rw [Finset.mem_filter, mem_subMIs]
        rw [mem_subMIs] at hγ
        exact ⟨fun k => Nat.add_le_add_right (hγ k) _, by simp [unitMI]⟩
      · intro δ hδ
        rw [Finset.mem_filter, mem_subMIs] at hδ
        rw [mem_subMIs]
        intro k
        have hle := hδ.1 k
        by_cases hk : k = i
        · subst hk; simp only [Pi.sub_apply, Pi.add_apply, unitMI, ↓reduceIte] at hle ⊢; omega
        · simp only [Pi.sub_apply, Pi.add_apply, unitMI, hk, ↓reduceIte, add_zero, tsub_zero] at hle ⊢
          exact hle
      · intro γ _
        funext k; simp only [Pi.sub_apply, Pi.add_apply, unitMI]; split <;> omega
      · intro δ hδ
        rw [Finset.mem_filter] at hδ
        have hpos : 0 < δ i := hδ.2
        funext k
        by_cases hk : k = i
        · subst hk; simp only [Pi.sub_apply, Pi.add_apply, unitMI, ↓reduceIte]; omega
        · simp only [Pi.sub_apply, Pi.add_apply, unitMI, hk, ↓reduceIte, add_zero, tsub_zero]
      · intro γ _
        have h1 : γ + unitMI i - unitMI i = γ := by
          funext k; simp only [Pi.sub_apply, Pi.add_apply, unitMI]; split <;> omega
        have h2 : α + unitMI i - (γ + unitMI i) = α - γ := by
          funext k; simp only [Pi.sub_apply, Pi.add_apply, unitMI]; split <;> omega
        rw [h1, h2]
    have hS2 : ∑ γ ∈ subMIs α,
          ((multiChoose α γ : ℝ) • diffMI q γ f) • cell q s (β + (α - γ) + unitMI i) =
        ∑ δ ∈ subMIs (α + unitMI i),
          ((multiChoose α δ : ℝ) • diffMI q δ f) • cell q s (β + ((α + unitMI i) - δ)) := by
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun γ hγ => ?_
        rw [mem_subMIs, Pi.le_def] at hγ
        have heq : β + (α - γ) + unitMI i = β + ((α + unitMI i) - γ) := by
          funext k
          have hk : γ k ≤ α k := hγ k
          simp only [Pi.add_apply, Pi.sub_apply]
          omega
        rw [heq]
      · intro δ _ hnot
        rw [mem_subMIs] at hnot
        simp [multiChoose_eq_zero_of_not_le hnot]
    rw [hS1, hS2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun δ _ => ?_
    by_cases hpos : 0 < δ i
    · simp only [hpos, ↓reduceIte, ← add_smul, ← Nat.cast_add]
      rw [multiChoose_add_unit_pos α i hpos, add_comm]
    · have h0 : δ i = 0 := Nat.eq_zero_of_not_pos hpos
      simp only [hpos, ↓reduceIte, zero_add]
      rw [multiChoose_add_unit_zero α i h0]

lemma word_next_add (l : List (Fin n)) (u v : Row n q) :
    word (next q) l (u + v) = word (next q) l u + word (next q) l v := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [word, ih, map_add]

lemma word_next_sum {ι : Type*} (l : List (Fin n)) (s : Finset ι) (f : ι → Row n q) :
    word (next q) l (∑ a ∈ s, f a) = ∑ a ∈ s, word (next q) l (f a) := by
  classical
  induction s using Finset.induction with
  | empty =>
    induction l with
    | nil => rfl
    | cons i l ih => simp only [Finset.sum_empty, word] at ih ⊢; rw [ih, map_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, word_next_add, ih, Finset.sum_insert ha]

/-! ### 2. Exact simplex matrix `simplexMatrix n q D` and Cramer Rank-Preservation Theorem -/

abbrev SimplexRow (n q D : ℕ) := Fin q × SimplexMI n D
abbrev SimplexCol (n D : ℕ) := (SymSlot n × SimplexMI n D) ⊕ (Fin n × TopMI n D)

/-- Basis vectors in `Row n q` spanning `jetRow (r, α)` for all `deg α ≤ D`. -/
def simplexBasis (q D : ℕ) : SimplexCol n D → Row n q
  | .inl (s, β) => cell q s β.val
  | .inr (j, α) => ∑ i : Fin n, cell q (Sym2.mk i j) (α.val + unitMI i)

/-- Exact polynomial matrix over `Pol n q` expressing `Syzygy.jetRow (r, α)` (`deg α ≤ D`)
in the basis `simplexBasis q D`. -/
def simplexMatrix (n q D : ℕ) : SimplexRow n q D → SimplexCol n D → Pol n q
  | (r, α), .inl (s, β) =>
    ∑ i : Fin n, ∑ j : Fin n,
      if Sym2.mk i j = s then
        (if β.val ≤ α.val then
          (multiChoose α.val (α.val - β.val) : ℝ) • diffMI q (α.val - β.val) (H r i j)
         else 0) +
        (if unitMI i ≤ β.val ∧ β.val - unitMI i ≤ α.val then
          (multiChoose α.val (α.val - (β.val - unitMI i)) : ℝ) •
            diffMI q (α.val - (β.val - unitMI i)) (U r j)
         else 0)
      else 0
  | (r, α), .inr (j, α') =>
    if α.val = α'.val then U r j else 0

/-- Exact expansion of `Syzygy.jetRow (r, α)` in terms of `simplexMatrix` and `simplexBasis`. -/
theorem jetRow_eq_simplexMatrix (D : ℕ) (rα : SimplexRow n q D) :
    Syzygy.jetRow (rα.1, rα.2.val) =
      ∑ col : SimplexCol n D, simplexMatrix n q D rα col • simplexBasis q D col := by
  classical
  rcases rα with ⟨r, α⟩
  let l := (word_exists α.val).choose
  have hl : order l = α.val := funext (word_exists α.val).choose_spec
  have hrow : Ambient.row (n := n) (q := q) r =
      (∑ i : Fin n, ∑ j : Fin n, H r i j • cell q (Sym2.mk i j) 0) +
      (∑ i : Fin n, ∑ j : Fin n, U r j • cell q (Sym2.mk i j) (unitMI i)) := by
    unfold Ambient.row zeroth
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hnv : next q i (valueRow q (Sym2.mk i j)) = cell q (Sym2.mk i j) (unitMI i) := by
      simp [valueRow, cell, next_single, Universal.inc]
    rw [hnv]
  change word (next q) l (Ambient.row r) = _
  rw [hrow, word_next_add, word_next_sum, word_next_sum]
  simp_rw [word_next_sum, word_next_smul_cell, hl, zero_add]
  -- Expand RHS into `.inl` and `.inr`
  rw [Fintype.sum_sum_type]
  -- Split `.inl` into the `H` part and the `U` part
  have hL1 : (∑ i : Fin n, ∑ j : Fin n, ∑ γ ∈ subMIs α.val,
      ((multiChoose α.val γ : ℝ) • diffMI q γ (H r i j)) • cell q (Sym2.mk i j) (α.val - γ)) =
      ∑ p : SymSlot n × SimplexMI n D,
        (∑ i : Fin n, ∑ j : Fin n, if Sym2.mk i j = p.1 then
          (if p.2.val ≤ α.val then
            (multiChoose α.val (α.val - p.2.val) : ℝ) • diffMI q (α.val - p.2.val) (H r i j)
          else 0) else 0) • cell q p.1 p.2.val := by
    simp_rw [Finset.sum_smul, ite_smul, zero_smul]
    rw [Fintype.sum_prod_type]
    conv_rhs =>
      rw [Finset.sum_comm]
      arg 2; ext β
      rw [Finset.sum_comm]
      arg 2; ext i
      rw [Finset.sum_comm]
      arg 2; ext j
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    conv_rhs =>
      rw [Finset.sum_comm]
      arg 2; ext i
      rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_nbij'
      (fun γ => ⟨α.val - γ, (deg_le_of_le (fun k => Nat.sub_le _ _)).trans α.property⟩)
      (fun β => α.val - β.val) ?_ ?_ ?_ ?_ ?_
    · intro γ hγ
      rw [mem_subMIs] at hγ
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, fun k => Nat.sub_le _ _⟩
    · intro β hβ
      rw [Finset.mem_filter] at hβ
      rw [mem_subMIs]
      intro k; exact Nat.sub_le _ _
    · intro γ hγ
      rw [mem_subMIs] at hγ
      funext k; simp only [Pi.sub_apply]; exact Nat.sub_sub_self (hγ k)
    · intro β hβ
      rw [Finset.mem_filter] at hβ
      apply Subtype.ext
      funext k; simp only [Pi.sub_apply]; exact Nat.sub_sub_self (hβ.2 k)
    · intro γ hγ
      rw [mem_subMIs] at hγ
      have h1 : α.val - (α.val - γ) = γ := by
        funext k; simp only [Pi.sub_apply]; exact Nat.sub_sub_self (hγ k)
      simp only [h1]
  -- Split the `U` sum over `subMIs α.val` into degree `≤ D` and degree `D + 1`
  have hL2 : (∑ i : Fin n, ∑ j : Fin n, ∑ γ ∈ subMIs α.val,
      ((multiChoose α.val γ : ℝ) • diffMI q γ (U r j)) •
        cell q (Sym2.mk i j) (unitMI i + (α.val - γ))) =
      (∑ p : SymSlot n × SimplexMI n D,
        (∑ i : Fin n, ∑ j : Fin n, if Sym2.mk i j = p.1 then
          (if unitMI i ≤ p.2.val ∧ p.2.val - unitMI i ≤ α.val then
            (multiChoose α.val (α.val - (p.2.val - unitMI i)) : ℝ) •
              diffMI q (α.val - (p.2.val - unitMI i)) (U r j)
          else 0) else 0) • cell q p.1 p.2.val) +
      (∑ p : Fin n × TopMI n D,
        (if α.val = p.2.val then U r p.1 else 0) • simplexBasis q D (.inr p)) := by
    have hsplit_inner (i j : Fin n) :
        ∑ γ ∈ subMIs α.val, ((multiChoose α.val γ : ℝ) • diffMI q γ (U r j)) •
            cell q (Sym2.mk i j) (unitMI i + (α.val - γ)) =
          (∑ γ ∈ (subMIs α.val).filter (fun γ => deg (unitMI i + (α.val - γ)) ≤ D),
            ((multiChoose α.val γ : ℝ) • diffMI q γ (U r j)) •
              cell q (Sym2.mk i j) (unitMI i + (α.val - γ))) +
          (∑ γ ∈ (subMIs α.val).filter (fun γ => ¬ deg (unitMI i + (α.val - γ)) ≤ D),
            ((multiChoose α.val γ : ℝ) • diffMI q γ (U r j)) •
              cell q (Sym2.mk i j) (unitMI i + (α.val - γ))) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    simp_rw [hsplit_inner, Finset.sum_add_distrib]
    congr 1
    · simp_rw [Finset.sum_smul, ite_smul, zero_smul]
      rw [Fintype.sum_prod_type]
      conv_rhs =>
        rw [Finset.sum_comm]
        arg 2; ext β
        rw [Finset.sum_comm]
        arg 2; ext i
        rw [Finset.sum_comm]
        arg 2; ext j
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      conv_rhs =>
        rw [Finset.sum_comm]
        arg 2; ext i
        rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_nbij'
        (fun γ => if h : deg (unitMI i + (α.val - γ)) ≤ D then
            ⟨unitMI i + (α.val - γ), h⟩
          else α)
        (fun β => α.val - (β.val - unitMI i)) ?_ ?_ ?_ ?_ ?_
      · intro γ hγ
        rw [Finset.mem_filter, mem_subMIs] at hγ
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        simp only [hγ.2, ↓reduceDIte]
        have hsub_u : unitMI i + (α.val - γ) - unitMI i = α.val - γ := by
          funext k; simp only [Pi.sub_apply, Pi.add_apply]; omega
        rw [hsub_u]
        exact ⟨le_add_of_nonneg_right fun _ => Nat.zero_le _, fun k => Nat.sub_le _ _⟩
      · intro β hβ
        rw [Finset.mem_filter] at hβ
        rw [Finset.mem_filter, mem_subMIs]
        have h1 : α.val - (β.val - unitMI i) ≤ α.val := fun k => Nat.sub_le _ _
        have h2 : unitMI i + (α.val - (α.val - (β.val - unitMI i))) = β.val := by
          funext k
          have hu := hβ.2.1 k
          have ha := hβ.2.2 k
          simp only [Pi.add_apply, Pi.sub_apply] at hu ha ⊢
          omega
        exact ⟨h1, by rw [h2]; exact β.property⟩
      · intro γ hγ
        rw [Finset.mem_filter, mem_subMIs] at hγ
        simp only [hγ.2, ↓reduceDIte]
        funext k
        have hk : γ k ≤ α.val k := hγ.1 k
        simp only [Pi.add_apply, Pi.sub_apply]
        omega
      · intro β hβ
        rw [Finset.mem_filter] at hβ
        have h2 : unitMI i + (α.val - (α.val - (β.val - unitMI i))) = β.val := by
          funext k
          have hu := hβ.2.1 k
          have ha := hβ.2.2 k
          simp only [Pi.add_apply, Pi.sub_apply] at hu ha ⊢
          omega
        have hd : deg (unitMI i + (α.val - (α.val - (β.val - unitMI i)))) ≤ D := by
          rw [h2]; exact β.property
        simp only [hd, ↓reduceDIte]
        exact Subtype.ext h2
      · intro γ hγ
        rw [Finset.mem_filter, mem_subMIs] at hγ
        simp only [hγ.2, ↓reduceDIte]
        have h3 : α.val - (unitMI i + (α.val - γ) - unitMI i) = γ := by
          funext k
          have hk : γ k ≤ α.val k := hγ.1 k
          simp only [Pi.add_apply, Pi.sub_apply]
          omega
        rw [h3]
    · -- Top-order terms: `deg (unitMI i + (α - γ)) > D` iff `γ = 0 ∧ deg α = D`
      have htop_filter (i : Fin n) :
          (subMIs α.val).filter (fun γ => ¬ deg (unitMI i + (α.val - γ)) ≤ D) =
            if deg α.val = D then {0} else ∅ := by
        ext γ
        simp only [Finset.mem_filter, mem_subMIs]
        split_ifs with hD
        · rw [Finset.mem_singleton]
          constructor
          · rintro ⟨hle, hgt⟩
            have hd_u : deg (unitMI i) = 1 := by simp [deg, unitMI]
            have h1 := deg_sub_of_le hle
            have hadd : deg (unitMI i + (α.val - γ)) = 1 + deg (α.val - γ) := by
              rw [deg_add, hd_u]
            rw [hadd] at hgt
            exact eq_zero_of_deg_eq_zero (by omega)
          · rintro rfl
            refine ⟨fun _ => Nat.zero_le _, ?_⟩
            have hd_u : deg (unitMI i) = 1 := by simp [deg, unitMI]
            rw [mi_sub_zero, deg_add, hd_u, hD]; omega
        · simp only [Finset.notMem_empty, iff_false, not_and, not_not]
          intro hle
          have hd_u : deg (unitMI i) = 1 := by simp [deg, unitMI]
          have h1 := deg_sub_of_le hle
          have h2 := α.property
          rw [deg_add, hd_u]
          omega
      simp_rw [htop_filter]
      by_cases hD : deg α.val = D
      · simp only [hD, ↓reduceIte, Finset.sum_singleton, multiChoose_zero, Nat.cast_one,
          one_smul, diffMI_zero, mi_sub_zero]
        rw [Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        have htop_eq : (∑ α' : TopMI n D,
            (if α.val = α'.val then U r j else 0) • simplexBasis q D (.inr (j, α'))) =
            U r j • simplexBasis q D (.inr (j, ⟨α.val, hD⟩)) := by
          rw [Finset.sum_eq_single ⟨α.val, hD⟩]
          · simp
          · intro b _ hne
            have : α.val ≠ b.val := fun h => hne (Subtype.ext h.symm)
            simp [this]
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [htop_eq]
        simp only [simplexBasis, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [add_comm (unitMI i) α.val]
      · simp only [hD, ↓reduceIte, Finset.sum_empty, Finset.sum_const_zero]
        symm
        refine Finset.sum_eq_zero fun p _ => ?_
        have hne : α.val ≠ p.2.val := fun h => hD (h ▸ p.2.property)
        simp [hne]
  rw [hL1, hL2, ← add_assoc]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [simplexMatrix, simplexBasis, ← add_smul]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

/-- Flat evaluation of `simplexMatrix` at a jet `w : Universal.Index n q → ℝ`. -/
def evalFlatSimplex (n q D : ℕ) (w : Universal.Index n q → ℝ) :
    SimplexRow n q D → SimplexCol n D → ℝ
  | (r, α), .inl (s, β) =>
    ∑ i : Fin n, ∑ j : Fin n,
      if Sym2.mk i j = s then
        (if β.val ≤ α.val then
          (multiChoose α.val (α.val - β.val) : ℝ) *
            w (r, (α.val - β.val) + unitMI i + unitMI j)
         else 0) +
        (if unitMI i ≤ β.val ∧ β.val - unitMI i ≤ α.val then
          (multiChoose α.val (α.val - (β.val - unitMI i)) : ℝ) *
            w (r, (α.val - (β.val - unitMI i)) + unitMI j)
         else 0)
      else 0
  | (r, α), .inr (j, α') =>
    if α.val = α'.val then w (r, unitMI j) else 0

lemma eval_project_simplexMatrix (D : ℕ) (w : Universal.Index n q → ℝ)
    (rα : SimplexRow n q D) (col : SimplexCol n D) :
    MvPolynomial.eval w (Dilation.project (simplexMatrix n q D rα col)) =
      evalFlatSimplex n q D w rα col := by
  rcases rα with ⟨r, α⟩
  rcases col with ⟨s, β⟩ | ⟨j, α'⟩
  · simp only [simplexMatrix, evalFlatSimplex, map_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h1 h2 h3 <;>
      simp [map_add, Algebra.smul_def, project_diffMI_H, project_diffMI_U]
  · simp only [simplexMatrix, evalFlatSimplex]
    split_ifs <;> simp [Dilation.project, U, Ambient.coord]

/-- **General Cramer Rank-Preservation Theorem**:
If `simplexMatrix n q D` has a square minor on rows `sub : SimplexCol n D ↪ SimplexRow n q D`
whose flat projection (`Dilation.project`) has nonzero determinant, and there is an excluded
top-order row `r₀ ∉ range sub` with `deg r₀.2.val = D`, then Cramer's rule constructs an
exact universal adjoint syzygy whose top-order coefficient is `det B_sub ∉ Dilation.zeroPrime n q`,
establishing `Syzygy.SymbolAt (Dilation.zeroPrime n q)`. -/
theorem symbolAt_zeroPrime_of_minor {D : ℕ}
    (sub : SimplexCol n D ↪ SimplexRow n q D)
    (r₀ : SimplexRow n q D) (hr₀_deg : deg r₀.2.val = D)
    (hr₀_not : ∀ j, sub j ≠ r₀)
    (hdet : Dilation.project
      (Matrix.det (fun i j : SimplexCol n D => simplexMatrix n q D (sub i) j)) ≠ 0) :
    Syzygy.SymbolAt (Dilation.zeroPrime n q) := by
  classical
  let B : SimplexRow n q D → SimplexCol n D → Pol n q := simplexMatrix n q D
  let Bsub : Matrix (SimplexCol n D) (SimplexCol n D) (Pol n q) := fun i j => B (sub i) j
  let u : SimplexRow n q D → Pol n q := fun r =>
    if r = r₀ then Bsub.det
    else if h : ∃ j, sub j = r then
      -(∑ k : SimplexCol n D, B r₀ k * Bsub.adjugate k h.choose)
    else 0
  have hu_r0 : u r₀ = Bsub.det := by simp [u]
  have hu_sub (j : SimplexCol n D) :
      u (sub j) = -(∑ k : SimplexCol n D, B r₀ k * Bsub.adjugate k j) := by
    have hne : sub j ≠ r₀ := hr₀_not j
    have hex : ∃ j', sub j' = sub j := ⟨j, rfl⟩
    have hch : hex.choose = j := sub.injective hex.choose_spec
    simp only [u, hne, ↓reduceIte, hex, ↓reduceDIte, hch]
  -- Row-linear dependence `∑ r, u r * B r m = 0` via Cramer's identity `adjugate * Bsub = det • 1`
  have hdep (m : SimplexCol n D) : ∑ r : SimplexRow n q D, u r * B r m = 0 := by
    let S : Finset (SimplexRow n q D) := insert r₀ (Finset.univ.image sub)
    have hzero_out : ∀ r ∈ (Finset.univ : Finset (SimplexRow n q D)), r ∉ S → u r * B r m = 0 := by
      intro r _ hr
      have h1 : r ≠ r₀ := fun h => hr (h ▸ Finset.mem_insert_self _ _)
      have h2 : ¬ ∃ j, sub j = r := fun ⟨j, hj⟩ =>
        hr (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩))
      simp only [u, h1, ↓reduceIte, h2, ↓reduceDIte, zero_mul]
    rw [← Finset.sum_subset (Finset.subset_univ S) hzero_out]
    have hr0_not_img : r₀ ∉ Finset.univ.image sub := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      exact hr₀_not
    rw [Finset.sum_insert hr0_not_img, Finset.sum_image (fun _ _ _ _ h => sub.injective h),
      hu_r0]
    simp_rw [hu_sub, neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner (k : SimplexCol n D) :
        ∑ j : SimplexCol n D, B r₀ k * Bsub.adjugate k j * B (sub j) m =
          B r₀ k * (if k = m then Bsub.det else 0) := by
      have hmul := congrFun (congrFun (Matrix.adjugate_mul Bsub) k) m
      simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        mul_ite, mul_one, mul_zero] at hmul
      simp_rw [mul_assoc, ← Finset.mul_sum]
      exact congrArg (B r₀ k * ·) hmul
    simp only [hinner, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  -- Convert row dependence into `Syzygy.Relation` on `Universal.Index n q`
  let idx : SimplexRow n q D → Universal.Index n q := fun r => (r.1, r.2.val)
  have hidx_inj : Function.Injective idx := by
    intro a b h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact Prod.ext h1 (Subtype.ext h2)
  let T : Finset (Universal.Index n q) := Finset.univ.image idx
  let c : Universal.Index n q → Pol n q := Function.extend idx u 0
  have hc_idx (r : SimplexRow n q D) : c (idx r) = u r := hidx_inj.extend_apply u 0 r
  refine ⟨T, c, idx r₀, ?_, ?_, Finset.mem_image_of_mem idx (Finset.mem_univ r₀), ?_⟩
  · rw [Syzygy.Relation, Finset.sum_image hidx_inj.injOn]
    have hterm (r : SimplexRow n q D) :
        c (idx r) • Syzygy.jetRow (idx r) =
          ∑ col : SimplexCol n D, (u r * simplexMatrix n q D r col) • simplexBasis q D col := by
      rw [hc_idx r]
      change u r • Syzygy.jetRow (r.1, r.2.val) = _
      rw [jetRow_eq_simplexMatrix D r, Finset.smul_sum]
      refine Finset.sum_congr rfl fun col _ => ?_
      rw [mul_smul]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [← Finset.sum_smul, hdep m, zero_smul]
  · intro t ht
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp ht
    exact r.2.property.trans hr₀_deg.symm.le
  · rw [hc_idx, hu_r0, RingHom.mem_ker]
    exact hdet

/-- Specialization corollary: evaluating `evalFlatSimplex` at a single real jet `w` with
nonzero minor determinant suffices for `Syzygy.SymbolAt (Dilation.zeroPrime n q)`. -/
theorem symbolAt_zeroPrime_of_eval_minor {D : ℕ}
    (sub : SimplexCol n D ↪ SimplexRow n q D)
    (r₀ : SimplexRow n q D) (hr₀_deg : deg r₀.2.val = D)
    (hr₀_not : ∀ j, sub j ≠ r₀)
    (w : Universal.Index n q → ℝ)
    (hdet : Matrix.det (fun i j : SimplexCol n D => evalFlatSimplex n q D w (sub i) j) ≠ 0) :
    Syzygy.SymbolAt (Dilation.zeroPrime n q) := by
  refine symbolAt_zeroPrime_of_minor sub r₀ hr₀_deg hr₀_not ?_
  intro h0
  apply hdet
  let M : Matrix (SimplexCol n D) (SimplexCol n D) (Pol n q) :=
    fun i j => simplexMatrix n q D (sub i) j
  have hev : MvPolynomial.eval w (Dilation.project M.det) = 0 := by
    rw [h0, map_zero]
  rw [RingHom.map_det, RingHom.map_det] at hev
  have hmat : (fun i j : SimplexCol n D => evalFlatSimplex n q D w (sub i) j) =
      (MvPolynomial.eval w).mapMatrix (Dilation.project.mapMatrix M) := by
    ext i j
    change evalFlatSimplex n q D w (sub i) j =
      MvPolynomial.eval w (Dilation.project (simplexMatrix n q D (sub i) j))
    exact (eval_project_simplexMatrix D w (sub i) j).symm
  rw [hmat]
  exact hev

/-! ### 3. Symbolic universal flat-surviving syzygy for all `n ≥ 1`, `q ≥ slots n + n` -/

private lemma unitMI_inj : Function.Injective (unitMI (n := n)) := by
  intro a b h
  by_contra hne
  have := congrFun h a
  simp [unitMI, hne] at this

private lemma pair_eq_add (i j : Fin n) : unitMI i + unitMI j = pairIndex (Sym2.mk i j) := by
  unfold pairIndex
  rcases Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out (Sym2.mk i j)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, add_comm]

private lemma deg_eq_one_exists_unit {α : MI n} (hα : deg α = 1) : ∃ k : Fin n, α = unitMI k := by
  have hne : ∃ k : Fin n, α k ≠ 0 := by
    by_contra h
    push Not at h
    have : deg α = 0 := Finset.sum_eq_zero fun k _ => h k
    omega
  obtain ⟨k, hk⟩ := hne
  refine ⟨k, funext fun j => ?_⟩
  have hsum := hα
  rw [deg, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at hsum
  have hka : α k = 1 := by omega
  have hrest : ∑ l ∈ Finset.univ.erase k, α l = 0 := by omega
  by_cases hj : j = k
  · subst hj; simp [unitMI, hka]
  · have hj0 : α j = 0 :=
      (Finset.sum_eq_zero_iff.mp hrest) j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
    simp [unitMI, hj, hj0]

private def slotMult (s : SymSlot n) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, if Sym2.mk i j = s then 1 else 0

private lemma slotMult_pos (s : SymSlot n) : 0 < slotMult s := by
  have hterm : (0 : ℝ) < if Sym2.mk s.out.1 s.out.2 = s then 1 else 0 := by
    simp [Sym2.mk_fst_out_snd_out]
  have h1 : (if Sym2.mk s.out.1 s.out.2 = s then (1 : ℝ) else 0) ≤
      ∑ j : Fin n, if Sym2.mk s.out.1 j = s then (1 : ℝ) else 0 :=
    Finset.single_le_sum (f := fun j : Fin n => if Sym2.mk s.out.1 j = s then (1 : ℝ) else 0)
      (fun j _ => by split_ifs <;> norm_num) (Finset.mem_univ s.out.2)
  have h2 : (∑ j : Fin n, if Sym2.mk s.out.1 j = s then (1 : ℝ) else 0) ≤ slotMult s :=
    Finset.single_le_sum
      (f := fun i : Fin n => ∑ j : Fin n, if Sym2.mk i j = s then (1 : ℝ) else 0)
      (fun i _ => Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num)
      (Finset.mem_univ s.out.1)
  linarith

private lemma slotMult_diag (j : Fin n) : slotMult (Sym2.mk j j) = 1 := by
  unfold slotMult
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro a _ ha
    exact Finset.sum_eq_zero fun b _ => by simp [ha]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma slotMult_off {a b : Fin n} (hab : a ≠ b) : slotMult (Sym2.mk a b) = 2 := by
  classical
  unfold slotMult
  have hrow_a : ∑ j : Fin n, (if Sym2.mk a j = Sym2.mk a b then (1 : ℝ) else 0) = 1 := by
    rw [Finset.sum_eq_single b]
    · simp
    · intro j _ hj; simp [hj, hab]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hrow_b : ∑ j : Fin n, (if Sym2.mk b j = Sym2.mk a b then (1 : ℝ) else 0) = 1 := by
    rw [Finset.sum_eq_single a]
    · simp [Sym2.eq_swap]
    · intro j _ hj; simp [hj, hab.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hrow_other (i : Fin n) (hi1 : i ≠ a) (hi2 : i ≠ b) :
      ∑ j : Fin n, (if Sym2.mk i j = Sym2.mk a b then (1 : ℝ) else 0) = 0 :=
    Finset.sum_eq_zero fun j _ => by simp [hi1, hi2]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), hrow_a]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩), hrow_b]
  have hrest : ∑ i ∈ (Finset.univ.erase a).erase b,
      ∑ j : Fin n, (if Sym2.mk i j = Sym2.mk a b then (1 : ℝ) else 0) = 0 :=
    Finset.sum_eq_zero fun i hi => hrow_other i
      (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Finset.mem_erase.mp hi).1
  rw [hrest]; ring

private lemma hH_slot_aux (s : SymSlot n) (α : SimplexMI n 1) (p : SymSlot n × SimplexMI n 1)
    (i j : Fin n) (hs : Sym2.mk i j = p.1) (hle : p.2.val ≤ α.val) :
    (multiChoose α.val (α.val - p.2.val) : ℝ) *
      (if (α.val - p.2.val) + unitMI i + unitMI j = pairIndex s then (1 : ℝ) else 0) =
      if p = (s, α) then 1 else 0 := by
  have hadd : (α.val - p.2.val) + unitMI i + unitMI j = (α.val - p.2.val) + pairIndex p.1 := by
    rw [← hs, ← pair_eq_add, add_assoc]
  rw [hadd]
  by_cases heq : (α.val - p.2.val) + pairIndex p.1 = pairIndex s
  · have hd := congrArg deg heq
    rw [deg_add, pair_degree, pair_degree] at hd
    have hsub0 : α.val - p.2.val = 0 := eq_zero_of_deg_eq_zero (by omega)
    have hpa : p.2 = α := Subtype.ext (le_antisymm hle (fun k =>
      Nat.sub_eq_zero_iff_le.mp (by simpa [Pi.sub_apply] using congrFun hsub0 k)))
    have hps : p.1 = s := pair_injective (by simpa [hsub0] using heq)
    have hp_eq : p = (s, α) := Prod.ext hps hpa
    simp [hp_eq, mi_sub_self, multiChoose_zero]
  · have hp_ne : p ≠ (s, α) := by
      intro hp_eq; apply heq; subst hp_eq; simp [mi_sub_self]
    simp [heq, hp_ne]

private lemma hH_slot_sum (s : SymSlot n) (α : SimplexMI n 1) (p : SymSlot n × SimplexMI n 1) :
    (∑ i : Fin n, ∑ j : Fin n, if Sym2.mk i j = p.1 then
      (if p.2.val ≤ α.val then
        (multiChoose α.val (α.val - p.2.val) : ℝ) *
          (if (α.val - p.2.val) + unitMI i + unitMI j = pairIndex s then (1 : ℝ) else 0)
      else 0) else 0) =
    if p = (s, α) then slotMult s else 0 := by
  by_cases hp : p = (s, α)
  · subst hp
    simp only [↓reduceIte, slotMult]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hs : Sym2.mk i j = s
    · simp only [hs, ↓reduceIte, le_rfl]
      simpa using hH_slot_aux s α (s, α) i j hs le_rfl
    · simp [hs]
  · simp only [hp, ↓reduceIte]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    by_cases hs : Sym2.mk i j = p.1
    · by_cases hle : p.2.val ≤ α.val
      · simp only [hs, hle, ↓reduceIte]
        rw [hH_slot_aux s α p i j hs hle]
        simp [hp]
      · simp [hs, hle]
    · simp [hs]

private lemma hU_slot_unit (s : SymSlot n) (k : Fin n) (p : SymSlot n × SimplexMI n 1)
    (i j : Fin n) :
    let miU : Fin n → SimplexMI n 1 := fun t => ⟨unitMI t, by simp [deg, unitMI]⟩
    (if unitMI i ≤ p.2.val ∧ p.2.val - unitMI i ≤ (miU k).val then
      (multiChoose (miU k).val ((miU k).val - (p.2.val - unitMI i)) : ℝ) *
        (if ((miU k).val - (p.2.val - unitMI i)) + unitMI j = pairIndex s then (1 : ℝ) else 0)
    else 0) =
    if p.2 = miU i ∧ Sym2.mk k j = s then 1 else 0 := by
  intro miU
  have hdegU (t : Fin n) : deg (unitMI t) = 1 := by simp [deg, unitMI]
  by_cases hp2 : p.2 = miU i
  · rw [hp2]
    have hcond : unitMI i ≤ (miU i).val ∧ (miU i).val - unitMI i ≤ (miU k).val :=
      ⟨le_rfl, by simp [miU, mi_sub_self]⟩
    have hsub : (miU i).val - unitMI i = 0 := mi_sub_self _
    have hmc : multiChoose (miU k).val (miU k).val = 1 := by
      unfold multiChoose; exact Finset.prod_eq_one fun t _ => Nat.choose_self _
    simp only [hcond, hsub, mi_sub_zero, hmc, Nat.cast_one, one_mul, true_and]
    have hkj : (miU k).val + unitMI j = pairIndex (Sym2.mk k j) := pair_eq_add k j
    rw [hkj]
    by_cases hsj : Sym2.mk k j = s
    · simp [hsj]
    · have hneP : pairIndex (Sym2.mk k j) ≠ pairIndex s := fun h => hsj (pair_injective h)
      simp [hsj, hneP]
  · simp only [hp2, false_and, ↓reduceIte]
    split_ifs with hcond heq
    · exfalso
      have hd := congrArg deg heq
      rw [deg_add, hdegU, pair_degree] at hd
      have hds := deg_sub_of_le hcond.2
      have hdk : deg (miU k).val = 1 := hdegU k
      have hdz : deg (p.2.val - unitMI i) = 0 := by omega
      have hzero := eq_zero_of_deg_eq_zero hdz
      apply hp2
      apply Subtype.ext
      exact le_antisymm (fun t =>
        Nat.sub_eq_zero_iff_le.mp (by simpa [Pi.sub_apply] using congrFun hzero t)) hcond.1
    · simp
    · rfl

/-- For every `n ≥ 1` and `q ≥ slots n + n`, there exists an explicit universal adjoint
syzygy at simplex order `D = 1` whose top-order symbol survives flattening `γ ↦ 0`.
(This holds strictly below the classical free-map threshold `q ≥ slots n + 2n`.) -/
theorem symbolAt_zeroPrime_of_ge_slots_add_n (hn : 0 < n) (hq : slots n + n ≤ q) :
    Syzygy.SymbolAt (Dilation.zeroPrime n q) := by
  classical
  let eSlot : SymSlot n ≃ Fin (slots n) :=
    Fintype.equivFinOfCardEq (symSlot_card n)
  let zeroFin : Fin n := ⟨0, hn⟩
  let s₀ : SymSlot n := Sym2.mk zeroFin zeroFin
  have hdeg0 : deg (0 : MI n) ≤ 1 := by simp [deg]
  have hdegU (k : Fin n) : deg (unitMI k) = 1 := by simp [deg, unitMI]
  let mi0 : SimplexMI n 1 := ⟨0, hdeg0⟩
  let miU (k : Fin n) : SimplexMI n 1 := ⟨unitMI k, (hdegU k).le⟩
  let rowSlot (s : SymSlot n) : Fin q := ⟨(eSlot s).val, by omega⟩
  let rowLin (j : Fin n) : Fin q := ⟨slots n + j.val, by omega⟩
  have hrowSlot_inj : Function.Injective rowSlot := fun a b h =>
    eSlot.injective (Fin.ext (Fin.mk.inj h))
  have hrowLin_inj : Function.Injective rowLin := fun a b h =>
    Fin.ext (Nat.add_left_cancel (Fin.mk.inj h))
  have hrow_disj (s : SymSlot n) (j : Fin n) : rowSlot s ≠ rowLin j := by
    intro h
    have hv := congrArg Fin.val h
    have hs := (eSlot s).isLt
    change (eSlot s).val = slots n + j.val at hv
    omega
  -- Excluded top-order row `r₀ = (rowSlot s₀, unitMI 0)` and selected submatrix map `subFun`
  let r₀ : SimplexRow n q 1 := (rowSlot s₀, miU zeroFin)
  let subFun : SimplexCol n 1 → SimplexRow n q 1
    | .inl (s, β) =>
      if s = s₀ ∧ β.val = unitMI zeroFin then (rowLin zeroFin, mi0)
      else (rowSlot s, β)
    | .inr (j, α') => (rowLin j, ⟨α'.val, α'.property.le⟩)
  have hsub_inj : Function.Injective subFun := by
    rintro (⟨s₁, β₁⟩ | ⟨j₁, α₁⟩) (⟨s₂, β₂⟩ | ⟨j₂, α₂⟩) heq
    · dsimp only [subFun] at heq
      split_ifs at heq with h1 h2 h2
      · exact congrArg Sum.inl (Prod.ext (h1.1.trans h2.1.symm) (Subtype.ext (h1.2.trans h2.2.symm)))
      · exact (hrow_disj s₂ zeroFin (congrArg Prod.fst heq).symm).elim
      · exact (hrow_disj s₁ zeroFin (congrArg Prod.fst heq)).elim
      · exact congrArg Sum.inl (Prod.ext (hrowSlot_inj (congrArg Prod.fst heq))
          (congrArg (fun x : SimplexRow n q 1 => x.2) heq))
    · dsimp only [subFun] at heq
      split_ifs at heq with h1
      · have h0 : (0 : MI n) = α₂.val := congrArg (fun x => x.2.val) heq
        have hdeg := α₂.property
        rw [← h0, show deg (0 : MI n) = 0 by simp [deg]] at hdeg; omega
      · exact (hrow_disj s₁ j₂ (congrArg Prod.fst heq)).elim
    · dsimp only [subFun] at heq
      split_ifs at heq with h2
      · have h0 : α₁.val = 0 := congrArg (fun x => x.2.val) heq
        have hdeg := α₁.property
        rw [h0, show deg (0 : MI n) = 0 by simp [deg]] at hdeg; omega
      · exact (hrow_disj s₂ j₁ (congrArg Prod.fst heq).symm).elim
    · dsimp only [subFun] at heq
      exact congrArg Sum.inr (Prod.ext (hrowLin_inj (congrArg Prod.fst heq))
        (Subtype.ext (congrArg (fun x => x.2.val) heq)))
  have hr₀_not : ∀ col, subFun col ≠ r₀ := by
    rintro (⟨s, β⟩ | ⟨j, α'⟩) heq
    · dsimp only [subFun, r₀] at heq
      split_ifs at heq with h1
      · exact hrow_disj s₀ zeroFin (congrArg Prod.fst heq).symm
      · exact h1 ⟨hrowSlot_inj (congrArg Prod.fst heq), congrArg (fun x => x.2.val) heq⟩
    · exact hrow_disj s₀ j (congrArg Prod.fst heq).symm
  -- Ultra-sparse symbolic witness `w`
  let w : Universal.Index n q → ℝ := fun idx =>
    if _ : ∃ s : SymSlot n, idx.1 = rowSlot s ∧ idx.2 = pairIndex s then 1
    else if ∃ j : Fin n, idx.1 = rowLin j ∧ idx.2 = unitMI j then 1
    else 0
  have hw_slot (s : SymSlot n) (γ : MI n) :
      w (rowSlot s, γ) = if γ = pairIndex s then 1 else 0 := by
    have hnoLin : ¬ ∃ j : Fin n, rowSlot s = rowLin j ∧ γ = unitMI j := fun ⟨j, hj, _⟩ =>
      hrow_disj s j hj
    by_cases hγ : γ = pairIndex s
    · subst hγ
      have hex : ∃ s' : SymSlot n, rowSlot s = rowSlot s' ∧ pairIndex s = pairIndex s' := ⟨s, rfl, rfl⟩
      simp only [w, hex, ↓reduceDIte, ↓reduceIte]
    · have hnoSlot : ¬ ∃ s' : SymSlot n, rowSlot s = rowSlot s' ∧ γ = pairIndex s' := by
        rintro ⟨s', hs', hg'⟩; exact hγ (by rw [hrowSlot_inj hs'.symm] at hg'; exact hg')
      simp only [w, hnoSlot, ↓reduceDIte, hnoLin, hγ, ↓reduceIte]
  have hw_lin (j : Fin n) (γ : MI n) :
      w (rowLin j, γ) = if γ = unitMI j then 1 else 0 := by
    have hnoSlot : ¬ ∃ s : SymSlot n, rowLin j = rowSlot s ∧ γ = pairIndex s := fun ⟨s, hs, _⟩ =>
      hrow_disj s j hs.symm
    by_cases hγ : γ = unitMI j
    · subst hγ
      have hex : ∃ j' : Fin n, rowLin j = rowLin j' ∧ unitMI j = unitMI j' := ⟨j, rfl, rfl⟩
      simp only [w, hnoSlot, ↓reduceDIte, hex, ↓reduceIte]
    · have hnoLin : ¬ ∃ j' : Fin n, rowLin j = rowLin j' ∧ γ = unitMI j' := by
        rintro ⟨j', hj', hg'⟩; exact hγ (by rw [hrowLin_inj hj'.symm] at hg'; exact hg')
      simp only [w, hnoSlot, ↓reduceDIte, hnoLin, hγ, ↓reduceIte]
  -- Prove `Msub *ᵥ v = 0 → v = 0`, whence `Msub.det ≠ 0`
  let Msub : Matrix (SimplexCol n 1) (SimplexCol n 1) ℝ :=
    fun c₁ c₂ => evalFlatSimplex n q 1 w (subFun c₁) c₂
  have hdet : Msub.det ≠ 0 := by
    by_contra h0
    obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    -- Step 1: Rows `(rowSlot s, mi0)` force `v (.inl (s, mi0)) = 0`
    have hv_deg0 : ∀ s : SymSlot n, v (.inl (s, mi0)) = 0 := by
      intro s
      have hne : ¬ (s = s₀ ∧ mi0.val = unitMI zeroFin) := by
        rintro ⟨_, h⟩
        have hd := congrArg deg h; rw [hdegU] at hd; simp [mi0, deg] at hd
      have hrow0 := congrFun hv_ker (.inl (s, mi0))
      change ∑ col : SimplexCol n 1, evalFlatSimplex n q 1 w (subFun (.inl (s, mi0))) col * v col = 0
        at hrow0
      simp only [subFun, hne, ↓reduceIte, Fintype.sum_sum_type] at hrow0
      have htop0 : ∑ p : Fin n × TopMI n 1,
          evalFlatSimplex n q 1 w (rowSlot s, mi0) (.inr p) * v (.inr p) = 0 :=
        Finset.sum_eq_zero fun p _ => by
          have hne' : (0 : MI n) ≠ p.2.val := fun h => by
            have := p.2.property; rw [← h, show deg (0 : MI n) = 0 by simp [deg]] at this; omega
          simp [evalFlatSimplex, mi0, hne']
      rw [htop0, add_zero] at hrow0
      have hcell0 (p : SymSlot n × SimplexMI n 1) :
          evalFlatSimplex n q 1 w (rowSlot s, mi0) (.inl p) =
            if p = (s, mi0) then slotMult s else 0 := by
        simp only [evalFlatSimplex, hw_slot]
        rw [← hH_slot_sum s mi0 p]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        by_cases hs : Sym2.mk i j = p.1
        · simp only [hs, ↓reduceIte]
          have hu0 : (if unitMI i ≤ p.2.val ∧ p.2.val - unitMI i ≤ mi0.val then
              (multiChoose mi0.val (mi0.val - (p.2.val - unitMI i)) : ℝ) *
                (if (mi0.val - (p.2.val - unitMI i)) + unitMI j = pairIndex s then (1 : ℝ) else 0)
              else 0) = 0 := by
            split_ifs with hcond heq
            · exfalso
              have h0z : mi0.val - (p.2.val - unitMI i) = 0 := funext fun k => by
                change 0 - (p.2.val k - unitMI i k) = 0; omega
              have hd := congrArg deg heq
              rw [h0z, zero_add, hdegU, pair_degree] at hd; omega
            · simp
            · rfl
          rw [hu0, add_zero]
        · simp [hs]
      simp only [hcell0, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hrow0
      exact (mul_eq_zero.mp hrow0).resolve_left (ne_of_gt (slotMult_pos s))
    -- Divergence `D j = ∑ i, v (.inl (Sym2.mk i j, miU i))`
    let D (j : Fin n) : ℝ := ∑ i : Fin n, v (.inl (Sym2.mk i j, miU i))
    -- Step 2: Row `(rowSlot s, miU k)` for `(s, k) ≠ (s₀, zeroFin)`
    have hrow_slot_unit (s : SymSlot n) (k : Fin n) (hne : ¬ (s = s₀ ∧ k = zeroFin)) :
        slotMult s * v (.inl (s, miU k)) +
          ∑ j : Fin n, (if Sym2.mk k j = s then (1 : ℝ) else 0) * D j = 0 := by
      have hne' : ¬ (s = s₀ ∧ (miU k).val = unitMI zeroFin) := by
        rintro ⟨hs, hu⟩; exact hne ⟨hs, unitMI_inj hu⟩
      have hrow0 := congrFun hv_ker (.inl (s, miU k))
      change ∑ col : SimplexCol n 1,
        evalFlatSimplex n q 1 w (subFun (.inl (s, miU k))) col * v col = 0 at hrow0
      simp only [subFun, hne', ↓reduceIte, Fintype.sum_sum_type] at hrow0
      have htop0 : ∑ p : Fin n × TopMI n 1,
          evalFlatSimplex n q 1 w (rowSlot s, miU k) (.inr p) * v (.inr p) = 0 :=
        Finset.sum_eq_zero fun p _ => by
          have hneU : unitMI p.1 ≠ pairIndex s := fun h => by
            have hd := congrArg deg h; rw [hdegU, pair_degree] at hd; omega
          simp [evalFlatSimplex, hw_slot, hneU]
      rw [htop0, add_zero] at hrow0
      have hcell_split (p : SymSlot n × SimplexMI n 1) :
          evalFlatSimplex n q 1 w (rowSlot s, miU k) (.inl p) =
            (if p = (s, miU k) then slotMult s else 0) +
            ∑ i : Fin n, ∑ j : Fin n,
              if Sym2.mk i j = p.1 ∧ p.2 = miU i ∧ Sym2.mk k j = s then (1 : ℝ) else 0 := by
        simp only [evalFlatSimplex, hw_slot]
        rw [← hH_slot_sum s (miU k) p]
        simp_rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        by_cases hs : Sym2.mk i j = p.1
        · simp only [hs, true_and, ↓reduceIte]
          congr 1
          exact hU_slot_unit s k p i j
        · simp [hs]
      simp_rw [hcell_split, add_mul] at hrow0
      rw [Finset.sum_add_distrib] at hrow0
      have hpart1 : ∑ p : SymSlot n × SimplexMI n 1,
          (if p = (s, miU k) then slotMult s else 0) * v (.inl p) = slotMult s * v (.inl (s, miU k)) := by
        simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hpart2 : ∑ p : SymSlot n × SimplexMI n 1,
          (∑ i : Fin n, ∑ j : Fin n,
            if Sym2.mk i j = p.1 ∧ p.2 = miU i ∧ Sym2.mk k j = s then (1 : ℝ) else 0) * v (.inl p) =
          ∑ j : Fin n, (if Sym2.mk k j = s then (1 : ℝ) else 0) * D j := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        have hinner (i : Fin n) :
            ∑ p : SymSlot n × SimplexMI n 1, ∑ j : Fin n,
              (if Sym2.mk i j = p.1 ∧ p.2 = miU i ∧ Sym2.mk k j = s then (1 : ℝ) else 0) * v (.inl p) =
            ∑ j : Fin n, (if Sym2.mk k j = s then (1 : ℝ) else 0) * v (.inl (Sym2.mk i j, miU i)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_eq_single (Sym2.mk i j, miU i)]
          · by_cases hkj : Sym2.mk k j = s <;> simp [hkj]
          · rintro ⟨s', β'⟩ _ hneP
            have hnot : ¬ (Sym2.mk i j = s' ∧ β' = miU i ∧ Sym2.mk k j = s) := by
              rintro ⟨rfl, rfl, _⟩; exact hneP rfl
            simp [hnot]
          · intro h; exact (h (Finset.mem_univ _)).elim
        simp_rw [hinner]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.mul_sum]
      rw [hpart1, hpart2] at hrow0
      exact hrow0
    -- Step 3: Row `(rowLin zeroFin, mi0)` gives `D zeroFin = 0`
    have hD0 : D zeroFin = 0 := by
      have hrow0 := congrFun hv_ker (.inl (s₀, miU zeroFin))
      change ∑ col : SimplexCol n 1,
        evalFlatSimplex n q 1 w (subFun (.inl (s₀, miU zeroFin))) col * v col = 0 at hrow0
      simp only [subFun, miU, and_self, ↓reduceIte, Fintype.sum_sum_type] at hrow0
      have htop0 : ∑ p : Fin n × TopMI n 1,
          evalFlatSimplex n q 1 w (rowLin zeroFin, mi0) (.inr p) * v (.inr p) = 0 :=
        Finset.sum_eq_zero fun p _ => by
          have hne' : (0 : MI n) ≠ p.2.val := fun h => by
            have := p.2.property; rw [← h, show deg (0 : MI n) = 0 by simp [deg]] at this; omega
          simp [evalFlatSimplex, mi0, hne']
      rw [htop0, add_zero] at hrow0
      have hlin0 (p : SymSlot n × SimplexMI n 1) :
          evalFlatSimplex n q 1 w (rowLin zeroFin, mi0) (.inl p) =
            ∑ i : Fin n, if Sym2.mk i zeroFin = p.1 ∧ p.2.val = unitMI i then (1 : ℝ) else 0 := by
        simp only [evalFlatSimplex, hw_lin, mi0]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hH0 (j : Fin n) :
            (if p.2.val ≤ 0 then (multiChoose (0 : MI n) (0 - p.2.val) : ℝ) *
              (if (0 - p.2.val) + unitMI i + unitMI j = unitMI zeroFin then (1 : ℝ) else 0)
            else 0) = 0 := by
          split_ifs with hle heq
          · have hd := congrArg deg heq
            rw [deg_add, deg_add, hdegU, hdegU, hdegU] at hd; omega
          · simp
          · rfl
        have hU0 (j : Fin n) :
            (if unitMI i ≤ p.2.val ∧ p.2.val - unitMI i ≤ 0 then
              (multiChoose (0 : MI n) (0 - (p.2.val - unitMI i)) : ℝ) *
                (if (0 - (p.2.val - unitMI i)) + unitMI j = unitMI zeroFin then (1 : ℝ) else 0)
            else 0) =
              if p.2.val = unitMI i ∧ j = zeroFin then 1 else 0 := by
          have hcond_iff : (unitMI i ≤ p.2.val ∧ p.2.val - unitMI i ≤ 0) ↔ p.2.val = unitMI i := by
            constructor
            · rintro ⟨h1, h2⟩; funext t
              have a : unitMI i t ≤ p.2.val t := h1 t
              have b : p.2.val t - unitMI i t ≤ 0 := h2 t
              omega
            · rintro h; rw [h]; exact ⟨le_rfl, by simp [mi_sub_self]⟩
          by_cases hp2 : p.2.val = unitMI i
          · rw [ite_eq_left (hcond_iff.mpr hp2)]
            simp only [hp2, mi_sub_self, zero_add, multiChoose_zero, Nat.cast_one,
              one_mul, true_and]
            by_cases hj : j = zeroFin
            · subst hj; simp
            · have hneU : unitMI j ≠ unitMI zeroFin := fun h => hj (unitMI_inj h)
              simp [hj, hneU]
          · have hc : ¬ (unitMI i ≤ p.2.val ∧ p.2.val - unitMI i ≤ 0) :=
              fun h => hp2 (hcond_iff.mp h)
            simp only [hc, hp2, false_and, ↓reduceIte]
        simp_rw [hH0, zero_add, hU0]
        rw [Finset.sum_eq_single zeroFin]
        · split_ifs <;> simp_all
        · intro j _ hj; split_ifs <;> simp_all
        · intro h; exact (h (Finset.mem_univ _)).elim
      simp_rw [hlin0, Finset.sum_mul] at hrow0
      rw [Finset.sum_comm] at hrow0
      have hterm_i (i : Fin n) :
          ∑ p : SymSlot n × SimplexMI n 1,
              (if Sym2.mk i zeroFin = p.1 ∧ p.2.val = unitMI i then (1 : ℝ) else 0) * v (.inl p) =
            v (.inl (Sym2.mk i zeroFin, miU i)) := by
        rw [Finset.sum_eq_single (Sym2.mk i zeroFin, miU i)]
        · simp [miU]
        · rintro ⟨s, β⟩ _ hneP
          have hnot : ¬ (Sym2.mk i zeroFin = s ∧ β.val = unitMI i) := by
            rintro ⟨rfl, hb⟩; exact hneP (Prod.ext rfl (Subtype.ext hb))
          simp [hnot]
        · intro h; exact (h (Finset.mem_univ _)).elim
      simp_rw [hterm_i] at hrow0
      exact hrow0
    -- Step 4: `D j = 0` for all `j : Fin n`
    have hD_all (j : Fin n) : D j = 0 := by
      by_cases hj0 : j = zeroFin
      · rw [hj0]; exact hD0
      · have hterm (i : Fin n) :
            2 * v (.inl (Sym2.mk i j, miU i)) = if i = j then -2 * D j else -D j := by
          have hne : ¬ (Sym2.mk i j = s₀ ∧ i = zeroFin) := by
            rintro ⟨hs, rfl⟩
            rcases Sym2.eq_iff.mp hs with ⟨_, h2⟩ | ⟨_, h2⟩ <;> exact hj0 h2
          have heq := hrow_slot_unit (Sym2.mk i j) i hne
          have hsumD : ∑ m : Fin n, (if Sym2.mk i m = Sym2.mk i j then (1 : ℝ) else 0) * D m = D j := by
            rw [Finset.sum_eq_single j]
            · simp
            · intro m _ hm
              have hneS : Sym2.mk i m ≠ Sym2.mk i j := fun h => by
                rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, h2⟩
                · exact hm h2
                · exact hm (h2.trans h1)
              simp [hneS]
            · intro h; exact (h (Finset.mem_univ _)).elim
          rw [hsumD] at heq
          by_cases hij : i = j
          · subst hij
            rw [slotMult_diag i, one_mul] at heq
            simp only [↓reduceIte]; linarith
          · rw [slotMult_off hij] at heq
            simp only [hij, ↓reduceIte]; linarith
        have hsum2 : 2 * D j = ∑ i : Fin n, (if i = j then -2 * D j else -D j) := by
          change 2 * (∑ i : Fin n, v (.inl (Sym2.mk i j, miU i))) = _
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => hterm i
        have hsum_eval : ∑ i : Fin n, (if i = j then -2 * D j else -D j) =
            -((n : ℝ) + 1) * D j := by
          have hrew (i : Fin n) : (if i = j then -2 * D j else -D j) =
              -D j + (if i = j then -D j else 0) := by split_ifs <;> ring
          simp_rw [hrew, Finset.sum_add_distrib]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          ring
        rw [hsum_eval] at hsum2
        have hpos : (0 : ℝ) < (n : ℝ) + 3 := by positivity
        nlinarith
    -- Step 5: All `.inl (s, miU k)` vanish
    have hv_unit_ne (s : SymSlot n) (k : Fin n) (hne : ¬ (s = s₀ ∧ k = zeroFin)) :
        v (.inl (s, miU k)) = 0 := by
      have heq := hrow_slot_unit s k hne
      simp only [hD_all, mul_zero, Finset.sum_const_zero, add_zero] at heq
      exact (mul_eq_zero.mp heq).resolve_left (ne_of_gt (slotMult_pos s))
    have hv_unit_0 : v (.inl (s₀, miU zeroFin)) = 0 := by
      have h := hD0
      change ∑ i : Fin n, v (.inl (Sym2.mk i zeroFin, miU i)) = 0 at h
      rw [Finset.sum_eq_single zeroFin] at h
      · exact h
      · intro i _ hi
        exact hv_unit_ne _ _ fun ⟨_, h'⟩ => hi h'
      · intro h'; exact (h' (Finset.mem_univ _)).elim
    -- Step 6: All `.inl` and `.inr` entries vanish
    have hv_inl : ∀ p : SymSlot n × SimplexMI n 1, v (.inl p) = 0 := by
      rintro ⟨s, β⟩
      have hdeg := β.property
      have hcases : deg β.val = 0 ∨ deg β.val = 1 := by omega
      rcases hcases with hd0 | hd1
      · have hb : β = mi0 := Subtype.ext (eq_zero_of_deg_eq_zero hd0)
        rw [hb]; exact hv_deg0 s
      · obtain ⟨k, hk⟩ := deg_eq_one_exists_unit hd1
        have hb : β = miU k := Subtype.ext hk
        rw [hb]
        by_cases h : s = s₀ ∧ k = zeroFin
        · rw [h.1, h.2]; exact hv_unit_0
        · exact hv_unit_ne s k h
    have hv_inr : ∀ p : Fin n × TopMI n 1, v (.inr p) = 0 := by
      rintro ⟨j, α'⟩
      have hrow0 := congrFun hv_ker (.inr (j, α'))
      change ∑ col : SimplexCol n 1,
        evalFlatSimplex n q 1 w (subFun (.inr (j, α'))) col * v col = 0 at hrow0
      rw [Fintype.sum_sum_type] at hrow0
      have hinl0 : ∑ p : SymSlot n × SimplexMI n 1,
          evalFlatSimplex n q 1 w (subFun (.inr (j, α'))) (.inl p) * v (.inl p) = 0 :=
        Finset.sum_eq_zero fun p _ => by rw [hv_inl p, mul_zero]
      rw [hinl0, zero_add] at hrow0
      have hinr_val (p : Fin n × TopMI n 1) :
          evalFlatSimplex n q 1 w (subFun (.inr (j, α'))) (.inr p) =
            if p = (j, α') then 1 else 0 := by
        simp only [subFun, evalFlatSimplex, hw_lin]
        by_cases hp : p = (j, α')
        · subst hp; simp
        · split_ifs with ha hu
          · exact (hp (Prod.ext (unitMI_inj hu) (Subtype.ext ha.symm))).elim
          · rfl
          · rfl
      simp only [hinr_val, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte] at hrow0
      exact hrow0
    apply hv_ne
    funext col
    rcases col with p | p
    · exact hv_inl p
    · exact hv_inr p
  exact symbolAt_zeroPrime_of_eval_minor ⟨subFun, hsub_inj⟩ r₀ (hdegU zeroFin) hr₀_not w hdet

/-- Universal flat lift (`Dilation.Lift n q`) for all `n ≥ 1`, `q ≥ slots n + n`. -/
theorem flat_lift_of_ge_slots_add_n (hn : 0 < n) (hq : slots n + n ≤ q) :
    Dilation.Lift n q :=
  Syzygy.flat_lift (symbolAt_zeroPrime_of_ge_slots_add_n hn hq)

/-- Non-persistence (`¬Coisotropic.Persistent n q`) for all `n ≥ 1`, `q ≥ slots n + n`. -/
theorem no_persistent_of_ge_slots_add_n (hn : 0 < n) (hq : slots n + n ≤ q) :
    ¬ Coisotropic.Persistent n q :=
  Syzygy.no_persistent hn (by omega) (symbolAt_zeroPrime_of_ge_slots_add_n hn hq)

end Simplex

/-! ### 4. First non-free (`q = slots n + 1`) flat-surviving syzygy: `2 → 4` at `D = 3` -/

section TwoToFour

/-- Explicit ordering of the 10 multi-indices in `SimplexMI 2 3`:
`(0,0), (1,0), (0,1), (2,0), (1,1), (0,2), (3,0), (2,1), (1,2), (0,3)`. -/
def mi24List : Fin 10 → ℕ × ℕ
  | ⟨0, _⟩ => (0, 0)
  | ⟨1, _⟩ => (1, 0)
  | ⟨2, _⟩ => (0, 1)
  | ⟨3, _⟩ => (2, 0)
  | ⟨4, _⟩ => (1, 1)
  | ⟨5, _⟩ => (0, 2)
  | ⟨6, _⟩ => (3, 0)
  | ⟨7, _⟩ => (2, 1)
  | ⟨8, _⟩ => (1, 2)
  | ⟨9, _⟩ => (0, 3)

/-- The 38 selected row indices out of `40` (dropping rows `33 = (3,(2,0))` and `36 = (3,(3,0))`). -/
def pidx24 : Fin 38 → Fin 40
  | ⟨i, hi⟩ =>
    if h1 : i < 33 then ⟨i, by omega⟩
    else if h2 : i < 35 then ⟨i + 1, by omega⟩
    else ⟨i + 2, by omega⟩

/-- Sparse 8-entry integer jet witness `w : Fin 4 × (ℕ × ℕ) → ℤ` for `2 → 4`. -/
def w24Int (r : Fin 4) (a0 a1 : ℕ) : ℤ :=
  match r.val, a0, a1 with
  | 0, 0, 1 => -1
  | 1, 1, 0 => -1
  | 2, 0, 2 => 1
  | 2, 2, 1 => 1
  | 2, 3, 1 => -1
  | 3, 0, 3 => 1
  | 3, 2, 0 => 1
  | 3, 3, 0 => -1
  | _, _, _ => 0

/-- Exact integer entry of the `40 × 38` flat simplex matrix at `w24Int`. -/
def flat24Int (rowIdx : Fin 40) (colIdx : Fin 38) : ℤ :=
  let r : Fin 4 := ⟨rowIdx.val / 10, by omega⟩
  let a := mi24List ⟨rowIdx.val % 10, Nat.mod_lt _ (by decide)⟩
  if hcol : colIdx.val < 30 then
    let sl := colIdx.val / 10
    let b := mi24List ⟨colIdx.val % 10, Nat.mod_lt _ (by decide)⟩
    let term (i j : ℕ) : ℤ :=
      let s_ij := if i = 0 ∧ j = 0 then 0 else if i = 1 ∧ j = 1 then 2 else 1
      if s_ij = sl then
        let h_part : ℤ :=
          if b.1 ≤ a.1 ∧ b.2 ≤ a.2 then
            let g0 := a.1 - b.1
            let g1 := a.2 - b.2
            let mc : ℤ := (Nat.choose a.1 g0 * Nat.choose a.2 g1 : ℕ)
            mc * w24Int r (g0 + (if i = 0 then 1 else 0) + (if j = 0 then 1 else 0))
              (g1 + (if i = 1 then 1 else 0) + (if j = 1 then 1 else 0))
          else 0
        let u_part : ℤ :=
          let ui0 := if i = 0 then 1 else 0
          let ui1 := if i = 1 then 1 else 0
          if ui0 ≤ b.1 ∧ ui1 ≤ b.2 ∧ b.1 - ui0 ≤ a.1 ∧ b.2 - ui1 ≤ a.2 then
            let g0 := a.1 - (b.1 - ui0)
            let g1 := a.2 - (b.2 - ui1)
            let mc : ℤ := (Nat.choose a.1 g0 * Nat.choose a.2 g1 : ℕ)
            mc * w24Int r (g0 + (if j = 0 then 1 else 0)) (g1 + (if j = 1 then 1 else 0))
          else 0
        h_part + u_part
      else 0
    term 0 0 + term 0 1 + term 1 0 + term 1 1
  else
    let rem := colIdx.val - 30
    let j := rem / 4
    let a' := mi24List ⟨6 + rem % 4, by omega⟩
    if a = a' then w24Int r (if j = 0 then 1 else 0) (if j = 1 then 1 else 0) else 0

/-- Exact integer entry of the `38 × 38` selected submatrix `M24Sub`. -/
def M24SubInt (i j : Fin 38) : ℤ :=
  flat24Int (pidx24 i) j

/-- Sparse representation of the exact `38 × 38` integer matrix `V` satisfying `V * M24SubInt = 2 • I`. -/
def V24Row : Fin 38 → List (Fin 38 × ℤ)
  | ⟨0, _⟩ => [(30, 2)]
  | ⟨1, _⟩ => [(10, 2), (30, 2), (31, 2)]
  | ⟨2, _⟩ => [(20, -2), (32, 2)]
  | ⟨3, _⟩ => [(2, 6), (11, -2), (20, 4), (25, 2), (32, -4)]
  | ⟨4, _⟩ => [(0, 24), (5, 8), (14, -6), (20, 2), (21, 2), (22, 20), (23, 2), (29, 2), (30, -20), (32, -2), (33, -2), (34, -6), (35, -2)]
  | ⟨5, _⟩ => [(0, -2), (22, -4), (30, 4), (34, 2)]
  | ⟨6, _⟩ => [(4, 6), (12, 8), (13, -2), (20, -4), (28, 2), (32, 4)]
  | ⟨7, _⟩ => [(0, 6), (5, 8), (14, -2), (22, 12), (29, 2), (30, -12), (34, -6)]
  | ⟨8, _⟩ => [(0, -2), (1, -2), (10, -16), (15, 2), (22, -4), (24, -4), (30, -4), (31, -4), (34, 2), (36, 2)]
  | ⟨9, _⟩ => [(2, -6), (20, -12), (25, -6), (32, 12), (37, 2)]
  | ⟨10, _⟩ => [(0, 12), (5, 4), (12, -1), (14, -3), (20, 2), (21, 2), (22, 10), (23, 1), (29, 1), (30, -10), (32, -2), (33, -2), (34, -3), (35, -1)]
  | ⟨11, _⟩ => [(0, -4), (22, -2), (30, 2)]
  | ⟨12, _⟩ => [(10, -4), (30, -2), (31, -2)]
  | ⟨13, _⟩ => [(1, -4), (10, -8), (24, -2), (30, -4), (31, -2)]
  | ⟨14, _⟩ => [(2, -6), (20, -4), (25, -2), (32, 4)]
  | ⟨15, _⟩ => [(0, -24), (5, -8), (12, -2), (14, 6), (20, -2), (21, -2), (22, -20), (23, -2), (29, -2), (30, 20), (32, 2), (33, 2), (34, 6), (35, 2)]
  | ⟨16, _⟩ => [(2, -20), (3, -4), (10, 6), (11, -6), (20, -12), (25, -6), (27, -2), (32, 12)]
  | ⟨17, _⟩ => [(4, -6), (12, -8), (20, 4), (28, -2), (32, -4)]
  | ⟨18, _⟩ => [(0, -6), (5, -8), (22, -12), (29, -2), (30, 12), (34, 6)]
  | ⟨19, _⟩ => [(0, 2), (1, 2), (10, 16), (15, -4), (22, 4), (24, 4), (30, 4), (31, 4), (34, -2), (36, -2)]
  | ⟨20, _⟩ => [(20, 2)]
  | ⟨21, _⟩ => [(0, -24), (5, -8), (12, 2), (14, 6), (20, -4), (21, -2), (22, -20), (23, -2), (29, -2), (30, 20), (32, 4), (33, 4), (34, 6), (35, 2)]
  | ⟨22, _⟩ => [(0, 2), (22, 2), (30, -2)]
  | ⟨23, _⟩ => [(0, 42), (5, 8), (12, -2), (14, -6), (20, 4), (21, 4), (22, 28), (23, 4), (29, 2), (30, -28), (32, -4), (33, -4), (34, -6), (35, -2)]
  | ⟨24, _⟩ => [(1, 2), (10, 8), (24, 2), (30, 4), (31, 2)]
  | ⟨25, _⟩ => [(2, 4), (20, 4), (25, 2), (32, -4)]
  | ⟨26, _⟩ => [(0, -26), (1, 30), (10, 48), (22, -12), (24, 12), (26, 2), (30, 36), (31, 12)]
  | ⟨27, _⟩ => [(2, 20), (3, 2), (10, -6), (11, 6), (20, 12), (25, 6), (27, 2), (32, -12)]
  | ⟨28, _⟩ => [(4, 4), (12, 8), (20, -4), (28, 2), (32, 4)]
  | ⟨29, _⟩ => [(0, 6), (5, 6), (22, 12), (29, 2), (30, -12), (34, -6)]
  | ⟨30, _⟩ => [(16, -2)]
  | ⟨31, _⟩ => [(17, -2)]
  | ⟨32, _⟩ => [(18, -2)]
  | ⟨33, _⟩ => [(19, -2)]
  | ⟨34, _⟩ => [(6, -2)]
  | ⟨35, _⟩ => [(7, -2)]
  | ⟨36, _⟩ => [(8, -2)]
  | ⟨37, _⟩ => [(9, -2)]
  | ⟨_, _⟩ => []

def dotSparse (l : List (Fin 38 × ℤ)) (f : Fin 38 → ℤ) : ℤ :=
  l.foldl (fun acc p => acc + p.2 * f p.1) 0

def sparseEntry (l : List (Fin 38 × ℤ)) (k : Fin 38) : ℤ :=
  l.foldl (fun acc p => if p.1 = k then acc + p.2 else acc) 0

private lemma foldl_add_shift {α : Type*} (l : List α) (g : α → ℤ) (init : ℤ) :
    l.foldl (fun acc x => acc + g x) init = init + l.foldl (fun acc x => acc + g x) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, zero_add]
    rw [ih (init + g a), ih (g a), add_assoc]

private lemma sparseEntry_cons (p : Fin 38 × ℤ) (l : List (Fin 38 × ℤ)) (k : Fin 38) :
    sparseEntry (p :: l) k = (if p.1 = k then p.2 else 0) + sparseEntry l k := by
  unfold sparseEntry
  have hgen (init : ℤ) :
      l.foldl (fun acc q => if q.1 = k then acc + q.2 else acc) init =
        init + l.foldl (fun acc q => if q.1 = k then acc + q.2 else acc) 0 := by
    have heq : (fun acc (q : Fin 38 × ℤ) => if q.1 = k then acc + q.2 else acc) =
        fun acc q => acc + (if q.1 = k then q.2 else 0) := by
      funext acc q; split_ifs <;> simp
    rw [heq]; exact foldl_add_shift l _ init
  simp only [List.foldl_cons]
  split_ifs with h
  · rw [zero_add, hgen p.2]
  · rw [zero_add]

lemma dotSparse_eq_sum (l : List (Fin 38 × ℤ)) (f : Fin 38 → ℤ) :
    dotSparse l f = ∑ k : Fin 38, sparseEntry l k * f k := by
  induction l with
  | nil => simp [dotSparse, sparseEntry]
  | cons p t ih =>
    simp only [dotSparse, List.foldl_cons, zero_add]
    rw [foldl_add_shift]
    change p.2 * f p.1 + dotSparse t f = _
    rw [ih]
    simp only [sparseEntry_cons, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Kernel-verified exact integer inverse check `V * M24SubInt = 2 • I_38` (zero `native_decide`). -/
theorem V24_mul_M24_eq_two :
    ∀ i j : Fin 38, dotSparse (V24Row i) (fun k => M24SubInt k j) = if i = j then 2 else 0 := by
  decide

def mkMI2 (p : ℕ × ℕ) : MI 2 := ![p.1, p.2]

lemma deg_mi24List (i : Fin 10) : deg (mkMI2 (mi24List i)) ≤ 3 := by
  fin_cases i <;> decide

lemma deg_top_mi24List (i : Fin 4) : deg (mkMI2 (mi24List ⟨6 + i.val, by omega⟩)) = 3 := by
  fin_cases i <;> decide

/-- Explicit bijection `Fin 10 ≃ SimplexMI 2 3`. -/
def mi24Equiv : Fin 10 ≃ SimplexMI 2 3 where
  toFun i := ⟨mkMI2 (mi24List i), deg_mi24List i⟩
  invFun α :=
    match α.val 0, α.val 1 with
    | 0, 0 => 0
    | 1, 0 => 1
    | 0, 1 => 2
    | 2, 0 => 3
    | 1, 1 => 4
    | 0, 2 => 5
    | 3, 0 => 6
    | 2, 1 => 7
    | 1, 2 => 8
    | 0, 3 => 9
    | _, _ => 0
  left_inv i := by fin_cases i <;> rfl
  right_inv α := by
    rcases α with ⟨a, ha⟩
    have hsum : a 0 + a 1 ≤ 3 := by simpa [deg, Fin.sum_univ_two] using ha
    apply Subtype.ext
    have hcases : a 0 = 0 ∧ a 1 = 0 ∨ a 0 = 1 ∧ a 1 = 0 ∨ a 0 = 0 ∧ a 1 = 1 ∨
        a 0 = 2 ∧ a 1 = 0 ∨ a 0 = 1 ∧ a 1 = 1 ∨ a 0 = 0 ∧ a 1 = 2 ∨
        a 0 = 3 ∧ a 1 = 0 ∨ a 0 = 2 ∧ a 1 = 1 ∨ a 0 = 1 ∧ a 1 = 2 ∨ a 0 = 0 ∧ a 1 = 3 := by omega
    rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ |
        ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
      · dsimp only
        rw [h0, h1]
        funext k; fin_cases k <;> simp [mkMI2, mi24List, h0, h1]

/-- Explicit bijection `Fin 4 ≃ TopMI 2 3`. -/
def top24Equiv : Fin 4 ≃ TopMI 2 3 where
  toFun i := ⟨mkMI2 (mi24List ⟨6 + i.val, by omega⟩), deg_top_mi24List i⟩
  invFun α :=
    match α.val 0, α.val 1 with
    | 3, 0 => 0
    | 2, 1 => 1
    | 1, 2 => 2
    | 0, 3 => 3
    | _, _ => 0
  left_inv i := by fin_cases i <;> rfl
  right_inv α := by
    rcases α with ⟨a, ha⟩
    have hsum : a 0 + a 1 = 3 := by simpa [deg, Fin.sum_univ_two] using ha
    apply Subtype.ext
    have hcases : a 0 = 3 ∧ a 1 = 0 ∨ a 0 = 2 ∧ a 1 = 1 ∨
        a 0 = 1 ∧ a 1 = 2 ∨ a 0 = 0 ∧ a 1 = 3 := by omega
    rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
      · dsimp only
        rw [h0, h1]
        funext k; fin_cases k <;> simp [mkMI2, mi24List, h0, h1]

/-- Explicit bijection `Fin 3 ≃ SymSlot 2`. -/
def slot2Equiv : Fin 3 ≃ SymSlot 2 where
  toFun
    | ⟨0, _⟩ => Sym2.mk 0 0
    | ⟨1, _⟩ => Sym2.mk 0 1
    | ⟨2, _⟩ => Sym2.mk 1 1
  invFun s :=
    if s = Sym2.mk 0 0 then 0
    else if s = Sym2.mk 0 1 then 1
    else 2
  left_inv i := by fin_cases i <;> decide
  right_inv s := by
    induction s using Sym2.ind with
    | _ i j => fin_cases i <;> fin_cases j <;> decide

/-- Explicit bijection `Fin 38 ≃ SimplexCol 2 3`. -/
def col24Equiv : Fin 38 ≃ SimplexCol 2 3 where
  toFun c :=
    if h : c.val < 30 then
      .inl (slot2Equiv ⟨c.val / 10, by omega⟩, mi24Equiv ⟨c.val % 10, Nat.mod_lt _ (by decide)⟩)
    else
      .inr (⟨(c.val - 30) / 4, by omega⟩, top24Equiv ⟨(c.val - 30) % 4, Nat.mod_lt _ (by decide)⟩)
  invFun
    | .inl (s, β) => ⟨(slot2Equiv.symm s).val * 10 + (mi24Equiv.symm β).val, by
        have := (slot2Equiv.symm s).isLt; have := (mi24Equiv.symm β).isLt; omega⟩
    | .inr (j, α) => ⟨30 + j.val * 4 + (top24Equiv.symm α).val, by
        have := j.isLt; have := (top24Equiv.symm α).isLt; omega⟩
  left_inv c := by
    dsimp only
    split_ifs with h
    · simp only [Equiv.symm_apply_apply]
      apply Fin.ext; dsimp only; omega
    · simp only [Equiv.symm_apply_apply]
      apply Fin.ext; dsimp only; omega
  right_inv col := by
    rcases col with ⟨s, β⟩ | ⟨j, α⟩
    · have h1 : (slot2Equiv.symm s).val * 10 + (mi24Equiv.symm β).val < 30 := by
        have := (slot2Equiv.symm s).isLt; have := (mi24Equiv.symm β).isLt; omega
      have hdiv : ((slot2Equiv.symm s).val * 10 + (mi24Equiv.symm β).val) / 10 =
          (slot2Equiv.symm s).val := by
        have := (mi24Equiv.symm β).isLt; omega
      have hmod : ((slot2Equiv.symm s).val * 10 + (mi24Equiv.symm β).val) % 10 =
          (mi24Equiv.symm β).val := by
        have := (mi24Equiv.symm β).isLt; omega
      simp only [h1, ↓reduceDIte]
      apply congrArg Sum.inl
      exact Prod.ext (by simp [hdiv]) (by simp [hmod])
    · have h1 : ¬ (30 + j.val * 4 + (top24Equiv.symm α).val < 30) := by omega
      have hdiv : (30 + j.val * 4 + (top24Equiv.symm α).val - 30) / 4 = j.val := by
        have := (top24Equiv.symm α).isLt; omega
      have hmod : (30 + j.val * 4 + (top24Equiv.symm α).val - 30) % 4 = (top24Equiv.symm α).val := by
        have := (top24Equiv.symm α).isLt; omega
      simp only [h1, ↓reduceDIte]
      apply congrArg Sum.inr
      exact Prod.ext (Fin.ext hdiv) (by simp [hmod])

/-- Map `Fin 40 → SimplexRow 2 4 3`. -/
def row24Of (i : Fin 40) : SimplexRow 2 4 3 :=
  (⟨i.val / 10, by omega⟩, mi24Equiv ⟨i.val % 10, Nat.mod_lt _ (by decide)⟩)

lemma row24Of_inj : Function.Injective row24Of := by
  intro a b h
  have h1 : a.val / 10 = b.val / 10 := congrArg (fun x => x.1.val) h
  have h2 : a.val % 10 = b.val % 10 := congrArg Fin.val (mi24Equiv.injective (congrArg Prod.snd h))
  exact Fin.ext (by omega)

lemma pidx24_inj : Function.Injective pidx24 := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩ h
  dsimp only [pidx24] at h
  split_ifs at h <;> (have hv := congrArg Fin.val h; dsimp only at hv; apply Fin.ext; dsimp only; omega)

def w24Real : Universal.Index 2 4 → ℝ :=
  fun idx => (w24Int idx.1 (idx.2 0) (idx.2 1) : ℝ)

private lemma mkMI2_zero (p : ℕ × ℕ) : mkMI2 p 0 = p.1 := rfl
private lemma mkMI2_one (p : ℕ × ℕ) : mkMI2 p 1 = p.2 := rfl

private lemma flat24Term_eq (r : Fin 4) (sl : Fin 3) (a b : ℕ × ℕ) (i j : Fin 2) :
    ((if (if i.val = 0 ∧ j.val = 0 then 0 else if i.val = 1 ∧ j.val = 1 then 2 else 1) = sl.val then
        (if b.1 ≤ a.1 ∧ b.2 ≤ a.2 then
          ((Nat.choose a.1 (a.1 - b.1) * Nat.choose a.2 (a.2 - b.2) : ℕ) : ℤ) *
            w24Int r (a.1 - b.1 + (if i.val = 0 then 1 else 0) + (if j.val = 0 then 1 else 0))
              (a.2 - b.2 + (if i.val = 1 then 1 else 0) + (if j.val = 1 then 1 else 0))
        else 0) +
        (if (if i.val = 0 then 1 else 0) ≤ b.1 ∧ (if i.val = 1 then 1 else 0) ≤ b.2 ∧
            b.1 - (if i.val = 0 then 1 else 0) ≤ a.1 ∧ b.2 - (if i.val = 1 then 1 else 0) ≤ a.2 then
          ((Nat.choose a.1 (a.1 - (b.1 - (if i.val = 0 then 1 else 0))) *
            Nat.choose a.2 (a.2 - (b.2 - (if i.val = 1 then 1 else 0))) : ℕ) : ℤ) *
            w24Int r (a.1 - (b.1 - (if i.val = 0 then 1 else 0)) + (if j.val = 0 then 1 else 0))
              (a.2 - (b.2 - (if i.val = 1 then 1 else 0)) + (if j.val = 1 then 1 else 0))
        else 0)
      else 0 : ℤ) : ℝ) =
      if Sym2.mk i j = slot2Equiv sl then
        (if mkMI2 b ≤ mkMI2 a then
          (multiChoose (mkMI2 a) (mkMI2 a - mkMI2 b) : ℝ) *
            w24Real (r, (mkMI2 a - mkMI2 b) + unitMI i + unitMI j)
        else 0) +
        (if unitMI i ≤ mkMI2 b ∧ mkMI2 b - unitMI i ≤ mkMI2 a then
          (multiChoose (mkMI2 a) (mkMI2 a - (mkMI2 b - unitMI i)) : ℝ) *
            w24Real (r, (mkMI2 a - (mkMI2 b - unitMI i)) + unitMI j)
        else 0)
      else 0 := by
  have hsl : ((if i.val = 0 ∧ j.val = 0 then 0 else if i.val = 1 ∧ j.val = 1 then 2 else 1) =
      sl.val) ↔ Sym2.mk i j = slot2Equiv sl := by
    fin_cases sl <;> fin_cases i <;> fin_cases j <;> decide
  by_cases hs : Sym2.mk i j = slot2Equiv sl
  · rw [ite_eq_left (hsl.mpr hs), ite_eq_left hs, Int.cast_add]
    congr 1
    · have hle_iff : (b.1 ≤ a.1 ∧ b.2 ≤ a.2) ↔ mkMI2 b ≤ mkMI2 a := by
        rw [Pi.le_def, Fin.forall_fin_two]; rfl
      by_cases hle : mkMI2 b ≤ mkMI2 a
      · rw [ite_eq_left (hle_iff.mpr hle), ite_eq_left hle]
        fin_cases i <;> fin_cases j <;>
          simp [multiChoose, Fin.prod_univ_two, w24Real, mkMI2_zero, mkMI2_one, unitMI]
      · rw [ite_eq_right (mt hle_iff.mp hle), ite_eq_right hle, Int.cast_zero]
    · have hcond_iff :
          ((if i.val = 0 then 1 else 0) ≤ b.1 ∧ (if i.val = 1 then 1 else 0) ≤ b.2 ∧
            b.1 - (if i.val = 0 then 1 else 0) ≤ a.1 ∧ b.2 - (if i.val = 1 then 1 else 0) ≤ a.2) ↔
          (unitMI i ≤ mkMI2 b ∧ mkMI2 b - unitMI i ≤ mkMI2 a) := by
        rw [Pi.le_def, Pi.le_def, Fin.forall_fin_two, Fin.forall_fin_two]
        fin_cases i <;> simp [mkMI2_zero, mkMI2_one, unitMI]
      by_cases hc : unitMI i ≤ mkMI2 b ∧ mkMI2 b - unitMI i ≤ mkMI2 a
      · rw [ite_eq_left (hcond_iff.mpr hc), ite_eq_left hc]
        fin_cases i <;> fin_cases j <;>
          simp [multiChoose, Fin.prod_univ_two, w24Real, mkMI2_zero, mkMI2_one, unitMI]
      · rw [ite_eq_right (mt hcond_iff.mp hc), ite_eq_right hc, Int.cast_zero]
  · rw [ite_eq_right (mt hsl.mp hs), ite_eq_right hs, Int.cast_zero]

lemma flat24Int_eq_evalFlatSimplex (rowIdx : Fin 40) (colIdx : Fin 38) :
    (flat24Int rowIdx colIdx : ℝ) =
      evalFlatSimplex 2 4 3 w24Real (row24Of rowIdx) (col24Equiv colIdx) := by
  by_cases hcol : colIdx.val < 30
  · simp only [flat24Int, row24Of, col24Equiv, evalFlatSimplex, hcol, ↓reduceDIte,
      Fin.sum_univ_two, Int.cast_add, mi24Equiv, Equiv.coe_fn_mk]
    let r : Fin 4 := ⟨rowIdx.val / 10, by omega⟩
    let sl : Fin 3 := ⟨colIdx.val / 10, by omega⟩
    let a := mi24List ⟨rowIdx.val % 10, Nat.mod_lt _ (by decide)⟩
    let b := mi24List ⟨colIdx.val % 10, Nat.mod_lt _ (by decide)⟩
    have h00 := flat24Term_eq r sl a b 0 0
    have h01 := flat24Term_eq r sl a b 0 1
    have h10 := flat24Term_eq r sl a b 1 0
    have h11 := flat24Term_eq r sl a b 1 1
    simp only [Fin.val_zero, Fin.val_one] at h00 h01 h10 h11
    rw [add_assoc]
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·) h00 h01) (congrArg₂ (· + ·) h10 h11)
  · simp only [flat24Int, row24Of, col24Equiv, hcol, ↓reduceDIte, mi24Equiv, top24Equiv,
      Equiv.coe_fn_mk]
    dsimp only [evalFlatSimplex]
    have hpair_iff (x y : ℕ × ℕ) : x = y ↔ mkMI2 x = mkMI2 y := by
      constructor
      · rintro rfl; rfl
      · intro h; exact Prod.ext (congrFun h 0) (congrFun h 1)
    by_cases heq : mi24List ⟨rowIdx.val % 10, Nat.mod_lt _ (by decide)⟩ =
        mi24List ⟨6 + (colIdx.val - 30) % 4, by omega⟩
    · rw [ite_eq_left heq, ite_eq_left ((hpair_iff _ _).mp heq)]
      have hj : (colIdx.val - 30) / 4 = 0 ∨ (colIdx.val - 30) / 4 = 1 := by omega
      rcases hj with hj | hj
      · have hjfin : (⟨(colIdx.val - 30) / 4, by omega⟩ : Fin 2) = 0 := Fin.ext hj
        rw [hjfin]; simp [hj, w24Real, unitMI]
      · have hjfin : (⟨(colIdx.val - 30) / 4, by omega⟩ : Fin 2) = 1 := Fin.ext hj
        rw [hjfin]; simp [hj, w24Real, unitMI]
    · rw [ite_eq_right heq, ite_eq_right (mt (hpair_iff _ _).mpr heq), Int.cast_zero]

/-- **First non-free (`q = slots n + 1`) universal adjoint syzygy surviving flattening**:
`Syzygy.SymbolAt (Dilation.zeroPrime 2 4)` proved at simplex order `D = 3` (`40 × 38` system)
using our kernel-verified `38 × 38` integer inverse certificate `V24_mul_M24_eq_two`. -/
theorem symbolAt_zeroPrime_two_four : Syzygy.SymbolAt (Dilation.zeroPrime 2 4) := by
  let subEmb : SimplexCol 2 3 ↪ SimplexRow 2 4 3 :=
    ⟨fun c => row24Of (pidx24 (col24Equiv.symm c)),
      row24Of_inj.comp (pidx24_inj.comp col24Equiv.symm.injective)⟩
  let r₀ : SimplexRow 2 4 3 := row24Of ⟨36, by decide⟩
  have hr₀_deg : deg r₀.2.val = 3 := deg_top_mi24List 0
  have hr₀_not : ∀ c, subEmb c ≠ r₀ := by
    intro c h
    have hidx := row24Of_inj h
    rcases hk : col24Equiv.symm c with ⟨k, hklt⟩
    rw [hk] at hidx
    dsimp only [pidx24] at hidx
    split_ifs at hidx <;> (have hv := congrArg Fin.val hidx; dsimp only at hv; omega)
  refine symbolAt_zeroPrime_of_eval_minor subEmb r₀ hr₀_deg hr₀_not w24Real ?_
  -- Re-index `SimplexCol 2 3` via `col24Equiv : Fin 38 ≃ SimplexCol 2 3`
  let BFin : Matrix (Fin 38) (Fin 38) ℝ :=
    fun i j => evalFlatSimplex 2 4 3 w24Real (row24Of (pidx24 i)) (col24Equiv j)
  let VFin : Matrix (Fin 38) (Fin 38) ℝ :=
    fun i k => (sparseEntry (V24Row i) k : ℝ)
  have hmul : VFin * BFin = (2 : ℝ) • (1 : Matrix (Fin 38) (Fin 38) ℝ) := by
    ext i j
    simp only [VFin, BFin, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero]
    change ∑ k : Fin 38, (sparseEntry (V24Row i) k : ℝ) *
      evalFlatSimplex 2 4 3 w24Real (row24Of (pidx24 k)) (col24Equiv j) = _
    simp_rw [← flat24Int_eq_evalFlatSimplex]
    change ∑ k : Fin 38, (sparseEntry (V24Row i) k : ℝ) * (M24SubInt k j : ℝ) = _
    have hcast : (∑ k : Fin 38, (sparseEntry (V24Row i) k : ℝ) * (M24SubInt k j : ℝ)) =
        ((∑ k : Fin 38, sparseEntry (V24Row i) k * M24SubInt k j : ℤ) : ℝ) := by
      push_cast; rfl
    rw [hcast, ← dotSparse_eq_sum, V24_mul_M24_eq_two i j]
    split_ifs <;> norm_num
  have hdet_fin : BFin.det ≠ 0 := by
    intro h0
    have hd := congrArg Matrix.det hmul
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_smul, Matrix.det_one, mul_one,
      Fintype.card_fin] at hd
    norm_num at hd
  have hdet_eq : Matrix.det (fun i j : SimplexCol 2 3 => evalFlatSimplex 2 4 3 w24Real (subEmb i) j) =
      BFin.det := by
    have hsub : (fun i j : SimplexCol 2 3 => evalFlatSimplex 2 4 3 w24Real (subEmb i) j) =
        BFin.reindex col24Equiv col24Equiv := by
      ext i j
      rw [Matrix.reindex_apply, Matrix.submatrix_apply]
      simp [BFin, subEmb]
    rw [hsub, Matrix.det_reindex_self]
  rw [hdet_eq]
  exact hdet_fin

theorem flat_lift_two_four : Dilation.Lift 2 4 :=
  Syzygy.flat_lift symbolAt_zeroPrime_two_four

theorem no_persistent_two_four : ¬ Coisotropic.Persistent 2 4 :=
  Syzygy.no_persistent (by decide) (by decide) symbolAt_zeroPrime_two_four

end TwoToFour

/-! ### 5. Explicit cubic flat-adjoint injectivity (`ker K_m = 0` for all `n ≥ 1, m : ℕ`) -/

section CubicInjectivity

variable {n : ℕ}

/-- Euler's homogeneous function identity on `MvPolynomial (Fin n) ℝ`:
`∑ i, X i * pderiv i f = (k : ℝ) • f` for homogeneous `f` of degree `k`. -/
lemma euler_homog {k : ℕ} {f : MvPolynomial (Fin n) ℝ} (hf : f.IsHomogeneous k) :
    ∑ i : Fin n, MvPolynomial.X i * MvPolynomial.pderiv i f = (k : ℝ) • f := by
  classical
  rw [f.as_sum]
  simp_rw [map_sum, Finset.mul_sum, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : ∑ i : Fin n, d i = k := by
    have h := hf (MvPolynomial.mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using h
  have hmon (i : Fin n) :
      MvPolynomial.X i * MvPolynomial.pderiv i (MvPolynomial.monomial d (f.coeff d)) =
        (d i : ℝ) • MvPolynomial.monomial d (f.coeff d) := by
    rw [MvPolynomial.pderiv_monomial]
    by_cases h0 : d i = 0
    · simp [h0]
    · have hadd : Finsupp.single i 1 + (d - Finsupp.single i 1) = d := by
        ext j; by_cases hj : j = i
        · subst hj; simp only [add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
        · simp [hj]
      rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, hadd, one_mul,
        MvPolynomial.smul_monomial, smul_eq_mul, mul_comm]
  simp_rw [hmon, ← Finset.sum_smul, ← Nat.cast_sum, hdeg]

/-- Partial derivative lowers homogeneity degree by 1 (sending degree 0 to 0). -/
lemma isHomogeneous_pderiv_of_succ {k : ℕ} {f : MvPolynomial (Fin n) ℝ}
    (hf : f.IsHomogeneous (k + 1)) (i : Fin n) :
    (MvPolynomial.pderiv i f).IsHomogeneous k := by
  intro d hd
  rw [MvPolynomial.coeff_pderiv] at hd
  have hne : f.coeff (d + Finsupp.single i 1) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hd; exact hd rfl
  have h := hf hne
  have h1 : Finsupp.weight (1 : Fin n → ℕ) (d + Finsupp.single i 1) =
      Finsupp.weight (1 : Fin n → ℕ) d + 1 := by
    simp [map_add, Finsupp.weight_apply]
  omega

lemma pderiv_eq_zero_of_isHomogeneous_zero {f : MvPolynomial (Fin n) ℝ}
    (hf : f.IsHomogeneous 0) (i : Fin n) : MvPolynomial.pderiv i f = 0 := by
  ext d
  rw [MvPolynomial.coeff_pderiv]
  change f.coeff (d + Finsupp.single i 1) * (↑(d i) + 1) = 0
  by_cases h : f.coeff (d + Finsupp.single i 1) = 0
  · simp [h]
  · have hdeg := hf h
    have h1 : Finsupp.weight (1 : Fin n → ℕ) (d + Finsupp.single i 1) =
        Finsupp.weight (1 : Fin n → ℕ) d + 1 := by
      simp [map_add, Finsupp.weight_apply]
    omega

/-- The flat adjoint operator `K_C` for the canonical homogeneous cubic family
`C^{(a,b)}(x) = x_0 x_a x_b`: `K_C(g)_{a,b} = ∑_{i,j} ∂_i (∂_j(x_0 x_a x_b) · g_{ij})`. -/
def cubicFlatAdjoint (hn : 0 < n) (g : Fin n → Fin n → MvPolynomial (Fin n) ℝ)
    (a b : Fin n) : MvPolynomial (Fin n) ℝ :=
  let x0 : MvPolynomial (Fin n) ℝ := MvPolynomial.X ⟨0, hn⟩
  let C_ab : MvPolynomial (Fin n) ℝ := x0 * MvPolynomial.X a * MvPolynomial.X b
  ∑ i : Fin n, MvPolynomial.pderiv i (∑ j : Fin n, MvPolynomial.pderiv j C_ab * g i j)

/-- Closed-form identity for `cubicFlatAdjoint` on symmetric `g`:
`K_C(g)_{a,b} = 2 x_0 g_{a,b} + 2 x_a g_{0,b} + 2 x_b g_{0,a} + x_a x_b d_0 + x_0 x_b d_a + x_0 x_a d_b`
where `d_j = ∑_i ∂_i g_{ij}` is the divergence of `g`. -/
lemma cubicFlatAdjoint_eq (hn : 0 < n) (g : Fin n → Fin n → MvPolynomial (Fin n) ℝ)
    (hsym : ∀ i j, g i j = g j i) (a b : Fin n) :
    let o : Fin n := ⟨0, hn⟩
    let d : Fin n → MvPolynomial (Fin n) ℝ := fun j => ∑ i : Fin n, MvPolynomial.pderiv i (g i j)
    cubicFlatAdjoint hn g a b =
      2 * MvPolynomial.X o * g a b + 2 * MvPolynomial.X a * g o b +
      2 * MvPolynomial.X b * g o a +
      MvPolynomial.X a * MvPolynomial.X b * d o +
      MvPolynomial.X o * MvPolynomial.X b * d a +
      MvPolynomial.X o * MvPolynomial.X a * d b := by
  intro o d
  unfold cubicFlatAdjoint
  dsimp only
  change ∑ i : Fin n, MvPolynomial.pderiv i
      (∑ j : Fin n, MvPolynomial.pderiv j (MvPolynomial.X o * MvPolynomial.X a * MvPolynomial.X b) * g i j) = _
  have hinner (i : Fin n) :
      ∑ j : Fin n, MvPolynomial.pderiv j (MvPolynomial.X o * MvPolynomial.X a * MvPolynomial.X b) * g i j =
        MvPolynomial.X a * MvPolynomial.X b * g i o +
        MvPolynomial.X o * MvPolynomial.X b * g i a +
        MvPolynomial.X o * MvPolynomial.X a * g i b := by
    have hp (j : Fin n) :
        MvPolynomial.pderiv j (MvPolynomial.X o * MvPolynomial.X a * MvPolynomial.X b) =
          (if o = j then (1 : MvPolynomial (Fin n) ℝ) else 0) * MvPolynomial.X a * MvPolynomial.X b +
          MvPolynomial.X o * (if a = j then 1 else 0) * MvPolynomial.X b +
          MvPolynomial.X o * MvPolynomial.X a * (if b = j then 1 else 0) := by
      simp only [Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_apply, smul_eq_mul]
      ring
    simp_rw [hp, add_mul, Finset.sum_add_distrib]
    have hs1 : ∑ j : Fin n,
        (if o = j then (1 : MvPolynomial (Fin n) ℝ) else 0) * MvPolynomial.X a * MvPolynomial.X b * g i j =
        MvPolynomial.X a * MvPolynomial.X b * g i o := by
      rw [Finset.sum_eq_single o] <;> simp [eq_comm]
    have hs2 : ∑ j : Fin n,
        MvPolynomial.X o * (if a = j then (1 : MvPolynomial (Fin n) ℝ) else 0) * MvPolynomial.X b * g i j =
        MvPolynomial.X o * MvPolynomial.X b * g i a := by
      rw [Finset.sum_eq_single a] <;> simp [eq_comm]
    have hs3 : ∑ j : Fin n,
        MvPolynomial.X o * MvPolynomial.X a * (if b = j then (1 : MvPolynomial (Fin n) ℝ) else 0) * g i j =
        MvPolynomial.X o * MvPolynomial.X a * g i b := by
      rw [Finset.sum_eq_single b] <;> simp [eq_comm]
    rw [hs1, hs2, hs3]
  simp_rw [hinner, map_add, Finset.sum_add_distrib]
  have hdivTerm (p r t : Fin n) :
      ∑ i : Fin n, MvPolynomial.pderiv i (MvPolynomial.X p * MvPolynomial.X r * g i t) =
        MvPolynomial.X r * g p t + MvPolynomial.X p * g r t +
        MvPolynomial.X p * MvPolynomial.X r * d t := by
    have h1 (i : Fin n) :
        MvPolynomial.pderiv i (MvPolynomial.X p * MvPolynomial.X r * g i t) =
          (if p = i then (1 : MvPolynomial (Fin n) ℝ) else 0) * MvPolynomial.X r * g i t +
          MvPolynomial.X p * (if r = i then 1 else 0) * g i t +
          MvPolynomial.X p * MvPolynomial.X r * MvPolynomial.pderiv i (g i t) := by
      simp only [Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_apply, smul_eq_mul]
      ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hs1 : ∑ i : Fin n,
        (if p = i then (1 : MvPolynomial (Fin n) ℝ) else 0) * MvPolynomial.X r * g i t =
        MvPolynomial.X r * g p t := by
      rw [Finset.sum_eq_single p] <;> simp [eq_comm]
    have hs2 : ∑ i : Fin n,
        MvPolynomial.X p * (if r = i then (1 : MvPolynomial (Fin n) ℝ) else 0) * g i t =
        MvPolynomial.X p * g r t := by
      rw [Finset.sum_eq_single r] <;> simp [eq_comm]
    rw [hs1, hs2]
  rw [hdivTerm a b o, hdivTerm o b a, hdivTerm o a b, hsym a o, hsym b o, hsym b a]
  ring

/-- **Explicit Cubic Flat-Adjoint Injectivity Theorem (`ker K_m = 0`)**:
For EVERY `n ≥ 1` and EVERY homogeneity degree `m : ℕ`, the flat adjoint operator of the
homogeneous cubic family `C^{(a,b)}(x) = x_0 x_a x_b` is injective on symmetric
degree-`m` matrix polynomials `g`. This explains algebraically why pure homogeneous cubic
jets have zero kernel and mixed-degree jets are necessary for flat-surviving syzygies at
the sharp threshold `q = slots n + 1`. -/
theorem cubic_flat_adjoint_injective (hn : 0 < n) (m : ℕ)
    (g : Fin n → Fin n → MvPolynomial (Fin n) ℝ)
    (hsym : ∀ i j, g i j = g j i)
    (hhom : ∀ i j, (g i j).IsHomogeneous m)
    (hker : ∀ a b, cubicFlatAdjoint hn g a b = 0) :
    ∀ a b, g a b = 0 := by
  let o : Fin n := ⟨0, hn⟩
  let d : Fin n → MvPolynomial (Fin n) ℝ := fun j => ∑ i : Fin n, MvPolynomial.pderiv i (g i j)
  have hX_ne : (MvPolynomial.X o : MvPolynomial (Fin n) ℝ) ≠ 0 := MvPolynomial.X_ne_zero o
  have hK (a b : Fin n) :
      2 * MvPolynomial.X o * g a b + 2 * MvPolynomial.X a * g o b +
      2 * MvPolynomial.X b * g o a +
      MvPolynomial.X a * MvPolynomial.X b * d o +
      MvPolynomial.X o * MvPolynomial.X b * d a +
      MvPolynomial.X o * MvPolynomial.X a * d b = 0 := by
    rw [← cubicFlatAdjoint_eq hn g hsym a b]; exact hker a b
  -- Step 1: `a = b = o` gives `2 * g o o = - X o * d o`
  have h00 : 2 * g o o + MvPolynomial.X o * d o = 0 := by
    have h := hK o o
    have hfac : MvPolynomial.X o * (3 * (2 * g o o + MvPolynomial.X o * d o)) = 0 := by
      linear_combination h
    have h3 : (3 : MvPolynomial (Fin n) ℝ) ≠ 0 := by norm_num
    exact mul_left_cancel₀ h3 (mul_left_cancel₀ hX_ne (by simpa [mul_zero] using hfac))
  -- Step 2: `b = o` gives `4 * g a o = -(X a * d o + X o * d a)`
  have ha0 (a : Fin n) : 4 * g o a + MvPolynomial.X a * d o + MvPolynomial.X o * d a = 0 := by
    have h := hK a o
    rw [hsym a o] at h
    have hfac : MvPolynomial.X o * (4 * g o a + MvPolynomial.X a * d o + MvPolynomial.X o * d a) = 0 := by
      linear_combination h - MvPolynomial.X a * h00
    exact mul_left_cancel₀ hX_ne (by simpa [mul_zero] using hfac)
  -- Step 3: General `(a, b)` gives `4 * g a b = -(X a * d b + X b * d a)`
  have hab (a b : Fin n) : 4 * g a b + MvPolynomial.X a * d b + MvPolynomial.X b * d a = 0 := by
    have h := hK a b
    have hfac : MvPolynomial.X o * (4 * g a b + MvPolynomial.X a * d b + MvPolynomial.X b * d a) = 0 := by
      linear_combination 2 * h - MvPolynomial.X a * ha0 b - MvPolynomial.X b * ha0 a
    exact mul_left_cancel₀ hX_ne (by simpa [mul_zero] using hfac)
  -- Step 4: Show `d b = 0` for all `b` via divergence and Euler's identity
  have hd_zero : ∀ b : Fin n, d b = 0 := by
    cases m with
    | zero =>
      intro b
      exact Finset.sum_eq_zero fun i _ => pderiv_eq_zero_of_isHomogeneous_zero (hhom i b) i
    | succ m' =>
      have hd_hom (b : Fin n) : (d b).IsHomogeneous m' :=
        IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_pderiv_of_succ (hhom i b) i
      let S : MvPolynomial (Fin n) ℝ := ∑ a : Fin n, MvPolynomial.pderiv a (d a)
      -- Take `∑ a, ∂_a` of `4 * g a b + X a * d b + X b * d a = 0`
      have hdiv_b (b : Fin n) : ((4 + n + m' + 1 : ℕ) : ℝ) • d b + MvPolynomial.X b * S = 0 := by
        have hsum : ∑ a : Fin n, MvPolynomial.pderiv a
            (4 * g a b + MvPolynomial.X a * d b + MvPolynomial.X b * d a) = 0 :=
          Finset.sum_eq_zero fun a _ => by rw [hab a b, map_zero]
        have hterm (a : Fin n) :
            MvPolynomial.pderiv a (4 * g a b + MvPolynomial.X a * d b + MvPolynomial.X b * d a) =
              4 * MvPolynomial.pderiv a (g a b) +
              (d b + MvPolynomial.X a * MvPolynomial.pderiv a (d b)) +
              ((if b = a then (1 : MvPolynomial (Fin n) ℝ) else 0) * d a +
                MvPolynomial.X b * MvPolynomial.pderiv a (d a)) := by
          have hp4 : MvPolynomial.pderiv a (4 : MvPolynomial (Fin n) ℝ) = 0 := by
            rw [show (4 : MvPolynomial (Fin n) ℝ) = MvPolynomial.C 4 from rfl, MvPolynomial.pderiv_C]
          simp only [map_add, Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_apply,
            smul_eq_mul, hp4, ↓reduceIte]
          ring
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          euler_homog (hd_hom b)] at hsum
        have hdb : ∑ a : Fin n, (if b = a then (1 : MvPolynomial (Fin n) ℝ) else 0) * d a = d b := by
          rw [Finset.sum_eq_single b] <;> simp [eq_comm]
        rw [hdb] at hsum
        change 4 * d b + ((n : MvPolynomial (Fin n) ℝ) * d b + (m' : ℝ) • d b) +
          (d b + MvPolynomial.X b * S) = 0 at hsum
        rw [← hsum]
        simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, Algebra.smul_def, map_add,
          map_natCast, map_one, map_ofNat]
        ring
      have hS_zero : S = 0 := by
        cases m' with
        | zero =>
          exact Finset.sum_eq_zero fun a _ => pderiv_eq_zero_of_isHomogeneous_zero (hd_hom a) a
        | succ m'' =>
          have hS_hom : S.IsHomogeneous m'' :=
            IsHomogeneous.sum _ _ _ fun a _ => isHomogeneous_pderiv_of_succ (hd_hom a) a
          have hsumS : ∑ b : Fin n, MvPolynomial.pderiv b
              (((4 + n + (m'' + 1) + 1 : ℕ) : ℝ) • d b + MvPolynomial.X b * S) = 0 :=
            Finset.sum_eq_zero fun b _ => by rw [hdiv_b b, map_zero]
          have htermS (b : Fin n) :
              MvPolynomial.pderiv b
                (((4 + n + (m'' + 1) + 1 : ℕ) : ℝ) • d b + MvPolynomial.X b * S) =
                ((4 + n + (m'' + 1) + 1 : ℕ) : ℝ) • MvPolynomial.pderiv b (d b) +
                (S + MvPolynomial.X b * MvPolynomial.pderiv b S) := by
            have hsmul : MvPolynomial.pderiv b (((4 + n + (m'' + 1) + 1 : ℕ) : ℝ) • d b) =
                ((4 + n + (m'' + 1) + 1 : ℕ) : ℝ) • MvPolynomial.pderiv b (d b) :=
              (MvPolynomial.pderiv b).map_smul _ _
            simp only [map_add, hsmul, Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_apply,
              smul_eq_mul, ↓reduceIte]
            ring
          simp_rw [htermS, Finset.sum_add_distrib, ← Finset.smul_sum] at hsumS
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            euler_homog hS_hom] at hsumS
          have hcoef : (((4 + n + (m'' + 1) + 1 + n + m'' : ℕ) : ℝ)) • S = 0 := by
            rw [← hsumS]
            simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, Algebra.smul_def, map_add,
              map_natCast, map_one, map_ofNat]
            ring
          have hpos : ((4 + n + (m'' + 1) + 1 + n + m'' : ℕ) : ℝ) ≠ 0 := by positivity
          exact (smul_eq_zero.mp hcoef).resolve_left hpos
      intro b
      have hb := hdiv_b b
      rw [hS_zero, mul_zero, add_zero] at hb
      have hpos : ((4 + n + m' + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      exact (smul_eq_zero.mp hb).resolve_left hpos
  -- Step 5: Plug `d = 0` into `4 * g a b + X a * d b + X b * d a = 0`
  intro a b
  have h := hab a b
  rw [hd_zero a, hd_zero b, mul_zero, mul_zero, add_zero, add_zero] at h
  have h4 : (4 : MvPolynomial (Fin n) ℝ) ≠ 0 := by norm_num
  exact mul_left_cancel₀ h4 (by simpa [mul_zero] using h)

end CubicInjectivity

end Gromov.CurvedNonlinear.SyzygyFlat
end
