module
public import weighted_pullbacks.smooth
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section
noncomputable section

/-!
# Gromov Question 75 Sufficiency: Jet Surjectivity, Squared-Weight Openness, and Positive Summands

This module complements the formal and smooth jet-interior obstructions in
`weighted_pullbacks.proof` and `weighted_pullbacks.smooth` (`symDim n 2 ≤ ∑ (q_i + 1)`) with
matching positive sufficiency theorems across all dimensions `n` and jet orders `k`:

1. **Formal jet surjectivity (`gromov75_observe_surjective`):** With `s = symDim n 2` rank-1
   weighted summands (`c = fun r => some r`), the formal jet observation map `observe c n k`
   is surjective onto `Data n k` (hence its image has nonempty interior for every `k`).
2. **Smooth signed-weight surjectivity (`gromov75_smooth_actual_surjective`):** On every open
   chart `O ⊂ ℝ^n` and every `p, x : O`, the smooth jet map `actual c p x k` is surjective onto
   `Data n k`, realized by fixed linear potentials and Taylor-polynomial weights.
3. **Smooth squared-weight nonempty interior (`gromov75_squared_jet_nonempty_interior`):**
   Direct converse to `square_bound`: on every open chart `O ⊂ ℝ^n`, every `p, x : O`, and every
   jet order `k`, the range of the squared-weight smooth map
   `u ↦ actual c p x k (fun i y => u.1.val i y ^ 2) u.2.val` contains a nonempty open set in
   `Data n k` (specifically, the open cone of jets with strictly positive 0-jet basis weights,
   lifted smoothly by `ContDiffBump` blending and `Real.sqrt`).
4. **Global positive-cone realization by strictly positive squared weights
   (`gromov75_positive_cone_squared_weights`):** Every smooth symmetric 2-tensor in the nonempty
   open positive simplicial cone on `O` is realized globally on `O` as
   `∑_{r < s} U_r(y)^2 (dℓ_r)^2` with strictly positive smooth `U_r > 0`.
5. **Single positive conformally flat summand (`gromov75_conformally_flat_realization`):**
   Every conformally flat metric `exp(2 φ) ∑ dx_i^2` is realized globally with `a = 1, d = n`
   (`a + d = n + 1 < symDim n 2` for all `n ≥ 3`).
-/

namespace Wave3.Pullbacks

open Gromov Gromov.Jets Gromov.Jets.RealChart HigherOrderPDE HigherOrderPDE.Waring
open scoped ContDiff BigOperators Topology
open Filter

/-! ## Section 1: Linear Basis Slots and Algebraic Inversion -/

def slotOf {n : ℕ} (i j : Fin n) : SymSlotP n 2 :=
  symOfTuple ![i, j]

private lemma symOfTuple_pair_eq_iff {n : ℕ} (i j a b : Fin n) :
    symOfTuple ![i, j] = symOfTuple ![a, b] ↔ (i = a ∧ j = b) ∨ (i = b ∧ j = a) := by
  constructor
  · intro h
    have hv : [i, j].Perm [a, b] := by
      have hsub := congrArg Subtype.val h
      simpa [symOfTuple, List.ofFn_succ] using hsub
    have hi : i ∈ [a, b] := hv.mem_iff.mp (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · left
      have hj : [j].Perm [b] := (List.perm_cons i).mp hv
      exact ⟨rfl, by simpa using hj.mem_iff.mp (by simp)⟩
    · right
      have hv' : [i, j].Perm [i, a] := hv.trans (List.Perm.swap i a [])
      have hj : [j].Perm [a] := (List.perm_cons i).mp hv'
      exact ⟨rfl, by simpa using hj.mem_iff.mp (by simp)⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · apply Subtype.ext
      have hswap : [i, j].Perm [j, i] := List.Perm.swap j i []
      simpa [symOfTuple, List.ofFn_succ] using hswap

private lemma repT_slotOf {n : ℕ} (t : SymSlotP n 2) :
    slotOf (repT t 0) (repT t 1) = t := by
  have h : (![repT t 0, repT t 1] : Fin 2 → Fin n) = repT t := by
    funext k; fin_cases k <;> rfl
  rw [slotOf, h, symOfTuple_repT]

private lemma card_symSlotP_two (n : ℕ) : Fintype.card (SymSlotP n 2) = symDim n 2 := by
  simp only [SymSlotP, symDim]
  rw [Sym.card_sym_eq_choose, Fintype.card_fin]

/-- Constant gradient vector of the canonical linear potential attached to `t : SymSlotP n 2`. -/
def coeffLinear {n : ℕ} (t : SymSlotP n 2) (k : Fin n) : ℝ :=
  if repT t 0 = repT t 1 then (if k = repT t 0 then 1 else 0)
  else (if k = repT t 0 then 1 else 0) + (if k = repT t 1 then 1 else 0)

lemma coeffLinear_mul {n : ℕ} (t : SymSlotP n 2) (i j : Fin n) :
    coeffLinear t i * coeffLinear t j =
      if i = j then (if repT t 0 = i ∨ repT t 1 = i then 1 else 0)
      else (if t = slotOf i j then 1 else 0) := by
  unfold coeffLinear
  have ht_eq : t = slotOf i j ↔ (repT t 0 = i ∧ repT t 1 = j) ∨ (repT t 0 = j ∧ repT t 1 = i) := by
    conv_lhs => rw [← repT_slotOf t]
    exact symOfTuple_pair_eq_iff (repT t 0) (repT t 1) i j
  by_cases hij : i = j
  · subst hij
    by_cases h01 : repT t 0 = repT t 1
    · simp only [h01, ↓reduceIte]
      by_cases h1 : i = repT t 1
      · subst h1; simp
      · simp [h1, Ne.symm h1]
    · simp only [h01, ↓reduceIte]
      by_cases h0 : i = repT t 0
      · subst h0; simp [h01, Ne.symm h01]
      · by_cases h1 : i = repT t 1
        · subst h1; simp [h0, Ne.symm h0]
        · simp [h0, h1, Ne.symm h0, Ne.symm h1]
  · simp only [hij, ↓reduceIte, ht_eq]
    by_cases h01 : repT t 0 = repT t 1
    · simp only [h01, ↓reduceIte]
      by_cases h0 : i = repT t 1
      · have hne : j ≠ repT t 1 := fun hj => hij (h0.trans hj.symm)
        simp [h0, hne, Ne.symm hne]
      · simp [h0, Ne.symm h0]
    · simp only [h01, ↓reduceIte]
      by_cases hi0 : i = repT t 0
      · by_cases hj1 : j = repT t 1
        · simp [hi0, hj1, h01, Ne.symm h01]
        · have hj0 : j ≠ repT t 0 := fun h => hij (hi0.trans h.symm)
          simp [hi0, hj1, hj0, h01, Ne.symm h01, Ne.symm hj1]
      · by_cases hi1 : i = repT t 1
        · by_cases hj0 : j = repT t 0
          · simp [hi1, hj0, h01, Ne.symm h01]
          · have hj1 : j ≠ repT t 1 := fun h => hij (hi1.trans h.symm)
            simp [hi1, hj0, hj1, h01, Ne.symm hj0]
        · simp [hi0, hi1, Ne.symm hi0, Ne.symm hi1]

/-- Pointwise algebraic inversion of `{coeffLinear t ⊗ coeffLinear t}` on `SymSlotP n 2 → ℝ`. -/
def invBasis {n : ℕ} (v : SymSlotP n 2 → ℝ) (t : SymSlotP n 2) : ℝ :=
  if repT t 0 = repT t 1 then
    v t - ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≠ repT t 0), v (slotOf (repT t 0) j)
  else v t

lemma invBasis_reconstruct {n : ℕ} (v : SymSlotP n 2 → ℝ) (i j : Fin n) :
    ∑ t : SymSlotP n 2, invBasis v t * (coeffLinear t i * coeffLinear t j) = v (slotOf i j) := by
  simp_rw [coeffLinear_mul _ i j]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
    have hsplit : Finset.univ.filter (fun t : SymSlotP n 2 => repT t 0 = i ∨ repT t 1 = i) =
        {slotOf i i} ∪
          (Finset.univ.filter (fun k : Fin n => k ≠ i)).image (fun k => slotOf i k) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_singleton, Finset.mem_image]
      constructor
      · intro hor
        by_cases h01 : repT t 0 = repT t 1
        · left
          have hi : repT t 0 = i := by rcases hor with h0 | h1 <;> [exact h0; exact h01.trans h1]
          rw [← repT_slotOf t, hi, ← h01, hi]
        · right
          rcases hor with h0 | h1
          · refine ⟨repT t 1, fun h => h01 (h0.trans h.symm), ?_⟩
            rw [← h0, repT_slotOf]
          · refine ⟨repT t 0, fun h => h01 (h.trans h1.symm), ?_⟩
            rw [← h1]
            conv_rhs => rw [← repT_slotOf t]
            exact (symOfTuple_pair_eq_iff (repT t 1) (repT t 0) (repT t 0) (repT t 1)).mpr
              (Or.inr ⟨rfl, rfl⟩)
      · rintro (rfl | ⟨k, _, rfl⟩)
        · have hrep := (symOfTuple_pair_eq_iff _ _ _ _).mp (repT_slotOf (slotOf i i))
          exact Or.inl (hrep.elim (fun h => h.1) (fun h => h.1))
        · have hrep := (symOfTuple_pair_eq_iff _ _ _ _).mp (repT_slotOf (slotOf i k))
          rcases hrep with ⟨h0, _⟩ | ⟨_, h1⟩
          · exact Or.inl h0
          · exact Or.inr h1
    have hdisj : Disjoint ({slotOf i i} : Finset (SymSlotP n 2))
        ((Finset.univ.filter (fun k : Fin n => k ≠ i)).image (fun k => slotOf i k)) := by
      rw [Finset.disjoint_singleton_left, Finset.mem_image]
      rintro ⟨k, hk, heq⟩
      have hne := (Finset.mem_filter.mp hk).2
      rcases (symOfTuple_pair_eq_iff i k i i).mp heq with ⟨_, hki⟩ | ⟨_, hki⟩ <;> exact hne hki
    have hinj : Set.InjOn (fun k : Fin n => slotOf i k)
        (Finset.univ.filter (fun k : Fin n => k ≠ i) : Set (Fin n)) := by
      intro k₁ _ k₂ _ heq
      rcases (symOfTuple_pair_eq_iff i k₁ i k₂).mp heq with ⟨_, h⟩ | ⟨h1, h2⟩
      · exact h
      · exact h2.trans h1
    rw [hsplit, Finset.sum_union hdisj, Finset.sum_singleton,
      Finset.sum_image (fun a ha b hb h => hinj ha hb h)]
    have hdiag : invBasis v (slotOf i i) =
        v (slotOf i i) - ∑ k ∈ Finset.univ.filter (fun k : Fin n => k ≠ i), v (slotOf i k) := by
      have hrep := (symOfTuple_pair_eq_iff _ _ _ _).mp (repT_slotOf (slotOf i i))
      have h0 : repT (slotOf i i) 0 = i := hrep.elim (fun h => h.1) (fun h => h.1)
      have h1 : repT (slotOf i i) 1 = i := hrep.elim (fun h => h.2) (fun h => h.2)
      simp [invBasis, h0, h1]
    have hoff : ∀ k ∈ Finset.univ.filter (fun k : Fin n => k ≠ i),
        invBasis v (slotOf i k) = v (slotOf i k) := by
      intro k hk
      have hne := (Finset.mem_filter.mp hk).2
      have hrep := (symOfTuple_pair_eq_iff _ _ _ _).mp (repT_slotOf (slotOf i k))
      have h01 : repT (slotOf i k) 0 ≠ repT (slotOf i k) 1 := by
        rcases hrep with ⟨h0, h1⟩ | ⟨h0, h1⟩
        · rw [h0, h1]; exact hne.symm
        · rw [h0, h1]; exact hne
      simp [invBasis, h01]
    rw [hdiag, Finset.sum_congr rfl hoff]; ring
  · simp only [hij, ↓reduceIte, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single (slotOf i j)]
    · have hrep := (symOfTuple_pair_eq_iff _ _ _ _).mp (repT_slotOf (slotOf i j))
      have h01 : repT (slotOf i j) 0 ≠ repT (slotOf i j) 1 := by
        rcases hrep with ⟨h0, h1⟩ | ⟨h0, h1⟩
        · rw [h0, h1]; exact hij
        · rw [h0, h1]; exact Ne.symm hij
      simp [invBasis, h01]
    · intro t _ ht; simp [ht]
    · intro h'; exact absurd (Finset.mem_univ _) h'

lemma invBasis_ones {n : ℕ} (t : SymSlotP n 2) :
    invBasis (fun u => ∑ r : SymSlotP n 2, coeffLinear r (repT u 0) * coeffLinear r (repT u 1)) t = 1 := by
  have hval : ∀ u : SymSlotP n 2,
      (∑ r : SymSlotP n 2, coeffLinear r (repT u 0) * coeffLinear r (repT u 1)) =
        if repT u 0 = repT u 1 then (n : ℝ) else 1 := by
    intro u
    simp_rw [coeffLinear_mul _ (repT u 0) (repT u 1)]
    by_cases h01 : repT u 0 = repT u 1
    · simp only [h01, ↓reduceIte]
      rw [Finset.sum_boole]
      have hcard : (Finset.univ.filter (fun r : SymSlotP n 2 => repT r 0 = repT u 1 ∨ repT r 1 = repT u 1)).card = n := by
        let i := repT u 1
        have hset : Finset.univ.filter (fun r : SymSlotP n 2 => repT r 0 = i ∨ repT r 1 = i) =
            Finset.univ.image (fun k : Fin n => slotOf i k) := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · rintro (h0 | h1)
            · exact ⟨repT r 1, by rw [← h0, repT_slotOf]⟩
            · refine ⟨repT r 0, ?_⟩
              rw [← h1]
              conv_rhs => rw [← repT_slotOf r]
              exact (symOfTuple_pair_eq_iff (repT r 1) (repT r 0) (repT r 0) (repT r 1)).mpr
                (Or.inr ⟨rfl, rfl⟩)
          · rintro ⟨k, rfl⟩
            have hrep := (symOfTuple_pair_eq_iff _ _ _ _).mp (repT_slotOf (slotOf i k))
            rcases hrep with ⟨h0, _⟩ | ⟨_, h1⟩
            · exact Or.inl h0
            · exact Or.inr h1
        have hinj : Function.Injective (fun k : Fin n => slotOf i k) := by
          intro k₁ k₂ heq
          rcases (symOfTuple_pair_eq_iff i k₁ i k₂).mp heq with ⟨_, h⟩ | ⟨h1, h2⟩
          · exact h
          · exact h2.trans h1
        rw [hset, Finset.card_image_of_injective _ hinj, Finset.card_fin]
      exact_mod_cast hcard
    · simp only [h01, ↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ]
  unfold invBasis
  split_ifs with h01
  · dsimp only
    rw [hval t]
    simp only [h01, ↓reduceIte]
    have hoff : ∀ j ∈ Finset.univ.filter (fun j : Fin n => j ≠ repT t 0),
        (∑ r : SymSlotP n 2, coeffLinear r (repT (slotOf (repT t 0) j) 0) *
          coeffLinear r (repT (slotOf (repT t 0) j) 1)) = 1 := by
      intro j hj
      rw [hval]
      have hne := (Finset.mem_filter.mp hj).2
      have hrep := (symOfTuple_pair_eq_iff _ _ _ _).mp (repT_slotOf (slotOf (repT t 0) j))
      have h01' : repT (slotOf (repT t 0) j) 0 ≠ repT (slotOf (repT t 0) j) 1 := by
        rcases hrep with ⟨h0, h1⟩ | ⟨h0, h1⟩
        · rw [h0, h1]; exact hne.symm
        · rw [h0, h1]; exact hne
      simp [h01']
    rw [← h01, Finset.sum_congr rfl hoff, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : (Finset.univ.filter (fun j : Fin n => j ≠ repT t 0)).card = n - 1 := by
      have hfilt : Finset.univ.filter (fun j : Fin n => j ≠ repT t 0) = Finset.univ.erase (repT t 0) := by
        ext j; simp [and_comm]
      rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
    rw [hcard]
    have hn : 1 ≤ n := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) (repT t 0).isLt)
    rw [Nat.cast_sub hn, Nat.cast_one]; ring
  · dsimp only; rw [hval t]; simp [h01]

/-! ## Section 2: Formal Jet Surjectivity (`gromov75_observe_surjective`) -/

def constJet {n : ℕ} (C : ℝ) : Scalar n ℝ :=
  fun a => if a = 0 then C else 0

private lemma delta_constJet {n : ℕ} (i : Fin n) (C : ℝ) :
    delta i (constJet (n := n) C) = 0 := by
  funext a
  change (if a + unitMI i = 0 then C else 0) = 0
  have hne : a + unitMI i ≠ 0 := by
    intro h
    have hi := congrFun h i
    simp [unitMI] at hi
  simp [hne]

private lemma times_constJet {n : ℕ} (f : Scalar n ℝ) (C : ℝ) (a : MI n) :
    times f (constJet C) a = f a * C := by
  induction a using mi_induction generalizing f with
  | base => simp [constJet]
  | step a i ih =>
    rw [times_next, ih (delta i f), delta_constJet, times_local f 0 a (fun _ _ => rfl), add_zero]
    rfl

private def linearJet {n : ℕ} (t : SymSlotP n 2) : Scalar n ℝ :=
  fun a => ∑ k : Fin n, if a = unitMI k then coeffLinear t k else 0

private lemma delta_linearJet {n : ℕ} (t : SymSlotP n 2) (k : Fin n) :
    delta k (linearJet t) = constJet (coeffLinear t k) := by
  funext a
  change (∑ j : Fin n, if a + unitMI k = unitMI j then coeffLinear t j else 0) =
    if a = 0 then coeffLinear t k else 0
  by_cases ha : a = 0
  · subst ha
    simp only [zero_add, ↓reduceIte]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk
      have hne : unitMI k ≠ unitMI j := by
        intro h; have := congrFun h k; simp [unitMI, hjk.symm] at this
      simp [hne]
    · intro h'; exact absurd (Finset.mem_univ k) h'
  · simp only [ha, ↓reduceIte]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hne : a + unitMI k ≠ unitMI j := by
      intro h
      have hsum : ∑ m : Fin n, (a + unitMI k) m = ∑ m : Fin n, unitMI j m := by rw [h]
      have hunit : ∀ r : Fin n, ∑ m : Fin n, unitMI r m = 1 := fun r => by
        rw [Finset.sum_eq_single r]
        · simp [unitMI]
        · intro m _ hmr; simp [unitMI, hmr]
        · intro h'; exact absurd (Finset.mem_univ r) h'
      have hsum_add : ∑ m : Fin n, (a + unitMI k) m = (∑ m : Fin n, a m) + 1 := by
        change ∑ m : Fin n, (a m + unitMI k m) = _
        rw [Finset.sum_add_distrib, hunit k]
      rw [hsum_add, hunit j] at hsum
      have ha0 : ∑ m : Fin n, a m = 0 := by omega
      apply ha; funext m
      exact Nat.eq_zero_of_le_zero (ha0 ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ m))
    simp [hne]

/-- **Formal Jet Surjectivity for Gromov 75 (`a = d = s = symDim n 2`):**
For every `n, k : ℕ`, with `s = symDim n 2` rank-1 weighted summands (`c = fun r => some r`),
the formal jet observation map `observe c n k` is **surjective** onto the entire jet space
`Data n k` (and therefore its range has nonempty interior for every `k`). -/
theorem gromov75_observe_surjective (n k : ℕ) :
    let s := symDim n 2
    let c : Assignment s s := fun r => some r
    Function.Surjective (observe c n k) ∧
    (interior (Set.range (observe c n k))).Nonempty := by
  intro s c
  let e : Fin s ≃ SymSlotP n 2 := Fintype.equivOfCardEq (by simp [s, card_symSlotP_two])
  have hsurj : Function.Surjective (observe c n k) := by
    intro ξ
    let z : Jet n (Fin s) ℝ := fun r => linearJet (e r)
    -- For each multi-index `a`, if `a = coord b` for some `b : Box n k`, set `w r a := invBasis (ξ · b) (e r)`:
    let w : Jet n (Fin s) ℝ := fun r a =>
      if h : ∃ b : Box n k, coord b = a then invBasis (fun t => ξ (t, h.choose)) (e r) else 0
    refine ⟨(w, z), ?_⟩
    funext ⟨t, b⟩
    change rows c w z t (coord b) = ξ (t, b)
    unfold rows
    have hterm : ∀ r : Fin s,
        term w (c r) (times (delta (repT t 0) (z r)) (delta (repT t 1) (z r))) (coord b) =
          invBasis (fun u => ξ (u, b)) (e r) *
            (coeffLinear (e r) (repT t 0) * coeffLinear (e r) (repT t 1)) := by
      intro r
      simp only [c, term, z, delta_linearJet]
      have hprod : times (constJet (n := n) (coeffLinear (e r) (repT t 0)))
          (constJet (n := n) (coeffLinear (e r) (repT t 1))) =
          constJet (n := n) (coeffLinear (e r) (repT t 0) * coeffLinear (e r) (repT t 1)) := by
        funext a
        rw [times_constJet]; unfold constJet; split_ifs <;> ring
      rw [hprod, times_constJet]
      have hex : ∃ b' : Box n k, coord b' = coord b := ⟨b, rfl⟩
      have hchoose : hex.choose = b := by
        funext i
        have := congrFun hex.choose_spec i
        exact Fin.ext this
      simp only [w, hex, ↓reduceDIte, hchoose]
    simp_rw [hterm]
    rw [Fintype.sum_equiv e _ (fun u => invBasis (fun t' => ξ (t', b)) u *
      (coeffLinear u (repT t 0) * coeffLinear u (repT t 1))) (fun _ => rfl),
      invBasis_reconstruct, repT_slotOf]
  refine ⟨hsurj, ?_⟩
  rw [hsurj.range_eq, interior_univ]
  exact Set.univ_nonempty

/-! ## Section 3: Smooth Realization of Arbitrary Taylor Jets & Squared-Weight Openness -/

section SmoothJets

variable {n : ℕ} {O : Set (Space n)}

private lemma smooth_const (p : O) (c : ℝ) : Smooth p (fun _ : O => c) :=
  fun _ => contDiffAt_const

private lemma smooth_add {p : O} {f g : O → ℝ} (hf : Smooth p f) (hg : Smooth p g) :
    Smooth p (fun x => f x + g x) := fun x => (hf x).add (hg x)

private lemma smooth_sub {p : O} {f g : O → ℝ} (hf : Smooth p f) (hg : Smooth p g) :
    Smooth p (fun x => f x - g x) := fun x => (hf x).sub (hg x)

private lemma smooth_mul {p : O} {f g : O → ℝ} (hf : Smooth p f) (hg : Smooth p g) :
    Smooth p (fun x => f x * g x) := fun x => (hf x).mul (hg x)

private lemma smooth_sum {ι : Type*} (p : O) (S : Finset ι) (f : ι → O → ℝ)
    (hf : ∀ i ∈ S, Smooth p (f i)) : Smooth p (fun y => ∑ i ∈ S, f i y) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using smooth_const p 0
  | insert a s ha ih =>
    have hfun : (fun y => ∑ i ∈ insert a s, f i y) = fun y => f a y + ∑ i ∈ s, f i y := by
      funext y; exact Finset.sum_insert ha
    rw [hfun]
    exact smooth_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma smooth_prod {ι : Type*} (p : O) (S : Finset ι) (f : ι → O → ℝ)
    (hf : ∀ i ∈ S, Smooth p (f i)) : Smooth p (fun y => ∏ i ∈ S, f i y) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using smooth_const p 1
  | insert a s ha ih =>
    have hfun : (fun y => ∏ i ∈ insert a s, f i y) = fun y => f a y * ∏ i ∈ s, f i y := by
      funext y; exact Finset.prod_insert ha
    rw [hfun]
    exact smooth_mul (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma smooth_coord (hO : IsOpen O) (p : O) (i : Fin n) :
    Smooth p (fun y : O => (y : Space n) i) := by
  intro y
  have h1 := (frame hO p).centered_good p i y
  have h2 : ContDiffAt ℝ ∞ (fun u : Space n => ((retract p u : Space n) i - (p : Space n) i) + (p : Space n) i)
      (y : Space n) := h1.add contDiffAt_const
  simpa using h2

private lemma partialD_const (p : O) (i : Fin n) (c : ℝ) (x : O) :
    partialD p i (fun _ : O => c) x = 0 :=
  congrFun ((calculus p).d_const i c) x

private lemma partialD_add (hO : IsOpen O) (p : O) (i : Fin n) {f g : O → ℝ}
    (hf : Smooth p f) (hg : Smooth p g) (x : O) :
    partialD p i (fun y => f y + g y) x = partialD p i f x + partialD p i g x :=
  (frame hO p).sum i f g hf hg x

private lemma partialD_mul (hO : IsOpen O) (p : O) (i : Fin n) {f g : O → ℝ}
    (hf : Smooth p f) (hg : Smooth p g) (x : O) :
    partialD p i (fun y => f y * g y) x =
      partialD p i f x * g x + f x * partialD p i g x :=
  (frame hO p).product i f g hf hg x

private lemma partialD_sum {ι : Type*} (hO : IsOpen O) (p : O) (i : Fin n) (S : Finset ι)
    (f : ι → O → ℝ) (hf : ∀ j ∈ S, Smooth p (f j)) (x : O) :
    partialD p i (fun y => ∑ j ∈ S, f j y) x = ∑ j ∈ S, partialD p i (f j) x := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using partialD_const p i 0 x
  | insert a s ha ih =>
    have hfun : (fun y => ∑ j ∈ insert a s, f j y) = fun y => f a y + ∑ j ∈ s, f j y := by
      funext y; exact Finset.sum_insert ha
    rw [hfun, partialD_add hO p i (hf a (Finset.mem_insert_self a s))
      (smooth_sum p s f fun j hj => hf j (Finset.mem_insert_of_mem hj)) x,
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj), Finset.sum_insert ha]

private lemma partialD_coord (hO : IsOpen O) (p : O) (i j : Fin n) (x : O) :
    partialD p j (fun y : O => (y : Space n) i) x = if j = i then 1 else 0 := by
  have h : partialD p j (fun y : O => (y : Space n) i - (p : Space n) i) x = if i = j then 1 else 0 :=
    (frame hO p).centered_deriv p i j x
  have hsub : partialD p j (fun y : O => (y : Space n) i - (p : Space n) i) x =
      partialD p j (fun y : O => (y : Space n) i) x - 0 := by
    have hs : partialD p j (fun y : O => (y : Space n) i - (p : Space n) i) x =
        partialD p j (fun y : O => (y : Space n) i) x - partialD p j (fun _ : O => (p : Space n) i) x :=
      congrFun ((calculus p).d_sub j (fun y : O => (y : Space n) i) (fun _ => (p : Space n) i)
        (smooth_coord hO p i) (smooth_const p _)) x
    rw [hs, partialD_const]
  have heq : (if i = j then (1 : ℝ) else 0) = if j = i then 1 else 0 := by
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  linarith

private lemma partialD_pow_centered (hO : IsOpen O) (p x : O) (i j : Fin n) (d : ℕ) (y : O) :
    partialD p j (fun u : O => ((u : Space n) i - (x : Space n) i) ^ d) y =
      if j = i then (match d with | 0 => 0 | d' + 1 => (d' + 1 : ℝ) * ((y : Space n) i - (x : Space n) i) ^ d')
      else 0 := by
  induction d with
  | zero =>
    simp only [pow_zero]
    rw [partialD_const]; split_ifs <;> rfl
  | succ d ih =>
    have hfun : (fun u : O => ((u : Space n) i - (x : Space n) i) ^ (d + 1)) =
        fun u : O => ((u : Space n) i - (x : Space n) i) * ((u : Space n) i - (x : Space n) i) ^ d := by
      funext u; ring
    have hsm1 : Smooth p (fun u : O => (u : Space n) i - (x : Space n) i) :=
      smooth_sub (smooth_coord hO p i) (smooth_const p _)
    have hsmd : Smooth p (fun u : O => ((u : Space n) i - (x : Space n) i) ^ d) :=
      fun u => (hsm1 u).pow d
    have hd1 : partialD p j (fun u : O => (u : Space n) i - (x : Space n) i) y = if j = i then 1 else 0 := by
      have hs : partialD p j (fun u : O => (u : Space n) i - (x : Space n) i) y =
          partialD p j (fun u : O => (u : Space n) i) y - partialD p j (fun _ : O => (x : Space n) i) y :=
        congrFun ((calculus p).d_sub j (fun u : O => (u : Space n) i) (fun _ => (x : Space n) i)
          (smooth_coord hO p i) (smooth_const p _)) y
      rw [hs, partialD_const, partialD_coord hO p i j y, sub_zero]
    rw [hfun, partialD_mul hO p j hsm1 hsmd y, hd1, ih]
    by_cases hji : j = i
    · subst hji; simp only [↓reduceIte, one_mul]
      cases d with
      | zero => simp
      | succ d' => push_cast; ring
    · simp [hji]

/-- Normalized Taylor monomial `∏ i, (y_i - x_i)^{m_i} / (m_i)!`. -/
def taylorMonom (x : O) (m : MI n) (y : O) : ℝ :=
  ∏ i : Fin n, ((y : Space n) i - (x : Space n) i) ^ (m i) / (Nat.factorial (m i) : ℝ)

lemma smooth_taylorMonom (hO : IsOpen O) (p x : O) (m : MI n) :
    Smooth p (taylorMonom x m) := by
  refine smooth_prod p Finset.univ _ fun i _ => ?_
  have h1 : Smooth p (fun y : O => ((y : Space n) i - (x : Space n) i) ^ (m i)) :=
    fun y => ((smooth_sub (smooth_coord hO p i) (smooth_const p _)) y).pow (m i)
  exact smooth_mul h1 (smooth_const p _)

lemma partialD_taylorMonom (hO : IsOpen O) (p x : O) (m : MI n) (j : Fin n) :
    partialD p j (taylorMonom x m) =
      if m j = 0 then (fun _ => 0)
      else taylorMonom x (fun i => if i = j then m j - 1 else m i) := by
  funext y
  let fac (i : Fin n) (u : O) : ℝ :=
    ((u : Space n) i - (x : Space n) i) ^ (m i) / (Nat.factorial (m i) : ℝ)
  have hfac_sm : ∀ i : Fin n, Smooth p (fac i) := fun i u =>
    (((smooth_sub (smooth_coord hO p i) (smooth_const p _)) u).pow (m i)).mul contDiffAt_const
  have hsplit : taylorMonom x m = fun u => fac j u * ∏ i ∈ Finset.univ.erase j, fac i u := by
    funext u; unfold taylorMonom; exact (Finset.mul_prod_erase Finset.univ (fun i => fac i u) (Finset.mem_univ j)).symm
  have hrest_sm : Smooth p (fun u => ∏ i ∈ Finset.univ.erase j, fac i u) :=
    smooth_prod p _ _ fun i _ => hfac_sm i
  have hrest_d0 : ∀ (S : Finset (Fin n)), j ∉ S →
      partialD p j (fun u => ∏ i ∈ S, fac i u) y = 0 := by
    intro S hjS
    induction S using Finset.induction_on with
    | empty => simpa using partialD_const p j 1 y
    | insert a s ha ih =>
      have hja : j ≠ a := fun h => hjS (h ▸ Finset.mem_insert_self a s)
      have hjs : j ∉ s := fun h => hjS (Finset.mem_insert_of_mem h)
      have hprod_eq : (fun u => ∏ i ∈ insert a s, fac i u) = fun u => fac a u * ∏ i ∈ s, fac i u := by
        funext u; exact Finset.prod_insert ha
      have hda : partialD p j (fac a) y = 0 := by
        have hfeq : fac a = fun u : O => (((u : Space n) a - (x : Space n) a) ^ (m a)) * ((Nat.factorial (m a) : ℝ)⁻¹) := by
          funext u; simp [fac, div_eq_mul_inv]
        rw [hfeq, partialD_mul hO p j (fun u => ((smooth_sub (smooth_coord hO p a) (smooth_const p _)) u).pow (m a))
          (smooth_const p _) y, partialD_pow_centered hO p x a j (m a) y, partialD_const]
        simp [hja]
      rw [hprod_eq, partialD_mul hO p j (hfac_sm a) (smooth_prod p s _ fun i _ => hfac_sm i) y,
        hda, ih hjs]; ring
  rw [hsplit, partialD_mul hO p j (hfac_sm j) hrest_sm y,
    hrest_d0 (Finset.univ.erase j) (Finset.notMem_erase j _), mul_zero, add_zero]
  have hdj : partialD p j (fac j) y =
      if m j = 0 then 0
      else ((y : Space n) j - (x : Space n) j) ^ (m j - 1) / (Nat.factorial (m j - 1) : ℝ) := by
    have hfeq : fac j = fun u : O => (((u : Space n) j - (x : Space n) j) ^ (m j)) * ((Nat.factorial (m j) : ℝ)⁻¹) := by
      funext u; simp [fac, div_eq_mul_inv]
    rw [hfeq, partialD_mul hO p j (fun u => ((smooth_sub (smooth_coord hO p j) (smooth_const p _)) u).pow (m j))
      (smooth_const p _) y, partialD_pow_centered hO p x j j (m j) y, partialD_const]
    simp only [↓reduceIte, mul_zero, add_zero]
    cases hm : m j with
    | zero => simp
    | succ d =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul,
        Nat.cast_add, Nat.cast_one]
      have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
      have hfac : (Nat.factorial d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
      field_simp [hd1, hfac]
  rw [hdj]
  by_cases h0 : m j = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    unfold taylorMonom
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    simp only [↓reduceIte]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    have hij : i ≠ j := (Finset.mem_erase.mp hi).1
    simp [fac, hij]

private lemma iterD_append (p : O) (l₁ l₂ : List (Fin n)) (f : O → ℝ) :
    iterD p (l₁ ++ l₂) f = iterD p l₁ (iterD p l₂ f) := by
  induction l₁ with
  | nil => rfl
  | cons k l ih => simp [iterD, ih]

lemma lift_taylorMonom (hO : IsOpen O) (p x : O) (m a : MI n) :
    lift p (taylorMonom x m) x a = if a = m then 1 else 0 := by
  induction a using mi_induction generalizing m with
  | base =>
    rw [lift_zero (smooth_taylorMonom hO p x m) hO x]
    unfold taylorMonom
    by_cases hm : m = 0
    · subst hm; simp
    · have hex : ∃ i : Fin n, m i ≠ 0 := by
        by_contra hall; push Not at hall; apply hm; funext i; exact hall i
      obtain ⟨i₀, hi₀⟩ := hex
      have h0 : ∏ i : Fin n, ((x : Space n) i - (x : Space n) i) ^ (m i) / (Nat.factorial (m i) : ℝ) = 0 := by
        rw [Finset.prod_eq_zero (Finset.mem_univ i₀)]
        simp [zero_pow hi₀]
      have hne : (0 : MI n) ≠ m := fun h => hm h.symm
      rw [h0]; simp [hne]
  | step a j ih =>
    have hstep : lift p (taylorMonom x m) x (a + unitMI j) = lift p (partialD p j (taylorMonom x m)) x a := by
      have hsm := smooth_taylorMonom hO p x m
      have h1 := lift_word hsm hO (j :: (word_exists a).choose) x
      have h2 := lift_word (hsm.partial hO j) hO (word_exists a).choose x
      have hord : order (j :: (word_exists a).choose) = a + unitMI j := by
        rw [order_cons, show order (word_exists a).choose = a from funext (word_exists a).choose_spec]
      have hord' : order (word_exists a).choose = a := funext (word_exists a).choose_spec
      rw [hord] at h1; rw [hord'] at h2
      have hp : (j :: (word_exists a).choose).Perm ((word_exists a).choose ++ [j]) :=
        (List.perm_append_singleton j (word_exists a).choose).symm
      rw [h1, congrFun (hsm.perm hO hp) x, iterD_append]
      exact h2.symm
    rw [hstep, partialD_taylorMonom hO p x m j]
    by_cases hmj : m j = 0
    · simp only [hmj, ↓reduceIte]
      have hzero : lift p (fun _ : O => (0 : ℝ)) x a = 0 := by
        unfold lift
        have hiter0 : ∀ (l : List (Fin n)) (y : O), iterD p l (fun _ : O => (0 : ℝ)) y = 0 := by
          intro l; induction l with
          | nil => intro _; rfl
          | cons k rest ih_r =>
            intro y
            change partialD p k (iterD p rest (fun _ => 0)) y = 0
            rw [funext ih_r]; exact partialD_const p k 0 y
        exact hiter0 _ x
      have hne : a + unitMI j ≠ m := by
        intro h; have := congrFun h j; simp [unitMI, hmj] at this
      simp [hne, hzero]
    · simp only [hmj, ↓reduceIte]
      rw [ih]
      have hiff : a = (fun i => if i = j then m j - 1 else m i) ↔ a + unitMI j = m := by
        constructor
        · intro heq; funext i
          have hi := congrFun heq i
          by_cases hij : i = j
          · subst hij; simp only [↓reduceIte] at hi
            change a i + unitMI i i = m i; simp [unitMI, hi]; omega
          · simp only [hij, ↓reduceIte] at hi
            change a i + unitMI j i = m i; simp [unitMI, hij, hi]
        · intro heq; funext i
          have hi := congrFun heq i
          by_cases hij : i = j
          · subst hij; simp only [↓reduceIte]
            change a i + unitMI i i = m i at hi; simp [unitMI] at hi; omega
          · simp only [hij, ↓reduceIte]
            change a i + unitMI j i = m i at hi; simp [unitMI, hij] at hi; exact hi
      simp only [hiff]

private lemma lift_linear_sum {ι : Type*} (hO : IsOpen O) (p x : O) (S : Finset ι)
    (c : ι → ℝ) (f : ι → O → ℝ) (hf : ∀ i ∈ S, Smooth p (f i)) (a : MI n) :
    lift p (fun y => ∑ i ∈ S, c i * f i y) x a = ∑ i ∈ S, c i * lift p (f i) x a := by
  unfold lift
  have hiter : ∀ (l : List (Fin n)) (y : O),
      iterD p l (fun u => ∑ i ∈ S, c i * f i u) y = ∑ i ∈ S, c i * iterD p l (f i) y := by
    intro l
    induction l with
    | nil => intro y; rfl
    | cons k l ih =>
      intro y
      change partialD p k (iterD p l (fun u => ∑ i ∈ S, c i * f i u)) y = _
      have hfun : iterD p l (fun u => ∑ i ∈ S, c i * f i u) = fun u => ∑ i ∈ S, c i * iterD p l (f i) u :=
        funext ih
      rw [hfun, partialD_sum hO p k S _ (fun i hi => smooth_mul (smooth_const p (c i)) ((hf i hi).iter hO l)) y]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [partialD_mul hO p k (smooth_const p (c i)) ((hf i hi).iter hO l) y, partialD_const, zero_mul, zero_add]
      rfl
  exact hiter (word_exists a).choose x

/-- Every prescribed jet `c : Box n k → ℝ` at `x ∈ O` is realized by a smooth Taylor polynomial on `O`. -/
theorem exists_smooth_taylor_jet (hO : IsOpen O) (p x : O) (k : ℕ) (c : Box n k → ℝ) :
    ∃ P : O → ℝ, Smooth p P ∧ ∀ b : Box n k, lift p P x (coord b) = c b := by
  let P : O → ℝ := fun y => ∑ b : Box n k, c b * taylorMonom x (coord b) y
  have hP : Smooth p P :=
    smooth_sum p Finset.univ _ fun b _ => smooth_mul (smooth_const p (c b)) (smooth_taylorMonom hO p x (coord b))
  refine ⟨P, hP, fun b => ?_⟩
  rw [lift_linear_sum hO p x Finset.univ c (fun b' => taylorMonom x (coord b'))
    (fun b' _ => smooth_taylorMonom hO p x (coord b')) (coord b)]
  simp_rw [lift_taylorMonom hO p x]
  rw [Finset.sum_eq_single b]
  · simp
  · intro b' _ hb'
    have hne : coord b ≠ coord b' := by
      intro h; apply hb'; funext i; exact Fin.ext (congrFun h i).symm
    simp [hne]
  · intro h'; exact absurd (Finset.mem_univ b) h'

/-- Canonical linear potential on an open chart `O`. -/
def slotLinear (t : SymSlotP n 2) (y : O) : ℝ :=
  if repT t 0 = repT t 1 then (y : Space n) (repT t 0)
  else (y : Space n) (repT t 0) + (y : Space n) (repT t 1)

lemma smooth_slotLinear (hO : IsOpen O) (p : O) (t : SymSlotP n 2) :
    Smooth p (slotLinear (O := O) t) := by
  unfold slotLinear; split_ifs
  · exact smooth_coord hO p (repT t 0)
  · exact smooth_add (smooth_coord hO p (repT t 0)) (smooth_coord hO p (repT t 1))

lemma partialD_slotLinear (hO : IsOpen O) (p : O) (t : SymSlotP n 2) (k : Fin n) (y : O) :
    partialD p k (slotLinear (O := O) t) y = coeffLinear t k := by
  unfold coeffLinear
  by_cases h : repT t 0 = repT t 1
  · have hf : slotLinear (O := O) t = fun u : O => (u : Space n) (repT t 0) := by
      funext u; simp [slotLinear, h]
    rw [hf]; simp only [h, ↓reduceIte]
    exact partialD_coord hO p (repT t 1) k y
  · have hf : slotLinear (O := O) t = fun u : O => (u : Space n) (repT t 0) + (u : Space n) (repT t 1) := by
      funext u; simp [slotLinear, h]
    rw [hf]; simp only [h, ↓reduceIte]
    rw [partialD_add hO p k (smooth_coord hO p (repT t 0)) (smooth_coord hO p (repT t 1)) y,
      partialD_coord hO p (repT t 0) k y, partialD_coord hO p (repT t 1) k y]

lemma delta_lift_slotLinear (hO : IsOpen O) (p x : O) (t : SymSlotP n 2) (k : Fin n) :
    delta k (lift p (slotLinear (O := O) t) x) = constJet (coeffLinear t k) := by
  funext a
  have hstep : lift p (slotLinear (O := O) t) x (a + unitMI k) =
      lift p (partialD p k (slotLinear (O := O) t)) x a := by
    have hsm := smooth_slotLinear hO p t
    have h1 := lift_word hsm hO (k :: (word_exists a).choose) x
    have h2 := lift_word (hsm.partial hO k) hO (word_exists a).choose x
    have hord : order (k :: (word_exists a).choose) = a + unitMI k := by
      rw [order_cons, show order (word_exists a).choose = a from funext (word_exists a).choose_spec]
    have hord' : order (word_exists a).choose = a := funext (word_exists a).choose_spec
    rw [hord] at h1; rw [hord'] at h2
    have hp : (k :: (word_exists a).choose).Perm ((word_exists a).choose ++ [k]) :=
      (List.perm_append_singleton k (word_exists a).choose).symm
    rw [h1, congrFun (hsm.perm hO hp) x, iterD_append]
    exact h2.symm
  change lift p (slotLinear (O := O) t) x (a + unitMI k) = constJet (coeffLinear t k) a
  rw [hstep]
  have hconst : partialD p k (slotLinear (O := O) t) = fun _ => coeffLinear t k :=
    funext (partialD_slotLinear hO p t k)
  rw [hconst]; unfold lift
  by_cases ha : a = 0
  · subst ha
    have hnil : (word_exists (0 : MI n)).choose = [] := by
      cases hw : (word_exists (0 : MI n)).choose with
      | nil => rfl
      | cons i l =>
        have hi := (word_exists (0 : MI n)).choose_spec i
        rw [hw] at hi; simp at hi
    rw [hnil]; simp [constJet, iterD]
  · have hne : (word_exists a).choose ≠ [] := by
      intro hnil; apply ha; funext i
      have hi := (word_exists a).choose_spec i; rw [hnil] at hi; simpa using hi.symm
    obtain ⟨j, l, hjl⟩ : ∃ j l, (word_exists a).choose = l ++ [j] := by
      cases hrev : (word_exists a).choose.reverse with
      | nil => exact absurd (List.reverse_eq_nil_iff.mp hrev) hne
      | cons j l =>
        refine ⟨j, l.reverse, ?_⟩
        have := congrArg List.reverse hrev
        simpa using this
    rw [hjl, iterD_append]
    have h0 : iterD p [j] (fun _ : O => coeffLinear t k) = fun _ => 0 := by
      funext y; exact partialD_const p j _ y
    rw [h0]
    have hiter0 : ∀ (m : List (Fin n)) (y : O), iterD p m (fun _ : O => (0 : ℝ)) y = 0 := by
      intro m; induction m with
      | nil => intro _; rfl
      | cons r rest ih =>
        intro y
        change partialD p r (iterD p rest (fun _ => 0)) y = 0
        rw [funext ih]; exact partialD_const p r 0 y
    rw [hiter0]; simp [constJet, ha]

/-- **Smooth Signed-Weight Surjectivity (`a = d = s = symDim n 2`):**
Direct converse to `smooth_bound`: on every open chart `O ⊂ ℝ^n` and every `p, x : O`,
the actual smooth jet map `actual (fun r => some r) p x k` is surjective onto `Data n k`
(hence its range has nonempty interior for every `k`). -/
theorem gromov75_smooth_actual_surjective (hO : IsOpen O) (p x : O) (k : ℕ) :
    let s := symDim n 2
    let c : Assignment s s := fun r => some r
    Function.Surjective (fun u : Fields p s × Fields p s => actual c p x k u.1.val u.2.val) ∧
    (interior (Set.range (fun u : Fields p s × Fields p s => actual c p x k u.1.val u.2.val))).Nonempty := by
  intro s c
  let e : Fin s ≃ SymSlotP n 2 := Fintype.equivOfCardEq (by simp [s, card_symSlotP_two])
  let Z : Fin s → O → ℝ := fun r => slotLinear (e r)
  have hZ : ∀ r, Smooth p (Z r) := fun r => smooth_slotLinear hO p (e r)
  have hsurj : Function.Surjective (fun u : Fields p s × Fields p s => actual c p x k u.1.val u.2.val) := by
    intro ξ
    have hWex : ∀ r : Fin s, ∃ W : O → ℝ, Smooth p W ∧
        ∀ b : Box n k, lift p W x (coord b) = invBasis (fun t => ξ (t, b)) (e r) :=
      fun r => exists_smooth_taylor_jet hO p x k (fun b => invBasis (fun t => ξ (t, b)) (e r))
    choose W hWsm hWjet using hWex
    refine ⟨(⟨W, hWsm⟩, ⟨Z, hZ⟩), ?_⟩
    dsimp only
    rw [prolongation c hO hWsm hZ x k]
    funext ⟨t, b⟩
    change rows c (liftAll p W x) (liftAll p Z x) t (coord b) = ξ (t, b)
    unfold rows
    have hterm : ∀ r : Fin s,
        term (liftAll p W x) (c r)
          (times (delta (repT t 0) (liftAll p Z x r)) (delta (repT t 1) (liftAll p Z x r))) (coord b) =
          invBasis (fun u => ξ (u, b)) (e r) *
            (coeffLinear (e r) (repT t 0) * coeffLinear (e r) (repT t 1)) := by
      intro r
      simp only [c, term, liftAll, Z, delta_lift_slotLinear hO p x]
      have hprod : times (constJet (n := n) (coeffLinear (e r) (repT t 0)))
          (constJet (n := n) (coeffLinear (e r) (repT t 1))) =
          constJet (n := n) (coeffLinear (e r) (repT t 0) * coeffLinear (e r) (repT t 1)) := by
        funext a; rw [times_constJet]; unfold constJet; split_ifs <;> ring
      rw [hprod, times_constJet, hWjet r b]
    simp_rw [hterm]
    rw [Fintype.sum_equiv e _ (fun u => invBasis (fun t' => ξ (t', b)) u *
      (coeffLinear u (repT t 0) * coeffLinear u (repT t 1))) (fun _ => rfl),
      invBasis_reconstruct, repT_slotOf]
  refine ⟨hsurj, ?_⟩
  rw [hsurj.range_eq, interior_univ]
  exact Set.univ_nonempty

/-- Local equality of two smooth functions near `x` implies equality of all iterated derivatives at `x`. -/
private lemma lift_congr_eventuallyEq (hO : IsOpen O) (p x : O) {f g : O → ℝ}
    (heq : (fun u : Space n => f (retract p u)) =ᶠ[𝓝 (x : Space n)] fun u => g (retract p u))
    (a : MI n) :
    lift p f x a = lift p g x a := by
  unfold lift
  suffices hloc : ∀ l : List (Fin n),
      (fun u : Space n => iterD p l f (retract p u)) =ᶠ[𝓝 (x : Space n)]
        fun u => iterD p l g (retract p u) from
    by simpa [retract_val] using (hloc (word_exists a).choose).self_of_nhds
  intro l
  induction l with
  | nil => exact heq
  | cons i l ih =>
    have hev : ∀ᶠ u in 𝓝 (x : Space n),
        u ∈ O ∧ (fun v => iterD p l f (retract p v)) =ᶠ[𝓝 u] fun v => iterD p l g (retract p v) :=
      (hO.eventually_mem x.property).and ih.eventuallyEq_nhds
    filter_upwards [hev] with u ⟨huO, huEq⟩
    change partialD p i (iterD p l f) (retract p u) = partialD p i (iterD p l g) (retract p u)
    unfold partialD
    have hret : (retract p u : Space n) = u := by simp [retract, huO]
    rw [hret, huEq.fderiv_eq]

/-- **Smooth Squared-Weight Nonempty Interior (`gromov75_squared_jet_nonempty_interior`):**
Direct converse to `square_bound` and `grouped`: on every open chart `O ⊂ ℝ^n`, every `p, x : O`,
and every jet order `k`, with `s = symDim n 2` rank-1 squared-weight summands (`c = fun r => some r`),
the range of the squared-weight smooth observation map
`u ↦ actual c p x k (fun i y => u.1.val i y ^ 2) u.2.val` has **nonempty interior** in `Data n k`! -/
theorem gromov75_squared_jet_nonempty_interior (hO : IsOpen O) (p x : O) (k : ℕ) :
    let s := symDim n 2
    let c : Assignment s s := fun r => some r
    (interior (Set.range (fun u : Fields p s × Fields p s =>
      actual c p x k (fun i y => u.1.val i y ^ 2) u.2.val))).Nonempty := by
  intro s c
  let e : Fin s ≃ SymSlotP n 2 := Fintype.equivOfCardEq (by simp [s, card_symSlotP_two])
  let Z : Fin s → O → ℝ := fun r => slotLinear (e r)
  have hZ : ∀ r, Smooth p (Z r) := fun r => smooth_slotLinear hO p (e r)
  by_cases hk : k = 0
  · subst hk
    have hrange : Set.range (fun u : Fields p s × Fields p s =>
        actual c p x 0 (fun i y => u.1.val i y ^ 2) u.2.val) = Set.univ := by
      ext ξ
      simp only [Set.mem_range, Set.mem_univ, iff_true]
      refine ⟨(⟨fun _ _ => 0, fun _ => smooth_const p 0⟩, ⟨Z, hZ⟩), ?_⟩
      funext ⟨t, box⟩
      exfalso
      by_cases hn : n = 0
      · subst hn; exact Fin.elim0 (repT t 0)
      · exact Fin.elim0 (box ⟨0, Nat.pos_of_ne_zero hn⟩)
    rw [hrange, interior_univ]
    exact Set.univ_nonempty
  · -- `0 < k`: `b0 : Box n k := fun _ => ⟨0, Nat.pos_of_ne_zero hk⟩` exists!
    let b0 : Box n k := fun _ => ⟨0, Nat.pos_of_ne_zero hk⟩
    have hb0 : coord b0 = 0 := by funext i; rfl
    let Uopen : Set (Data n k) := {ξ : Data n k | ∀ t : SymSlotP n 2, 0 < invBasis (fun u => ξ (u, b0)) t}
    have hUopen : IsOpen Uopen := by
      have hcont : ∀ t : SymSlotP n 2, Continuous (fun ξ : Data n k => invBasis (fun u => ξ (u, b0)) t) := by
        intro t; unfold invBasis; split_ifs
        · refine (continuous_apply (t, b0)).sub ?_
          exact (ContDiff.sum (n := ∞) fun j _ =>
            contDiff_apply ℝ (fun _ : SymSlotP n 2 × Box n k => ℝ) (slotOf (repT t 0) j, b0)).continuous
        · exact continuous_apply (t, b0)
      have heq : Uopen = ⋂ t : SymSlotP n 2, {ξ : Data n k | 0 < invBasis (fun u => ξ (u, b0)) t} := by
        ext ξ; simp [Uopen]
      rw [heq]
      exact isOpen_iInter_of_finite fun t => isOpen_lt continuous_const (hcont t)
    have hUne : Uopen.Nonempty := by
      refine ⟨fun tb => ∑ r : SymSlotP n 2, coeffLinear r (repT tb.1 0) * coeffLinear r (repT tb.1 1), ?_⟩
      intro t; rw [invBasis_ones]; norm_num
    have hUsub : Uopen ⊆ Set.range (fun u : Fields p s × Fields p s =>
        actual c p x k (fun i y => u.1.val i y ^ 2) u.2.val) := by
      intro ξ hξ
      have hWex : ∀ r : Fin s, ∃ W : O → ℝ, Smooth p W ∧
          ∀ b : Box n k, lift p W x (coord b) = invBasis (fun t => ξ (t, b)) (e r) :=
        fun r => exists_smooth_taylor_jet hO p x k (fun b => invBasis (fun t => ξ (t, b)) (e r))
      choose W hWsm hWjet using hWex
      -- For each `r`, `W r x > 0`, so smoothly blend `W r` with `1` outside a small ball around `x`
      -- using a 1D `ContDiffBump` composed with `∑ i, (y i - x i)^2`, then take `Real.sqrt`!
      have hUex : ∀ r : Fin s, ∃ U : O → ℝ, Smooth p U ∧
          ∀ b : Box n k, lift p (fun y => U y ^ 2) x (coord b) = lift p (W r) x (coord b) := by
        intro r
        have hWx_pos : 0 < W r x := by
          have h0 := hWjet r b0
          rw [hb0, lift_zero (hWsm r) hO x] at h0
          rw [h0]; exact hξ (e r)
        -- Open neighborhood of `(x : Space n)` inside `O` where `W r (retract p u) > 0`:
        have hcontW : ContinuousAt (fun u : Space n => W r (retract p u)) (x : Space n) :=
          (hWsm r x).continuousAt
        have hev_pos : ∀ᶠ u in 𝓝 (x : Space n), u ∈ O ∧ 0 < W r (retract p u) :=
          (hO.eventually_mem x.property).and
            (hcontW.eventually (lt_mem_nhds (by simpa [retract_val] using hWx_pos)))
        obtain ⟨ρ, hρ_pos, hρ_ball⟩ := Metric.eventually_nhds_iff.mp hev_pos
        -- `χ(u) := bump (∑ i, (u i - x i)^2)` with `rIn = ρ^2 / 4`, `rOut = ρ^2 / 2`:
        let bump : ContDiffBump (0 : ℝ) := ⟨ρ ^ 2 / 4, ρ ^ 2 / 2, by positivity, by nlinarith⟩
        let radSq : Space n → ℝ := fun u => ∑ i : Fin n, (u i - (x : Space n) i) ^ 2
        have hrad_cd : ContDiff ℝ ∞ radSq :=
          ContDiff.sum fun i _ => ((contDiff_apply ℝ (fun _ : Fin n => ℝ) i).sub contDiff_const).pow 2
        let χ : O → ℝ := fun y => bump (radSq (y : Space n))
        have hχ_sm : Smooth p χ := by
          intro y
          have hcd : ContDiffAt ℝ ∞ (fun u : Space n => bump (radSq u)) (y : Space n) :=
            bump.contDiff.contDiffAt.comp (y : Space n) hrad_cd.contDiffAt
          refine hcd.congr_of_eventuallyEq ?_
          filter_upwards [hO.eventually_mem y.property] with u hu
          simp [χ, retract, hu]
        let Q : O → ℝ := fun y => χ y * W r y + (1 - χ y) * 1
        have hQ_sm : Smooth p Q :=
          smooth_add (smooth_mul hχ_sm (hWsm r)) (smooth_mul (smooth_sub (smooth_const p 1) hχ_sm) (smooth_const p 1))
        have hQ_pos : ∀ y : O, 0 < Q y := by
          intro y
          have h01 : 0 ≤ χ y ∧ χ y ≤ 1 := ⟨bump.nonneg, bump.le_one⟩
          by_cases hrad : radSq (y : Space n) < ρ ^ 2 / 2
          · -- Inside `radSq < ρ^2 / 2`, every coordinate satisfies `|y i - x i| < ρ`, so `dist y x < ρ`!
            have hdist : dist (y : Space n) (x : Space n) < ρ := by
              rw [dist_pi_lt_iff hρ_pos]
              intro i
              have hsq : ((y : Space n) i - (x : Space n) i) ^ 2 ≤ radSq (y : Space n) :=
                Finset.single_le_sum (f := fun j : Fin n => ((y : Space n) j - (x : Space n) j) ^ 2)
                  (fun j _ => sq_nonneg _) (Finset.mem_univ i)
              have hlt : ((y : Space n) i - (x : Space n) i) ^ 2 < ρ ^ 2 := by nlinarith
              rw [Real.dist_eq]
              nlinarith [sq_abs ((y : Space n) i - (x : Space n) i), abs_nonneg ((y : Space n) i - (x : Space n) i)]
            have hWy : 0 < W r y := by
              have hmem := hρ_ball hdist
              simpa [retract_val] using hmem.2
            by_cases hχ0 : χ y = 0
            · simp [Q, hχ0]
            · have hχp : 0 < χ y := lt_of_le_of_ne h01.1 (Ne.symm hχ0)
              dsimp only [Q]
              nlinarith
          · -- Outside `radSq ≥ ρ^2 / 2`, `χ y = 0` so `Q y = 1 > 0`!
            have hχ0 : χ y = 0 := by
              apply bump.zero_of_le_dist
              rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _)]
              exact not_lt.mp hrad
            simp [Q, hχ0]
        let U : O → ℝ := fun y => Real.sqrt (Q y)
        have hU_sm : Smooth p U :=
          fun y => (hQ_sm y).sqrt (ne_of_gt (by simpa [retract_val] using hQ_pos y))
        have hU_sq : ∀ y : O, U y ^ 2 = Q y := fun y => Real.sq_sqrt (le_of_lt (hQ_pos y))
        -- Near `x`, `radSq u ≤ ρ^2 / 4`, so `χ u = 1` and `U u ^ 2 = Q u = W r u`!
        have hev_eq : (fun u : Space n => (U (retract p u)) ^ 2) =ᶠ[𝓝 (x : Space n)]
            fun u => W r (retract p u) := by
          have hrad0 : radSq (x : Space n) = 0 := by simp [radSq]
          have hr4_pos : (0 : ℝ) < ρ ^ 2 / 4 := by positivity
          have hball_rad : ∀ᶠ u in 𝓝 (x : Space n), radSq u < ρ ^ 2 / 4 :=
            hrad_cd.continuous.continuousAt.eventually (by rw [hrad0]; exact gt_mem_nhds hr4_pos)
          filter_upwards [hO.eventually_mem x.property, hball_rad] with u huO hurad
          have hχ1 : χ (retract p u) = 1 := by
            have hret : (retract p u : Space n) = u := by simp [retract, huO]
            dsimp only [χ]; rw [hret]
            apply bump.one_of_mem_closedBall
            rw [Metric.mem_closedBall, Real.dist_eq, sub_zero,
              abs_of_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _)]
            exact le_of_lt hurad
          rw [hU_sq (retract p u)]
          simp [Q, hχ1]
        refine ⟨U, hU_sm, fun b => ?_⟩
        exact lift_congr_eventuallyEq hO p x hev_eq (coord b)
      choose U hUsm hUjet using hUex
      refine ⟨(⟨U, hUsm⟩, ⟨Z, hZ⟩), ?_⟩
      dsimp only
      rw [prolongation c hO (fun r y => (hUsm r y).pow 2) hZ x k]
      funext ⟨t, b⟩
      change rows c (liftAll p (fun r y => U r y ^ 2) x) (liftAll p Z x) t (coord b) = ξ (t, b)
      unfold rows
      have hterm : ∀ r : Fin s,
          term (liftAll p (fun r y => U r y ^ 2) x) (c r)
            (times (delta (repT t 0) (liftAll p Z x r)) (delta (repT t 1) (liftAll p Z x r))) (coord b) =
            invBasis (fun u => ξ (u, b)) (e r) *
              (coeffLinear (e r) (repT t 0) * coeffLinear (e r) (repT t 1)) := by
        intro r
        simp only [c, term, liftAll, Z, delta_lift_slotLinear hO p x]
        have hprod : times (constJet (n := n) (coeffLinear (e r) (repT t 0)))
            (constJet (n := n) (coeffLinear (e r) (repT t 1))) =
            constJet (n := n) (coeffLinear (e r) (repT t 0) * coeffLinear (e r) (repT t 1)) := by
          funext a; rw [times_constJet]; unfold constJet; split_ifs <;> ring
        rw [hprod, times_constJet, hUjet r b, hWjet r b]
      simp_rw [hterm]
      rw [Fintype.sum_equiv e _ (fun u => invBasis (fun t' => ξ (t', b)) u *
        (coeffLinear u (repT t 0) * coeffLinear u (repT t 1))) (fun _ => rfl),
        invBasis_reconstruct, repT_slotOf]
    exact hUne.mono (interior_maximal hUsub hUopen)

/-! ## Section 4: Global Positive-Cone & Conformally Flat Realization -/

/-- **Global realization of the open positive simplicial cone by strictly positive squared weights:**
On every open chart `O ⊂ ℝ^n`, with `s = symDim n 2` fixed linear potentials `Z_r`,
every smooth symmetric 2-tensor `g` satisfying `∀ t y, 0 < invBasis (fun u => g u y) t`
(a nonempty open positive cone containing the center metric `g₀`) is realized globally on `O` as
`∑_{r < s} U_r(y)^2 (dZ_r)^2` with strictly positive smooth `U_r > 0`! -/
theorem gromov75_positive_cone_squared_weights (hO : IsOpen O) (p : O) :
    let s := symDim n 2
    let c : Assignment s s := fun r => some r
    ∃ Z : Fin s → O → ℝ, (∀ r, Smooth p (Z r)) ∧
      (∃ g₀ : SymSlotP n 2 → O → ℝ, (∀ t, Smooth p (g₀ t)) ∧
        ∀ t y, 0 < invBasis (fun u => g₀ u y) t) ∧
      ∀ g : SymSlotP n 2 → O → ℝ, (∀ t, Smooth p (g t)) →
        (∀ t y, 0 < invBasis (fun u => g u y) t) →
        ∃ U : Fin s → O → ℝ, (∀ r y, 0 < U r y) ∧ (∀ r, Smooth p (U r)) ∧
          ∀ y t, metric c p (fun r u => U r u ^ 2) Z y t = g t y := by
  intro s c
  let e : Fin s ≃ SymSlotP n 2 := Fintype.equivOfCardEq (by simp [s, card_symSlotP_two])
  let Z : Fin s → O → ℝ := fun r => slotLinear (e r)
  have hZ : ∀ r, Smooth p (Z r) := fun r => smooth_slotLinear hO p (e r)
  refine ⟨Z, hZ, ?_, ?_⟩
  · refine ⟨fun t _ => ∑ r : SymSlotP n 2, coeffLinear r (repT t 0) * coeffLinear r (repT t 1),
      fun _ => smooth_const p _, fun t _ => by rw [invBasis_ones]; norm_num⟩
  · intro g hg hpos
    let W : Fin s → O → ℝ := fun r y => invBasis (fun u => g u y) (e r)
    have hWsm : ∀ r, Smooth p (W r) := by
      intro r; unfold W invBasis; split_ifs
      · exact smooth_sub (hg (e r)) (smooth_sum p _ _ fun j _ => hg _)
      · exact hg (e r)
    let U : Fin s → O → ℝ := fun r y => Real.sqrt (W r y)
    have hUpos : ∀ r y, 0 < U r y := fun r y => Real.sqrt_pos.mpr (hpos (e r) y)
    have hUsm : ∀ r, Smooth p (U r) :=
      fun r y => (hWsm r y).sqrt (ne_of_gt (by simpa [retract_val] using hpos (e r) y))
    refine ⟨U, hUpos, hUsm, fun y t => ?_⟩
    unfold metric
    have hterm : ∀ r : Fin s,
        (match c r with | none => 1 | some i => U i y ^ 2) *
          (partialD p (repT t 0) (Z r) y * partialD p (repT t 1) (Z r) y) =
          invBasis (fun u => g u y) (e r) *
            (coeffLinear (e r) (repT t 0) * coeffLinear (e r) (repT t 1)) := by
      intro r
      simp only [c, Z, partialD_slotLinear hO p, U, Real.sq_sqrt (le_of_lt (hpos (e r) y)), W]
    rw [Finset.sum_congr rfl fun r _ => hterm r]
    rw [Fintype.sum_equiv e _ (fun u => invBasis (fun t' => g t' y) u *
      (coeffLinear u (repT t 0) * coeffLinear u (repT t 1))) (fun _ => rfl),
      invBasis_reconstruct, repT_slotOf]

/-- **Single Positive Conformally Flat Summand (`a = 1, d = n`):**
Every conformally flat smooth Riemannian metric `exp(2 φ(y)) * δ_{ij}` on `O ⊂ ℝ^n` is realized
globally by a SINGLE positive conformally flat summand (`a = 1, q_0 = n`, `U 0 y = exp(φ y) > 0`,
`Z i y = y_i`), with total count `a + d = n + 1` (strictly below `symDim n 2` for every `n ≥ 3`). -/
theorem gromov75_conformally_flat_realization (hO : IsOpen O) (p : O) (φ : O → ℝ) (hφ : Smooth p φ) :
    let c : Assignment 1 n := fun _ => some 0
    ∃ (U : Fin 1 → O → ℝ) (Z : Fin n → O → ℝ),
      (∀ y, 0 < U 0 y) ∧ (∀ i, Smooth p (U i)) ∧ (∀ r, Smooth p (Z r)) ∧
      ∀ y t, metric c p (fun i u => U i u ^ 2) Z y t =
        if repT t 0 = repT t 1 then Real.exp (2 * φ y) else 0 := by
  intro c
  let U : Fin 1 → O → ℝ := fun _ y => Real.exp (φ y)
  let Z : Fin n → O → ℝ := fun r y => (y : Space n) r
  have hU : ∀ i, Smooth p (U i) := fun _ y => (hφ y).exp
  have hZ : ∀ r, Smooth p (Z r) := fun r => smooth_coord hO p r
  refine ⟨U, Z, fun y => Real.exp_pos (φ y), hU, hZ, fun y t => ?_⟩
  unfold metric
  have hsq : Real.exp (φ y) ^ 2 = Real.exp (2 * φ y) := by
    rw [sq, ← Real.exp_add, two_mul]
  simp only [c, U, Z, hsq, partialD_coord hO p]
  by_cases h01 : repT t 0 = repT t 1
  · simp only [h01, ↓reduceIte]
    rw [Finset.sum_eq_single (repT t 1)]
    · simp
    · intro r _ hr; simp [Ne.symm hr]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · simp only [h01, ↓reduceIte]
    refine Finset.sum_eq_zero fun r _ => ?_
    by_cases hr0 : repT t 0 = r
    · subst hr0; simp [Ne.symm h01]
    · simp [hr0]

end SmoothJets

end Wave3.Pullbacks
