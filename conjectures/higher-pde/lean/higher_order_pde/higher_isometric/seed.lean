module

public import higher_order_pde.defs.higher_isometric
public import higher_order_pde.engine.poly_pencil
public import higher_order_pde.engine.bridge
public import higher_order_pde.waring.algebra
public import higher_order_pde.higher_isometric.lower
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Order.PiLex
public import Mathlib.Order.Prod.Lex.Basic

@[expose] public section

/-! Sharp universal polynomial multiplier seed for Gromov Items 73–74 (`l = 2` higher isometric
immersions `Ψ₂(f) = (g(f), K⁺(f))`):
for EVERY `n ≥ 1` and EVERY `q > qThreshold n = s_{n,2} + s_{n,4}`, there exists a nonzero
universal polynomial multiplier `b ∈ idealPsi2 n q` (`b ≠ 0`).

Proof structure:
1. Formal adjoint rows `F_Psi2 n q r : RowT n q (Slot2 n)` with exact transpose identity
   `adjT P s h (F_Psi2 n q r) = linPsi2_op P s (Pi.single r (-h))`.
2. Exact binomial identity `times_spike` for `times f (spike γ) a`, unconditional shifted-spike
   identities `times_delta1_spike` / `times_delta2_spike`, and exact multivariate polynomial
   representation `choosePoly ν` of `chooseMI μ ν` with invariant leading monomial under `shiftPoly`.
3. Multivariate Schwartz–Zippel bound `schwartz_zippel_box` on `Box n s`.
4. Exact order-`(4 - d)` leading-symbol extraction `polyDelta` (`d ∈ {0, 1, 2}`): for EVERY
   `e : Density2 n s` with `valueMap2 e ≠ 0`, `finrank (range (revPsi2 e)) ≥ s^n - 4 * s^(n - 1)`.
5. Box gap `qThreshold n * (side2 n + 2)^n < q * ((side2 n)^n - 4 * (side2 n)^(n - 1))` for all
   `q > qThreshold n`, feeding directly into `Engine.seed_of_codim` and lifting via `rowT_ext` to
   `higher_isometric_universal_seed`! -/

set_option autoImplicit false
noncomputable section

open scoped BigOperators
open MvPolynomial Module Matrix
open Gromov Gromov.Jets Gromov.Universal
open HigherOrderPDE HigherOrderPDE.Engine HigherOrderPDE.Waring

namespace HigherOrderPDE.HigherIsometric

/-! ### 1. Formal Adjoint Rows `F_Psi2` and Exact Linearized Operator `linPsi2_op` -/

section FormalAdjoint

variable {n q : ℕ}

/-- Second-order Gram contribution to `F_Psi2` for a single 4-tuple `J : Fin 4 → Fin n`. -/
def gramRow (t4 : SymSlotP n 4) (r : Fin q) (J : Fin 4 → Fin n) : RowT n q (Slot2 n) :=
  nextT q (J 2) (nextT q (J 3)
    (Finsupp.single (.inr t4, 0) (MvPolynomial.X (r, unitMI (J 0) + unitMI (J 1))))) +
  nextT q (J 0) (nextT q (J 1)
    (Finsupp.single (.inr t4, 0) (MvPolynomial.X (r, unitMI (J 2) + unitMI (J 3)))))

/-- Formal adjoint rows `F_Psi2 n q r : RowT n q (Slot2 n)` for `linPsi2`.
Notice the negative sign `-1 / 3` on the 2nd-order terms: `adjT_next` flips sign once per
`nextT`, so applying `adjT` twice introduces `+1`, matching `-h` in `right_inverseT`! -/
def F_Psi2 (n q : ℕ) (r : Fin q) : RowT n q (Slot2 n) :=
  (∑ t2 : SymSlotP n 2,
    (nextT q (repT t2 1) (Finsupp.single (.inl t2, 0) (U r (repT t2 0))) +
     nextT q (repT t2 0) (Finsupp.single (.inl t2, 0) (U r (repT t2 1))))) +
  (MvPolynomial.C (-(1 / 3 : ℝ)) : RingX n q) •
    (∑ t4 : SymSlotP n 4,
      let I := repT t4
      gramRow t4 r I +
      gramRow t4 r ![I 0, I 2, I 1, I 3] +
      gramRow t4 r ![I 0, I 3, I 1, I 2])

/-- Multiplier ideal of the Gromov `l = 2` system `Ψ₂`. -/
def idealPsi2 (n q : ℕ) : Ideal (RingX n q) :=
  idealT (F_Psi2 n q)

section RealizationOp

variable {S : Type} [CommRing S] [Algebra ℝ S]

/-- Abstract realization-level linearized Gram 4-tensor on a 4-tuple `J`. -/
def linGram2_op (P : Realization n q S) (J : Fin 4 → Fin n) (u : Fin q → S) : S :=
  ∑ r : Fin q,
    (P.ev (MvPolynomial.X (r, unitMI (J 0) + unitMI (J 1))) * P.D (J 2) (P.D (J 3) (u r)) +
     P.ev (MvPolynomial.X (r, unitMI (J 2) + unitMI (J 3))) * P.D (J 0) (P.D (J 1) (u r)))

/-- Abstract realization-level linearized `Ψ₂` operator indexed by `Slot2 n`. -/
def linPsi2_op (P : Realization n q S) (s : Slot2 n) : (Fin q → S) →+ S where
  toFun u :=
    match s with
    | .inl t2 =>
      ∑ r : Fin q,
        (P.ev (U r (repT t2 0)) * P.D (repT t2 1) (u r) +
         P.ev (U r (repT t2 1)) * P.D (repT t2 0) (u r))
    | .inr t4 =>
      let I := repT t4
      (1 / 3 : ℝ) •
        (linGram2_op P I u +
         linGram2_op P ![I 0, I 2, I 1, I 3] u +
         linGram2_op P ![I 0, I 3, I 1, I 2] u)
  map_zero' := by
    cases s with
    | inl t2 => simp
    | inr t4 => simp [linGram2_op]
  map_add' u v := by
    cases s with
    | inl t2 =>
      simp only [Pi.add_apply, map_add, mul_add, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun _ _ => by ring
    | inr t4 =>
      have hG (J : Fin 4 → Fin n) :
          linGram2_op P J (u + v) = linGram2_op P J u + linGram2_op P J v := by
        simp only [linGram2_op, Pi.add_apply, map_add, mul_add, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun _ _ => by ring
      dsimp only
      rw [hG, hG, hG, ← smul_add]
      congr 1
      ring

private lemma adjT_gramRow (P : Realization n q S) (s : Slot2 n) (h : S)
    (t4 : SymSlotP n 4) (r : Fin q) (J : Fin 4 → Fin n) :
    adjT P s h (gramRow t4 r J) =
      if (.inr t4 : Slot2 n) = s then
        -(P.ev (MvPolynomial.X (r, unitMI (J 0) + unitMI (J 1))) * P.D (J 2) (P.D (J 3) (-h)) +
          P.ev (MvPolynomial.X (r, unitMI (J 2) + unitMI (J 3))) * P.D (J 0) (P.D (J 1) (-h)))
      else 0 := by
  unfold gramRow
  rw [map_add, adjT_next, adjT_next, adjT_single, adjT_next, adjT_next, adjT_single]
  by_cases hs : (.inr t4 : Slot2 n) = s
  · simp only [hs, ↓reduceIte, P.signed_zero, map_neg, neg_neg,
      P.commute (J 3) (J 2) h, P.commute (J 1) (J 0) h]
    ring
  · simp [hs]

/-- Exact formal-adjoint identity `adjT P s h (F_Psi2 n q r) = linPsi2_op P s (Pi.single r (-h))`! -/
theorem adjT_F_Psi2 (P : Realization n q S) (s : Slot2 n) (h : S) (r : Fin q) :
    adjT P s h (F_Psi2 n q r) = linPsi2_op P s (Pi.single r (-h)) := by
  unfold F_Psi2
  rw [map_add, map_sum, adjT_scale, map_sum]
  cases s with
  | inl t2 =>
    have h4 : (∑ t4 : SymSlotP n 4,
        adjT P (.inl t2) (P.ev (MvPolynomial.C (-(1 / 3 : ℝ))) * h)
          (gramRow t4 r (repT t4) + gramRow t4 r ![repT t4 0, repT t4 2, repT t4 1, repT t4 3] +
            gramRow t4 r ![repT t4 0, repT t4 3, repT t4 1, repT t4 2])) = 0 := by
      refine Finset.sum_eq_zero fun t4 _ => ?_
      rw [map_add, map_add, adjT_gramRow, adjT_gramRow, adjT_gramRow]
      simp
    rw [h4, add_zero]
    rw [Finset.sum_eq_single_of_mem t2 (Finset.mem_univ _)]
    · rw [map_add, adjT_next, adjT_single, adjT_next, adjT_single]
      simp only [↓reduceIte, P.signed_zero]
      change _ = ∑ r' : Fin q,
        (P.ev (U r' (repT t2 0)) * P.D (repT t2 1) ((Pi.single r (-h) : Fin q → S) r') +
         P.ev (U r' (repT t2 1)) * P.D (repT t2 0) ((Pi.single r (-h) : Fin q → S) r'))
      rw [Finset.sum_eq_single_of_mem r (Finset.mem_univ _)]
      · simp [map_neg]
      · intro r' _ hr'; simp [hr']
    · intro t2' _ hne
      rw [map_add, adjT_next, adjT_single, adjT_next, adjT_single]
      have hne' : (.inl t2' : Slot2 n) ≠ .inl t2 := fun e => hne (Sum.inl.inj e)
      simp [hne']
  | inr t4 =>
    have h2 : (∑ t2 : SymSlotP n 2,
        adjT P (Sum.inr t4) h
          (nextT q (repT t2 1) (Finsupp.single (Sum.inl t2, 0) (U r (repT t2 0))) +
           nextT q (repT t2 0) (Finsupp.single (Sum.inl t2, 0) (U r (repT t2 1))))) = 0 := by
      refine Finset.sum_eq_zero fun t2 _ => ?_
      rw [map_add, adjT_next, adjT_single, adjT_next, adjT_single]
      simp
    rw [h2, zero_add]
    rw [Finset.sum_eq_single_of_mem t4 (Finset.mem_univ _)]
    · rw [map_add, map_add, adjT_gramRow, adjT_gramRow, adjT_gramRow]
      simp only [↓reduceIte]
      have hC : P.ev (MvPolynomial.C (-(1 / 3 : ℝ))) = algebraMap ℝ S (-(1 / 3 : ℝ)) :=
        P.ev.commutes _
      have hD_smul (i j : Fin n) (x : S) :
          P.D i (P.D j (-(algebraMap ℝ S (-(1 / 3 : ℝ)) * x))) =
            (-(1 / 3 : ℝ)) • P.D i (P.D j (-x)) := by
        rw [← Algebra.smul_def, ← smul_neg]
        have hd (k : Fin n) (y : S) : P.D k ((-(1 / 3 : ℝ)) • y) = (-(1 / 3 : ℝ)) • P.D k y := by
          rw [Algebra.smul_def, Derivation.leibniz, (P.D k).map_algebraMap, smul_zero, add_zero,
            smul_eq_mul, ← Algebra.smul_def]
        rw [hd j, hd i]
      have hlinG (J : Fin 4 → Fin n) :
          linGram2_op P J (Pi.single r (-h)) =
            P.ev (MvPolynomial.X (r, unitMI (J 0) + unitMI (J 1))) * P.D (J 2) (P.D (J 3) (-h)) +
            P.ev (MvPolynomial.X (r, unitMI (J 2) + unitMI (J 3))) * P.D (J 0) (P.D (J 1) (-h)) := by
        unfold linGram2_op
        rw [Finset.sum_eq_single_of_mem r (Finset.mem_univ _)]
        · simp
        · intro r' _ hr'; simp [hr']
      change _ = (1 / 3 : ℝ) •
        (linGram2_op P (repT t4) (Pi.single r (-h)) +
         linGram2_op P ![repT t4 0, repT t4 2, repT t4 1, repT t4 3] (Pi.single r (-h)) +
         linGram2_op P ![repT t4 0, repT t4 3, repT t4 1, repT t4 2] (Pi.single r (-h)))
      rw [hC, hlinG, hlinG, hlinG]
      simp only [hD_smul, mul_smul_comm, ← smul_add, ← neg_add, ← smul_neg, neg_smul,
        mul_neg, neg_neg]
    · intro t4' _ hne
      rw [map_add, map_add, adjT_gramRow, adjT_gramRow, adjT_gramRow]
      have hne' : (.inr t4' : Slot2 n) ≠ .inr t4 := fun e => hne (Sum.inr.inj e)
      simp [hne']

end RealizationOp

end FormalAdjoint

/-! ### 2. Exact Binomial Spike Expansion & Multivariate Polynomial Representation -/

section BinomialAndPolynomials

variable {n : ℕ}

/-- Multi-index binomial coefficient `∏_i C(a i, b i)`. -/
def chooseMI (a b : MI n) : ℕ :=
  ∏ i : Fin n, Nat.choose (a i) (b i)

/-- Indicator scalar jet supported at a single multi-index `γ`. -/
def spikeMI (γ : MI n) : Scalar n ℝ :=
  fun δ => if δ = γ then 1 else 0

lemma chooseMI_zero_right (a : MI n) : chooseMI a 0 = 1 := by
  simp [chooseMI]

lemma chooseMI_eq_zero_of_not_le {a b : MI n} (h : ¬ b ≤ a) : chooseMI a b = 0 := by
  have hex : ∃ i : Fin n, a i < b i := by
    by_contra hall; push Not at hall; exact h hall
  obtain ⟨i, hi⟩ := hex
  exact Finset.prod_eq_zero (Finset.mem_univ i) (Nat.choose_eq_zero_of_lt hi)

lemma deg_unitMI (i : Fin n) : deg (unitMI i) = 1 := by
  have h := deg_step (0 : MI n) i
  simpa [deg] using h

lemma times_zero_fun (f : Scalar n ℝ) (a : MI n) :
    times f (0 : Scalar n ℝ) a = 0 := by
  simpa using times_scale f (0 : Scalar n ℝ) 0 a

/-- Exact closed form of `times f (spikeMI γ) a` for ALL `f, a, γ`! -/
theorem times_spike (f : Scalar n ℝ) (a γ : MI n) :
    times f (spikeMI γ) a =
      if γ ≤ a then (chooseMI a (a - γ) : ℝ) * f (a - γ) else 0 := by
  induction a using mi_induction generalizing f γ with
  | base =>
    rw [times_zero]
    unfold spikeMI
    by_cases hγ : γ = 0
    · subst hγ
      have h0 : (0 : MI n) - 0 = 0 := funext fun _ => rfl
      simp only [le_refl, ↓reduceIte, h0, chooseMI_zero_right, Nat.cast_one, one_mul, mul_one]
    · have hnot : ¬ γ ≤ (0 : MI n) := fun hle => hγ (funext fun i => Nat.eq_zero_of_le_zero (hle i))
      have h0 : (0 : MI n) ≠ γ := fun h => hγ h.symm
      simp [hnot, h0]
  | step a i ih =>
    rw [times_next, ih (delta i f) γ]
    have hdelta_spike :
        delta i (spikeMI γ) =
          if 0 < γ i then spikeMI (fun j => if j = i then γ i - 1 else γ j) else 0 := by
      funext δ
      by_cases hpos : 0 < γ i
      · simp only [hpos, ↓reduceIte, delta, spikeMI]
        have hiff : δ + unitMI i = γ ↔ δ = fun j => if j = i then γ i - 1 else γ j := by
          constructor
          · intro h; funext j; have hj := congrFun h j
            simp only [Pi.add_apply, unitMI] at hj
            by_cases hji : j = i
            · subst hji; simp only [↓reduceIte] at hj ⊢; omega
            · simp only [hji, ↓reduceIte, add_zero] at hj ⊢; exact hj
          · intro h; funext j; have hj := congrFun h j
            simp only [Pi.add_apply, unitMI]
            by_cases hji : j = i
            · subst hji; simp only [↓reduceIte] at hj ⊢; omega
            · simp only [hji, ↓reduceIte, add_zero] at hj ⊢; exact hj
        simp [hiff]
      · simp only [hpos, ↓reduceIte, delta, spikeMI, Pi.zero_apply]
        have hne : δ + unitMI i ≠ γ := by
          intro h; have hi := congrFun h i
          simp only [Pi.add_apply, unitMI, ↓reduceIte] at hi; omega
        simp [hne]
    rw [hdelta_spike]
    let γ' : MI n := fun j => if j = i then γ i - 1 else γ j
    have h2nd :
        times f (if 0 < γ i then spikeMI γ' else 0) a =
          if 0 < γ i ∧ γ' ≤ a then (chooseMI a (a - γ') : ℝ) * f (a - γ') else 0 := by
      by_cases hpos : 0 < γ i
      · simp only [hpos, ↓reduceIte, true_and]
        exact ih f γ'
      · simp [hpos, times_zero_fun]
    rw [h2nd]
    by_cases hle : γ ≤ a + unitMI i
    · simp only [hle, ↓reduceIte]
      have hother (j : Fin n) (hji : j ≠ i) : γ j ≤ a j := by
        have hj : γ j ≤ (a + unitMI i) j := hle j
        simp only [Pi.add_apply, unitMI, hji, ↓reduceIte, add_zero] at hj; exact hj
      have hi_le : γ i ≤ a i + 1 := by
        have hi : γ i ≤ (a + unitMI i) i := hle i
        simp only [Pi.add_apply, unitMI, ↓reduceIte] at hi; exact hi
      have hchoose_other (b : MI n) (hb : ∀ j, j ≠ i → b j = (a + unitMI i - γ) j) :
          (∏ j ∈ Finset.univ.erase i, Nat.choose (a j) (b j)) =
            ∏ j ∈ Finset.univ.erase i, Nat.choose ((a + unitMI i) j) ((a + unitMI i - γ) j) := by
        refine Finset.prod_congr rfl fun j hj => ?_
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        simp [unitMI, hji, hb j hji]
      by_cases htop : γ i = a i + 1
      · -- `γ i = a i + 1`: `¬ γ ≤ a`, `0 < γ i`, `γ' ≤ a`, `a - γ' = a + unitMI i - γ`.
        have hnot1 : ¬ γ ≤ a := fun h => by
          have hi : γ i ≤ a i := h i; omega
        have hpos : 0 < γ i := by omega
        have hle' : γ' ≤ a := fun j => by
          change γ' j ≤ a j
          by_cases hji : j = i
          · subst hji; simp only [γ', ↓reduceIte]; omega
          · simpa [γ', hji] using hother j hji
        have hsub : a - γ' = a + unitMI i - γ := funext fun j => by
          simp only [Pi.sub_apply, Pi.add_apply, γ', unitMI]
          by_cases hji : j = i
          · subst hji; simp only [↓reduceIte]; omega
          · simp [hji]
        simp only [hnot1, ↓reduceIte, zero_add, hpos, hle', and_self, hsub]
        congr 1
        norm_cast
        unfold chooseMI
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        rw [hchoose_other (a + unitMI i - γ) (fun _ _ => rfl)]
        congr 1
        have hbi : (a + unitMI i - γ) i = 0 := by simp only [Pi.sub_apply, Pi.add_apply, unitMI, ↓reduceIte]; omega
        rw [hbi, Nat.choose_zero_right, Nat.choose_zero_right]
      · -- `γ i ≤ a i`, so `γ ≤ a`!
        have hle1 : γ ≤ a := fun j => by
          change γ j ≤ a j
          by_cases hji : j = i
          · rw [hji]; omega
          · exact hother j hji
        have hsub1 : (a - γ) + unitMI i = a + unitMI i - γ := funext fun j => by
          simp only [Pi.sub_apply, Pi.add_apply, unitMI]
          by_cases hji : j = i
          · rw [hji]; simp only [↓reduceIte]; omega
          · simp [hji]
        have hdelta_f : delta i f (a - γ) = f (a + unitMI i - γ) := by
          unfold delta; rw [hsub1]
        by_cases hbot : γ i = 0
        · -- `γ i = 0`: second term vanishes, `choose (a i + 1) (a i + 1) = 1 = choose (a i) (a i)`!
          simp only [hle1, ↓reduceIte, hdelta_f, hbot, lt_irrefl, false_and, add_zero]
          congr 1
          norm_cast
          unfold chooseMI
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
              ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
          rw [hchoose_other (a - γ) (fun j hji => by simp [unitMI, hji])]
          congr 1
          have h1 : (a - γ) i = a i := by simp [hbot]
          have h2 : (a + unitMI i) i = a i + 1 := by simp [unitMI]
          have h3 : (a + unitMI i - γ) i = a i + 1 := by simp [unitMI, hbot]
          rw [h1, h2, h3, Nat.choose_self, Nat.choose_self]
        · -- `0 < γ i ≤ a i`: Pascal's identity!
          have hpos : 0 < γ i := by omega
          have hle' : γ' ≤ a := fun j => by
            change γ' j ≤ a j
            by_cases hji : j = i
            · rw [hji]; simp only [γ', ↓reduceIte]; omega
            · simpa [γ', hji] using hother j hji
          have hsub' : a - γ' = a + unitMI i - γ := funext fun j => by
            simp only [Pi.sub_apply, Pi.add_apply, γ', unitMI]
            by_cases hji : j = i
            · rw [hji]; simp only [↓reduceIte]; omega
            · simp [hji]
          simp only [hle1, ↓reduceIte, hdelta_f, hpos, hle', and_self, hsub']
          rw [← add_mul]
          congr 1
          norm_cast
          unfold chooseMI
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
              ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
              ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
          rw [hchoose_other (a - γ) (fun j hji => by simp [unitMI, hji]),
              hchoose_other (a + unitMI i - γ) (fun _ _ => rfl), ← add_mul]
          congr 1
          have h1 : (a + unitMI i) i = a i + 1 := by simp [unitMI]
          have h2 : (a + unitMI i - γ) i = (a - γ) i + 1 := by
            simp only [Pi.sub_apply, Pi.add_apply, unitMI, ↓reduceIte]; omega
          rw [h1, h2, Nat.choose_succ_succ]
    · -- `¬ γ ≤ a + unitMI i`: both terms vanish!
      have hnot1 : ¬ γ ≤ a := fun h => hle fun j => by
        change γ j ≤ (a + unitMI i) j
        have hj : γ j ≤ a j := h j
        simp only [Pi.add_apply]; omega
      have hnot2 : ¬ (0 < γ i ∧ γ' ≤ a) := by
        rintro ⟨hpos, hle'⟩
        apply hle
        intro j
        change γ j ≤ (a + unitMI i) j
        by_cases hji : j = i
        · rw [hji]
          have hi : γ' i ≤ a i := hle' i
          simp only [γ', Pi.add_apply, unitMI, ↓reduceIte] at hi ⊢; omega
        · have hj : γ' j ≤ a j := hle' j
          simp only [γ', Pi.add_apply, unitMI, hji, ↓reduceIte, add_zero] at hj ⊢; exact hj
      simp [hle, hnot1, hnot2]

/-- Unconditional exact formula for `times f (delta u (spikeMI γ)) μ` whenever `μ + e_u = γ + ν`! -/
lemma times_delta1_spike (f : Scalar n ℝ) (μ : MI n) (u : Fin n) (γ ν : MI n)
    (heq : ∀ k, μ k + unitMI u k = γ k + ν k) :
    times f (delta u (spikeMI γ)) μ = (chooseMI μ ν : ℝ) * f ν := by
  by_cases hu : unitMI u ≤ γ
  · have hd : delta u (spikeMI γ) = spikeMI (γ - unitMI u) := by
      funext δ; unfold delta spikeMI
      have hiff : δ + unitMI u = γ ↔ δ = γ - unitMI u := by
        constructor
        · intro h; funext k
          have hk := congrFun h k
          have huk : unitMI u k ≤ γ k := hu k
          simp only [Pi.add_apply, Pi.sub_apply] at hk ⊢; omega
        · intro h; funext k
          have hk := congrFun h k
          have huk : unitMI u k ≤ γ k := hu k
          simp only [Pi.add_apply, Pi.sub_apply] at hk ⊢; omega
      simp [hiff]
    rw [hd, times_spike]
    have hle : γ - unitMI u ≤ μ := fun k => by
      change (γ - unitMI u) k ≤ μ k
      have h1 := heq k; have h2 : unitMI u k ≤ γ k := hu k
      simp only [Pi.sub_apply]; omega
    have hsub : μ - (γ - unitMI u) = ν := funext fun k => by
      have h1 := heq k; have h2 : unitMI u k ≤ γ k := hu k
      simp only [Pi.sub_apply]; omega
    simp [hle, hsub]
  · have hd : delta u (spikeMI γ) = 0 := by
      funext δ; unfold delta spikeMI
      have hne : δ + unitMI u ≠ γ := fun h => hu fun k => by
        change unitMI u k ≤ γ k
        have hk := congrFun h k; simp only [Pi.add_apply] at hk; omega
      simp [hne]
    have hnot : ¬ ν ≤ μ := fun h => hu fun k => by
      change unitMI u k ≤ γ k
      have h1 := heq k; have h2 : ν k ≤ μ k := h k; omega
    rw [hd, times_zero_fun, chooseMI_eq_zero_of_not_le hnot, Nat.cast_zero, zero_mul]

/-- Unconditional exact formula for `times f (delta u (delta v (spikeMI γ))) μ` whenever
`μ + e_u + e_v = γ + ν`! -/
lemma times_delta2_spike (f : Scalar n ℝ) (μ : MI n) (u v : Fin n) (γ ν : MI n)
    (heq : ∀ k, μ k + (unitMI u + unitMI v) k = γ k + ν k) :
    times f (delta u (delta v (spikeMI γ))) μ = (chooseMI μ ν : ℝ) * f ν := by
  by_cases huv : unitMI u + unitMI v ≤ γ
  · have hd : delta u (delta v (spikeMI γ)) = spikeMI (γ - (unitMI u + unitMI v)) := by
      funext δ; unfold delta spikeMI
      have hiff : δ + unitMI u + unitMI v = γ ↔ δ = γ - (unitMI u + unitMI v) := by
        constructor
        · intro h; funext k
          have hk := congrFun h k
          have huvk : (unitMI u + unitMI v) k ≤ γ k := huv k
          simp only [Pi.add_apply, Pi.sub_apply] at hk huvk ⊢; omega
        · intro h; funext k
          have hk := congrFun h k
          have huvk : (unitMI u + unitMI v) k ≤ γ k := huv k
          simp only [Pi.add_apply, Pi.sub_apply] at hk huvk ⊢; omega
      simp only [hiff]
    rw [hd, times_spike]
    have hle : γ - (unitMI u + unitMI v) ≤ μ := fun k => by
      change (γ - (unitMI u + unitMI v)) k ≤ μ k
      have h1 := heq k; have h2 : (unitMI u + unitMI v) k ≤ γ k := huv k
      simp only [Pi.sub_apply]; omega
    have hsub : μ - (γ - (unitMI u + unitMI v)) = ν := funext fun k => by
      have h1 := heq k; have h2 : (unitMI u + unitMI v) k ≤ γ k := huv k
      simp only [Pi.sub_apply]; omega
    simp [hle, hsub]
  · have hd : delta u (delta v (spikeMI γ)) = 0 := by
      funext δ; unfold delta spikeMI
      have hne : δ + unitMI u + unitMI v ≠ γ := fun h => huv fun k => by
        change (unitMI u + unitMI v) k ≤ γ k
        have hk := congrFun h k; simp only [Pi.add_apply] at hk ⊢; omega
      simp [hne]
    have hnot : ¬ ν ≤ μ := fun h => huv fun k => by
      change (unitMI u + unitMI v) k ≤ γ k
      have h1 := heq k; have h2 : ν k ≤ μ k := h k; omega
    rw [hd, times_zero_fun, chooseMI_eq_zero_of_not_le hnot, Nat.cast_zero, zero_mul]

/-- If `deg μ + 1 < deg γ`, then `times f (delta u (spikeMI γ)) μ = 0`. -/
lemma times_delta1_spike_eq_zero_of_deg_lt (f : Scalar n ℝ) (μ : MI n) (u : Fin n) (γ : MI n)
    (h : deg μ + 1 < deg γ) : times f (delta u (spikeMI γ)) μ = 0 := by
  apply times_local
  intro b hb
  unfold delta spikeMI
  have hne : b + unitMI u ≠ γ := by
    intro heq
    have hdeg := congrArg deg heq
    rw [deg_step] at hdeg
    have hble : deg b ≤ deg μ := Finset.sum_le_sum fun i _ => hb i
    omega
  simp [hne]

/-- If `deg μ + 2 < deg γ + d` and `f` vanishes on all `ν` of degree `< d`, then
`times f (delta u (delta v (spikeMI γ))) μ = 0`. -/
lemma times_delta2_spike_eq_zero_of_deg_lt (f : Scalar n ℝ) (d : ℕ)
    (hf : ∀ ν : MI n, deg ν < d → f ν = 0)
    (μ : MI n) (u v : Fin n) (γ : MI n) (h : deg μ + 2 < deg γ + d) :
    times f (delta u (delta v (spikeMI γ))) μ = 0 := by
  by_cases huv : unitMI u + unitMI v ≤ γ
  · have hd : delta u (delta v (spikeMI γ)) = spikeMI (γ - (unitMI u + unitMI v)) := by
      funext δ; unfold delta spikeMI
      have hiff : δ + unitMI u + unitMI v = γ ↔ δ = γ - (unitMI u + unitMI v) := by
        constructor
        · intro e; funext k
          have hk := congrFun e k
          have huvk : (unitMI u + unitMI v) k ≤ γ k := huv k
          simp only [Pi.add_apply, Pi.sub_apply] at hk huvk ⊢; omega
        · intro e; funext k
          have hk := congrFun e k
          have huvk : (unitMI u + unitMI v) k ≤ γ k := huv k
          simp only [Pi.add_apply, Pi.sub_apply] at hk huvk ⊢; omega
      simp only [hiff]
    rw [hd, times_spike]
    split_ifs with hle
    · have hdeg_sub : deg (μ - (γ - (unitMI u + unitMI v))) < d := by
        have h1 : deg (μ - (γ - (unitMI u + unitMI v))) + deg (γ - (unitMI u + unitMI v)) = deg μ := by
          unfold deg; rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => Nat.sub_add_cancel (hle k)
        have h2 : deg (γ - (unitMI u + unitMI v)) + 2 = deg γ := by
          have h2' : deg (γ - (unitMI u + unitMI v)) + deg (unitMI u + unitMI v) = deg γ := by
            unfold deg; rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ => Nat.sub_add_cancel (huv k)
          rw [deg_add, deg_unitMI, deg_unitMI] at h2'
          exact h2'
        omega
      rw [hf _ hdeg_sub, mul_zero]
    · rfl
  · have hd : delta u (delta v (spikeMI γ)) = 0 := by
      funext δ; unfold delta spikeMI
      have hne : δ + unitMI u + unitMI v ≠ γ := fun e => huv fun k => by
        change (unitMI u + unitMI v) k ≤ γ k
        have hk := congrFun e k; simp only [Pi.add_apply] at hk ⊢; omega
      simp [hne]
    rw [hd, times_zero_fun]

/-- Falling factorial polynomial `X (X - 1) ⋯ (X - (k - 1))`. -/
def fallingPoly : ℕ → MvPolynomial (Fin n) ℝ → MvPolynomial (Fin n) ℝ
  | 0, _ => 1
  | m + 1, P => fallingPoly m P * (P - MvPolynomial.C (m : ℝ))

lemma fallingPoly_eval (k : ℕ) (P : MvPolynomial (Fin n) ℝ) (m : ℕ) (x : Fin n → ℝ)
    (hP : P.eval x = (m : ℝ)) :
    (fallingPoly k P).eval x = (Nat.descFactorial m k : ℝ) := by
  induction k with
  | zero => simp [fallingPoly]
  | succ k ih =>
    rw [fallingPoly, map_mul, ih, map_sub, hP, MvPolynomial.eval_C, Nat.descFactorial_succ]
    by_cases h : k ≤ m
    · rw [Nat.cast_mul, Nat.cast_sub h]; ring
    · have h0 : Nat.descFactorial m k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      rw [h0]; simp

lemma fallingPoly_totalDegree_le (k : ℕ) (P : MvPolynomial (Fin n) ℝ) (hP : P.totalDegree ≤ 1) :
    (fallingPoly k P).totalDegree ≤ k := by
  induction k with
  | zero => simp [fallingPoly]
  | succ k ih =>
    rw [fallingPoly]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have hsub : (P - MvPolynomial.C (k : ℝ)).totalDegree ≤ 1 := by
      rw [sub_eq_add_neg]
      exact (MvPolynomial.totalDegree_add _ _).trans
        (max_le hP (by rw [MvPolynomial.totalDegree_neg, MvPolynomial.totalDegree_C]; omega))
    omega

/-- Exact multivariate polynomial representing `μ ↦ (chooseMI μ ν : ℝ)` on ALL `μ : MI n`! -/
def choosePoly (ν : MI n) : MvPolynomial (Fin n) ℝ :=
  ∏ i : Fin n, MvPolynomial.C ((Nat.factorial (ν i) : ℝ)⁻¹) * fallingPoly (ν i) (MvPolynomial.X i)

lemma choosePoly_eval (ν μ : MI n) :
    (choosePoly ν).eval (fun i => (μ i : ℝ)) = (chooseMI μ ν : ℝ) := by
  unfold choosePoly chooseMI
  rw [map_prod, Nat.cast_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_mul, MvPolynomial.eval_C, fallingPoly_eval _ _ (μ i) _ (MvPolynomial.eval_X i),
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  have hfac : (Nat.factorial (ν i) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hfac]

lemma choosePoly_totalDegree_le (ν : MI n) : (choosePoly ν).totalDegree ≤ deg ν := by
  unfold choosePoly deg
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  exact fallingPoly_totalDegree_le _ _ (by rw [MvPolynomial.totalDegree_X])

/-- Finsupp corresponding to a multi-index `ν : MI n`. -/
def finsuppOfMI (ν : MI n) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ν

@[simp] lemma finsuppOfMI_apply (ν : MI n) (i : Fin n) : finsuppOfMI ν i = ν i := rfl

lemma finsuppOfMI_sum (ν : MI n) : (finsuppOfMI ν).sum (fun _ e => e) = deg ν := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  rfl

/-- Shift `X_i ↦ X_i + C (a i : ℝ)` on `MvPolynomial (Fin n) ℝ`. -/
def shiftPoly (a : MI n) : MvPolynomial (Fin n) ℝ →ₐ[ℝ] MvPolynomial (Fin n) ℝ :=
  MvPolynomial.aeval fun i => MvPolynomial.X i + MvPolynomial.C (a i : ℝ)

lemma shiftPoly_eval (a : MI n) (P : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    (shiftPoly a P).eval x = P.eval (fun i => x i + (a i : ℝ)) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [shiftPoly]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp, shiftPoly, MvPolynomial.aeval_X, map_add,
      MvPolynomial.eval_X, MvPolynomial.eval_C, MvPolynomial.eval_X]

private lemma coeff_zero_eq (m : Fin n →₀ ℕ) : (0 : MvPolynomial (Fin n) ℝ).coeff m = 0 :=
  map_zero (MvPolynomial.lcoeff ℝ m)

private lemma coeff_add_eq (p q : MvPolynomial (Fin n) ℝ) (m : Fin n →₀ ℕ) :
    (p + q).coeff m = p.coeff m + q.coeff m :=
  map_add (MvPolynomial.lcoeff ℝ m) p q

private lemma coeff_sub_eq (p q : MvPolynomial (Fin n) ℝ) (m : Fin n →₀ ℕ) :
    (p - q).coeff m = p.coeff m - q.coeff m :=
  map_sub (MvPolynomial.lcoeff ℝ m) p q

lemma shiftPoly_totalDegree_le (a : MI n) (P : MvPolynomial (Fin n) ℝ) :
    (shiftPoly a P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun s hs => ?_
  have hsd : (s.sum fun _ e => e) ≤ P.totalDegree := MvPolynomial.le_totalDegree hs
  refine (?_ : (shiftPoly a (MvPolynomial.monomial s (P.coeff s))).totalDegree ≤
      s.sum fun _ e => e).trans hsd
  unfold shiftPoly
  rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod, map_prod, MvPolynomial.aeval_C]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.algebraMap_eq, MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  refine Finset.sum_le_sum fun i _ => ?_
  rw [map_pow]
  refine (MvPolynomial.totalDegree_pow _ _).trans ?_
  have hlin : (MvPolynomial.aeval (fun j => MvPolynomial.X j + MvPolynomial.C (a j : ℝ))
      (MvPolynomial.X i : MvPolynomial (Fin n) ℝ)).totalDegree ≤ 1 := by
    rw [MvPolynomial.aeval_X]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (by rw [MvPolynomial.totalDegree_X]) (by rw [MvPolynomial.totalDegree_C]; omega))
  calc s i * _ ≤ s i * 1 := Nat.mul_le_mul_left _ hlin
    _ = s i := mul_one _

/-- Shifting variables preserves the homogeneous top-degree coefficients! -/
lemma shiftPoly_coeff_top (a : MI n) (P : MvPolynomial (Fin n) ℝ) (d : ℕ)
    (hdeg : P.totalDegree ≤ d) (m : Fin n →₀ ℕ) (hm : (m.sum fun _ e => e) = d) :
    (shiftPoly a P).coeff m = P.coeff m := by
  -- Express `shiftPoly a (monomial s c)` as `monomial s c + lower-degree remainder`!
  have hmon_top (s : Fin n →₀ ℕ) (c : ℝ) (hs : (s.sum fun _ e => e) ≤ d) :
      (shiftPoly a (MvPolynomial.monomial s c)).coeff m = (MvPolynomial.monomial s c).coeff m := by
    by_cases hlt : (s.sum fun _ e => e) < d
    · have h1 : (MvPolynomial.monomial s c).coeff m = 0 := by
        rw [MvPolynomial.coeff_monomial]
        have hne : m ≠ s := fun e => by rw [← e, hm] at hlt; omega
        simp [hne]
      have h2 : (shiftPoly a (MvPolynomial.monomial s c)).coeff m = 0 := by
        apply MvPolynomial.coeff_eq_zero_of_totalDegree_lt
        refine (shiftPoly_totalDegree_le a _).trans_lt ?_
        have hml := MvPolynomial.totalDegree_monomial_le s c
        change ((MvPolynomial.monomial s) c).totalDegree ≤ s.sum fun _ e => e at hml
        have hm_sum : (∑ i ∈ m.support, m i) = d := hm
        have hs_sum : (s.sum fun _ e => e) < d := hlt
        omega
      rw [h1, h2]
    · have hseq : (s.sum fun _ e => e) = d := by omega
      -- Show `shiftPoly a (monomial s c) - monomial s c` has `totalDegree < d`!
      have hdiff_lt : ∀ (S : Finset (Fin n)),
          (∏ i ∈ S, (MvPolynomial.X i + MvPolynomial.C (a i : ℝ)) ^ s i -
           ∏ i ∈ S, (MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ s i).totalDegree <
            ∑ i ∈ S, s i ∨
          (∏ i ∈ S, (MvPolynomial.X i + MvPolynomial.C (a i : ℝ)) ^ s i -
           ∏ i ∈ S, (MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ s i) = 0 := by
        intro S
        induction S using Finset.induction_on with
        | empty => right; simp
        | insert i S hi ih =>
          rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
          have hpow_diff (k : ℕ) :
              ((MvPolynomial.X i + MvPolynomial.C (a i : ℝ)) ^ k -
                (MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ k).totalDegree < k ∨
              ((MvPolynomial.X i + MvPolynomial.C (a i : ℝ)) ^ k -
                (MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ k) = 0 := by
            induction k with
            | zero => right; simp
            | succ k ihk =>
              have hsplit :
                  (MvPolynomial.X i + MvPolynomial.C (a i : ℝ)) ^ (k + 1) - (MvPolynomial.X i) ^ (k + 1) =
                    ((MvPolynomial.X i + MvPolynomial.C (a i : ℝ)) ^ k - (MvPolynomial.X i) ^ k) *
                      (MvPolynomial.X i + MvPolynomial.C (a i : ℝ)) +
                    (MvPolynomial.X i) ^ k * MvPolynomial.C (a i : ℝ) := by ring
              rw [hsplit]
              have hlin : (MvPolynomial.X i + MvPolynomial.C (a i : ℝ)).totalDegree ≤ 1 :=
                (MvPolynomial.totalDegree_add _ _).trans
                  (max_le (by rw [MvPolynomial.totalDegree_X]) (by rw [MvPolynomial.totalDegree_C]; omega))
              have ht2 : ((MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ k *
                  MvPolynomial.C (a i : ℝ)).totalDegree ≤ k :=
                (MvPolynomial.totalDegree_mul _ _).trans (by
                  rw [MvPolynomial.totalDegree_C, add_zero]
                  exact (MvPolynomial.totalDegree_pow _ _).trans (by rw [MvPolynomial.totalDegree_X]; omega))
              left
              refine (MvPolynomial.totalDegree_add _ _).trans_lt (max_lt ?_ (by omega))
              rcases ihk with hlt' | h0'
              · exact (MvPolynomial.totalDegree_mul _ _).trans_lt (by omega)
              · rw [h0', zero_mul, MvPolynomial.totalDegree_zero]; omega
          let A1 := (MvPolynomial.X i + MvPolynomial.C (a i : ℝ)) ^ s i
          let B1 := (MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ s i
          let A2 := ∏ j ∈ S, (MvPolynomial.X j + MvPolynomial.C (a j : ℝ)) ^ s j
          let B2 := ∏ j ∈ S, (MvPolynomial.X j : MvPolynomial (Fin n) ℝ) ^ s j
          have hA1 : A1.totalDegree ≤ s i :=
            (MvPolynomial.totalDegree_pow _ _).trans (by
              have hlin : (MvPolynomial.X i + MvPolynomial.C (a i : ℝ)).totalDegree ≤ 1 :=
                (MvPolynomial.totalDegree_add _ _).trans
                  (max_le (by rw [MvPolynomial.totalDegree_X]) (by rw [MvPolynomial.totalDegree_C]; omega))
              calc s i * _ ≤ s i * 1 := Nat.mul_le_mul_left _ hlin
                _ = s i := mul_one _)
          have hB2 : B2.totalDegree ≤ ∑ j ∈ S, s j :=
            (MvPolynomial.totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun j _ =>
              (MvPolynomial.totalDegree_pow _ _).trans (by rw [MvPolynomial.totalDegree_X]; omega))
          have hsplit : A1 * A2 - B1 * B2 = (A1 - B1) * B2 + A1 * (A2 - B2) := by ring
          have h1all : (A1 - B1).totalDegree < s i ∨ A1 - B1 = 0 := hpow_diff (s i)
          have h2all : (A2 - B2).totalDegree < ∑ j ∈ S, s j ∨ A2 - B2 = 0 := ih
          change (A1 * A2 - B1 * B2).totalDegree < s i + ∑ j ∈ S, s j ∨ A1 * A2 - B1 * B2 = 0
          rw [hsplit]
          rcases h1all with h1 | h1 <;> rcases h2all with h2 | h2
          · left
            refine (MvPolynomial.totalDegree_add _ _).trans_lt (max_lt ?_ ?_)
            · exact (MvPolynomial.totalDegree_mul _ _).trans_lt (by omega)
            · exact (MvPolynomial.totalDegree_mul _ _).trans_lt (by omega)
          · left
            rw [h2, mul_zero, add_zero]
            exact (MvPolynomial.totalDegree_mul _ _).trans_lt (by omega)
          · left
            rw [h1, zero_mul, zero_add]
            exact (MvPolynomial.totalDegree_mul _ _).trans_lt (by omega)
          · right; rw [h1, h2]; simp
      have heq_sub :
          shiftPoly a (MvPolynomial.monomial s c) - MvPolynomial.monomial s c =
            MvPolynomial.C c *
              (∏ i ∈ s.support, (MvPolynomial.X i + MvPolynomial.C (a i : ℝ)) ^ s i -
               ∏ i ∈ s.support, (MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ s i) := by
        unfold shiftPoly
        rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
          Finsupp.prod, map_prod]
        simp only [map_pow, MvPolynomial.aeval_X]
        ring
      have h0 : (shiftPoly a (MvPolynomial.monomial s c) - MvPolynomial.monomial s c).coeff m = 0 := by
        rw [heq_sub]
        rcases hdiff_lt s.support with hlt' | h0'
        · apply MvPolynomial.coeff_eq_zero_of_totalDegree_lt
          refine (MvPolynomial.totalDegree_mul _ _).trans_lt ?_
          rw [MvPolynomial.totalDegree_C, zero_add]
          have hs_eq : (∑ i ∈ s.support, s i) = d := hseq
          have hm_eq : (∑ i ∈ m.support, m i) = d := hm
          omega
        · rw [h0', mul_zero, coeff_zero_eq]
      rw [coeff_sub_eq] at h0
      exact sub_eq_zero.mp h0
  rw [P.as_sum, map_sum, MvPolynomial.coeff_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun s hs =>
    hmon_top s (P.coeff s) ((MvPolynomial.le_totalDegree hs).trans hdeg)

/-- Leading monomial coefficient of `choosePoly ν`: equals `∏_i (ν i !)^{-1}` at `finsuppOfMI ν`
and `0` at every other monomial of degree `deg ν`! -/
lemma choosePoly_coeff_top (ν ν' : MI n) (hdeg : deg ν' = deg ν) :
    (choosePoly ν).coeff (finsuppOfMI ν') =
      if ν = ν' then ∏ i : Fin n, ((Nat.factorial (ν i) : ℝ)⁻¹) else 0 := by
  -- Show `fallingPoly k (X i) - (X i)^k` has `totalDegree < k` (or equals `0`)!
  have hfall_diff (i : Fin n) (k : ℕ) :
      (fallingPoly k (MvPolynomial.X i) - (MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ k).totalDegree < k ∨
      fallingPoly k (MvPolynomial.X i) - (MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ k = 0 := by
    induction k with
    | zero => right; simp [fallingPoly]
    | succ k ih =>
      rw [fallingPoly]
      have hsplit :
          fallingPoly k (MvPolynomial.X i) * (MvPolynomial.X i - MvPolynomial.C (k : ℝ)) -
            (MvPolynomial.X i) ^ (k + 1) =
          (fallingPoly k (MvPolynomial.X i) - (MvPolynomial.X i) ^ k) *
            (MvPolynomial.X i - MvPolynomial.C (k : ℝ)) -
          (MvPolynomial.X i) ^ k * MvPolynomial.C (k : ℝ) := by ring
      rw [hsplit]
      have hlin : (MvPolynomial.X i - MvPolynomial.C (k : ℝ)).totalDegree ≤ 1 := by
        rw [sub_eq_add_neg]
        exact (MvPolynomial.totalDegree_add _ _).trans
          (max_le (by rw [MvPolynomial.totalDegree_X])
            (by rw [MvPolynomial.totalDegree_neg, MvPolynomial.totalDegree_C]; omega))
      have ht2 : ((MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ k * MvPolynomial.C (k : ℝ)).totalDegree ≤ k :=
        (MvPolynomial.totalDegree_mul _ _).trans (by
          rw [MvPolynomial.totalDegree_C, add_zero]
          exact (MvPolynomial.totalDegree_pow _ _).trans (by rw [MvPolynomial.totalDegree_X]; omega))
      left
      rw [sub_eq_add_neg]
      refine (MvPolynomial.totalDegree_add _ _).trans_lt (max_lt ?_ (by rw [MvPolynomial.totalDegree_neg]; omega))
      rcases ih with hlt' | h0'
      · exact (MvPolynomial.totalDegree_mul _ _).trans_lt (by omega)
      · rw [h0', zero_mul, MvPolynomial.totalDegree_zero]; omega
  -- Product Telescoping: `∏_i fallingPoly (ν i) (X i) - ∏_i (X i)^(ν i)` has `totalDegree < deg ν` or `= 0`!
  have hprod_diff (S : Finset (Fin n)) :
      (∏ i ∈ S, fallingPoly (ν i) (MvPolynomial.X i) -
       ∏ i ∈ S, (MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ ν i).totalDegree < ∑ i ∈ S, ν i ∨
      (∏ i ∈ S, fallingPoly (ν i) (MvPolynomial.X i) -
       ∏ i ∈ S, (MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ ν i) = 0 := by
    induction S using Finset.induction_on with
    | empty => right; simp
    | insert i S hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
      let A1 := fallingPoly (ν i) (MvPolynomial.X i)
      let B1 := (MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ ν i
      let A2 := ∏ j ∈ S, fallingPoly (ν j) (MvPolynomial.X j)
      let B2 := ∏ j ∈ S, (MvPolynomial.X j : MvPolynomial (Fin n) ℝ) ^ ν j
      have hA1 : A1.totalDegree ≤ ν i :=
        fallingPoly_totalDegree_le _ _ (by rw [MvPolynomial.totalDegree_X])
      have hB2 : B2.totalDegree ≤ ∑ j ∈ S, ν j :=
        (MvPolynomial.totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun j _ =>
          (MvPolynomial.totalDegree_pow _ _).trans (by rw [MvPolynomial.totalDegree_X]; omega))
      have hsplit : A1 * A2 - B1 * B2 = (A1 - B1) * B2 + A1 * (A2 - B2) := by ring
      have h1all : (A1 - B1).totalDegree < ν i ∨ A1 - B1 = 0 := hfall_diff i (ν i)
      have h2all : (A2 - B2).totalDegree < ∑ j ∈ S, ν j ∨ A2 - B2 = 0 := ih
      change (A1 * A2 - B1 * B2).totalDegree < ν i + ∑ j ∈ S, ν j ∨ A1 * A2 - B1 * B2 = 0
      rw [hsplit]
      rcases h1all with h1 | h1 <;> rcases h2all with h2 | h2
      · left
        refine (MvPolynomial.totalDegree_add _ _).trans_lt (max_lt ?_ ?_)
        · exact (MvPolynomial.totalDegree_mul _ _).trans_lt (by omega)
        · exact (MvPolynomial.totalDegree_mul _ _).trans_lt (by omega)
      · left; rw [h2, mul_zero, add_zero]
        exact (MvPolynomial.totalDegree_mul _ _).trans_lt (by omega)
      · left; rw [h1, zero_mul, zero_add]
        exact (MvPolynomial.totalDegree_mul _ _).trans_lt (by omega)
      · right; rw [h1, h2]; simp
  let c : ℝ := ∏ i : Fin n, ((Nat.factorial (ν i) : ℝ)⁻¹)
  have hlead_eq :
      (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ ν i) =
        MvPolynomial.monomial (finsuppOfMI ν) (1 : ℝ) := by
    rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    rfl
  have hchoose_eq :
      choosePoly ν - MvPolynomial.monomial (finsuppOfMI ν) c =
        MvPolynomial.C c *
          (∏ i : Fin n, fallingPoly (ν i) (MvPolynomial.X i) -
           ∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ ν i) := by
    unfold choosePoly
    rw [Finset.prod_mul_distrib, ← map_prod, hlead_eq]
    change MvPolynomial.C c * _ - MvPolynomial.monomial (finsuppOfMI ν) c = _
    rw [mul_sub, MvPolynomial.C_mul_monomial, mul_one]
  have h0 : (choosePoly ν - MvPolynomial.monomial (finsuppOfMI ν) c).coeff (finsuppOfMI ν') = 0 := by
    rw [hchoose_eq]
    rcases hprod_diff Finset.univ with hlt' | h0'
    · apply MvPolynomial.coeff_eq_zero_of_totalDegree_lt
      refine (MvPolynomial.totalDegree_mul _ _).trans_lt ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      have hsum : (∑ i ∈ (finsuppOfMI ν').support, (finsuppOfMI ν') i) = deg ν' := finsuppOfMI_sum ν'
      rw [hsum, hdeg]
      exact hlt'
    · rw [h0', mul_zero, coeff_zero_eq]
  rw [coeff_sub_eq, sub_eq_zero, MvPolynomial.coeff_monomial] at h0
  rw [h0]
  have hiff : finsuppOfMI ν = finsuppOfMI ν' ↔ ν = ν' := Finsupp.equivFunOnFinite.symm.injective.eq_iff
  by_cases h : ν = ν'
  · subst h; simp [c]
  · have hne : finsuppOfMI ν' ≠ finsuppOfMI ν := fun e => h (hiff.mp e.symm)
    simp [h, hne]

end BinomialAndPolynomials

/-! ### 3. Multivariate Schwartz–Zippel Bound on `Box n s` -/

section SchwartzZippel

/-- Multivariate Schwartz–Zippel lemma on the finite grid `(Fin n → Fin s)`:
every nonzero real polynomial `P : MvPolynomial (Fin n) ℝ` vanishes on at most
`P.totalDegree * s ^ (n - 1)` grid points! -/
theorem schwartz_zippel_fin :
    ∀ {n s : ℕ} (P : MvPolynomial (Fin n) ℝ), P ≠ 0 →
      (Finset.univ.filter fun x : Fin n → Fin s =>
        P.eval (fun i => ((x i : ℕ) : ℝ)) = 0).card ≤ P.totalDegree * s ^ (n - 1)
  | 0, s, P, hP => by
    have hP_eq : P = MvPolynomial.C (P.coeff 0) := by
      ext m
      have hm : m = 0 := by ext i; exact Fin.elim0 i
      subst hm; simp
    have hc_ne : P.coeff 0 ≠ 0 := fun h => hP (by rw [hP_eq, h, map_zero])
    have hempty : (Finset.univ.filter fun x : Fin 0 → Fin s =>
        P.eval (fun i => ((x i : ℕ) : ℝ)) = 0) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x _
      rw [hP_eq, MvPolynomial.eval_C]
      exact hc_ne
    rw [hempty, Finset.card_empty]
    exact Nat.zero_le _
  | m + 1, s, P, hP => by
    let Q : Polynomial (MvPolynomial (Fin m) ℝ) := MvPolynomial.finSuccEquiv ℝ m P
    have hQ : Q ≠ 0 := fun h => hP ((MvPolynomial.finSuccEquiv ℝ m).injective (by simpa [Q] using h))
    let k : ℕ := Q.natDegree
    let c : MvPolynomial (Fin m) ℝ := Q.coeff k
    have hc : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ
    have hdeg_le : c.totalDegree + k ≤ P.totalDegree :=
      MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le P k hc
    -- Split `Fin (m + 1) → Fin s` via `Fin.cons` into `Fin s × (Fin m → Fin s)`!
    let eGrid : (Fin s × (Fin m → Fin s)) ≃ (Fin (m + 1) → Fin s) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun x => (x 0, Fin.tail x)
        left_inv := fun ⟨y, z⟩ => Prod.ext rfl (by funext i; rfl)
        right_inv := fun x => Fin.cons_self_tail x }
    let S_all := Finset.univ.filter fun p : Fin s × (Fin m → Fin s) =>
      P.eval (fun i => ((eGrid p i : ℕ) : ℝ)) = 0
    have hcard_eq :
        (Finset.univ.filter fun x : Fin (m + 1) → Fin s =>
          P.eval (fun i => ((x i : ℕ) : ℝ)) = 0).card = S_all.card := by
      refine (Finset.card_bij (fun p _ => eGrid p)
        (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
        (fun _ _ _ _ h => eGrid.injective h)
        (fun x hx => ⟨eGrid.symm x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa using (Finset.mem_filter.mp hx).2⟩, eGrid.apply_symm_apply x⟩)).symm
    let BadTail := Finset.univ.filter fun z : Fin m → Fin s =>
      c.eval (fun i => ((z i : ℕ) : ℝ)) = 0
    let S_bad := S_all.filter fun p => p.2 ∈ BadTail
    let S_good := S_all.filter fun p => p.2 ∉ BadTail
    have hsplit : S_all.card = S_bad.card + S_good.card :=
      (Finset.card_filter_add_card_filter_not (s := S_all) (fun p => p.2 ∈ BadTail)).symm
    -- Bound 1: `S_bad.card ≤ c.totalDegree * s ^ m`!
    have hbad_le : S_bad.card ≤ c.totalDegree * s ^ m := by
      have hsub : S_bad ⊆ Finset.univ ×ˢ BadTail := fun p hp =>
        Finset.mem_product.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
      have hih := schwartz_zippel_fin (n := m) (s := s) c hc
      calc S_bad.card ≤ (Finset.univ ×ˢ BadTail).card := Finset.card_le_card hsub
        _ = s * BadTail.card := by rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
        _ ≤ s * (c.totalDegree * s ^ (m - 1)) := Nat.mul_le_mul_left s hih
        _ ≤ c.totalDegree * s ^ m := by
            cases m with
            | zero =>
              have hcd0 : c.totalDegree = 0 := by
                have hc0 : c = MvPolynomial.C (c.coeff 0) := by
                  ext v; have hv : v = 0 := by ext i; exact Fin.elim0 i
                  subst hv; simp
                rw [hc0, MvPolynomial.totalDegree_C]
              simp [hcd0]
            | succ m' =>
              have hp : s * s ^ m' = s ^ (m' + 1) := by rw [pow_succ']
              exact le_of_eq (by simp only [Nat.add_sub_cancel]; rw [← hp]; ring)
    -- Bound 2: `S_good.card ≤ k * s ^ m`!
    have hgood_le : S_good.card ≤ k * s ^ m := by
      have hfib : S_good.card = ∑ z : Fin m → Fin s,
          (S_good.filter fun p => p.2 = z).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext p; simp
        · intro z₁ _ z₂ _ hne
          refine Finset.disjoint_left.mpr fun p hp1 hp2 => hne ?_
          exact ((Finset.mem_filter.mp hp1).2).symm.trans (Finset.mem_filter.mp hp2).2
      rw [hfib]
      have hterm (z : Fin m → Fin s) : (S_good.filter fun p => p.2 = z).card ≤ k := by
        by_cases hz : z ∈ BadTail
        · have hem : S_good.filter (fun p => p.2 = z) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro p hp heq
            have hnot : p.2 ∉ BadTail := (Finset.mem_filter.mp hp).2
            exact hnot (heq ▸ hz)
          rw [hem, Finset.card_empty]; exact Nat.zero_le _
        · have hcz : c.eval (fun i => ((z i : ℕ) : ℝ)) ≠ 0 := by
            intro h0; exact hz (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)
          let Qz : Polynomial ℝ := Polynomial.map (MvPolynomial.eval fun i => ((z i : ℕ) : ℝ)) Q
          have hQz_ne : Qz ≠ 0 := by
            intro h0
            have := congrArg (fun R : Polynomial ℝ => R.coeff k) h0
            rw [Polynomial.coeff_zero, Polynomial.coeff_map] at this
            exact hcz this
          have hQz_deg : Qz.natDegree ≤ k := Polynomial.natDegree_map_le
          let fimg : (Fin s × (Fin m → Fin s)) → ℝ := fun p => ((p.1 : ℕ) : ℝ)
          have hinj : Set.InjOn fimg (S_good.filter (fun p => p.2 = z) : Set _) := by
            intro p₁ hp₁ p₂ hp₂ heq
            have h1 : p₁.2 = z := (Finset.mem_filter.mp hp₁).2
            have h2 : p₂.2 = z := (Finset.mem_filter.mp hp₂).2
            have hval : (p₁.1 : ℕ) = (p₂.1 : ℕ) := Nat.cast_injective heq
            exact Prod.ext (Fin.ext hval) (h1.trans h2.symm)
          have hsub : (S_good.filter (fun p => p.2 = z)).image fimg ⊆ Qz.roots.toFinset := by
            intro r hr
            rcases Finset.mem_image.mp hr with ⟨p, hp, rfl⟩
            rw [Multiset.mem_toFinset, Polynomial.mem_roots hQz_ne]
            have hp_all : P.eval (fun i => ((eGrid p i : ℕ) : ℝ)) = 0 :=
              (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2
            have hp2 : p.2 = z := (Finset.mem_filter.mp hp).2
            have hcons : (fun i : Fin (m + 1) => ((eGrid p i : ℕ) : ℝ)) =
                Fin.cons ((p.1 : ℕ) : ℝ) (fun i => ((z i : ℕ) : ℝ)) := by
              funext i
              refine Fin.cases rfl (fun j => ?_) i
              simp [eGrid, hp2]
            rw [hcons, MvPolynomial.eval_eq_eval_mv_eval'] at hp_all
            exact hp_all
          calc (S_good.filter fun p => p.2 = z).card
              = ((S_good.filter fun p => p.2 = z).image fimg).card :=
                (Finset.card_image_of_injOn hinj).symm
            _ ≤ Qz.roots.toFinset.card := Finset.card_le_card hsub
            _ ≤ Qz.natDegree := (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' Qz)
            _ ≤ k := hQz_deg
      calc (∑ z : Fin m → Fin s, (S_good.filter fun p => p.2 = z).card)
          ≤ ∑ _z : Fin m → Fin s, k := Finset.sum_le_sum fun z _ => hterm z
        _ = k * s ^ m := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi_const, Fintype.card_fin,
              smul_eq_mul, mul_comm]
    rw [hcard_eq, hsplit]
    calc S_bad.card + S_good.card
        ≤ c.totalDegree * s ^ m + k * s ^ m := Nat.add_le_add hbad_le hgood_le
      _ = (c.totalDegree + k) * s ^ m := by ring
      _ ≤ P.totalDegree * s ^ m := Nat.mul_le_mul_right _ hdeg_le
      _ = P.totalDegree * s ^ (m + 1 - 1) := by simp

/-- Schwartz–Zippel lemma transferred to `Box n s`. -/
theorem schwartz_zippel_box {n s : ℕ} (P : MvPolynomial (Fin n) ℝ) (hP : P ≠ 0) :
    (Finset.univ.filter fun α : Box n s =>
      P.eval (fun i => (coord α i : ℝ)) = 0).card ≤ P.totalDegree * s ^ (n - 1) :=
  schwartz_zippel_fin P hP

end SchwartzZippel

/-! ### 4. Truncated Real Linear Pencil `A_Psi2` and Bounded-Cokernel Theorem -/

section RealPencil

variable {n s q : ℕ}

/-- Multi-index associated to a symmetric `d`-slot `t : SymSlotP n d`. -/
def miOfSlot {d : ℕ} (t : SymSlotP n d) : MI n :=
  fun i => Multiset.count i t.val

lemma miOfSlot_injective {d : ℕ} : Function.Injective (miOfSlot (n := n) (d := d)) := by
  intro t₁ t₂ h
  apply Subtype.ext
  rw [Multiset.ext]
  intro i
  exact congrFun h i

lemma deg_miOfSlot {d : ℕ} (t : SymSlotP n d) : deg (miOfSlot t) = d := by
  unfold deg miOfSlot
  have hsum : (∑ i : Fin n, Multiset.count i t.val) = t.val.card := by
    have h := Multiset.toFinset_sum_count_eq t.val
    rw [← h]
    refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_).symm
    exact Multiset.count_eq_zero.mpr (fun hm => hi (Multiset.mem_toFinset.mpr hm))
  rw [hsum, t.property]

lemma miOfSlot_surjective {d : ℕ} (ν : MI n) (hν : deg ν = d) :
    ∃ t : SymSlotP n d, miOfSlot t = ν := by
  let m : Multiset (Fin n) := ∑ i : Fin n, Multiset.replicate (ν i) i
  have hcard_sum : ∀ S : Finset (Fin n),
      (∑ i ∈ S, Multiset.replicate (ν i) i).card = ∑ i ∈ S, ν i := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert i S hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Multiset.card_add,
        Multiset.card_replicate, ih]
  have hcard : m.card = d := (hcard_sum Finset.univ).trans hν
  refine ⟨⟨m, hcard⟩, funext fun j => ?_⟩
  change Multiset.count j (∑ i : Fin n, Multiset.replicate (ν i) i) = ν j
  rw [Multiset.count_sum', Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · simp
  · intro i _ hij; simp [Multiset.count_replicate, hij]

lemma miOfSlot_two (t2 : SymSlotP n 2) :
    miOfSlot t2 = unitMI (repT t2 0) + unitMI (repT t2 1) := by
  funext i
  have ht : t2.val = Multiset.ofList (List.ofFn (repT t2)) :=
    (congrArg Subtype.val (symOfTuple_repT t2)).symm
  change Multiset.count i t2.val = unitMI (repT t2 0) i + unitMI (repT t2 1) i
  rw [ht, Multiset.coe_count, List.count_ofFn, Finset.card_filter, Fin.sum_univ_two]
  simp [unitMI, eq_comm]

lemma miOfSlot_four (t4 : SymSlotP n 4) :
    miOfSlot t4 =
      unitMI (repT t4 0) + unitMI (repT t4 1) + unitMI (repT t4 2) + unitMI (repT t4 3) := by
  funext i
  have ht : t4.val = Multiset.ofList (List.ofFn (repT t4)) :=
    (congrArg Subtype.val (symOfTuple_repT t4)).symm
  change Multiset.count i t4.val =
    unitMI (repT t4 0) i + unitMI (repT t4 1) i + unitMI (repT t4 2) i + unitMI (repT t4 3) i
  rw [ht, Multiset.coe_count, List.count_ofFn, Finset.card_filter, Fin.sum_univ_four]
  simp [unitMI, eq_comm, add_assoc]

/-- Truncated density space `Slot2 n × Box n (s + 2) → ℝ` of dimension `qThreshold n * (s + 2)^n`. -/
abbrev Density2 (n s : ℕ) := Slot2 n × Box n (s + 2) → ℝ

/-- Truncated output space `Fin q × Box n s → ℝ` of dimension `q * s^n`. -/
abbrev Outputs2 (n s q : ℕ) := Fin q × Box n s → ℝ

/-- Zero-extension of a density `e : Density2 n s` to a full `Slot2 n`-indexed `Scalar n ℝ`. -/
def extend2 (e : Density2 n s) (t : Slot2 n) : Scalar n ℝ :=
  fun α => if h : ∀ i : Fin n, α i < s + 2 then e (t, fun i => ⟨α i, h i⟩) else 0

/-- Restriction of a full test functional `u : SlotT n (Slot2 n) → ℝ` to `Density2 n s`. -/
def restrict2 (s : ℕ) (u : SlotT n (Slot2 n) → ℝ) : Density2 n s :=
  fun p => u (p.1, coord p.2)

/-- Evaluation of a density `e : Density2 n s` at multi-index `0`. -/
def valueMap2 (n s : ℕ) : Density2 n s →ₗ[ℝ] (Slot2 n → ℝ) where
  toFun e t := extend2 e t 0
  map_add' e₁ e₂ := by
    funext t; unfold extend2; split <;> simp
  map_smul' c e := by
    funext t; unfold extend2; split <;> simp

/-- Single 2nd-order Gram pairing term in `revPsi2`. -/
def pairEval (f Y : Scalar n ℝ) (α : Box n s) (a b c d : Fin n) : ℝ :=
  times f (delta a (delta b Y)) (coord α + unitMI c + unitMI d) +
  times f (delta c (delta d Y)) (coord α + unitMI a + unitMI b)

/-- Coordinate-wise reversed linear operator `Y ↦ (A_Psi2 Z e)(r, ·)` for a fixed density `e`. -/
def revPsi2 (e : Density2 n s) : Scalar n ℝ →ₗ[ℝ] (Box n s → ℝ) where
  toFun Y α :=
    (∑ t2 : SymSlotP n 2,
      (times (extend2 e (.inl t2)) (delta (repT t2 0) Y) (coord α + unitMI (repT t2 1)) +
       times (extend2 e (.inl t2)) (delta (repT t2 1) Y) (coord α + unitMI (repT t2 0)))) -
    (1 / 3 : ℝ) * ∑ t4 : SymSlotP n 4,
      let I := repT t4
      (pairEval (extend2 e (.inr t4)) Y α (I 0) (I 1) (I 2) (I 3) +
       pairEval (extend2 e (.inr t4)) Y α (I 0) (I 2) (I 1) (I 3) +
       pairEval (extend2 e (.inr t4)) Y α (I 0) (I 3) (I 1) (I 2))
  map_add' Y₁ Y₂ := by
    funext α
    have hpair (f : Scalar n ℝ) (a b c d : Fin n) :
        pairEval f (Y₁ + Y₂) α a b c d = pairEval f Y₁ α a b c d + pairEval f Y₂ α a b c d := by
      unfold pairEval
      have h1 : delta a (delta b (Y₁ + Y₂)) = delta a (delta b Y₁) + delta a (delta b Y₂) := rfl
      have h2 : delta c (delta d (Y₁ + Y₂)) = delta c (delta d Y₁) + delta c (delta d Y₂) := rfl
      rw [h1, h2, times_add, times_add]; ring
    have h1 (i : Fin n) : delta i (Y₁ + Y₂) = delta i Y₁ + delta i Y₂ := rfl
    simp only [Pi.add_apply, hpair, h1, times_add, Finset.sum_add_distrib]
    ring
  map_smul' c Y := by
    funext α
    have hpair (f : Scalar n ℝ) (a b u v : Fin n) :
        pairEval f (c • Y) α a b u v = c * pairEval f Y α a b u v := by
      unfold pairEval
      have h1 : delta a (delta b (c • Y)) = c • delta a (delta b Y) := rfl
      have h2 : delta u (delta v (c • Y)) = c • delta u (delta v Y) := rfl
      rw [h1, h2, times_scale, times_scale]; ring
    have h1 (i : Fin n) : delta i (c • Y) = c • delta i Y := rfl
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, hpair, h1, times_scale]
    simp only [← mul_add, ← Finset.mul_sum]
    ring

/-- The real bilinear pencil `A_Psi2 n s q : Jet n (Fin q) ℝ →ₗ[ℝ] Density2 n s →ₗ[ℝ] Outputs2 n s q`. -/
def A_Psi2 (n s q : ℕ) : Jet n (Fin q) ℝ →ₗ[ℝ] Density2 n s →ₗ[ℝ] Outputs2 n s q where
  toFun Z :=
    { toFun := fun e p => revPsi2 e (Z p.1) p.2
      map_add' := fun e₁ e₂ => by
        funext ⟨r, α⟩
        have hext (t : Slot2 n) : extend2 (e₁ + e₂) t = extend2 e₁ t + extend2 e₂ t := by
          funext β; unfold extend2; simp only [Pi.add_apply]; split <;> simp
        have htl (f₁ f₂ Y : Scalar n ℝ) (a : MI n) :
            times (f₁ + f₂) Y a = times f₁ Y a + times f₂ Y a := by
          rw [times_comm_fun, times_add, times_comm_fun Y f₁, times_comm_fun Y f₂]
        have hpair (f₁ f₂ Y : Scalar n ℝ) (a b c d : Fin n) :
            pairEval (f₁ + f₂) Y α a b c d = pairEval f₁ Y α a b c d + pairEval f₂ Y α a b c d := by
          unfold pairEval; rw [htl, htl]; ring
        simp only [revPsi2, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, hext, htl, hpair,
          Finset.sum_add_distrib]
        ring
      map_smul' := fun c e => by
        funext ⟨r, α⟩
        have hext (t : Slot2 n) : extend2 (c • e) t = c • extend2 e t := by
          funext β; unfold extend2; simp only [Pi.smul_apply]; split <;> simp
        have hts (f Y : Scalar n ℝ) (a : MI n) :
            times (c • f) Y a = c * times f Y a := by
          rw [times_comm_fun, times_scale, times_comm_fun]
        have hpair (f Y : Scalar n ℝ) (a b u v : Fin n) :
            pairEval (c • f) Y α a b u v = c * pairEval f Y α a b u v := by
          unfold pairEval; rw [hts, hts]; ring
        simp only [revPsi2, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply, hext, hts, hpair, ← mul_add, ← Finset.mul_sum]
        ring }
  map_add' Z₁ Z₂ := by
    apply LinearMap.ext; intro e; funext ⟨r, α⟩
    exact congrFun (map_add (revPsi2 e) (Z₁ r) (Z₂ r)) α
  map_smul' c Z := by
    apply LinearMap.ext; intro e; funext ⟨r, α⟩
    exact congrFun (map_smul (revPsi2 e) c (Z r)) α

/-- Exact polynomial pair symbol for a 4-tuple `(a, b, c, d)` and multi-index `ν`. -/
def pairPoly (a b c d : Fin n) (ν : MI n) : MvPolynomial (Fin n) ℝ :=
  shiftPoly (unitMI c + unitMI d) (choosePoly ν) +
  shiftPoly (unitMI a + unitMI b) (choosePoly ν)

lemma pairPoly_totalDegree_le (a b c d : Fin n) (ν : MI n) :
    (pairPoly a b c d ν).totalDegree ≤ deg ν := by
  unfold pairPoly
  exact (MvPolynomial.totalDegree_add _ _).trans
    (max_le ((shiftPoly_totalDegree_le _ _).trans (choosePoly_totalDegree_le ν))
      ((shiftPoly_totalDegree_le _ _).trans (choosePoly_totalDegree_le ν)))

lemma pairPoly_coeff_top (a b c d : Fin n) (ν ν' : MI n) (hdeg : deg ν' = deg ν) :
    (pairPoly a b c d ν).coeff (finsuppOfMI ν') =
      if ν = ν' then 2 * ∏ i : Fin n, ((Nat.factorial (ν i) : ℝ)⁻¹) else 0 := by
  unfold pairPoly
  rw [coeff_add_eq,
    shiftPoly_coeff_top _ _ (deg ν) (choosePoly_totalDegree_le ν) _ (by rw [finsuppOfMI_sum, hdeg]),
    shiftPoly_coeff_top _ _ (deg ν) (choosePoly_totalDegree_le ν) _ (by rw [finsuppOfMI_sum, hdeg]),
    choosePoly_coeff_top ν ν' hdeg]
  split_ifs <;> ring

lemma pairEval_spike_eq_pairPoly (f : Scalar n ℝ) (α : Box n s) (a b c d : Fin n)
    (γ ν : MI n) (heq : ∀ k, coord α k + (unitMI a + unitMI b + unitMI c + unitMI d) k = γ k + ν k) :
    pairEval f (spikeMI γ) α a b c d =
      f ν * (pairPoly a b c d ν).eval (fun k => (coord α k : ℝ)) := by
  unfold pairEval pairPoly
  have h1 : ∀ k, (coord α + unitMI c + unitMI d) k + (unitMI a + unitMI b) k = γ k + ν k := fun k => by
    have := heq k; simp at this ⊢; omega
  have h2 : ∀ k, (coord α + unitMI a + unitMI b) k + (unitMI c + unitMI d) k = γ k + ν k := fun k => by
    have := heq k; simp at this ⊢; omega
  rw [times_delta2_spike f _ a b γ ν h1, times_delta2_spike f _ c d γ ν h2,
    map_add, shiftPoly_eval, shiftPoly_eval]
  have hev1 : (fun i => (coord α i : ℝ) + ((unitMI c + unitMI d) i : ℝ)) =
      fun i => ((coord α + unitMI c + unitMI d) i : ℝ) := by
    funext i; simp [add_assoc]
  have hev2 : (fun i => (coord α i : ℝ) + ((unitMI a + unitMI b) i : ℝ)) =
      fun i => ((coord α + unitMI a + unitMI b) i : ℝ) := by
    funext i; simp [add_assoc]
  rw [hev1, hev2, choosePoly_eval, choosePoly_eval]
  ring

/-- Leading-order shift polynomial `polyDelta e d Δ : MvPolynomial (Fin n) ℝ` at degree `d ≤ 2`. -/
def polyDelta (e : Density2 n s) (d : ℕ) (Δ : Fin n → ℤ) : MvPolynomial (Fin n) ℝ :=
  (if d = 2 then
    ∑ t2 : SymSlotP n 2,
      if (fun k => (miOfSlot t2 k : ℤ)) = Δ then MvPolynomial.C (2 * extend2 e (.inl t2) 0) else 0
   else 0) -
  MvPolynomial.C (1 / 3 : ℝ) *
    ∑ t4 : SymSlotP n 4, ∑ tν : SymSlotP n d,
      if (fun k => (miOfSlot t4 k : ℤ) - (miOfSlot tν k : ℤ)) = Δ then
        MvPolynomial.C (extend2 e (.inr t4) (miOfSlot tν)) *
          (pairPoly (repT t4 0) (repT t4 1) (repT t4 2) (repT t4 3) (miOfSlot tν) +
           pairPoly (repT t4 0) (repT t4 2) (repT t4 1) (repT t4 3) (miOfSlot tν) +
           pairPoly (repT t4 0) (repT t4 3) (repT t4 1) (repT t4 2) (miOfSlot tν))
      else 0

lemma polyDelta_totalDegree_le (e : Density2 n s) (d : ℕ) (Δ : Fin n → ℤ) :
    (polyDelta e d Δ).totalDegree ≤ d := by
  unfold polyDelta
  rw [sub_eq_add_neg]
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · split_ifs
    · refine MvPolynomial.totalDegree_finsetSum_le fun t2 _ => ?_
      split_ifs
      · rw [MvPolynomial.totalDegree_C]; omega
      · simp
    · simp
  · rw [MvPolynomial.totalDegree_neg]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine MvPolynomial.totalDegree_finsetSum_le fun t4 _ => ?_
    refine MvPolynomial.totalDegree_finsetSum_le fun tν _ => ?_
    split_ifs
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      have h1 := (pairPoly_totalDegree_le (repT t4 0) (repT t4 1) (repT t4 2) (repT t4 3)
        (miOfSlot tν)).trans_eq (deg_miOfSlot tν)
      have h2 := (pairPoly_totalDegree_le (repT t4 0) (repT t4 2) (repT t4 1) (repT t4 3)
        (miOfSlot tν)).trans_eq (deg_miOfSlot tν)
      have h3 := (pairPoly_totalDegree_le (repT t4 0) (repT t4 3) (repT t4 1) (repT t4 2)
        (miOfSlot tν)).trans_eq (deg_miOfSlot tν)
      exact (MvPolynomial.totalDegree_add _ _).trans
        (max_le ((MvPolynomial.totalDegree_add _ _).trans (max_le h1 h2)) h3)
    · simp

/-- Exact degree vanishing: if `e4` vanishes below degree `d ≤ 2` and `deg (coord β) + (4 - d) < deg γ`,
then `revPsi2 e (spikeMI γ) β = 0`! -/
lemma revPsi2_spike_eq_zero_of_deg_lt (e : Density2 n s) (d : ℕ) (hd : d ≤ 2)
    (he4 : ∀ t4 : SymSlotP n 4, ∀ ν : MI n, deg ν < d → extend2 e (.inr t4) ν = 0)
    (β : Box n s) (γ : MI n) (hdeg : deg (coord β) + (4 - d) < deg γ) :
    revPsi2 e (spikeMI γ) β = 0 := by
  unfold revPsi2
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  have hsum2 : (∑ t2 : SymSlotP n 2,
      (times (extend2 e (.inl t2)) (delta (repT t2 0) (spikeMI γ)) (coord β + unitMI (repT t2 1)) +
       times (extend2 e (.inl t2)) (delta (repT t2 1) (spikeMI γ)) (coord β + unitMI (repT t2 0)))) = 0 := by
    refine Finset.sum_eq_zero fun t2 _ => ?_
    have hlt1 : deg (coord β + unitMI (repT t2 1)) + 1 < deg γ := by
      rw [deg_step]; omega
    have hlt2 : deg (coord β + unitMI (repT t2 0)) + 1 < deg γ := by
      rw [deg_step]; omega
    rw [times_delta1_spike_eq_zero_of_deg_lt _ _ _ _ hlt1,
      times_delta1_spike_eq_zero_of_deg_lt _ _ _ _ hlt2, add_zero]
  have hsum4 : (∑ t4 : SymSlotP n 4,
      (pairEval (extend2 e (.inr t4)) (spikeMI γ) β (repT t4 0) (repT t4 1) (repT t4 2) (repT t4 3) +
       pairEval (extend2 e (.inr t4)) (spikeMI γ) β (repT t4 0) (repT t4 2) (repT t4 1) (repT t4 3) +
       pairEval (extend2 e (.inr t4)) (spikeMI γ) β (repT t4 0) (repT t4 3) (repT t4 1) (repT t4 2))) = 0 := by
    refine Finset.sum_eq_zero fun t4 _ => ?_
    have hpair0 (a b c d' : Fin n) : pairEval (extend2 e (.inr t4)) (spikeMI γ) β a b c d' = 0 := by
      unfold pairEval
      have hlt1 : deg (coord β + unitMI c + unitMI d') + 2 < deg γ + d := by
        rw [deg_step, deg_step]; omega
      have hlt2 : deg (coord β + unitMI a + unitMI b) + 2 < deg γ + d := by
        rw [deg_step, deg_step]; omega
      rw [times_delta2_spike_eq_zero_of_deg_lt _ d (he4 t4) _ _ _ _ hlt1,
        times_delta2_spike_eq_zero_of_deg_lt _ d (he4 t4) _ _ _ _ hlt2, add_zero]
    rw [hpair0, hpair0, hpair0, add_zero, add_zero]
  rw [hsum2, hsum4, mul_zero, sub_self]

/-- Exact evaluation at the critical degree `deg γ = deg (coord β) + (4 - d)`:
`revPsi2 e (spikeMI γ) β = (polyDelta e d (γ - coord β)).eval (coord β)`! -/
lemma revPsi2_spike_eq_polyDelta (e : Density2 n s) (d : ℕ) (hd : d ≤ 2)
    (he4 : ∀ t4 : SymSlotP n 4, ∀ ν : MI n, deg ν < d → extend2 e (.inr t4) ν = 0)
    (β : Box n s) (γ : MI n) (hdeg : deg γ = deg (coord β) + (4 - d)) :
    revPsi2 e (spikeMI γ) β =
      (polyDelta e d (fun k => (γ k : ℤ) - (coord β k : ℤ))).eval (fun k => (coord β k : ℝ)) := by
  let Δ : Fin n → ℤ := fun k => (γ k : ℤ) - (coord β k : ℤ)
  change revPsi2 e (spikeMI γ) β = (polyDelta e d Δ).eval (fun k => (coord β k : ℝ))
  unfold revPsi2 polyDelta
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [map_sub, map_mul, MvPolynomial.eval_C, map_sum]
  congr 1
  · -- Metric (`SymSlotP n 2`) terms!
    by_cases hd2 : d = 2
    · subst hd2
      simp only [↓reduceIte, map_sum]
      refine Finset.sum_congr rfl fun t2 _ => ?_
      by_cases hmatch : (fun k => (miOfSlot t2 k : ℤ)) = Δ
      · simp only [hmatch, ↓reduceIte, MvPolynomial.eval_C]
        have heq1 : ∀ k, (coord β + unitMI (repT t2 1)) k + unitMI (repT t2 0) k = γ k + (0 : MI n) k := fun k => by
          have hk := congrFun hmatch k
          have hm := congrFun (miOfSlot_two t2) k
          simp only [Δ, Pi.add_apply, Pi.zero_apply] at hk hm ⊢
          omega
        have heq2 : ∀ k, (coord β + unitMI (repT t2 0)) k + unitMI (repT t2 1) k = γ k + (0 : MI n) k := fun k => by
          have hk := congrFun hmatch k
          have hm := congrFun (miOfSlot_two t2) k
          simp only [Δ, Pi.add_apply, Pi.zero_apply] at hk hm ⊢
          omega
        rw [times_delta1_spike _ _ _ _ 0 heq1, times_delta1_spike _ _ _ _ 0 heq2,
          chooseMI_zero_right, chooseMI_zero_right, Nat.cast_one, one_mul]
        ring
      · simp only [hmatch, ↓reduceIte, map_zero]
        have hzero (a b : Fin n) (hab : unitMI a + unitMI b = miOfSlot t2) :
            times (extend2 e (.inl t2)) (delta a (spikeMI γ)) (coord β + unitMI b) = 0 := by
          apply times_local
          intro μ hμ
          unfold delta spikeMI
          have hne : μ + unitMI a ≠ γ := by
            intro h
            have hdeg_μ : deg μ = deg (coord β + unitMI b) := by
              have h1 := congrArg deg h
              rw [deg_step, hdeg] at h1
              rw [deg_step]; omega
            have hμ_eq : μ = coord β + unitMI b := by
              have hle_sum : ∑ k : Fin n, ((coord β + unitMI b) k - μ k) = 0 := by
                have hadd : (∑ k : Fin n, ((coord β + unitMI b) k - μ k)) + deg μ =
                    deg (coord β + unitMI b) := by
                  unfold deg; rw [← Finset.sum_add_distrib]
                  exact Finset.sum_congr rfl fun k _ => Nat.sub_add_cancel (hμ k)
                omega
              funext k
              have hk0 : (coord β + unitMI b) k - μ k = 0 :=
                Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ => Nat.zero_le _)
                  (Finset.mem_univ k)).trans hle_sum.le)
              have hμk : μ k ≤ (coord β + unitMI b) k := hμ k
              omega
            rw [hμ_eq] at h
            apply hmatch
            funext k
            have hk := congrFun h k
            have hmk := congrFun hab k
            simp only [Δ, Pi.add_apply] at hk hmk ⊢
            omega
          simp [hne]
        rw [hzero (repT t2 0) (repT t2 1) (miOfSlot_two t2).symm,
          hzero (repT t2 1) (repT t2 0) ((add_comm _ _).trans (miOfSlot_two t2).symm), add_zero]
    · simp only [hd2, ↓reduceIte, map_zero]
      refine Finset.sum_eq_zero fun t2 _ => ?_
      have hlt1 : deg (coord β + unitMI (repT t2 1)) + 1 < deg γ := by
        rw [deg_step]; omega
      have hlt2 : deg (coord β + unitMI (repT t2 0)) + 1 < deg γ := by
        rw [deg_step]; omega
      rw [times_delta1_spike_eq_zero_of_deg_lt _ _ _ _ hlt1,
        times_delta1_spike_eq_zero_of_deg_lt _ _ _ _ hlt2, add_zero]
  · -- Extrinsic (`SymSlotP n 4`) terms!
    congr 1
    refine Finset.sum_congr rfl fun t4 _ => ?_
    rw [map_sum]
    by_cases hex : ∃ tν : SymSlotP n d, (fun k => (miOfSlot t4 k : ℤ) - (miOfSlot tν k : ℤ)) = Δ
    · obtain ⟨tν₀, htν₀⟩ := hex
      rw [Finset.sum_eq_single_of_mem tν₀ (Finset.mem_univ _)]
      · simp only [htν₀, ↓reduceIte, map_mul, MvPolynomial.eval_C, map_add]
        have heq_base : ∀ k, coord β k + miOfSlot t4 k = γ k + miOfSlot tν₀ k := fun k => by
          have hk := congrFun htν₀ k; simp only [Δ] at hk; omega
        have heq1 : ∀ k, coord β k +
            (unitMI (repT t4 0) + unitMI (repT t4 1) + unitMI (repT t4 2) + unitMI (repT t4 3)) k =
            γ k + miOfSlot tν₀ k := fun k => by rw [← miOfSlot_four t4]; exact heq_base k
        have heq2 : ∀ k, coord β k +
            (unitMI (repT t4 0) + unitMI (repT t4 2) + unitMI (repT t4 1) + unitMI (repT t4 3)) k =
            γ k + miOfSlot tν₀ k := fun k => by
          have h4 := congrFun (miOfSlot_four t4) k
          have hb := heq_base k; simp at h4 ⊢; omega
        have heq3 : ∀ k, coord β k +
            (unitMI (repT t4 0) + unitMI (repT t4 3) + unitMI (repT t4 1) + unitMI (repT t4 2)) k =
            γ k + miOfSlot tν₀ k := fun k => by
          have h4 := congrFun (miOfSlot_four t4) k
          have hb := heq_base k; simp at h4 ⊢; omega
        rw [pairEval_spike_eq_pairPoly _ β _ _ _ _ γ _ heq1,
          pairEval_spike_eq_pairPoly _ β _ _ _ _ γ _ heq2,
          pairEval_spike_eq_pairPoly _ β _ _ _ _ γ _ heq3]
        ring
      · intro tν _ hne
        have hnot : (fun k => (miOfSlot t4 k : ℤ) - (miOfSlot tν k : ℤ)) ≠ Δ := by
          intro h
          apply hne
          apply miOfSlot_injective
          funext k
          have h1 := congrFun h k
          have h2 := congrFun htν₀ k
          omega
        simp [hnot]
    · -- No `tν : SymSlotP n d` matches `Δ`: RHS is `0`, and LHS vanishes!
      trans (0 : ℝ)
      swap
      · symm
        refine Finset.sum_eq_zero fun tν _ => ?_
        have hnot : (fun k => (miOfSlot t4 k : ℤ) - (miOfSlot tν k : ℤ)) ≠ Δ :=
          fun h => hex ⟨tν, h⟩
        simp [hnot]
      have hterm0 (a b c d' : Fin n)
          (hsum : unitMI a + unitMI b + unitMI c + unitMI d' = miOfSlot t4) :
          times (extend2 e (.inr t4)) (delta a (delta b (spikeMI γ))) (coord β + unitMI c + unitMI d') = 0 := by
        by_cases hab : unitMI a + unitMI b ≤ γ
        · have hδ : delta a (delta b (spikeMI γ)) = spikeMI (γ - (unitMI a + unitMI b)) := by
            funext δ; unfold delta spikeMI
            have hiff : δ + unitMI a + unitMI b = γ ↔ δ = γ - (unitMI a + unitMI b) := by
              constructor
              · intro h; funext k
                have hk := congrFun h k; have habk : (unitMI a + unitMI b) k ≤ γ k := hab k
                simp only [Pi.add_apply, Pi.sub_apply] at hk habk ⊢; omega
              · intro h; funext k
                have hk := congrFun h k; have habk : (unitMI a + unitMI b) k ≤ γ k := hab k
                simp only [Pi.add_apply, Pi.sub_apply] at hk habk ⊢; omega
            simp only [hiff]
          rw [hδ, times_spike]
          split_ifs with hle
          · exfalso
            let ν : MI n := (coord β + unitMI c + unitMI d') - (γ - (unitMI a + unitMI b))
            have hν_eq : ∀ k, coord β k + miOfSlot t4 k = γ k + ν k := fun k => by
              have h1 : (γ - (unitMI a + unitMI b)) k ≤ (coord β + unitMI c + unitMI d') k := hle k
              have h2 : (unitMI a + unitMI b) k ≤ γ k := hab k
              have h3 := congrFun hsum k
              simp only [ν, Pi.sub_apply, Pi.add_apply] at h1 h2 h3 ⊢
              omega
            have hdeg_ν : deg ν = d := by
              have h1 : deg (coord β) + deg (miOfSlot t4) = deg γ + deg ν := by
                unfold deg; rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun k _ => hν_eq k
              rw [deg_miOfSlot, hdeg] at h1
              omega
            obtain ⟨tν, htν⟩ := miOfSlot_surjective ν hdeg_ν
            apply hex
            refine ⟨tν, funext fun k => ?_⟩
            have := hν_eq k
            rw [htν]; simp only [Δ]; omega
          · rfl
        · have hδ : delta a (delta b (spikeMI γ)) = 0 := by
            funext δ; unfold delta spikeMI
            have hne : δ + unitMI a + unitMI b ≠ γ := fun h => hab fun k => by
              change (unitMI a + unitMI b) k ≤ γ k
              have hk := congrFun h k; simp only [Pi.add_apply] at hk ⊢; omega
            simp [hne]
          rw [hδ, times_zero_fun]
      have hp1 : pairEval (extend2 e (.inr t4)) (spikeMI γ) β
          (repT t4 0) (repT t4 1) (repT t4 2) (repT t4 3) = 0 := by
        unfold pairEval
        rw [hterm0 _ _ _ _ (miOfSlot_four t4).symm,
          hterm0 _ _ _ _ (funext fun k => by have := congrFun (miOfSlot_four t4) k; simp at this ⊢; omega),
          add_zero]
      have hp2 : pairEval (extend2 e (.inr t4)) (spikeMI γ) β
          (repT t4 0) (repT t4 2) (repT t4 1) (repT t4 3) = 0 := by
        unfold pairEval
        rw [hterm0 _ _ _ _ (funext fun k => by have := congrFun (miOfSlot_four t4) k; simp at this ⊢; omega),
          hterm0 _ _ _ _ (funext fun k => by have := congrFun (miOfSlot_four t4) k; simp at this ⊢; omega),
          add_zero]
      have hp3 : pairEval (extend2 e (.inr t4)) (spikeMI γ) β
          (repT t4 0) (repT t4 3) (repT t4 1) (repT t4 2) = 0 := by
        unfold pairEval
        rw [hterm0 _ _ _ _ (funext fun k => by have := congrFun (miOfSlot_four t4) k; simp at this ⊢; omega),
          hterm0 _ _ _ _ (funext fun k => by have := congrFun (miOfSlot_four t4) k; simp at this ⊢; omega),
          add_zero]
      rw [hp1, hp2, hp3, add_zero, add_zero]

/-- Finite set of all shift vectors `Δ : Fin n → ℤ` that can appear in `polyDelta e d Δ`. -/
def validShifts (n d : ℕ) : Finset (Fin n → ℤ) :=
  (Finset.univ.image fun t2 : SymSlotP n 2 => (fun k => (miOfSlot t2 k : ℤ))) ∪
  ((Finset.univ ×ˢ Finset.univ).image fun p : SymSlotP n 4 × SymSlotP n d =>
    (fun k => (miOfSlot p.1 k : ℤ) - (miOfSlot p.2 k : ℤ)))

lemma polyDelta_eq_zero_of_not_mem (e : Density2 n s) (d : ℕ) (Δ : Fin n → ℤ)
    (h : Δ ∉ validShifts n d) : polyDelta e d Δ = 0 := by
  unfold polyDelta
  have h2 : ∀ t2 : SymSlotP n 2, (fun k => (miOfSlot t2 k : ℤ)) ≠ Δ := fun t2 heq =>
    h (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨t2, Finset.mem_univ _, heq⟩))
  have h4 : ∀ (t4 : SymSlotP n 4) (tν : SymSlotP n d),
      (fun k => (miOfSlot t4 k : ℤ) - (miOfSlot tν k : ℤ)) ≠ Δ := fun t4 tν heq =>
    h (Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨(t4, tν), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, heq⟩))
  have hs1 : (if d = 2 then ∑ t2 : SymSlotP n 2,
      if (fun k => (miOfSlot t2 k : ℤ)) = Δ then
        (MvPolynomial.C (2 * extend2 e (.inl t2) 0) : MvPolynomial (Fin n) ℝ)
      else 0
      else 0) = 0 := by
    split_ifs
    · exact Finset.sum_eq_zero fun t2 _ => by simp [h2 t2]
    · rfl
  have hs2 : (∑ t4 : SymSlotP n 4, ∑ tν : SymSlotP n d,
      if (fun k => (miOfSlot t4 k : ℤ) - (miOfSlot tν k : ℤ)) = Δ then
        MvPolynomial.C (extend2 e (.inr t4) (miOfSlot tν)) *
          (pairPoly (repT t4 0) (repT t4 1) (repT t4 2) (repT t4 3) (miOfSlot tν) +
           pairPoly (repT t4 0) (repT t4 2) (repT t4 1) (repT t4 3) (miOfSlot tν) +
           pairPoly (repT t4 0) (repT t4 3) (repT t4 1) (repT t4 2) (miOfSlot tν))
      else 0) = 0 :=
    Finset.sum_eq_zero fun t4 _ => Finset.sum_eq_zero fun tν _ => by simp [h4 t4 tν]
  rw [hs1, hs2, mul_zero, sub_self]

/-- Nonvanishing of `polyDelta`: whenever `valueMap2 e ≠ 0`, there exist `d ≤ 2` and
`Δ₀ ∈ validShifts n d` with `e4` vanishing below degree `d` AND `polyDelta e d Δ₀ ≠ 0`! -/
lemma exists_nonzero_polyDelta (e : Density2 n s) (he : valueMap2 n s e ≠ 0) :
    ∃ (d : ℕ), d ≤ 2 ∧
      (∀ t4 : SymSlotP n 4, ∀ ν : MI n, deg ν < d → extend2 e (.inr t4) ν = 0) ∧
      ∃ Δ₀ ∈ validShifts n d, polyDelta e d Δ₀ ≠ 0 := by
  -- Helper: if `e4 t4₀ (miOfSlot tν₀) ≠ 0` at degree `d ≤ 2`, then `polyDelta e d Δ₀ ≠ 0`!
  have hfrom_e4 (d : ℕ) (_hd : d ≤ 2)
      (_he4_lt : ∀ t4 : SymSlotP n 4, ∀ ν : MI n, deg ν < d → extend2 e (.inr t4) ν = 0)
      (t4₀ : SymSlotP n 4) (tν₀ : SymSlotP n d)
      (hne : extend2 e (.inr t4₀) (miOfSlot tν₀) ≠ 0) :
      ∃ Δ₀ ∈ validShifts n d, polyDelta e d Δ₀ ≠ 0 := by
    let Δ₀ : Fin n → ℤ := fun k => (miOfSlot t4₀ k : ℤ) - (miOfSlot tν₀ k : ℤ)
    refine ⟨Δ₀, Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨(t4₀, tν₀), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, rfl⟩), ?_⟩
    intro hzero
    have hc := congrArg (fun P : MvPolynomial (Fin n) ℝ => P.coeff (finsuppOfMI (miOfSlot tν₀))) hzero
    rw [coeff_zero_eq] at hc
    unfold polyDelta at hc
    rw [coeff_sub_eq, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum] at hc
    have hmetric_coeff :
        (if d = 2 then ∑ t2 : SymSlotP n 2,
          if (fun k => (miOfSlot t2 k : ℤ)) = Δ₀ then
            (MvPolynomial.C (2 * extend2 e (.inl t2) 0) : MvPolynomial (Fin n) ℝ)
          else 0
          else 0).coeff (finsuppOfMI (miOfSlot tν₀)) = 0 := by
      split_ifs with hd2
      · rw [MvPolynomial.coeff_sum]
        refine Finset.sum_eq_zero fun t2 _ => ?_
        split_ifs
        · rw [MvPolynomial.coeff_C]
          have hne0 : finsuppOfMI (miOfSlot tν₀) ≠ 0 := by
            intro h0
            have hdeg := congrArg (fun m : Fin n →₀ ℕ => m.sum fun _ e => e) h0
            rw [finsuppOfMI_sum, deg_miOfSlot] at hdeg
            simp at hdeg; omega
          simp [hne0]
        · exact coeff_zero_eq _
      · exact coeff_zero_eq _
    rw [hmetric_coeff, zero_sub, neg_eq_zero] at hc
    have hinner (t4 : SymSlotP n 4) :
        (∑ tν : SymSlotP n d,
          if (fun k => (miOfSlot t4 k : ℤ) - (miOfSlot tν k : ℤ)) = Δ₀ then
            MvPolynomial.C (extend2 e (.inr t4) (miOfSlot tν)) *
              (pairPoly (repT t4 0) (repT t4 1) (repT t4 2) (repT t4 3) (miOfSlot tν) +
               pairPoly (repT t4 0) (repT t4 2) (repT t4 1) (repT t4 3) (miOfSlot tν) +
               pairPoly (repT t4 0) (repT t4 3) (repT t4 1) (repT t4 2) (miOfSlot tν))
          else 0).coeff (finsuppOfMI (miOfSlot tν₀)) =
        if t4 = t4₀ then
          extend2 e (.inr t4₀) (miOfSlot tν₀) *
            (6 * ∏ i : Fin n, ((Nat.factorial (miOfSlot tν₀ i) : ℝ)⁻¹))
        else 0 := by
      rw [MvPolynomial.coeff_sum]
      rw [Finset.sum_eq_single_of_mem tν₀ (Finset.mem_univ _)]
      · by_cases ht4 : t4 = t4₀
        · subst ht4
          simp only [Δ₀, ↓reduceIte, MvPolynomial.coeff_C_mul, coeff_add_eq,
            pairPoly_coeff_top _ _ _ _ _ _ rfl]
          ring
        · have hnot : (fun k => (miOfSlot t4 k : ℤ) - (miOfSlot tν₀ k : ℤ)) ≠ Δ₀ := by
            intro h
            apply ht4
            apply miOfSlot_injective
            funext k
            have hk := congrFun h k
            simp only [Δ₀] at hk
            omega
          simp [ht4, hnot]
      · intro tν _ htν
        split_ifs
        · rw [MvPolynomial.coeff_C_mul, coeff_add_eq, coeff_add_eq,
            pairPoly_coeff_top _ _ _ _ _ _ ((deg_miOfSlot tν₀).trans (deg_miOfSlot tν).symm),
            pairPoly_coeff_top _ _ _ _ _ _ ((deg_miOfSlot tν₀).trans (deg_miOfSlot tν).symm),
            pairPoly_coeff_top _ _ _ _ _ _ ((deg_miOfSlot tν₀).trans (deg_miOfSlot tν).symm)]
          have hne_mi : miOfSlot tν ≠ miOfSlot tν₀ := fun h => htν (miOfSlot_injective h)
          simp [hne_mi]
        · exact coeff_zero_eq _
    simp_rw [hinner] at hc
    rw [Finset.sum_ite_eq'] at hc
    simp only [Finset.mem_univ, ↓reduceIte] at hc
    have hfac_ne : (∏ i : Fin n, ((Nat.factorial (miOfSlot tν₀ i) : ℝ)⁻¹)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    have hcoeff_ne : (1 / 3 : ℝ) * (extend2 e (.inr t4₀) (miOfSlot tν₀) *
        (6 * ∏ i : Fin n, ((Nat.factorial (miOfSlot tν₀ i) : ℝ)⁻¹))) ≠ 0 :=
      mul_ne_zero (by norm_num) (mul_ne_zero hne (mul_ne_zero (by norm_num) hfac_ne))
    exact hcoeff_ne hc
  -- Now split cleanly on `d = 0, 1, 2`!
  by_cases h0 : ∃ t4 : SymSlotP n 4, extend2 e (.inr t4) 0 ≠ 0
  · obtain ⟨t4₀, ht4₀⟩ := h0
    obtain ⟨tν₀, htν₀⟩ := miOfSlot_surjective (n := n) (d := 0) 0 (by simp [deg])
    refine ⟨0, by omega, fun _ _ h => by omega, ?_⟩
    exact hfrom_e4 0 (by omega) (fun _ _ h => by omega) t4₀ tν₀ (by rwa [htν₀])
  · push Not at h0
    have he4_0 : ∀ t4 : SymSlotP n 4, ∀ ν : MI n, deg ν < 1 → extend2 e (.inr t4) ν = 0 := by
      intro t4 ν hν
      have hν0 : ν = 0 := funext fun i =>
        Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)).trans (Nat.lt_one_iff.mp hν).le)
      rw [hν0]; exact h0 t4
    by_cases h1 : ∃ t4 : SymSlotP n 4, ∃ tν : SymSlotP n 1, extend2 e (.inr t4) (miOfSlot tν) ≠ 0
    · obtain ⟨t4₀, tν₀, hne⟩ := h1
      exact ⟨1, by omega, he4_0, hfrom_e4 1 (by omega) he4_0 t4₀ tν₀ hne⟩
    · push Not at h1
      have he4_1 : ∀ t4 : SymSlotP n 4, ∀ ν : MI n, deg ν < 2 → extend2 e (.inr t4) ν = 0 := by
        intro t4 ν hν
        by_cases hν0 : deg ν = 0
        · exact he4_0 t4 ν (by omega)
        · have hν1 : deg ν = 1 := by omega
          obtain ⟨tν, htν⟩ := miOfSlot_surjective ν hν1
          rw [← htν]; exact h1 t4 tν
      by_cases h2 : ∃ t4 : SymSlotP n 4, ∃ tν : SymSlotP n 2, extend2 e (.inr t4) (miOfSlot tν) ≠ 0
      · obtain ⟨t4₀, tν₀, hne⟩ := h2
        exact ⟨2, le_rfl, he4_1, hfrom_e4 2 le_rfl he4_1 t4₀ tν₀ hne⟩
      · -- All `e4` vanish through degree `2`: since `valueMap2 e ≠ 0`, some `e2 t2₀ 0 ≠ 0`!
        push Not at h2
        have hex2 : ∃ t2 : SymSlotP n 2, extend2 e (.inl t2) 0 ≠ 0 := by
          by_contra hall
          push Not at hall
          apply he
          funext t
          cases t with
          | inl t2 => exact hall t2
          | inr t4 => exact h0 t4
        obtain ⟨t2₀, ht2₀⟩ := hex2
        let Δ₀ : Fin n → ℤ := fun k => (miOfSlot t2₀ k : ℤ)
        refine ⟨2, le_rfl, he4_1, Δ₀, Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨t2₀, Finset.mem_univ _, rfl⟩), ?_⟩
        have hpoly_eq : polyDelta e 2 Δ₀ = MvPolynomial.C (2 * extend2 e (.inl t2₀) 0) := by
          unfold polyDelta
          have he4_zero : (∑ t4 : SymSlotP n 4, ∑ tν : SymSlotP n 2,
              if (fun k => (miOfSlot t4 k : ℤ) - (miOfSlot tν k : ℤ)) = Δ₀ then
                MvPolynomial.C (extend2 e (.inr t4) (miOfSlot tν)) *
                  (pairPoly (repT t4 0) (repT t4 1) (repT t4 2) (repT t4 3) (miOfSlot tν) +
                   pairPoly (repT t4 0) (repT t4 2) (repT t4 1) (repT t4 3) (miOfSlot tν) +
                   pairPoly (repT t4 0) (repT t4 3) (repT t4 1) (repT t4 2) (miOfSlot tν))
              else 0) = 0 :=
            Finset.sum_eq_zero fun t4 _ => Finset.sum_eq_zero fun tν _ => by
              rw [h2 t4 tν, map_zero, zero_mul, ite_self]
          rw [he4_zero, mul_zero, sub_zero]
          simp only [↓reduceIte]
          rw [Finset.sum_eq_single_of_mem t2₀ (Finset.mem_univ _)]
          · simp [Δ₀]
          · intro t2 _ hne
            have hne' : (fun k => (miOfSlot t2 k : ℤ)) ≠ Δ₀ := fun h =>
              hne (miOfSlot_injective (funext fun k => Int.ofNat.inj (congrFun h k)))
            simp [hne']
        rw [hpoly_eq]
        intro hC0
        have := congrArg (MvPolynomial.eval (0 : Fin n → ℝ)) hC0
        simp only [MvPolynomial.eval_C, map_zero] at this
        exact mul_ne_zero two_ne_zero ht2₀ this

/-- Cardinality of the boundary bad set `{α : Box n s | ∃ k, (coord α k : ℤ) + Δ k < 0}`
is at most `d * s ^ (n - 1)` for every `Δ ∈ validShifts n d`! -/
lemma bad_shift_card_le {d : ℕ} (Δ : Fin n → ℤ) (hΔ : Δ ∈ validShifts n d) :
    (Finset.univ.filter fun α : Box n s => ∃ k : Fin n, (coord α k : ℤ) + Δ k < 0).card ≤
      d * s ^ (n - 1) := by
  rcases Finset.mem_union.mp hΔ with h2 | h4
  · rcases Finset.mem_image.mp h2 with ⟨t2, _, rfl⟩
    have hem : (Finset.univ.filter fun α : Box n s =>
        ∃ k : Fin n, (coord α k : ℤ) + (miOfSlot t2 k : ℤ) < 0) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro α _; push Not; intro k; positivity
    rw [hem, Finset.card_empty]; exact Nat.zero_le _
  · rcases Finset.mem_image.mp h4 with ⟨⟨t4, tν⟩, _, rfl⟩
    have hsub : (Finset.univ.filter fun α : Box n s =>
        ∃ k : Fin n, (coord α k : ℤ) + ((miOfSlot t4 k : ℤ) - (miOfSlot tν k : ℤ)) < 0) ⊆
        Finset.univ.biUnion fun k : Fin n =>
          Finset.univ.filter fun α : Box n s => coord α k < miOfSlot tν k := by
      intro α hα
      rcases (Finset.mem_filter.mp hα).2 with ⟨k, hk⟩
      exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩
    have hslice (k : Fin n) :
        (Finset.univ.filter fun α : Box n s => coord α k < miOfSlot tν k).card ≤
          miOfSlot tν k * s ^ (n - 1) := by
      let T := Fin (miOfSlot tν k) × ({j : Fin n // j ≠ k} → Fin s)
      have hcard_T : Fintype.card T = miOfSlot tν k * s ^ (n - 1) := by
        rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
      rw [← hcard_T]
      let g : (Finset.univ.filter fun α : Box n s => coord α k < miOfSlot tν k) → T :=
        fun α => (⟨coord α.val k, (Finset.mem_filter.mp α.property).2⟩,
          fun j => α.val j.val)
      have hginj : Function.Injective g := by
        intro α₁ α₂ h
        apply Subtype.ext; funext j
        by_cases hjk : j = k
        · subst hjk; exact Fin.ext (congrArg (fun p : T => p.1.val) h)
        · exact congrArg (fun p : T => p.2 ⟨j, hjk⟩) h
      rw [← Fintype.card_coe]
      exact Fintype.card_le_of_injective g hginj
    calc (Finset.univ.filter fun α : Box n s =>
          ∃ k : Fin n, (coord α k : ℤ) + ((miOfSlot t4 k : ℤ) - (miOfSlot tν k : ℤ)) < 0).card
        ≤ (Finset.univ.biUnion fun k : Fin n =>
            Finset.univ.filter fun α : Box n s => coord α k < miOfSlot tν k).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ k : Fin n, (Finset.univ.filter fun α : Box n s => coord α k < miOfSlot tν k).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ k : Fin n, miOfSlot tν k * s ^ (n - 1) := Finset.sum_le_sum fun k _ => hslice k
      _ = (∑ k : Fin n, miOfSlot tν k) * s ^ (n - 1) := (Finset.sum_mul ..).symm
      _ = d * s ^ (n - 1) := by rw [← deg, deg_miOfSlot]

/-- **Core Rank Lower Bound for `revPsi2 e`**:
for EVERY `e : Density2 n s` with `valueMap2 n s e ≠ 0`,
`s ^ n - 4 * s ^ (n - 1) ≤ finrank ℝ (LinearMap.range (revPsi2 e))`! -/
theorem revPsi2_rank_ge (e : Density2 n s) (he : valueMap2 n s e ≠ 0) :
    s ^ n - 4 * s ^ (n - 1) ≤ finrank ℝ (LinearMap.range (revPsi2 e)) := by
  obtain ⟨d, hd, he4, Δ₀, hΔ₀_mem, hΔ₀_ne⟩ := exists_nonzero_polyDelta e he
  -- Take the lex-maximal `Δ* ∈ validShifts n d` with `polyDelta e d Δ* ≠ 0`!
  let Active := (validShifts n d).filter fun Δ => polyDelta e d Δ ≠ 0
  have hActive_ne : Active.Nonempty := ⟨Δ₀, Finset.mem_filter.mpr ⟨hΔ₀_mem, hΔ₀_ne⟩⟩
  let ActiveLex := Active.image (toLex : (Fin n → ℤ) → Lex (Fin n → ℤ))
  have hLex_ne : ActiveLex.Nonempty := hActive_ne.image _
  let ΔmaxLex := ActiveLex.max' hLex_ne
  have hmax_mem : ΔmaxLex ∈ ActiveLex := Finset.max'_mem ActiveLex hLex_ne
  let Δstar : Fin n → ℤ := ofLex ΔmaxLex
  have hΔstar_active : Δstar ∈ Active := by
    rcases Finset.mem_image.mp hmax_mem with ⟨Δ, hΔ, hEq⟩
    have : Δstar = Δ := by simp [Δstar, ← hEq]
    rwa [this]
  have hΔstar_valid : Δstar ∈ validShifts n d := (Finset.mem_filter.mp hΔstar_active).1
  have hΔstar_ne : polyDelta e d Δstar ≠ 0 := (Finset.mem_filter.mp hΔstar_active).2
  have hΔstar_max : ∀ Δ : Fin n → ℤ, polyDelta e d Δ ≠ 0 → toLex Δ ≤ toLex Δstar := by
    intro Δ hne
    have hmem : Δ ∈ validShifts n d := by
      by_contra hnot; exact hne (polyDelta_eq_zero_of_not_mem e d Δ hnot)
    have hact : Δ ∈ Active := Finset.mem_filter.mpr ⟨hmem, hne⟩
    exact Finset.le_max' ActiveLex (toLex Δ) (Finset.mem_image.mpr ⟨Δ, hact, rfl⟩)
  -- Good grid points `G ⊆ Box n s`: nonnegative shifted index AND `polyDelta e d Δstar ≠ 0`!
  let G : Finset (Box n s) :=
    Finset.univ.filter fun α =>
      (∀ k : Fin n, 0 ≤ (coord α k : ℤ) + Δstar k) ∧
      (polyDelta e d Δstar).eval (fun k => (coord α k : ℝ)) ≠ 0
  have hG_card : s ^ n - 4 * s ^ (n - 1) ≤ G.card := by
    let B₁ := Finset.univ.filter fun α : Box n s => ∃ k : Fin n, (coord α k : ℤ) + Δstar k < 0
    let B₂ := Finset.univ.filter fun α : Box n s =>
      (polyDelta e d Δstar).eval (fun k => (coord α k : ℝ)) = 0
    have hcov : (Finset.univ : Finset (Box n s)) ⊆ G ∪ (B₁ ∪ B₂) := by
      intro α _
      by_cases h1 : ∀ k : Fin n, 0 ≤ (coord α k : ℤ) + Δstar k
      · by_cases h2 : (polyDelta e d Δstar).eval (fun k => (coord α k : ℝ)) = 0
        · exact Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩))
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩)
      · push Not at h1
        exact Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩))
    have hbox_card : (Finset.univ : Finset (Box n s)).card = s ^ n := by
      simp [Box, Fintype.card_fin]
    have hB1 : B₁.card ≤ 2 * s ^ (n - 1) :=
      (bad_shift_card_le Δstar hΔstar_valid).trans (Nat.mul_le_mul_right _ hd)
    have hB2 : B₂.card ≤ 2 * s ^ (n - 1) :=
      (schwartz_zippel_box (polyDelta e d Δstar) hΔstar_ne).trans
        (Nat.mul_le_mul_right _ ((polyDelta_totalDegree_le e d Δstar).trans hd))
    have htot : s ^ n ≤ G.card + (B₁.card + B₂.card) := by
      calc s ^ n = (Finset.univ : Finset (Box n s)).card := hbox_card.symm
        _ ≤ (G ∪ (B₁ ∪ B₂)).card := Finset.card_le_card hcov
        _ ≤ G.card + (B₁ ∪ B₂).card := Finset.card_union_le _ _
        _ ≤ G.card + (B₁.card + B₂.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
    omega
  -- Shifted multi-index `γ α := (coord α + Δstar).toNat` for `α ∈ G`!
  let γ (α : G) : MI n := fun k => ((coord α.val k : ℤ) + Δstar k).toNat
  have hγ_int (α : G) (k : Fin n) : (γ α k : ℤ) = (coord α.val k : ℤ) + Δstar k :=
    Int.toNat_of_nonneg ((Finset.mem_filter.mp α.property).2.1 k)
  have hΔstar_sum : ∑ k : Fin n, Δstar k = (4 - d : ℕ) := by
    rcases Finset.mem_union.mp hΔstar_valid with h2 | h4
    · rcases Finset.mem_image.mp h2 with ⟨t2, _, hEq⟩
      by_cases hd2 : d = 2
      · subst hd2
        rw [← hEq]; dsimp only
        have h2s : (∑ k : Fin n, miOfSlot t2 k) = 2 := deg_miOfSlot t2
        exact_mod_cast h2s
      · have hex4 : ∃ t4 : SymSlotP n 4, ∃ tν : SymSlotP n d,
            (fun k => (miOfSlot t4 k : ℤ) - (miOfSlot tν k : ℤ)) = Δstar := by
          by_contra hall
          push Not at hall
          apply hΔstar_ne
          unfold polyDelta
          simp only [hd2, ↓reduceIte, zero_sub, neg_eq_zero]
          have hs0 : (∑ t4 : SymSlotP n 4, ∑ tν : SymSlotP n d,
              if (fun k => (miOfSlot t4 k : ℤ) - (miOfSlot tν k : ℤ)) = Δstar then
                MvPolynomial.C (extend2 e (.inr t4) (miOfSlot tν)) *
                  (pairPoly (repT t4 0) (repT t4 1) (repT t4 2) (repT t4 3) (miOfSlot tν) +
                   pairPoly (repT t4 0) (repT t4 2) (repT t4 1) (repT t4 3) (miOfSlot tν) +
                   pairPoly (repT t4 0) (repT t4 3) (repT t4 1) (repT t4 2) (miOfSlot tν))
              else 0) = 0 :=
            Finset.sum_eq_zero fun t4 _ => Finset.sum_eq_zero fun tν _ => by simp [hall t4 tν]
          rw [hs0, mul_zero]
        obtain ⟨t4, tν, h4eq⟩ := hex4
        rw [← h4eq, Finset.sum_sub_distrib]
        have h4s : (∑ k : Fin n, (miOfSlot t4 k : ℤ)) = 4 := by norm_cast; exact deg_miOfSlot t4
        have hνs : (∑ k : Fin n, (miOfSlot tν k : ℤ)) = d := by norm_cast; exact deg_miOfSlot tν
        rw [h4s, hνs]; omega
    · rcases Finset.mem_image.mp h4 with ⟨⟨t4, tν⟩, _, h4eq⟩
      rw [← h4eq, Finset.sum_sub_distrib]
      have h4s : (∑ k : Fin n, (miOfSlot t4 k : ℤ)) = 4 := by norm_cast; exact deg_miOfSlot t4
      have hνs : (∑ k : Fin n, (miOfSlot tν k : ℤ)) = d := by norm_cast; exact deg_miOfSlot tν
      rw [h4s, hνs]; omega
  have hγ_deg (α : G) : deg (γ α) = deg (coord α.val) + (4 - d) := by
    have hz : (deg (γ α) : ℤ) = (deg (coord α.val) : ℤ) + ((4 - d : ℕ) : ℤ) := by
      unfold deg
      rw [Nat.cast_sum, Nat.cast_sum, ← hΔstar_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => hγ_int α k
    omega
  -- Show `{revPsi2 e (spikeMI (γ α)) | α : G}` is linearly independent in `range (revPsi2 e)`!
  let v : G → LinearMap.range (revPsi2 e) := fun α => ⟨revPsi2 e (spikeMI (γ α)), ⟨_, rfl⟩⟩
  have hv_li : LinearIndependent ℝ v := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc
    by_contra hne_all
    push Not at hne_all
    let Supp := Finset.univ.filter fun α : G => c α ≠ 0
    have hSupp_ne : Supp.Nonempty := by
      obtain ⟨α, hα⟩ := hne_all; exact ⟨α, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα⟩⟩
    -- Pick `α₀ ∈ Supp` minimizing `(deg (coord α.val), toLex (fun k => (coord α.val k : ℤ)))`!
    let key (α : G) : ℕ ×ₗ Lex (Fin n → ℤ) :=
      toLex (deg (coord α.val), toLex fun k => (coord α.val k : ℤ))
    obtain ⟨α₀, hα₀_mem, hα₀_min⟩ := Supp.exists_min_image key hSupp_ne
    have hα₀_ne : c α₀ ≠ 0 := (Finset.mem_filter.mp hα₀_mem).2
    -- Evaluate `hc` at `β = α₀.val`!
    have hval := congrFun (congrArg Subtype.val hc) α₀.val
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Submodule.coe_zero, Pi.zero_apply] at hval
    change (∑ α : G, c α * revPsi2 e (spikeMI (γ α)) α₀.val) = 0 at hval
    have hsingle :
        (∑ α : G, c α * revPsi2 e (spikeMI (γ α)) α₀.val) =
          c α₀ * revPsi2 e (spikeMI (γ α₀)) α₀.val := by
      rw [Finset.sum_eq_single_of_mem α₀ (Finset.mem_univ _)]
      intro α _ hne
      by_cases hcα : c α = 0
      · rw [hcα, zero_mul]
      · have hα_supp : α ∈ Supp := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcα⟩
        have hle := hα₀_min α hα_supp
        have hdeg_le : deg (coord α₀.val) ≤ deg (coord α.val) := by
          rcases Prod.Lex.le_iff.mp hle with hlt | ⟨heq, _⟩
          · exact hlt.le
          · exact heq.le
        by_cases hdeg_lt : deg (coord α₀.val) < deg (coord α.val)
        · have hrev0 : revPsi2 e (spikeMI (γ α)) α₀.val = 0 :=
            revPsi2_spike_eq_zero_of_deg_lt e d hd he4 α₀.val (γ α) (by rw [hγ_deg α]; omega)
          rw [hrev0, mul_zero]
        · have hdeg_eq : deg (coord α₀.val) = deg (coord α.val) := by omega
          have hrev_eq : revPsi2 e (spikeMI (γ α)) α₀.val =
              (polyDelta e d (fun k => (γ α k : ℤ) - (coord α₀.val k : ℤ))).eval
                (fun k => (coord α₀.val k : ℝ)) :=
            revPsi2_spike_eq_polyDelta e d hd he4 α₀.val (γ α) (by rw [hγ_deg α, hdeg_eq])
          rw [hrev_eq]
          let Δ' : Fin n → ℤ := fun k => (γ α k : ℤ) - (coord α₀.val k : ℤ)
          by_cases hP0 : polyDelta e d Δ' = 0
          · rw [hP0, map_zero, mul_zero]
          · exfalso
            have hΔle : toLex Δ' ≤ toLex Δstar := hΔstar_max Δ' hP0
            have hlex_le : toLex (fun k => (coord α₀.val k : ℤ)) ≤
                toLex (fun k => (coord α.val k : ℤ)) := by
              rcases Prod.Lex.le_iff.mp hle with hlt | ⟨_, h2⟩
              · exfalso
                change deg (coord α₀.val) < deg (coord α.val) at hlt
                omega
              · exact h2
            have hlex_lt : toLex (fun k => (coord α₀.val k : ℤ)) <
                toLex (fun k => (coord α.val k : ℤ)) := by
              refine lt_of_le_of_ne hlex_le ?_
              intro heq
              apply hne
              apply Subtype.ext; funext k; apply Fin.ext
              have := congrFun (congrArg ofLex heq) k
              exact Int.ofNat.inj this.symm
            obtain ⟨k₀, hprev, hlt_k₀⟩ := hlex_lt
            have hΔlt : toLex Δstar < toLex Δ' := by
              refine ⟨k₀, fun j hj => ?_, ?_⟩
              · change Δstar j = (γ α j : ℤ) - (coord α₀.val j : ℤ)
                rw [hγ_int α j]
                have hj' : (coord α₀.val j : ℤ) = (coord α.val j : ℤ) := hprev j hj
                omega
              · change Δstar k₀ < (γ α k₀ : ℤ) - (coord α₀.val k₀ : ℤ)
                rw [hγ_int α k₀]
                have hk' : (coord α₀.val k₀ : ℤ) < (coord α.val k₀ : ℤ) := hlt_k₀
                omega
            exact not_lt_of_ge hΔle hΔlt
    rw [hsingle] at hval
    have hdiag_eq : revPsi2 e (spikeMI (γ α₀)) α₀.val =
        (polyDelta e d Δstar).eval (fun k => (coord α₀.val k : ℝ)) := by
      have h := revPsi2_spike_eq_polyDelta e d hd he4 α₀.val (γ α₀) (hγ_deg α₀)
      have hΔ : (fun k => (γ α₀ k : ℤ) - (coord α₀.val k : ℤ)) = Δstar := funext fun k => by
        rw [hγ_int α₀ k]; ring
      rwa [hΔ] at h
    rw [hdiag_eq] at hval
    have hdiag_ne : (polyDelta e d Δstar).eval (fun k => (coord α₀.val k : ℝ)) ≠ 0 :=
      (Finset.mem_filter.mp α₀.property).2.2
    exact mul_ne_zero hα₀_ne hdiag_ne hval
  calc s ^ n - 4 * s ^ (n - 1) ≤ G.card := hG_card
    _ = Fintype.card G := (Fintype.card_coe G).symm
    _ ≤ finrank ℝ (LinearMap.range (revPsi2 e)) := hv_li.fintype_card_le_finrank

/-- Across all `q` independent output coordinates, `finrank (range (A_Psi2.flip e)) ≥ q * (s^n - 4 * s^(n-1))`! -/
theorem A_Psi2_rank_ge (e : Density2 n s) (he : valueMap2 n s e ≠ 0) :
    q * (s ^ n - 4 * s ^ (n - 1)) ≤
      finrank ℝ (LinearMap.range ((A_Psi2 n s q).flip e)) := by
  have h1 := revPsi2_rank_ge e he
  let R := LinearMap.range (revPsi2 e)
  let b := Module.finBasis ℝ R
  have hpull (i : Fin (finrank ℝ R)) : ∃ Y : Scalar n ℝ, revPsi2 e Y = (b i).val :=
    (b i).property
  choose Yb hYb using hpull
  let vecs : (Fin q × Fin (finrank ℝ R)) → LinearMap.range ((A_Psi2 n s q).flip e) :=
    fun ri => ⟨(A_Psi2 n s q).flip e (Pi.single ri.1 (Yb ri.2)), ⟨_, rfl⟩⟩
  have hli : LinearIndependent ℝ vecs := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc ⟨r, i⟩
    have hsum_r : ∑ j : Fin (finrank ℝ R), c (r, j) • b j = 0 := by
      apply Subtype.ext
      funext α
      have hpt := congrFun (congrArg Subtype.val hc) (r, α)
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Submodule.coe_zero, Pi.zero_apply, Fintype.sum_prod_type] at hpt ⊢
      rw [Finset.sum_eq_single_of_mem r (Finset.mem_univ _)] at hpt
      · convert hpt using 1
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 1
        change (b j).val α = revPsi2 e ((Pi.single r (Yb j) : Jet n (Fin q) ℝ) r) α
        rw [Pi.single_eq_same, hYb j]
      · intro r' _ hr'
        refine Finset.sum_eq_zero fun j _ => ?_
        have h0 : revPsi2 e ((Pi.single r' (Yb j) : Jet n (Fin q) ℝ) r) α = 0 := by
          rw [Pi.single_eq_of_ne (Ne.symm hr'), map_zero]; rfl
        change c (r', j) * revPsi2 e ((Pi.single r' (Yb j) : Jet n (Fin q) ℝ) r) α = 0
        rw [h0, mul_zero]
    exact Fintype.linearIndependent_iff.mp b.linearIndependent (fun j => c (r, j)) hsum_r i
  calc q * (s ^ n - 4 * s ^ (n - 1))
      ≤ q * finrank ℝ R := Nat.mul_le_mul_left q h1
    _ = Fintype.card (Fin q × Fin (finrank ℝ R)) := by
        rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    _ ≤ finrank ℝ (LinearMap.range ((A_Psi2 n s q).flip e)) := hli.fintype_card_le_finrank

/-- Explicit box side length `side2 n` ensuring `finrank (Density2 n s) < q * (s^n - 4 * s^(n-1))`
for EVERY `n ≥ 1` and EVERY `q > qThreshold n = s_{n,2} + s_{n,4}`! -/
def side2 (n : ℕ) : ℕ :=
  (qThreshold n + 1) * 3 ^ n + 4 * (qThreshold n + 1) + 5

/-- Elementary binomial upper bound `(s + 2)^n ≤ s^n + 3^n * s^(n - 1)` for `n ≥ 1, s ≥ 1`. -/
lemma add_two_pow_le {n s : ℕ} (hn : 0 < n) (hs : 1 ≤ s) :
    (s + 2) ^ n ≤ s ^ n + 3 ^ n * s ^ (n - 1) := by
  have h1 : (s + 2) ^ n = ∑ k ∈ Finset.range (n + 1), s ^ (n - k) * 2 ^ k * n.choose k := by
    rw [add_comm s 2, add_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Nat.cast_id]
    ring
  rw [h1, Finset.sum_range_succ']
  simp only [Nat.sub_zero, pow_zero, mul_one, Nat.choose_zero_right, add_comm _ (s ^ n)]
  apply Nat.add_le_add_left
  have hsum_le :
      (∑ k ∈ Finset.range n, s ^ (n - (k + 1)) * 2 ^ (k + 1) * n.choose (k + 1)) ≤
      (∑ k ∈ Finset.range n, 2 ^ (k + 1) * n.choose (k + 1)) * s ^ (n - 1) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    have hpow : s ^ (n - (k + 1)) ≤ s ^ (n - 1) := Nat.pow_le_pow_right hs (by omega)
    calc s ^ (n - (k + 1)) * 2 ^ (k + 1) * n.choose (k + 1)
        = (2 ^ (k + 1) * n.choose (k + 1)) * s ^ (n - (k + 1)) := by ring
      _ ≤ (2 ^ (k + 1) * n.choose (k + 1)) * s ^ (n - 1) := Nat.mul_le_mul_left _ hpow
  refine hsum_le.trans (Nat.mul_le_mul_right _ ?_)
  have h3 : 3 ^ n = (∑ k ∈ Finset.range n, 2 ^ (k + 1) * n.choose (k + 1)) + 1 := by
    have h := add_pow (2 : ℕ) 1 n
    norm_num at h
    rw [h, Finset.sum_range_succ']
    simp
  omega

/-- Strict dimension gap at `s = side2 n` for EVERY `n ≥ 1` and `q > qThreshold n`! -/
theorem psi2_codim_gap {n q : ℕ} (hn : 0 < n) (hq : qThreshold n < q) :
    finrank ℝ (Density2 n (side2 n)) <
      q * ((side2 n) ^ n - 4 * (side2 n) ^ (n - 1)) := by
  let s := side2 n
  let T := qThreshold n
  have hs_ge : 5 ≤ s := by unfold s side2; omega
  have hbox_card (m : ℕ) : Fintype.card (Box n m) = m ^ n := by
    simp [Box, Fintype.card_fin]
  have hfin : finrank ℝ (Density2 n s) = T * (s + 2) ^ n := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, slot2_card, hbox_card]
  rw [hfin]
  have hsn : s ^ n = s * s ^ (n - 1) := by
    cases n with
    | zero => omega
    | succ m => simp [pow_succ']
  have hpos : 0 < s ^ (n - 1) := Nat.pow_pos (by omega)
  have hsub : s ^ n - 4 * s ^ (n - 1) = (s - 4) * s ^ (n - 1) := by
    rw [hsn, Nat.mul_sub_right_distrib]
  have hT_le : T * (s + 2) ^ n ≤ T * s ^ n + T * 3 ^ n * s ^ (n - 1) := by
    calc T * (s + 2) ^ n ≤ T * (s ^ n + 3 ^ n * s ^ (n - 1)) :=
          Nat.mul_le_mul_left T (add_two_pow_le hn (by omega))
      _ = T * s ^ n + T * 3 ^ n * s ^ (n - 1) := by ring
  have hq_ge : T + 1 ≤ q := hq
  have hrhs_ge : (T + 1) * (s ^ n - 4 * s ^ (n - 1)) ≤ q * (s ^ n - 4 * s ^ (n - 1)) :=
    Nat.mul_le_mul_right _ hq_ge
  have hstrict : T * s ^ n + T * 3 ^ n * s ^ (n - 1) < (T + 1) * (s ^ n - 4 * s ^ (n - 1)) := by
    rw [hsub, hsn]
    have hcoeff : T * s + T * 3 ^ n < (T + 1) * (s - 4) := by
      have h4 : 4 ≤ s := by omega
      have hT : T * 3 ^ n + 4 * (T + 1) < s := by
        unfold s side2 T
        have h3pos : 0 < 3 ^ n := Nat.pow_pos (by decide)
        nlinarith
      zify [h4]
      linarith
    calc T * (s * s ^ (n - 1)) + T * 3 ^ n * s ^ (n - 1)
        = (T * s + T * 3 ^ n) * s ^ (n - 1) := by ring
      _ < (T + 1) * (s - 4) * s ^ (n - 1) := Nat.mul_lt_mul_of_pos_right hcoeff hpos
      _ = (T + 1) * ((s - 4) * s ^ (n - 1)) := by ring
  exact lt_of_le_of_lt hT_le (lt_of_lt_of_le hstrict hrhs_ge)

/-- Real determinant seed for Gromov 73–74 via `Engine.seed_of_codim`! -/
theorem psi2_real_seed {n q : ℕ} (hn : 0 < n) (hq : qThreshold n < q) :
    ∃ (m : ℕ) (f : Fin m → Density2 n (side2 n))
      (π : Outputs2 n (side2 n) q →ₗ[ℝ] (Fin m → ℝ)) (Z₀ : Jet n (Fin q) ℝ),
      Gromov.Pencil.minor (A_Psi2 n (side2 n) q) f π Z₀ = 1 ∧
      ∀ (Z : Jet n (Fin q) ℝ) (e : Density2 n (side2 n)),
        let M := Gromov.Pencil.minor (A_Psi2 n (side2 n) q) f π Z
        M.det ^ 2 • valueMap2 n (side2 n) e =
          M.det • valueMap2 n (side2 n) (∑ i, (M.adjugate *ᵥ π (A_Psi2 n (side2 n) q Z e)) i • f i) := by
  exact seed_of_codim (A_Psi2 n (side2 n) q) (valueMap2 n (side2 n)) fun e he =>
    (psi2_codim_gap hn hq).trans_le (A_Psi2_rank_ge e he)

end RealPencil

/-! ### 5. Universal Polynomial Multiplier Lift (`higher_isometric_universal_seed`) -/

section UniversalLift

variable {n q : ℕ}

/-- Observed row `wordDT q (word_exists α).choose (F_Psi2 n q r)` in `equationsT (F_Psi2 n q)`. -/
def obsPsi2 (r : Fin q) (α : MI n) : RowT n q (Slot2 n) :=
  wordDT q (word_exists α).choose (F_Psi2 n q r)

lemma obsPsi2_mem (r : Fin q) (α : MI n) : obsPsi2 r α ∈ equationsT (F_Psi2 n q) :=
  wordT_mem (F_Psi2 n q) r _

private lemma wordDT_const_smul (q : ℕ) {T : Type} (c : ℝ) (l : List (Fin n)) (w : RowT n q T) :
    wordDT q l ((MvPolynomial.C c : RingX n q) • w) = (MvPolynomial.C c : RingX n q) • wordDT q l w := by
  induction l generalizing w with
  | nil => rfl
  | cons i l ih =>
    change wordDT q l (nextT q i ((MvPolynomial.C c : RingX n q) • w)) = _
    rw [nextT_product]
    have hC0 : rationalTotal q i (MvPolynomial.C c : RingX n q) = 0 := by
      change total q i (MvPolynomial.C c : RingX n q) = 0
      simp
    rw [hC0, zero_smul, zero_add]
    exact ih (nextT q i w)

private lemma agrees2_1 {s : ℕ} (u : SlotT n (Slot2 n) → ℝ) (t : Slot2 n) (α : Box n s)
    (b : Fin n) (Y : Scalar n ℝ) :
    times (fun c => u (t, c)) Y (coord α + unitMI b) =
      times (extend2 (restrict2 s u) t) Y (coord α + unitMI b) := by
  rw [times_symm, times_symm (extend2 _ t)]
  apply times_agree
  intro β hβ
  have hlt : ∀ j : Fin n, β j < s + 2 := fun j => by
    have ha : coord α j < s := (α j).isLt
    have h1 : β j ≤ (coord α + unitMI b) j := hβ j
    have h3 : (unitMI b) j ≤ 1 := by by_cases h : j = b <;> simp [unitMI, h]
    simp only [Pi.add_apply] at h1; omega
  unfold extend2
  rw [dite_eq_left hlt]
  rfl

private lemma agrees2_2 {s : ℕ} (u : SlotT n (Slot2 n) → ℝ) (t : Slot2 n) (α : Box n s)
    (c d : Fin n) (Y : Scalar n ℝ) :
    times (fun β => u (t, β)) Y (coord α + unitMI c + unitMI d) =
      times (extend2 (restrict2 s u) t) Y (coord α + unitMI c + unitMI d) := by
  rw [times_symm, times_symm (extend2 _ t)]
  apply times_agree
  intro β hβ
  have hlt : ∀ j : Fin n, β j < s + 2 := fun j => by
    have ha : coord α j < s := (α j).isLt
    have h1 : β j ≤ (coord α + unitMI c + unitMI d) j := hβ j
    have h3 : (unitMI c) j ≤ 1 := by by_cases h : j = c <;> simp [unitMI, h]
    have h4 : (unitMI d) j ≤ 1 := by by_cases h : j = d <;> simp [unitMI, h]
    simp only [Pi.add_apply] at h1; omega
  unfold extend2
  rw [dite_eq_left hlt]
  rfl

private lemma testT_obsPsi2_gramRow (Z : Jet n (Fin q) ℝ) (u : SlotT n (Slot2 n) → ℝ)
    (t4 : SymSlotP n 4) (r : Fin q) (J : Fin 4 → Fin n) (α : Box n (side2 n)) :
    atJet Z (testT q u (wordDT q (word_exists (coord α)).choose (gramRow t4 r J))) =
      pairEval (extend2 (restrict2 (side2 n) u) (.inr t4)) (Z r) α (J 0) (J 1) (J 2) (J 3) := by
  have hsingle (a b c d : Fin n) :
      atJet Z (testT q u (wordDT q (word_exists (coord α)).choose
        (nextT q c (nextT q d (Finsupp.single (Sum.inr t4, 0)
          (MvPolynomial.X (r, unitMI a + unitMI b))))))) =
        times (extend2 (restrict2 (side2 n) u) (Sum.inr t4)) (delta a (delta b (Z r)))
          (coord α + unitMI c + unitMI d) := by
    have hword :
        wordDT q (word_exists (coord α)).choose
          (nextT q c (nextT q d (Finsupp.single ((Sum.inr t4 : Slot2 n), 0)
            (MvPolynomial.X (r, unitMI a + unitMI b))))) =
        wordDT q (d :: c :: (word_exists (coord α)).choose)
          (Finsupp.single ((Sum.inr t4 : Slot2 n), 0) (MvPolynomial.X (r, unitMI a + unitMI b))) := rfl
    rw [hword, wordDT_single_test]
    have hord : ∀ j : Fin n, (d :: c :: (word_exists (coord α)).choose).count j =
        (coord α + unitMI c + unitMI d) j := by
      intro j
      simp only [List.count_cons, Pi.add_apply, unitMI,
        (word_exists (coord α)).choose_spec j]
      by_cases hjc : c = j <;> by_cases hjd : d = j <;> simp [hjc, hjd, Ne.symm]
    have hjet : jetEval Z (MvPolynomial.X (r, unitMI a + unitMI b)) = delta a (delta b (Z r)) := by
      funext β
      rw [jetEval_X]
      unfold delta
      dsimp only
      congr 1; funext j; simp only [Pi.add_apply]; omega
    have hadd0 : (fun β => u (Sum.inr t4, β + 0)) = fun β => u (Sum.inr t4, β) := by funext β; simp
    rw [hjet, hadd0, ← times_word _ _ _ _ hord]
    exact agrees2_2 u (Sum.inr t4) α c d _
  unfold gramRow pairEval
  rw [map_add, map_add, map_add, hsingle (J 0) (J 1) (J 2) (J 3), hsingle (J 2) (J 3) (J 0) (J 1)]

/-- Exact evaluation identity linking `obsPsi2` to `A_Psi2`! -/
theorem testT_obsPsi2 (Z : Jet n (Fin q) ℝ) (u : SlotT n (Slot2 n) → ℝ)
    (r : Fin q) (α : Box n (side2 n)) :
    atJet Z (testT q u (obsPsi2 r (coord α))) =
      A_Psi2 n (side2 n) q Z (restrict2 (side2 n) u) (r, α) := by
  unfold obsPsi2 F_Psi2
  have ec (x : ℝ) : atJet Z (MvPolynomial.C x) = x := MvPolynomial.eval_C _
  rw [map_add, map_add, map_add, wordDT_const_smul, map_smul, smul_eq_mul, map_mul,
    ec, map_sum, map_sum, map_sum, map_sum, map_sum, map_sum]
  change (∑ t2 : SymSlotP n 2, _) + (-(1 / 3 : ℝ)) * (∑ t4 : SymSlotP n 4, _) =
    (∑ t2 : SymSlotP n 2, _) - (1 / 3 : ℝ) * (∑ t4 : SymSlotP n 4, _)
  have hmetric (t2 : SymSlotP n 2) :
      atJet Z (testT q u (wordDT q (word_exists (coord α)).choose
        (nextT q (repT t2 1) (Finsupp.single (Sum.inl t2, 0) (U r (repT t2 0))) +
         nextT q (repT t2 0) (Finsupp.single (Sum.inl t2, 0) (U r (repT t2 1)))))) =
      times (extend2 (restrict2 (side2 n) u) (Sum.inl t2)) (delta (repT t2 0) (Z r))
          (coord α + unitMI (repT t2 1)) +
      times (extend2 (restrict2 (side2 n) u) (Sum.inl t2)) (delta (repT t2 1) (Z r))
          (coord α + unitMI (repT t2 0)) := by
    have h1 (a b : Fin n) :
        atJet Z (testT q u (wordDT q (word_exists (coord α)).choose
          (nextT q b (Finsupp.single (Sum.inl t2, 0) (U r a))))) =
        times (extend2 (restrict2 (side2 n) u) (Sum.inl t2)) (delta a (Z r)) (coord α + unitMI b) := by
      have hword : wordDT q (word_exists (coord α)).choose
          (nextT q b (Finsupp.single ((Sum.inl t2 : Slot2 n), 0) (U r a))) =
          wordDT q (b :: (word_exists (coord α)).choose)
            (Finsupp.single ((Sum.inl t2 : Slot2 n), 0) (U r a)) := rfl
      rw [hword, wordDT_single_test]
      have hord : ∀ j : Fin n, (b :: (word_exists (coord α)).choose).count j =
          (coord α + unitMI b) j := by
        intro j
        simp only [List.count_cons, Pi.add_apply, unitMI,
          (word_exists (coord α)).choose_spec j]
        by_cases h : b = j <;> simp [h, Ne.symm]
      have hadd0 : (fun β => u (Sum.inl t2, β + 0)) = fun β => u (Sum.inl t2, β) := by funext β; simp
      rw [jetEval_U, hadd0, ← times_word _ _ _ _ hord]
      exact agrees2_1 u (Sum.inl t2) α b _
    rw [map_add, map_add, map_add, h1 (repT t2 0) (repT t2 1), h1 (repT t2 1) (repT t2 0)]
  have hextr (t4 : SymSlotP n 4) :
      atJet Z (testT q u (wordDT q (word_exists (coord α)).choose
        (gramRow t4 r (repT t4) +
         gramRow t4 r ![repT t4 0, repT t4 2, repT t4 1, repT t4 3] +
         gramRow t4 r ![repT t4 0, repT t4 3, repT t4 1, repT t4 2]))) =
      pairEval (extend2 (restrict2 (side2 n) u) (.inr t4)) (Z r) α
        (repT t4 0) (repT t4 1) (repT t4 2) (repT t4 3) +
      pairEval (extend2 (restrict2 (side2 n) u) (.inr t4)) (Z r) α
        (repT t4 0) (repT t4 2) (repT t4 1) (repT t4 3) +
      pairEval (extend2 (restrict2 (side2 n) u) (.inr t4)) (Z r) α
        (repT t4 0) (repT t4 3) (repT t4 1) (repT t4 2) := by
    simp only [map_add, testT_obsPsi2_gramRow, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
  simp_rw [hmetric, hextr]
  ring

/-- **Main Universal Seed Theorem for Gromov Items 73–74 (`l = 2`)**:
for EVERY `n ≥ 1` and EVERY `q > qThreshold n = s_{n,2} + s_{n,4}`, there exists a NONZERO
universal polynomial multiplier `b ∈ idealPsi2 n q`! -/
theorem higher_isometric_universal_seed {n q : ℕ} (hn : 0 < n) (hq : qThreshold n < q) :
    ∃ b : RingX n q, b ∈ idealPsi2 n q ∧ b ≠ 0 := by
  obtain ⟨m, f, π, Z₀, hu, hcr⟩ := psi2_real_seed hn hq
  -- Represent each linear functional `π · i` as a finite linear combination of output slots `(r, α)`!
  let c (i : Fin m) (p : Fin q × Box n (side2 n)) : ℝ := π (Pi.single p 1) i
  have hπ_expand (w : Outputs2 n (side2 n) q) (i : Fin m) :
      π w i = ∑ p : Fin q × Box n (side2 n), c i p * w p := by
    have hw : w = ∑ p : Fin q × Box n (side2 n), w p • Pi.single p (1 : ℝ) := by
      funext p'
      rw [Finset.sum_apply, Finset.sum_eq_single_of_mem p' (Finset.mem_univ _)]
      · simp
      · intro p _ hp; simp [Ne.symm hp]
    conv_lhs => rw [hw]
    rw [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  -- Build the polynomial matrix `M_poly : Matrix (Fin m) (Fin m) (RingX n q)`!
  let combRow (i : Fin m) : RowT n q (Slot2 n) :=
    ∑ p : Fin q × Box n (side2 n), (MvPolynomial.C (c i p) : RingX n q) • obsPsi2 p.1 (coord p.2)
  have hcomb_mem (i : Fin m) : combRow i ∈ equationsT (F_Psi2 n q) :=
    Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (obsPsi2_mem p.1 (coord p.2))
  let extFn (j : Fin m) : SlotT n (Slot2 n) → ℝ := fun s => extend2 (f j) s.1 s.2
  let M_poly : Matrix (Fin m) (Fin m) (RingX n q) :=
    Matrix.of fun i j => testT q (extFn j) (combRow i)
  have hM_eval (Z : Jet n (Fin q) ℝ) :
      (atJet Z).mapMatrix M_poly = Gromov.Pencil.minor (A_Psi2 n (side2 n) q) f π Z := by
    have ec (x : ℝ) : atJet Z (MvPolynomial.C x) = x := MvPolynomial.eval_C _
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, M_poly, Matrix.of_apply,
      Gromov.Pencil.minor, combRow, map_sum, map_smul, smul_eq_mul, hπ_expand]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_mul, ec, testT_obsPsi2]
    have hres : restrict2 (side2 n) (extFn j) = f j := by
      funext ⟨t, α⟩
      have hlt : ∀ k : Fin n, coord α k < side2 n + 2 := fun k => (α k).isLt
      simp only [restrict2, extFn, extend2, dite_eq_left hlt]
      rfl
    rw [hres]
  let b : RingX n q := M_poly.det ^ 2
  refine ⟨b, ?_, ?_⟩
  · -- Show `b ∈ idealPsi2 n q`, i.e., `b • valueRowT q s ∈ equationsT (F_Psi2 n q)` for all `s : Slot2 n`!
    intro s
    let coeff (i : Fin m) : RingX n q :=
      M_poly.det * ∑ j : Fin m, M_poly.adjugate j i * MvPolynomial.C (valueMap2 n (side2 n) (f j) s)
    let rhs : RowT n q (Slot2 n) := ∑ i : Fin m, coeff i • combRow i
    have hrhs_mem : rhs ∈ equationsT (F_Psi2 n q) :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hcomb_mem i)
    suffices h_eq : b • valueRowT q s = rhs by
      rw [h_eq]; exact hrhs_mem
    apply rowT_ext
    intro Z u
    have ec (x : ℝ) : atJet Z (MvPolynomial.C x) = x := MvPolynomial.eval_C _
    let M := Gromov.Pencil.minor (A_Psi2 n (side2 n) q) f π Z
    have hdet : atJet Z M_poly.det = M.det := by
      rw [RingHom.map_det, hM_eval]
    have hadj (j i : Fin m) : atJet Z (M_poly.adjugate j i) = M.adjugate j i := by
      have h := RingHom.map_adjugate (atJet Z) M_poly
      rw [hM_eval] at h
      exact congrFun (congrFun h j) i
    have hlhs : atJet Z (testT q u (b • valueRowT q s)) = M.det ^ 2 * u (s, 0) := by
      rw [map_smul, smul_eq_mul, valueRowT, testT_single, one_mul, map_mul, map_pow, hdet, ec]
    have hrhs : atJet Z (testT q u rhs) =
        M.det * valueMap2 n (side2 n)
          (∑ j : Fin m, (M.adjugate *ᵥ π (A_Psi2 n (side2 n) q Z (restrict2 (side2 n) u))) j • f j) s := by
      have hcomb_eval (i : Fin m) :
          atJet Z (testT q u (combRow i)) = π (A_Psi2 n (side2 n) q Z (restrict2 (side2 n) u)) i := by
        simp only [combRow, map_sum, map_smul, smul_eq_mul, hπ_expand]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [map_mul, ec, testT_obsPsi2]
      simp only [rhs, coeff, map_sum, map_smul, smul_eq_mul, map_mul, hdet, hadj, ec, hcomb_eval,
        Finset.sum_apply, Pi.smul_apply, Matrix.mulVec, dotProduct]
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    rw [hlhs, hrhs]
    have hcr_s := congrFun (hcr Z (restrict2 (side2 n) u)) s
    have hval_u : valueMap2 n (side2 n) (restrict2 (side2 n) u) s = u (s, 0) := by
      have h0 : ∀ k : Fin n, (0 : MI n) k < side2 n + 2 := fun _ => Nat.succ_pos _
      change extend2 (restrict2 (side2 n) u) s 0 = u (s, 0)
      unfold extend2 restrict2
      rw [dite_eq_left h0]
      rfl
    simpa only [Pi.smul_apply, smul_eq_mul, hval_u] using hcr_s
  · -- Show `b ≠ 0` by evaluating at `Z₀` where `M = 1`!
    intro h0
    have h1 := congrArg (atJet Z₀) h0
    rw [map_zero] at h1
    change atJet Z₀ (M_poly.det ^ 2) = 0 at h1
    rw [map_pow, RingHom.map_det, hM_eval, hu, Matrix.det_one, one_pow] at h1
    exact one_ne_zero h1

end UniversalLift

end HigherOrderPDE.HigherIsometric
end
