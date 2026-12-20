module

public import higher_order_pde.higher_isometric.all_points.symmetry

@[expose] public section

/-!
Universal Douglis–Nirenberg weighted power descent for Gromov Items 73–74 (`Psi2`),
generic prime-avoidance bridge (`avoids_of_exclusion`), and complete all-points openness
for `n = 1, q > qThreshold 1 = 2`.

Douglis–Nirenberg weight assignment on `SlotT n (Slot2 n)`:
- `dnWeight (.inl t2, β) := deg β + 1`  (metric slots carry weight +1),
- `dnWeight (.inr t4, β) := deg β`      (quartic slots carry weight 0).

Main universal theorems (valid for ALL `n ≥ 1`, ALL `q > qThreshold n`):
1. `clearsDN_exists_of_mem`: `f ∈ P ∈ (idealPsi2 n q).minimalPrimes` implies `∃ M, ClearsDN P f M`.
2. `clearsDN_zero_false`: `ClearsDN (ker p) f 0` contradicts `Independent p (indices n q 2)`.
3. `clearsDN_step_of_symbol`: any family of DN-weight-`≤ 2` rows `W_s ∈ equationsT (F_Psi2 n q)`
   whose DN-weight-2 symbol along `Df` is `Δ • e_s` with `Δ ∉ P` lowers `ClearsDN P f (k + 1)`
   to `ClearsDN P f k` with ZERO sub-leading error terms!
4. `clearsDN_contradiction_of_symbol`: combines (1)–(3) into an immediate `False`!
5. `avoids_of_exclusion`: lifts prime-exclusion (`Omit p B` with `B.card ≤ n` → `False`) to
   `AvoidsSmallSetsPsi2 n q`.
6. Complete `n = 1, q ≥ 3` theorems: `psi2_exclusion_n1`, `psi2_cover_n1`, and
   `higher_isometric_all_points_openness_n1`.
-/

set_option autoImplicit false
noncomputable section

open scoped BigOperators
open MvPolynomial Matrix
open Gromov Gromov.Jets Gromov.Universal Gromov.TwoJet
open Gromov.Curved.Poly Gromov.Curved.Descent
open HigherOrderPDE HigherOrderPDE.Engine HigherOrderPDE.Waring HigherOrderPDE.HigherIsometric

namespace HigherOrderPDE.HigherIsometric.AllPoints

section PrimeAvoidance

variable {n q : ℕ}

/-- Generic prime-avoidance bridge for `idealPsi2 n q`: excluding every minimal prime `P`
whose generic point `p` omits at most `n` jet coordinates yields `AvoidsSmallSetsPsi2 n q`. -/
theorem avoids_of_exclusion
    (hexcl : ∀ (L : Type) [Field L] [Algebra ℝ L] [CharZero L]
      (p : Point n q L), RingHom.ker p.toRingHom ∈ (idealPsi2 n q).minimalPrimes →
      ∀ B : Finset (Index n q), B.card ≤ n → Omit p B → False) :
    AvoidsSmallSetsPsi2 n q := by
  intro B hc
  let A := supported ℝ (↑B : Set (Index n q))ᶜ
  let T : Submonoid (RingX n q) := {
    carrier := {u | u ∈ A ∧ u ≠ 0}
    one_mem' := ⟨one_mem _, one_ne_zero⟩
    mul_mem' := fun {u v} hu hv => ⟨mul_mem hu.1 hv.1, mul_ne_zero hu.2 hv.2⟩ }
  have nd : ¬ Disjoint (idealPsi2 n q : Set (RingX n q)) T := by
    intro dis
    obtain ⟨Q, hQ, hcQ, hdis⟩ := Ideal.exists_le_prime_disjoint (idealPsi2 n q) T dis
    obtain ⟨P, hP, hPQ⟩ := Ideal.exists_minimalPrimes_le hcQ
    have := hP.1.1
    let D := RingX n q ⧸ P
    let F := FractionRing D
    let p : Point n q F := (IsScalarTower.toAlgHom ℝ D F).comp (Ideal.Quotient.mkₐ ℝ P)
    have : CharZero F := charZero_of_injective_algebraMap (algebraMap ℝ F).injective
    have he : RingHom.ker p.toRingHom = P := by
      ext f
      exact (map_eq_zero_iff _ (IsFractionRing.injective D F)
        (x := Ideal.Quotient.mk P f)).trans Ideal.Quotient.eq_zero_iff_mem
    apply hexcl F p (he.symm ▸ hP) B hc
    intro S hs f hf hz
    by_contra hn
    have hp : f ∈ P := by rw [← he]; exact hz
    have hm : f ∈ A := mem_supported.mpr fun _ ht =>
      Finset.disjoint_left.mp hs (mem_supported.mp hf ht)
    exact Set.disjoint_left.mp hdis (hPQ hp) ⟨hm, hn⟩
  obtain ⟨f, hf, hm⟩ := Set.not_disjoint_iff.mp nd
  exact ⟨f, hf, hm.2, Finset.disjoint_left.mpr fun _ ht => mem_supported.mp hm.1 ht⟩

end PrimeAvoidance

section DNWeightsAndDescent

variable {n q : ℕ}

/-- Douglis–Nirenberg weight of a target jet slot `s : SlotT n (Slot2 n)`. -/
def dnWeight (s : SlotT n (Slot2 n)) : ℕ :=
  match s.1 with
  | .inl _ => deg s.2 + 1
  | .inr _ => deg s.2

/-- A row `w : RowT n q (Slot2 n)` has DN-weight `≤ 2` iff every slot of DN-weight `≥ 3` vanishes. -/
def IsDNWeightLeTwo (w : RowT n q (Slot2 n)) : Prop :=
  ∀ s : SlotT n (Slot2 n), 3 ≤ dnWeight s → w s = 0

/-- Monomial `ξ ^ β = ∏ i, (ξ i) ^ (β i)` for a covector `ξ : Fin n → RingX n q`. -/
def miPow (ξ : Fin n → RingX n q) (β : MI n) : RingX n q :=
  ∏ i : Fin n, (ξ i) ^ (β i)

lemma miPow_unitMI (ξ : Fin n → RingX n q) (i : Fin n) :
    miPow ξ (unitMI i) = ξ i := by
  unfold miPow
  rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ _)]
  · simp [unitMI]
  · intro j _ hji; simp [unitMI, hji]

lemma miPow_add (ξ : Fin n → RingX n q) (a b : MI n) :
    miPow ξ (a + b) = miPow ξ a * miPow ξ b := by
  unfold miPow
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => pow_add (ξ i) (a i) (b i)

/-- The canonical DN-weight-2 symbol of a row `w` along a covector `ξ : Fin n → RingX n q`:
- on metric slots `.inl t2`, linear in `ξ` (`deg β = 1`),
- on quartic slots `.inr t4`, quadratic in `ξ` (`deg β = 2`, indexed by `SymSlotP n 2`). -/
def dnSymbol2 (w : RowT n q (Slot2 n)) (ξ : Fin n → RingX n q) (s : Slot2 n) : RingX n q :=
  match s with
  | .inl t2 => ∑ i : Fin n, w (.inl t2, unitMI i) * ξ i
  | .inr t4 => ∑ t2 : SymSlotP n 2,
      w (.inr t4, miOf12 (.inr t2)) * miPow ξ (miOf12 (.inr t2))

/-- The `nextT`-differential system on `equationsT (F_Psi2 n q)`. -/
theorem psi2System (n q : ℕ) :
    System (rationalTotal (n := n) q) (nextT (T := Slot2 n) q)
      (equationsT (F_Psi2 n q)) :=
  ⟨nextT_product q, equationsT_closed (F_Psi2 n q)⟩

/-- Saturation of `equationsT (F_Psi2 n q)` at a prime `P`. -/
abbrev satPsi2 {P : Ideal (RingX n q)} (hp : P.IsPrime) :
    Submodule (RingX n q) (RowT n q (Slot2 n)) :=
  sat (equationsT (F_Psi2 n q)) hp

/-- Douglis–Nirenberg clearing predicate at level `k`:
`f^(k+1) • e^{(2)}_{t2} ∈ satPsi2 hp` and `f^k • e^{(4)}_{t4} ∈ satPsi2 hp`. -/
def ClearsDN {P : Ideal (RingX n q)} (hp : P.IsPrime) (f : RingX n q) (k : ℕ) : Prop :=
  (∀ t2 : SymSlotP n 2, f ^ (k + 1) • valueRowT q (.inl t2) ∈ satPsi2 hp) ∧
  (∀ t4 : SymSlotP n 4, f ^ k • valueRowT q (.inr t4) ∈ satPsi2 hp)

lemma clearsDN_exists_of_mem {P : Ideal (RingX n q)}
    (hP : P ∈ (idealPsi2 n q).minimalPrimes) {f : RingX n q} (hf : f ∈ P) :
    ∃ M : ℕ, ClearsDN hP.1.1 f M := by
  obtain ⟨d, hd, m, hm⟩ := separate_component hP hf
  have hmem (s : Slot2 n) : f ^ m • valueRowT q s ∈ satPsi2 hP.1.1 := by
    have h := hm s
    rw [mul_pow, mul_smul, smul_comm] at h
    have : P.IsPrime := hP.1.1
    exact ⟨d ^ m, P.primeCompl.pow_mem hd m, h⟩
  refine ⟨m, fun t2 => ?_, fun t4 => hmem (.inr t4)⟩
  rw [pow_succ', mul_smul]
  exact (satPsi2 hP.1.1).smul_mem f (hmem (.inl t2))

lemma nat_cast_not_mem_prime {P : Ideal (RingX n q)} (hp : P.IsPrime) {m : ℕ} (hm : m ≠ 0) :
    (MvPolynomial.C (m : ℝ) : RingX n q) ∉ P := by
  intro hmem
  have hu : IsUnit (MvPolynomial.C (m : ℝ) : RingX n q) := by
    refine isUnit_iff_exists_inv.mpr ⟨MvPolynomial.C ((m : ℝ)⁻¹), ?_⟩
    rw [← map_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hm), map_one]
  exact hp.ne_top (Ideal.eq_top_of_isUnit_mem P hmem hu)

private lemma single_eq_smul_single_one (s : SlotT n (Slot2 n)) (c : RingX n q) :
    Finsupp.single s c = c • Finsupp.single s 1 := by
  rw [Finsupp.smul_single, smul_eq_mul, mul_one]

/-- Exact DN-weight-2 reduction step (valid for ALL `n ≥ 1`, `q`, `k`):
if `ClearsDN hp f (k + 1)` holds, then for EVERY DN-weight-`≤ 2` row `W ∈ satPsi2 hp`,
`f^(k+2) • W` reduces modulo `satPsi2 hp` to an EXACT linear combination of `f^(k+1) • e^{(2)}`
and `f^k • e^{(4)}` weighted by `dnSymbol2 W (Df)`! -/
lemma dn_weight_le_two_reduce {P : Ideal (RingX n q)} (hp : P.IsPrime) (f : RingX n q) (k : ℕ)
    (hclear : ClearsDN hp f (k + 1)) (W : RowT n q (Slot2 n)) (hW_mem : W ∈ satPsi2 hp)
    (hW_wt : IsDNWeightLeTwo W) :
    let S := satPsi2 hp
    let Df : Fin n → RingX n q := fun i => rationalTotal q i f
    (∑ t2 : SymSlotP n 2,
      (-(MvPolynomial.C ((k + 2 : ℕ) : ℝ)) * dnSymbol2 W Df (.inl t2)) •
        (f ^ (k + 1) • valueRowT q (.inl t2))) +
    (∑ t4 : SymSlotP n 4,
      (MvPolynomial.C (((k + 2) * (k + 1) : ℕ) : ℝ) * dnSymbol2 W Df (.inr t4)) •
        (f ^ k • valueRowT q (.inr t4))) ∈ S := by
  classical
  intro S Df
  have hSys := (psi2System n q).saturate hp
  have hC_nat (m : ℕ) : (m : RingX n q) = MvPolynomial.C (m : ℝ) := by simp
  -- Step 1: exact congruences for single slots of DN-weight ≤ 2.
  have ht2_0 (t2 : SymSlotP n 2) :
      f ^ (k + 2) • Finsupp.single ((.inl t2 : Slot2 n), (0 : MI n)) (1 : RingX n q) ∈ S :=
    hclear.1 t2
  have ht2_1 (t2 : SymSlotP n 2) (i : Fin n) :
      f ^ (k + 2) • Finsupp.single ((.inl t2 : Slot2 n), unitMI i) (1 : RingX n q) +
      (MvPolynomial.C ((k + 2 : ℕ) : ℝ) * Df i) •
        (f ^ (k + 1) • valueRowT q (.inl t2)) ∈ S := by
    have hcl := hSys.closed i _ (hclear.1 t2)
    rw [hSys.product] at hcl
    have hD : rationalTotal q i (f ^ (k + 2)) =
        MvPolynomial.C ((k + 2 : ℕ) : ℝ) * Df i * f ^ (k + 1) := by
      rw [Derivation.leibniz_pow, show k + 2 - 1 = k + 1 by omega, nsmul_eq_mul, smul_eq_mul, hC_nat]
      change MvPolynomial.C ((k + 2 : ℕ) : ℝ) * (f ^ (k + 1) * Df i) = _
      ring
    have hnxt : nextT q i (valueRowT q (.inl t2)) =
        Finsupp.single ((.inl t2 : Slot2 n), unitMI i) (1 : RingX n q) := by
      rw [valueRowT, nextT_single, Derivation.map_one_eq_zero, Finsupp.single_zero, zero_add]
      simp [incT]
    rw [hD, hnxt, mul_smul, add_comm] at hcl
    exact hcl
  have ht4_0 (t4 : SymSlotP n 4) :
      f ^ (k + 2) • Finsupp.single ((.inr t4 : Slot2 n), (0 : MI n)) (1 : RingX n q) ∈ S := by
    rw [pow_succ', mul_smul]
    exact S.smul_mem f (hclear.2 t4)
  have ht4_1_lower (t4 : SymSlotP n 4) (j : Fin n) :
      f ^ (k + 1) • Finsupp.single ((.inr t4 : Slot2 n), unitMI j) (1 : RingX n q) +
      (MvPolynomial.C ((k + 1 : ℕ) : ℝ) * Df j) • (f ^ k • valueRowT q (.inr t4)) ∈ S := by
    have hcl := hSys.closed j _ (hclear.2 t4)
    rw [hSys.product] at hcl
    have hD : rationalTotal q j (f ^ (k + 1)) =
        MvPolynomial.C ((k + 1 : ℕ) : ℝ) * Df j * f ^ k := by
      rw [Derivation.leibniz_pow, Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul, hC_nat]
      change MvPolynomial.C ((k + 1 : ℕ) : ℝ) * (f ^ k * Df j) = _
      ring
    have hnxt : nextT q j (valueRowT q (.inr t4)) =
        Finsupp.single ((.inr t4 : Slot2 n), unitMI j) (1 : RingX n q) := by
      rw [valueRowT, nextT_single, Derivation.map_one_eq_zero, Finsupp.single_zero, zero_add]
      simp [incT]
    rw [hD, hnxt, mul_smul, add_comm] at hcl
    exact hcl
  have ht4_1 (t4 : SymSlotP n 4) (j : Fin n) :
      f ^ (k + 2) • Finsupp.single ((.inr t4 : Slot2 n), unitMI j) (1 : RingX n q) ∈ S := by
    have hmul := S.smul_mem f (ht4_1_lower t4 j)
    have h2 : (MvPolynomial.C ((k + 1 : ℕ) : ℝ) * Df j) •
        (f ^ (k + 1) • valueRowT q (.inr t4)) ∈ S :=
      S.smul_mem _ (hclear.2 t4)
    have heq :
        f • (f ^ (k + 1) • Finsupp.single ((.inr t4 : Slot2 n), unitMI j) (1 : RingX n q) +
          (MvPolynomial.C ((k + 1 : ℕ) : ℝ) * Df j) • (f ^ k • valueRowT q (.inr t4))) =
        f ^ (k + 2) • Finsupp.single ((.inr t4 : Slot2 n), unitMI j) (1 : RingX n q) +
          (MvPolynomial.C ((k + 1 : ℕ) : ℝ) * Df j) • (f ^ (k + 1) • valueRowT q (.inr t4)) := by
      rw [smul_add, ← mul_smul, ← pow_succ']
      congr 1
      rw [← mul_smul, ← mul_smul, ← mul_smul]
      congr 1
      rw [pow_succ']
      ring
    rw [heq] at hmul
    exact (S.add_mem_iff_left h2).mp hmul
  have ht4_2 (t4 : SymSlotP n 4) (i j : Fin n) :
      f ^ (k + 2) • Finsupp.single ((.inr t4 : Slot2 n), unitMI j + unitMI i) (1 : RingX n q) -
      (MvPolynomial.C (((k + 2) * (k + 1) : ℕ) : ℝ) * (Df i * Df j)) •
        (f ^ k • valueRowT q (.inr t4)) ∈ S := by
    have hcl := hSys.closed i _ (ht4_1 t4 j)
    rw [hSys.product] at hcl
    have hD : rationalTotal q i (f ^ (k + 2)) =
        (MvPolynomial.C ((k + 2 : ℕ) : ℝ) * Df i) * f ^ (k + 1) := by
      rw [Derivation.leibniz_pow, show k + 2 - 1 = k + 1 by omega, nsmul_eq_mul, smul_eq_mul, hC_nat]
      change MvPolynomial.C ((k + 2 : ℕ) : ℝ) * (f ^ (k + 1) * Df i) = _
      ring
    have hnxt : nextT q i (Finsupp.single ((.inr t4 : Slot2 n), unitMI j) (1 : RingX n q)) =
        Finsupp.single ((.inr t4 : Slot2 n), unitMI j + unitMI i) (1 : RingX n q) := by
      rw [nextT_single, Derivation.map_one_eq_zero, Finsupp.single_zero, zero_add]; rfl
    rw [hD, hnxt, mul_smul] at hcl
    have hsub := S.smul_mem (MvPolynomial.C ((k + 2 : ℕ) : ℝ) * Df i) (ht4_1_lower t4 j)
    rw [smul_add] at hsub
    have hdiff := S.sub_mem hcl hsub
    have hc : (MvPolynomial.C (((k + 2) * (k + 1) : ℕ) : ℝ) : RingX n q) =
        MvPolynomial.C ((k + 2 : ℕ) : ℝ) * MvPolynomial.C ((k + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_mul, map_mul]
    have heq :
        ((MvPolynomial.C ((k + 2 : ℕ) : ℝ) * Df i) •
            (f ^ (k + 1) • Finsupp.single ((.inr t4 : Slot2 n), unitMI j) (1 : RingX n q)) +
          f ^ (k + 2) • Finsupp.single ((.inr t4 : Slot2 n), unitMI j + unitMI i) (1 : RingX n q)) -
        ((MvPolynomial.C ((k + 2 : ℕ) : ℝ) * Df i) •
            (f ^ (k + 1) • Finsupp.single ((.inr t4 : Slot2 n), unitMI j) (1 : RingX n q)) +
          (MvPolynomial.C ((k + 2 : ℕ) : ℝ) * Df i) •
            ((MvPolynomial.C ((k + 1 : ℕ) : ℝ) * Df j) • (f ^ k • valueRowT q (Sum.inr t4)))) =
        f ^ (k + 2) • Finsupp.single ((.inr t4 : Slot2 n), unitMI j + unitMI i) (1 : RingX n q) -
          (MvPolynomial.C (((k + 2) * (k + 1) : ℕ) : ℝ) * (Df i * Df j)) •
            (f ^ k • valueRowT q (Sum.inr t4)) := by
      rw [hc]
      module
    rwa [heq] at hdiff
  -- Step 2: expand `f^(k+2) • W` over `W.support` and replace each slot by its exact DN-weight-2 representative!
  let rep (s : SlotT n (Slot2 n)) : RowT n q (Slot2 n) :=
    match s with
    | (.inl t2, β) =>
      if deg β = 1 then
        (-(MvPolynomial.C ((k + 2 : ℕ) : ℝ)) * (W (.inl t2, β) * miPow Df β)) •
          (f ^ (k + 1) • valueRowT q (.inl t2))
      else 0
    | (.inr t4, β) =>
      if deg β = 2 then
        (MvPolynomial.C (((k + 2) * (k + 1) : ℕ) : ℝ) * (W (.inr t4, β) * miPow Df β)) •
          (f ^ k • valueRowT q (.inr t4))
      else 0
  have hslot_diff (s : SlotT n (Slot2 n)) :
      rep s - f ^ (k + 2) • Finsupp.single s (W s) ∈ S := by
    rw [single_eq_smul_single_one, smul_comm (f ^ (k + 2))]
    rcases s with ⟨t2 | t4, β⟩
    · by_cases hge : 2 ≤ deg β
      · have hw0 : W (.inl t2, β) = 0 := hW_wt (.inl t2, β) (by simp [dnWeight]; omega)
        have hne1 : deg β ≠ 1 := by omega
        simp [rep, hw0, hne1]
      · by_cases h1 : deg β = 1
        · obtain ⟨i, rfl⟩ := first_index β ⟨fun e => by simp [e, deg] at h1, by omega⟩
          have hdeg1 : deg (unitMI i) = 1 := deg_unitMI i
          have hmem := S.smul_mem (-W (.inl t2, unitMI i)) (ht2_1 t2 i)
          convert hmem using 1
          simp only [rep, hdeg1, ↓reduceIte, miPow_unitMI]
          module
        · have h0 : β = 0 := degree_zero β (by omega)
          subst h0
          have hne1 : deg (0 : MI n) ≠ 1 := by simp [deg]
          simp only [rep, hne1, ↓reduceIte, zero_sub]
          exact S.neg_mem (S.smul_mem _ (ht2_0 t2))
    · by_cases hge : 3 ≤ deg β
      · have hw0 : W (.inr t4, β) = 0 := hW_wt (.inr t4, β) (by simp [dnWeight]; omega)
        have hne2 : deg β ≠ 2 := by omega
        simp [rep, hw0, hne2]
      · by_cases h2 : deg β = 2
        · obtain ⟨x, hx⟩ := miOf12_surjective (β := β) (by omega) (by omega)
          rcases x with i | s2
          · rw [← hx, deg_miOf12] at h2; norm_num at h2
          · subst hx
            have hdeg2 : deg (miOf12 (.inr s2)) = 2 := deg_miOf12 (.inr s2)
            have hmem := S.smul_mem (-W (.inr t4, miOf12 (.inr s2)))
              (ht4_2 t4 (repT s2 1) (repT s2 0))
            have heq :
                -W (.inr t4, miOf12 (.inr s2)) •
                    (f ^ (k + 2) • Finsupp.single ((.inr t4 : Slot2 n),
                        unitMI (repT s2 0) + unitMI (repT s2 1)) (1 : RingX n q) -
                      (MvPolynomial.C (((k + 2) * (k + 1) : ℕ) : ℝ) *
                        (Df (repT s2 1) * Df (repT s2 0))) •
                        (f ^ k • valueRowT q (.inr t4))) =
                rep (.inr t4, miOf12 (.inr s2)) -
                  W (.inr t4, miOf12 (.inr s2)) •
                    (f ^ (k + 2) • Finsupp.single ((.inr t4 : Slot2 n), miOf12 (.inr s2)) (1 : RingX n q)) := by
              simp only [rep, hdeg2, ↓reduceIte]
              simp only [miOf12, miPow_add, miPow_unitMI]
              module
            rwa [← heq]
        · by_cases h1 : deg β = 1
          · obtain ⟨j, rfl⟩ := first_index β ⟨fun e => by simp [e, deg] at h1, by omega⟩
            have hne2 : deg (unitMI j) ≠ 2 := by rw [deg_unitMI]; decide
            simp only [rep, hne2, ↓reduceIte, zero_sub]
            exact S.neg_mem (S.smul_mem _ (ht4_1 t4 j))
          · have h0 : β = 0 := degree_zero β (by omega)
            subst h0
            have hne2 : deg (0 : MI n) ≠ 2 := by simp [deg]
            simp only [rep, hne2, ↓reduceIte, zero_sub]
            exact S.neg_mem (S.smul_mem _ (ht4_0 t4))
  -- Sum over `W.support`: `∑ s ∈ W.support, rep s ∈ S`!
  have hsum_diff : (∑ s ∈ W.support, rep s) - f ^ (k + 2) • W ∈ S := by
    have hW_exp : f ^ (k + 2) • W = ∑ s ∈ W.support, f ^ (k + 2) • Finsupp.single s (W s) := by
      conv_lhs => rw [← Finsupp.sum_single W]
      rw [Finsupp.sum, Finset.smul_sum]
    rw [hW_exp, ← Finset.sum_sub_distrib]
    exact S.sum_mem fun s _ => hslot_diff s
  have hsum_rep : (∑ s ∈ W.support, rep s) ∈ S :=
    (S.sub_mem_iff_left (S.smul_mem (f ^ (k + 2)) hW_mem)).mp hsum_diff
  have hrep_zero (s : SlotT n (Slot2 n)) (hs : s ∉ W.support) : rep s = 0 := by
    have hw0 : W s = 0 := Finsupp.notMem_support_iff.mp hs
    rcases s with ⟨t2 | t4, β⟩ <;> simp [rep, hw0]
  let T2slots : Finset (SlotT n (Slot2 n)) :=
    (Finset.univ : Finset (SymSlotP n 2 × Fin n)).image fun p => (.inl p.1, unitMI p.2)
  let T4slots : Finset (SlotT n (Slot2 n)) :=
    (Finset.univ : Finset (SymSlotP n 4 × SymSlotP n 2)).image fun p =>
      (.inr p.1, miOf12 (.inr p.2))
  have hsum_eq :
      (∑ s ∈ W.support, rep s) =
      (∑ s ∈ T2slots, rep s) + (∑ s ∈ T4slots, rep s) := by
    have hdisj : Disjoint T2slots T4slots := by
      refine Finset.disjoint_left.mpr fun s hs2 hs4 => ?_
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hs2
      obtain ⟨_, _, h⟩ := Finset.mem_image.mp hs4
      exact Sum.inl_ne_inr (congrArg Prod.fst h).symm
    rw [← Finset.sum_union hdisj]
    refine (Finset.sum_subset_zero_on_sdiff (s₁ := W.support ∩ (T2slots ∪ T4slots))
        Finset.inter_subset_left (fun s hs => ?_) (fun _ _ => rfl)).symm.trans ?_
    · have hnot : s ∉ T2slots ∪ T4slots := fun hm =>
        (Finset.mem_sdiff.mp hs).2 (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hs).1, hm⟩)
      rcases s with ⟨t2 | t4, β⟩
      · by_cases h1 : deg β = 1
        · exfalso; apply hnot; apply Finset.mem_union_left
          obtain ⟨i, rfl⟩ := first_index β ⟨fun e => by simp [e, deg] at h1, by omega⟩
          exact Finset.mem_image.mpr ⟨(t2, i), Finset.mem_univ _, rfl⟩
        · simp [rep, h1]
      · by_cases h2 : deg β = 2
        · exfalso; apply hnot; apply Finset.mem_union_right
          obtain ⟨x, hx⟩ := miOf12_surjective (β := β) (by omega) (by omega)
          rcases x with i | s2
          · rw [← hx, deg_miOf12] at h2; norm_num at h2
          · exact Finset.mem_image.mpr ⟨(t4, s2), Finset.mem_univ _, by rw [hx]⟩
        · simp [rep, h2]
    · refine Finset.sum_subset_zero_on_sdiff Finset.inter_subset_right (fun s hs => ?_) (fun _ _ => rfl)
      have hnotW : s ∉ W.support := fun hm =>
        (Finset.mem_sdiff.mp hs).2 (Finset.mem_inter.mpr ⟨hm, (Finset.mem_sdiff.mp hs).1⟩)
      exact hrep_zero s hnotW
  have hT2 :
      (∑ s ∈ T2slots, rep s) =
      ∑ t2 : SymSlotP n 2,
        (-(MvPolynomial.C ((k + 2 : ℕ) : ℝ)) * dnSymbol2 W Df (.inl t2)) •
          (f ^ (k + 1) • valueRowT q (.inl t2)) := by
    have hinj : Function.Injective (fun p : SymSlotP n 2 × Fin n =>
        ((.inl p.1, unitMI p.2) : SlotT n (Slot2 n))) := by
      rintro ⟨a, i⟩ ⟨b, j⟩ h
      exact Prod.ext (Sum.inl.inj (congrArg Prod.fst h)) (unit_inj.mp (congrArg Prod.snd h))
    rw [Finset.sum_image (fun x _ y _ h => hinj h), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun t2 _ => ?_
    simp only [dnSymbol2, Finset.mul_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [rep, deg_unitMI, ↓reduceIte, miPow_unitMI]
  have hT4 :
      (∑ s ∈ T4slots, rep s) =
      ∑ t4 : SymSlotP n 4,
        (MvPolynomial.C (((k + 2) * (k + 1) : ℕ) : ℝ) * dnSymbol2 W Df (.inr t4)) •
          (f ^ k • valueRowT q (.inr t4)) := by
    have hinj : Function.Injective (fun p : SymSlotP n 4 × SymSlotP n 2 =>
        ((.inr p.1, miOf12 (.inr p.2)) : SlotT n (Slot2 n))) := by
      rintro ⟨a, u⟩ ⟨b, v⟩ h
      exact Prod.ext (Sum.inr.inj (congrArg Prod.fst h))
        (Sum.inr.inj (miOf12_injective (congrArg Prod.snd h)))
    rw [Finset.sum_image (fun x _ y _ h => hinj h), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun t4 _ => ?_
    simp only [dnSymbol2, Finset.mul_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun s2 _ => ?_
    have hd2 : deg (miOf12 (.inr s2)) = 2 := deg_miOf12 (.inr s2)
    simp only [rep, hd2, ↓reduceIte]
  rwa [hsum_eq, hT2, hT4] at hsum_rep

/-- **Universal DN-weight-2 Descent Step** (ALL `n ≥ 1`, `q`, `k`):
producing for each `s : Slot2 n` a DN-weight-`≤ 2` element `W_s ∈ equationsT (F_Psi2 n q)`
whose DN-weight-2 symbol along `Df` isolates slot `s` with multiplier `Δ ∉ P` lowers
`ClearsDN hp f (k + 1)` to `ClearsDN hp f k`. -/
theorem clearsDN_step_of_symbol {P : Ideal (RingX n q)} (hp : P.IsPrime) (f : RingX n q) (k : ℕ)
    (hstep : ∀ s : Slot2 n, ∃ W ∈ equationsT (F_Psi2 n q), IsDNWeightLeTwo W ∧
      ∃ Δ ∉ P, ∀ s' : Slot2 n,
        dnSymbol2 W (fun i => rationalTotal q i f) s' = if s' = s then Δ else 0)
    (hclear : ClearsDN hp f (k + 1)) :
    ClearsDN hp f k := by
  refine ⟨fun t2 => ?_, fun t4 => ?_⟩
  · obtain ⟨W, hW_mem, hW_wt, Δ, hΔ, hsym⟩ := hstep (.inl t2)
    have hred := dn_weight_le_two_reduce hp f k hclear W (le_sat _ hp hW_mem) hW_wt
    have h4 : (∑ t4 : SymSlotP n 4,
        (MvPolynomial.C (((k + 2) * (k + 1) : ℕ) : ℝ) *
          dnSymbol2 W (fun i => rationalTotal q i f) (Sum.inr t4)) •
          (f ^ k • (valueRowT q (Sum.inr t4 : Slot2 n) : RowT n q (Slot2 n)))) = 0 :=
      Finset.sum_eq_zero fun t4 _ => by
        rw [hsym (Sum.inr t4), ite_eq_right Sum.inr_ne_inl, mul_zero, zero_smul]
    dsimp only at hred
    rw [h4, add_zero, Finset.sum_eq_single_of_mem t2 (Finset.mem_univ _)] at hred
    · rw [hsym (Sum.inl t2), ite_eq_left rfl] at hred
      have hne : -(MvPolynomial.C ((k + 2 : ℕ) : ℝ)) * Δ ∉ P :=
        hp.mul_notMem (fun h => nat_cast_not_mem_prime hp (m := k + 2) (by omega)
          (by simpa using P.neg_mem h)) hΔ
      exact cancel_sat hp hne hred
    · intro t2' _ hne
      rw [hsym (Sum.inl t2'), ite_eq_right (fun e => hne (Sum.inl.inj e)), mul_zero, zero_smul]
  · obtain ⟨W, hW_mem, hW_wt, Δ, hΔ, hsym⟩ := hstep (.inr t4)
    have hred := dn_weight_le_two_reduce hp f k hclear W (le_sat _ hp hW_mem) hW_wt
    have h2 : (∑ t2 : SymSlotP n 2,
        (-(MvPolynomial.C ((k + 2 : ℕ) : ℝ)) *
          dnSymbol2 W (fun i => rationalTotal q i f) (Sum.inl t2)) •
          (f ^ (k + 1) • (valueRowT q (Sum.inl t2 : Slot2 n) : RowT n q (Slot2 n)))) = 0 :=
      Finset.sum_eq_zero fun t2 _ => by
        rw [hsym (Sum.inl t2), ite_eq_right Sum.inl_ne_inr, mul_zero, zero_smul]
    dsimp only at hred
    rw [h2, zero_add, Finset.sum_eq_single_of_mem t4 (Finset.mem_univ _)] at hred
    · rw [hsym (Sum.inr t4), ite_eq_left rfl] at hred
      have hne : MvPolynomial.C (((k + 2) * (k + 1) : ℕ) : ℝ) * Δ ∉ P :=
        hp.mul_notMem (nat_cast_not_mem_prime hp (by positivity)) hΔ
      exact cancel_sat hp hne hred
    · intro t4' _ hne
      rw [hsym (Sum.inr t4'), ite_eq_right (fun e => hne (Sum.inr.inj e)), mul_zero, zero_smul]

/-- **Universal DN Base Case** (ALL `n ≥ 1`, `q > qThreshold n`):
if `Independent p (indices n q 2)` holds at a minimal prime `ker p` of `idealPsi2 n q`,
then `ClearsDN hp f 0` is impossible (`→ False`). -/
theorem clearsDN_zero_false {L : Type} [Field L] [Algebra ℝ L] [CharZero L]
    (hn : 0 < n) (hq : qThreshold n < q)
    (p : Point n q L) (hP : RingHom.ker p.toRingHom ∈ (idealPsi2 n q).minimalPrimes)
    (hind2 : Independent p (indices n q 2)) (f : RingX n q)
    (h0 : ClearsDN hP.1.1 f 0) : False := by
  classical
  let P := RingHom.ker p.toRingHom
  have hp : P.IsPrime := hP.1.1
  let S := satPsi2 hp
  have hSys := (psi2System n q).saturate hp
  have ht4_mem (t4 : SymSlotP n 4) : valueRowT q (.inr t4) ∈ S := by
    simpa only [pow_zero, one_smul] using h0.2 t4
  -- Since `e^{(4)} ∈ S`, `flux2Psi2` and `div2 (flux2Psi2)` lie in `S`, leaving `div (flux1Psi2) ∈ S`!
  have hdiv1 (r : Fin q) : Gromov.div (nextT q) (flux1Psi2 n q r) ∈ S := by
    have hF : F_Psi2 n q r ∈ S := le_sat _ hp (wordT_mem (F_Psi2 n q) r [])
    rw [F_Psi2_eq_div2_add_div r] at hF
    have hflux2 (i j : Fin n) : flux2Psi2 n q r i j ∈ S := by
      unfold flux2Psi2
      refine S.smul_mem _ (S.sum_mem fun t4 _ => ?_)
      have hg (J : Fin 4 → Fin n) : gramFlux t4 r J i j ∈ S := by
        unfold gramFlux
        refine S.add_mem ?_ ?_
        · split_ifs
          · rw [single_eq_smul_single_one]; exact S.smul_mem _ (ht4_mem t4)
          · exact zero_mem _
        · split_ifs
          · rw [single_eq_smul_single_one]; exact S.smul_mem _ (ht4_mem t4)
          · exact zero_mem _
      exact S.add_mem (S.add_mem (hg _) (hg _)) (hg _)
    have hdiv2 : div2 (nextT q) (flux2Psi2 n q r) ∈ S :=
      S.sum_mem fun i _ => S.sum_mem fun j _ => hSys.closed i _ (hSys.closed j _ (hflux2 i j))
    exact (S.add_mem_iff_right hdiv2).mp hF
  -- Expand `Gromov.div (nextT q) (flux1Psi2 n q r)` as a linear combination of `U r i` and `H r t2`!
  let basisRow : Fin n ⊕ SymSlotP n 2 → RowT n q (Slot2 n)
    | .inl i =>
      ∑ t2 : SymSlotP n 2,
        ((if repT t2 0 = i then Finsupp.single (.inl t2, unitMI (repT t2 1)) 1 else 0) +
         (if repT t2 1 = i then Finsupp.single (.inl t2, unitMI (repT t2 0)) 1 else 0))
    | .inr t2 => (2 : RingX n q) • valueRowT q (.inl t2)
  have hdiv1_eq (r : Fin q) :
      Gromov.div (nextT q) (flux1Psi2 n q r) =
        ∑ x : Fin n ⊕ SymSlotP n 2, (X (r, miOf12 x) : RingX n q) • basisRow x := by
    rw [Fintype.sum_sum_type]
    have hdiv_exp : Gromov.div (nextT q) (flux1Psi2 n q r) =
        ∑ t2 : SymSlotP n 2,
          (nextT q (repT t2 1) (Finsupp.single (.inl t2, 0) (U r (repT t2 0))) +
           nextT q (repT t2 0) (Finsupp.single (.inl t2, 0) (U r (repT t2 1)))) := by
      unfold Gromov.div flux1Psi2
      simp_rw [map_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t2 _ => ?_
      simp only [map_add, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_eq_single_of_mem (repT t2 1) (Finset.mem_univ _)]
        · simp
        · intro i _ hi; simp [hi]
      · rw [Finset.sum_eq_single_of_mem (repT t2 0) (Finset.mem_univ _)]
        · simp
        · intro i _ hi; simp [hi]
    rw [hdiv_exp]
    have hstep (t2 : SymSlotP n 2) :
        nextT q (repT t2 1) (Finsupp.single ((.inl t2 : Slot2 n), 0) (U r (repT t2 0))) +
        nextT q (repT t2 0) (Finsupp.single ((.inl t2 : Slot2 n), 0) (U r (repT t2 1))) =
        (X (r, miOf12 (.inr t2)) : RingX n q) • ((2 : RingX n q) • (valueRowT q (Sum.inl t2 : Slot2 n) : RowT n q (Slot2 n))) +
        (U r (repT t2 0) • Finsupp.single ((.inl t2 : Slot2 n), unitMI (repT t2 1)) 1 +
         U r (repT t2 1) • Finsupp.single ((.inl t2 : Slot2 n), unitMI (repT t2 0)) 1) := by
      rw [nextT_single, nextT_single]
      simp only [U, total_X, incT, zero_add, miOf12, valueRowT,
        Finsupp.smul_single, smul_eq_mul, mul_one]
      have hcomm : unitMI (repT t2 1) + unitMI (repT t2 0) =
          unitMI (repT t2 0) + unitMI (repT t2 1) := add_comm _ _
      rw [hcomm, mul_two, Finsupp.single_add]
      abel
    simp_rw [hstep]
    rw [Finset.sum_add_distrib, add_comm]
    congr 1
    simp only [basisRow, Finset.smul_sum, smul_add]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t2 _ => ?_
    rw [Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single_of_mem (repT t2 0) (Finset.mem_univ _)]
      · simp [U, miOf12]
      · intro i _ hi; simp [hi.symm]
    · rw [Finset.sum_eq_single_of_mem (repT t2 1) (Finset.mem_univ _)]
      · simp [U, miOf12]
      · intro i _ hi; simp [hi.symm]
  -- Pick `n + symDim n 2 ≤ q` ambient rows and invert `M(X)_{y, x} = X(ι y, miOf12 x)`!
  have hcard_le : Fintype.card (Fin n ⊕ SymSlotP n 2) ≤ Fintype.card (Fin q) := by
    rw [card_miOf12 hn, Fintype.card_fin]
    have h2n := two_mul_le_symDim_four_add_one hn
    unfold qThreshold at hq
    omega
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le hcard_le
  let M : Matrix (Fin n ⊕ SymSlotP n 2) (Fin n ⊕ SymSlotP n 2) (RingX n q) :=
    Matrix.of fun y x => X (ι y, miOf12 x)
  have hdet_mem : M.det ∈ subringOf (indices n q 2) := by
    rw [Matrix.det_apply]
    refine (subringOf (indices n q 2)).sum_mem fun σ _ => ?_
    rw [Units.smul_def]
    refine zsmul_mem ?_ _
    exact (subringOf _).prod_mem fun y _ => subring_X (included.mpr (miOf12_le_two y))
  have hdet_ne : M.det ≠ 0 := by
    intro h0
    let z : Index n q → ℝ := fun t =>
      if ∃ y : Fin n ⊕ SymSlotP n 2, t = (ι y, miOf12 y) then 1 else 0
    have hev := congrArg (MvPolynomial.eval z) h0
    rw [map_zero, RingHom.map_det] at hev
    have hId : (MvPolynomial.eval z).mapMatrix M = 1 := by
      ext y x
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, M, Matrix.of_apply,
        MvPolynomial.eval_X, Matrix.one_apply, z]
      by_cases hyx : y = x
      · subst hyx; simp only [↓reduceIte]; exact ite_eq_left ⟨y, rfl⟩
      · simp only [hyx, ↓reduceIte]
        refine ite_eq_right ?_
        rintro ⟨w, hw⟩
        exact hyx ((ι.injective (congrArg Prod.fst hw)).trans
          (miOf12_injective (congrArg Prod.snd hw)).symm)
    rw [hId, Matrix.det_one] at hev
    exact one_ne_zero hev
  have hdet_not_P : M.det ∉ P := fun hmem => hdet_ne (hind2 M.det hdet_mem hmem)
  -- Clear every `valueRowT q (.inl t2)` using Cramer's rule `M.adjugate * M = M.det • 1`!
  have ht2_mem (t2 : SymSlotP n 2) : valueRowT q (.inl t2) ∈ S := by
    have hcomb : ∑ y : Fin n ⊕ SymSlotP n 2,
        M.adjugate (.inr t2) y • Gromov.div (nextT q) (flux1Psi2 n q (ι y)) ∈ S :=
      S.sum_mem fun y _ => S.smul_mem _ (hdiv1 (ι y))
    simp_rw [hdiv1_eq, Finset.smul_sum] at hcomb
    rw [Finset.sum_comm] at hcomb
    have heq :
        (∑ x : Fin n ⊕ SymSlotP n 2, ∑ y : Fin n ⊕ SymSlotP n 2,
          M.adjugate (.inr t2) y • ((X (ι y, miOf12 x) : RingX n q) • basisRow x)) =
        M.det • basisRow (.inr t2) := by
      have hinner (x : Fin n ⊕ SymSlotP n 2) :
          (∑ y : Fin n ⊕ SymSlotP n 2,
            M.adjugate (.inr t2) y • ((X (ι y, miOf12 x) : RingX n q) • basisRow x)) =
          (if (.inr t2 : Fin n ⊕ SymSlotP n 2) = x then M.det else 0) • basisRow x := by
        simp_rw [← mul_smul, ← Finset.sum_smul]
        congr 1
        have hmul := congrFun (congrFun (Matrix.adjugate_mul M) (.inr t2)) x
        simpa [Matrix.mul_apply, Matrix.one_apply, M] using hmul
      simp_rw [hinner]
      rw [Finset.sum_eq_single_of_mem (.inr t2) (Finset.mem_univ _)]
      · simp
      · intro x _ hne; simp [hne.symm]
    rw [heq] at hcomb
    change M.det • ((2 : RingX n q) • valueRowT q (.inl t2)) ∈ S at hcomb
    rw [← mul_smul] at hcomb
    have h2_not_P : (2 : RingX n q) ∉ P := by
      have h := nat_cast_not_mem_prime hp (m := 2) (by decide)
      simpa only [Nat.cast_ofNat, map_ofNat] using h
    exact cancel_sat hp (hp.mul_notMem hdet_not_P h2_not_P) hcomb
  -- Now ALL `valueRowT q s` lie in `S = satPsi2 hp`, contradicting `annihilator_le`!
  refine annihilator_le hp (fun s => ?_) hP.1.2
  cases s with
  | inl t2 => exact ht2_mem t2
  | inr t4 => exact ht4_mem t4

/-- **Master DN Contradiction Principle** (ALL `n ≥ 1`, `q > qThreshold n`):
if `f ∈ ker p` admits a full family of DN-weight-`≤ 2` symbol rows in `equationsT (F_Psi2 n q)`
whose symbols along `Df` isolate every slot `s : Slot2 n` outside `ker p`, then `False`. -/
theorem clearsDN_contradiction_of_symbol {L : Type} [Field L] [Algebra ℝ L] [CharZero L]
    (hn : 0 < n) (hq : qThreshold n < q)
    (p : Point n q L) (hP : RingHom.ker p.toRingHom ∈ (idealPsi2 n q).minimalPrimes)
    (hind2 : Independent p (indices n q 2))
    {f : RingX n q} (hf0 : p f = 0)
    (hstep : ∀ s : Slot2 n, ∃ W ∈ equationsT (F_Psi2 n q), IsDNWeightLeTwo W ∧
      ∃ Δ ∉ RingHom.ker p.toRingHom, ∀ s' : Slot2 n,
        dnSymbol2 W (fun i => rationalTotal q i f) s' = if s' = s then Δ else 0) :
    False := by
  obtain ⟨M, hM⟩ := clearsDN_exists_of_mem hP (show f ∈ RingHom.ker p.toRingHom from hf0)
  have h0 : ClearsDN hP.1.1 f 0 := by
    induction M with
    | zero => exact hM
    | succ k ih => exact ih (clearsDN_step_of_symbol hP.1.1 f k hstep hM)
  exact clearsDN_zero_false hn hq p hP hind2 f h0

end DNWeightsAndDescent

/-! ### Complete All-Points Openness for `n = 1, q > qThreshold 1 = 2` (`q ≥ 3`) -/

section DimensionOne

private lemma fin1_eq_zero (i : Fin 1) : i = 0 := Fin.eq_zero i

private lemma symSlotP1_unique {d : ℕ} (a b : SymSlotP 1 d) : a = b := by
  apply Subtype.ext
  rw [Multiset.ext]
  intro i
  rw [fin1_eq_zero i]
  have hcard (s : SymSlotP 1 d) : Multiset.count (0 : Fin 1) s.val = d := by
    have h1 : s.val.card = ∑ j : Fin 1, Multiset.count j s.val := by
      rw [← Multiset.toFinset_sum_count_eq s.val]
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
      exact Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr hj)
    rw [Fin.sum_univ_one] at h1
    exact h1.symm.trans s.2
  rw [hcard a, hcard b]

lemma rowT_sum_apply {n q : ℕ} {ι : Type*} (T : Finset ι) (g : ι → RowT n q (Slot2 n))
    (s : SlotT n (Slot2 n)) : (∑ i ∈ T, g i) s = ∑ i ∈ T, g i s := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

private lemma F_Psi2_n1_wt_le_two {q : ℕ} (r : Fin q) :
    IsDNWeightLeTwo (F_Psi2 1 q r) := by
  have hwt_next (i : Fin 1) (s : SlotT 1 (Slot2 1)) (g : RingX 1 q) (s' : SlotT 1 (Slot2 1))
      (hgt : dnWeight s + 1 < dnWeight s') :
      (nextT q i (Finsupp.single s g)) s' = 0 := by
    rw [nextT_single, add_apply, Finsupp.single_apply, Finsupp.single_apply]
    have h1 : s' ≠ s := fun e => by rw [e] at hgt; omega
    have h2 : s' ≠ incT i s := by
      intro e; rw [e] at hgt
      have hinc : dnWeight (incT i s) = dnWeight s + 1 := by
        rcases s with ⟨t2 | t4, β⟩ <;> simp [dnWeight, incT, deg_step]
      omega
    rw [ite_eq_right h1, ite_eq_right h2, add_zero]
  have hwt_next2 (i j : Fin 1) (t4 : SymSlotP 1 4) (g : RingX 1 q) (s' : SlotT 1 (Slot2 1))
      (hgt : 3 ≤ dnWeight s') :
      (nextT q i (nextT q j (Finsupp.single ((.inr t4 : Slot2 1), 0) g))) s' = 0 := by
    rw [nextT_single, map_add, nextT_single, nextT_single]
    simp only [add_apply, Finsupp.single_apply, incT, zero_add]
    have hne (β : MI 1) (hd : deg β ≤ 2) : s' ≠ ((.inr t4 : Slot2 1), β) := by
      intro e; rw [e] at hgt; simp [dnWeight] at hgt; omega
    rw [ite_eq_right (hne 0 (by simp [deg])),
      ite_eq_right (hne (unitMI i) (by rw [deg_unitMI]; decide)),
      ite_eq_right (hne (unitMI j) (by rw [deg_unitMI]; decide)),
      ite_eq_right (hne (unitMI j + unitMI i) (by rw [deg_add, deg_unitMI, deg_unitMI]))]
    simp
  intro s' hs'
  unfold F_Psi2
  rw [add_apply, rowT_sum_apply, smul_apply, rowT_sum_apply, smul_eq_mul]
  have h1 : ∀ t2 : SymSlotP 1 2,
      (nextT q (repT t2 1) (Finsupp.single ((.inl t2 : Slot2 1), 0) (U r (repT t2 0))) +
       nextT q (repT t2 0) (Finsupp.single ((.inl t2 : Slot2 1), 0) (U r (repT t2 1)))) s' = 0 := by
    intro t2
    have hwt0 : dnWeight ((.inl t2 : Slot2 1), (0 : MI 1)) = 1 := by simp [dnWeight, deg]
    rw [add_apply, hwt_next _ _ _ _ (by omega), hwt_next _ _ _ _ (by omega), add_zero]
  have h2 : ∀ t4 : SymSlotP 1 4,
      (gramRow t4 r (repT t4) +
       gramRow t4 r ![repT t4 0, repT t4 2, repT t4 1, repT t4 3] +
       gramRow t4 r ![repT t4 0, repT t4 3, repT t4 1, repT t4 2]) s' = 0 := by
    intro t4
    have hg (J : Fin 4 → Fin 1) : gramRow t4 r J s' = 0 := by
      unfold gramRow
      rw [add_apply, hwt_next2 _ _ _ _ _ hs', hwt_next2 _ _ _ _ _ hs', add_zero]
    simp only [add_apply, hg, add_zero]
  rw [Finset.sum_eq_zero (fun t2 _ => h1 t2), Finset.sum_eq_zero (fun t4 _ => h2 t4),
    mul_zero, add_zero]

private lemma F_Psi2_n1_dnSymbol2 {q : ℕ} (r : Fin q) (ξ : Fin 1 → RingX 1 q) (s : Slot2 1) :
    dnSymbol2 (F_Psi2 1 q r) ξ s =
      match s with
      | .inl _ => 2 * U r 0 * ξ 0
      | .inr _ => -2 * X (r, unitMI 0 + unitMI 0) * (ξ 0) ^ 2 := by
  have hrep2 (t2 : SymSlotP 1 2) (k : Fin 2) : repT t2 k = 0 := fin1_eq_zero _
  have hne01 : unitMI (0 : Fin 1) ≠ (0 : MI 1) := fun e => by
    have := congrFun e 0; simp [unitMI] at this
  have hne02 : unitMI (0 : Fin 1) + unitMI (0 : Fin 1) ≠ (0 : MI 1) := fun e => by
    have := congrFun e 0; simp [unitMI] at this
  have hne12 : unitMI (0 : Fin 1) + unitMI (0 : Fin 1) ≠ unitMI (0 : Fin 1) := fun e => by
    have := congrFun e 0; simp [unitMI] at this
  cases s with
  | inl t2 =>
    dsimp only [dnSymbol2]
    rw [Fin.sum_univ_one]
    have hcoeff : F_Psi2 1 q r (.inl t2, unitMI 0) = 2 * U r 0 := by
      unfold F_Psi2
      rw [add_apply, rowT_sum_apply, smul_apply, rowT_sum_apply, smul_eq_mul]
      have h4 : ∀ t4 : SymSlotP 1 4,
          (gramRow t4 r (repT t4) +
           gramRow t4 r ![repT t4 0, repT t4 2, repT t4 1, repT t4 3] +
           gramRow t4 r ![repT t4 0, repT t4 3, repT t4 1, repT t4 2])
            ((.inl t2 : Slot2 1), unitMI 0) = 0 := by
        intro t4
        have hg (J : Fin 4 → Fin 1) : gramRow t4 r J ((.inl t2 : Slot2 1), unitMI 0) = 0 := by
          unfold gramRow; simp [nextT_single, incT]
        simp [hg]
      rw [Finset.sum_eq_zero (fun t4 _ => h4 t4), mul_zero, add_zero]
      rw [Finset.sum_eq_single_of_mem t2 (Finset.mem_univ _)]
      · simp only [hrep2, nextT_single, add_apply, Finsupp.single_apply, incT, zero_add]
        have hne : ((.inl t2 : Slot2 1), unitMI 0) ≠ (.inl t2, (0 : MI 1)) :=
          fun e => hne01 (congrArg Prod.snd e)
        rw [ite_eq_right hne]
        simp only [↓reduceIte, zero_add]
        ring
      · intro t2' _ hne; exact (hne (symSlotP1_unique t2' t2)).elim
    rw [hcoeff]
  | inr t4 =>
    dsimp only [dnSymbol2]
    let t20 : SymSlotP 1 2 := symOfTuple ![0, 0]
    rw [Finset.sum_eq_single_of_mem t20 (Finset.mem_univ _)]
    · have hmi : miOf12 (.inr t20) = unitMI (0 : Fin 1) + unitMI (0 : Fin 1) := by
        simp [miOf12, hrep2]
      rw [hmi, miPow_add, miPow_unitMI, ← sq]
      have hcoeff : F_Psi2 1 q r (.inr t4, unitMI 0 + unitMI 0) =
          -2 * X (r, unitMI 0 + unitMI 0) := by
        unfold F_Psi2
        rw [add_apply, rowT_sum_apply, smul_apply, rowT_sum_apply, smul_eq_mul]
        have h2 : ∀ t2 : SymSlotP 1 2,
            (nextT q (repT t2 1) (Finsupp.single ((.inl t2 : Slot2 1), 0) (U r (repT t2 0))) +
             nextT q (repT t2 0) (Finsupp.single ((.inl t2 : Slot2 1), 0) (U r (repT t2 1))))
              ((.inr t4 : Slot2 1), unitMI 0 + unitMI 0) = 0 := by
          intro t2; simp [nextT_single, incT]
        rw [Finset.sum_eq_zero (fun t2 _ => h2 t2), zero_add]
        rw [Finset.sum_eq_single_of_mem t4 (Finset.mem_univ _)]
        · have hg (J : Fin 4 → Fin 1) :
              gramRow t4 r J ((.inr t4 : Slot2 1), unitMI 0 + unitMI 0) =
                2 * X (r, unitMI 0 + unitMI 0) := by
            have hJ (k : Fin 4) : J k = 0 := fin1_eq_zero _
            unfold gramRow
            simp only [hJ, nextT_single, map_add, add_apply, Finsupp.single_apply, incT, zero_add]
            have h0 : ((.inr t4 : Slot2 1), unitMI 0 + unitMI 0) ≠
                (.inr t4, (0 : MI 1)) := fun e => hne02 (congrArg Prod.snd e)
            have h1 : ((.inr t4 : Slot2 1), unitMI 0 + unitMI 0) ≠
                (.inr t4, unitMI (0 : Fin 1)) := fun e => hne12 (congrArg Prod.snd e)
            rw [ite_eq_right h0, ite_eq_right h1]
            simp only [↓reduceIte, zero_add]
            ring
          simp only [add_apply, hg]
          have hC : (MvPolynomial.C (-(1 / 3 : ℝ)) : RingX 1 q) *
              (2 * X (r, unitMI 0 + unitMI 0) + 2 * X (r, unitMI 0 + unitMI 0) +
                2 * X (r, unitMI 0 + unitMI 0)) =
              -2 * X (r, unitMI 0 + unitMI 0) := by
            have h6 : (MvPolynomial.C (-(1 / 3 : ℝ)) : RingX 1 q) * (6 : RingX 1 q) = -2 := by
              rw [show (6 : RingX 1 q) = MvPolynomial.C (6 : ℝ) from (map_ofNat MvPolynomial.C 6).symm,
                ← map_mul, show -(1 / 3 : ℝ) * 6 = -2 by norm_num, map_neg, map_ofNat]
            linear_combination X (r, unitMI 0 + unitMI 0) * h6
          exact hC
        · intro t4' _ hne; exact (hne (symSlotP1_unique t4' t4)).elim
      rw [hcoeff]
    · intro t2' _ hne; exact (hne (symSlotP1_unique t2' t20)).elim

/-- Complete prime exclusion for `n = 1, q > qThreshold 1 = 2` (`q ≥ 3`). -/
theorem psi2_exclusion_n1 {q : ℕ} (hq : qThreshold 1 < q)
    {L : Type} [Field L] [Algebra ℝ L] [CharZero L]
    (p : Point 1 q L) (hP : RingHom.ker p.toRingHom ∈ (idealPsi2 1 q).minimalPrimes)
    {B : Finset (Index 1 q)} (hB : B.card ≤ 1) (homit : Omit p B) : False := by
  have hn : 0 < (1 : ℕ) := by decide
  have hqt : qThreshold 1 = 2 := by decide
  have hq3 : 3 ≤ q := by omega
  have hind2 := independent_twoJet_of_omit hn hq p hP hB homit
  obtain ⟨a, ha3, hact, hfree⟩ := last_active_ge_three hn hq p hP hB homit
  obtain ⟨f, hf, hf0, u, hu_deg, hu_ne⟩ := hact
  have hu_lvl : u ∈ level 1 q a := mem_level.mpr ⟨fun h0 => by
    rw [h0, show deg (0 : MI 1) = 0 by simp [deg]] at hu_deg; omega, hu_deg.le⟩
  obtain ⟨δ, _, _, hδ⟩ := movement_on_component (by omega : 1 ≤ a) p
    (hfree (a + 1) (Nat.lt_succ_self a)) hf u hu_lvl hu_deg hu_ne (fun _ => 1)
  have hDf_ne : p (rationalTotal q 0 f) ≠ 0 := by
    intro h0
    have hd := congrArg δ h0
    rw [map_zero] at hd
    have h1 := hδ 0
    change δ (p (rationalTotal q 0 f)) = 1 at h1
    exact one_ne_zero (h1.symm.trans hd)
  -- Pick `r0 = 0, r1 = 1` in `Fin q`: `U r0 0 * H r1 - U r1 0 * H r0 ∉ ker p` by `hind2`!
  let r0 : Fin q := ⟨0, by omega⟩
  let r1 : Fin q := ⟨1, by omega⟩
  let H (r : Fin q) : RingX 1 q := X (r, unitMI 0 + unitMI 0)
  let detUH : RingX 1 q := U (n := 1) r0 0 * H r1 - U (n := 1) r1 0 * H r0
  have hdetUH_mem : detUH ∈ subringOf (indices 1 q 2) := by
    refine sub_mem (mul_mem (subring_X ?_) (subring_X ?_)) (mul_mem (subring_X ?_) (subring_X ?_)) <;>
      exact included.mpr (by simp [deg_add, deg_unitMI])
  have hdetUH_ne : detUH ≠ 0 := by
    intro h0
    let z : Index 1 q → ℝ := fun t =>
      if t = (r0, unitMI 0) ∨ t = (r1, unitMI 0 + unitMI 0) then 1 else 0
    have hev := congrArg (MvPolynomial.eval z) h0
    have hrne : r0 ≠ r1 := by simp [r0, r1, Fin.ext_iff]
    have hne12 : unitMI (0 : Fin 1) ≠ unitMI (0 : Fin 1) + unitMI (0 : Fin 1) := fun e => by
      have := congrFun e 0; simp [unitMI] at this
    simp [detUH, U, H, z, hrne, hrne.symm, hne12, hne12.symm] at hev
  have hp_detUH : p detUH ≠ 0 := fun h0 => hdetUH_ne (hind2 detUH hdetUH_mem h0)
  -- Combine `F_Psi2 1 q r0` and `F_Psi2 1 q r1` to isolate `.inl t2` and `.inr t4`!
  apply clearsDN_contradiction_of_symbol hn hq p hP hind2 hf0
  intro s
  cases s with
  | inl t2 =>
    refine ⟨H r1 • F_Psi2 1 q r0 - H r0 • F_Psi2 1 q r1,
      sub_mem ((equationsT _).smul_mem _ (wordT_mem _ r0 []))
        ((equationsT _).smul_mem _ (wordT_mem _ r1 [])), ?_, ?_⟩
    · intro s' hs'
      simp only [sub_apply, smul_apply, smul_eq_mul,
        F_Psi2_n1_wt_le_two r0 s' hs', F_Psi2_n1_wt_le_two r1 s' hs', mul_zero, sub_self]
    · refine ⟨2 * detUH * rationalTotal q 0 f, ?_, ?_⟩
      · intro h0
        change p (2 * detUH * rationalTotal q 0 f) = 0 at h0
        simp only [map_mul, map_ofNat] at h0
        exact mul_ne_zero (mul_ne_zero two_ne_zero hp_detUH) hDf_ne h0
      · intro s'
        have hlin : dnSymbol2 (H r1 • F_Psi2 1 q r0 - H r0 • F_Psi2 1 q r1)
            (fun i => rationalTotal q i f) s' =
            H r1 * dnSymbol2 (F_Psi2 1 q r0) (fun i => rationalTotal q i f) s' -
            H r0 * dnSymbol2 (F_Psi2 1 q r1) (fun i => rationalTotal q i f) s' := by
          cases s' with
          | inl a =>
            simp only [dnSymbol2, sub_apply, smul_apply, smul_eq_mul, Fin.sum_univ_one]; ring
          | inr a =>
            simp only [dnSymbol2, sub_apply, smul_apply, smul_eq_mul,
              Finset.mul_sum, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun _ _ => by ring
        rw [hlin, F_Psi2_n1_dnSymbol2, F_Psi2_n1_dnSymbol2]
        cases s' with
        | inl t2' =>
          rw [symSlotP1_unique t2' t2, ite_eq_left rfl]
          dsimp only [detUH]; ring
        | inr t4' =>
          simp only [reduceCtorEq, ↓reduceIte]
          dsimp only [H]; ring
  | inr t4 =>
    refine ⟨U (n := 1) r1 0 • F_Psi2 1 q r0 - U (n := 1) r0 0 • F_Psi2 1 q r1,
      sub_mem ((equationsT _).smul_mem _ (wordT_mem _ r0 []))
        ((equationsT _).smul_mem _ (wordT_mem _ r1 [])), ?_, ?_⟩
    · intro s' hs'
      simp only [sub_apply, smul_apply, smul_eq_mul,
        F_Psi2_n1_wt_le_two r0 s' hs', F_Psi2_n1_wt_le_two r1 s' hs', mul_zero, sub_self]
    · refine ⟨2 * detUH * rationalTotal q 0 f ^ 2, ?_, ?_⟩
      · intro h0
        change p (2 * detUH * rationalTotal q 0 f ^ 2) = 0 at h0
        simp only [map_mul, map_pow, map_ofNat] at h0
        exact mul_ne_zero (mul_ne_zero two_ne_zero hp_detUH) (pow_ne_zero 2 hDf_ne) h0
      · intro s'
        have hlin : dnSymbol2 (U (n := 1) r1 0 • F_Psi2 1 q r0 - U (n := 1) r0 0 • F_Psi2 1 q r1)
            (fun i => rationalTotal q i f) s' =
            U (n := 1) r1 0 * dnSymbol2 (F_Psi2 1 q r0) (fun i => rationalTotal q i f) s' -
            U (n := 1) r0 0 * dnSymbol2 (F_Psi2 1 q r1) (fun i => rationalTotal q i f) s' := by
          cases s' with
          | inl a =>
            simp only [dnSymbol2, sub_apply, smul_apply, smul_eq_mul, Fin.sum_univ_one]; ring
          | inr a =>
            simp only [dnSymbol2, sub_apply, smul_apply, smul_eq_mul,
              Finset.mul_sum, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun _ _ => by ring
        rw [hlin, F_Psi2_n1_dnSymbol2, F_Psi2_n1_dnSymbol2]
        cases s' with
        | inl t2' =>
          simp only [reduceCtorEq, ↓reduceIte]; ring
        | inr t4' =>
          rw [symSlotP1_unique t4' t4, ite_eq_left rfl]
          dsimp only [detUH, H]; ring

/-- Avoidance of every singleton jet coordinate for `n = 1, q > qThreshold 1 = 2`. -/
theorem psi2_avoids_n1 {q : ℕ} (hq : qThreshold 1 < q) : AvoidsSmallSetsPsi2 1 q :=
  avoids_of_exclusion fun _ _ _ _ p hP _ hB homit => psi2_exclusion_n1 hq p hP hB homit

/-- Explicit finite regular codimension-2 cover of a multiplier in `idealPsi2 1 q` (`q ≥ 3`). -/
theorem psi2_cover_n1 {q : ℕ} (hq : qThreshold 1 < q) : HasRegularCoverPsi2 1 q :=
  hasRegularCoverPsi2_of_avoids (Nat.zero_lt_of_lt hq) (psi2_avoids_n1 hq)

/-- **All-Points Global Strong Whitney Openness for `n = 1, q > qThreshold 1 = 2` (`q ≥ 3`)**. -/
theorem higher_isometric_all_points_openness_n1 {q : ℕ} (hq : qThreshold 1 < q) :
    AllPointsOpenness2 1 q :=
  allPointsOpenness2_of_cover (psi2_cover_n1 hq)

end DimensionOne

end HigherOrderPDE.HigherIsometric.AllPoints
end
