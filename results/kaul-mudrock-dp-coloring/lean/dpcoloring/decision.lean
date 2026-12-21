import Mathlib.Algebra.Polynomial.Roots
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-!
# Undecidability Reductions for the DP Color Function (`docs/results/dp/decision.md`)

Formalizes the group-theoretic, combinatorial, and polynomial-asymptotic theorems of
`docs/results/dp/decision.md`:
1. **Commutator-involution extension** (§"Input and transformation"):
   given a permutation `g : Equiv.Perm α` moving `x` (`g x ≠ x`), its lift `g'` to `α × Bool`
   and the single-fiber transposition `h = swap (x, false) (x, true)` satisfy
   `z := g' * h * g'⁻¹ * h⁻¹ = swap (g x, false) (g x, true) * swap (x, false) (x, true)`,
   `z * z = 1`, and `z ≠ 1`; conversely, any homomorphism `φ : G →* Equiv.Perm β` detecting
   `z = g * h * g⁻¹ * h⁻¹` (`φ z ≠ 1`) also detects `g` (`φ g ≠ 1`);
2. **Odd-cardinality involution fixed point & even/odd non-polynomiality** (§"A finite action sees z"):
   - every involution `z : Equiv.Perm (Fin q)` on an odd finite set (`Odd q`) has a fixed point;
   - if `f : ℕ → ℝ` tracks a polynomial `B` to within `O(q^{n-5})` on all positive multiples of
     `L ≥ 1` while exceeding `B(q) + q^{n-4}/2` on all sufficiently large odd integers `q`,
     then `f` is not eventually equal to any polynomial `P : Polynomial ℝ`;
3. **Positive seventh-rank excess** (§"No finite action sees z"):
   for `n ≥ 8`, `M > 0`, `C ≥ 0`, and `q > C`, `0 < M q^{n - 7} - C M q^{n - 8}`.
-/

namespace DPColoring.Decision

open BigOperators Polynomial

/-! ## §1. Commutator-Involution Extension (`docs/results/dp/decision.md`, "Input and transformation") -/

/-- Doubling construction and converse restriction for `z = [g, h], z² = 1`:
1. If `g : Equiv.Perm α` moves `x` (`g x ≠ x`), then on `α × Bool` the lift
   `g' = Equiv.Perm.prodCongr g 1` and transposition `h = Equiv.swap (x, false) (x, true)`
   have commutator `z = g' * h * g'⁻¹ * h⁻¹` equal to the disjoint product
   `swap (g x, false) (g x, true) * swap (x, false) (x, true)`, satisfying `z * z = 1` and `z ≠ 1`;
2. Conversely, for any group `G`, elements `g, h : G`, and homomorphism `φ : G →* Equiv.Perm β`,
   if `φ (g * h * g⁻¹ * h⁻¹) ≠ 1`, then `φ g ≠ 1`. -/
theorem commutator_involution_extension :
    (∀ {α : Type*} [DecidableEq α] (g : Equiv.Perm α) {x : α}, g x ≠ x →
      let g' : Equiv.Perm (α × Bool) := Equiv.prodCongr g (Equiv.refl Bool)
      let h : Equiv.Perm (α × Bool) := Equiv.swap (x, false) (x, true)
      let z : Equiv.Perm (α × Bool) := g' * h * g'⁻¹ * h⁻¹
      z = Equiv.swap (g x, false) (g x, true) * Equiv.swap (x, false) (x, true) ∧
      z * z = 1 ∧ z ≠ 1) ∧
    (∀ {G β : Type*} [Group G] (φ : G →* Equiv.Perm β) (g h : G),
      φ (g * h * g⁻¹ * h⁻¹) ≠ 1 → φ g ≠ 1) := by
  refine ⟨?_, ?_⟩
  · intro α _ g x hgx g' h z
    have hconj : g' * h * g'⁻¹ = Equiv.swap (g x, false) (g x, true) := by
      apply Equiv.ext
      rintro ⟨a, b⟩
      simp only [Equiv.Perm.mul_apply, g', h, Equiv.prodCongr_apply,
        Equiv.Perm.inv_def, Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.refl_apply, Prod.map_apply]
      by_cases ha : a = g x
      · rw [ha]
        simp only [Equiv.symm_apply_apply]
        cases b <;> simp [Equiv.swap_apply_left, Equiv.swap_apply_right]
      · have hne : g.symm a ≠ x := fun heq => ha (by rw [← heq, Equiv.apply_symm_apply])
        have h1 : (g.symm a, b) ≠ (x, false) := fun heq => hne (congrArg Prod.fst heq)
        have h2 : (g.symm a, b) ≠ (x, true) := fun heq => hne (congrArg Prod.fst heq)
        have h3 : (a, b) ≠ (g x, false) := fun heq => ha (congrArg Prod.fst heq)
        have h4 : (a, b) ≠ (g x, true) := fun heq => ha (congrArg Prod.fst heq)
        rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h3 h4]
        simp [Prod.map_apply, Equiv.apply_symm_apply]
    have hinv_h : h⁻¹ = h := Equiv.swap_inv _ _
    have hz_eq : z = Equiv.swap (g x, false) (g x, true) * Equiv.swap (x, false) (x, true) := by
      dsimp [z]
      rw [hconj, hinv_h]
    have hz_sq : z * z = 1 := by
      rw [hz_eq]
      apply Equiv.ext
      rintro ⟨a, b⟩
      simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
      by_cases hax : a = x
      · rw [hax]
        have h1 : (x, false) ≠ (g x, false) := fun heq => hgx (congrArg Prod.fst heq).symm
        have h2 : (x, false) ≠ (g x, true) := fun heq => hgx (congrArg Prod.fst heq).symm
        have h3 : (x, true) ≠ (g x, false) := fun heq => hgx (congrArg Prod.fst heq).symm
        have h4 : (x, true) ≠ (g x, true) := fun heq => hgx (congrArg Prod.fst heq).symm
        cases b <;> simp [Equiv.swap_apply_left, Equiv.swap_apply_right,
          Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h3 h4]
      · by_cases hagx : a = g x
        · rw [hagx]
          have h1 : (g x, false) ≠ (x, false) := fun heq => hgx (congrArg Prod.fst heq)
          have h2 : (g x, false) ≠ (x, true) := fun heq => hgx (congrArg Prod.fst heq)
          have h3 : (g x, true) ≠ (x, false) := fun heq => hgx (congrArg Prod.fst heq)
          have h4 : (g x, true) ≠ (x, true) := fun heq => hgx (congrArg Prod.fst heq)
          cases b <;> simp [Equiv.swap_apply_left, Equiv.swap_apply_right,
            Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h3 h4]
        · have h1 : (a, b) ≠ (x, false) := fun heq => hax (congrArg Prod.fst heq)
          have h2 : (a, b) ≠ (x, true) := fun heq => hax (congrArg Prod.fst heq)
          have h3 : (a, b) ≠ (g x, false) := fun heq => hagx (congrArg Prod.fst heq)
          have h4 : (a, b) ≠ (g x, true) := fun heq => hagx (congrArg Prod.fst heq)
          simp [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h3 h4]
    have hz_ne : z ≠ 1 := by
      intro heq
      have hval := congrArg (fun p : Equiv.Perm (α × Bool) => p (x, false)) heq
      rw [hz_eq] at hval
      simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, Equiv.swap_apply_left] at hval
      have h3 : (x, true) ≠ (g x, false) := fun h => hgx (congrArg Prod.fst h).symm
      have h4 : (x, true) ≠ (g x, true) := fun h => hgx (congrArg Prod.fst h).symm
      rw [Equiv.swap_apply_of_ne_of_ne h3 h4] at hval
      exact Bool.noConfusion (congrArg Prod.snd hval)
    exact ⟨hz_eq, hz_sq, hz_ne⟩
  · intro G β _ φ g h hz hg
    apply hz
    simp [map_mul, map_inv, hg]

/-! ## §2. Odd Involution Fixed Point & Non-Polynomiality (`docs/results/dp/decision.md`, "A finite action sees z") -/

/-- Every involution on a finite set of odd cardinality has a fixed point, and any function
matching a polynomial `B` up to `O(q^{n-5})` on all positive multiples of `L ≥ 1` while exceeding
`B(q) + q^{n-4}/2` on all sufficiently large odd integers cannot be eventually polynomial. -/
theorem odd_involution_fixed_point_and_nonpolynomial :
    (∀ {q : ℕ} (z : Equiv.Perm (Fin q)), Odd q → z * z = 1 → ∃ i : Fin q, z i = i) ∧
    (∀ {n L : ℕ} (B : Polynomial ℝ) (f : ℕ → ℝ),
      5 ≤ n → 1 ≤ L →
      (∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, 1 ≤ k →
        |f (k * L) - B.eval ((k * L : ℕ) : ℝ)| ≤ C * ((k * L : ℕ) : ℝ) ^ (n - 5)) →
      (∃ K₀ : ℕ, ∀ m : ℕ, K₀ ≤ m →
        B.eval ((2 * m + 1 : ℕ) : ℝ) + ((2 * m + 1 : ℕ) : ℝ) ^ (n - 4) / 2 ≤ f (2 * m + 1)) →
      ¬ ∃ (P : Polynomial ℝ) (Q₀ : ℕ), ∀ q : ℕ, Q₀ ≤ q → f q = P.eval (q : ℝ)) := by
  refine ⟨?_, ?_⟩
  · intro q z hodd hzz
    have hinv : ∀ i : Fin q, z (z i) = i := fun i => by
      have := congrArg (fun p : Equiv.Perm (Fin q) => p i) hzz
      simpa [Equiv.Perm.mul_apply] using this
    let F : Finset (Fin q) := Finset.univ.filter (fun i => z i = i)
    let Mpos : Finset (Fin q) := Finset.univ.filter (fun i => i < z i)
    let Mneg : Finset (Fin q) := Finset.univ.filter (fun i => z i < i)
    have hcard_eq : Mpos.card = Mneg.card := by
      refine Finset.card_bij (fun i _ => z i) ?_ ?_ ?_
      · intro i hi
        simp only [Mpos, Mneg, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        rwa [hinv i]
      · intro i₁ _ i₂ _ heq
        exact z.injective heq
      · intro j hj
        simp only [Mpos, Mneg, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact ⟨z j, by rwa [hinv j], hinv j⟩
    have hdisj1 : Disjoint F Mpos := by
      rw [Finset.disjoint_left]
      intro i hiF hiM
      simp only [F, Mpos, Finset.mem_filter, Finset.mem_univ, true_and] at hiF hiM
      rw [hiF] at hiM
      exact lt_irrefl i hiM
    have hdisj2 : Disjoint (F ∪ Mpos) Mneg := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [F, Mpos, Mneg, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
      rcases hi1 with hF | hM
      · rw [hF] at hi2; exact lt_irrefl i hi2
      · exact lt_asymm hM hi2
    have hunion : (F ∪ Mpos) ∪ Mneg = Finset.univ := by
      ext i
      simp only [F, Mpos, Mneg, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rcases lt_trichotomy i (z i) with hlt | heq | hgt
      · exact Or.inl (Or.inr hlt)
      · exact Or.inl (Or.inl heq.symm)
      · exact Or.inr hgt
    have hsum : F.card + 2 * Mpos.card = q := by
      have h1 : ((F ∪ Mpos) ∪ Mneg).card = q := by rw [hunion, Finset.card_univ, Fintype.card_fin]
      rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1, ← hcard_eq] at h1
      omega
    rcases hodd with ⟨r, hr⟩
    have hF_pos : 0 < F.card := by omega
    rcases Finset.card_pos.mp hF_pos with ⟨i, hi⟩
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact ⟨i, hi⟩
  · intro n L B f hn hL ⟨C, hC_nn, hmult⟩ ⟨K₀, hodd_lb⟩ ⟨P, Q₀, hP⟩
    set D : Polynomial ℝ := P - B
    -- Step 1: Prove `D.natDegree ≤ n - 5` using the multiples `k * L`.
    have hdeg_le : D.natDegree ≤ n - 5 := by
      by_contra hgt
      push Not at hgt
      have hd_ge : n - 4 ≤ D.natDegree := by omega
      have hd_pos : 1 ≤ D.natDegree := by omega
      have hD_ne : D ≠ 0 := by
        intro h0; rw [h0, Polynomial.natDegree_zero] at hgt; omega
      set d := D.natDegree
      set a := D.leadingCoeff
      have ha_pos : 0 < |a| := abs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hD_ne)
      set S : ℝ := ∑ i ∈ Finset.range d, |D.coeff i|
      have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
      -- Lower bound `(|a| * q - S) * q^{d - 1} ≤ |D.eval q|` for every `q ≥ 1`.
      have hpoly_lb : ∀ q : ℝ, 1 ≤ q → (|a| * q - S) * q ^ (d - 1) ≤ |D.eval q| := fun q hq1 => by
        have heval : D.eval q = a * q ^ d + ∑ i ∈ Finset.range d, D.coeff i * q ^ i := by
          rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, add_comm]
          rfl
        have htail : |∑ i ∈ Finset.range d, D.coeff i * q ^ i| ≤ S * q ^ (d - 1) := by
          calc |∑ i ∈ Finset.range d, D.coeff i * q ^ i|
              ≤ ∑ i ∈ Finset.range d, |D.coeff i * q ^ i| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ i ∈ Finset.range d, |D.coeff i| * q ^ (d - 1) := by
                refine Finset.sum_le_sum fun i hi => ?_
                have hi_lt : i < d := Finset.mem_range.mp hi
                rw [abs_mul, abs_pow, abs_of_nonneg (by linarith : 0 ≤ q)]
                exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq1 (by omega)) (abs_nonneg _)
            _ = S * q ^ (d - 1) := by rw [← Finset.sum_mul]
        have hrev : |a * q ^ d| - |∑ i ∈ Finset.range d, D.coeff i * q ^ i| ≤ |D.eval q| := by
          rw [heval]
          have htri := abs_sub_abs_le_abs_sub (a * q ^ d) (-(∑ i ∈ Finset.range d, D.coeff i * q ^ i))
          simpa [sub_neg_eq_add, abs_neg] using htri
        have hlead : |a * q ^ d| = |a| * q * q ^ (d - 1) := by
          have hd_eq : q ^ d = q ^ ((d - 1) + 1) := congrArg (q ^ ·) (by omega)
          rw [abs_mul, abs_pow, abs_of_nonneg (by linarith : 0 ≤ q), hd_eq, pow_succ]
          ring
        nlinarith
      -- Choose `k : ℕ` large enough that `k * L ≥ Q₀`, `k ≥ 1`, and `|a| * (k * L) > S + C`.
      obtain ⟨k₀, hk₀⟩ := exists_nat_gt ((S + C) / |a|)
      set k := max (max 1 Q₀) k₀
      have hk1 : 1 ≤ k := le_trans (le_max_left 1 Q₀) (le_max_left _ _)
      have hkL_ge_Q0 : Q₀ ≤ k * L := by
        have h1 : Q₀ ≤ k := le_trans (le_max_right 1 Q₀) (le_max_left _ _)
        calc Q₀ ≤ k := h1
          _ = k * 1 := (Nat.mul_one k).symm
          _ ≤ k * L := Nat.mul_le_mul_left k hL
      have hkL_ge1 : (1 : ℝ) ≤ ((k * L : ℕ) : ℝ) := by
        have : 1 ≤ k * L := Nat.mul_le_mul hk1 hL
        exact_mod_cast this
      have hkL_gt : (S + C) / |a| < ((k * L : ℕ) : ℝ) := by
        have h1 : (k₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast (le_max_right (max 1 Q₀) k₀)
        have h2 : (k : ℝ) ≤ ((k * L : ℕ) : ℝ) := by
          have : k ≤ k * L := by
            calc k = k * 1 := (Nat.mul_one k).symm
              _ ≤ k * L := Nat.mul_le_mul_left k hL
          exact_mod_cast this
        linarith
      have hDeval : D.eval ((k * L : ℕ) : ℝ) = f (k * L) - B.eval ((k * L : ℕ) : ℝ) := by
        dsimp [D]; rw [Polynomial.eval_sub, hP (k * L) hkL_ge_Q0]
      have hub : |D.eval ((k * L : ℕ) : ℝ)| ≤ C * ((k * L : ℕ) : ℝ) ^ (d - 1) := by
        rw [hDeval]
        calc |f (k * L) - B.eval ((k * L : ℕ) : ℝ)|
            ≤ C * ((k * L : ℕ) : ℝ) ^ (n - 5) := hmult k hk1
          _ ≤ C * ((k * L : ℕ) : ℝ) ^ (d - 1) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hkL_ge1 (by omega)) hC_nn
      have hlb := hpoly_lb ((k * L : ℕ) : ℝ) hkL_ge1
      have hpow_pos : (0 : ℝ) < ((k * L : ℕ) : ℝ) ^ (d - 1) := pow_pos (by linarith) _
      have hstrict : S + C < |a| * ((k * L : ℕ) : ℝ) := by
        rwa [div_lt_iff₀ ha_pos, mul_comm] at hkL_gt
      nlinarith
    -- Step 2: Since `D.natDegree ≤ n - 5`, `|D.eval q| ≤ M * q^{n - 5}` for all `q ≥ 1`.
    set M : ℝ := ∑ i ∈ Finset.range (D.natDegree + 1), |D.coeff i|
    have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hD_ub : ∀ q : ℝ, 1 ≤ q → |D.eval q| ≤ M * q ^ (n - 5) := fun q hq1 => by
      rw [Polynomial.eval_eq_sum_range]
      calc |∑ i ∈ Finset.range (D.natDegree + 1), D.coeff i * q ^ i|
          ≤ ∑ i ∈ Finset.range (D.natDegree + 1), |D.coeff i * q ^ i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Finset.range (D.natDegree + 1), |D.coeff i| * q ^ (n - 5) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hi_le : i ≤ D.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            rw [abs_mul, abs_pow, abs_of_nonneg (by linarith : 0 ≤ q)]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq1 (le_trans hi_le hdeg_le)) (abs_nonneg _)
        _ = M * q ^ (n - 5) := by rw [← Finset.sum_mul]
    -- Step 3: Contradict the odd-subsequence lower bound `q^{n - 4} / 2 ≤ D.eval q` for large `m`.
    obtain ⟨m₀, hm₀⟩ := exists_nat_gt (2 * M)
    set m := max (max K₀ Q₀) m₀
    have hm_K0 : K₀ ≤ m := le_trans (le_max_left K₀ Q₀) (le_max_left _ _)
    have hq_Q0 : Q₀ ≤ 2 * m + 1 := by
      have : Q₀ ≤ m := le_trans (le_max_right K₀ Q₀) (le_max_left _ _)
      omega
    have hq_ge1 : (1 : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) := by
      have : 1 ≤ 2 * m + 1 := by omega
      exact_mod_cast this
    have hq_gt : 2 * M < ((2 * m + 1 : ℕ) : ℝ) := by
      have h1 : (m₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast (le_max_right (max K₀ Q₀) m₀)
      have h2 : (m : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) := by
        have : m ≤ 2 * m + 1 := by omega
        exact_mod_cast this
      linarith
    have hodd_step := hodd_lb m hm_K0
    rw [hP (2 * m + 1) hq_Q0] at hodd_step
    have hD_lb : ((2 * m + 1 : ℕ) : ℝ) ^ (n - 4) / 2 ≤ D.eval ((2 * m + 1 : ℕ) : ℝ) := by
      dsimp [D]; rw [Polynomial.eval_sub]; linarith
    have hD_le := (le_abs_self _).trans (hD_ub ((2 * m + 1 : ℕ) : ℝ) hq_ge1)
    have hpow_eq : ((2 * m + 1 : ℕ) : ℝ) ^ (n - 4) =
        ((2 * m + 1 : ℕ) : ℝ) * ((2 * m + 1 : ℕ) : ℝ) ^ (n - 5) := by
      rw [show n - 4 = (n - 5) + 1 by omega, pow_succ, mul_comm]
    have hpow_pos : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) ^ (n - 5) := pow_pos (by linarith) _
    rw [hpow_eq] at hD_lb
    nlinarith

/-! ## §3. Seventh-Rank Excess (`docs/results/dp/decision.md`, "No finite action sees z") -/

/-- When no finite action detects `z`, every noncanonical flat cover with moved-count sum `M > 0`
has `Z - P = M q^{n - 7} + O(M q^{n - 8}) > 0` for all `q > max 0 C`. -/
theorem no_finite_action_positive_excess :
    ∀ {n : ℕ} {M C q : ℝ}, 8 ≤ n → 0 < M → 0 ≤ C → C < q →
      0 < M * q ^ (n - 7) - C * M * q ^ (n - 8) := by
  intro n M C q hn hM hC hCq
  have hq : 0 < q := lt_of_le_of_lt hC hCq
  have hpow : q ^ (n - 7) = q * q ^ (n - 8) := by
    rw [show n - 7 = (n - 8) + 1 by omega, pow_succ, mul_comm]
  rw [hpow]
  have hfac : M * (q * q ^ (n - 8)) - C * M * q ^ (n - 8) = M * (q - C) * q ^ (n - 8) := by ring
  rw [hfac]
  have h1 : 0 < q - C := sub_pos.mpr hCq
  positivity

end DPColoring.Decision
