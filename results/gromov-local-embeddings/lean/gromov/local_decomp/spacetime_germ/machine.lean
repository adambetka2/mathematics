module

public import gromov.local_decomp.spacetime_germ.lower_bound

@[expose] public section

/-!
Smooth Nash–Moser differential right inverse (`Gromov.Nash.Machine 4 11 26`) on an open jet
neighborhood of `mapStep7` and `spacetimeMap`, culminating in:

1. Purely algebraic `SRealization` formal-adjoint right inverse `solveS` over any commutative
   `ℝ`-algebra `S` with commuting derivations (`metric_solveS`).
2. Jet-level smooth realization `spacetimeCoeff : Tower 4 26 (R 11) → Coef 4 11 26` on the open
   domain `V = symmTrim 14 12 ⁻¹' U_good`, built via `splitWord`, `jetDeriv 14 12`, and
   `tensorData 26`, proving `mapStep7_machine : ∃ S : Machine 4 11 26, jet 26 mapStep7 0 ∈ S.domain`.
3. Coordinate-permutation conjugation transferring the Euclidean `Machine 4 11 26` from time-first
   `mapStep7` to Lean's time-last convention `spacetimeMap = toTimeLast ∘ mapStep7 ∘ toTimeFirst`.
4. Main target theorems:
   - `explicitSpacetimeGerm : ExplicitSpacetimeGerm`
   - `spacetimeFlatGerm : SpacetimeFlatGerm` (`RegularPseudoFlatGerm 3 1 10 1`)
   - `spacetimeLocalEmbed : SpacetimeLocalEmbed` (via `PseudoEmbed.local_pseudo_embedding_of_flat_germ`).
-/

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators Matrix
open Filter Metric Set Topology
open Gromov Gromov.Jets Gromov.Jets.RealChart Gromov.Universal Gromov.Targets Gromov.Nash
open Gromov.LocalDecomp

namespace Gromov.LocalDecomp.SpacetimeGerm

open SRealization

/-! ### 1. Purely Algebraic `SRealization` Right Inverse -/

section AlgebraicSolve

variable {S : Type*} [CommRing S] [Algebra ℝ S]

/-- Diagonal-slot correction factor: `1/2` on diagonal slots `i = j` (compensating the factor `2`
in `JetDiff.eSym i i`), `1` off-diagonal. -/
def diagScale (s : Fin 10) : ℝ :=
  if (slotPair s).1 = (slotPair s).2 then (1 / 2 : ℝ) else 1

lemma diagScale_smul_eSymSlot (s : Fin 10) :
    (algebraMap ℝ S (diagScale s)) • eSymSlot (S := S) s = Finsupp.single (slotSym s, 0) (1 : S) := by
  unfold diagScale eSymSlot eSym slotSym
  split_ifs with h
  · rw [smul_smul]
    have h1 : algebraMap ℝ S (1 / 2 : ℝ) * (2 : S) = 1 := by
      rw [show (2 : S) = algebraMap ℝ S (2 : ℝ) by rw [map_ofNat], ← map_mul]
      norm_num
    rw [h1, one_smul]
  · rw [map_one, one_smul]

lemma adj_add_left {n q : ℕ} (P : SRealization n q S) (s : SymSlot n) (h₁ h₂ : S) (w : SRow n S) :
    P.adj s (h₁ + h₂) w = P.adj s h₁ w + P.adj s h₂ w := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv =>
    simp only [map_add, hu, hv]; abel
  | single t f =>
    simp only [SRealization.adj_single]
    split_ifs
    · rw [mul_add, map_add]
    · simp

lemma adj_sum_left {n q : ℕ} {ι : Type*} (P : SRealization n q S) (s : SymSlot n)
    (T : Finset ι) (h : ι → S) (w : SRow n S) :
    P.adj s (∑ i ∈ T, h i) w = ∑ i ∈ T, P.adj s (h i) w := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    induction w using Finsupp.induction_linear with
    | zero => simp
    | add u v hu hv => rw [map_add, hu, hv, add_zero]
    | single t f => simp [SRealization.adj_single]
  | insert a T ha ih =>
    rw [Finset.sum_insert ha, adj_add_left, ih, Finset.sum_insert ha]

/-- All ways to split a derivative word `l` into `(l₁, l₂)` for the iterated Leibniz rule. -/
def splitWord {n : ℕ} : List (Fin n) → List (List (Fin n) × List (Fin n))
  | [] => [([], [])]
  | i :: l =>
      (splitWord l).map (fun p => (i :: p.1, p.2)) ++
      (splitWord l).map (fun p => (p.1, i :: p.2))

lemma splitWord_length_le {n : ℕ} (l : List (Fin n)) {p : List (Fin n) × List (Fin n)}
    (hp : p ∈ splitWord l) : p.1.length ≤ l.length ∧ p.2.length ≤ l.length := by
  induction l generalizing p with
  | nil =>
    simp only [splitWord, List.mem_singleton] at hp
    subst hp; exact ⟨le_rfl, le_rfl⟩
  | cons i l ih =>
    simp only [splitWord, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · have ⟨h1, h2⟩ := ih hq; exact ⟨by simp; omega, by simp; omega⟩
    · have ⟨h1, h2⟩ := ih hq; exact ⟨by simp; omega, by simp; omega⟩

lemma wordD_mul {n q : ℕ} (P : SRealization n q S) (l : List (Fin n)) (f g : S) :
    P.wordD l (f * g) = ((splitWord l).map fun p => P.wordD p.1 f * P.wordD p.2 g).sum := by
  induction l with
  | nil => simp [splitWord]
  | cons i l ih =>
    rw [wordD_cons, ih, splitWord, List.map_append, List.sum_append, List.map_map, List.map_map]
    have hmap_sum : ∀ L : List (List (Fin n) × List (Fin n)),
        P.D i ((L.map fun p => P.wordD p.1 f * P.wordD p.2 g).sum) =
          (L.map fun p => P.wordD (i :: p.1) f * P.wordD p.2 g).sum +
          (L.map fun p => P.wordD p.1 f * P.wordD (i :: p.2) g).sum := by
      intro L
      induction L with
      | nil => simp
      | cons p L ihL =>
        simp only [List.map_cons, List.sum_cons, map_add, ihL, Derivation.leibniz,
          smul_eq_mul, wordD_cons]
        ring
    exact hmap_sum (splitWord l)

lemma minus_eq_pow_smul_wordD {n q : ℕ} (P : SRealization n q S) (l : List (Fin n)) (f : S) :
    P.minus l f = ((-1 : ℝ) ^ l.length) • P.wordD l f := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [SRealization.minus_cons, ih, wordD_cons, List.length_cons, pow_succ]
    rw [show P.D i (((-1 : ℝ) ^ l.length) • P.wordD l f) =
        ((-1 : ℝ) ^ l.length) • P.D i (P.wordD l f) from
      LinearMap.map_smul (P.D i).toLinearMap _ _]
    rw [Algebra.smul_def, Algebra.smul_def]
    simp only [map_mul, map_neg, map_one]
    ring

lemma miWord_zero_eq {n : ℕ} : miWord (0 : MI n) = [] := by
  unfold miWord
  induction (List.finRange n) with
  | nil => rfl
  | cons i l ih => simp

/-- Explicit formal right inverse `solveS` of `P.metric` over `S`. -/
def solveS {N : ℕ} (P : SRealization 4 11 S) (Ginv : Matrix (Fin 4) (Fin 4) S)
    (Ainv : Matrix (Fin 7) (Fin 7) S) (I : Fin N → RowIdx)
    (u : Fin 3 → Fin N → S) (h : SymSlot 4 → S) (r : Fin 11) : S :=
  let hSlot (s : Fin 10) : S := diagScale s • h (slotSym s)
  let gFree (c : Fin 3) : S := ∑ s : Fin 10, B_S P Ginv Ainv s c * hSlot s
  let wRow (c : Fin 3) (i : Fin N) : S := P.minus (miWord (I i).1.val) (u c i * gFree c)
  (∑ c : Fin 3, ∑ i : Fin N,
    (-(R_coef0 P Ginv Ainv (I i).2 r * wRow c i) +
     ∑ k : Fin 4, P.D k (R_coef1 P Ginv Ainv (I i).2 k r * wRow c i))) -
  ∑ s : Fin 10, Ncomb_coef P Ginv Ainv s r * hSlot s

/-- **Master Algebraic Right-Inverse Theorem**: under `Ginv * G_S = 1`, `Ainv * A_S = 1`, and the
exact row-combination property `hu` for `M_S`, `solveS` satisfies `P.metric t (solveS ...) = h t`
for every symmetric slot `t : SymSlot 4`. -/
theorem metric_solveS {N : ℕ} (P : SRealization 4 11 S)
    {Ginv : Matrix (Fin 4) (Fin 4) S} {Ainv : Matrix (Fin 7) (Fin 7) S}
    (hG : Ginv * G_S P = 1) (hA : Ainv * A_S P Ginv = 1)
    (I : Fin N → RowIdx) (u : Fin 3 → Fin N → S)
    (hu : ∀ (c : Fin 3) (col : ColIdx),
      (∑ i : Fin N, u c i * M_S P Ginv Ainv (I i) col) =
        if col = (zeroLeMI 12, c) then 1 else 0)
    (h : SymSlot 4 → S) (t : SymSlot 4) :
    P.metric t (solveS P Ginv Ainv I u h) = h t := by
  let hSlot (s : Fin 10) : S := diagScale s • h (slotSym s)
  let gFree (c : Fin 3) : S := ∑ s : Fin 10, B_S P Ginv Ainv s c * hSlot s
  let wRow (c : Fin 3) (i : Fin N) : S := P.minus (miWord (I i).1.val) (u c i * gFree c)
  -- Step 1: `eSymFree c = ∑ i, u c i • wordDS (miWord (I i).1) (R_row (I i).2)`
  have heFree (c : Fin 3) :
      eSymFree (S := S) c =
        ∑ i : Fin N, u c i • P.wordDS (miWord (I i).1.val) (R_row P Ginv Ainv (I i).2) := by
    simp_rw [wordDS_R_row_eq P hG hA, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    have hsum :
        (∑ col : ColIdx, ∑ i : Fin N,
          (u c i * M_S P Ginv Ainv (I i) col) • P.wordDS (miWord col.1.val) (eSymFree col.2)) =
        ∑ col : ColIdx,
          (if col = (zeroLeMI 12, c) then (1 : S) else 0) •
            P.wordDS (miWord col.1.val) (eSymFree col.2) := by
      refine Finset.sum_congr rfl fun col _ => ?_
      rw [← Finset.sum_smul, hu c col]
    rw [hsum, Finset.sum_eq_single (zeroLeMI 12, c)]
    · simp only [↓reduceIte, one_smul, zeroLeMI, miWord_zero_eq, SRealization.wordDS_nil]
    · intro col _ hne; simp [hne]
    · intro hmem; exact (hmem (@Fintype.complete ColIdx _ (zeroLeMI 12, c))).elim
  -- Step 2: `h t = ∑ s, adj t (hSlot s) (eSymSlot s)`
  have hht : h t = ∑ s : Fin 10, P.adj t (hSlot s) (eSymSlot (S := S) s) := by
    have hterm (s : Fin 10) :
        P.adj t (hSlot s) (eSymSlot (S := S) s) = if slotSym s = t then h (slotSym s) else 0 := by
      have hs : hSlot s = algebraMap ℝ S (diagScale s) * h (slotSym s) := by
        simp [hSlot, Algebra.smul_def]
      rw [hs, ← SRealization.adj_smul, diagScale_smul_eSymSlot, SRealization.adj_single]
      split_ifs <;> simp
    simp_rw [hterm]
    rw [Finset.sum_eq_single (slotSymEquiv.symm t)]
    · have hst : slotSym (slotSymEquiv.symm t) = t := slotSymEquiv.apply_symm_apply t
      simp [hst]
    · intro s _ hne
      have hns : slotSym s ≠ t := fun e => hne (slotSymEquiv.injective (by
        change slotSym s = slotSym (slotSymEquiv.symm t)
        rw [e]; exact (slotSymEquiv.apply_symm_apply t).symm))
      simp [hns]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  -- Step 3: Decompose via `eSymSlot_eq_free_add_N_comb`, `heFree`, `R_row_eq_sum_F_S`, `N_comb_eq_sum_F_S`
  have hstep_R (c : Fin 3) (i : Fin N) :
      P.adj t (wRow c i) (R_row P Ginv Ainv (I i).2) =
        ∑ r : Fin 11, P.metric t (Pi.single r
          (-(R_coef0 P Ginv Ainv (I i).2 r * wRow c i) +
           ∑ k : Fin 4, P.D k (R_coef1 P Ginv Ainv (I i).2 k r * wRow c i))) := by
    rw [R_row_eq_sum_F_S, map_add, map_sum, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [SRealization.adj_smul, SRealization.adj_F_S, map_sum, Pi.single_add, map_add]
    congr 1
    have hpi : Pi.single r (∑ k : Fin 4, P.D k (R_coef1 P Ginv Ainv (I i).2 k r * wRow c i)) =
        (∑ k : Fin 4, Pi.single r (P.D k (R_coef1 P Ginv Ainv (I i).2 k r * wRow c i)) : Fin 11 → S) := by
      funext r'
      rw [Finset.sum_apply]
      by_cases hrr : r' = r
      · subst hrr; simp [Pi.single_eq_same]
      · simp [Pi.single_eq_of_ne hrr]
    rw [hpi, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [SRealization.adj_smul, SRealization.adj_nextS, SRealization.adj_F_S, neg_neg]
  have hstep_N (s : Fin 10) :
      P.adj t (hSlot s) (N_comb P Ginv Ainv s) =
        ∑ r : Fin 11, P.metric t (Pi.single r (-(Ncomb_coef P Ginv Ainv s r * hSlot s))) := by
    rw [N_comb_eq_sum_F_S, map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [SRealization.adj_smul, SRealization.adj_F_S]
  -- Step 4: Assemble `h t = ∑ r, P.metric t (Pi.single r (solveS ... r)) = P.metric t (solveS ...)`
  have hdecomp : solveS P Ginv Ainv I u h = ∑ r : Fin 11, Pi.single r (solveS P Ginv Ainv I u h r) := by
    funext r; simp [Finset.sum_apply, Pi.single_apply]
  rw [hht]
  simp_rw [eSymSlot_eq_free_add_N_comb P hG hA, map_add, Finset.sum_add_distrib, map_sum]
  have hfree_part :
      (∑ s : Fin 10, ∑ c : Fin 3, P.adj t (hSlot s) (B_S P Ginv Ainv s c • eSymFree c)) =
      ∑ c : Fin 3, ∑ i : Fin N, P.adj t (wRow c i) (R_row P Ginv Ainv (I i).2) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp_rw [SRealization.adj_smul, ← adj_sum_left]
    change P.adj t (gFree c) (eSymFree c) = _
    rw [heFree c, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [SRealization.adj_smul, SRealization.adj_wordDS]
  rw [hfree_part]
  simp_rw [hstep_R, hstep_N]
  rw [hdecomp, map_sum]
  have hswap1 :
      (∑ c : Fin 3, ∑ i : Fin N, ∑ r : Fin 11,
        P.metric t (Pi.single r (-(R_coef0 P Ginv Ainv (I i).2 r * wRow c i) +
          ∑ k : Fin 4, P.D k (R_coef1 P Ginv Ainv (I i).2 k r * wRow c i)))) =
      ∑ r : Fin 11, ∑ c : Fin 3, ∑ i : Fin N,
        P.metric t (Pi.single r (-(R_coef0 P Ginv Ainv (I i).2 r * wRow c i) +
          ∑ k : Fin 4, P.D k (R_coef1 P Ginv Ainv (I i).2 k r * wRow c i))) := by
    trans (∑ c : Fin 3, ∑ r : Fin 11, ∑ i : Fin N,
        P.metric t (Pi.single r (-(R_coef0 P Ginv Ainv (I i).2 r * wRow c i) +
          ∑ k : Fin 4, P.D k (R_coef1 P Ginv Ainv (I i).2 k r * wRow c i))))
    · exact Finset.sum_congr rfl fun c _ => Finset.sum_comm
    · exact Finset.sum_comm
  have hswap2 :
      (∑ s : Fin 10, ∑ r : Fin 11,
        P.metric t (Pi.single r (-(Ncomb_coef P Ginv Ainv s r * hSlot s)))) =
      ∑ r : Fin 11, ∑ s : Fin 10,
        P.metric t (Pi.single r (-(Ncomb_coef P Ginv Ainv s r * hSlot s))) :=
    Finset.sum_comm
  rw [hswap1, hswap2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp_rw [← map_sum]
  rw [← map_add]
  congr 1
  funext r'
  simp only [solveS, Pi.add_apply, Finset.sum_apply, Pi.single_apply, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  by_cases hrr : r' = r
  · subst hrr; simp [hSlot, gFree, wRow]
  · simp [hrr]

end AlgebraicSolve

/-! ### 2. Smooth Jet-Space Realization (`Machine 4 11 26` on `symmTrim 14 12 ⁻¹' U_good`) -/

section SmoothMachine

private lemma clm_norm_smul_le (r : ℝ) (f : Tower 4 26 (Mat 4) →L[ℝ] ℝ) : ‖r • f‖ ≤ ‖r‖ * ‖f‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => by
    have h1 : (r • f) v = r * f v := rfl
    rw [h1, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm f v) (norm_nonneg r)

private local instance : IsBoundedSMul ℝ (Tower 4 26 (Mat 4) →L[ℝ] ℝ) where
  dist_smul_pair' r x y := by
    rw [dist_eq_norm (r • x) (r • y), dist_eq_norm r 0, dist_eq_norm x y, sub_zero r, (smul_sub r x y).symm]
    exact clm_norm_smul_le r (x - y)
  dist_pair_smul' r₁ r₂ x := by
    rw [dist_eq_norm (r₁ • x) (r₂ • x), dist_eq_norm r₁ r₂, dist_eq_norm x 0, sub_zero x, (sub_smul r₁ r₂ x).symm]
    exact clm_norm_smul_le (r₁ - r₂) x

private lemma clm_smul_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℝ) (L : E →L[ℝ] ℝ) (v : E) : (a • L) v = a * L v := rfl

private lemma clm_add_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L₁ L₂ : E →L[ℝ] ℝ) (v : E) : (L₁ + L₂) v = L₁ v + L₂ v := rfl

private lemma clm_sub_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L₁ L₂ : E →L[ℝ] ℝ) (v : E) : (L₁ - L₂) v = L₁ v - L₂ v := rfl

private lemma clm_sum_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) (L : ι → (E →L[ℝ] ℝ)) (v : E) :
    (∑ i ∈ s, L i) v = ∑ i ∈ s, L i v := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, clm_add_apply, ih]

/-- Jet-level `T_coef` on `Tower 4 2 (R 11)`. -/
def T_coef_jet (z : Tower 4 2 (R 11)) (k : Fin 4) (r : Fin 11) : ℝ :=
  ∑ m : Fin 4, (G_jet z)⁻¹ k m * (timeFirstSign 10 r * d1Jet z m r)

/-- Jet-level `N_coef` on `Tower 4 2 (R 11)`. -/
def N_coef_jet (z : Tower 4 2 (R 11)) (a : Fin 7) (r : Fin 11) : ℝ :=
  (if r.val = 4 + a.val then (1 : ℝ) else 0) -
    ∑ k : Fin 4, d1Jet z k ⟨4 + a.val, by omega⟩ * T_coef_jet z k r

/-- Jet-level `Ncomb_coef` on `Tower 4 2 (R 11)`. -/
def Ncomb_coef_jet (z : Tower 4 2 (R 11)) (s : Fin 10) (r : Fin 11) : ℝ :=
  if h : s.val < 7 then ∑ a : Fin 7, (A_jet z)⁻¹ ⟨s.val, h⟩ a * N_coef_jet z a r else 0

/-- Jet-level `R_coef1` on `Tower 4 2 (R 11)`. -/
def R_coef1_jet (z : Tower 4 2 (R 11)) (m k : Fin 4) (r : Fin 11) : ℝ :=
  -Ncomb_coef_jet z (symId k m) r

/-- Jet-level `R_coef0` on `Tower 4 14 (R 11)` (lifts `T_coef`, `∂_k Ncomb_coef`, `Γ * Ncomb_coef`). -/
def R_coef0_jet (z : Tower 4 14 (R 11)) (m : Fin 4) (r : Fin 11) : ℝ :=
  let z2 := symmTrim 2 12 z
  T_coef_jet z2 m r -
    (∑ k : Fin 4, jetDeriv 2 12 (fun w => Ncomb_coef_jet w (symId k m) r) [k] z) -
    (∑ s : Fin 10, slotMult s * Γ_jet z2 m (slotPair s).1 (slotPair s).2 * Ncomb_coef_jet z2 s r)

lemma contDiffOn_T_coef_jet (k : Fin 4) (r : Fin 11) :
    ContDiffOn ℝ ∞ (fun z => T_coef_jet z k r) U0_2 := by
  unfold T_coef_jet
  refine ContDiffOn.sum fun m _ => ?_
  have hinv := contDiffOn_matrix_inv (U := Set.univ) (fun a b => (contDiff_G_jet a b).contDiffOn) k m
  rw [Set.univ_inter] at hinv
  have hsub : U0_2 ⊆ {z : Tower 4 2 (R 11) | (G_jet z).det ≠ 0} := fun _ hz => hz.1
  exact (hinv.mono hsub).mul (contDiffOn_const.mul (contDiff_d1Jet m r).contDiffOn)

lemma contDiffOn_N_coef_jet (a : Fin 7) (r : Fin 11) :
    ContDiffOn ℝ ∞ (fun z => N_coef_jet z a r) U0_2 := by
  unfold N_coef_jet
  refine contDiffOn_const.sub (ContDiffOn.sum fun k _ => ?_)
  exact (contDiff_d1Jet k ⟨4 + a.val, by omega⟩).contDiffOn.mul (contDiffOn_T_coef_jet k r)

lemma contDiffOn_Ncomb_coef_jet (s : Fin 10) (r : Fin 11) :
    ContDiffOn ℝ ∞ (fun z => Ncomb_coef_jet z s r) U0_2 := by
  unfold Ncomb_coef_jet
  split_ifs with h
  · refine ContDiffOn.sum fun a _ => ?_
    exact (contDiffOn_matrix_inv contDiffOn_A_jet ⟨s.val, h⟩ a).mul (contDiffOn_N_coef_jet a r)
  · exact contDiffOn_const

lemma contDiffOn_R_coef1_jet (m k : Fin 4) (r : Fin 11) :
    ContDiffOn ℝ ∞ (fun z => R_coef1_jet z m k r) U0_2 :=
  (contDiffOn_Ncomb_coef_jet (symId k m) r).neg

lemma contDiffOn_R_coef0_jet (m : Fin 4) (r : Fin 11) :
    ContDiffOn ℝ ∞ (fun z => R_coef0_jet z m r) U0_14 := by
  rw [U0_14_eq_preimage_U0_2]
  unfold R_coef0_jet
  have htrim : ContDiffOn ℝ ∞ (symmTrim (n := 4) (F := R 11) 2 12) (symmTrim 2 12 ⁻¹' U0_2) :=
    (contDiff_symmTrim 2 12).contDiffOn
  refine ((contDiffOn_T_coef_jet m r).comp htrim fun _ hz => hz).sub ?_ |>.sub ?_
  · refine ContDiffOn.sum fun k _ =>
      contDiffOn_jetDeriv (a := 2) (k := 12) isOpen_U0_2 (contDiffOn_Ncomb_coef_jet (symId k m) r) [k]
  · refine ContDiffOn.sum fun s _ => ?_
    have hΓ : ContDiffOn ℝ ∞ (fun z => Γ_jet (symmTrim 2 12 z) m (slotPair s).1 (slotPair s).2)
        (symmTrim 2 12 ⁻¹' U0_2) :=
      (contDiffOn_Γ_jet m (slotPair s).1 (slotPair s).2).comp htrim fun _ hz => hz.1
    have hN : ContDiffOn ℝ ∞ (fun z => Ncomb_coef_jet (symmTrim 2 12 z) s r)
        (symmTrim 2 12 ⁻¹' U0_2) :=
      (contDiffOn_Ncomb_coef_jet s r).comp htrim fun _ hz => hz
    exact (contDiffOn_const.mul hΓ).mul hN

/-- Jet-level smooth realization of `P.minus l (f * h_t)` as a `Tower 4 26 (Mat 4) →L[ℝ] ℝ`
depending smoothly on `z : Tower 4 26 (R 11)`. -/
def minusProdCLM (l : List (Fin 4)) (f : Tower 4 14 (R 11) → ℝ) (t : SymSlot 4)
    (z : Tower 4 26 (R 11)) : Tower 4 26 (Mat 4) →L[ℝ] ℝ :=
  ((-1 : ℝ) ^ l.length) •
    ((splitWord l).map fun p => jetDeriv 14 12 f p.1 z • tensorData 26 t p.2).sum

lemma contDiffOn_list_sum {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {U : Set E} {ι : Type*}
    (L : List ι) (F : ι → E → G) (hF : ∀ x ∈ L, ContDiffOn ℝ ∞ (F x) U) :
    ContDiffOn ℝ ∞ (fun z => (L.map fun x => F x z).sum) U := by
  induction L with
  | nil => simpa using contDiffOn_const (c := (0 : G))
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hF a List.mem_cons_self).add
      (ih fun x hx => hF x (List.mem_cons_of_mem a hx))

lemma contDiffOn_minusProdCLM {U : Set (Tower 4 14 (R 11))} (hU : IsOpen U)
    {f : Tower 4 14 (R 11) → ℝ} (hf : ContDiffOn ℝ ∞ f U)
    (l : List (Fin 4)) (t : SymSlot 4) :
    ContDiffOn ℝ ∞ (minusProdCLM l f t) (symmTrim 14 12 ⁻¹' U) := by
  unfold minusProdCLM
  have hsum : ContDiffOn ℝ ∞
      (fun z => ((splitWord l).map fun p => jetDeriv 14 12 f p.1 z • tensorData 26 t p.2).sum)
      (symmTrim 14 12 ⁻¹' U) :=
    contDiffOn_list_sum (G := Tower 4 26 (Mat 4) →L[ℝ] ℝ) (splitWord l)
      (fun p z => jetDeriv 14 12 f p.1 z • tensorData 26 t p.2) fun p _ =>
        (contDiffOn_jetDeriv (a := 14) (k := 12) hU hf p.1).smul contDiffOn_const
  exact (contDiffOn_const (c := ((-1 : ℝ) ^ l.length))).smul hsum

/-- Scalar product `diagScale s * u c i w * B_jet (symmTrim 2 12 w) s c` on an open domain `U ⊆ U0_14`. -/
def prodCoef {N : ℕ} (u : Fin 3 → Fin N → Tower 4 14 (R 11) → ℝ)
    (c : Fin 3) (i : Fin N) (s : Fin 10) (w : Tower 4 14 (R 11)) : ℝ :=
  diagScale s * (u c i w * B_jet (symmTrim 2 12 w) s c)

lemma contDiffOn_prodCoef {N : ℕ} {U : Set (Tower 4 14 (R 11))} (hU_sub14 : U ⊆ U0_14)
    {u : Fin 3 → Fin N → Tower 4 14 (R 11) → ℝ} (hu : ∀ c i, ContDiffOn ℝ ∞ (u c i) U)
    (c : Fin 3) (i : Fin N) (s : Fin 10) :
    ContDiffOn ℝ ∞ (prodCoef u c i s) U := by
  unfold prodCoef
  have hB : ContDiffOn ℝ ∞ (fun w => B_jet (symmTrim 2 12 w) s c) U :=
    (contDiffOn_B_jet s c).comp (contDiff_symmTrim 2 12).contDiffOn fun w hw => by
      have h14 : w ∈ U0_14 := hU_sub14 hw
      rwa [U0_14_eq_preimage_U0_2] at h14
  exact contDiffOn_const.mul ((hu c i).mul hB)

/-- Main differential-sum part of `solveCoordCLM`. -/
def solveMainCLM {N : ℕ} (I : Fin N → RowIdx) (u : Fin 3 → Fin N → Tower 4 14 (R 11) → ℝ)
    (r : Fin 11) (z : Tower 4 26 (R 11)) : Tower 4 26 (Mat 4) →L[ℝ] ℝ :=
  ∑ c : Fin 3, ∑ i : Fin N, ∑ s : Fin 10,
    ((-R_coef0_jet (symmTrim 14 12 z) (I i).2 r +
        ∑ k : Fin 4, jetDeriv 14 12 (fun w => R_coef1_jet (symmTrim 2 12 w) (I i).2 k r) [k] z) •
      minusProdCLM (miWord (I i).1.val) (prodCoef u c i s) (slotSym s) z -
     ∑ k : Fin 4,
      R_coef1_jet (symmTrim 2 12 (symmTrim 14 12 z)) (I i).2 k r •
        minusProdCLM (k :: miWord (I i).1.val) (prodCoef u c i s) (slotSym s) z)

/-- Algebraic tail part of `solveCoordCLM`. -/
def solveTailCLM (r : Fin 11) (z : Tower 4 26 (R 11)) : Tower 4 26 (Mat 4) →L[ℝ] ℝ :=
  ∑ s : Fin 10, (Ncomb_coef_jet (symmTrim 2 12 (symmTrim 14 12 z)) s r * diagScale s) •
    tensorData 26 (slotSym s) []

/-- Coordinate `r : Fin 11` of the order-26 linear right-inverse coefficient map on `Tower 4 26 (R 11)`. -/
def solveCoordCLM {N : ℕ} (I : Fin N → RowIdx) (u : Fin 3 → Fin N → Tower 4 14 (R 11) → ℝ)
    (r : Fin 11) (z : Tower 4 26 (R 11)) : Tower 4 26 (Mat 4) →L[ℝ] ℝ :=
  solveMainCLM I u r z - solveTailCLM r z

lemma contDiffOn_solveMainCLM {N : ℕ} {U : Set (Tower 4 14 (R 11))}
    (hU_open : IsOpen U) (hU_sub14 : U ⊆ U0_14)
    (I : Fin N → RowIdx) {u : Fin 3 → Fin N → Tower 4 14 (R 11) → ℝ}
    (hu : ∀ c i, ContDiffOn ℝ ∞ (u c i) U) (r : Fin 11) :
    ContDiffOn ℝ ∞ (solveMainCLM I u r) (symmTrim 14 12 ⁻¹' U) := by
  let V := symmTrim 14 12 ⁻¹' U
  have hU_sub2 : ∀ w ∈ U, symmTrim 2 12 w ∈ U0_2 := fun w hw => by
    have h14 : w ∈ U0_14 := hU_sub14 hw
    rwa [U0_14_eq_preimage_U0_2] at h14
  have htrim14 : ContDiffOn ℝ ∞ (symmTrim (n := 4) (F := R 11) 14 12) V :=
    (contDiff_symmTrim 14 12).contDiffOn
  have htrim2 : ContDiffOn ℝ ∞ (fun z : Tower 4 26 (R 11) => symmTrim 2 12 (symmTrim 14 12 z)) V :=
    (contDiff_symmTrim 2 12).contDiffOn.comp htrim14 (mapsTo_univ _ _)
  unfold solveMainCLM
  refine ContDiffOn.sum fun c _ => ContDiffOn.sum fun i _ => ContDiffOn.sum fun s _ => ?_
  have hR0 : ContDiffOn ℝ ∞ (fun z => R_coef0_jet (symmTrim 14 12 z) (I i).2 r) V :=
    (contDiffOn_R_coef0_jet (I i).2 r).comp htrim14 fun _ hz => hU_sub14 hz
  have hR1_U (k : Fin 4) : ContDiffOn ℝ ∞ (fun w => R_coef1_jet (symmTrim 2 12 w) (I i).2 k r) U :=
    (contDiffOn_R_coef1_jet (I i).2 k r).comp (contDiff_symmTrim 2 12).contDiffOn hU_sub2
  have hdR1 (k : Fin 4) : ContDiffOn ℝ ∞
      (jetDeriv 14 12 (fun w => R_coef1_jet (symmTrim 2 12 w) (I i).2 k r) [k]) V :=
    contDiffOn_jetDeriv (a := 14) (k := 12) hU_open (hR1_U k) [k]
  have hR1 (k : Fin 4) : ContDiffOn ℝ ∞
      (fun z => R_coef1_jet (symmTrim 2 12 (symmTrim 14 12 z)) (I i).2 k r) V :=
    (contDiffOn_R_coef1_jet (I i).2 k r).comp htrim2 fun _ hz => hU_sub2 _ hz
  have hmp1 := contDiffOn_minusProdCLM hU_open
    (contDiffOn_prodCoef hU_sub14 hu c i s) (miWord (I i).1.val) (slotSym s)
  have hmp2 (k : Fin 4) := contDiffOn_minusProdCLM hU_open
    (contDiffOn_prodCoef hU_sub14 hu c i s) (k :: miWord (I i).1.val) (slotSym s)
  exact ((hR0.neg.add (ContDiffOn.sum fun k _ => hdR1 k)).smul hmp1).sub
    (ContDiffOn.sum fun k _ => (hR1 k).smul (hmp2 k))

lemma contDiffOn_solveTailCLM {U : Set (Tower 4 14 (R 11))} (hU_sub14 : U ⊆ U0_14) (r : Fin 11) :
    ContDiffOn ℝ ∞ (solveTailCLM r) (symmTrim 14 12 ⁻¹' U) := by
  let V := symmTrim 14 12 ⁻¹' U
  have hU_sub2 : ∀ w ∈ U, symmTrim 2 12 w ∈ U0_2 := fun w hw => by
    have h14 : w ∈ U0_14 := hU_sub14 hw
    rwa [U0_14_eq_preimage_U0_2] at h14
  have htrim14 : ContDiffOn ℝ ∞ (symmTrim (n := 4) (F := R 11) 14 12) V :=
    (contDiff_symmTrim 14 12).contDiffOn
  have htrim2 : ContDiffOn ℝ ∞ (fun z : Tower 4 26 (R 11) => symmTrim 2 12 (symmTrim 14 12 z)) V :=
    (contDiff_symmTrim 2 12).contDiffOn.comp htrim14 (mapsTo_univ _ _)
  unfold solveTailCLM
  exact ContDiffOn.sum fun s _ =>
    (((contDiffOn_Ncomb_coef_jet s r).comp htrim2 fun _ hz => hU_sub2 _ hz).mul contDiffOn_const).smul
      contDiffOn_const

lemma contDiffOn_solveCoordCLM {N : ℕ} {U : Set (Tower 4 14 (R 11))}
    (hU_open : IsOpen U) (hU_sub14 : U ⊆ U0_14)
    (I : Fin N → RowIdx) {u : Fin 3 → Fin N → Tower 4 14 (R 11) → ℝ}
    (hu : ∀ c i, ContDiffOn ℝ ∞ (u c i) U) (r : Fin 11) :
    ContDiffOn ℝ ∞ (solveCoordCLM I u r) (symmTrim 14 12 ⁻¹' U) :=
  (contDiffOn_solveMainCLM hU_open hU_sub14 I hu r).sub (contDiffOn_solveTailCLM hU_sub14 r)

lemma contDiffOn_solveCLM {N : ℕ} {U : Set (Tower 4 14 (R 11))}
    (hU_open : IsOpen U) (hU_sub14 : U ⊆ U0_14)
    (I : Fin N → RowIdx) {u : Fin 3 → Fin N → Tower 4 14 (R 11) → ℝ}
    (hu : ∀ c i, ContDiffOn ℝ ∞ (u c i) U) :
    ContDiffOn ℝ ∞ (fun z => (ContinuousLinearMap.pi fun r => solveCoordCLM I u r z : Coef 4 11 26))
      (symmTrim 14 12 ⁻¹' U) := by
  let L : (Fin 11 → Tower 4 26 (Mat 4) →L[ℝ] ℝ) ≃L[ℝ] Coef 4 11 26 :=
    ContinuousLinearMap.piEquivL ℝ (Tower 4 26 (Mat 4)) (fun _ : Fin 11 => ℝ)
  have hc : ContDiffOn ℝ ∞ (fun z r => solveCoordCLM I u r z) (symmTrim 14 12 ⁻¹' U) :=
    contDiffOn_pi.mpr fun r => contDiffOn_solveCoordCLM hU_open hU_sub14 I hu r
  exact L.contDiff.comp_contDiffOn hc

private lemma fn_sum_val {O : Set (R 4)} {p : O} {ι : Type*} (s : Finset ι) (f : ι → Fn p) (y : O) :
    (∑ i ∈ s, f i).val y = ∑ i ∈ s, (f i).val y := by
  change (smoothRing p).val (∑ i ∈ s, f i) y = _
  rw [map_sum, Finset.sum_apply]; rfl

private lemma fn_sub_val {O : Set (R 4)} {p : O} (f g : Fn p) (y : O) :
    (f - g).val y = f.val y - g.val y := rfl

private lemma fn_add_val {O : Set (R 4)} {p : O} (f g : Fn p) (y : O) :
    (f + g).val y = f.val y + g.val y := rfl

private lemma fn_neg_val {O : Set (R 4)} {p : O} (f : Fn p) (y : O) :
    (-f).val y = -(f.val y) := rfl

private lemma fn_mul_val {O : Set (R 4)} {p : O} (f g : Fn p) (y : O) :
    (f * g).val y = f.val y * g.val y := rfl

private lemma smooth_comp_jet {O : Set (R 4)} (hO_open : IsOpen O) (p : O)
    {X : R 4 → R 11} (hX_O : OnPatch O X)
    {a : ℕ} {U' : Set (Tower 4 a (R 11))} (hU' : IsOpen U')
    (g : Tower 4 a (R 11) → ℝ) (hg : ContDiffOn ℝ ∞ g U')
    (hmem' : ∀ y : O, jet a X y.val ∈ U') :
    Smooth p (fun y : O => g (jet a X y.val)) :=
  restrict_smooth hO_open p (fun y =>
    (hg.contDiffAt (hU'.mem_nhds (hmem' y))).comp y.val (jet_smooth (hX_O y) a))

/-- Helper connecting `SRealization` derivations on `Fn p` to `iterD` and `wordPD`. -/
private def patchSRealization {O : Set (R 4)} (hO : IsOpen O) (p : O)
    {X : R 4 → R 11} (hX : OnPatch O X) : SRealization 4 11 (Fn p) where
  X := fields hO p hX
  D := differentiate hO p
  commute := fun i j f => Subtype.ext (Smooth.commute f.property hO i j)

private lemma patch_wordD_val {O : Set (R 4)} (hO : IsOpen O) (p : O)
    {X : R 4 → R 11} (hX : OnPatch O X)
    (l : List (Fin 4)) (f : Fn p) (y : O) :
    ((patchSRealization hO p hX).wordD l f).val y = iterD p l f.val y := by
  induction l generalizing y with
  | nil => rfl
  | cons i l ih =>
    change partialD p i ((patchSRealization hO p hX).wordD l f).val y =
      partialD p i (iterD p l f.val) y
    have hfun : ((patchSRealization hO p hX).wordD l f).val = iterD p l f.val := funext ih
    rw [hfun]

private lemma patch_wordD_of_onPatch {O : Set (R 4)} (hO : IsOpen O) (p : O)
    {X : R 4 → R 11} (hX : OnPatch O X)
    {g : R 4 → ℝ} (hg : OnPatch O g) (l : List (Fin 4)) (y : O) :
    ((patchSRealization hO p hX).wordD l ⟨fun z => g z.val, restrict_smooth hO p hg⟩).val y =
      wordPD l g y.val := by
  rw [patch_wordD_val, iter_tower hO p hg l y]
  have hreg : Reg g y.val := by
    filter_upwards [hO.eventually_mem y.property] with z hz
    exact hg ⟨z, hz⟩
  exact (wordPD_eq_iteratedFDeriv l hreg).symm

private lemma patch_metric_eq_variation {O : Set (R 4)} (hO : IsOpen O) (p : O)
    {X Y : R 4 → R 11} (hX : OnPatch O X) (hY : OnPatch O Y) (y : O) (i j : Fin 4) :
    ((patchSRealization hO p hX).metric (Sym2.mk i j) (fields hO p hY)).val y =
      variation X Y y.val i j := by
  let P := patchSRealization hO p hX
  change (smoothRing p).val (∑ r : Fin 11,
      (P.D (Sym2.mk i j).out.1 (P.X r) * P.D (Sym2.mk i j).out.2 (fields hO p hY r) +
       P.D (Sym2.mk i j).out.2 (P.X r) * P.D (Sym2.mk i j).out.1 (fields hO p hY r))) y = _
  rw [map_sum, Finset.sum_apply, variation_eq hO p y hX hY i j]
  unfold linearMetric
  rcases Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out (Sym2.mk i j)) with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · refine Finset.sum_congr rfl fun r _ => ?_
    change partialD p (Sym2.mk i j).out.1 (fun z => X z.val r) y *
        partialD p (Sym2.mk i j).out.2 (fun z => Y z.val r) y +
      partialD p (Sym2.mk i j).out.2 (fun z => X z.val r) y *
        partialD p (Sym2.mk i j).out.1 (fun z => Y z.val r) y = _
    rw [ha, hb]
  · refine Finset.sum_congr rfl fun r _ => ?_
    change partialD p (Sym2.mk i j).out.1 (fun z => X z.val r) y *
        partialD p (Sym2.mk i j).out.2 (fun z => Y z.val r) y +
      partialD p (Sym2.mk i j).out.2 (fun z => X z.val r) y *
        partialD p (Sym2.mk i j).out.1 (fun z => Y z.val r) y = _
    rw [ha, hb, add_comm]

/-- Explicit smooth Euclidean `Machine 4 11 26` on any open jet domain `symmTrim 14 12 ⁻¹' U`
equipped with smooth row-combination coefficients `u` isolating the degree-0 columns of `M_jet`. -/
def goodMachine {N : ℕ} {U : Set (Tower 4 14 (R 11))}
    (hU_open : IsOpen U) (hU_sub14 : U ⊆ U0_14)
    (I : Fin N → RowIdx) (u : Fin 3 → Fin N → Tower 4 14 (R 11) → ℝ)
    (hu_smooth : ∀ c i, ContDiffOn ℝ ∞ (u c i) U)
    (hu_spec_jet : ∀ {z}, z ∈ U → ∀ (c : Fin 3) (col : ColIdx),
      (∑ i : Fin N, u c i z * M_jet z (I i) col) = if col = (zeroLeMI 12, c) then 1 else 0) :
    Machine 4 11 26 where
  domain := symmTrim 14 12 ⁻¹' U
  coeff := fun z => ContinuousLinearMap.pi fun r => solveCoordCLM I u r z
  isOpen := hU_open.preimage (contDiff_symmTrim 14 12).continuous
  regular := contDiffOn_solveCLM hU_open hU_sub14 I hu_smooth
  solves := by
    intro X h x hX hd hh hs
    let V := symmTrim 14 12 ⁻¹' U
    have hV_open : IsOpen V := hU_open.preimage (contDiff_symmTrim 14 12).continuous
    have hmem_nhds : ∀ᶠ y in 𝓝 x, jet 26 X y ∈ V :=
      (jet_smooth hX.atPt 26).continuousAt (hV_open.mem_nhds hd)
    obtain ⟨O, hO_sub, hO_open, hxO⟩ := _root_.mem_nhds_iff.mp (((hX.and hh).and hs).and hmem_nhds)
    let p : O := ⟨x, hxO⟩
    have hX_O : OnPatch O X := fun y => (hO_sub y.property).1.1.1
    have hh_O : OnPatch O h := fun y => (hO_sub y.property).1.1.2
    have hs_O : ∀ y : O, ∀ i j, h y.val i j = h y.val j i := fun y => (hO_sub y.property).1.2
    have hV_O : ∀ y : O, jet 26 X y.val ∈ V := fun y => (hO_sub y.property).2
    have hRegX (y : O) : Reg X y.val := by
      filter_upwards [hO_open.eventually_mem y.property] with z hz; exact hX_O ⟨z, hz⟩
    have hU_O (y : O) : jet 14 X y.val ∈ U := by
      have hv := hV_O y
      change symmTrim 14 12 (jet 26 X y.val) ∈ U at hv
      rwa [symmTrim_jet (hRegX y)] at hv
    have hU2_O (y : O) : jet 2 X y.val ∈ U0_2 := by
      have h14 : jet 14 X y.val ∈ U0_14 := hU_sub14 (hU_O y)
      rw [U0_14_eq_preimage_U0_2] at h14
      change symmTrim 2 12 (jet 14 X y.val) ∈ U0_2 at h14
      rwa [symmTrim_jet (hRegX y)] at h14
    have hU3_O (y : O) : jet 3 X y.val ∈ U0_3 := by
      have h14 : jet 14 X y.val ∈ U0_14 := hU_sub14 (hU_O y)
      change symmTrim 3 11 (jet 14 X y.val) ∈ U0_3 at h14
      rwa [symmTrim_jet (hRegX y)] at h14
    let P := patchSRealization hO_open p hX_O
    -- Helper: lift any `ContDiffOn ℝ ∞ g U'` (`jet a X y ∈ U'`) to `Fn p`
    have liftFn {a : ℕ} {U' : Set (Tower 4 a (R 11))} (hU' : IsOpen U')
        {g : Tower 4 a (R 11) → ℝ} (hg : ContDiffOn ℝ ∞ g U')
        (hmem' : ∀ y : O, jet a X y.val ∈ U') : OnPatch O (fun y => g (jet a X y)) := fun y =>
      (hg.contDiffAt (hU'.mem_nhds (hmem' y))).comp y.val (jet_smooth (hX_O y) a)
    -- Construct `Ginv_fn` and `Ainv_fn` on `O`
    have hGinv_O (a b : Fin 4) : OnPatch O (fun y => (G_jet (jet 2 X y))⁻¹ a b) := by
      have hinv := contDiffOn_matrix_inv (U := Set.univ) (fun i j => (contDiff_G_jet i j).contDiffOn) a b
      rw [Set.univ_inter] at hinv
      have hsub : U0_2 ⊆ {z : Tower 4 2 (R 11) | (G_jet z).det ≠ 0} := fun _ hz => hz.1
      exact liftFn isOpen_U0_2 (hinv.mono hsub) hU2_O
    have hAinv_O (a b : Fin 7) : OnPatch O (fun y => (A_jet (jet 2 X y))⁻¹ a b) :=
      liftFn isOpen_U0_2 (contDiffOn_matrix_inv contDiffOn_A_jet a b) hU2_O
    let Ginv : Matrix (Fin 4) (Fin 4) (Fn p) :=
      Matrix.of fun a b => ⟨fun y => (G_jet (jet 2 X y.val))⁻¹ a b, restrict_smooth hO_open p (hGinv_O a b)⟩
    let Ainv : Matrix (Fin 7) (Fin 7) (Fn p) :=
      Matrix.of fun a b => ⟨fun y => (A_jet (jet 2 X y.val))⁻¹ a b, restrict_smooth hO_open p (hAinv_O a b)⟩
    -- Match `P.D i (P.X r)` and `P.D i (P.D j (P.X r))` with `d1Jet` and `d2Jet`
    have hD1 (i : Fin 4) (r : Fin 11) (y : O) :
        (P.D i (P.X r)).val y = d1Jet (jet 2 X y.val) i r := by
      rw [d1Jet_holonomic (hRegX y) i r]
      exact patch_wordD_of_onPatch hO_open p hX_O
        (fun z => (contDiffAt_pi.mp (hX_O z)) r) [i] y
    have hD2 (i j : Fin 4) (r : Fin 11) (y : O) :
        (P.D i (P.D j (P.X r))).val y = d2Jet (jet 2 X y.val) i j r := by
      rw [d2Jet_holonomic (hRegX y) i j r]
      exact patch_wordD_of_onPatch hO_open p hX_O
        (fun z => (contDiffAt_pi.mp (hX_O z)) r) [i, j] y
    -- Match `G_S`, `Γ_S`, `II_S`, `A_S`, `F_S_mat`, `B_S`, `C_S`, `M_S` pointwise on `O`
    have hGS_val (m j : Fin 4) (y : O) : (G_S P m j).val y = G_jet (jet 2 X y.val) m j := by
      change (smoothRing p).val (∑ r : Fin 11, (timeFirstSign 10 r • P.D m (P.X r)) * P.D j (P.X r)) y = _
      rw [map_sum, Finset.sum_apply]
      unfold G_jet; simp only [Matrix.of_apply]
      refine Finset.sum_congr rfl fun r _ => ?_
      change (timeFirstSign 10 r * (P.D m (P.X r)).val y) * (P.D j (P.X r)).val y = _
      rw [hD1 m r y, hD1 j r y]
    have hG_inv : Ginv * G_S P = 1 := by
      ext a b y
      rw [Matrix.mul_apply, Matrix.one_apply]
      change (smoothRing p).val (∑ m : Fin 4, Ginv a m * G_S P m b) y =
        (if a = b then (1 : Fn p) else 0).val y
      have hite : (if a = b then (1 : Fn p) else 0).val y = if a = b then (1 : ℝ) else 0 := by
        split_ifs <;> rfl
      rw [hite, map_sum, Finset.sum_apply]
      have hmul : (G_jet (jet 2 X y.val))⁻¹ * G_jet (jet 2 X y.val) = 1 :=
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hU2_O y).1)
      have hab := congrFun (congrFun hmul a) b
      simp only [Matrix.mul_apply, Matrix.one_apply] at hab
      rw [← hab]
      refine Finset.sum_congr rfl fun m _ => ?_
      change (G_jet (jet 2 X y.val))⁻¹ a m * (G_S P m b).val y = _
      rw [hGS_val]
    have hΓ_val (k i j : Fin 4) (y : O) :
        (Γ_S P Ginv k i j).val y = Γ_jet (jet 2 X y.val) k i j := by
      change (smoothRing p).val (∑ m : Fin 4, Ginv k m *
        ∑ r : Fin 11, (timeFirstSign 10 r • P.D i (P.D j (P.X r))) * P.D m (P.X r)) y = _
      rw [map_sum, Finset.sum_apply]
      unfold Γ_jet Γ_low_jet
      refine Finset.sum_congr rfl fun m _ => ?_
      change (G_jet (jet 2 X y.val))⁻¹ k m *
        (smoothRing p).val (∑ r : Fin 11, (timeFirstSign 10 r • P.D i (P.D j (P.X r))) * P.D m (P.X r)) y = _
      rw [map_sum, Finset.sum_apply]
      congr 1; refine Finset.sum_congr rfl fun r _ => ?_
      change (timeFirstSign 10 r * (P.D i (P.D j (P.X r))).val y) * (P.D m (P.X r)).val y = _
      rw [hD2 i j r y, hD1 m r y]
    have hII_val (a : Fin 7) (i j : Fin 4) (y : O) :
        (II_S P Ginv a i j).val y = II_jet (jet 2 X y.val) a i j := by
      change (P.D i (P.D j (P.X ⟨4 + a.val, by omega⟩))).val y -
        (smoothRing p).val (∑ k : Fin 4, Γ_S P Ginv k i j * P.D k (P.X ⟨4 + a.val, by omega⟩)) y = _
      rw [map_sum, Finset.sum_apply, hD2]
      unfold II_jet; congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      change (Γ_S P Ginv k i j).val y * (P.D k (P.X ⟨4 + a.val, by omega⟩)).val y = _
      rw [hΓ_val, hD1]
    have hAS_val (a s : Fin 7) (y : O) : (A_S P Ginv a s).val y = A_jet (jet 2 X y.val) a s := by
      change ((slotMultNat ⟨s.val, by omega⟩ : ℕ) : ℝ) * (II_S P Ginv a _ _).val y = _
      rw [hII_val]; rfl
    have hA_inv : Ainv * A_S P Ginv = 1 := by
      ext a b y
      rw [Matrix.mul_apply, Matrix.one_apply]
      change (smoothRing p).val (∑ m : Fin 7, Ainv a m * A_S P Ginv m b) y =
        (if a = b then (1 : Fn p) else 0).val y
      have hite : (if a = b then (1 : Fn p) else 0).val y = if a = b then (1 : ℝ) else 0 := by
        split_ifs <;> rfl
      rw [hite, map_sum, Finset.sum_apply]
      have hmul : (A_jet (jet 2 X y.val))⁻¹ * A_jet (jet 2 X y.val) = 1 :=
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hU2_O y).2)
      have hab := congrFun (congrFun hmul a) b
      simp only [Matrix.mul_apply, Matrix.one_apply] at hab
      rw [← hab]
      refine Finset.sum_congr rfl fun m _ => ?_
      change (A_jet (jet 2 X y.val))⁻¹ a m * (A_S P Ginv m b).val y = _
      rw [hAS_val]
    have hFS_val (a : Fin 7) (c : Fin 3) (y : O) :
        (F_S_mat P Ginv a c).val y = F_jet (jet 2 X y.val) a c := by
      change ((slotMultNat ⟨7 + c.val, by omega⟩ : ℕ) : ℝ) * (II_S P Ginv a _ _).val y = _
      rw [hII_val]; rfl
    have hBS_val (s : Fin 10) (c : Fin 3) (y : O) :
        (B_S P Ginv Ainv s c).val y = B_jet (jet 2 X y.val) s c := by
      unfold B_S B_jet
      split_ifs with h1 h2
      · change -((smoothRing p).val (∑ a : Fin 7, Ainv ⟨s.val, h1⟩ a * F_S_mat P Ginv a c) y) = _
        rw [map_sum, Finset.sum_apply]; congr 1
        refine Finset.sum_congr rfl fun a _ => ?_
        change (A_jet (jet 2 X y.val))⁻¹ ⟨s.val, h1⟩ a * (F_S_mat P Ginv a c).val y = _
        rw [hFS_val]
      · rfl
      · rfl
    have hBS_eq (s : Fin 10) (c : Fin 3) :
        B_S P Ginv Ainv s c = ⟨fun y => B_jet (jet 2 X y.val) s c,
          restrict_smooth hO_open p (liftFn isOpen_U0_2 (contDiffOn_B_jet s c) hU2_O)⟩ :=
      Subtype.ext (funext (hBS_val s c))
    have hCS_val (m : Fin 4) (c : Fin 3) (y : O) :
        (C_S P Ginv Ainv m c).val y = C_jet (jet 3 X y.val) m c := by
      change (smoothRing p).val (∑ i : Fin 4, P.D i (B_S P Ginv Ainv (symId i m) c)) y +
        (smoothRing p).val (∑ s : Fin 10, slotMult s * Γ_S P Ginv m (slotPair s).1 (slotPair s).2 *
          B_S P Ginv Ainv s c) y = _
      rw [map_sum, Finset.sum_apply, map_sum, Finset.sum_apply]
      unfold C_jet
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [hBS_eq (symId i m) c]
        rw [jetDeriv_eq_wordPD isOpen_U0_2 (contDiffOn_B_jet (symId i m) c) (hRegX y) (hU2_O y)
          (by simp : ([i] : List (Fin 4)).length ≤ 1)]
        exact patch_wordD_of_onPatch hO_open p hX_O
          (liftFn isOpen_U0_2 (contDiffOn_B_jet (symId i m) c) hU2_O) [i] y
      · refine Finset.sum_congr rfl fun s _ => ?_
        rw [symmTrim_jet (hRegX y)]
        change ((slotMultNat s : ℕ) : ℝ) * (Γ_S P Ginv m (slotPair s).1 (slotPair s).2).val y *
          (B_S P Ginv Ainv s c).val y = _
        rw [hΓ_val, hBS_val]; rfl
    have hCS_eq (m : Fin 4) (c : Fin 3) :
        C_S P Ginv Ainv m c = ⟨fun y => C_jet (jet 3 X y.val) m c,
          restrict_smooth hO_open p (liftFn isOpen_U0_3 (contDiffOn_C_jet m c) hU3_O)⟩ :=
      Subtype.ext (funext (hCS_val m c))
    have hMS_val (row : RowIdx) (col : ColIdx) (y : O) :
        (M_S P Ginv Ainv row col).val y = M_jet (jet 14 X y.val) row col := by
      unfold M_S M_jet
      simp only [Matrix.of_apply]
      change ((if ∀ k : Fin 4, col.1.val k ≤ row.1.val k then
          ((miChoose row.1.val col.1.val : ℕ) : Fn p) *
            P.wordD (miWord (row.1.val - col.1.val)) (C_S P Ginv Ainv row.2 col.2) else 0).val y) +
        (smoothRing p).val (∑ i : Fin 4,
          if 1 ≤ col.1.val i ∧ ∀ k : Fin 4, (col.1.val - unitMI i) k ≤ row.1.val k then
            ((miChoose row.1.val (col.1.val - unitMI i) : ℕ) : Fn p) *
              P.wordD (miWord (row.1.val - (col.1.val - unitMI i))) (B_S P Ginv Ainv (symId i row.2) col.2)
          else 0) y = _
      rw [map_sum, Finset.sum_apply]
      congr 1
      · split_ifs with hle
        · change ((miChoose row.1.val col.1.val : ℕ) : ℝ) *
            (P.wordD (miWord (row.1.val - col.1.val)) (C_S P Ginv Ainv row.2 col.2)).val y = _
          rw [hCS_eq row.2 col.2, patch_wordD_of_onPatch hO_open p hX_O
            (liftFn isOpen_U0_3 (contDiffOn_C_jet row.2 col.2) hU3_O)]
          have hlen : (miWord (row.1.val - col.1.val)).length ≤ 11 := by
            rw [miWord_length]
            have h1 : ∑ k : Fin 4, (row.1.val - col.1.val) k ≤ ∑ k : Fin 4, row.1.val k :=
              Finset.sum_le_sum fun k _ => Nat.sub_le _ _
            exact le_trans h1 row.1.property
          rw [C_der, jetDeriv_eq_wordPD isOpen_U0_3 (contDiffOn_C_jet row.2 col.2) (hRegX y) (hU3_O y) hlen]
        · rfl
      · refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs with hle
        · change ((miChoose row.1.val (col.1.val - unitMI i) : ℕ) : ℝ) *
            (P.wordD (miWord (row.1.val - (col.1.val - unitMI i)))
              (B_S P Ginv Ainv (symId i row.2) col.2)).val y = _
          rw [hBS_eq (symId i row.2) col.2, patch_wordD_of_onPatch hO_open p hX_O
            (liftFn isOpen_U0_2 (contDiffOn_B_jet (symId i row.2) col.2) hU2_O)]
          have hlen : (miWord (row.1.val - (col.1.val - unitMI i))).length ≤ 12 := by
            rw [miWord_length]
            have h1 : ∑ k : Fin 4, (row.1.val - (col.1.val - unitMI i)) k ≤ ∑ k : Fin 4, row.1.val k :=
              Finset.sum_le_sum fun k _ => Nat.sub_le _ _
            exact le_trans h1 (le_trans row.1.property (by omega))
          rw [B_der, jetDeriv_eq_wordPD isOpen_U0_2 (contDiffOn_B_jet (symId i row.2) col.2)
            (hRegX y) (hU2_O y) hlen]
        · rfl
    -- Match `T_coef`, `N_coef`, `Ncomb_coef`, `R_coef1`, `R_coef0` pointwise on `O`
    have hTcoef_val (k : Fin 4) (r : Fin 11) (y : O) :
        (T_coef P Ginv k r).val y = T_coef_jet (jet 2 X y.val) k r := by
      change (smoothRing p).val (∑ m : Fin 4, Ginv k m * (timeFirstSign 10 r • P.D m (P.X r))) y = _
      rw [map_sum, Finset.sum_apply]
      unfold T_coef_jet
      refine Finset.sum_congr rfl fun m _ => ?_
      change (G_jet (jet 2 X y.val))⁻¹ k m * (timeFirstSign 10 r * (P.D m (P.X r)).val y) = _
      rw [hD1]
    have hNcoef_val (a : Fin 7) (r : Fin 11) (y : O) :
        (N_coef P Ginv a r).val y = N_coef_jet (jet 2 X y.val) a r := by
      change (if r.val = 4 + a.val then (1 : Fn p) else 0).val y -
        (smoothRing p).val (∑ k : Fin 4, P.D k (P.X ⟨4 + a.val, by omega⟩) * T_coef P Ginv k r) y = _
      rw [map_sum, Finset.sum_apply]
      unfold N_coef_jet
      congr 1
      · split_ifs <;> rfl
      · refine Finset.sum_congr rfl fun k _ => ?_
        change (P.D k (P.X ⟨4 + a.val, by omega⟩)).val y * (T_coef P Ginv k r).val y = _
        rw [hD1, hTcoef_val]
    have hNcomb_val (s : Fin 10) (r : Fin 11) (y : O) :
        (Ncomb_coef P Ginv Ainv s r).val y = Ncomb_coef_jet (jet 2 X y.val) s r := by
      unfold Ncomb_coef Ncomb_coef_jet
      split_ifs with hlt
      · change (smoothRing p).val (∑ a : Fin 7, Ainv ⟨s.val, hlt⟩ a * N_coef P Ginv a r) y = _
        rw [map_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun a _ => ?_
        change (A_jet (jet 2 X y.val))⁻¹ ⟨s.val, hlt⟩ a * (N_coef P Ginv a r).val y = _
        rw [hNcoef_val]
      · rfl
    have hNcomb_eq (s : Fin 10) (r : Fin 11) :
        Ncomb_coef P Ginv Ainv s r = ⟨fun y => Ncomb_coef_jet (jet 2 X y.val) s r,
          restrict_smooth hO_open p (liftFn isOpen_U0_2 (contDiffOn_Ncomb_coef_jet s r) hU2_O)⟩ :=
      Subtype.ext (funext (hNcomb_val s r))
    have hR1_val (m k : Fin 4) (r : Fin 11) (y : O) :
        (R_coef1 P Ginv Ainv m k r).val y = R_coef1_jet (jet 2 X y.val) m k r := by
      change -((Ncomb_coef P Ginv Ainv (symId k m) r).val y) = -Ncomb_coef_jet (jet 2 X y.val) (symId k m) r
      rw [hNcomb_val]
    have hR1_eq (m k : Fin 4) (r : Fin 11) :
        R_coef1 P Ginv Ainv m k r = ⟨fun y => R_coef1_jet (symmTrim 2 12 (jet 14 X y.val)) m k r,
          restrict_smooth hO_open p (liftFn hU_open
            ((contDiffOn_R_coef1_jet m k r).comp (contDiff_symmTrim 2 12).contDiffOn fun w hw => by
              have h14 : w ∈ U0_14 := hU_sub14 hw
              rwa [U0_14_eq_preimage_U0_2] at h14) hU_O)⟩ := by
      apply Subtype.ext; funext y
      change (R_coef1 P Ginv Ainv m k r).val y = R_coef1_jet (symmTrim 2 12 (jet 14 X y.val)) m k r
      rw [symmTrim_jet (hRegX y)]; exact hR1_val m k r y
    have hR0_val (m : Fin 4) (r : Fin 11) (y : O) :
        (R_coef0 P Ginv Ainv m r).val y = R_coef0_jet (jet 14 X y.val) m r := by
      change (T_coef P Ginv m r).val y -
        (smoothRing p).val (∑ k : Fin 4, P.D k (Ncomb_coef P Ginv Ainv (symId k m) r)) y -
        (smoothRing p).val (∑ s : Fin 10, slotMult s * Γ_S P Ginv m (slotPair s).1 (slotPair s).2 *
          Ncomb_coef P Ginv Ainv s r) y = _
      rw [map_sum, Finset.sum_apply, map_sum, Finset.sum_apply]
      unfold R_coef0_jet
      rw [symmTrim_jet (hRegX y), hTcoef_val]
      congr 1
      · congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hNcomb_eq (symId k m) r]
        rw [jetDeriv_eq_wordPD isOpen_U0_2 (contDiffOn_Ncomb_coef_jet (symId k m) r)
          (hRegX y) (hU2_O y) (by simp : ([k] : List (Fin 4)).length ≤ 12)]
        exact patch_wordD_of_onPatch hO_open p hX_O
          (liftFn isOpen_U0_2 (contDiffOn_Ncomb_coef_jet (symId k m) r) hU2_O) [k] y
      · refine Finset.sum_congr rfl fun s _ => ?_
        change ((slotMultNat s : ℕ) : ℝ) * (Γ_S P Ginv m (slotPair s).1 (slotPair s).2).val y *
          (Ncomb_coef P Ginv Ainv s r).val y = _
        rw [hΓ_val, hNcomb_val]; rfl
    -- Construct `u_fn` and apply `metric_solveS`
    let u_fn (c : Fin 3) (i : Fin N) : Fn p :=
      ⟨fun y => u c i (jet 14 X y.val),
        smooth_comp_jet hO_open p hX_O hU_open (u c i) (hu_smooth c i) hU_O⟩
    have hu_spec (c : Fin 3) (col : ColIdx) :
        (∑ i : Fin N, u_fn c i * M_S P Ginv Ainv (I i) col) =
          if col = (zeroLeMI 12, c) then 1 else 0 := by
      apply Subtype.ext; funext y
      rw [fn_sum_val]
      have hspec := hu_spec_jet (hU_O y) c col
      have hite : (if col = (zeroLeMI 12, c) then (1 : Fn p) else 0).val y =
          if col = (zeroLeMI 12, c) then (1 : ℝ) else 0 := by split_ifs <;> rfl
      rw [hite, ← hspec]
      refine Finset.sum_congr rfl fun i _ => ?_
      change u c i (jet 14 X y.val) * (M_S P Ginv Ainv (I i) col).val y = _
      rw [hMS_val]
    let h_fn : SymSlot 4 → Fn p := inputs hO_open p hh_O
    -- Identify `solveS P Ginv Ainv I u_fn h_fn` pointwise on `O` with `Y y = coeff (jet 26 X y) (jet 26 h y)`
    let Y : R 4 → R 11 := fun y =>
      (ContinuousLinearMap.pi fun r => solveCoordCLM I u r (jet 26 X y)) (jet 26 h y)
    have hY_O : OnPatch O Y := fun y => by
      have hrc := contDiffOn_solveCLM hU_open hU_sub14 I hu_smooth
      exact ((hrc.contDiffAt (hV_open.mem_nhds (hV_O y))).comp y.val (jet_smooth (hX_O y) 26)).clm_apply
        (jet_smooth (hh_O y) 26)
    have hminus_eval {f : Tower 4 14 (R 11) → ℝ} (hf : ContDiffOn ℝ ∞ f U)
        (l : List (Fin 4)) (hl : l.length ≤ 12) (t : SymSlot 4) (y : O) :
        (P.minus l (⟨fun z => f (jet 14 X z.val), restrict_smooth hO_open p (liftFn hU_open hf hU_O)⟩ *
          h_fn t)).val y = minusProdCLM l f t (jet 26 X y.val) (jet 26 h y.val) := by
      let f_fn : Fn p := ⟨fun z => f (jet 14 X z.val), restrict_smooth hO_open p (liftFn hU_open hf hU_O)⟩
      change (P.minus l (f_fn * h_fn t)).val y = _
      rw [minus_eq_pow_smul_wordD, wordD_mul]
      change (-1 : ℝ) ^ l.length * ((splitWord l).map fun q =>
        (P.wordD q.1 f_fn * P.wordD q.2 (h_fn t))).sum.val y = _
      unfold minusProdCLM
      rw [clm_smul_apply]
      congr 1
      have hlist_val : ∀ (L : List (List (Fin 4) × List (Fin 4))),
          (∀ q ∈ L, q.1.length ≤ 12 ∧ q.2.length ≤ 26) →
          ((L.map fun q => P.wordD q.1 f_fn * P.wordD q.2 (h_fn t)).sum).val y =
          ((L.map fun q => jetDeriv 14 12 f q.1 (jet 26 X y.val) • tensorData 26 t q.2).sum)
            (jet 26 h y.val) := by
        intro L hL
        induction L with
        | nil => simp
        | cons q L ih =>
          simp only [List.map_cons, List.sum_cons, clm_add_apply, clm_smul_apply]
          have hq := hL q List.mem_cons_self
          have h1 : (P.wordD q.1 f_fn).val y = jetDeriv 14 12 f q.1 (jet 26 X y.val) := by
            rw [patch_wordD_of_onPatch hO_open p hX_O (liftFn hU_open hf hU_O) q.1 y,
              jetDeriv_eq_wordPD hU_open hf (hRegX y) (hU_O y) hq.1]
          have h2 : (P.wordD q.2 (h_fn t)).val y = tensorData 26 t q.2 (jet 26 h y.val) := by
            rw [patch_wordD_val]
            exact (tensor_reads hO_open p y hh_O 26 t q.2 hq.2).symm
          change (P.wordD q.1 f_fn).val y * (P.wordD q.2 (h_fn t)).val y +
              ((L.map fun q' => P.wordD q'.1 f_fn * P.wordD q'.2 (h_fn t)).sum).val y = _
          rw [h1, h2, ih fun q' hq' => hL q' (List.mem_cons_of_mem q hq')]
      exact hlist_val (splitWord l) fun q hq => by
        have ⟨h1, h2⟩ := splitWord_length_le l hq
        exact ⟨le_trans h1 hl, by omega⟩
    have hY_eq_solveS : fields hO_open p hY_O = solveS P Ginv Ainv I u_fn h_fn := by
      funext r; apply Subtype.ext; funext y
      change solveCoordCLM I u r (jet 26 X y.val) (jet 26 h y.val) =
        (solveS P Ginv Ainv I u_fn h_fn r).val y
      unfold solveCoordCLM solveMainCLM solveTailCLM solveS
      rw [symmTrim_jet (hRegX y), symmTrim_jet (hRegX y)]
      simp only [clm_sub_apply, clm_sum_apply, clm_smul_apply]
      rw [fn_sub_val, fn_sum_val, fn_sum_val]
      congr 1
      · refine Finset.sum_congr rfl fun c _ => ?_
        rw [fn_sum_val]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hlen_l : (miWord (I i).1.val).length ≤ 11 := by
          rw [miWord_length]; exact (I i).1.property
        have hprod_fn (s : Fin 10) :
            u_fn c i * (B_S P Ginv Ainv s c * (diagScale s • h_fn (slotSym s))) =
              ⟨fun z => prodCoef u c i s (jet 14 X z.val),
                restrict_smooth hO_open p (liftFn hU_open
                  (contDiffOn_prodCoef hU_sub14 hu_smooth c i s) hU_O)⟩ * h_fn (slotSym s) := by
          apply Subtype.ext; funext z
          change u c i (jet 14 X z.val) *
              ((B_S P Ginv Ainv s c).val z * (diagScale s * (h_fn (slotSym s)).val z)) =
            diagScale s * (u c i (jet 14 X z.val) *
              B_jet (symmTrim 2 12 (jet 14 X z.val)) s c) * (h_fn (slotSym s)).val z
          rw [hBS_val, symmTrim_jet (hRegX z)]; ring
        have hwRow_split :
            P.minus (miWord (I i).1.val)
              (u_fn c i * ∑ s : Fin 10, B_S P Ginv Ainv s c * (diagScale s • h_fn (slotSym s))) =
            ∑ s : Fin 10, P.minus (miWord (I i).1.val)
              (⟨fun z => prodCoef u c i s (jet 14 X z.val),
                restrict_smooth hO_open p (liftFn hU_open
                  (contDiffOn_prodCoef hU_sub14 hu_smooth c i s) hU_O)⟩ * h_fn (slotSym s)) := by
          rw [Finset.mul_sum, map_sum]
          exact Finset.sum_congr rfl fun s _ => congrArg _ (hprod_fn s)
        have hwRow_val :
            (P.minus (miWord (I i).1.val)
              (u_fn c i * ∑ s : Fin 10, B_S P Ginv Ainv s c * (diagScale s • h_fn (slotSym s)))).val y =
            ∑ s : Fin 10, minusProdCLM (miWord (I i).1.val) (prodCoef u c i s) (slotSym s)
              (jet 26 X y.val) (jet 26 h y.val) := by
          rw [hwRow_split, fn_sum_val]
          refine Finset.sum_congr rfl fun s _ =>
            hminus_eval (contDiffOn_prodCoef hU_sub14 hu_smooth c i s)
              (miWord (I i).1.val) (by omega) (slotSym s) y
        have hDk_wRow_val (k : Fin 4) :
            (P.D k (P.minus (miWord (I i).1.val)
              (u_fn c i * ∑ s : Fin 10, B_S P Ginv Ainv s c * (diagScale s • h_fn (slotSym s))))).val y =
            -∑ s : Fin 10, minusProdCLM (k :: miWord (I i).1.val) (prodCoef u c i s) (slotSym s)
              (jet 26 X y.val) (jet 26 h y.val) := by
          rw [hwRow_split, map_sum, fn_sum_val, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun s _ => ?_
          have hneg (g : Fn p) : P.D k (P.minus (miWord (I i).1.val) g) = -P.minus (k :: miWord (I i).1.val) g := by
            rw [SRealization.minus_cons, neg_neg]
          rw [hneg, fn_neg_val]
          rw [hminus_eval (contDiffOn_prodCoef hU_sub14 hu_smooth c i s)
            (k :: miWord (I i).1.val) (by simp; omega) (slotSym s) y]
        have hdR1_val (k : Fin 4) :
            (P.D k (R_coef1 P Ginv Ainv (I i).2 k r)).val y =
              jetDeriv 14 12 (fun w => R_coef1_jet (symmTrim 2 12 w) (I i).2 k r) [k] (jet 26 X y.val) := by
          rw [hR1_eq (I i).2 k r]
          have hR1_U : ContDiffOn ℝ ∞ (fun w => R_coef1_jet (symmTrim 2 12 w) (I i).2 k r) U :=
            (contDiffOn_R_coef1_jet (I i).2 k r).comp (contDiff_symmTrim 2 12).contDiffOn fun w hw => by
              have h14 : w ∈ U0_14 := hU_sub14 hw; rwa [U0_14_eq_preimage_U0_2] at h14
          change (P.wordD [k] ⟨fun z => R_coef1_jet (symmTrim 2 12 (jet 14 X z.val)) (I i).2 k r,
            restrict_smooth hO_open p (liftFn hU_open hR1_U hU_O)⟩).val y = _
          rw [patch_wordD_of_onPatch hO_open p hX_O (liftFn hU_open hR1_U hU_O) [k] y,
            jetDeriv_eq_wordPD hU_open hR1_U (hRegX y) (hU_O y) (by simp : ([k] : List (Fin 4)).length ≤ 12)]
        rw [fn_add_val, fn_neg_val, fn_mul_val, fn_sum_val, hR0_val, hwRow_val]
        have hsum_k :
            (∑ k : Fin 4, (P.D k (R_coef1 P Ginv Ainv (I i).2 k r *
              P.minus (miWord (I i).1.val)
                (u_fn c i * ∑ s : Fin 10, B_S P Ginv Ainv s c * (diagScale s • h_fn (slotSym s))))).val y) =
            (∑ k : Fin 4, jetDeriv 14 12 (fun w => R_coef1_jet (symmTrim 2 12 w) (I i).2 k r) [k]
                (jet 26 X y.val)) *
              (∑ s : Fin 10, minusProdCLM (miWord (I i).1.val) (prodCoef u c i s) (slotSym s)
                (jet 26 X y.val) (jet 26 h y.val)) -
            ∑ k : Fin 4, R_coef1_jet (jet 2 X y.val) (I i).2 k r *
              (∑ s : Fin 10, minusProdCLM (k :: miWord (I i).1.val) (prodCoef u c i s) (slotSym s)
                (jet 26 X y.val) (jet 26 h y.val)) := by
          have hk (k : Fin 4) :
              (P.D k (R_coef1 P Ginv Ainv (I i).2 k r *
                P.minus (miWord (I i).1.val)
                  (u_fn c i * ∑ s : Fin 10, B_S P Ginv Ainv s c * (diagScale s • h_fn (slotSym s))))).val y =
              jetDeriv 14 12 (fun w => R_coef1_jet (symmTrim 2 12 w) (I i).2 k r) [k] (jet 26 X y.val) *
                (∑ s : Fin 10, minusProdCLM (miWord (I i).1.val) (prodCoef u c i s) (slotSym s)
                  (jet 26 X y.val) (jet 26 h y.val)) -
              R_coef1_jet (jet 2 X y.val) (I i).2 k r *
                (∑ s : Fin 10, minusProdCLM (k :: miWord (I i).1.val) (prodCoef u c i s) (slotSym s)
                  (jet 26 X y.val) (jet 26 h y.val)) := by
            rw [Derivation.leibniz]
            change (R_coef1 P Ginv Ainv (I i).2 k r).val y * (P.D k _).val y +
              (P.minus (miWord (I i).1.val) _).val y * (P.D k (R_coef1 P Ginv Ainv (I i).2 k r)).val y = _
            rw [hR1_val, hDk_wRow_val, hwRow_val, hdR1_val]; ring
          simp_rw [hk, Finset.sum_sub_distrib, ← Finset.sum_mul]
        rw [hsum_k]
        simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
        simp_rw [← Finset.mul_sum]
        ring
      · refine Finset.sum_congr rfl fun s _ => ?_
        have h0 := tensor_reads hO_open p y hh_O 26 (slotSym s) [] (by simp)
        change Ncomb_coef_jet (jet 2 X y.val) s r * diagScale s * tensorData 26 (slotSym s) [] (jet 26 h y.val) =
          (Ncomb_coef P Ginv Ainv s r).val y * (diagScale s * (h_fn (slotSym s)).val y)
        rw [hNcomb_val, h0]
        change Ncomb_coef_jet (jet 2 X y.val) s r * diagScale s * (h_fn (slotSym s)).val y =
          Ncomb_coef_jet (jet 2 X y.val) s r * (diagScale s * (h_fn (slotSym s)).val y)
        ring
    -- Conclude `variation X Y x i j = h x i j` from `metric_solveS`!
    funext i j
    have hmet := congrArg (fun f : Fn p => f.val p)
      (metric_solveS P hG_inv hA_inv I u_fn hu_spec h_fn (Sym2.mk i j))
    rw [← hY_eq_solveS, patch_metric_eq_variation hO_open p hX_O hY_O p i j] at hmet
    rw [hmet]
    change slot (Sym2.mk i j) (h x) = h x i j
    unfold slot
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
    rcases Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out (Sym2.mk i j)) with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [ha, hb]
    · rw [ha, hb, hs_O p j i]

/-- Smooth Euclidean `Machine 4 11 26` covering `jet 26 mapStep7 0`. -/
theorem mapStep7_machine : ∃ S : Machine 4 11 26, jet 26 mapStep7 0 ∈ S.domain := by
  obtain ⟨I8, J8, I, J, hmem⟩ := exists_U_good_mapStep7_zero
  refine ⟨goodMachine
    (isOpen_U_good 3 ![3, 0, 0, 0] I8 J8 I J)
    (fun _ hw => hw.1.1)
    I (fun c i z => rowCoefGood I J c z i)
    (fun c i => contDiffOn_rowCoefGood 3 ![3, 0, 0, 0] I8 J8 I J c i)
    (fun hz c col => rowCoefGood_spec hz c col), ?_⟩
  change symmTrim 14 12 (jet 26 mapStep7 0) ∈ U_good 3 ![3, 0, 0, 0] I8 J8 I J
  rwa [symmTrim_jet (Reg.of_global contDiff_mapStep7)]

end SmoothMachine

/-! ### 3. Permutation Conjugation (`mapStep7` → `spacetimeMap`) and Main Theorems -/

section PermutationConjugation

/-- Coordinate permutation underlying `toTimeFirst` on `Fin (p + 1)`. -/
def timeFirstPerm (p : ℕ) : Equiv.Perm (Fin (p + 1)) where
  toFun := fun r => if h : r.val = 0 then ⟨p, Nat.lt_succ_self p⟩ else ⟨r.val - 1, by omega⟩
  invFun := fun r => if h : r.val < p then ⟨r.val + 1, by omega⟩ else 0
  left_inv := fun r => by
    by_cases hr : r.val = 0
    · simp only [hr, ↓reduceDIte, lt_self_iff_false]; exact Fin.ext hr.symm
    · have hlt : r.val - 1 < p := by omega
      simp only [hr, ↓reduceDIte, hlt]; exact Fin.ext (by dsimp; omega)
  right_inv := fun r => by
    by_cases hr : r.val < p
    · have hne : r.val + 1 ≠ 0 := Nat.succ_ne_zero _
      simp only [hr, ↓reduceDIte, hne, Nat.add_sub_cancel]
    · simp only [hr, ↓reduceDIte, Fin.val_zero]; exact Fin.ext (by dsimp; omega)

lemma toTimeFirst_eq_perm {p : ℕ} (v : R (p + 1)) (r : Fin (p + 1)) :
    toTimeFirst v r = v (timeFirstPerm p r) := by
  unfold toTimeFirst timeFirstPerm; dsimp; split_ifs <;> rfl

lemma toTimeLast_eq_perm {p : ℕ} (v : R (p + 1)) (r : Fin (p + 1)) :
    toTimeLast v r = v ((timeFirstPerm p).symm r) := by
  unfold toTimeLast timeFirstPerm; dsimp; split_ifs <;> rfl

lemma toTimeFirst_toTimeLast_eq {p : ℕ} (v : R (p + 1)) :
    toTimeFirst (toTimeLast v) = v := by
  funext r
  rw [toTimeFirst_eq_perm, toTimeLast_eq_perm, Equiv.symm_apply_apply]

lemma toTimeFirstCLM_basisVector {p : ℕ} (i : Fin (p + 1)) :
    toTimeFirstCLM p (basisVector i) = basisVector ((timeFirstPerm p).symm i) := by
  funext r
  change toTimeFirst (basisVector i) r = basisVector ((timeFirstPerm p).symm i) r
  rw [toTimeFirst_eq_perm]
  unfold basisVector
  by_cases h : timeFirstPerm p r = i
  · have h' : r = (timeFirstPerm p).symm i := by rw [← h, Equiv.symm_apply_apply]
    simp [h']
  · have h' : r ≠ (timeFirstPerm p).symm i := fun e => h (by rw [e, Equiv.apply_symm_apply])
    simp [h, h']

lemma toTimeLast_inner {p : ℕ} (u v : R (p + 1)) :
    (∑ r : Fin (p + 1), toTimeLast u r * toTimeLast v r) = ∑ r : Fin (p + 1), u r * v r :=
  Fintype.sum_equiv (timeFirstPerm p).symm _ _ fun r => by
    rw [toTimeLast_eq_perm, toTimeLast_eq_perm]

/-- Local `iteratedFDeriv` pre-composition formula for a continuous linear map `L`. -/
lemma iteratedFDeriv_comp_clm_right {E F G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : E →L[ℝ] F) {f : F → G} {x : E} (hf : ∀ᶠ y in 𝓝 (L x), ContDiffAt ℝ ∞ f y) (m : ℕ) :
    iteratedFDeriv ℝ m (f ∘ L) x =
      (iteratedFDeriv ℝ m f (L x)).compContinuousLinearMap (fun _ => L) := by
  induction m generalizing x with
  | zero =>
    ext v; simp [iteratedFDeriv_zero_apply]
  | succ m ih =>
    have hloc : iteratedFDeriv ℝ m (f ∘ L) =ᶠ[𝓝 x]
        fun y => (iteratedFDeriv ℝ m f (L y)).compContinuousLinearMap (fun _ => L) := by
      filter_upwards [L.continuous.continuousAt.eventually (eventually_eventually_nhds.mpr hf)] with y hy
      exact ih hy
    let Ccomp : ContinuousMultilinearMap ℝ (fun _ : Fin m => F) G →L[ℝ]
        ContinuousMultilinearMap ℝ (fun _ : Fin m => E) G :=
      ContinuousMultilinearMap.compContinuousLinearMapL (fun _ => L)
    ext v
    rw [iteratedFDeriv_succ_apply_left, hloc.fderiv_eq]
    have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ m f) (L x) :=
      ((hf.self_of_nhds).iteratedFDeriv_right (m := 1) (by simp)).differentiableAt (by simp)
    have hfd : fderiv ℝ (Ccomp ∘ iteratedFDeriv ℝ m f ∘ L) x =
        Ccomp.comp ((fderiv ℝ (iteratedFDeriv ℝ m f) (L x)).comp L) :=
      (Ccomp.hasFDerivAt.comp x (hdiff.hasFDerivAt.comp x L.hasFDerivAt)).fderiv
    change (fderiv ℝ (Ccomp ∘ iteratedFDeriv ℝ m f ∘ L) x) (v 0) (Fin.tail v) = _
    rw [hfd]
    simp only [ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.compContinuousLinearMap_apply,
      Ccomp, ContinuousMultilinearMap.compContinuousLinearMapL_apply]
    rw [iteratedFDeriv_succ_apply_left]
    rfl

/-- Pullback of `Tower 4 k (R 11)` under `X' ↦ toTimeFirst ∘ X' ∘ toTimeLast`. -/
def conjJetX (k : ℕ) : Tower 4 k (R 11) →L[ℝ] Tower 4 k (R 11) :=
  ContinuousLinearMap.pi fun j =>
    (ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin j.val => R 4) (R 11) (R 11)
        (toTimeFirstCLM 10)).comp
      ((ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin j.val => toTimeLastCLM 3)).comp
        (ContinuousLinearMap.proj j))

/-- Pullback of `Mat 4` under the `timeFirstPerm 3` coordinate permutation. -/
def matPermCLM : Mat 4 →L[ℝ] Mat 4 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M a b => M (timeFirstPerm 3 a) (timeFirstPerm 3 b)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- Pullback of `Tower 4 k (Mat 4)` under `h ↦ matPermCLM ∘ h ∘ toTimeLast`. -/
def conjJetH (k : ℕ) : Tower 4 k (Mat 4) →L[ℝ] Tower 4 k (Mat 4) :=
  ContinuousLinearMap.pi fun j =>
    (ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin j.val => R 4) (Mat 4) (Mat 4)
        matPermCLM).comp
      ((ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin j.val => toTimeLastCLM 3)).comp
        (ContinuousLinearMap.proj j))

lemma conjJetX_jet {k : ℕ} {X' : R 4 → R 11} {x : R 4} (hX' : Reg X' x) :
    conjJetX k (jet k X' x) = jet k (fun y => toTimeFirst (X' (toTimeLast y))) (toTimeFirst x) := by
  funext j
  have hcomp_reg : ∀ᶠ z in 𝓝 (toTimeLast (toTimeFirst x)), ContDiffAt ℝ ∞ X' z := by
    rwa [toTimeLast_toTimeFirst_eq]
  have h1 : iteratedFDeriv ℝ j.val ((toTimeFirstCLM 10) ∘ (X' ∘ (toTimeLastCLM 3))) (toTimeFirst x) =
      (toTimeFirstCLM 10).compContinuousMultilinearMap
        (iteratedFDeriv ℝ j.val (X' ∘ (toTimeLastCLM 3)) (toTimeFirst x)) :=
    (toTimeFirstCLM 10).iteratedFDeriv_comp_left
      (hcomp_reg.self_of_nhds.comp (toTimeFirst x) (toTimeLastCLM 3).contDiff.contDiffAt) (by simp)
  have h2 := iteratedFDeriv_comp_clm_right (toTimeLastCLM 3) hcomp_reg j.val
  change ((toTimeFirstCLM 10).compContinuousMultilinearMap
    ((iteratedFDeriv ℝ j.val X' x).compContinuousLinearMap (fun _ => toTimeLastCLM 3))) = _
  change _ = iteratedFDeriv ℝ j.val ((toTimeFirstCLM 10) ∘ (X' ∘ (toTimeLastCLM 3))) (toTimeFirst x)
  rw [h1, h2]
  change (toTimeFirstCLM 10).compContinuousMultilinearMap
      ((iteratedFDeriv ℝ j.val X' x).compContinuousLinearMap (fun _ => toTimeLastCLM 3)) =
    (toTimeFirstCLM 10).compContinuousMultilinearMap
      ((iteratedFDeriv ℝ j.val X' (toTimeLast (toTimeFirst x))).compContinuousLinearMap (fun _ => toTimeLastCLM 3))
  rw [toTimeLast_toTimeFirst_eq]

lemma conjJetH_jet {k : ℕ} {h : R 4 → Mat 4} {x : R 4} (hh : Reg h x) :
    conjJetH k (jet k h x) = jet k (fun y => matPermCLM (h (toTimeLast y))) (toTimeFirst x) := by
  funext j
  have hcomp_reg : ∀ᶠ z in 𝓝 (toTimeLast (toTimeFirst x)), ContDiffAt ℝ ∞ h z := by
    rwa [toTimeLast_toTimeFirst_eq]
  have h1 : iteratedFDeriv ℝ j.val (matPermCLM ∘ (h ∘ (toTimeLastCLM 3))) (toTimeFirst x) =
      matPermCLM.compContinuousMultilinearMap
        (iteratedFDeriv ℝ j.val (h ∘ (toTimeLastCLM 3)) (toTimeFirst x)) :=
    matPermCLM.iteratedFDeriv_comp_left
      (hcomp_reg.self_of_nhds.comp (toTimeFirst x) (toTimeLastCLM 3).contDiff.contDiffAt) (by simp)
  have h2 := iteratedFDeriv_comp_clm_right (toTimeLastCLM 3) hcomp_reg j.val
  change (matPermCLM.compContinuousMultilinearMap
    ((iteratedFDeriv ℝ j.val h x).compContinuousLinearMap (fun _ => toTimeLastCLM 3))) = _
  change _ = iteratedFDeriv ℝ j.val (matPermCLM ∘ (h ∘ (toTimeLastCLM 3))) (toTimeFirst x)
  rw [h1, h2]
  change matPermCLM.compContinuousMultilinearMap
      ((iteratedFDeriv ℝ j.val h x).compContinuousLinearMap (fun _ => toTimeLastCLM 3)) =
    matPermCLM.compContinuousMultilinearMap
      ((iteratedFDeriv ℝ j.val h (toTimeLast (toTimeFirst x))).compContinuousLinearMap (fun _ => toTimeLastCLM 3))
  rw [toTimeLast_toTimeFirst_eq]

/-- Conjugate any Euclidean `Machine 4 11 k` from time-first `(t, x₁, x₂, x₃)` to time-last
`(x₁, x₂, x₃, t)` coordinates. -/
def conjugateMachine {k : ℕ} (S : Machine 4 11 k) : Machine 4 11 k where
  domain := conjJetX k ⁻¹' S.domain
  coeff := fun z => (toTimeLastCLM 10).comp ((S.coeff (conjJetX k z)).comp (conjJetH k))
  isOpen := S.isOpen.preimage (conjJetX k).continuous
  regular := by
    let post : Lin (Coef 4 11 k) (Coef 4 11 k) :=
      ContinuousLinearMap.compL ℝ (Tower 4 k (Mat 4)) (R 11) (R 11) (toTimeLastCLM 10)
    let pre : Lin (Coef 4 11 k) (Coef 4 11 k) :=
      (ContinuousLinearMap.compL ℝ (Tower 4 k (Mat 4)) (Tower 4 k (Mat 4)) (R 11)).flip (conjJetH k)
    have hcomp : ContDiffOn ℝ ∞ (fun z => S.coeff (conjJetX k z)) (conjJetX k ⁻¹' S.domain) :=
      S.regular.comp (conjJetX k).contDiff.contDiffOn fun _ hz => hz
    exact post.contDiff.comp_contDiffOn (pre.contDiff.comp_contDiffOn hcomp)
  solves := by
    intro X' h x hX' hd hh hs
    let X : R 4 → R 11 := fun y => toTimeFirst (X' (toTimeLast y))
    let hTilde : R 4 → Mat 4 := fun y => matPermCLM (h (toTimeLast y))
    have hX_reg : Reg X (toTimeFirst x) := by
      have hpre : ∀ᶠ y in 𝓝 (toTimeFirst x), ContDiffAt ℝ ∞ X' (toTimeLast y) := by
        have hcont : ContinuousAt (toTimeLastCLM 3) (toTimeFirst x) := (toTimeLastCLM 3).continuous.continuousAt
        have h1 : ∀ᶠ z in 𝓝 (toTimeLast (toTimeFirst x)), ContDiffAt ℝ ∞ X' z := by
          rwa [toTimeLast_toTimeFirst_eq]
        exact hcont.eventually h1
      filter_upwards [hpre] with y hy
      exact (toTimeFirstCLM 10).contDiff.contDiffAt.comp y
        (hy.comp y (toTimeLastCLM 3).contDiff.contDiffAt)
    have hh_reg : Reg hTilde (toTimeFirst x) := by
      have hpre : ∀ᶠ y in 𝓝 (toTimeFirst x), ContDiffAt ℝ ∞ h (toTimeLast y) := by
        have hcont : ContinuousAt (toTimeLastCLM 3) (toTimeFirst x) := (toTimeLastCLM 3).continuous.continuousAt
        have h1 : ∀ᶠ z in 𝓝 (toTimeLast (toTimeFirst x)), ContDiffAt ℝ ∞ h z := by
          rwa [toTimeLast_toTimeFirst_eq]
        exact hcont.eventually h1
      filter_upwards [hpre] with y hy
      exact matPermCLM.contDiff.contDiffAt.comp y
        (hy.comp y (toTimeLastCLM 3).contDiff.contDiffAt)
    have hhs : ∀ᶠ y in 𝓝 (toTimeFirst x), ∀ a b, hTilde y a b = hTilde y b a := by
      have hcont : ContinuousAt (toTimeLastCLM 3) (toTimeFirst x) := (toTimeLastCLM 3).continuous.continuousAt
      have h1 : ∀ᶠ z in 𝓝 (toTimeLast (toTimeFirst x)), ∀ i j, h z i j = h z j i := by
        rwa [toTimeLast_toTimeFirst_eq]
      filter_upwards [hcont.eventually h1] with y hy a b
      exact hy (timeFirstPerm 3 a) (timeFirstPerm 3 b)
    have hd_X : jet k X (toTimeFirst x) ∈ S.domain := by
      rw [← conjJetX_jet hX']; exact hd
    have hsol := S.solves hX_reg hd_X hh_reg hhs
    let Y : R 4 → R 11 := fun y => S.coeff (jet k X y) (jet k hTilde y)
    let Y' : R 4 → R 11 := fun z =>
      ((toTimeLastCLM 10).comp ((S.coeff (conjJetX k (jet k X' z))).comp (conjJetH k))) (jet k h z)
    have hY'_eq : Y' =ᶠ[𝓝 x] fun z => toTimeLast (Y (toTimeFirst z)) := by
      filter_upwards [eventually_eventually_nhds.mpr hX', eventually_eventually_nhds.mpr hh] with z hzX hzh
      simp only [Y', Y, ContinuousLinearMap.comp_apply, conjJetX_jet hzX, conjJetH_jet hzh]
      rfl
    have hY_reg : Reg Y (toTimeFirst x) :=
      ((S.coeff_reg hd_X).comp (hX_reg.jet_reg k)).bilin (hh_reg.jet_reg k)
        (ContinuousLinearMap.id ℝ _)
    have hfd_Y' : fderiv ℝ Y' x =
        (toTimeLastCLM 10).comp ((fderiv ℝ Y (toTimeFirst x)).comp (toTimeFirstCLM 3)) := by
      rw [hY'_eq.fderiv_eq]
      have h1 := (hY_reg.atPt.differentiableAt (by simp)).hasFDerivAt.comp x
        (toTimeFirstCLM 3).hasFDerivAt
      exact ((toTimeLastCLM 10).hasFDerivAt.comp x h1).fderiv
    have hX'_eq : X' = fun z => toTimeLast (X (toTimeFirst z)) := by
      funext z; simp [X, toTimeLast_toTimeFirst_eq]
    have hfd_X' : fderiv ℝ X' x =
        (toTimeLastCLM 10).comp ((fderiv ℝ X (toTimeFirst x)).comp (toTimeFirstCLM 3)) := by
      rw [hX'_eq]
      have h1 := (hX_reg.atPt.differentiableAt (by simp)).hasFDerivAt.comp x
        (toTimeFirstCLM 3).hasFDerivAt
      exact ((toTimeLastCLM 10).hasFDerivAt.comp x h1).fderiv
    funext i j
    change Targets.variation X' Y' x i j = h x i j
    unfold Targets.variation
    rw [hfd_X', hfd_Y']
    simp only [ContinuousLinearMap.comp_apply, toTimeFirstCLM_basisVector]
    change ∑ r : Fin 11,
        (toTimeLast (fderiv ℝ X (toTimeFirst x) (basisVector ((timeFirstPerm 3).symm i))) r *
         toTimeLast (fderiv ℝ Y (toTimeFirst x) (basisVector ((timeFirstPerm 3).symm j))) r +
         toTimeLast (fderiv ℝ X (toTimeFirst x) (basisVector ((timeFirstPerm 3).symm j))) r *
         toTimeLast (fderiv ℝ Y (toTimeFirst x) (basisVector ((timeFirstPerm 3).symm i))) r) =
      h x i j
    rw [Finset.sum_add_distrib, toTimeLast_inner, toTimeLast_inner, ← Finset.sum_add_distrib]
    have hij := congrFun (congrFun hsol ((timeFirstPerm 3).symm i)) ((timeFirstPerm 3).symm j)
    unfold Targets.variation at hij
    rw [hij]
    change h (toTimeLast (toTimeFirst x)) (timeFirstPerm 3 ((timeFirstPerm 3).symm i))
      (timeFirstPerm 3 ((timeFirstPerm 3).symm j)) = h x i j
    rw [toTimeLast_toTimeFirst_eq, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Smooth Euclidean `Machine 4 11 26` covering `jet 26 spacetimeMap 0`. -/
theorem spacetimeMap_machine : ∃ S : Machine 4 11 26, jet 26 spacetimeMap 0 ∈ S.domain := by
  obtain ⟨S, hS⟩ := mapStep7_machine
  refine ⟨conjugateMachine S, ?_⟩
  change conjJetX 26 (jet 26 spacetimeMap 0) ∈ S.domain
  rw [conjJetX_jet (Reg.of_global contDiff_spacetimeMap)]
  have h0 : toTimeFirst (0 : R 4) = 0 := by funext r; unfold toTimeFirst; split_ifs <;> rfl
  have hfun : (fun y => toTimeFirst (spacetimeMap (toTimeLast y))) = mapStep7 := by
    funext y
    simp only [spacetimeMap, toTimeFirst_toTimeLast_eq]
  rw [hfun, h0]
  exact hS

/-- **Main Theorem 1 (Explicit 7-step null-cone flat Lorentzian germ)**:
`spacetimeMap` is globally `C^∞`, flat Lorentzian isometric (`pseudoPhi 10 1 spacetimeMap x =
pseudoFlatMatrix 3 1` for all `x ∈ ℝ⁴`), and admits a smooth finite-order `Machine 4 11 26`
covering `closedBall 0 r₀` for some `r₀ > 0`. -/
theorem explicitSpacetimeGerm : ExplicitSpacetimeGerm := by
  obtain ⟨S, hS0⟩ := spacetimeMap_machine
  have hcont : Continuous (jet 26 spacetimeMap) :=
    (contDiff_iff_contDiffAt.mpr fun x => jet_smooth contDiff_spacetimeMap.contDiffAt 26).continuous
  have hopen : IsOpen (jet 26 spacetimeMap ⁻¹' S.domain) := S.isOpen.preimage hcont
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 hS0
  refine ⟨contDiff_spacetimeMap, spacetimeMap_isometry, ε / 2, 26, S, by linarith, ?_⟩
  intro x hx
  exact hball (Metric.closedBall_subset_ball (by linarith) hx)

/-- **Main Theorem 2 (Target Flat Germ)**: `Gromov.LocalDecomp.RegularPseudoFlatGerm 3 1 10 1`. -/
theorem spacetimeFlatGerm : SpacetimeFlatGerm := by
  obtain ⟨hsm, hiso, r₀, k, S, hr₀, hdom⟩ := explicitSpacetimeGerm
  exact ⟨spacetimeMap, r₀, hr₀, hsm, fun x _ => hiso x, k, S, hdom⟩

/-- **Main Theorem 3 (Local Lorentzian 4-Metric Embedding into `ℝ^{10,1}`)**:
Every smooth Lorentzian 4-metric germ `g` near `0 ∈ ℝ⁴` embeds locally and smoothly into
11-dimensional Minkowski space `ℝ^{10,1}`. -/
theorem spacetimeLocalEmbed : SpacetimeLocalEmbed :=
  fun hg => PseudoEmbed.local_pseudo_embedding_of_flat_germ spacetimeFlatGerm hg

end PermutationConjugation

end Gromov.LocalDecomp.SpacetimeGerm
end
