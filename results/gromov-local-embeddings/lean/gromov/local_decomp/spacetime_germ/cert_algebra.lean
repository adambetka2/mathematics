module

public import gromov.local_decomp.spacetime_germ.cert_packing

@[expose] public section

/-!
Pure-algebraic certificate verification engine over `ZMod 19`:

1. **Irreducibility & primality of `w_3`** (`prime_of_deg3_eval_ne_zero`, `not_dvd_of_deg3_nonprop`):
   specializes `X 0 ↦ X, X 1 ↦ 0, X 2 ↦ 1, X 3 ↦ 2` into `Polynomial (ZMod 19)` to deduce
   `Prime (w_19 3)` and `¬ (w_19 3 ∣ w_19 0)` from a 19-point evaluation check and 2 coefficients.
2. **Principal & subprincipal row actions of `M_half`** (`M_half_princ_row_action`,
   `M_half_subprinc_row_action`) and pure-algebra principal-block kernel/pivot theorems
   (`ker_P_19_eq_mul_w`, `piv_19_full_row_rank`), holding uniformly for ALL degrees `d = 0..11`.
3. **First and second syzygies (`syz1Vec`, `syz2Vec`)**: proves `syz1Vec` vanishes on cols `≥ D + 1`
   and `syz2Vec` (built from fixed degree-5 `Phi0` and degree-6 `PhiB`) vanishes on cols `≥ k + 1`.
4. **Universal Telescoping Induction** (`telescope_linearIndependent`, `fullRowRank_step`,
   `rank_M_19_of_telescope_11`): lifts `FullRowRank 0 → ⋯ → FullRowRank 10 → 5364 ≤ M_19.rank`.
5. **Packed cross-correlation & `I8_mat` rank-119 bridges** (`syz1Vec_dot_eq`, `syz2Vec_dot_eq`,
   `rank_I8_of_packed`).
-/

set_option autoImplicit false

open scoped BigOperators Matrix
open Gromov Gromov.Jets

namespace Gromov.LocalDecomp.SpacetimeGerm

local instance : Fact (Nat.Prime 19) := ⟨nat_prime_19⟩

/-! ### 1. Specializations `B0_19`, `B1_19`, `C0_19`, `P_19`, `P1_19`, `w_19` -/

section Objects19

noncomputable def B0_19 (s : Fin 10) (c : Fin 3) : ZMod 19 :=
  b_alg (10 : ZMod 19) (16 : ZMod 19) A0inv_19 s c 0

noncomputable def B1_19 (b : Fin 4) (s : Fin 10) (c : Fin 3) : ZMod 19 :=
  b_alg (10 : ZMod 19) (16 : ZMod 19) A0inv_19 s c (unitMI b)

noncomputable def C0_19 (m : Fin 4) (c : Fin 3) : ZMod 19 :=
  c_alg (10 : ZMod 19) (16 : ZMod 19) A0inv_19 m c 0

noncomputable abbrev P_19 : Matrix (Fin 4) (Fin 3) (MvPolynomial (Fin 4) (ZMod 19)) :=
  P_poly B0_19

noncomputable abbrev P1_19 (b : Fin 4) : Matrix (Fin 4) (Fin 3) (MvPolynomial (Fin 4) (ZMod 19)) :=
  P1_poly B1_19 b

noncomputable abbrev w_19 (k : Fin 4) : MvPolynomial (Fin 4) (ZMod 19) :=
  w_vec P_19 k

lemma isDeg_w_19 (k : Fin 4) : IsDeg 3 (w_19 k) :=
  isDeg_w_vec (fun m c => isDeg_P_poly B0_19 m c) k

lemma unitMI_ne {i j : Fin 4} (h : i ≠ j) : unitMI i ≠ unitMI j := by
  intro heq
  have := congrFun heq i
  simp [unitMI, h] at this

lemma isSimplexPacked_deg0 {M X : ℕ} (h : IsSimplexPacked 0 M X) :
    X = slotVal X 0 ∧ X < M := by
  have h1 := h.1 ⟨0, miDeg_zero⟩
  have h0 : X = slotVal X 0 := by
    conv_lhs => rw [h.2]
    rw [Finset.sum_eq_single (⟨0, miDeg_zero⟩ : HomMI 0)]
    · simp [slotMI, slot3]
    · intro α _ hne
      exfalso; apply hne; apply Subtype.ext; funext k
      have := Finset.single_le_sum (f := α.val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
      have hd := α.property; unfold miDeg at hd; simp; omega
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  exact ⟨h0, by rwa [h0]⟩

lemma card_HomMI_val (n : ℕ) (hn : n ≤ 11) : Fintype.card (HomMI n) = (n + 3).choose 3 := by
  interval_cases n <;> simp [card_HomMI_formula, Fin.sum_univ_succ] <;> decide

lemma miDeg_sub_unitMI {α : MI 4} {i : Fin 4} (hi : 1 ≤ α i) :
    miDeg (α - unitMI i) + 1 = miDeg α := by
  fin_cases i
  · change 1 ≤ α 0 at hi; rw [miDeg_eq, miDeg_eq]; simp [unitMI]; omega
  · change 1 ≤ α 1 at hi; rw [miDeg_eq, miDeg_eq]; simp [unitMI]; omega
  · change 1 ≤ α 2 at hi; rw [miDeg_eq, miDeg_eq]; simp [unitMI]; omega
  · change 1 ≤ α 3 at hi; rw [miDeg_eq, miDeg_eq]; simp [unitMI]; omega

lemma sum_rowIdx_of_deg {M : Type*} [AddCommMonoid M] {D : ℕ} (hD : D ≤ 11)
    (f : RowIdx → M) (hf : ∀ row : RowIdx, miDeg row.1.val ≠ D → f row = 0) :
    (∑ row : RowIdx, f row) =
      ∑ α : HomMI D, ∑ m : Fin 4, f (⟨α.val, by rw [α.property]; omega⟩, m) := by
  let emb : HomMI D × Fin 4 → RowIdx := fun p => (⟨p.1.val, by rw [p.1.property]; omega⟩, p.2)
  have hinj : Function.Injective emb := by
    intro a b h
    have hp := Prod.mk.inj h
    exact Prod.ext (Subtype.ext (congrArg (fun x : LeMI 11 => x.val) hp.1)) hp.2
  rw [← Finset.sum_subset (s₁ := Finset.univ.image emb) (Finset.subset_univ _)]
  · rw [Finset.sum_image (fun a _ b _ h => hinj h), Fintype.sum_prod_type]
  · intro row _ hnot
    apply hf row
    intro hdeg
    apply hnot
    refine Finset.mem_image.mpr ⟨(⟨row.1.val, hdeg⟩, row.2), Finset.mem_univ _, ?_⟩
    cases row; rfl

lemma sum_rowIdx_of_deg_pair {M : Type*} [AddCommMonoid M] {k : ℕ} (hk : k + 1 ≤ 11)
    (f : RowIdx → M)
    (hf : ∀ row : RowIdx, miDeg row.1.val ≠ k → miDeg row.1.val ≠ k + 1 → f row = 0) :
    (∑ row : RowIdx, f row) =
      (∑ α : HomMI k, ∑ m : Fin 4, f (⟨α.val, by rw [α.property]; omega⟩, m)) +
      (∑ α : HomMI (k + 1), ∑ m : Fin 4, f (⟨α.val, by rw [α.property]; omega⟩, m)) := by
  let emb1 : HomMI k × Fin 4 → RowIdx := fun p => (⟨p.1.val, by rw [p.1.property]; omega⟩, p.2)
  let emb2 : HomMI (k + 1) × Fin 4 → RowIdx := fun p => (⟨p.1.val, by rw [p.1.property]; omega⟩, p.2)
  have hinj1 : Function.Injective emb1 := fun a b h => by
    have hp := Prod.mk.inj h; exact Prod.ext (Subtype.ext (congrArg (fun x : LeMI 11 => x.val) hp.1)) hp.2
  have hinj2 : Function.Injective emb2 := fun a b h => by
    have hp := Prod.mk.inj h; exact Prod.ext (Subtype.ext (congrArg (fun x : LeMI 11 => x.val) hp.1)) hp.2
  have hdisj : Disjoint (Finset.univ.image emb1) (Finset.univ.image emb2) := by
    rw [Finset.disjoint_left]
    intro row h1 h2
    rcases Finset.mem_image.mp h1 with ⟨p1, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨p2, _, h2'⟩
    have hdeg := congrArg (fun r : RowIdx => miDeg r.1.val) h2'
    dsimp only [emb1, emb2] at hdeg
    rw [p1.1.property, p2.1.property] at hdeg
    omega
  rw [← Finset.sum_subset (s₁ := Finset.univ.image emb1 ∪ Finset.univ.image emb2) (Finset.subset_univ _),
    Finset.sum_union hdisj, Finset.sum_image (fun a _ b _ h => hinj1 h),
    Finset.sum_image (fun a _ b _ h => hinj2 h), Fintype.sum_prod_type, Fintype.sum_prod_type]
  intro row _ hnot
  apply hf row
  · intro hdeg; apply hnot
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(⟨row.1.val, hdeg⟩, row.2), Finset.mem_univ _, by cases row; rfl⟩)
  · intro hdeg; apply hnot
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(⟨row.1.val, hdeg⟩, row.2), Finset.mem_univ _, by cases row; rfl⟩)

/-- Pack a degree-1 linear form `∑ i, c_i X_i` directly in `ℕ` (`c_i < 19`). -/
def packLin (c0 c1 c2 c3 : ℕ) : ℕ :=
  c3 + B1 * c1 + B18 * c2 + B324 * c0

lemma isSimplexPacked_packLin {c0 c1 c2 c3 : ℕ}
    (h0 : c0 < 19) (h1 : c1 < 19) (h2 : c2 < 19) (h3 : c3 < 19) :
    IsSimplexPacked 1 19 (packLin c0 c1 c2 c3) ∧
    decodeZ19 1 (packLin c0 c1 c2 c3) =
      MvPolynomial.C (c0 : ZMod 19) * MvPolynomial.X 0 +
      MvPolynomial.C (c1 : ZMod 19) * MvPolynomial.X 1 +
      MvPolynomial.C (c2 : ZMod 19) * MvPolynomial.X 2 +
      MvPolynomial.C (c3 : ZMod 19) * MvPolynomial.X 3 := by
  let coeff : HomMI 1 → ℕ := fun α =>
    if α.val = unitMI 0 then c0 else if α.val = unitMI 1 then c1 else if α.val = unitMI 2 then c2 else c3
  have hcases (α : HomMI 1) :
      α.val = unitMI 0 ∨ α.val = unitMI 1 ∨ α.val = unitMI 2 ∨ α.val = unitMI 3 := by
    have hsum := α.property; rw [miDeg_eq] at hsum
    have h0' : α.val 0 ≤ 1 := by omega
    have h1' : α.val 1 ≤ 1 := by omega
    have h2' : α.val 2 ≤ 1 := by omega
    have h3' : α.val 3 ≤ 1 := by omega
    interval_cases v0 : α.val 0 <;> interval_cases v1 : α.val 1 <;>
    interval_cases v2 : α.val 2 <;> interval_cases v3 : α.val 3 <;> try omega
    · right; right; right; funext k; fin_cases k <;> simp [unitMI, v0, v1, v2, v3]
    · right; right; left; funext k; fin_cases k <;> simp [unitMI, v0, v1, v2, v3]
    · right; left; funext k; fin_cases k <;> simp [unitMI, v0, v1, v2, v3]
    · left; funext k; fin_cases k <;> simp [unitMI, v0, v1, v2, v3]
  have hc_lt (α : HomMI 1) : coeff α < 19 := by
    dsimp only [coeff]; split_ifs <;> assumption
  have hsum_eq : packLin c0 c1 c2 c3 = ∑ α : HomMI 1, coeff α * B1 ^ (slotMI α.val) := by
    rw [sum_homMI_eq_nested 1]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero,
      Nat.sub_self, Nat.reduceAdd, Nat.reduceLeDiff, ↓reduceDIte]
    have hs0 : slotMI ![0, 0, 0, 1] = 0 := rfl
    have hs1 : slotMI ![0, 1, 0, 0] = 1 := rfl
    have hs2 : slotMI ![0, 0, 1, 0] = 18 := rfl
    have hs3 : slotMI ![1, 0, 0, 0] = 324 := rfl
    have hc0 : coeff ⟨![1, 0, 0, 0], by rw [miDeg_eq]; simp⟩ = c0 := by
      dsimp only [coeff]
      have hu : (![1, 0, 0, 0] : MI 4) = unitMI 0 := by funext k; fin_cases k <;> simp [unitMI]
      simp only [hu, ↓reduceIte]
    have hc1 : coeff ⟨![0, 1, 0, 0], by rw [miDeg_eq]; simp⟩ = c1 := by
      dsimp only [coeff]
      have hu : (![0, 1, 0, 0] : MI 4) = unitMI 1 := by funext k; fin_cases k <;> simp [unitMI]
      simp only [hu, unitMI_ne (by decide : (1 : Fin 4) ≠ 0), ↓reduceIte]
    have hc2 : coeff ⟨![0, 0, 1, 0], by rw [miDeg_eq]; simp⟩ = c2 := by
      dsimp only [coeff]
      have hu : (![0, 0, 1, 0] : MI 4) = unitMI 2 := by funext k; fin_cases k <;> simp [unitMI]
      simp only [hu, unitMI_ne (by decide : (2 : Fin 4) ≠ 0), unitMI_ne (by decide : (2 : Fin 4) ≠ 1), ↓reduceIte]
    have hc3 : coeff ⟨![0, 0, 0, 1], by rw [miDeg_eq]; simp⟩ = c3 := by
      dsimp only [coeff]
      have hu : (![0, 0, 0, 1] : MI 4) = unitMI 3 := by funext k; fin_cases k <;> simp [unitMI]
      simp only [hu, unitMI_ne (by decide : (3 : Fin 4) ≠ 0), unitMI_ne (by decide : (3 : Fin 4) ≠ 1),
        unitMI_ne (by decide : (3 : Fin 4) ≠ 2), ↓reduceIte]
    rw [hs0, hs1, hs2, hs3, hc0, hc1, hc2, hc3, B1_pow_18, B1_pow_324, pow_zero, pow_one,
      mul_one, packLin]
    ring
  obtain ⟨hp, hslot⟩ := isSimplexPacked_of_sum (d := 1) (by omega) (by decide) coeff hc_lt
  rw [← hsum_eq] at hp hslot
  refine ⟨hp, ?_⟩
  ext γ
  by_cases hγ : miDeg (fun i => γ i) = 1
  · let α : HomMI 1 := ⟨fun i => γ i, hγ⟩
    have hα : miToFinsupp α.val = γ := by ext i; rfl
    rw [← hα, coeff_decodeZ19, hslot α]
    have hX (j : Fin 4) :
        (MvPolynomial.C ((match j with | ⟨0,_⟩ => c0 | ⟨1,_⟩ => c1 | ⟨2,_⟩ => c2 | ⟨3,_⟩ => c3 : ℕ) : ZMod 19) *
          MvPolynomial.X j).coeff (miToFinsupp α.val) =
        if α.val = unitMI j then
          ((match j with | ⟨0,_⟩ => c0 | ⟨1,_⟩ => c1 | ⟨2,_⟩ => c2 | ⟨3,_⟩ => c3 : ℕ) : ZMod 19)
        else 0 := by
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.X, MvPolynomial.coeff_monomial]
      have hiff : Finsupp.single j 1 = miToFinsupp α.val ↔ α.val = unitMI j := by
        constructor
        · intro h; funext k; have hk := congrFun (congrArg DFunLike.coe h) k
          by_cases hkj : k = j <;> simp [miToFinsupp_apply, unitMI, hkj] at hk ⊢ <;> omega
        · intro h; ext k; rw [h]; by_cases hkj : k = j <;>
            simp [miToFinsupp_apply, unitMI, hkj]
      by_cases h : α.val = unitMI j
      · rw [hiff.mpr h]; simp [h]
      · have hne : Finsupp.single j 1 ≠ miToFinsupp α.val := fun he => h (hiff.mp he)
        simp [h, hne.symm]
    simp only [AddMonoidAlgebra.coeff_add, add_apply, hX 0, hX 1, hX 2, hX 3]
    rcases hcases α with heq | heq | heq | heq
    · simp only [coeff, heq, unitMI_ne (by decide : (0 : Fin 4) ≠ 1),
        unitMI_ne (by decide : (0 : Fin 4) ≠ 2), unitMI_ne (by decide : (0 : Fin 4) ≠ 3),
        ↓reduceIte, add_zero]
    · simp only [coeff, heq, unitMI_ne (by decide : (1 : Fin 4) ≠ 0),
        unitMI_ne (by decide : (1 : Fin 4) ≠ 2), unitMI_ne (by decide : (1 : Fin 4) ≠ 3),
        ↓reduceIte, zero_add, add_zero]
    · simp only [coeff, heq, unitMI_ne (by decide : (2 : Fin 4) ≠ 0),
        unitMI_ne (by decide : (2 : Fin 4) ≠ 1), unitMI_ne (by decide : (2 : Fin 4) ≠ 3),
        ↓reduceIte, zero_add, add_zero]
    · simp only [coeff, heq, unitMI_ne (by decide : (3 : Fin 4) ≠ 0),
        unitMI_ne (by decide : (3 : Fin 4) ≠ 1), unitMI_ne (by decide : (3 : Fin 4) ≠ 2),
        ↓reduceIte, zero_add]
  · have h0l : (decodeZ19 1 (packLin c0 c1 c2 c3)).coeff γ = 0 := by
      by_contra hne; exact hγ (isDeg_decodeZ19 1 _ γ hne)
    let rhs : MvPolynomial (Fin 4) (ZMod 19) :=
      MvPolynomial.C (c0 : ZMod 19) * MvPolynomial.X 0 +
      MvPolynomial.C (c1 : ZMod 19) * MvPolynomial.X 1 +
      MvPolynomial.C (c2 : ZMod 19) * MvPolynomial.X 2 +
      MvPolynomial.C (c3 : ZMod 19) * MvPolynomial.X 3
    have h0r : rhs.coeff γ = 0 := by
      by_contra hne
      have hd : IsDeg 1 rhs :=
        isDeg_add (isDeg_add (isDeg_add (isDeg_C_mul _ (isDeg_X 0)) (isDeg_C_mul _ (isDeg_X 1)))
          (isDeg_C_mul _ (isDeg_X 2))) (isDeg_C_mul _ (isDeg_X 3))
      exact hγ (hd γ hne)
    exact h0l.trans h0r.symm

/-- Packed degree-1 polynomial `P_19 m c` built directly from `XB`. -/
def packP19 (XB : Fin 10 → Fin 3 → Fin 13 → ℕ) (m : Fin 4) (c : Fin 3) : ℕ :=
  packLin (XB (symId 0 m) c 0) (XB (symId 1 m) c 0) (XB (symId 2 m) c 0) (XB (symId 3 m) c 0)

/-- Packed degree-1 polynomial `P1_19 b m c` built directly from `XB`. -/
def packP1_19 (XB : Fin 10 → Fin 3 → Fin 13 → ℕ) (b m : Fin 4) (c : Fin 3) : ℕ :=
  packLin
    (slotVal (XB (symId 0 m) c 1) (slotMI (unitMI b)))
    (slotVal (XB (symId 1 m) c 1) (slotMI (unitMI b)))
    (slotVal (XB (symId 2 m) c 1) (slotMI (unitMI b)))
    (slotVal (XB (symId 3 m) c 1) (slotMI (unitMI b)))

lemma packP19_spec {XB : Fin 10 → Fin 3 → Fin 13 → ℕ} (hB : IsPackedB19 XB)
    (m : Fin 4) (c : Fin 3) :
    IsSimplexPacked 1 19 (packP19 XB m c) ∧
    decodeZ19 1 (packP19 XB m c) = P_19 m c := by
  have h0 (i : Fin 4) := isSimplexPacked_deg0 (hB (symId i m) c 0).1
  have hlt (i : Fin 4) : XB (symId i m) c 0 < 19 := (h0 i).2
  have hval (i : Fin 4) : ((XB (symId i m) c 0 : ℕ) : ZMod 19) = B0_19 (symId i m) c := by
    rw [(h0 i).1]
    exact ((hB (symId i m) c 0).2 ⟨0, miDeg_zero⟩).symm
  obtain ⟨hp, hdec⟩ := isSimplexPacked_packLin (hlt 0) (hlt 1) (hlt 2) (hlt 3)
  refine ⟨hp, ?_⟩
  unfold packP19
  rw [hdec]
  unfold P_19 P_poly
  simp only [Matrix.of_apply, Fin.sum_univ_four, hval 0, hval 1, hval 2, hval 3]

lemma packP1_19_spec {XB : Fin 10 → Fin 3 → Fin 13 → ℕ} (hB : IsPackedB19 XB)
    (b m : Fin 4) (c : Fin 3) :
    IsSimplexPacked 1 19 (packP1_19 XB b m c) ∧
    decodeZ19 1 (packP1_19 XB b m c) = P1_19 b m c := by
  let ub : HomMI 1 := ⟨unitMI b, miDeg_unitMI b⟩
  have hlt (i : Fin 4) : slotVal (XB (symId i m) c 1) (slotMI (unitMI b)) < 19 :=
    (hB (symId i m) c 1).1.1 ub
  have hval (i : Fin 4) :
      ((slotVal (XB (symId i m) c 1) (slotMI (unitMI b)) : ℕ) : ZMod 19) =
        B1_19 b (symId i m) c :=
    ((hB (symId i m) c 1).2 ub).symm
  obtain ⟨hp, hdec⟩ := isSimplexPacked_packLin (hlt 0) (hlt 1) (hlt 2) (hlt 3)
  refine ⟨hp, ?_⟩
  unfold packP1_19
  rw [hdec]
  unfold P1_19 P1_poly
  simp only [Matrix.of_apply, Fin.sum_univ_four, hval 0, hval 1, hval 2, hval 3]

/-- Pure-`ℕ` verification of a packed `w_19 k` via explicit `3 × 3` determinant expansion. -/
lemma decodeZ19_w_19_of_sumSimplex {XB : Fin 10 → Fin 3 → Fin 13 → ℕ} (hB : IsPackedB19 XB)
    (k : Fin 4) (W : ℕ) (hchk : checkSimplex 3 W = 0)
    (hsum :
      let P := packP19 XB
      let r0 := k.succAbove 0; let r1 := k.succAbove 1; let r2 := k.succAbove 2
      let pos := P r0 0 * (P r1 1 * P r2 2) + P r0 1 * (P r1 2 * P r2 0) + P r0 2 * (P r1 0 * P r2 1)
      let neg := P r0 0 * (P r1 2 * P r2 1) + P r0 1 * (P r1 0 * P r2 2) + P r0 2 * (P r1 1 * P r2 0)
      sumSimplex 3 (pos + 18 * neg + (if k.val % 2 = 0 then 18 else 1) * W) = 0) :
    IsSimplexPacked 3 19 W ∧ decodeZ19 3 W = w_19 k := by
  have hW := isSimplexPacked_of_checkSimplex 3 W (by omega) hchk
  refine ⟨hW, ?_⟩
  let P := packP19 XB
  let r0 := k.succAbove 0; let r1 := k.succAbove 1; let r2 := k.succAbove 2
  have hP (m : Fin 4) (c : Fin 3) := packP19_spec hB m c
  have hmul3 (a b c : Fin 4) (j0 j1 j2 : Fin 3) :
      IsSimplexPacked 3 (4 * (19 * (4 * (19 * 19)))) (P a j0 * (P b j1 * P c j2)) ∧
      decodeZ19 3 (P a j0 * (P b j1 * P c j2)) = P_19 a j0 * (P_19 b j1 * P_19 c j2) := by
    have hcard1 : Fintype.card (HomMI 1) = 4 := by rw [card_HomMI_val 1 (by omega)]; decide
    have h2 := isSimplexPacked_mul (d1 := 1) (d2 := 1) (by omega) (hP b j1).1 (hP c j2).1 (by
      rw [min_self, hcard1]; decide)
    have h2' : IsSimplexPacked 2 (4 * (19 * 19)) (P b j1 * P c j2) := by
      rw [min_self, hcard1] at h2
      exact isSimplexPacked_mono h2.1 (by omega)
    have h3 := isSimplexPacked_mul (d1 := 1) (d2 := 2) (by omega) (hP a j0).1 h2' (by
      have : min 1 2 = 1 := rfl; rw [this, hcard1]; decide)
    have h3' : IsSimplexPacked 3 (4 * (19 * (4 * (19 * 19)))) (P a j0 * (P b j1 * P c j2)) := by
      have : min 1 2 = 1 := rfl; rw [this, hcard1] at h3
      exact isSimplexPacked_mono h3.1 (by omega)
    exact ⟨h3', by rw [h3.2, h2.2, (hP a j0).2, (hP b j1).2, (hP c j2).2]⟩
  let M3 := 4 * (19 * (4 * (19 * 19)))
  have hp1 := isSimplexPacked_add (by omega) (hmul3 r0 r1 r2 0 1 2).1 (hmul3 r0 r1 r2 1 2 0).1 (by decide)
  have hp2 := isSimplexPacked_add (by omega) hp1.1 (hmul3 r0 r1 r2 2 0 1).1 (by decide)
  have hn1 := isSimplexPacked_add (by omega) (hmul3 r0 r1 r2 0 2 1).1 (hmul3 r0 r1 r2 1 0 2).1 (by decide)
  have hn2 := isSimplexPacked_add (by omega) hn1.1 (hmul3 r0 r1 r2 2 1 0).1 (by decide)
  have hn18 := isSimplexPacked_const_mul (d := 3) (by omega) 18 hn2.1 (by decide)
  have hpn := isSimplexPacked_add (by omega) hp2.1 hn18.1 (by decide)
  let sgnNat := if k.val % 2 = 0 then 18 else 1
  have hsW := isSimplexPacked_const_mul (d := 3) (by omega) sgnNat hW (by
    dsimp only [sgnNat]; split_ifs <;> decide)
  have htot := isSimplexPacked_add (by omega) hpn.1 hsW.1 (by
    dsimp only [sgnNat]; split_ifs <;> decide)
  have hdec0 := decodeZ19_eq_zero_of_sumSimplex (by omega) hsum
  rw [htot.2.2, hpn.2.2, hp2.2.2, hp1.2.2, hn18.2.2, hn2.2.2, hn1.2.2, hsW.2.2,
    (hmul3 r0 r1 r2 0 1 2).2, (hmul3 r0 r1 r2 1 2 0).2, (hmul3 r0 r1 r2 2 0 1).2,
    (hmul3 r0 r1 r2 0 2 1).2, (hmul3 r0 r1 r2 1 0 2).2, (hmul3 r0 r1 r2 2 1 0).2] at hdec0
  have h18_eq : ((18 : ℕ) : ZMod 19) = (-1 : ZMod 19) := by decide
  have hdet : (subP P_19 k).det =
      (P_19 r0 0 * (P_19 r1 1 * P_19 r2 2) + P_19 r0 1 * (P_19 r1 2 * P_19 r2 0) +
        P_19 r0 2 * (P_19 r1 0 * P_19 r2 1)) -
      (P_19 r0 0 * (P_19 r1 2 * P_19 r2 1) + P_19 r0 1 * (P_19 r1 0 * P_19 r2 2) +
        P_19 r0 2 * (P_19 r1 1 * P_19 r2 0)) := by
    rw [Matrix.det_fin_three]
    simp only [subP, Matrix.submatrix_apply, id_eq, r0, r1, r2]
    ring
  rw [h18_eq, map_neg, map_one, neg_mul, one_mul, ← sub_eq_add_neg, ← hdet] at hdec0
  unfold w_19 w_vec
  fin_cases k
  · simp only [Nat.zero_mod, ↓reduceIte, sgnNat, h18_eq, map_neg, map_one,
      neg_mul, one_mul, add_neg_eq_zero, pow_zero, one_mul] at hdec0 ⊢
    exact hdec0.symm
  · simp only [Nat.one_mod, one_ne_zero, ↓reduceIte, sgnNat, Nat.cast_one,
      map_one, one_mul, pow_one, neg_one_mul] at hdec0 ⊢
    exact eq_neg_of_add_eq_zero_right hdec0
  · simp only [Nat.mod_self, ↓reduceIte, sgnNat, h18_eq, map_neg, map_one,
      neg_mul, one_mul, add_neg_eq_zero, even_two, Even.neg_pow, one_pow, one_mul] at hdec0 ⊢
    exact hdec0.symm
  · simp only [show 3 % 2 ≠ 0 by decide, ↓reduceIte, sgnNat,
      Nat.cast_one, map_one, one_mul, show (-1 : MvPolynomial (Fin 4) (ZMod 19)) ^ 3 = -1 by ring,
      neg_one_mul] at hdec0 ⊢
    exact eq_neg_of_add_eq_zero_right hdec0

end Objects19

/-! ### 2. Pure-Algebra Irreducibility & Primality of `w_3` -/

section PrimeW3

/-- Homogeneous factorization in `MvPolynomial (Fin 4) K` over a field `K`. -/
lemma isDeg_of_mul_eq {K : Type*} [Field K] {d : ℕ} {f u v : MvPolynomial (Fin 4) K}
    (hf : IsDeg d f) (hf0 : f ≠ 0) (hmul : f = u * v) :
    ∃ d1 d2, d1 + d2 = d ∧ IsDeg d1 u ∧ IsDeg d2 v := by
  have hu0 : u ≠ 0 := by rintro rfl; exact hf0 (by simp [hmul])
  have hv0 : v ≠ 0 := by rintro rfl; exact hf0 (by simp [hmul])
  let deg : (Fin 4 →₀ ℕ) → ℕ := fun α => miDeg (fun i => α i)
  let Su := u.support.image deg
  let Sv := v.support.image deg
  have huNe : Su.Nonempty := (MvPolynomial.support_nonempty.mpr hu0).image deg
  have hvNe : Sv.Nonempty := (MvPolynomial.support_nonempty.mpr hv0).image deg
  let uMax := Su.max' huNe
  let vMax := Sv.max' hvNe
  let uMin := Su.min' huNe
  let vMin := Sv.min' hvNe
  have hpart (p : MvPolynomial (Fin 4) K) (m : ℕ) :
      let pm := ∑ α ∈ p.support.filter (fun α => deg α = m), MvPolynomial.monomial α (p.coeff α)
      IsDeg m pm ∧ ∀ α, pm.coeff α = if deg α = m then p.coeff α else 0 := by
    intro pm
    have hcoeff (α : Fin 4 →₀ ℕ) : pm.coeff α = if deg α = m then p.coeff α else 0 := by
      dsimp only [pm]
      rw [MvPolynomial.coeff_sum]
      simp_rw [MvPolynomial.coeff_monomial]
      by_cases hmem : α ∈ p.support.filter (fun β => deg β = m)
      · rw [Finset.sum_eq_single α]
        · have hm := (Finset.mem_filter.mp hmem).2
          simp [hm]
        · intro β _ hne; simp [hne.symm]
        · intro h; exact (h hmem).elim
      · have hsum0 : (∑ β ∈ p.support.filter (fun β => deg β = m), if α = β then p.coeff β else 0) = 0 :=
          Finset.sum_eq_zero fun β hβ => by
            have hne : α ≠ β := fun h => hmem (h ▸ hβ)
            simp [hne]
        rw [hsum0]
        split_ifs with hm
        · symm
          by_contra hnz
          exact hmem (Finset.mem_filter.mpr ⟨MvPolynomial.mem_support_iff.mpr hnz, hm⟩)
        · rfl
    refine ⟨fun α hα => ?_, hcoeff⟩
    rw [hcoeff] at hα
    split_ifs at hα with hm
    · exact hm
    · exact (hα rfl).elim
  let uTop := ∑ α ∈ u.support.filter (fun α => deg α = uMax), MvPolynomial.monomial α (u.coeff α)
  let vTop := ∑ α ∈ v.support.filter (fun α => deg α = vMax), MvPolynomial.monomial α (v.coeff α)
  let uBot := ∑ α ∈ u.support.filter (fun α => deg α = uMin), MvPolynomial.monomial α (u.coeff α)
  let vBot := ∑ α ∈ v.support.filter (fun α => deg α = vMin), MvPolynomial.monomial α (v.coeff α)
  have huTop_ne : uTop ≠ 0 := by
    rcases Finset.mem_image.mp (Finset.max'_mem Su huNe) with ⟨α, hα, hdegα⟩
    have hdegα' : deg α = uMax := hdegα
    intro h0
    have := congrArg (fun p : MvPolynomial (Fin 4) K => p.coeff α) h0
    dsimp only [uTop] at this
    rw [(hpart u uMax).2 α] at this
    simp only [hdegα', ↓reduceIte, AddMonoidAlgebra.coeff_zero, zero_apply] at this
    exact MvPolynomial.mem_support_iff.mp hα this
  have hvTop_ne : vTop ≠ 0 := by
    rcases Finset.mem_image.mp (Finset.max'_mem Sv hvNe) with ⟨α, hα, hdegα⟩
    have hdegα' : deg α = vMax := hdegα
    intro h0
    have := congrArg (fun p : MvPolynomial (Fin 4) K => p.coeff α) h0
    dsimp only [vTop] at this
    rw [(hpart v vMax).2 α] at this
    simp only [hdegα', ↓reduceIte, AddMonoidAlgebra.coeff_zero, zero_apply] at this
    exact MvPolynomial.mem_support_iff.mp hα this
  have huBot_ne : uBot ≠ 0 := by
    rcases Finset.mem_image.mp (Finset.min'_mem Su huNe) with ⟨α, hα, hdegα⟩
    have hdegα' : deg α = uMin := hdegα
    intro h0
    have := congrArg (fun p : MvPolynomial (Fin 4) K => p.coeff α) h0
    dsimp only [uBot] at this
    rw [(hpart u uMin).2 α] at this
    simp only [hdegα', ↓reduceIte, AddMonoidAlgebra.coeff_zero, zero_apply] at this
    exact MvPolynomial.mem_support_iff.mp hα this
  have hvBot_ne : vBot ≠ 0 := by
    rcases Finset.mem_image.mp (Finset.min'_mem Sv hvNe) with ⟨α, hα, hdegα⟩
    have hdegα' : deg α = vMin := hdegα
    intro h0
    have := congrArg (fun p : MvPolynomial (Fin 4) K => p.coeff α) h0
    dsimp only [vBot] at this
    rw [(hpart v vMin).2 α] at this
    simp only [hdegα', ↓reduceIte, AddMonoidAlgebra.coeff_zero, zero_apply] at this
    exact MvPolynomial.mem_support_iff.mp hα this
  have hmax_sum : uMax + vMax = d := by
    have hne : uTop * vTop ≠ 0 := mul_ne_zero huTop_ne hvTop_ne
    obtain ⟨γ, hγ⟩ := MvPolynomial.support_nonempty.mpr hne
    have hγ_nz := MvPolynomial.mem_support_iff.mp hγ
    have hγ_deg : deg γ = uMax + vMax :=
      isDeg_mul (hpart u uMax).1 (hpart v vMax).1 γ hγ_nz
    have hcoeff_eq : f.coeff γ = (uTop * vTop).coeff γ := by
      rw [hmul, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hadd := Finset.mem_antidiagonal.mp hp
      have hdeg_add : deg p.1 + deg p.2 = uMax + vMax := by
        rw [← hγ_deg]; unfold deg miDeg; rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have := congrFun (congrArg DFunLike.coe hadd) i
        simpa [add_apply] using this
      rw [(hpart u uMax).2 p.1, (hpart v vMax).2 p.2]
      by_cases h1 : u.coeff p.1 = 0
      · simp [h1]
      · by_cases h2 : v.coeff p.2 = 0
        · simp [h2]
        · have hle1 : deg p.1 ≤ uMax :=
            Finset.le_max' Su _ (Finset.mem_image_of_mem deg (MvPolynomial.mem_support_iff.mpr h1))
          have hle2 : deg p.2 ≤ vMax :=
            Finset.le_max' Sv _ (Finset.mem_image_of_mem deg (MvPolynomial.mem_support_iff.mpr h2))
          have he1 : deg p.1 = uMax := by omega
          have he2 : deg p.2 = vMax := by omega
          simp [he1, he2]
    rw [← hcoeff_eq] at hγ_nz
    exact hγ_deg.symm.trans (hf γ hγ_nz)
  have hmin_sum : uMin + vMin = d := by
    have hne : uBot * vBot ≠ 0 := mul_ne_zero huBot_ne hvBot_ne
    obtain ⟨γ, hγ⟩ := MvPolynomial.support_nonempty.mpr hne
    have hγ_nz := MvPolynomial.mem_support_iff.mp hγ
    have hγ_deg : deg γ = uMin + vMin :=
      isDeg_mul (hpart u uMin).1 (hpart v vMin).1 γ hγ_nz
    have hcoeff_eq : f.coeff γ = (uBot * vBot).coeff γ := by
      rw [hmul, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hadd := Finset.mem_antidiagonal.mp hp
      have hdeg_add : deg p.1 + deg p.2 = uMin + vMin := by
        rw [← hγ_deg]; unfold deg miDeg; rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have := congrFun (congrArg DFunLike.coe hadd) i
        simpa [add_apply] using this
      rw [(hpart u uMin).2 p.1, (hpart v vMin).2 p.2]
      by_cases h1 : u.coeff p.1 = 0
      · simp [h1]
      · by_cases h2 : v.coeff p.2 = 0
        · simp [h2]
        · have hge1 : uMin ≤ deg p.1 :=
            Finset.min'_le Su _ (Finset.mem_image_of_mem deg (MvPolynomial.mem_support_iff.mpr h1))
          have hge2 : vMin ≤ deg p.2 :=
            Finset.min'_le Sv _ (Finset.mem_image_of_mem deg (MvPolynomial.mem_support_iff.mpr h2))
          have he1 : deg p.1 = uMin := by omega
          have he2 : deg p.2 = vMin := by omega
          simp [he1, he2]
    rw [← hcoeff_eq] at hγ_nz
    exact hγ_deg.symm.trans (hf γ hγ_nz)
  have hu_le : uMin ≤ uMax := Finset.min'_le Su uMax (Finset.max'_mem Su huNe)
  have hv_le : vMin ≤ vMax := Finset.min'_le Sv vMax (Finset.max'_mem Sv hvNe)
  have hu_eq : uMin = uMax := by omega
  have hv_eq : vMin = vMax := by omega
  refine ⟨uMax, vMax, hmax_sum, ?_, ?_⟩
  · intro α hα
    have hmem : deg α ∈ Su := Finset.mem_image_of_mem deg (MvPolynomial.mem_support_iff.mpr hα)
    have h1 := Finset.le_max' Su _ hmem
    have h2 := Finset.min'_le Su _ hmem
    change deg α = uMax; omega
  · intro α hα
    have hmem : deg α ∈ Sv := Finset.mem_image_of_mem deg (MvPolynomial.mem_support_iff.mpr hα)
    have h1 := Finset.le_max' Sv _ hmem
    have h2 := Finset.min'_le Sv _ hmem
    change deg α = vMax; omega

/-- Specialization homomorphism `X 0 ↦ X, X 1 ↦ 0, X 2 ↦ 1, X 3 ↦ 2` into `Polynomial (ZMod 19)`. -/
noncomputable def spec012 : MvPolynomial (Fin 4) (ZMod 19) →+* Polynomial (ZMod 19) :=
  MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, 0, 1, 2]

lemma eval_spec012 (t : ZMod 19) (p : MvPolynomial (Fin 4) (ZMod 19)) :
    Polynomial.eval t (spec012 p) = MvPolynomial.eval ![t, 0, 1, 2] p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [spec012]
  | add p q ihp ihq => simp [map_add, ihp, ihq]
  | mul_X p i ih =>
    rw [map_mul, Polynomial.eval_mul, map_mul, ih]
    refine congrArg (_ * ·) ?_
    simp only [spec012, MvPolynomial.eval₂Hom_X', MvPolynomial.eval_X]
    fin_cases i <;> simp

lemma spec012_monomial (α : Fin 4 →₀ ℕ) (c : ZMod 19) :
    spec012 (MvPolynomial.monomial α c) =
      Polynomial.C (c * (0 : ZMod 19) ^ (α 1) * (2 : ZMod 19) ^ (α 3)) * Polynomial.X ^ (α 0) := by
  unfold spec012
  rw [MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_pow, mul_one,
    map_mul, map_pow, map_zero, map_ofNat]
  ring

lemma spec012_isDeg_coeff_gt {d : ℕ} {p : MvPolynomial (Fin 4) (ZMod 19)} (hp : IsDeg d p)
    {k : ℕ} (hk : d < k) : (spec012 p).coeff k = 0 := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum, ← Polynomial.lcoeff_apply, map_sum]
  refine Finset.sum_eq_zero fun α hα => ?_
  rw [Polynomial.lcoeff_apply, spec012_monomial, Polynomial.coeff_C_mul_X_pow]
  have hdeg : miDeg (fun i => α i) = d := hp α (MvPolynomial.mem_support_iff.mp hα)
  have hle : α 0 ≤ d := by rw [miDeg_eq] at hdeg; omega
  have hne : k ≠ α 0 := by omega
  simp [hne]

lemma spec012_isDeg_coeff_eq {d : ℕ} {p : MvPolynomial (Fin 4) (ZMod 19)} (hp : IsDeg d p) :
    (spec012 p).coeff d = p.coeff (miToFinsupp ![d, 0, 0, 0]) := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum, ← Polynomial.lcoeff_apply, map_sum]
  let α0 : Fin 4 →₀ ℕ := miToFinsupp ![d, 0, 0, 0]
  have hterm (α : Fin 4 →₀ ℕ) (hα : α ∈ p.support) :
      Polynomial.lcoeff (ZMod 19) d (spec012 (MvPolynomial.monomial α (p.coeff α))) =
        if α = α0 then p.coeff α0 else 0 := by
    rw [Polynomial.lcoeff_apply, spec012_monomial, Polynomial.coeff_C_mul_X_pow]
    have hdeg : miDeg (fun i => α i) = d := hp α (MvPolynomial.mem_support_iff.mp hα)
    rw [miDeg_eq] at hdeg
    by_cases heq : α = α0
    · subst heq
      have h0 : α0 0 = d := rfl
      have h1 : α0 1 = 0 := rfl
      have h3 : α0 3 = 0 := rfl
      simp [h0, h1, h3]
    · have hne0 : d ≠ α 0 := by
        intro hd0
        apply heq; ext i; fin_cases i <;> simp [α0, miToFinsupp_apply] <;> omega
      simp [heq, hne0]
  rw [Finset.sum_congr rfl hterm]
  by_cases hmem : α0 ∈ p.support
  · rw [Finset.sum_eq_single α0]
    · simp [α0]
    · intro β _ hne; simp [hne]
    · intro h; exact (h hmem).elim
  · rw [MvPolynomial.notMem_support_iff.mp hmem]
    refine Finset.sum_eq_zero fun β hβ => by simp [show β ≠ α0 from fun h => hmem (h ▸ hβ)]

/-- Pure-algebra primality theorem for degree-3 homogeneous polynomials over `ZMod 19`. -/
theorem prime_of_deg3_eval_ne_zero (f : MvPolynomial (Fin 4) (ZMod 19))
    (hdeg : IsDeg 3 f)
    (hc3 : f.coeff (miToFinsupp ![3, 0, 0, 0]) ≠ 0)
    (heval : ∀ t : ZMod 19, MvPolynomial.eval ![t, 0, 1, 2] f ≠ 0) :
    Prime f := by
  have hf0 : f ≠ 0 := by intro h; apply hc3; simp [h]
  have hq_c3 : (spec012 f).coeff 3 ≠ 0 := by rwa [spec012_isDeg_coeff_eq hdeg]
  have hq_deg : (spec012 f).natDegree = 3 := by
    refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero hq_c3)
    exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => spec012_isDeg_coeff_gt hdeg hk
  have hq_noroot : ∀ t : ZMod 19, (spec012 f).eval t ≠ 0 := fun t => by
    rw [eval_spec012]; exact heval t
  have hq_irr : Irreducible (spec012 f) := by
    refine ⟨?_, ?_⟩
    · intro hu
      have := Polynomial.natDegree_eq_zero_of_isUnit hu
      omega
    · intro a b hab
      have ha0 : a ≠ 0 := by rintro rfl; rw [zero_mul] at hab; exact hq_c3 (by simp [hab])
      have hb0 : b ≠ 0 := by rintro rfl; rw [mul_zero] at hab; exact hq_c3 (by simp [hab])
      have hdeg_sum : a.natDegree + b.natDegree = 3 := by
        rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hq_deg]
      have hunit_of_deg0 (p : Polynomial (ZMod 19)) (hp0 : p ≠ 0) (hd : p.natDegree = 0) : IsUnit p := by
        have hpC := Polynomial.eq_C_of_natDegree_eq_zero hd
        have hc0 : p.coeff 0 ≠ 0 := fun h => hp0 (by rw [hpC, h, map_zero])
        rw [hpC]; exact isUnit_iff_exists_inv.mpr ⟨Polynomial.C (p.coeff 0)⁻¹, by
          rw [← map_mul, mul_inv_cancel₀ hc0, map_one]⟩
      have hroot_of_deg1 (p : Polynomial (ZMod 19)) (hd : p.natDegree = 1) :
          ∃ t : ZMod 19, p.eval t = 0 := by
        have hc1 : p.coeff 1 ≠ 0 := by
          have := Polynomial.leadingCoeff_ne_zero.mpr (show p ≠ 0 by intro h; simp [h] at hd)
          rwa [Polynomial.leadingCoeff, hd] at this
        have hp_eq : p = Polynomial.C (p.coeff 1) * Polynomial.X + Polynomial.C (p.coeff 0) := by
          ext n
          rcases n with _ | _ | n
          · simp
          · simp
          · have h0 := Polynomial.coeff_eq_zero_of_natDegree_lt (show p.natDegree < n + 2 by omega)
            simp [h0]
        refine ⟨-(p.coeff 0) * (p.coeff 1)⁻¹, ?_⟩
        have heval_p := congrArg (fun q : Polynomial (ZMod 19) => q.eval (-(p.coeff 0) * (p.coeff 1)⁻¹)) hp_eq
        rw [heval_p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, Polynomial.eval_C]
        calc p.coeff 1 * (-p.coeff 0 * (p.coeff 1)⁻¹) + p.coeff 0
            = (p.coeff 1 * (p.coeff 1)⁻¹) * (-p.coeff 0) + p.coeff 0 := by ring
          _ = 0 := by rw [mul_inv_cancel₀ hc1]; ring
      by_cases ha : a.natDegree = 0
      · exact Or.inl (hunit_of_deg0 a ha0 ha)
      · by_cases hb : b.natDegree = 0
        · exact Or.inr (hunit_of_deg0 b hb0 hb)
        · exfalso
          have h1 : a.natDegree = 1 ∨ b.natDegree = 1 := by omega
          rcases h1 with ha1 | hb1
          · obtain ⟨t, ht⟩ := hroot_of_deg1 a ha1
            exact hq_noroot t (by rw [hab, Polynomial.eval_mul, ht, zero_mul])
          · obtain ⟨t, ht⟩ := hroot_of_deg1 b hb1
            exact hq_noroot t (by rw [hab, Polynomial.eval_mul, ht, mul_zero])
  have hf_irr : Irreducible f := by
    refine ⟨?_, ?_⟩
    · intro hu
      exact hq_irr.not_isUnit (hu.map spec012)
    · intro u v huv
      obtain ⟨d1, d2, hsum, hu_deg, hv_deg⟩ := isDeg_of_mul_eq hdeg hf0 huv
      have hphi_mul : spec012 f = spec012 u * spec012 v := by rw [huv, map_mul]
      have hcoeff_prod : (spec012 u).coeff d1 * (spec012 v).coeff d2 = (spec012 f).coeff 3 := by
        rw [hphi_mul, Polynomial.coeff_mul]
        symm
        rw [Finset.sum_eq_single (d1, d2)]
        · intro p hp hne
          have hp_add := Finset.mem_antidiagonal.mp hp
          by_cases h1 : d1 < p.1
          · rw [spec012_isDeg_coeff_gt hu_deg h1, zero_mul]
          · have h2 : d2 < p.2 := by
              by_contra hle; apply hne; exact Prod.ext (by omega) (by omega)
            rw [spec012_isDeg_coeff_gt hv_deg h2, mul_zero]
        · intro h; exact (h (Finset.mem_antidiagonal.mpr hsum)).elim
      have hunit_of_deg0 (p : MvPolynomial (Fin 4) (ZMod 19)) (hp_deg : IsDeg 0 p)
          (hp0 : p ≠ 0) : IsUnit p := by
        have hpC : p = MvPolynomial.C (p.coeff 0) := by
          ext α
          by_cases hα : α = 0
          · subst hα; simp
          · rw [MvPolynomial.coeff_C]
            simp only [hα, ↓reduceIte]
            by_contra hnz
            have hd0 := hp_deg α hnz
            apply hα; ext i
            have := Finset.single_le_sum (f := fun j => α j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
            simp only [FunLike.coe_zero, Pi.zero_apply]
            omega
        have hc0 : p.coeff 0 ≠ 0 := fun h => hp0 (by rw [hpC, h, map_zero])
        rw [hpC]; exact isUnit_iff_exists_inv.mpr ⟨MvPolynomial.C (p.coeff 0)⁻¹, by
          rw [← map_mul, mul_inv_cancel₀ hc0, map_one]⟩
      rcases hq_irr.isUnit_or_isUnit hphi_mul with hu_unit | hv_unit
      · have hdeg0 : (spec012 u).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu_unit
        have hc_nz : (spec012 u).coeff d1 ≠ 0 := fun h => by
          rw [h, zero_mul] at hcoeff_prod; exact hq_c3 hcoeff_prod.symm
        have hd1 : d1 = 0 := Nat.eq_zero_of_le_zero (hdeg0 ▸ Polynomial.le_natDegree_of_ne_zero hc_nz)
        subst hd1
        have hu0 : u ≠ 0 := by rintro rfl; exact hf0 (by simp [huv])
        exact Or.inl (hunit_of_deg0 u hu_deg hu0)
      · have hdeg0 : (spec012 v).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hv_unit
        have hc_nz : (spec012 v).coeff d2 ≠ 0 := fun h => by
          rw [h, mul_zero] at hcoeff_prod; exact hq_c3 hcoeff_prod.symm
        have hd2 : d2 = 0 := Nat.eq_zero_of_le_zero (hdeg0 ▸ Polynomial.le_natDegree_of_ne_zero hc_nz)
        subst hd2
        have hv0 : v ≠ 0 := by rintro rfl; exact hf0 (by simp [huv])
        exact Or.inr (hunit_of_deg0 v hv_deg hv0)
  exact UniqueFactorizationMonoid.irreducible_iff_prime.mp hf_irr

/-- Non-divisibility of two homogeneous degree-3 polynomials via two non-proportional coefficients. -/
lemma not_dvd_of_deg3_nonprop {f g : MvPolynomial (Fin 4) (ZMod 19)}
    (hf : IsDeg 3 f) (hg : IsDeg 3 g) (α β : Fin 4 →₀ ℕ)
    (hnp : f.coeff α * g.coeff β ≠ f.coeff β * g.coeff α) : ¬(f ∣ g) := by
  rintro ⟨q, hq⟩
  by_cases hg0 : g = 0
  · subst hg0; simp at hnp
  · obtain ⟨d1, d2, hsum, hf', hq'⟩ := isDeg_of_mul_eq hg hg0 hq
    have hf0 : f ≠ 0 := by rintro rfl; exact hg0 (by simp [hq])
    obtain ⟨γ, hγ⟩ := MvPolynomial.support_nonempty.mpr hf0
    have hd1 : d1 = 3 := (hf' γ (MvPolynomial.mem_support_iff.mp hγ)).symm.trans
      (hf γ (MvPolynomial.mem_support_iff.mp hγ))
    have hd2 : d2 = 0 := by omega
    subst hd2
    have hqC : q = MvPolynomial.C (q.coeff 0) := by
      ext δ
      by_cases hδ : δ = 0
      · subst hδ; simp
      · rw [MvPolynomial.coeff_C]
        simp only [hδ, ↓reduceIte]
        by_contra hnz
        have hd0 := hq' δ hnz
        apply hδ; ext i
        have := Finset.single_le_sum (f := fun j => δ j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        simp only [FunLike.coe_zero, Pi.zero_apply]
        omega
    rw [hq, hqC, mul_comm f (MvPolynomial.C (q.coeff 0)),
      MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul] at hnp
    exact hnp (by ring)

/-- Fast pure-`ℕ` evaluation of a degree-3 packed polynomial at `![t, 0, 1, 2]` (mod 19). -/
def evalSimplex3At012 (W t : ℕ) : ℕ :=
  (∑ a0 ∈ Finset.range 4, ∑ a2 ∈ Finset.range (4 - a0),
    slotVal W (slot3 a0 0 a2) * t ^ a0 * 2 ^ (3 - a0 - a2)) % 19

lemma eval_decodeZ19_012_eq (W : ℕ) (t : ZMod 19) :
    MvPolynomial.eval ![t, 0, 1, 2] (decodeZ19 3 W) = ((evalSimplex3At012 W t.val : ℕ) : ZMod 19) := by
  unfold decodeZ19 evalSimplex3At012
  rw [map_sum, ZMod.natCast_mod, Nat.cast_sum]
  rw [sum_homMI_eq_nested 3]
  refine Finset.sum_congr rfl fun a0 ha0 => ?_
  have ha0' : a0 ≤ 3 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha0)
  have hr1 : 3 - a0 + 1 = 4 - a0 := by omega
  rw [hr1, Nat.cast_sum]
  refine Finset.sum_congr rfl fun a2 ha2 => ?_
  have ha2' : a2 ≤ 3 - a0 := by have := Finset.mem_range.mp ha2; omega
  rw [Finset.sum_eq_single 0]
  · have hle : a0 + 0 + a2 ≤ 3 := by omega
    simp only [hle, ↓reduceDIte, MvPolynomial.eval_monomial,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_four,
      miToFinsupp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      pow_zero, one_pow, mul_one, Nat.sub_zero, slotMI]
    push_cast
    rw [ZMod.natCast_zmod_val]
    ring
  · intro a1 ha1 ha1_ne
    have ha1' : a1 ≤ 3 - a0 - a2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha1)
    have hle : a0 + a1 + a2 ≤ 3 := by omega
    simp only [hle, ↓reduceDIte, MvPolynomial.eval_monomial,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_four,
      miToFinsupp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      zero_pow ha1_ne, mul_zero, zero_mul]
  · intro h; exact (h (Finset.mem_range.mpr (by omega))).elim

lemma eval_ne_zero_of_check012 (W : ℕ)
    (hchk : (∀ t : Fin 19, evalSimplex3At012 W t.val ≠ 0)) :
    ∀ t : ZMod 19, MvPolynomial.eval ![t, 0, 1, 2] (decodeZ19 3 W) ≠ 0 := by
  intro t
  rw [eval_decodeZ19_012_eq]
  have hlt : evalSimplex3At012 W t.val < 19 := Nat.mod_lt _ (by decide)
  have hne : evalSimplex3At012 W t.val ≠ 0 := hchk ⟨t.val, ZMod.val_lt t⟩
  intro h0
  have hdvd := (ZMod.natCast_eq_zero_iff _ 19).mp h0
  have := Nat.eq_zero_of_dvd_of_lt hdvd hlt
  exact hne this

end PrimeW3

/-! ### 3. Principal & Subprincipal Row Actions of `M_half`, `ker_P_19`, and `piv_19` -/

section PrincipalAndSubprincipal

lemma M_half_row_lt_col_zero (row : RowIdx) (col : ColIdx)
    (h : miDeg row.1.val + 1 < miDeg col.1.val) : M_half row col = 0 := by
  have hM : M_half row col = M_19 row col * (miFact col.1.val : ZMod 19) := by
    simp [M_half, Matrix.mul_diagonal]
  rw [hM]
  have h19 : M_19 row col = 0 := by
    unfold M_19 M_alg
    simp only [Matrix.of_apply]
    have h1 : ¬(∀ k : Fin 4, col.1.val k ≤ row.1.val k) := fun hle => by
      have := miDeg_le_of_le hle; omega
    have h2 (i : Fin 4) : ¬(1 ≤ col.1.val i ∧ ∀ k : Fin 4, (col.1.val - unitMI i) k ≤ row.1.val k) := by
      rintro ⟨hi, hle⟩
      have hdeg := miDeg_le_of_le hle
      have hsub := miDeg_sub_unitMI hi
      omega
    simp only [h1, h2, ↓reduceIte, Finset.sum_const_zero, zero_add]
  rw [h19, zero_mul]

/-- Exact principal-block row action of `M_half` on row degree `d` and column degree `d + 1`. -/
theorem M_half_princ_row_action {d : ℕ} (hd : d ≤ 11)
    (r : HomMI d → Fin 4 → ZMod 19) (β : HomMI (d + 1)) (c : Fin 3) :
    (∑ α : HomMI d, ∑ m : Fin 4,
      r α m * M_half (⟨α.val, by rw [α.property]; omega⟩, m)
        (⟨β.val, by rw [β.property]; omega⟩, c)) =
    (miFact β.val : ZMod 19) *
      (∑ m : Fin 4, polyOfHom (fun α : HomMI d => r α m) * P_19 m c).coeff (miToFinsupp β.val) := by
  rw [Finset.sum_comm, MvPolynomial.coeff_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hentry (α : HomMI d) :
      M_half (⟨α.val, by rw [α.property]; omega⟩, m) (⟨β.val, by rw [β.property]; omega⟩, c) =
      (miFact β.val : ZMod 19) *
        ∑ i : Fin 4, if β.val = α.val + unitMI i then B0_19 (symId i m) c else 0 := by
    simp only [M_half, Matrix.mul_diagonal, M_19, M_alg, Matrix.of_apply]
    have hnotle : ¬(∀ k : Fin 4, β.val k ≤ α.val k) := fun hle => by
      have := miDeg_le_of_le hle; rw [α.property, β.property] at this; omega
    simp only [hnotle, ↓reduceIte, zero_add, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases heq : β.val = α.val + unitMI i
    · have hcond : 1 ≤ β.val i ∧ ∀ k : Fin 4, (β.val - unitMI i) k ≤ α.val k := by
        rw [heq]; refine ⟨by simp [unitMI], fun k => ?_⟩
        simp only [Pi.sub_apply, Pi.add_apply]; omega
      have hsub : β.val - unitMI i = α.val := by
        rw [heq]; funext k; simp only [Pi.sub_apply, Pi.add_apply]; omega
      have hzero : α.val - (β.val - unitMI i) = 0 := by rw [hsub]; funext k; simp
      have hmf0 : miFall α.val 0 = 1 := by unfold miFall; simp
      simp only [hcond, hzero, hmf0, Nat.cast_one, one_mul]
      simp only [heq, ↓reduceIte]
      rw [mul_comm]; rfl
    · have hnot : ¬(1 ≤ β.val i ∧ ∀ k : Fin 4, (β.val - unitMI i) k ≤ α.val k) := by
        rintro ⟨hi, hle⟩
        apply heq
        have hdeg_sub : miDeg (β.val - unitMI i) = d := by
          have h1 := miDeg_sub_unitMI hi
          rw [β.property] at h1; omega
        have heq_sub : β.val - unitMI i = α.val := by
          have hsum_eq : ∑ k : Fin 4, (α.val k - (β.val - unitMI i) k) = 0 := by
            have := Finset.sum_tsub_distrib (s := Finset.univ) (f := α.val) (g := β.val - unitMI i)
              (fun k _ => hle k)
            have ha := α.property; unfold miDeg at ha hdeg_sub
            omega
          funext k
          have hk0 : α.val k - (β.val - unitMI i) k = 0 := Nat.eq_zero_of_le_zero
            (le_trans (Finset.single_le_sum (f := fun j : Fin 4 => α.val j - (β.val - unitMI i) j)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)) (le_of_eq hsum_eq))
          have := hle k; omega
        funext k; have hk := congrFun heq_sub k
        by_cases hki : k = i
        · subst hki; simp only [Pi.sub_apply, Pi.add_apply, unitMI, ↓reduceIte] at hk ⊢; omega
        · simp only [Pi.sub_apply, Pi.add_apply, unitMI, hki, ↓reduceIte, Nat.sub_zero, add_zero] at hk ⊢; exact hk
      simp only [hnot, heq, ↓reduceIte, zero_mul, mul_zero]
  simp_rw [hentry, ← mul_assoc, mul_comm (r _ m) (miFact β.val : ZMod 19), mul_assoc, ← Finset.mul_sum]
  refine congrArg ((miFact β.val : ZMod 19) * ·) ?_
  unfold polyOfHom P_19 P_poly
  simp only [Matrix.of_apply, Finset.sum_mul, Finset.mul_sum, MvPolynomial.coeff_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [MvPolynomial.X, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.monomial_mul_monomial,
    MvPolynomial.coeff_monomial]
  have hiff : miToFinsupp α.val + Finsupp.single i 1 = miToFinsupp β.val ↔ β.val = α.val + unitMI i := by
    constructor
    · intro h; funext k; have hk := congrFun (congrArg DFunLike.coe h) k
      by_cases hki : k = i <;>
        simp [miToFinsupp_apply, add_apply, unitMI, hki] at hk ⊢ <;> omega
    · intro h; ext k; rw [h]; by_cases hki : k = i <;>
        simp [miToFinsupp_apply, add_apply, unitMI, hki]
  by_cases h : β.val = α.val + unitMI i
  · rw [hiff.mpr h]; simp [h]
  · have hne : miToFinsupp α.val + Finsupp.single i 1 ≠ miToFinsupp β.val := fun he => h (hiff.mp he)
    simp [h, hne.symm]

/-- Exact subprincipal-block row action of `M_half` on row degree `d` and column degree `d`. -/
theorem M_half_subprinc_row_action {d : ℕ} (hd : d ≤ 11)
    (r : HomMI d → Fin 4 → ZMod 19) (β : HomMI d) (c : Fin 3) :
    (∑ α : HomMI d, ∑ m : Fin 4,
      r α m * M_half (⟨α.val, by rw [α.property]; omega⟩, m)
        (⟨β.val, by rw [β.property]; omega⟩, c)) =
    (miFact β.val : ZMod 19) *
      (∑ m : Fin 4,
        (MvPolynomial.C (C0_19 m c) * polyOfHom (fun α : HomMI d => r α m) +
          ∑ b : Fin 4, MvPolynomial.pderiv b (polyOfHom (fun α : HomMI d => r α m)) *
            P1_19 b m c)).coeff (miToFinsupp β.val) := by
  rw [Finset.sum_comm, MvPolynomial.coeff_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hentry (α : HomMI d) :
      M_half (⟨α.val, by rw [α.property]; omega⟩, m) (⟨β.val, by rw [β.property]; omega⟩, c) =
      (miFact β.val : ZMod 19) *
        ((if α = β then C0_19 m c else 0) +
          ∑ i : Fin 4, ∑ b : Fin 4,
            if 1 ≤ β.val i ∧ α.val = (β.val - unitMI i) + unitMI b then
              ((α.val b : ℕ) : ZMod 19) * B1_19 b (symId i m) c
            else 0) := by
    simp only [M_half, Matrix.mul_diagonal, M_19, M_alg, Matrix.of_apply, add_mul, mul_add]
    refine congrArg₂ (· + ·) ?_ ?_
    · by_cases heq : α = β
      · subst heq
        have hle : ∀ k : Fin 4, α.val k ≤ α.val k := fun _ => le_rfl
        have hsub : α.val - α.val = 0 := funext fun k => Nat.sub_self _
        have hmf : miFall α.val 0 = 1 := by unfold miFall; simp
        simp only [hle, ↓reduceIte, hsub, hmf, Nat.cast_one, one_mul]
        rw [mul_comm]; rfl
      · have hnot : ¬(∀ k : Fin 4, β.val k ≤ α.val k) := by
          intro hle; apply heq; apply Subtype.ext
          have hsum_eq : ∑ k : Fin 4, (α.val k - β.val k) = 0 := by
            have := Finset.sum_tsub_distrib (s := Finset.univ) (f := α.val) (g := β.val) (fun k _ => hle k)
            have ha := α.property; have hb := β.property; unfold miDeg at ha hb; omega
          funext k
          have hk0 : α.val k - β.val k = 0 := Nat.eq_zero_of_le_zero
            (le_trans (Finset.single_le_sum (f := fun j : Fin 4 => α.val j - β.val j)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)) (le_of_eq hsum_eq))
          have := hle k; omega
        simp only [hnot, heq, ↓reduceIte, zero_mul, mul_zero]
    · rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      by_cases hcond : 1 ≤ β.val i ∧ ∀ k : Fin 4, (β.val - unitMI i) k ≤ α.val k
      · have hdeg_diff : miDeg (α.val - (β.val - unitMI i)) = 1 := by
          have hsub_deg : miDeg (β.val - unitMI i) + 1 = d := by
            have h1 := miDeg_sub_unitMI hcond.1
            rw [β.property] at h1; exact h1
          have hadd_deg : miDeg (α.val - (β.val - unitMI i)) + miDeg (β.val - unitMI i) = d := by
            have hsum_eq : ∑ k : Fin 4, ((α.val - (β.val - unitMI i)) k + (β.val - unitMI i) k) =
                ∑ k : Fin 4, α.val k :=
              Finset.sum_congr rfl fun k _ => Nat.sub_add_cancel (hcond.2 k)
            have ha : ∑ k : Fin 4, α.val k = d := α.property
            unfold miDeg
            rw [← Finset.sum_add_distrib, hsum_eq, ha]
          omega
        obtain ⟨b₀, hb₀⟩ : ∃ b₀ : Fin 4, α.val - (β.val - unitMI i) = unitMI b₀ := by
          rw [miDeg_eq] at hdeg_diff
          have h0 : (α.val - (β.val - unitMI i)) 0 ≤ 1 := by omega
          have h1 : (α.val - (β.val - unitMI i)) 1 ≤ 1 := by omega
          have h2 : (α.val - (β.val - unitMI i)) 2 ≤ 1 := by omega
          have h3 : (α.val - (β.val - unitMI i)) 3 ≤ 1 := by omega
          interval_cases v0 : (α.val - (β.val - unitMI i)) 0 <;>
          interval_cases v1 : (α.val - (β.val - unitMI i)) 1 <;>
          interval_cases v2 : (α.val - (β.val - unitMI i)) 2 <;>
          interval_cases v3 : (α.val - (β.val - unitMI i)) 3 <;> try omega
          · exact ⟨3, funext fun k => by fin_cases k <;> simp [unitMI, v0, v1, v2, v3]⟩
          · exact ⟨2, funext fun k => by fin_cases k <;> simp [unitMI, v0, v1, v2, v3]⟩
          · exact ⟨1, funext fun k => by fin_cases k <;> simp [unitMI, v0, v1, v2, v3]⟩
          · exact ⟨0, funext fun k => by fin_cases k <;> simp [unitMI, v0, v1, v2, v3]⟩
        have hα_eq : α.val = (β.val - unitMI i) + unitMI b₀ := by
          funext k; have hk := congrFun hb₀ k; have hle := hcond.2 k
          change α.val k - (β.val - unitMI i) k = unitMI b₀ k at hk
          change α.val k = (β.val - unitMI i) k + unitMI b₀ k
          omega
        rw [Finset.sum_eq_single b₀]
        · have hcond' : 1 ≤ β.val i ∧ α.val = (β.val - unitMI i) + unitMI b₀ := ⟨hcond.1, hα_eq⟩
          have hfall : miFall α.val (unitMI b₀) = α.val b₀ := by
            unfold miFall
            rw [Finset.prod_eq_single b₀]
            · simp [unitMI]
            · intro k _ hne; simp [unitMI, hne]
            · intro h; exact (h (Finset.mem_univ _)).elim
          have hif1 : (if 1 ≤ β.val i ∧ ∀ k : Fin 4, (β.val - unitMI i) k ≤ α.val k then
                (miFall α.val (α.val - (β.val - unitMI i)) : ZMod 19) *
                  b_alg 10 16 A0inv_19 (symId i m) c (α.val - (β.val - unitMI i)) else 0) =
              (miFall α.val (α.val - (β.val - unitMI i)) : ZMod 19) *
                b_alg 10 16 A0inv_19 (symId i m) c (α.val - (β.val - unitMI i)) := by
            split_ifs; rfl
          have hif2 : (if 1 ≤ β.val i ∧ α.val = β.val - unitMI i + unitMI b₀ then
                ((α.val b₀ : ℕ) : ZMod 19) * B1_19 b₀ (symId i m) c else 0) =
              ((α.val b₀ : ℕ) : ZMod 19) * B1_19 b₀ (symId i m) c := by
            split_ifs; rfl
          rw [hif1, hif2, hb₀, hfall]
          unfold B1_19; ring
        · intro b _ hne
          have hne_eq : α.val ≠ (β.val - unitMI i) + unitMI b := by
            rw [hα_eq]; intro h
            have hb := congrFun h b
            have hne' : b ≠ b₀ := hne
            simp only [Pi.add_apply, unitMI, ↓reduceIte, hne', add_zero] at hb
            omega
          simp [hne_eq]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · simp only [hcond, ↓reduceIte, zero_mul]
        symm
        refine Finset.sum_eq_zero fun b _ => ?_
        have hnot : ¬(1 ≤ β.val i ∧ α.val = (β.val - unitMI i) + unitMI b) := by
          rintro ⟨hi, heq⟩
          apply hcond; refine ⟨hi, fun k => ?_⟩
          rw [heq]; simp only [Pi.add_apply]; omega
        simp only [hnot, ↓reduceIte, mul_zero]
  simp_rw [hentry, ← mul_assoc, mul_comm (r _ m) (miFact β.val : ZMod 19), mul_assoc, ← Finset.mul_sum]
  refine congrArg ((miFact β.val : ZMod 19) * ·) ?_
  simp_rw [mul_add, Finset.sum_add_distrib, AddMonoidAlgebra.coeff_add, add_apply]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [MvPolynomial.coeff_C_mul, coeff_polyOfHom_eq, Finset.sum_eq_single β]
    · simp [mul_comm]
    · intro α _ hne; simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · rw [MvPolynomial.coeff_sum]
    simp_rw [Finset.mul_sum]
    have hswap : (∑ α : HomMI d, ∑ i : Fin 4, ∑ b : Fin 4,
        r α m * if 1 ≤ β.val i ∧ α.val = β.val - unitMI i + unitMI b then
          ((α.val b : ℕ) : ZMod 19) * B1_19 b (symId i m) c else 0) =
      ∑ b : Fin 4, ∑ i : Fin 4, ∑ α : HomMI d,
        r α m * if 1 ≤ β.val i ∧ α.val = β.val - unitMI i + unitMI b then
          ((α.val b : ℕ) : ZMod 19) * B1_19 b (symId i m) c else 0 := by
      calc (∑ α : HomMI d, ∑ i : Fin 4, ∑ b : Fin 4,
              r α m * if 1 ≤ β.val i ∧ α.val = β.val - unitMI i + unitMI b then
                ((α.val b : ℕ) : ZMod 19) * B1_19 b (symId i m) c else 0)
          = ∑ i : Fin 4, ∑ α : HomMI d, ∑ b : Fin 4,
              r α m * if 1 ≤ β.val i ∧ α.val = β.val - unitMI i + unitMI b then
                ((α.val b : ℕ) : ZMod 19) * B1_19 b (symId i m) c else 0 := Finset.sum_comm
        _ = ∑ i : Fin 4, ∑ b : Fin 4, ∑ α : HomMI d,
              r α m * if 1 ≤ β.val i ∧ α.val = β.val - unitMI i + unitMI b then
                ((α.val b : ℕ) : ZMod 19) * B1_19 b (symId i m) c else 0 :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    rw [hswap]
    refine Finset.sum_congr rfl fun b _ => ?_
    unfold polyOfHom P1_19 P1_poly
    simp only [Matrix.of_apply, map_sum, Finset.sum_mul, Finset.mul_sum, MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [MvPolynomial.pderiv_monomial, MvPolynomial.X, MvPolynomial.C_mul_monomial, mul_one,
      MvPolynomial.monomial_mul_monomial, MvPolynomial.coeff_monomial]
    by_cases hb0 : α.val b = 0
    · have hnot : ¬(1 ≤ β.val i ∧ α.val = β.val - unitMI i + unitMI b) := by
        rintro ⟨_, heq⟩; have := congrFun heq b; simp [unitMI, hb0] at this
      simp [hb0, hnot, miToFinsupp_apply]
    · have hiff : (miToFinsupp α.val - Finsupp.single b 1) + Finsupp.single i 1 = miToFinsupp β.val ↔
          1 ≤ β.val i ∧ α.val = β.val - unitMI i + unitMI b := by
        constructor
        · intro h
          have hi : 1 ≤ β.val i := by
            have := congrFun (congrArg DFunLike.coe h) i
            simp only [add_apply, Finsupp.tsub_apply, miToFinsupp_apply, Finsupp.single_apply, ↓reduceIte] at this
            omega
          refine ⟨hi, funext fun k => ?_⟩
          have hk := congrFun (congrArg DFunLike.coe h) k
          simp only [add_apply, Finsupp.tsub_apply, miToFinsupp_apply, Finsupp.single_apply] at hk
          by_cases hkb : k = b <;> by_cases hki : k = i
          · subst hkb hki; simp [unitMI] at hk ⊢; omega
          · subst hkb; simp [unitMI, hki] at hk ⊢; omega
          · subst hki; simp [unitMI, hkb] at hk ⊢; omega
          · simp [unitMI, hkb, hki] at hk ⊢; omega
        · rintro ⟨hi, heq⟩
          ext k
          have hk := congrFun heq k
          simp only [add_apply, Finsupp.tsub_apply, miToFinsupp_apply, Finsupp.single_apply]
          by_cases hkb : k = b <;> by_cases hki : k = i
          · subst hkb hki; simp [unitMI] at hk ⊢; omega
          · subst hkb; simp [unitMI, hki] at hk ⊢; omega
          · subst hki; simp [unitMI, hkb] at hk ⊢; omega
          · simp [unitMI, hkb, hki] at hk ⊢; omega
      by_cases h : 1 ≤ β.val i ∧ α.val = β.val - unitMI i + unitMI b
      · rw [hiff.mpr h]; simp [h, miToFinsupp_apply]; ring
      · have hne : (miToFinsupp α.val - Finsupp.single b 1) + Finsupp.single i 1 ≠ miToFinsupp β.val :=
          fun he => h (hiff.mp he)
        simp [h, hne.symm]

/-- **Pure-Algebra Principal Kernel Theorem**:
given `Prime (w_19 3)` and `¬ (w_19 3 ∣ w_19 0)`, ANY degree-`d` polynomial quadruple `R`
satisfying `∑ m, R m * P_19 m c = 0` is a homogeneous multiple of `w_19` (and `0` if `d < 3`). -/
theorem ker_P_19_eq_mul_w
    (hw3_prime : Prime (w_19 3)) (hndvd : ¬(w_19 3 ∣ w_19 0))
    {d : ℕ} (R : Fin 4 → MvPolynomial (Fin 4) (ZMod 19))
    (hR_deg : ∀ m, IsDeg d (R m))
    (hker : ∀ c : Fin 3, ∑ m : Fin 4, R m * P_19 m c = 0) :
    (d < 3 → ∀ m, R m = 0) ∧
    (3 ≤ d → ∃ G : MvPolynomial (Fin 4) (ZMod 19), IsDeg (d - 3) G ∧ ∀ m, R m = G * w_19 m) := by
  have hw3_ne : w_19 3 ≠ 0 := hw3_prime.ne_zero
  have hdet_eq : (subP P_19 3).det = -w_19 3 := by
    unfold w_19 w_vec
    have hpow : (-1 : MvPolynomial (Fin 4) (ZMod 19)) ^ (3 : Fin 4).val = -1 := by
      change (-1 : MvPolynomial (Fin 4) (ZMod 19)) ^ 3 = -1; ring
    rw [hpow]; ring
  have hdet_ne : (subP P_19 3).det ≠ 0 := by rw [hdet_eq]; exact neg_ne_zero.mpr hw3_ne
  -- Key cofactor identity via `w_vec_dot_P`: `∑ c, P_19 3 c * adj(subP P_19 3) c j = w_19 (3.succAbove j)`
  have hadj_row3 (j : Fin 3) :
      (∑ c : Fin 3, P_19 3 c * (subP P_19 3).adjugate c j) = w_19 ((3 : Fin 4).succAbove j) := by
    have hmul_w : (∑ c : Fin 3, (∑ i : Fin 3, w_19 ((3 : Fin 4).succAbove i) * subP P_19 3 i c) *
        (subP P_19 3).adjugate c j) =
        ∑ c : Fin 3, (-(w_19 3 * P_19 3 c)) * (subP P_19 3).adjugate c j := by
      refine Finset.sum_congr rfl fun c _ => ?_
      congr 1
      have hw := w_vec_dot_P P_19 c
      rw [Fin.sum_univ_succAbove _ (3 : Fin 4)] at hw
      exact eq_neg_of_add_eq_zero_right (by simpa [subP, add_comm] using hw)
    have hlhs : (∑ c : Fin 3, (∑ i : Fin 3, w_19 ((3 : Fin 4).succAbove i) * subP P_19 3 i c) *
        (subP P_19 3).adjugate c j) = w_19 ((3 : Fin 4).succAbove j) * (subP P_19 3).det := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      have hinner (i : Fin 3) :
          (∑ c : Fin 3, w_19 ((3 : Fin 4).succAbove i) * subP P_19 3 i c * (subP P_19 3).adjugate c j) =
          w_19 ((3 : Fin 4).succAbove i) * ((subP P_19 3 * (subP P_19 3).adjugate) i j) := by
        rw [Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => by ring
      simp_rw [hinner, Matrix.mul_adjugate, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hne; simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hrhs : (∑ c : Fin 3, (-(w_19 3 * P_19 3 c)) * (subP P_19 3).adjugate c j) =
        (subP P_19 3).det * ∑ c : Fin 3, P_19 3 c * (subP P_19 3).adjugate c j := by
      rw [hdet_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => by ring
    rw [hlhs, hrhs, mul_comm (w_19 _)] at hmul_w
    exact (mul_left_cancel₀ hdet_ne hmul_w).symm
  -- Hence `R m * w_19 3 = R 3 * w_19 m` for EVERY `m : Fin 4`!
  have hprop (m : Fin 4) : R m * w_19 3 = R 3 * w_19 m := by
    by_cases hm3 : m = 3
    · subst hm3; ring
    · obtain ⟨j, rfl⟩ : ∃ j : Fin 3, (3 : Fin 4).succAbove j = m := Fin.exists_succAbove_eq hm3
      have hmul_R : (∑ c : Fin 3, (∑ i : Fin 3, R ((3 : Fin 4).succAbove i) * subP P_19 3 i c) *
          (subP P_19 3).adjugate c j) =
          ∑ c : Fin 3, (-(R 3 * P_19 3 c)) * (subP P_19 3).adjugate c j := by
        refine Finset.sum_congr rfl fun c _ => ?_
        congr 1
        have h := hker c
        rw [Fin.sum_univ_succAbove _ (3 : Fin 4)] at h
        exact eq_neg_of_add_eq_zero_right (by simpa [subP, add_comm] using h)
      have hlhs : (∑ c : Fin 3, (∑ i : Fin 3, R ((3 : Fin 4).succAbove i) * subP P_19 3 i c) *
          (subP P_19 3).adjugate c j) = R ((3 : Fin 4).succAbove j) * (subP P_19 3).det := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        have hinner (i : Fin 3) :
            (∑ c : Fin 3, R ((3 : Fin 4).succAbove i) * subP P_19 3 i c * (subP P_19 3).adjugate c j) =
            R ((3 : Fin 4).succAbove i) * ((subP P_19 3 * (subP P_19 3).adjugate) i j) := by
          rw [Matrix.mul_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => by ring
        simp_rw [hinner, Matrix.mul_adjugate, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
          mul_ite, mul_one, mul_zero]
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hne; simp [hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hrhs : (∑ c : Fin 3, (-(R 3 * P_19 3 c)) * (subP P_19 3).adjugate c j) =
          -(R 3 * w_19 ((3 : Fin 4).succAbove j)) := by
        rw [← hadj_row3 j, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun c _ => by ring
      rw [hlhs, hrhs, hdet_eq] at hmul_R
      have : -(R ((3 : Fin 4).succAbove j) * w_19 3) = -(R 3 * w_19 ((3 : Fin 4).succAbove j)) := by
        simpa [mul_neg] using hmul_R
      exact neg_inj.mp this
  -- Use `Prime (w_19 3)` and `¬(w_19 3 ∣ w_19 0)` to deduce `w_19 3 ∣ R 3`!
  have hdvd_R3 : w_19 3 ∣ R 3 := by
    have hdvd_prod : w_19 3 ∣ R 3 * w_19 0 := ⟨R 0, by rw [← hprop 0, mul_comm]⟩
    exact (hw3_prime.dvd_or_dvd hdvd_prod).resolve_right hndvd
  obtain ⟨G, hG_eq⟩ := hdvd_R3
  have hRm_eq (m : Fin 4) : R m = G * w_19 m := by
    have h := hprop m
    rw [hG_eq] at h
    have h' : R m * w_19 3 = (G * w_19 m) * w_19 3 := by rw [h]; ring
    exact mul_right_cancel₀ hw3_ne h'
  constructor
  · intro hd3
    have hG0 : G = 0 := by
      by_contra hGne
      have hR3_ne : R 3 ≠ 0 := by rw [hG_eq]; exact mul_ne_zero hw3_ne hGne
      obtain ⟨d1, d2, hsum, hw', _⟩ := isDeg_of_mul_eq (hR_deg 3) hR3_ne hG_eq
      obtain ⟨γ, hγ⟩ := MvPolynomial.support_nonempty.mpr hw3_ne
      have hd1 : d1 = 3 := (hw' γ (MvPolynomial.mem_support_iff.mp hγ)).symm.trans
        (isDeg_w_19 3 γ (MvPolynomial.mem_support_iff.mp hγ))
      omega
    intro m; rw [hRm_eq m, hG0, zero_mul]
  · intro hd3
    refine ⟨G, ?_, hRm_eq⟩
    by_cases hG0 : G = 0
    · subst hG0; exact isDeg_zero _
    · have hR3_ne : R 3 ≠ 0 := by rw [hG_eq]; exact mul_ne_zero hw3_ne hG0
      obtain ⟨d1, d2, hsum, hw', hG'⟩ := isDeg_of_mul_eq (hR_deg 3) hR3_ne hG_eq
      obtain ⟨γ, hγ⟩ := MvPolynomial.support_nonempty.mpr hw3_ne
      have hd1 : d1 = 3 := (hw' γ (MvPolynomial.mem_support_iff.mp hγ)).symm.trans
        (isDeg_w_19 3 γ (MvPolynomial.mem_support_iff.mp hγ))
      have hd2 : d2 = d - 3 := by omega
      rwa [← hd2]

/-- **Pure-Algebra Full Row Rank of `Piv_{d+1}`** (for ALL `d ≤ 11`!):
if `r : HomMI d → Fin 4 → ZMod 19` is supported outside `{(α, 3) | α 0 ≥ 3}` and vanishes on
column degree `d + 1` of `M_half`, then `r = 0`. -/
theorem piv_19_full_row_rank
    (hw3_prime : Prime (w_19 3)) (hndvd : ¬(w_19 3 ∣ w_19 0))
    (hw3_c3 : (w_19 3).coeff (miToFinsupp ![3, 0, 0, 0]) ≠ 0)
    {d : ℕ} (hd : d ≤ 11) (r : HomMI d → Fin 4 → ZMod 19)
    (hsupp : ∀ α : HomMI d, 3 ≤ α.val 0 → r α 3 = 0)
    (hker : ∀ (β : HomMI (d + 1)) (c : Fin 3),
      (∑ α : HomMI d, ∑ m : Fin 4,
        r α m * M_half (⟨α.val, by rw [α.property]; omega⟩, m)
          (⟨β.val, by rw [β.property]; omega⟩, c)) = 0) :
    ∀ α m, r α m = 0 := by
  let R : Fin 4 → MvPolynomial (Fin 4) (ZMod 19) := fun m => polyOfHom (fun α : HomMI d => r α m)
  have hR_ker (c : Fin 3) : ∑ m : Fin 4, R m * P_19 m c = 0 := by
    ext γ
    by_cases hγ : miDeg (fun i => γ i) = d + 1
    · let β : HomMI (d + 1) := ⟨fun i => γ i, hγ⟩
      have hβ : miToFinsupp β.val = γ := by ext i; rfl
      rw [← hβ]
      have h := hker β c
      rw [M_half_princ_row_action hd] at h
      exact (mul_eq_zero.mp h).resolve_left (miFact_ne_zero_z19 (by rw [β.property]; omega))
    · have hdeg : IsDeg (d + 1) (∑ m : Fin 4, R m * P_19 m c) :=
        isDeg_sum Finset.univ _ fun m _ => isDeg_mul (isDeg_polyOfHom _) (isDeg_P_poly _ m c)
      by_contra hne; exact hγ (hdeg γ hne)
  obtain ⟨hsmall, hbig⟩ := ker_P_19_eq_mul_w hw3_prime hndvd R (fun _ => isDeg_polyOfHom _) hR_ker
  by_cases hd3 : d < 3
  · intro α m
    have h0 := congrArg (fun p : MvPolynomial (Fin 4) (ZMod 19) => p.coeff (miToFinsupp α.val)) (hsmall hd3 m)
    simpa [R, coeff_polyOfHom_eq] using h0
  · obtain ⟨G, hG_deg, hRm⟩ := hbig (by omega)
    have hG0 : G = 0 := by
      by_contra hGne
      have hne_supp : G.support.Nonempty := MvPolynomial.support_nonempty.mpr hGne
      let S0 : Finset ℕ := G.support.image fun γ : Fin 4 →₀ ℕ => γ 0
      have hS0_ne : S0.Nonempty := hne_supp.image _
      obtain ⟨γ, hγ_mem, hγ0⟩ := Finset.mem_image.mp (Finset.max'_mem S0 hS0_ne)
      have hγ_nz : G.coeff γ ≠ 0 := MvPolynomial.mem_support_iff.mp hγ_mem
      let e3 : Fin 4 →₀ ℕ := miToFinsupp ![3, 0, 0, 0]
      have hdeg_sum : miDeg (fun i => (γ + e3) i) = d := by
        have hg := hG_deg γ hγ_nz
        unfold miDeg at hg ⊢
        rw [Fin.sum_univ_four] at hg ⊢
        simp only [add_apply, e3, miToFinsupp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, add_zero]
        omega
      -- Coefficient of `G * w_19 3` at `γ + e3` equals `G.coeff γ * (w_19 3).coeff e3 ≠ 0`!
      have hcoeff_prod : (G * w_19 3).coeff (γ + e3) = G.coeff γ * (w_19 3).coeff e3 := by
        rw [MvPolynomial.coeff_mul, Finset.sum_eq_single (γ, e3)]
        · intro p hp hne
          have hadd := Finset.mem_antidiagonal.mp hp
          by_cases h1 : G.coeff p.1 = 0
          · simp [h1]
          · by_cases h2 : (w_19 3).coeff p.2 = 0
            · simp [h2]
            · exfalso
              have hp1_le : p.1 0 ≤ γ 0 := by
                rw [hγ0]
                exact Finset.le_max' S0 _ (Finset.mem_image_of_mem _ (MvPolynomial.mem_support_iff.mpr h1))
              have hp2_deg : miDeg (fun i => p.2 i) = 3 := isDeg_w_19 3 p.2 h2
              rw [miDeg_eq] at hp2_deg
              have h0_eq := congrFun (congrArg DFunLike.coe hadd) 0
              simp only [add_apply, e3, miToFinsupp_apply, Matrix.cons_val_zero] at h0_eq
              have hp2_0 : p.2 0 = 3 := by omega
              have hp2_eq : p.2 = e3 := by
                ext i; fin_cases i <;> simp [e3, miToFinsupp_apply] <;> omega
              have hp1_eq : p.1 = γ := by
                ext i; have hi := congrFun (congrArg DFunLike.coe hadd) i
                rw [hp2_eq] at hi; simp only [add_apply] at hi; omega
              exact hne (Prod.ext hp1_eq hp2_eq)
        · intro h; exact (h (Finset.mem_antidiagonal.mpr rfl)).elim
      let α : HomMI d := ⟨fun i => (γ + e3) i, hdeg_sum⟩
      have hα_fs : miToFinsupp α.val = γ + e3 := by ext i; rfl
      have hα0 : 3 ≤ α.val 0 := by
        show 3 ≤ (γ + e3) 0; simp [e3, miToFinsupp_apply]
      have h0 : (G * w_19 3).coeff (γ + e3) = 0 := by
        rw [← hRm 3, ← hα_fs, coeff_polyOfHom_eq]
        exact hsupp α hα0
      rw [hcoeff_prod] at h0
      exact mul_ne_zero hγ_nz hw3_c3 h0
    intro α m
    have h0 := congrArg (fun p : MvPolynomial (Fin 4) (ZMod 19) => p.coeff (miToFinsupp α.val)) (hRm m)
    simpa [R, hG0, coeff_polyOfHom_eq] using h0

end PrincipalAndSubprincipal

/-! ### 4. First & Second Syzygies (`syz1Vec`, `syz2Vec`) and Vanishing Theorems -/

section Syzygies

/-- First syzygy row-combination vector `syz1Vec D γ : RowIdx → ZMod 19` (supported in row deg `D`). -/
noncomputable def syz1Vec (D : ℕ) (γ : HomMI (D - 3)) : RowIdx → ZMod 19 := fun row =>
  if miDeg row.1.val = D then
    (MvPolynomial.monomial (miToFinsupp γ.val) (1 : ZMod 19) * w_19 row.2).coeff
      (miToFinsupp row.1.val)
  else 0

lemma syz1Vec_support_le (D : ℕ) (γ : HomMI (D - 3)) (row : RowIdx)
    (h : D < miDeg row.1.val) : syz1Vec D γ row = 0 := by
  simp [syz1Vec, show miDeg row.1.val ≠ D by omega]

lemma syz1Vec_vanishes_hi {D : ℕ} (hD3 : 3 ≤ D) (hD11 : D ≤ 11) (γ : HomMI (D - 3))
    (col : ColIdx) (hcol : D + 1 ≤ miDeg col.1.val) :
    (syz1Vec D γ ᵥ* M_half) col = 0 := by
  simp only [Matrix.vecMul, dotProduct]
  by_cases hgt : D + 1 < miDeg col.1.val
  · refine Finset.sum_eq_zero fun row _ => ?_
    by_cases hr : miDeg row.1.val = D
    · rw [M_half_row_lt_col_zero row col (by omega), mul_zero]
    · simp [syz1Vec, hr]
  · have hdeg_col : miDeg col.1.val = D + 1 := by omega
    let β : HomMI (D + 1) := ⟨col.1.val, hdeg_col⟩
    have hcol_eq : col = (⟨β.val, by rw [β.property]; omega⟩, col.2) := by
      cases col; rfl
    rw [hcol_eq]
    rw [sum_rowIdx_of_deg hD11 _ (fun row hne => by simp [syz1Vec, hne])]
    let r : HomMI D → Fin 4 → ZMod 19 := fun α m =>
      (MvPolynomial.monomial (miToFinsupp γ.val) (1 : ZMod 19) * w_19 m).coeff (miToFinsupp α.val)
    have hrew :
        (∑ α : HomMI D, ∑ m : Fin 4,
          syz1Vec D γ (⟨α.val, by rw [α.property]; omega⟩, m) *
            M_half (⟨α.val, by rw [α.property]; omega⟩, m) (⟨β.val, by rw [β.property]; omega⟩, col.2)) =
        ∑ α : HomMI D, ∑ m : Fin 4,
          r α m * M_half (⟨α.val, by rw [α.property]; omega⟩, m)
            (⟨β.val, by rw [β.property]; omega⟩, col.2) :=
      Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun m _ => by
        simp only [syz1Vec, α.property, ↓reduceIte, r]
    rw [hrew, M_half_princ_row_action hD11]
    have hpoly (m : Fin 4) : polyOfHom (fun α : HomMI D => r α m) =
        MvPolynomial.monomial (miToFinsupp γ.val) (1 : ZMod 19) * w_19 m := by
      have hdeg : IsDeg D (MvPolynomial.monomial (miToFinsupp γ.val) (1 : ZMod 19) * w_19 m) := by
        have h1 := isDeg_mul (isDeg_monomial (K := ZMod 19) γ.val 1) (isDeg_w_19 m)
        have h2 : miDeg γ.val + 3 = D := by rw [γ.property]; omega
        rwa [h2] at h1
      exact polyOfHom_homOfPoly hdeg
    simp_rw [hpoly]
    have hsum0 : (∑ m : Fin 4, MvPolynomial.monomial (miToFinsupp γ.val) (1 : ZMod 19) * w_19 m * P_19 m col.2) = 0 := by
      have hfac : (∑ m : Fin 4, MvPolynomial.monomial (miToFinsupp γ.val) (1 : ZMod 19) * w_19 m * P_19 m col.2) =
          MvPolynomial.monomial (miToFinsupp γ.val) (1 : ZMod 19) * ∑ m : Fin 4, w_19 m * P_19 m col.2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
      rw [hfac, w_vec_dot_P P_19 col.2, mul_zero]
    rw [hsum0, AddMonoidAlgebra.coeff_zero, zero_apply, mul_zero]

/-- Fixed `Phi0` (deg 5) and `PhiB` (deg 6) syzygy identities guaranteeing `syz2Vec` vanishes on `cols (k + 1)`. -/
def ValidPhiSyz2 (Phi0 : Fin 4 → Fin 4 → MvPolynomial (Fin 4) (ZMod 19))
    (PhiB : Fin 4 → Fin 4 → Fin 4 → MvPolynomial (Fin 4) (ZMod 19)) : Prop :=
  (∀ kk m, IsDeg 5 (Phi0 kk m)) ∧
  (∀ b kk m, IsDeg 6 (PhiB b kk m)) ∧
  (∀ kk : Fin 4, ∀ c : Fin 3,
    (∑ m : Fin 4, Phi0 kk m * P_19 m c) +
    (∑ m : Fin 4, MvPolynomial.C (C0_19 m c) * w_19 kk * w_19 m) +
    (∑ m : Fin 4, ∑ b : Fin 4, MvPolynomial.pderiv b (w_19 kk) * P1_19 b m c * w_19 m) +
    (∑ m : Fin 4, ∑ b : Fin 4, MvPolynomial.pderiv b (w_19 m) * P1_19 b m c * w_19 kk) = 0) ∧
  (∀ b kk : Fin 4, ∀ c : Fin 3,
    (∑ m : Fin 4, PhiB b kk m * P_19 m c) +
    (∑ m : Fin 4, w_19 kk * P1_19 b m c * w_19 m) = 0)

/-- Second syzygy row-combination vector `syz2Vec k Phi0 PhiB (kk, γ)` supported in row degrees `k` and `k + 1`. -/
noncomputable def syz2Vec (k : ℕ)
    (Phi0 : Fin 4 → Fin 4 → MvPolynomial (Fin 4) (ZMod 19))
    (PhiB : Fin 4 → Fin 4 → Fin 4 → MvPolynomial (Fin 4) (ZMod 19))
    (kk : Fin 4) (γ : HomMI (k - 5)) : RowIdx → ZMod 19 := fun row =>
  let g : MvPolynomial (Fin 4) (ZMod 19) := MvPolynomial.monomial (miToFinsupp γ.val) 1
  if miDeg row.1.val = k then
    (g * Phi0 kk row.2 + ∑ b : Fin 4, MvPolynomial.pderiv b g * PhiB b kk row.2).coeff
      (miToFinsupp row.1.val)
  else if miDeg row.1.val = k + 1 then
    (g * w_19 kk * w_19 row.2).coeff (miToFinsupp row.1.val)
  else 0

lemma syz2Vec_support_le (k : ℕ) (Phi0 PhiB) (kk : Fin 4) (γ : HomMI (k - 5))
    (row : RowIdx) (h : k + 1 < miDeg row.1.val) :
    syz2Vec k Phi0 PhiB kk γ row = 0 := by
  simp [syz2Vec, show miDeg row.1.val ≠ k by omega, show miDeg row.1.val ≠ k + 1 by omega]

lemma syz2Vec_vanishes_hi {k : ℕ} (hk5 : 5 ≤ k) (hk10 : k ≤ 10)
    {Phi0 : Fin 4 → Fin 4 → MvPolynomial (Fin 4) (ZMod 19)}
    {PhiB : Fin 4 → Fin 4 → Fin 4 → MvPolynomial (Fin 4) (ZMod 19)}
    (hPhi : ValidPhiSyz2 Phi0 PhiB) (kk : Fin 4) (γ : HomMI (k - 5))
    (col : ColIdx) (hcol : k + 1 ≤ miDeg col.1.val) :
    (syz2Vec k Phi0 PhiB kk γ ᵥ* M_half) col = 0 := by
  simp only [Matrix.vecMul, dotProduct]
  let g : MvPolynomial (Fin 4) (ZMod 19) := MvPolynomial.monomial (miToFinsupp γ.val) 1
  have hg_deg : IsDeg (k - 5) g := by
    have h := isDeg_monomial (K := ZMod 19) γ.val 1
    rwa [γ.property] at h
  have halpha_deg (m : Fin 4) :
      IsDeg k (g * Phi0 kk m + ∑ b : Fin 4, MvPolynomial.pderiv b g * PhiB b kk m) := by
    refine isDeg_add ?_ (isDeg_sum Finset.univ _ fun b _ => ?_)
    · have h := isDeg_mul hg_deg (hPhi.1 kk m)
      rwa [show k - 5 + 5 = k by omega] at h
    · by_cases hk5' : k = 5
      · have hpd0 : MvPolynomial.pderiv b g = 0 := by
          have hg0 : γ.val = 0 := funext fun i => by
            have := Finset.single_le_sum (f := γ.val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
            have hd := γ.property; unfold miDeg at hd; simp only [Pi.zero_apply]; omega
          simp [g, hg0, miToFinsupp_zero]
        rw [hpd0, zero_mul]; exact isDeg_zero k
      · have hpd : IsDeg (k - 6) (MvPolynomial.pderiv b g) := by
          have h1 : IsDeg ((k - 6) + 1) g := by rwa [show k - 6 + 1 = k - 5 by omega]
          exact isDeg_pderiv b h1
        have h := isDeg_mul hpd (hPhi.2.1 b kk m)
        rwa [show k - 6 + 6 = k by omega] at h
  have hbeta_deg (m : Fin 4) : IsDeg (k + 1) (g * w_19 kk * w_19 m) := by
    have h := isDeg_mul (isDeg_mul hg_deg (isDeg_w_19 kk)) (isDeg_w_19 m)
    rwa [show k - 5 + 3 + 3 = k + 1 by omega] at h
  by_cases hgt2 : k + 2 < miDeg col.1.val
  · refine Finset.sum_eq_zero fun row _ => ?_
    by_cases hr1 : miDeg row.1.val = k
    · rw [M_half_row_lt_col_zero row col (by omega), mul_zero]
    · by_cases hr2 : miDeg row.1.val = k + 1
      · rw [M_half_row_lt_col_zero row col (by omega), mul_zero]
      · simp [syz2Vec, hr1, hr2]
  · by_cases hdeg2 : miDeg col.1.val = k + 2
    · -- Column degree `k + 2`: only row degree `k + 1` contributes (via `P_{k+2}`), killed by `w_vec_dot_P`!
      let β : HomMI (k + 2) := ⟨col.1.val, hdeg2⟩
      have hcol_eq : col = (⟨β.val, by rw [β.property]; omega⟩, col.2) := by cases col; rfl
      rw [hcol_eq]
      rw [sum_rowIdx_of_deg (D := k + 1) (by omega) _ (fun row hne => by
        by_cases hr1 : miDeg row.1.val = k
        · rw [M_half_row_lt_col_zero row _ (by rw [β.property]; omega), mul_zero]
        · simp [syz2Vec, hr1, hne])]
      let r : HomMI (k + 1) → Fin 4 → ZMod 19 := fun α m =>
        (g * w_19 kk * w_19 m).coeff (miToFinsupp α.val)
      have hrew :
          (∑ α : HomMI (k + 1), ∑ m : Fin 4,
            syz2Vec k Phi0 PhiB kk γ (⟨α.val, by rw [α.property]; omega⟩, m) *
              M_half (⟨α.val, by rw [α.property]; omega⟩, m) (⟨β.val, by rw [β.property]; omega⟩, col.2)) =
          ∑ α : HomMI (k + 1), ∑ m : Fin 4,
            r α m * M_half (⟨α.val, by rw [α.property]; omega⟩, m)
              (⟨β.val, by rw [β.property]; omega⟩, col.2) :=
        Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun m _ => by
          simp only [syz2Vec, α.property, show k + 1 ≠ k by omega, ↓reduceIte, r, g]
      rw [hrew, M_half_princ_row_action (by omega)]
      have hpoly (m : Fin 4) : polyOfHom (fun α : HomMI (k + 1) => r α m) = g * w_19 kk * w_19 m :=
        polyOfHom_homOfPoly (hbeta_deg m)
      simp_rw [hpoly]
      have hsum0 : (∑ m : Fin 4, g * w_19 kk * w_19 m * P_19 m col.2) = 0 := by
        have hfac : (∑ m : Fin 4, g * w_19 kk * w_19 m * P_19 m col.2) =
            (g * w_19 kk) * ∑ m : Fin 4, w_19 m * P_19 m col.2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
        rw [hfac, w_vec_dot_P P_19 col.2, mul_zero]
      rw [hsum0, AddMonoidAlgebra.coeff_zero, zero_apply, mul_zero]
    · -- Column degree `k + 1`: row degree `k` (principal) + row degree `k + 1` (subprincipal) cancel by `hPhi`!
      have hdeg1 : miDeg col.1.val = k + 1 := by omega
      let β : HomMI (k + 1) := ⟨col.1.val, hdeg1⟩
      have hcol_eq : col = (⟨β.val, by rw [β.property]; omega⟩, col.2) := by cases col; rfl
      rw [hcol_eq]
      rw [sum_rowIdx_of_deg_pair (k := k) (by omega) _ (fun row hne1 hne2 => by simp [syz2Vec, hne1, hne2])]
      let rA : HomMI k → Fin 4 → ZMod 19 := fun α m =>
        (g * Phi0 kk m + ∑ b : Fin 4, MvPolynomial.pderiv b g * PhiB b kk m).coeff (miToFinsupp α.val)
      let rB : HomMI (k + 1) → Fin 4 → ZMod 19 := fun α m =>
        (g * w_19 kk * w_19 m).coeff (miToFinsupp α.val)
      have hSk : (∑ α : HomMI k, ∑ m : Fin 4,
            syz2Vec k Phi0 PhiB kk γ (⟨α.val, by rw [α.property]; omega⟩, m) *
              M_half (⟨α.val, by rw [α.property]; omega⟩, m) (⟨β.val, by rw [β.property]; omega⟩, col.2)) =
          ∑ α : HomMI k, ∑ m : Fin 4,
            rA α m * M_half (⟨α.val, by rw [α.property]; omega⟩, m)
              (⟨β.val, by rw [β.property]; omega⟩, col.2) :=
        Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun m _ => by
          simp only [syz2Vec, α.property, ↓reduceIte, rA, g]
      have hSk1 : (∑ α : HomMI (k + 1), ∑ m : Fin 4,
            syz2Vec k Phi0 PhiB kk γ (⟨α.val, by rw [α.property]; omega⟩, m) *
              M_half (⟨α.val, by rw [α.property]; omega⟩, m) (⟨β.val, by rw [β.property]; omega⟩, col.2)) =
          ∑ α : HomMI (k + 1), ∑ m : Fin 4,
            rB α m * M_half (⟨α.val, by rw [α.property]; omega⟩, m)
              (⟨β.val, by rw [β.property]; omega⟩, col.2) :=
        Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun m _ => by
          simp only [syz2Vec, α.property, show k + 1 ≠ k by omega, ↓reduceIte, rB, g]
      rw [hSk, hSk1, M_half_princ_row_action (by omega), M_half_subprinc_row_action (by omega),
        ← mul_add, ← add_apply, ← AddMonoidAlgebra.coeff_add]
      have hpA (m : Fin 4) : polyOfHom (fun α : HomMI k => rA α m) =
          g * Phi0 kk m + ∑ b : Fin 4, MvPolynomial.pderiv b g * PhiB b kk m :=
        polyOfHom_homOfPoly (halpha_deg m)
      have hpB (m : Fin 4) : polyOfHom (fun α : HomMI (k + 1) => rB α m) = g * w_19 kk * w_19 m :=
        polyOfHom_homOfPoly (hbeta_deg m)
      simp_rw [hpA, hpB]
      have hzero_poly :
          (∑ m : Fin 4, (g * Phi0 kk m + ∑ b : Fin 4, MvPolynomial.pderiv b g * PhiB b kk m) * P_19 m col.2) +
          (∑ m : Fin 4, (MvPolynomial.C (C0_19 m col.2) * (g * w_19 kk * w_19 m) +
            ∑ b : Fin 4, MvPolynomial.pderiv b (g * w_19 kk * w_19 m) * P1_19 b m col.2)) = 0 := by
        have hleib (m b : Fin 4) :
            MvPolynomial.pderiv b (g * w_19 kk * w_19 m) =
              MvPolynomial.pderiv b g * w_19 kk * w_19 m +
              g * MvPolynomial.pderiv b (w_19 kk) * w_19 m +
              g * w_19 kk * MvPolynomial.pderiv b (w_19 m) := by
          simp only [Derivation.leibniz, smul_eq_mul]; ring
        simp_rw [hleib]
        have hgroup :
            (∑ m : Fin 4, (g * Phi0 kk m + ∑ b : Fin 4, MvPolynomial.pderiv b g * PhiB b kk m) * P_19 m col.2) +
            (∑ m : Fin 4, (MvPolynomial.C (C0_19 m col.2) * (g * w_19 kk * w_19 m) +
              ∑ b : Fin 4, (MvPolynomial.pderiv b g * w_19 kk * w_19 m +
                g * MvPolynomial.pderiv b (w_19 kk) * w_19 m +
                g * w_19 kk * MvPolynomial.pderiv b (w_19 m)) * P1_19 b m col.2)) =
            g * ((∑ m : Fin 4, Phi0 kk m * P_19 m col.2) +
              (∑ m : Fin 4, MvPolynomial.C (C0_19 m col.2) * w_19 kk * w_19 m) +
              (∑ m : Fin 4, ∑ b : Fin 4, MvPolynomial.pderiv b (w_19 kk) * P1_19 b m col.2 * w_19 m) +
              (∑ m : Fin 4, ∑ b : Fin 4, MvPolynomial.pderiv b (w_19 m) * P1_19 b m col.2 * w_19 kk)) +
            ∑ b : Fin 4, MvPolynomial.pderiv b g *
              ((∑ m : Fin 4, PhiB b kk m * P_19 m col.2) +
               (∑ m : Fin 4, w_19 kk * P1_19 b m col.2 * w_19 m)) := by
          simp only [add_mul, mul_add, Finset.sum_mul, Finset.mul_sum, Finset.sum_add_distrib]
          have hsw1 : (∑ m : Fin 4, ∑ b : Fin 4, MvPolynomial.pderiv b g * PhiB b kk m * P_19 m col.2) =
              ∑ b : Fin 4, ∑ m : Fin 4, MvPolynomial.pderiv b g * (PhiB b kk m * P_19 m col.2) := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun m _ => by ring
          have hsw2 : (∑ m : Fin 4, ∑ b : Fin 4, MvPolynomial.pderiv b g * w_19 kk * w_19 m * P1_19 b m col.2) =
              ∑ b : Fin 4, ∑ m : Fin 4, MvPolynomial.pderiv b g * (w_19 kk * P1_19 b m col.2 * w_19 m) := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun m _ => by ring
          have ha1 : (∑ m : Fin 4, g * Phi0 kk m * P_19 m col.2) =
              ∑ m : Fin 4, g * (Phi0 kk m * P_19 m col.2) :=
            Finset.sum_congr rfl fun m _ => by ring
          have ha2 : (∑ m : Fin 4, MvPolynomial.C (C0_19 m col.2) * (g * w_19 kk * w_19 m)) =
              ∑ m : Fin 4, g * (MvPolynomial.C (C0_19 m col.2) * w_19 kk * w_19 m) :=
            Finset.sum_congr rfl fun m _ => by ring
          have ha3 : (∑ m : Fin 4, ∑ b : Fin 4, g * MvPolynomial.pderiv b (w_19 kk) * w_19 m * P1_19 b m col.2) =
              ∑ m : Fin 4, ∑ b : Fin 4, g * (MvPolynomial.pderiv b (w_19 kk) * P1_19 b m col.2 * w_19 m) :=
            Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun b _ => by ring
          have ha4 : (∑ m : Fin 4, ∑ b : Fin 4, g * w_19 kk * MvPolynomial.pderiv b (w_19 m) * P1_19 b m col.2) =
              ∑ m : Fin 4, ∑ b : Fin 4, g * (MvPolynomial.pderiv b (w_19 m) * P1_19 b m col.2 * w_19 kk) :=
            Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun b _ => by ring
          rw [hsw1, hsw2, ha1, ha2, ha3, ha4]
          abel
        rw [hgroup, hPhi.2.2.1 kk col.2, mul_zero, zero_add]
        exact Finset.sum_eq_zero fun b _ => by rw [hPhi.2.2.2 b kk col.2, mul_zero]
      rw [hzero_poly, AddMonoidAlgebra.coeff_zero, zero_apply, mul_zero]

end Syzygies

/-! ### 5. Universal Telescoping Induction & Rank-5364 Theorem -/

section Telescoping

lemma sum_rowLt_of_deg {M : Type*} [AddCommMonoid M] {D : ℕ} (hD : D ≤ 11) (hD1 : 1 ≤ D)
    (f : { r : RowIdx // miDeg r.1.val < D } → M)
    (hf : ∀ r : { r : RowIdx // miDeg r.1.val < D }, miDeg r.val.1.val ≠ D - 1 → f r = 0) :
    (∑ r : { r : RowIdx // miDeg r.1.val < D }, f r) =
      ∑ α : HomMI (D - 1), ∑ m : Fin 4,
        f ⟨(⟨α.val, by rw [α.property]; omega⟩, m), by dsimp; rw [α.property]; omega⟩ := by
  let emb : HomMI (D - 1) × Fin 4 → { r : RowIdx // miDeg r.1.val < D } :=
    fun p => ⟨(⟨p.1.val, by rw [p.1.property]; omega⟩, p.2), by dsimp; rw [p.1.property]; omega⟩
  have hinj : Function.Injective emb := fun a b h => by
    have hv := congrArg Subtype.val h
    have hp := Prod.mk.inj hv
    exact Prod.ext (Subtype.ext (congrArg (fun x : LeMI 11 => x.val) hp.1)) hp.2
  rw [← Finset.sum_subset (s₁ := Finset.univ.image emb) (Finset.subset_univ _)]
  · rw [Finset.sum_image (fun a _ b _ h => hinj h), Fintype.sum_prod_type]
  · intro r _ hnot
    apply hf r
    intro hdeg
    apply hnot
    refine Finset.mem_image.mpr ⟨(⟨r.val.1.val, hdeg⟩, r.val.2), Finset.mem_univ _, ?_⟩
    rcases r with ⟨⟨⟨v, hv⟩, m⟩, hr⟩; rfl

/-- `FullRowRank D` asserts that all rows of `M_half` of degree `≤ D` are linearly independent. -/
def FullRowRank (D : ℕ) : Prop :=
  ∀ f : RowIdx → ZMod 19, (∀ r, D < miDeg r.1.val → f r = 0) → f ᵥ* M_half = 0 → f = 0

/-- Pivot row indices at degree `D`: `(α, m)` with `m ≠ 3 ∨ α 0 < 3`. -/
abbrev PivIdx (D : ℕ) := { p : HomMI D × Fin 4 // p.2 ≠ 3 ∨ p.1.val 0 < 3 }

/-- Disjoint union of the 5 telescoping row families at degree `D`. -/
abbrev TeleIdx (D e1 e2 e3 : ℕ) :=
  { r : RowIdx // miDeg r.1.val < D } ⊕ PivIdx D ⊕ Fin e1 ⊕ Fin e2 ⊕ Fin e3

/-- **Universal Telescoping Linear-Independence Step** (works for EVERY `D = 0..11`!):
combines `FullRowRank (D - 1)`, `Piv_{D+1}`, `syz1_sel[D]` (`K1`), `syz2_sel[D-1]` (`K2`),
and `nonpiv_sel[D]` (`K3`) into a linearly independent family inside `range M_halfᵀ.mulVecLin`
supported on rows of degree `≤ D`. -/
theorem telescope_linearIndependent
    (hw3_prime : Prime (w_19 3)) (hndvd : ¬(w_19 3 ∣ w_19 0))
    (hw3_c3 : (w_19 3).coeff (miToFinsupp ![3, 0, 0, 0]) ≠ 0)
    {Phi0 : Fin 4 → Fin 4 → MvPolynomial (Fin 4) (ZMod 19)}
    {PhiB : Fin 4 → Fin 4 → Fin 4 → MvPolynomial (Fin 4) (ZMod 19)}
    (hPhi : ValidPhiSyz2 Phi0 PhiB)
    {D e1 e2 e3 : ℕ} (hD : D ≤ 11)
    (hIH : ∀ f : RowIdx → ZMod 19, (∀ r, D ≤ miDeg r.1.val → f r = 0) → f ᵥ* M_half = 0 → f = 0)
    (he1_deg : 0 < e1 → 3 ≤ D)
    (he2_deg : 0 < e2 → 6 ≤ D)
    (syz1_sel : Fin e1 → HomMI (D - 3))
    (K1 : Fin e1 → (ColIdx → ZMod 19))
    (hK1_supp : ∀ j col, miDeg col.1.val ≠ D → K1 j col = 0)
    (hK1_lo : ∀ j (row : RowIdx), miDeg row.1.val < D → (M_half *ᵥ K1 j) row = 0)
    (hK1_id : ∀ i j : Fin e1, syz1Vec D (syz1_sel i) ⬝ᵥ (M_half *ᵥ K1 j) = if i = j then 1 else 0)
    (syz2_sel : Fin e2 → Fin 4 × HomMI (D - 1 - 5))
    (K2 : Fin e2 → (ColIdx → ZMod 19))
    (hK2_lo : ∀ j (row : RowIdx), miDeg row.1.val + 1 < D → (M_half *ᵥ K2 j) row = 0)
    (hK2_syz1 : ∀ j (γ : HomMI (D - 1 - 3)), syz1Vec (D - 1) γ ⬝ᵥ (M_half *ᵥ K2 j) = 0)
    (hK2_id : ∀ i j : Fin e2,
      syz2Vec (D - 1) Phi0 PhiB (syz2_sel i).1 (syz2_sel i).2 ⬝ᵥ (M_half *ᵥ K2 j) =
        if i = j then 1 else 0)
    (nonpiv_sel : Fin e3 → HomMI D)
    (K3 : Fin e3 → (ColIdx → ZMod 19))
    (hK3_lo : ∀ j (row : RowIdx), miDeg row.1.val < D → (M_half *ᵥ K3 j) row = 0)
    (hK3_piv : ∀ j (p : PivIdx D),
      (M_half *ᵥ K3 j) (⟨p.val.1.val, by rw [p.val.1.property]; omega⟩, p.val.2) = 0)
    (hK3_syz1 : ∀ j (i : Fin e1), syz1Vec D (syz1_sel i) ⬝ᵥ (M_half *ᵥ K3 j) = 0)
    (hK3_syz2 : ∀ j (i : Fin e2),
      syz2Vec (D - 1) Phi0 PhiB (syz2_sel i).1 (syz2_sel i).2 ⬝ᵥ (M_half *ᵥ K3 j) = 0)
    (hK3_id : ∀ i j : Fin e3,
      (M_half *ᵥ K3 j) (⟨(nonpiv_sel i).val, by rw [(nonpiv_sel i).property]; omega⟩, 3) =
        if i = j then 1 else 0) :
    let R : TeleIdx D e1 e2 e3 → (RowIdx → ZMod 19) := fun t =>
      match t with
      | Sum.inl r => Pi.single r.val 1
      | Sum.inr (Sum.inl p) => Pi.single (⟨p.val.1.val, by rw [p.val.1.property]; omega⟩, p.val.2) 1
      | Sum.inr (Sum.inr (Sum.inl i)) => syz1Vec D (syz1_sel i)
      | Sum.inr (Sum.inr (Sum.inr (Sum.inl i))) =>
          syz2Vec (D - 1) Phi0 PhiB (syz2_sel i).1 (syz2_sel i).2
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr i))) =>
          Pi.single (⟨(nonpiv_sel i).val, by rw [(nonpiv_sel i).property]; omega⟩, 3) 1
    (∀ t (row : RowIdx), D < miDeg row.1.val → R t row = 0) ∧
    LinearIndependent (ZMod 19) (fun t : TeleIdx D e1 e2 e3 => R t ᵥ* M_half) := by
  intro R
  have hR_supp (t : TeleIdx D e1 e2 e3) (row : RowIdx) (hgt : D < miDeg row.1.val) : R t row = 0 := by
    rcases t with r | (p | (i | (i | i)))
    · simp only [R, Pi.single_apply]
      have hne : row ≠ r.val := fun h => by have := r.property; rw [← h] at this; omega
      simp [hne]
    · simp only [R, Pi.single_apply]
      have hne : row ≠ (⟨p.val.1.val, by rw [p.val.1.property]; omega⟩, p.val.2) := fun h => by
        have := p.val.1.property; rw [h] at hgt; dsimp at hgt; omega
      simp [hne]
    · exact syz1Vec_support_le D _ row hgt
    · have hD6 : 6 ≤ D := he2_deg (Fin.pos i)
      exact syz2Vec_support_le (D - 1) Phi0 PhiB _ _ row (by omega)
    · simp only [R, Pi.single_apply]
      have hne : row ≠ (⟨(nonpiv_sel i).val, by rw [(nonpiv_sel i).property]; omega⟩, 3) := fun h => by
        have := (nonpiv_sel i).property; rw [h] at hgt; dsimp at hgt; omega
      simp [hne]
  refine ⟨hR_supp, ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let v : RowIdx → ZMod 19 := ∑ t : TeleIdx D e1 e2 e3, c t • R t
  have hv_M : v ᵥ* M_half = 0 := by
    ext col
    have h := congrFun hc col
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
    change (v ᵥ* M_half) col = 0
    rw [← h]
    simp only [v, Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun row _ => by ring
  have hdot_v (u : ColIdx → ZMod 19) :
      (∑ t : TeleIdx D e1 e2 e3, c t * (R t ⬝ᵥ (M_half *ᵥ u))) = 0 := by
    have h0 : (v ᵥ* M_half) ⬝ᵥ u = 0 := by rw [hv_M, zero_dotProduct]
    rw [← Matrix.dotProduct_mulVec] at h0
    rw [← h0]
    simp only [v, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun row _ => by ring
  -- Step 1: Test against `K3 j` ⇒ `c (nonpiv j) = 0`!
  have hc_nonpiv (j : Fin e3) : c (Sum.inr (Sum.inr (Sum.inr (Sum.inr j)))) = 0 := by
    have h0 := hdot_v (K3 j)
    rw [Fintype.sum_eq_single (Sum.inr (Sum.inr (Sum.inr (Sum.inr j))))] at h0
    · have hid : R (Sum.inr (Sum.inr (Sum.inr (Sum.inr j)))) ⬝ᵥ (M_half *ᵥ K3 j) = 1 := by
        simp only [R, dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte, hK3_id j j]
      simpa [hid] using h0
    · intro t hne
      rcases t with r | (p | (i | (i | i)))
      · have hdot : R (Sum.inl r) ⬝ᵥ (M_half *ᵥ K3 j) = 0 := by
          simp only [R, dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
            Finset.mem_univ, ↓reduceIte, hK3_lo j r.val r.property]
        rw [hdot, mul_zero]
      · have hdot : R (Sum.inr (Sum.inl p)) ⬝ᵥ (M_half *ᵥ K3 j) = 0 := by
          simp only [R, dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
            Finset.mem_univ, ↓reduceIte, hK3_piv j p]
        rw [hdot, mul_zero]
      · simp only [R, hK3_syz1 j i, mul_zero]
      · simp only [R, hK3_syz2 j i, mul_zero]
      · have hne' : i ≠ j := fun h => hne (by subst h; rfl)
        have hdot : R (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))) ⬝ᵥ (M_half *ᵥ K3 j) = 0 := by
          simp only [R, dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
            Finset.mem_univ, ↓reduceIte, hK3_id i j, hne']
        rw [hdot, mul_zero]
  -- Step 2: Restrict `v ᵥ* M_half = 0` to col degree `D + 1` ⇒ `c (Piv p) = 0`!
  have hc_piv (p : PivIdx D) : c (Sum.inr (Sum.inl p)) = 0 := by
    let rPiv : HomMI D → Fin 4 → ZMod 19 := fun α m =>
      if h : m ≠ 3 ∨ α.val 0 < 3 then c (Sum.inr (Sum.inl ⟨(α, m), h⟩)) else 0
    have hPiv_zero : ∀ α m, rPiv α m = 0 := by
      refine piv_19_full_row_rank hw3_prime hndvd hw3_c3 hD rPiv ?_ ?_
      · intro α h3
        dsimp only [rPiv]
        split_ifs with h
        · exfalso; rcases h with h | h
          · exact h rfl
          · omega
        · rfl
      · intro β col_c
        let col : ColIdx := (⟨β.val, by rw [β.property]; omega⟩, col_c)
        have hcol0 : (∑ t : TeleIdx D e1 e2 e3, c t * (R t ᵥ* M_half) col) = 0 := by
          have := congrFun hc col
          simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
        have hkill (t : TeleIdx D e1 e2 e3) :
            c t * (R t ᵥ* M_half) col =
            match t with
            | Sum.inr (Sum.inl q) =>
                c (Sum.inr (Sum.inl q)) *
                  M_half (⟨q.val.1.val, by rw [q.val.1.property]; omega⟩, q.val.2) col
            | _ => 0 := by
          rcases t with r | (q | (i | (i | i)))
          · have hz : (R (Sum.inl r) ᵥ* M_half) col = 0 := by
              simp only [R, Matrix.vecMul, dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul,
                Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
              exact M_half_row_lt_col_zero r.val col (by have := r.property; have := β.property; dsimp [col]; omega)
            rw [hz, mul_zero]
          · simp only [R, Matrix.vecMul, dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul,
              Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          · have hD3 : 3 ≤ D := he1_deg (Fin.pos i)
            rw [show (R (Sum.inr (Sum.inr (Sum.inl i))) ᵥ* M_half) col = 0 from
              syz1Vec_vanishes_hi hD3 hD _ col (by dsimp [col]; rw [β.property]), mul_zero]
          · have hD6 : 6 ≤ D := he2_deg (Fin.pos i)
            rw [show (R (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))) ᵥ* M_half) col = 0 from
              syz2Vec_vanishes_hi (by omega) (by omega) hPhi _ _ col (by dsimp [col]; rw [β.property]; omega), mul_zero]
          · rw [hc_nonpiv i, zero_mul]
        simp_rw [hkill] at hcol0
        have hsum_piv :
            (∑ α : HomMI D, ∑ m : Fin 4,
              rPiv α m * M_half (⟨α.val, by rw [α.property]; omega⟩, m) col) =
            ∑ q : PivIdx D, c (Sum.inr (Sum.inl q)) *
              M_half (⟨q.val.1.val, by rw [q.val.1.property]; omega⟩, q.val.2) col := by
          rw [← Fintype.sum_prod_type']
          rw [← Finset.sum_subset (s₁ := (Finset.univ : Finset (PivIdx D)).image Subtype.val) (Finset.subset_univ _)]
          · rw [Finset.sum_image (fun a _ b _ h => Subtype.ext h)]
            refine Finset.sum_congr rfl fun q _ => ?_
            simp only [rPiv, q.property, ↓reduceDIte]
          · intro q _ hnot
            have hneg : ¬(q.2 ≠ 3 ∨ q.1.val 0 < 3) := fun h =>
              hnot (Finset.mem_image.mpr ⟨⟨q, h⟩, Finset.mem_univ _, rfl⟩)
            simp [rPiv, hneg]
        rw [hsum_piv]
        simpa [Fintype.sum_sum_type] using hcol0
    have h0 := hPiv_zero p.val.1 p.val.2
    simpa [rPiv, p.property] using h0
  -- Step 3: Test against `K1 j` (supported in col degree `D`) ⇒ `c (syz1 j) = 0`!
  have hc_syz1 (j : Fin e1) : c (Sum.inr (Sum.inr (Sum.inl j))) = 0 := by
    have h0 := hdot_v (K1 j)
    rw [Fintype.sum_eq_single (Sum.inr (Sum.inr (Sum.inl j)))] at h0
    · simpa [R, hK1_id j j] using h0
    · intro t hne
      rcases t with r | (p | (i | (i | i)))
      · have hdot : R (Sum.inl r) ⬝ᵥ (M_half *ᵥ K1 j) = 0 := by
          simp only [R, dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
            Finset.mem_univ, ↓reduceIte, hK1_lo j r.val r.property]
        rw [hdot, mul_zero]
      · rw [hc_piv p, zero_mul]
      · have hne' : i ≠ j := fun h => hne (by subst h; rfl)
        simp only [R, hK1_id i j, hne', ↓reduceIte, mul_zero]
      · have hD6 : 6 ≤ D := he2_deg (Fin.pos i)
        have hdot : R (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))) ⬝ᵥ (M_half *ᵥ K1 j) = 0 := by
          rw [Matrix.dotProduct_mulVec]
          refine Finset.sum_eq_zero fun col _ => ?_
          by_cases hcd : miDeg col.1.val = D
          · rw [show (R (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))) ᵥ* M_half) col = 0 from
              syz2Vec_vanishes_hi (by omega) (by omega) hPhi _ _ col (by omega), zero_mul]
          · rw [hK1_supp j col hcd, mul_zero]
        rw [hdot, mul_zero]
      · rw [hc_nonpiv i, zero_mul]
  -- Step 4: Only `inl r` (`< D`) and `syz2` remain! Restrict to col degree `D` to apply `ker_P_19_eq_mul_w`,
  -- then test against `K2 j` ⇒ `c (syz2 j) = 0`!
  have hc_syz2 (j : Fin e2) : c (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))) = 0 := by
    have hD6 : 6 ≤ D := he2_deg (Fin.pos j)
    -- First show the `D - 1` slice of `c (inl ·)` is a linear combo of `syz1Vec (D - 1)`!
    let rDm1 : HomMI (D - 1) → Fin 4 → ZMod 19 := fun α m =>
      c (Sum.inl ⟨(⟨α.val, by rw [α.property]; omega⟩, m), by dsimp; rw [α.property]; omega⟩)
    have hDm1_ker (β : HomMI D) (col_c : Fin 3) :
        (∑ α : HomMI (D - 1), ∑ m : Fin 4,
          rDm1 α m * M_half (⟨α.val, by rw [α.property]; omega⟩, m)
            (⟨β.val, by rw [β.property]; omega⟩, col_c)) = 0 := by
      let col : ColIdx := (⟨β.val, by rw [β.property]; omega⟩, col_c)
      have hcol0 : (∑ t : TeleIdx D e1 e2 e3, c t * (R t ᵥ* M_half) col) = 0 := by
        have := congrFun hc col
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
      have hkill (t : TeleIdx D e1 e2 e3) :
          c t * (R t ᵥ* M_half) col =
          match t with
          | Sum.inl r => if miDeg r.val.1.val = D - 1 then c (Sum.inl r) * M_half r.val col else 0
          | _ => 0 := by
        rcases t with r | (p | (i | (i | i)))
        · simp only [R, Matrix.vecMul, dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          split_ifs with hr
          · rfl
          · have hlt : miDeg r.val.1.val + 1 < miDeg col.1.val := by
              have := r.property; dsimp [col]; rw [β.property]; omega
            rw [M_half_row_lt_col_zero r.val col hlt, mul_zero]
        · rw [hc_piv p, zero_mul]
        · rw [hc_syz1 i, zero_mul]
        · rw [show (R (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))) ᵥ* M_half) col = 0 from
            syz2Vec_vanishes_hi (by omega) (by omega) hPhi _ _ col (by dsimp [col]; rw [β.property]; omega), mul_zero]
        · rw [hc_nonpiv i, zero_mul]
      simp_rw [hkill] at hcol0
      have hsum_eq :
          (∑ α : HomMI (D - 1), ∑ m : Fin 4,
            rDm1 α m * M_half (⟨α.val, by rw [α.property]; omega⟩, m) col) =
          ∑ r : { r : RowIdx // miDeg r.1.val < D },
            if miDeg r.val.1.val = D - 1 then c (Sum.inl r) * M_half r.val col else 0 := by
        symm
        rw [sum_rowLt_of_deg hD (by omega) _ (fun r hne => by simp [hne])]
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun m _ => by
          simp only [α.property, ↓reduceIte, rDm1]
      rw [hsum_eq]
      simpa [Fintype.sum_sum_type] using hcol0
    let RDm1 : Fin 4 → MvPolynomial (Fin 4) (ZMod 19) := fun m => polyOfHom (fun α : HomMI (D - 1) => rDm1 α m)
    have hRDm1_ker (col_c : Fin 3) : ∑ m : Fin 4, RDm1 m * P_19 m col_c = 0 := by
      ext γ
      by_cases hγ : miDeg (fun i => γ i) = D
      · let β : HomMI D := ⟨fun i => γ i, hγ⟩
        have hβ : miToFinsupp β.val = γ := by ext i; rfl
        rw [← hβ]
        have hD_eq : (D - 1) + 1 = D := by omega
        let β' : HomMI ((D - 1) + 1) := ⟨β.val, by rw [β.property, hD_eq]⟩
        have h := hDm1_ker β col_c
        have hp := M_half_princ_row_action (d := D - 1) (by omega) rDm1 β' col_c
        change (∑ α : HomMI (D - 1), ∑ m : Fin 4,
            rDm1 α m * M_half (⟨α.val, _⟩, m) (⟨β.val, _⟩, col_c)) =
          (miFact β.val : ZMod 19) * (∑ m : Fin 4, RDm1 m * P_19 m col_c).coeff (miToFinsupp β.val) at hp
        rw [h] at hp
        exact (mul_eq_zero.mp hp.symm).resolve_left (miFact_ne_zero_z19 (by rw [β.property]; omega))
      · have hdeg : IsDeg D (∑ m : Fin 4, RDm1 m * P_19 m col_c) := by
          refine isDeg_sum Finset.univ _ fun m _ => ?_
          have h := isDeg_mul (isDeg_polyOfHom (fun α : HomMI (D - 1) => rDm1 α m)) (isDeg_P_poly B0_19 m col_c)
          rwa [show D - 1 + 1 = D by omega] at h
        by_contra hne; exact hγ (hdeg γ hne)
    obtain ⟨_, hbig⟩ := ker_P_19_eq_mul_w hw3_prime hndvd RDm1 (fun _ => isDeg_polyOfHom _) hRDm1_ker
    obtain ⟨G, hG_deg, hG_eq⟩ := hbig (by omega)
    -- Therefore `∑ r (< D), c (inl r) * (R (inl r) ⬝ᵥ (M_half *ᵥ K2 j)) = 0`!
    have hlow_K2_zero :
        (∑ r : { r : RowIdx // miDeg r.1.val < D },
          c (Sum.inl r) * (R (Sum.inl r) ⬝ᵥ (M_half *ᵥ K2 j))) = 0 := by
      have hterm (r : { r : RowIdx // miDeg r.1.val < D }) :
          c (Sum.inl r) * (R (Sum.inl r) ⬝ᵥ (M_half *ᵥ K2 j)) =
          if miDeg r.val.1.val = D - 1 then c (Sum.inl r) * (M_half *ᵥ K2 j) r.val else 0 := by
        simp only [R, dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
        split_ifs with hr
        · rfl
        · rw [hK2_lo j r.val (by have := r.property; omega), mul_zero]
      simp_rw [hterm]
      rw [sum_rowLt_of_deg hD (by omega) _ (fun r hne => by simp [hne])]
      have hto_hom :
          (∑ α : HomMI (D - 1), ∑ m : Fin 4,
            if miDeg α.val = D - 1 then
              c (Sum.inl ⟨(⟨α.val, by rw [α.property]; omega⟩, m), by dsimp; rw [α.property]; omega⟩) *
                (M_half *ᵥ K2 j) (⟨α.val, by rw [α.property]; omega⟩, m)
            else 0) =
          ∑ α : HomMI (D - 1), ∑ m : Fin 4,
            rDm1 α m * (M_half *ᵥ K2 j) (⟨α.val, by rw [α.property]; omega⟩, m) :=
        Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun m _ => by
          simp only [α.property, ↓reduceIte, rDm1]
      rw [hto_hom]
      have hrDm1_exp (α : HomMI (D - 1)) (m : Fin 4) :
          rDm1 α m = ∑ γ : HomMI (D - 1 - 3),
            G.coeff (miToFinsupp γ.val) *
              (MvPolynomial.monomial (miToFinsupp γ.val) (1 : ZMod 19) * w_19 m).coeff (miToFinsupp α.val) := by
        have hc := congrArg (fun p : MvPolynomial (Fin 4) (ZMod 19) => p.coeff (miToFinsupp α.val)) (hG_eq m)
        rw [show (RDm1 m).coeff (miToFinsupp α.val) = rDm1 α m from coeff_polyOfHom_eq _ α] at hc
        rw [hc]
        conv_lhs => rw [← polyOfHom_homOfPoly hG_deg]
        change (polyOfHom (fun γ : HomMI (D - 1 - 3) => G.coeff (miToFinsupp γ.val)) * w_19 m).coeff (miToFinsupp α.val) = _
        unfold polyOfHom
        rw [Finset.sum_mul, MvPolynomial.coeff_sum]
        refine Finset.sum_congr rfl fun γ _ => ?_
        rw [show MvPolynomial.monomial (miToFinsupp γ.val) (G.coeff (miToFinsupp γ.val)) =
            MvPolynomial.C (G.coeff (miToFinsupp γ.val)) * MvPolynomial.monomial (miToFinsupp γ.val) 1 by
          rw [MvPolynomial.C_mul_monomial, mul_one], mul_assoc, MvPolynomial.coeff_C_mul]
      simp_rw [hrDm1_exp, Finset.sum_mul]
      have hswap : (∑ α : HomMI (D - 1), ∑ m : Fin 4, ∑ γ : HomMI (D - 1 - 3),
          G.coeff (miToFinsupp γ.val) *
            (MvPolynomial.monomial (miToFinsupp γ.val) (1 : ZMod 19) * w_19 m).coeff (miToFinsupp α.val) *
            (M_half *ᵥ K2 j) (⟨α.val, by rw [α.property]; omega⟩, m)) =
        ∑ γ : HomMI (D - 1 - 3), G.coeff (miToFinsupp γ.val) *
          (syz1Vec (D - 1) γ ⬝ᵥ (M_half *ᵥ K2 j)) := by
        have h1 : (∑ α : HomMI (D - 1), ∑ m : Fin 4, ∑ γ : HomMI (D - 1 - 3),
            G.coeff (miToFinsupp γ.val) *
              (MvPolynomial.monomial (miToFinsupp γ.val) (1 : ZMod 19) * w_19 m).coeff (miToFinsupp α.val) *
              (M_half *ᵥ K2 j) (⟨α.val, by rw [α.property]; omega⟩, m)) =
          ∑ γ : HomMI (D - 1 - 3), G.coeff (miToFinsupp γ.val) *
            ∑ α : HomMI (D - 1), ∑ m : Fin 4,
              (MvPolynomial.monomial (miToFinsupp γ.val) (1 : ZMod 19) * w_19 m).coeff (miToFinsupp α.val) *
              (M_half *ᵥ K2 j) (⟨α.val, by rw [α.property]; omega⟩, m) := by
          conv_lhs => enter [2, α]; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun γ _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
        rw [h1]
        refine Finset.sum_congr rfl fun γ _ => ?_
        refine congrArg (G.coeff (miToFinsupp γ.val) * ·) ?_
        unfold dotProduct
        rw [sum_rowIdx_of_deg (D := D - 1) (by omega) _ (fun row hne => by simp [syz1Vec, hne])]
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun m _ => by
          simp only [syz1Vec, α.property, ↓reduceIte]
      rw [hswap]
      exact Finset.sum_eq_zero fun γ _ => by rw [hK2_syz1 j γ, mul_zero]
    have h0 := hdot_v (K2 j)
    simp only [Fintype.sum_sum_type, hlow_K2_zero, hc_piv, hc_syz1, hc_nonpiv, zero_mul,
      Finset.sum_const_zero, zero_add, add_zero] at h0
    rw [Finset.sum_eq_single j] at h0
    · simpa [R, hK2_id j j] using h0
    · intro i _ hne; simp [R, hK2_id i j, hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  -- Step 5: Finally only `inl r` (`< D`) remains ⇒ `c (inl r) = 0` by `hIH`!
  have hc_low (r : { r : RowIdx // miDeg r.1.val < D }) : c (Sum.inl r) = 0 := by
    let f : RowIdx → ZMod 19 := fun row => if h : miDeg row.1.val < D then c (Sum.inl ⟨row, h⟩) else 0
    have hf_supp : ∀ row, D ≤ miDeg row.1.val → f row = 0 := fun row hge => by
      simp [f, show ¬(miDeg row.1.val < D) by omega]
    have hf_eq : f = v := by
      ext row
      change f row = (∑ t : TeleIdx D e1 e2 e3, c t • R t) row
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul, Fintype.sum_sum_type, hc_piv, hc_syz1, hc_syz2,
        hc_nonpiv, zero_mul, Finset.sum_const_zero, add_zero]
      by_cases hr : miDeg row.1.val < D
      · simp only [f, hr, ↓reduceDIte]
        symm
        rw [Fintype.sum_eq_single ⟨row, hr⟩]
        · simp [R]
        · intro r' hne
          have hne' : row ≠ r'.val := fun h => hne (Subtype.ext h.symm)
          simp [R, hne']
      · simp only [f, hr, ↓reduceDIte]
        symm
        refine Finset.sum_eq_zero fun r' _ => ?_
        have hne' : row ≠ r'.val := fun h => hr (h ▸ r'.property)
        simp [R, hne']
    have hf0 := hIH f hf_supp (hf_eq ▸ hv_M)
    have h0 := congrFun hf0 r.val
    simpa [f, r.property] using h0
  intro t
  rcases t with r | (p | (i | (i | i)))
  · exact hc_low r
  · exact hc_piv p
  · exact hc_syz1 i
  · exact hc_syz2 i
  · exact hc_nonpiv i

/-- Deduce `FullRowRank D` from `telescope_linearIndependent` whenever the number of independent
rows equals the total number of rows of degree `≤ D`. -/
theorem fullRowRank_of_linIndep {D : ℕ} {ι : Type*} [Fintype ι]
    (R : ι → (RowIdx → ZMod 19))
    (hsupp : ∀ t (row : RowIdx), D < miDeg row.1.val → R t row = 0)
    (hli : LinearIndependent (ZMod 19) (fun t : ι => R t ᵥ* M_half))
    (hcard : Fintype.card { row : RowIdx // miDeg row.1.val ≤ D } ≤ Fintype.card ι) :
    FullRowRank D := by
  let L : ({ row : RowIdx // miDeg row.1.val ≤ D } → ZMod 19) →ₗ[ZMod 19] (ColIdx → ZMod 19) :=
    { toFun := fun g => (fun row => if h : miDeg row.1.val ≤ D then g ⟨row, h⟩ else 0) ᵥ* M_half
      map_add' := fun g₁ g₂ => by
        ext col; simp only [Matrix.vecMul, dotProduct, Pi.add_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun row _ => by split_ifs <;> ring
      map_smul' := fun a g => by
        ext col; simp only [Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun row _ => by split_ifs <;> ring }
  have hmem (t : ι) : R t ᵥ* M_half ∈ LinearMap.range L := by
    refine ⟨fun r => R t r.val, ?_⟩
    ext col; simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Matrix.vecMul, dotProduct]
    refine Finset.sum_congr rfl fun row _ => ?_
    split_ifs with hle
    · rfl
    · rw [hsupp t row (by omega), zero_mul]
  have hrk_ge : Fintype.card ι ≤ Module.finrank (ZMod 19) (LinearMap.range L) := by
    let f : ι → LinearMap.range L := fun t => ⟨R t ᵥ* M_half, hmem t⟩
    have hf_li : LinearIndependent (ZMod 19) f := by
      rw [Fintype.linearIndependent_iff] at hli ⊢
      intro c hc
      apply hli c
      have := congrArg Subtype.val hc
      simpa [f] using this
    exact hf_li.fintype_card_le_finrank
  have hker0 : LinearMap.ker L = ⊥ := by
    have hrn := LinearMap.finrank_range_add_finrank_ker L
    have hdom : Module.finrank (ZMod 19) ({ row : RowIdx // miDeg row.1.val ≤ D } → ZMod 19) =
        Fintype.card { row : RowIdx // miDeg row.1.val ≤ D } :=
      Module.finrank_fintype_fun_eq_card (ZMod 19)
    rw [hdom] at hrn
    exact Submodule.finrank_eq_zero.mp (by omega)
  intro f hf_supp hf_M
  let g : { row : RowIdx // miDeg row.1.val ≤ D } → ZMod 19 := fun r => f r.val
  have hg_ker : g ∈ LinearMap.ker L := by
    rw [LinearMap.mem_ker]
    have hfeq : (fun row : RowIdx => if h : miDeg row.1.val ≤ D then g ⟨row, h⟩ else 0) = f := by
      ext row; split_ifs with hle
      · rfl
      · exact (hf_supp row (by omega)).symm
    simpa [L, hfeq] using hf_M
  rw [hker0, Submodule.mem_bot] at hg_ker
  ext row
  by_cases hle : miDeg row.1.val ≤ D
  · exact congrFun hg_ker ⟨row, hle⟩
  · exact hf_supp row (by omega)

/-- Deduce `Fintype.card ι ≤ M_19.rank` from ANY linearly independent family of row combinations of `M_half`. -/
theorem rank_M_19_of_linIndep {ι : Type*} [Fintype ι]
    (R : ι → (RowIdx → ZMod 19))
    (hli : LinearIndependent (ZMod 19) (fun t : ι => R t ᵥ* M_half)) :
    Fintype.card ι ≤ M_19.rank := by
  rw [← M_half_rank_eq, ← Matrix.rank_transpose, ← Matrix.finrank_range_mulVecLin]
  have hmem (t : ι) : R t ᵥ* M_half ∈ LinearMap.range M_halfᵀ.mulVecLin := by
    refine ⟨R t, ?_⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_transpose]
  let f : ι → LinearMap.range M_halfᵀ.mulVecLin := fun t => ⟨R t ᵥ* M_half, hmem t⟩
  have hf_li : LinearIndependent (ZMod 19) f := by
    rw [Fintype.linearIndependent_iff] at hli ⊢
    intro c hc
    apply hli c
    have := congrArg Subtype.val hc
    simpa [f] using this
  exact hf_li.fintype_card_le_finrank

lemma card_PivIdx (D : ℕ) :
    Fintype.card (PivIdx D) = 4 * Fintype.card (HomMI D) - (if 3 ≤ D then Fintype.card (HomMI (D - 3)) else 0) := by
  classical
  have hcomp : Fintype.card (PivIdx D) +
      Fintype.card { p : HomMI D × Fin 4 // ¬(p.2 ≠ 3 ∨ p.1.val 0 < 3) } =
      Fintype.card (HomMI D × Fin 4) := by
    have h1 := Fintype.card_subtype_compl (fun p : HomMI D × Fin 4 => p.2 ≠ 3 ∨ p.1.val 0 < 3)
    have h2 := Fintype.card_subtype_le (fun p : HomMI D × Fin 4 => p.2 ≠ 3 ∨ p.1.val 0 < 3)
    unfold PivIdx; omega
  have hprod : Fintype.card (HomMI D × Fin 4) = 4 * Fintype.card (HomMI D) := by
    rw [Fintype.card_prod, Fintype.card_fin, mul_comm]
  have hnonpiv : Fintype.card { p : HomMI D × Fin 4 // ¬(p.2 ≠ 3 ∨ p.1.val 0 < 3) } =
      if 3 ≤ D then Fintype.card (HomMI (D - 3)) else 0 := by
    split_ifs with h3
    · refine Fintype.card_congr
        { toFun := fun p => ⟨p.val.1.val - 3 • unitMI 0, by
            have hp : 3 ≤ p.val.1.val 0 := by have := p.property; omega
            have hd := p.val.1.property; rw [miDeg_eq] at hd ⊢
            simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, unitMI, ↓reduceIte,
              show (1 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 0 by decide,
              show (3 : Fin 4) ≠ 0 by decide, mul_one, mul_zero, Nat.sub_zero]
            omega⟩
          invFun := fun α => ⟨(⟨α.val + 3 • unitMI 0, by
            have hd := α.property; rw [miDeg_eq] at hd ⊢
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, unitMI, ↓reduceIte,
              show (1 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 0 by decide,
              show (3 : Fin 4) ≠ 0 by decide, mul_one, mul_zero, add_zero]
            omega⟩, 3), by simp [unitMI]⟩
          left_inv := fun p => by
            have hp0 : 3 ≤ p.val.1.val 0 := by have := p.property; omega
            have hp3 : p.val.2 = 3 := by have := p.property; by_contra hne; exact this (Or.inl hne)
            apply Subtype.ext; refine Prod.ext (Subtype.ext (funext fun i => ?_)) hp3.symm
            fin_cases i <;> simp [unitMI]
            omega
          right_inv := fun α => by
            apply Subtype.ext; funext i; fin_cases i <;> simp [unitMI] }
    · refine Fintype.card_eq_zero_iff.mpr ⟨fun p => ?_⟩
      have hp0 : 3 ≤ p.val.1.val 0 := by have := p.property; omega
      have hd := p.val.1.property; rw [miDeg_eq] at hd; omega
  omega

lemma card_row_lt_add_eq {D : ℕ} (hD : D ≤ 11) :
    Fintype.card { r : RowIdx // miDeg r.1.val ≤ D } =
      Fintype.card { r : RowIdx // miDeg r.1.val < D } + 4 * Fintype.card (HomMI D) := by
  classical
  have h1 : Fintype.card { r : RowIdx // miDeg r.1.val ≤ D } =
      Fintype.card ({ r : RowIdx // miDeg r.1.val < D } ⊕ (HomMI D × Fin 4)) := by
    refine Fintype.card_congr
      { toFun := fun r =>
          if h : miDeg r.val.1.val < D then Sum.inl ⟨r.val, h⟩
          else Sum.inr (⟨r.val.1.val, by have := r.property; omega⟩, r.val.2)
        invFun := fun x =>
          match x with
          | Sum.inl r => ⟨r.val, le_of_lt r.property⟩
          | Sum.inr (α, m) => ⟨(⟨α.val, by rw [α.property]; omega⟩, m), by dsimp; rw [α.property]⟩
        left_inv := fun r => by
          dsimp; split_ifs with h <;> rfl
        right_inv := fun x => by
          rcases x with r | ⟨α, m⟩
          · simp [r.property]
          · simp [show ¬(miDeg α.val < D) by rw [α.property]; omega] }
  rw [h1, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, mul_comm]

lemma card_row_le_10 : Fintype.card { r : RowIdx // miDeg r.1.val ≤ 10 } = 4004 := by
  have hstep : ∀ d ≤ 10,
      Fintype.card { r : RowIdx // miDeg r.1.val ≤ d } =
      ∑ k ∈ Finset.range (d + 1), 4 * Fintype.card (HomMI k) := by
    intro d
    induction d with
    | zero =>
      intro _
      have h0 := card_row_lt_add_eq (D := 0) (by omega)
      have hempty : Fintype.card { r : RowIdx // miDeg r.1.val < 0 } = 0 :=
        Fintype.card_eq_zero_iff.mpr ⟨fun r => by have := r.property; omega⟩
      rw [h0, hempty, zero_add, Finset.sum_range_one]
    | succ d ih =>
      intro hd
      rw [card_row_lt_add_eq (by omega), Finset.sum_range_succ, ← ih (by omega)]
      refine congrArg (· + 4 * Fintype.card (HomMI (d + 1))) ?_
      exact Fintype.card_congr
        { toFun := fun r => ⟨r.val, Nat.lt_succ_iff.mp r.property⟩
          invFun := fun r => ⟨r.val, Nat.lt_succ_iff.mpr r.property⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
  rw [hstep 10 le_rfl]
  have hsum : (∑ k ∈ Finset.range 11, 4 * Fintype.card (HomMI k)) =
      ∑ k ∈ Finset.range 11, 4 * (k + 3).choose 3 :=
    Finset.sum_congr rfl fun k hk => by
      have hk' : k ≤ 11 := by have := Finset.mem_range.mp hk; omega
      rw [card_HomMI_val k hk']
  rw [hsum]
  decide

end Telescoping

/-! ### 6. Packed Cross-Correlation & `I8_mat` Rank-119 Bridges -/

section PackedBridges

/-- Reversed cross-correlation computes `syz1Vec D γ ⬝ᵥ v` in a single `Nat.mul`! -/
lemma syz1Vec_dot_eq_slotVal {D : ℕ} (hD3 : 3 ≤ D) (hD11 : D ≤ 11)
    {v : RowIdx → ZMod 19} {Q W : Fin 4 → ℕ}
    (hQ_pack : ∀ m, IsSimplexPacked D 19 (Q m))
    (hQ_eq : ∀ (m : Fin 4) (α : HomMI D),
      v (⟨α.val, by rw [α.property]; omega⟩, m) = ((slotVal (Q m) (slotMI α.val) : ℕ) : ZMod 19))
    (hW_pack : ∀ m, IsSimplexPacked 3 19 (W m))
    (hW_eq : ∀ m, decodeZ19 3 (W m) = w_19 m)
    (γ : HomMI (D - 3)) :
    syz1Vec D γ ⬝ᵥ v =
      ((slotVal ((∑ m : Fin 4, Q m * revSimplex 3 (W m)) / B_shift3) (slotMI γ.val) : ℕ) : ZMod 19) := by
  have hB : 4 * Fintype.card (HomMI 3) * 361 < B1 := by
    rw [card_HomMI_val 3 (by omega)]; decide
  have hrev := slotVal_rev_mul_div (d1 := D) (d2 := 3) hD3 (by omega) Q W hQ_pack hW_pack hB γ
  rw [B1_pow_shift3] at hrev
  rw [hrev]
  unfold dotProduct
  rw [sum_rowIdx_of_deg hD11 _ (fun row hne => by simp [syz1Vec, hne]), Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun α _ => ?_
  simp only [syz1Vec, α.property, ↓reduceIte, hW_eq, hQ_eq]

/-- Check `∀ γ : HomMI (D - 3), syz1Vec D γ ⬝ᵥ v = 0` in ONE `sumSimplex (D - 3)` call! -/
lemma syz1Vec_dot_all_zero_of_sumSimplex {D : ℕ} (hD3 : 3 ≤ D) (hD11 : D ≤ 11)
    {v : RowIdx → ZMod 19} {Q W : Fin 4 → ℕ}
    (hQ_pack : ∀ m, IsSimplexPacked D 19 (Q m))
    (hQ_eq : ∀ (m : Fin 4) (α : HomMI D),
      v (⟨α.val, by rw [α.property]; omega⟩, m) = ((slotVal (Q m) (slotMI α.val) : ℕ) : ZMod 19))
    (hW_pack : ∀ m, IsSimplexPacked 3 19 (W m))
    (hW_eq : ∀ m, decodeZ19 3 (W m) = w_19 m)
    (hsum : sumSimplex (D - 3) ((∑ m : Fin 4, Q m * revSimplex 3 (W m)) / B_shift3) = 0) :
    ∀ γ : HomMI (D - 3), syz1Vec D γ ⬝ᵥ v = 0 := by
  intro γ
  rw [syz1Vec_dot_eq_slotVal hD3 hD11 hQ_pack hQ_eq hW_pack hW_eq γ]
  have hmod := sumSimplex_eq_zero (D - 3) _ (by omega) hsum γ
  exact (ZMod.natCast_eq_zero_iff _ 19).mpr (Nat.dvd_of_mod_eq_zero hmod)

/-- Reversed cross-correlation computes `syz2Vec k Phi0 PhiB kk γ ⬝ᵥ v` directly from `Q_k` and `Q_{k+1}`! -/
lemma syz2Vec_dot_eq_slotVal {k : ℕ} (hk5 : 5 ≤ k) (hk10 : k ≤ 10)
    {Phi0 : Fin 4 → Fin 4 → MvPolynomial (Fin 4) (ZMod 19)}
    {PhiB : Fin 4 → Fin 4 → Fin 4 → MvPolynomial (Fin 4) (ZMod 19)}
    {P0 : Fin 4 → Fin 4 → ℕ} {PB : Fin 4 → Fin 4 → Fin 4 → ℕ} {WW : Fin 4 → Fin 4 → ℕ}
    (hP0_pack : ∀ kk m, IsSimplexPacked 5 19 (P0 kk m))
    (hP0_eq : ∀ kk m, decodeZ19 5 (P0 kk m) = Phi0 kk m)
    (hPB_pack : ∀ b kk m, IsSimplexPacked 6 19 (PB b kk m))
    (hPB_eq : ∀ b kk m, decodeZ19 6 (PB b kk m) = PhiB b kk m)
    (hWW_pack : ∀ kk m, IsSimplexPacked 6 19 (WW kk m))
    (hWW_eq : ∀ kk m, decodeZ19 6 (WW kk m) = w_19 kk * w_19 m)
    {v : RowIdx → ZMod 19} {Qk Qk1 : Fin 4 → ℕ}
    (hQk_pack : ∀ m, IsSimplexPacked k 19 (Qk m))
    (hQk_eq : ∀ (m : Fin 4) (α : HomMI k),
      v (⟨α.val, by rw [α.property]; omega⟩, m) = ((slotVal (Qk m) (slotMI α.val) : ℕ) : ZMod 19))
    (hQk1_pack : ∀ m, IsSimplexPacked (k + 1) 19 (Qk1 m))
    (hQk1_eq : ∀ (m : Fin 4) (α : HomMI (k + 1)),
      v (⟨α.val, by rw [α.property]; omega⟩, m) = ((slotVal (Qk1 m) (slotMI α.val) : ℕ) : ZMod 19))
    (kk : Fin 4) (γ : HomMI (k - 5)) :
    syz2Vec k Phi0 PhiB kk γ ⬝ᵥ v =
      ((slotVal ((∑ m : Fin 4, Qk m * revSimplex 5 (P0 kk m)) / B_shift5) (slotMI γ.val) : ℕ) : ZMod 19) +
      (∑ b : Fin 4, if 1 ≤ γ.val b then
        ((γ.val b : ℕ) : ZMod 19) *
          ((slotVal ((∑ m : Fin 4, Qk m * revSimplex 6 (PB b kk m)) / B_shift6)
            (slotMI (γ.val - unitMI b)) : ℕ) : ZMod 19)
      else 0) +
      ((slotVal ((∑ m : Fin 4, Qk1 m * revSimplex 6 (WW kk m)) / B_shift6) (slotMI γ.val) : ℕ) : ZMod 19) := by
  have hB5 : 4 * Fintype.card (HomMI 5) * 361 < B1 := by
    rw [card_HomMI_val 5 (by omega)]; decide
  have hB6 : 4 * Fintype.card (HomMI 6) * 361 < B1 := by
    rw [card_HomMI_val 6 (by omega)]; decide
  have hr0 := slotVal_rev_mul_div (d1 := k) (d2 := 5) hk5 (by omega) Qk (P0 kk) hQk_pack (hP0_pack kk) hB5 γ
  rw [B1_pow_shift5] at hr0
  have hr1 := slotVal_rev_mul_div (d1 := k + 1) (d2 := 6) (by omega) (by omega) Qk1 (WW kk)
    hQk1_pack (hWW_pack kk) hB6 ⟨γ.val, by rw [γ.property]; omega⟩
  rw [B1_pow_shift6] at hr1
  have hrB (b : Fin 4) (hb : 1 ≤ γ.val b) :
      ((slotVal ((∑ m : Fin 4, Qk m * revSimplex 6 (PB b kk m)) / B_shift6)
        (slotMI (γ.val - unitMI b)) : ℕ) : ZMod 19) =
      ∑ m : Fin 4, ∑ α : HomMI k,
        (MvPolynomial.monomial (miToFinsupp (γ.val - unitMI b)) (1 : ZMod 19) * PhiB b kk m).coeff
          (miToFinsupp α.val) * ((slotVal (Qk m) (slotMI α.val) : ℕ) : ZMod 19) := by
    have hk6 : 6 ≤ k := by
      have : 1 ≤ miDeg γ.val := by
        calc 1 ≤ γ.val b := hb
          _ ≤ miDeg γ.val := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
      rw [γ.property] at this; omega
    let γb : HomMI (k - 6) := ⟨γ.val - unitMI b, by
      have h1 := miDeg_sub_unitMI hb; rw [γ.property] at h1; omega⟩
    have h := slotVal_rev_mul_div (d1 := k) (d2 := 6) hk6 (by omega) Qk (PB b kk) hQk_pack (hPB_pack b kk) hB6 γb
    rw [B1_pow_shift6] at h
    simpa [γb, hPB_eq] using h
  unfold dotProduct
  rw [sum_rowIdx_of_deg_pair (k := k) (by omega) _ (fun row hne1 hne2 => by simp [syz2Vec, hne1, hne2])]
  refine congrArg₂ (· + ·) ?_ ?_
  · -- Degree `k` rows
    have hSk : (∑ α : HomMI k, ∑ m : Fin 4,
          syz2Vec k Phi0 PhiB kk γ (⟨α.val, by rw [α.property]; omega⟩, m) *
            v (⟨α.val, by rw [α.property]; omega⟩, m)) =
        ∑ m : Fin 4, ∑ α : HomMI k,
          (MvPolynomial.monomial (miToFinsupp γ.val) (1 : ZMod 19) * Phi0 kk m +
            ∑ b : Fin 4, MvPolynomial.pderiv b (MvPolynomial.monomial (miToFinsupp γ.val) (1 : ZMod 19)) *
              PhiB b kk m).coeff (miToFinsupp α.val) * ((slotVal (Qk m) (slotMI α.val) : ℕ) : ZMod 19) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun α _ => ?_
      simp only [syz2Vec, α.property, ↓reduceIte, hQk_eq]
    rw [hSk, hr0]
    simp_rw [AddMonoidAlgebra.coeff_add, add_apply, add_mul, Finset.sum_add_distrib, hP0_eq]
    refine congrArg (_ + ·) ?_
    simp_rw [MvPolynomial.coeff_sum, Finset.sum_mul]
    conv_lhs => enter [2, m]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : 1 ≤ γ.val b
    · simp only [hb, ↓reduceIte]
      rw [hrB b hb, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      have hpd : MvPolynomial.pderiv b (MvPolynomial.monomial (miToFinsupp γ.val) (1 : ZMod 19)) =
          MvPolynomial.C ((γ.val b : ℕ) : ZMod 19) *
            MvPolynomial.monomial (miToFinsupp (γ.val - unitMI b)) 1 := by
        rw [MvPolynomial.pderiv_monomial, MvPolynomial.C_mul_monomial, mul_one, miToFinsupp_apply, one_mul]
        congr 2
        ext i; by_cases hib : i = b
        · subst hib; simp [Finsupp.tsub_apply, miToFinsupp_apply, unitMI]
        · simp [Finsupp.tsub_apply, miToFinsupp_apply, unitMI, hib]
      rw [hpd, mul_assoc, MvPolynomial.coeff_C_mul, mul_assoc]
    · simp only [hb, ↓reduceIte]
      have hb0 : γ.val b = 0 := by omega
      refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun α _ => ?_
      simp [MvPolynomial.pderiv_monomial, miToFinsupp_apply, hb0]
  · -- Degree `k + 1` rows
    rw [hr1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun α _ => ?_
    simp only [syz2Vec, α.property, show k + 1 ≠ k by omega, ↓reduceIte, hWW_eq, mul_assoc, hQk1_eq]

/-- **Packed `I8_mat` Rank-119 Theorem**:
119 packed tuples `(G j, H j)` with `∑ k, G j k * w_19 k = H j` and `H j (α i) = δ_{i, j}`
immediately yield `119 ≤ (I8_mat B0_19).rank`! -/
theorem rank_I8_of_packed
    {W : Fin 4 → ℕ} (hW_pack : ∀ k, IsSimplexPacked 3 19 (W k))
    (hW_eq : ∀ k, decodeZ19 3 (W k) = w_19 k)
    (α : Fin 119 → HomMI 8)
    (G : Fin 119 → Fin 4 → ℕ) (H : Fin 119 → ℕ)
    (hG_chk : ∀ j k, checkSimplex 5 (G j k) = 0)
    (hH_chk : ∀ j, checkSimplex 8 (H j) = 0)
    (hsum : ∀ j, sumSimplex 8 ((∑ k : Fin 4, G j k * W k) + 18 * H j) = 0)
    (hid : ∀ i j : Fin 119, slotVal (H j) (slotMI (α i).val) = if i = j then 1 else 0) :
    119 ≤ (I8_mat B0_19).rank := by
  have hG_pack (j : Fin 119) (k : Fin 4) := isSimplexPacked_of_checkSimplex 5 (G j k) (by omega) (hG_chk j k)
  have hH_pack (j : Fin 119) := isSimplexPacked_of_checkSimplex 8 (H j) (by omega) (hH_chk j)
  have hdec_eq (j : Fin 119) : ∑ k : Fin 4, decodeZ19 5 (G j k) * w_19 k = decodeZ19 8 (H j) := by
    have hcard3 : Fintype.card (HomMI 3) = 20 := by rw [card_HomMI_val 3 (by omega)]; decide
    have hterm (k : Fin 4) :
        IsSimplexPacked 8 (max 1 (20 * (19 * 19))) (G j k * W k) ∧
        decodeZ19 8 (G j k * W k) = decodeZ19 5 (G j k) * w_19 k := by
      have h := isSimplexPacked_mul (d1 := 5) (d2 := 3) (by omega) (hG_pack j k) (hW_pack k)
        (by rw [show min 5 3 = 3 from rfl, hcard3]; decide)
      rw [show min 5 3 = 3 from rfl, hcard3, hW_eq k] at h
      exact h
    have hsum_pack := isSimplexPacked_sum Finset.univ (d := 8) (by omega)
      (fun _ : Fin 4 => max 1 (20 * (19 * 19))) (fun k => G j k * W k) (fun k _ => (hterm k).1)
      (by simp [Finset.sum_const]; decide)
    have h18_pack := isSimplexPacked_const_mul (d := 8) (by omega) 18 (hH_pack j) (by decide)
    have htot := isSimplexPacked_add (by omega) hsum_pack.1 h18_pack.1
      (by simp [Finset.sum_const]; decide)
    have hdec0 := decodeZ19_eq_zero_of_sumSimplex (by omega) (hsum j)
    rw [htot.2.2, hsum_pack.2.2, h18_pack.2.2] at hdec0
    have h18_eq : ((18 : ℕ) : ZMod 19) = (-1 : ZMod 19) := by decide
    rw [h18_eq, map_neg, map_one, neg_mul, one_mul, add_neg_eq_zero] at hdec0
    simpa only [(hterm _).2] using hdec0
  let gVec : Fin 119 → (Fin 4 × HomMI 5 → ZMod 19) := fun j p =>
    ((slotVal (G j p.1) (slotMI p.2.val) : ℕ) : ZMod 19)
  have hmul_eq (j : Fin 119) (β : HomMI 8) :
      (I8_mat B0_19 *ᵥ gVec j) β = ((slotVal (H j) (slotMI β.val) : ℕ) : ZMod 19) := by
    rw [← coeff_decodeZ19, ← hdec_eq j]
    simp only [Matrix.mulVec, dotProduct, I8_mat, Matrix.of_apply, gVec, Fintype.sum_prod_type]
    rw [MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold decodeZ19
    rw [Finset.sum_mul, MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun δ _ => ?_
    rw [show MvPolynomial.monomial (miToFinsupp δ.val) ((slotVal (G j k) (slotMI δ.val) : ℕ) : ZMod 19) =
        MvPolynomial.C ((slotVal (G j k) (slotMI δ.val) : ℕ) : ZMod 19) *
          MvPolynomial.monomial (miToFinsupp δ.val) 1 by
      rw [MvPolynomial.C_mul_monomial, mul_one], mul_assoc, MvPolynomial.coeff_C_mul, mul_comm]
  rw [← Matrix.finrank_range_mulVecLin]
  let f : Fin 119 → LinearMap.range (I8_mat B0_19).mulVecLin :=
    fun j => ⟨I8_mat B0_19 *ᵥ gVec j, ⟨gVec j, rfl⟩⟩
  have hf_li : LinearIndependent (ZMod 19) f := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 := congrFun (congrArg Subtype.val hc) (α i)
    rw [Submodule.coe_sum, Finset.sum_apply, ZeroMemClass.coe_zero, Pi.zero_apply] at h0
    simp only [f, SetLike.val_smul, Pi.smul_apply, smul_eq_mul, hmul_eq, hid] at h0
    rw [Finset.sum_eq_single i] at h0
    · simpa using h0
    · intro j _ hne; simp [Ne.symm hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simpa using hf_li.fintype_card_le_finrank

/-- Pure-`ℕ` verification of packed degree-6 products `WW kk m = w_19 kk * w_19 m`. -/
lemma isPackedWW_of_sumSimplex
    {W : Fin 4 → ℕ} (hW_pack : ∀ m, IsSimplexPacked 3 19 (W m))
    (hW_eq : ∀ m, decodeZ19 3 (W m) = w_19 m)
    {WW : Fin 4 → Fin 4 → ℕ}
    (hWW_chk : ∀ kk m, checkSimplex 6 (WW kk m) = 0)
    (hWW_sum : ∀ kk m, sumSimplex 6 (W kk * W m + 18 * WW kk m) = 0) :
    (∀ kk m, IsSimplexPacked 6 19 (WW kk m)) ∧
    (∀ kk m, decodeZ19 6 (WW kk m) = w_19 kk * w_19 m) := by
  have hpack (kk m : Fin 4) := isSimplexPacked_of_checkSimplex 6 (WW kk m) (by omega) (hWW_chk kk m)
  refine ⟨hpack, fun kk m => ?_⟩
  have hcard3 : Fintype.card (HomMI 3) = 20 := by rw [card_HomMI_val 3 (by omega)]; decide
  have hmul := isSimplexPacked_mul (d1 := 3) (d2 := 3) (by omega) (hW_pack kk) (hW_pack m)
    (by rw [min_self, hcard3]; decide)
  rw [min_self, hcard3, hW_eq kk, hW_eq m] at hmul
  have h18 := isSimplexPacked_const_mul (d := 6) (by omega) 18 (hpack kk m) (by decide)
  have htot := isSimplexPacked_add (by omega) hmul.1 h18.1 (by decide)
  have hdec0 := decodeZ19_eq_zero_of_sumSimplex (by omega) (hWW_sum kk m)
  rw [htot.2.2, hmul.2, h18.2.2] at hdec0
  have h18_eq : ((18 : ℕ) : ZMod 19) = (-1 : ZMod 19) := by decide
  rw [h18_eq, map_neg, map_one, neg_mul, one_mul, add_neg_eq_zero] at hdec0
  exact hdec0.symm

/-- Pure-`ℕ` verification of packed degree-2 partial derivatives `dW b m = ∂_b (w_19 m)`. -/
lemma isPackedDW_of_sumSimplex
    {W PW1 : Fin 4 → ℕ} (hW_eq : ∀ m, decodeZ19 3 (W m) = w_19 m)
    (hPW1 : ∀ m, checkDiff1Simplex 3 (W m) (PW1 m) = 0)
    {dW : Fin 4 → Fin 4 → ℕ}
    (hdW_chk : ∀ b m, checkSimplex 2 (dW b m) = 0)
    (hdW_sum : ∀ b m, sumSimplex 2 (diffByIdx b 3 (W m) (PW1 m) + 18 * dW b m) = 0) :
    (∀ b m, IsSimplexPacked 2 19 (dW b m)) ∧
    (∀ b m, decodeZ19 2 (dW b m) = MvPolynomial.pderiv b (w_19 m)) := by
  have hpack (b m : Fin 4) := isSimplexPacked_of_checkSimplex 2 (dW b m) (by omega) (hdW_chk b m)
  refine ⟨hpack, fun b m => ?_⟩
  have hdiff := diffByIdx_sound b (d := 2) (by omega) (hPW1 m)
  have h18 := isSimplexPacked_const_mul (d := 2) (by omega) 18 (hpack b m) (by decide)
  have htot := isSimplexPacked_add (by omega) hdiff.1 h18.1 (by decide)
  have hdec0 := decodeZ19_eq_zero_of_sumSimplex (by omega) (hdW_sum b m)
  rw [htot.2.2, hdiff.2, hW_eq m, h18.2.2] at hdec0
  have h18_eq : ((18 : ℕ) : ZMod 19) = (-1 : ZMod 19) := by decide
  rw [h18_eq, map_neg, map_one, neg_mul, one_mul, add_neg_eq_zero] at hdec0
  exact hdec0.symm

/-- Pure-`ℕ` verification of `ValidPhiSyz2` for packed `P0` (deg 5) and `PB` (deg 6). -/
lemma validPhiSyz2_of_sumSimplex
    {XB : Fin 10 → Fin 3 → Fin 13 → ℕ} {XC : Fin 4 → Fin 3 → Fin 12 → ℕ}
    (hB : IsPackedB19 XB) (hC : IsPackedC19 XC)
    {W : Fin 4 → ℕ} (hW_pack : ∀ m, IsSimplexPacked 3 19 (W m))
    (hW_eq : ∀ m, decodeZ19 3 (W m) = w_19 m)
    {dW : Fin 4 → Fin 4 → ℕ} (hdW_pack : ∀ b m, IsSimplexPacked 2 19 (dW b m))
    (hdW_eq : ∀ b m, decodeZ19 2 (dW b m) = MvPolynomial.pderiv b (w_19 m))
    {WW : Fin 4 → Fin 4 → ℕ} (hWW_pack : ∀ kk m, IsSimplexPacked 6 19 (WW kk m))
    (hWW_eq : ∀ kk m, decodeZ19 6 (WW kk m) = w_19 kk * w_19 m)
    {P0 : Fin 4 → Fin 4 → ℕ} {PB : Fin 4 → Fin 4 → Fin 4 → ℕ}
    (hP0_chk : ∀ kk m, checkSimplex 5 (P0 kk m) = 0)
    (hPB_chk : ∀ b kk m, checkSimplex 6 (PB b kk m) = 0)
    (hsum0 : ∀ (kk : Fin 4) (c : Fin 3),
      sumSimplex 6
        ((∑ m : Fin 4, P0 kk m * packP19 XB m c) +
         (∑ m : Fin 4, XC m c 0 * WW kk m) +
         (∑ m : Fin 4, ∑ b : Fin 4, (packP1_19 XB b m c * W m) * dW b kk) +
         (∑ m : Fin 4, ∑ b : Fin 4, (packP1_19 XB b m c * W kk) * dW b m)) = 0)
    (hsumB : ∀ (b kk : Fin 4) (c : Fin 3),
      sumSimplex 7
        ((∑ m : Fin 4, PB b kk m * packP19 XB m c) +
         (∑ m : Fin 4, packP1_19 XB b m c * WW kk m)) = 0) :
    (∀ kk m, IsSimplexPacked 5 19 (P0 kk m)) ∧
    (∀ b kk m, IsSimplexPacked 6 19 (PB b kk m)) ∧
    ValidPhiSyz2 (fun kk m => decodeZ19 5 (P0 kk m)) (fun b kk m => decodeZ19 6 (PB b kk m)) := by
  have hP0_pack (kk m : Fin 4) := isSimplexPacked_of_checkSimplex 5 (P0 kk m) (by omega) (hP0_chk kk m)
  have hPB_pack (b kk m : Fin 4) := isSimplexPacked_of_checkSimplex 6 (PB b kk m) (by omega) (hPB_chk b kk m)
  have hcard1 : Fintype.card (HomMI 1) = 4 := by rw [card_HomMI_val 1 (by omega)]; decide
  have hcard2 : Fintype.card (HomMI 2) = 10 := by rw [card_HomMI_val 2 (by omega)]; decide
  have hC0_d0 (m : Fin 4) (c : Fin 3) := isSimplexPacked_deg0 (hC m c 0).1
  have hC0_lt (m : Fin 4) (c : Fin 3) : XC m c 0 < 19 := (hC0_d0 m c).2
  have hC0_eq (m : Fin 4) (c : Fin 3) : ((XC m c 0 : ℕ) : ZMod 19) = C0_19 m c := by
    rw [(hC0_d0 m c).1]
    exact ((hC m c 0).2 ⟨0, miDeg_zero⟩).symm
  refine ⟨hP0_pack, hPB_pack, fun kk m => isDeg_decodeZ19 5 _, fun b kk m => isDeg_decodeZ19 6 _, ?_, ?_⟩
  · intro kk c
    have hP0_mul (m : Fin 4) :
        IsSimplexPacked 6 (4 * (19 * 19)) (P0 kk m * packP19 XB m c) ∧
        decodeZ19 6 (P0 kk m * packP19 XB m c) = decodeZ19 5 (P0 kk m) * P_19 m c := by
      have h := isSimplexPacked_mul (d1 := 5) (d2 := 1) (by omega)
        (hP0_pack kk m) (packP19_spec hB m c).1 (by rw [show min 5 1 = 1 from rfl, hcard1]; decide)
      rw [show min 5 1 = 1 from rfl, hcard1, (packP19_spec hB m c).2] at h
      exact ⟨isSimplexPacked_mono h.1 (by omega), h.2⟩
    have hS1 := isSimplexPacked_sum Finset.univ (d := 6) (by omega)
      (fun _ : Fin 4 => 4 * (19 * 19)) (fun m => P0 kk m * packP19 XB m c)
      (fun m _ => (hP0_mul m).1) (by simp [Finset.sum_const]; decide)
    have hC0_mul (m : Fin 4) :
        IsSimplexPacked 6 (19 * 19) (XC m c 0 * WW kk m) ∧
        decodeZ19 6 (XC m c 0 * WW kk m) = MvPolynomial.C (C0_19 m c) * w_19 kk * w_19 m := by
      have h := isSimplexPacked_const_mul (d := 6) (by omega) (XC m c 0) (hWW_pack kk m)
        (by have := hC0_lt m c; have : B1 = 16777216 := rfl; omega)
      refine ⟨isSimplexPacked_mono h.1 (by have := hC0_lt m c; omega), ?_⟩
      rw [h.2.2, hC0_eq m c, hWW_eq kk m, mul_assoc]
    have hS2 := isSimplexPacked_sum Finset.univ (d := 6) (by omega)
      (fun _ : Fin 4 => 19 * 19) (fun m => XC m c 0 * WW kk m)
      (fun m _ => (hC0_mul m).1) (by simp [Finset.sum_const]; decide)
    have hP1W_dW (m b j1 j2 : Fin 4) :
        IsSimplexPacked 6 (10 * (4 * (19 * 19) * 19)) ((packP1_19 XB b m c * W j1) * dW b j2) ∧
        decodeZ19 6 ((packP1_19 XB b m c * W j1) * dW b j2) =
          MvPolynomial.pderiv b (w_19 j2) * P1_19 b m c * w_19 j1 := by
      have h1 := isSimplexPacked_mul (d1 := 1) (d2 := 3) (by omega)
        (packP1_19_spec hB b m c).1 (hW_pack j1) (by rw [show min 1 3 = 1 from rfl, hcard1]; decide)
      rw [show min 1 3 = 1 from rfl, hcard1, (packP1_19_spec hB b m c).2, hW_eq j1] at h1
      have h1' : IsSimplexPacked 4 (4 * (19 * 19)) (packP1_19 XB b m c * W j1) :=
        isSimplexPacked_mono h1.1 (by omega)
      have h2 := isSimplexPacked_mul (d1 := 4) (d2 := 2) (by omega) h1' (hdW_pack b j2)
        (by rw [show min 4 2 = 2 from rfl, hcard2]; decide)
      rw [show min 4 2 = 2 from rfl, hcard2, h1.2, hdW_eq b j2] at h2
      refine ⟨isSimplexPacked_mono h2.1 (by omega), ?_⟩
      rw [h2.2]; ring
    have hS3_in (m : Fin 4) := isSimplexPacked_sum Finset.univ (d := 6) (by omega)
      (fun _ : Fin 4 => 10 * (4 * (19 * 19) * 19))
      (fun b => (packP1_19 XB b m c * W m) * dW b kk)
      (fun b _ => (hP1W_dW m b m kk).1) (by simp [Finset.sum_const]; decide)
    have hS3 := isSimplexPacked_sum Finset.univ (d := 6) (by omega)
      (fun _ : Fin 4 => 4 * (10 * (4 * (19 * 19) * 19)))
      (fun m => ∑ b : Fin 4, (packP1_19 XB b m c * W m) * dW b kk)
      (fun m _ => isSimplexPacked_mono (hS3_in m).1 (by simp [Finset.sum_const]))
      (by simp [Finset.sum_const]; decide)
    have hS4_in (m : Fin 4) := isSimplexPacked_sum Finset.univ (d := 6) (by omega)
      (fun _ : Fin 4 => 10 * (4 * (19 * 19) * 19))
      (fun b => (packP1_19 XB b m c * W kk) * dW b m)
      (fun b _ => (hP1W_dW m b kk m).1) (by simp [Finset.sum_const]; decide)
    have hS4 := isSimplexPacked_sum Finset.univ (d := 6) (by omega)
      (fun _ : Fin 4 => 4 * (10 * (4 * (19 * 19) * 19)))
      (fun m => ∑ b : Fin 4, (packP1_19 XB b m c * W kk) * dW b m)
      (fun m _ => isSimplexPacked_mono (hS4_in m).1 (by simp [Finset.sum_const]))
      (by simp [Finset.sum_const]; decide)
    have hA1 := isSimplexPacked_add (by omega) hS1.1 hS2.1 (by simp [Finset.sum_const]; decide)
    have hA2 := isSimplexPacked_add (by omega) hA1.1 hS3.1 (by simp [Finset.sum_const]; decide)
    have hA3 := isSimplexPacked_add (by omega) hA2.1 hS4.1 (by simp [Finset.sum_const]; decide)
    have hdec0 := decodeZ19_eq_zero_of_sumSimplex (by omega) (hsum0 kk c)
    rw [hA3.2.2, hA2.2.2, hA1.2.2, hS1.2.2, hS2.2.2, hS3.2.2, hS4.2.2] at hdec0
    simp_rw [(hP0_mul _).2, (hC0_mul _).2, (hS3_in _).2.2, (hS4_in _).2.2,
      (hP1W_dW _ _ _ _).2] at hdec0
    exact hdec0
  · intro b kk c
    have hPB_mul (m : Fin 4) :
        IsSimplexPacked 7 (4 * (19 * 19)) (PB b kk m * packP19 XB m c) ∧
        decodeZ19 7 (PB b kk m * packP19 XB m c) = decodeZ19 6 (PB b kk m) * P_19 m c := by
      have h := isSimplexPacked_mul (d1 := 6) (d2 := 1) (by omega)
        (hPB_pack b kk m) (packP19_spec hB m c).1 (by rw [show min 6 1 = 1 from rfl, hcard1]; decide)
      rw [show min 6 1 = 1 from rfl, hcard1, (packP19_spec hB m c).2] at h
      exact ⟨isSimplexPacked_mono h.1 (by omega), h.2⟩
    have hP1WW (m : Fin 4) :
        IsSimplexPacked 7 (4 * (19 * 19)) (packP1_19 XB b m c * WW kk m) ∧
        decodeZ19 7 (packP1_19 XB b m c * WW kk m) = w_19 kk * P1_19 b m c * w_19 m := by
      have h := isSimplexPacked_mul (d1 := 1) (d2 := 6) (by omega)
        (packP1_19_spec hB b m c).1 (hWW_pack kk m) (by rw [show min 1 6 = 1 from rfl, hcard1]; decide)
      rw [show min 1 6 = 1 from rfl, hcard1, (packP1_19_spec hB b m c).2, hWW_eq kk m] at h
      refine ⟨isSimplexPacked_mono h.1 (by omega), ?_⟩
      rw [h.2]; ring
    have hS1 := isSimplexPacked_sum Finset.univ (d := 7) (by omega)
      (fun _ : Fin 4 => 4 * (19 * 19)) (fun m => PB b kk m * packP19 XB m c)
      (fun m _ => (hPB_mul m).1) (by simp [Finset.sum_const]; decide)
    have hS2 := isSimplexPacked_sum Finset.univ (d := 7) (by omega)
      (fun _ : Fin 4 => 4 * (19 * 19)) (fun m => packP1_19 XB b m c * WW kk m)
      (fun m _ => (hP1WW m).1) (by simp [Finset.sum_const]; decide)
    have htot := isSimplexPacked_add (by omega) hS1.1 hS2.1 (by simp [Finset.sum_const]; decide)
    have hdec0 := decodeZ19_eq_zero_of_sumSimplex (by omega) (hsumB b kk c)
    rw [htot.2.2, hS1.2.2, hS2.2.2] at hdec0
    simp_rw [(hPB_mul _).2, (hP1WW _).2] at hdec0
    exact hdec0

/-- Fast single-component `syz1Vec` dot product when `v` vanishes on `m ≠ 3` in degree `D` (for `K3`!). -/
lemma syz1Vec_dot_m3_eq_slotVal {D : ℕ} (hD3 : 3 ≤ D) (hD11 : D ≤ 11)
    {v : RowIdx → ZMod 19} {Q3 : ℕ} {W : Fin 4 → ℕ}
    (hQ3_pack : IsSimplexPacked D 19 Q3)
    (hv_zero : ∀ (m : Fin 4), m ≠ 3 → ∀ α : HomMI D, v (⟨α.val, by rw [α.property]; omega⟩, m) = 0)
    (hv_3 : ∀ α : HomMI D, v (⟨α.val, by rw [α.property]; omega⟩, 3) = ((slotVal Q3 (slotMI α.val) : ℕ) : ZMod 19))
    (hW_pack : ∀ m, IsSimplexPacked 3 19 (W m))
    (hW_eq : ∀ m, decodeZ19 3 (W m) = w_19 m)
    (γ : HomMI (D - 3)) :
    syz1Vec D γ ⬝ᵥ v =
      ((slotVal ((Q3 * revSimplex 3 (W 3)) / B_shift3) (slotMI γ.val) : ℕ) : ZMod 19) := by
  let Q : Fin 4 → ℕ := fun m => if m = 3 then Q3 else 0
  have hQ_pack (m : Fin 4) : IsSimplexPacked D 19 (Q m) := by
    dsimp only [Q]; split_ifs
    · exact hQ3_pack
    · exact isSimplexPacked_mono (isSimplexPacked_zero D) (by omega)
  have hQ_eq (m : Fin 4) (α : HomMI D) :
      v (⟨α.val, by rw [α.property]; omega⟩, m) = ((slotVal (Q m) (slotMI α.val) : ℕ) : ZMod 19) := by
    dsimp only [Q]; split_ifs with hm
    · subst hm; exact hv_3 α
    · rw [hv_zero m hm α]; simp [slotVal]
  have h := syz1Vec_dot_eq_slotVal hD3 hD11 hQ_pack hQ_eq hW_pack hW_eq γ
  have hsum : (∑ m : Fin 4, Q m * revSimplex 3 (W m)) = Q3 * revSimplex 3 (W 3) := by
    rw [Finset.sum_eq_single (3 : Fin 4)]
    · simp [Q]
    · intro m _ hne; simp [Q, hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rwa [hsum] at h

/-- Fast single-component `syz2Vec` dot product when `v` vanishes on row deg `k` and on `m ≠ 3` in row deg `k + 1` (for `K3`!). -/
lemma syz2Vec_dot_m3_eq_slotVal {k : ℕ} (hk5 : 5 ≤ k) (hk10 : k ≤ 10)
    {Phi0 : Fin 4 → Fin 4 → MvPolynomial (Fin 4) (ZMod 19)}
    {PhiB : Fin 4 → Fin 4 → Fin 4 → MvPolynomial (Fin 4) (ZMod 19)}
    {P0 : Fin 4 → Fin 4 → ℕ} {PB : Fin 4 → Fin 4 → Fin 4 → ℕ} {WW : Fin 4 → Fin 4 → ℕ}
    (hP0_pack : ∀ kk m, IsSimplexPacked 5 19 (P0 kk m))
    (hP0_eq : ∀ kk m, decodeZ19 5 (P0 kk m) = Phi0 kk m)
    (hPB_pack : ∀ b kk m, IsSimplexPacked 6 19 (PB b kk m))
    (hPB_eq : ∀ b kk m, decodeZ19 6 (PB b kk m) = PhiB b kk m)
    (hWW_pack : ∀ kk m, IsSimplexPacked 6 19 (WW kk m))
    (hWW_eq : ∀ kk m, decodeZ19 6 (WW kk m) = w_19 kk * w_19 m)
    {v : RowIdx → ZMod 19} {Q3 : ℕ}
    (hQ3_pack : IsSimplexPacked (k + 1) 19 Q3)
    (hvk_zero : ∀ (m : Fin 4) (α : HomMI k), v (⟨α.val, by rw [α.property]; omega⟩, m) = 0)
    (hvk1_zero : ∀ (m : Fin 4), m ≠ 3 → ∀ α : HomMI (k + 1), v (⟨α.val, by rw [α.property]; omega⟩, m) = 0)
    (hvk1_3 : ∀ α : HomMI (k + 1), v (⟨α.val, by rw [α.property]; omega⟩, 3) = ((slotVal Q3 (slotMI α.val) : ℕ) : ZMod 19))
    (kk : Fin 4) (γ : HomMI (k - 5)) :
    syz2Vec k Phi0 PhiB kk γ ⬝ᵥ v =
      ((slotVal ((Q3 * revSimplex 6 (WW kk 3)) / B_shift6) (slotMI γ.val) : ℕ) : ZMod 19) := by
  let Qk : Fin 4 → ℕ := fun _ => 0
  let Qk1 : Fin 4 → ℕ := fun m => if m = 3 then Q3 else 0
  have hQk_pack (m : Fin 4) : IsSimplexPacked k 19 (Qk m) :=
    isSimplexPacked_mono (isSimplexPacked_zero k) (by omega)
  have hQk_eq (m : Fin 4) (α : HomMI k) :
      v (⟨α.val, by rw [α.property]; omega⟩, m) = ((slotVal (Qk m) (slotMI α.val) : ℕ) : ZMod 19) := by
    rw [hvk_zero m α]; simp [Qk, slotVal]
  have hQk1_pack (m : Fin 4) : IsSimplexPacked (k + 1) 19 (Qk1 m) := by
    dsimp only [Qk1]; split_ifs
    · exact hQ3_pack
    · exact isSimplexPacked_mono (isSimplexPacked_zero (k + 1)) (by omega)
  have hQk1_eq (m : Fin 4) (α : HomMI (k + 1)) :
      v (⟨α.val, Nat.le_trans (le_of_eq α.property) (Nat.succ_le_succ hk10)⟩, m) =
        ((slotVal (Qk1 m) (slotMI α.val) : ℕ) : ZMod 19) := by
    dsimp only [Qk1]; split_ifs with hm
    · rw [hm]; exact hvk1_3 α
    · rw [hvk1_zero m hm α]; simp [slotVal]
  have h := syz2Vec_dot_eq_slotVal hk5 hk10 hP0_pack hP0_eq hPB_pack hPB_eq hWW_pack hWW_eq
    hQk_pack hQk_eq hQk1_pack hQk1_eq kk γ
  have hsum1 : (∑ m : Fin 4, Qk1 m * revSimplex 6 (WW kk m)) = Q3 * revSimplex 6 (WW kk 3) := by
    rw [Finset.sum_eq_single (3 : Fin 4)]
    · simp [Qk1]
    · intro m _ hne; simp [Qk1, hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hsum0 : (∑ m : Fin 4, Qk m * revSimplex 5 (P0 kk m)) = 0 := by simp [Qk]
  have hsumB (b : Fin 4) : (∑ m : Fin 4, Qk m * revSimplex 6 (PB b kk m)) = 0 := by simp [Qk]
  have hslot0 (s : ℕ) : slotVal 0 s = 0 := by simp [slotVal]
  rw [hsum0, hsum1] at h
  simp_rw [hsumB, Nat.zero_div, hslot0, Nat.cast_zero, mul_zero, ite_self,
    Finset.sum_const_zero, zero_add] at h
  exact h

/-- One full null-cone step on packed degree-14 truncated polynomials over `ZMod 19`. -/
lemma polyTrunc19_nullStep {m : ℕ} (hm : m ≤ 10)
    (l : Fin (m + 1) → ℤ)
    (lNat lsNat : Fin (m + 1) → ℕ)
    (hl_lt : ∀ r, lNat r < 19) (hl_eq : ∀ r, (lNat r : ZMod 19) = (l r : ZMod 19))
    (hls_lt : ∀ r, lsNat r < 19)
    (hls_eq : ∀ r, (lsNat r : ZMod 19) = -(16 * ((timeFirstSignInt m r * l r : ℤ) : ZMod 19)))
    {P : Fin (m + 1) → MvPolynomial (Fin 4) (ZMod 19)}
    {XP : Fin (m + 1) → Fin 15 → ℕ} (hP : ∀ r, PolyTrunc19 14 (P r) (XP r))
    (XZ XZ2 XZ3 : Fin 15 → ℕ) (XNext : Fin (m + 2) → Fin 15 → ℕ)
    (hZ_chk : ∀ d : Fin 15, checkSimplex d.val (XZ d) = 0)
    (hZ_sum : ∀ d : Fin 15, sumSimplex d.val ((∑ r : Fin (m + 1), lNat r * XP r d) + 18 * XZ d) = 0)
    (hZ2_chk : ∀ d : Fin 15, checkSimplex d.val (XZ2 d) = 0)
    (hZ2_sum : ∀ d : Fin 15, sumSimplex d.val
      ((∑ k : Fin (d.val + 1), XZ ⟨k.val, Nat.lt_of_lt_of_le k.isLt d.isLt⟩ *
          XZ ⟨d.val - k.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) d.isLt⟩) + 18 * XZ2 d) = 0)
    (hZ3_chk : ∀ d : Fin 15, checkSimplex d.val (XZ3 d) = 0)
    (hZ3_sum : ∀ d : Fin 15, sumSimplex d.val
      ((∑ k : Fin (d.val + 1), XZ2 ⟨k.val, Nat.lt_of_lt_of_le k.isLt d.isLt⟩ *
          XZ ⟨d.val - k.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) d.isLt⟩) + 18 * XZ3 d) = 0)
    (hN_chk : ∀ r : Fin (m + 2), ∀ d : Fin 15, checkSimplex d.val (XNext r d) = 0)
    (hN_sum : ∀ (r : Fin (m + 1)) (d : Fin 15),
      sumSimplex d.val (XP r d + lsNat r * XZ3 d + 18 * XNext r.castSucc d) = 0)
    (hN_last : ∀ d : Fin 15,
      sumSimplex d.val (10 * XZ2 d + 18 * XNext (Fin.last (m + 1)) d) = 0) :
    ∀ r : Fin (m + 2), PolyTrunc19 14 (nullStepPoly (10 : ZMod 19) (16 : ZMod 19) l P r) (XNext r) := by
  let z : MvPolynomial (Fin 4) (ZMod 19) := ∑ r : Fin (m + 1), MvPolynomial.C (l r : ZMod 19) * P r
  have hZ : PolyTrunc19 14 z XZ :=
    polyTrunc19_linComb (D := 14) (by omega) (by omega) lNat hl_lt hP hZ_chk hZ_sum fun α _ => by
      simp only [z, hl_eq]
  have hZ2 : PolyTrunc19 14 (z ^ 2) XZ2 :=
    polyTrunc19_mul (D := 14) (by omega) hZ hZ hZ2_chk hZ2_sum fun α _ => by rw [sq]
  have hZ3 : PolyTrunc19 14 (z ^ 3) XZ3 :=
    polyTrunc19_mul (D := 14) (by omega) hZ2 hZ hZ3_chk hZ3_sum fun α _ => by rw [pow_succ]
  refine Fin.lastCases ?_ ?_
  · refine polyTrunc19_linComb (D := 14) (n := 1) (by omega) (by omega)
      (fun _ => 10) (fun _ => by omega) (P := fun _ => z ^ 2) (XP := fun _ => XZ2)
      (fun _ => hZ2) (hN_chk (Fin.last (m + 1))) (fun d => by simpa using hN_last d) fun α _ => ?_
    simp [nullStepPoly, z]
  · intro r
    refine polyTrunc19_linComb (D := 14) (n := 2) (by omega) (by omega)
      ![1, lsNat r] (fun i => by fin_cases i <;> [simp; simpa using hls_lt r])
      (P := ![P r, z ^ 3]) (XP := ![XP r, XZ3])
      (fun i => by fin_cases i <;> [exact hP r; exact hZ3])
      (hN_chk r.castSucc)
      (fun d => by simpa [Fin.sum_univ_two, one_mul] using hN_sum r d) fun α _ => ?_
    simp only [nullStepPoly, Fin.snoc_castSucc, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Nat.cast_one, map_one, one_mul, hls_eq r,
      map_neg, neg_mul, sub_eq_add_neg, z]

/-- Scaled partial derivative `C cNat * ∂_i P` on packed truncated polynomials over `ZMod 19`. -/
lemma polyTrunc19_scale_pderiv {D : ℕ} (hD : D ≤ 13) (cNat : ℕ) (hc : cNat < 19) (i : Fin 4)
    {P : MvPolynomial (Fin 4) (ZMod 19)} {XP : Fin (D + 2) → ℕ}
    {P1 Xout : Fin (D + 1) → ℕ}
    (hP : PolyTrunc19 (D + 1) P XP)
    (h1 : ∀ d : Fin (D + 1), checkDiff1Simplex (d.val + 1) (XP ⟨d.val + 1, by omega⟩) (P1 d) = 0)
    (hout_chk : ∀ d : Fin (D + 1), checkSimplex d.val (Xout d) = 0)
    (hsum : ∀ d : Fin (D + 1),
      sumSimplex d.val (cNat * diffByIdx i (d.val + 1) (XP ⟨d.val + 1, by omega⟩) (P1 d) + 18 * Xout d) = 0) :
    PolyTrunc19 D (MvPolynomial.C (cNat : ZMod 19) * MvPolynomial.pderiv i P) Xout := by
  intro d
  have hout_pack := isSimplexPacked_of_checkSimplex d.val (Xout d) (by omega) (hout_chk d)
  refine ⟨hout_pack, fun α => ?_⟩
  obtain ⟨hdiff_pack, hdiff_dec⟩ := diffByIdx_sound i (d := d.val) (by omega) (h1 d)
  have hcmul := isSimplexPacked_const_mul (d := d.val) (by omega) cNat hdiff_pack (by
    have hmul_le : cNat * (19 * (d.val + 1)) ≤ 19 * (19 * 14) :=
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left 19 (by omega))
    have : B1 = 16777216 := rfl; omega)
  have h18_pack := isSimplexPacked_const_mul (d := d.val) (by omega) 18 hout_pack (by decide)
  have htot := isSimplexPacked_add (by omega) hcmul.1 h18_pack.1 (by
    have hmul_le : cNat * (19 * (d.val + 1)) ≤ 19 * (19 * 14) :=
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left 19 (by omega))
    have : B1 = 16777216 := rfl; omega)
  have hdec0 := decodeZ19_eq_zero_of_sumSimplex (by omega) (hsum d)
  rw [htot.2.2, hcmul.2.2, hdiff_dec, h18_pack.2.2] at hdec0
  have h18_eq : ((18 : ℕ) : ZMod 19) = (-1 : ZMod 19) := by decide
  rw [h18_eq, map_neg, map_one, neg_mul, one_mul, add_neg_eq_zero] at hdec0
  have hcoeff := congrArg (fun p : MvPolynomial (Fin 4) (ZMod 19) => p.coeff (miToFinsupp α.val)) hdec0
  rw [coeff_decodeZ19, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_pderiv] at hcoeff
  rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_pderiv]
  let β : HomMI (d.val + 1) := ⟨α.val + unitMI i, by rw [miDeg_add, α.property, miDeg_unitMI]⟩
  have hfs : miToFinsupp α.val + Finsupp.single i 1 = miToFinsupp β.val := by
    ext k; by_cases hki : k = i
    · subst hki; simp [β, miToFinsupp_apply, unitMI]
    · simp [β, miToFinsupp_apply, unitMI, hki]
  rw [hfs, coeff_decodeZ19] at hcoeff
  rw [hfs, (hP ⟨d.val + 1, by omega⟩).2 β, ← hcoeff]

end PackedBridges

end Gromov.LocalDecomp.SpacetimeGerm
end
