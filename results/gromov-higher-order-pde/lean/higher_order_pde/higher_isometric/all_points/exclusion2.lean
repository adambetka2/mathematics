module

public import higher_order_pde.higher_isometric.all_points.dnmatrix2

@[expose] public section

/-!
Complete codimension-3 minimal-prime exclusion and global all-points Whitney openness for
Gromov Items 73–74 (`Psi2` in dimension `n = 2`, ALL `q > qThreshold 2 = 8`, starting with `q = 9`).

Proof structure (100% elementary, zero `tangent`, zero large numerical matrix witnesses):
1. Given `q ≥ 9`, `P = ker p ∈ (idealPsi2 2 q).minimalPrimes`, `B.card ≤ 2`, `Omit p B`:
   - `last_active_ge_three` yields last active order `a ≥ 3` (`ActiveAt p a`, `∀ j > a, FreeAt p j`)
     and `Independent p (indices 2 q 2)`.
   - Choose `r_* : Fin q` touching `B` (if `B.Nonempty`). Outside `r_*`, `B` contains at most one
     index `t₁`. Pick `r₁ ≠ r_*` (with `t₁.1 = r₁` if `t₁` exists) and `R : Fin 7 ↪ Fin q`
     disjoint from `{r_*, r₁}` (`q - 2 ≥ 7`). Then `Independent p (T1 R r₁ g_omit)` holds.
2. `dn_rank39_e0_or_e1`: on the 48 rows `(R ∪ {r₁}) × Fin 6`, EITHER `dnMatrix2L p ![1, 0]` OR
   `dnMatrix2L p ![0, 1]` has injective `mulVec` (column rank 39):
   - Any nonzero kernel vector `u` at `e_0` is eliminated on `α ∈ {(0,0),(1,0),(0,1)}` by `I_5/I_6`
     specialization + Fact 1, on `α ∈ {(1,1),(0,2)}` by `I_7` Cramer kernel + the 3 magic syzygies
     (a `2 × 2` determinant `Δ₂ = D² - 9 a₈ b₅` with `Δ₂(I_7) = 1`) + `two_indep_eqs_contra`,
     and on `α = (2,0)` reduces to a single linear equation `Z_{r₁} · w₀(p) = 0` with `w₀(0,4) ≠ 0`
     and `w₀(4,0) = 0`.
   - Pairing `e_0` with its `0 ↔ 1` swap `e_1` (via `dnMatrix2L_e1_swap` and `qSwap_sq`) produces a
     second equation `Z_{r₁} · w₁(p) = 0` with `w₁(4,0) ≠ 0` and `w₁(0,4) = 0`, contradicting
     `two_indep_eqs_contra`!
3. `select_rows` picks 39 rows `ρ : Fin 39 → Fin q × Fin 6` using ONLY components `r ≠ r_*` where
   `det ((dnMatrix2L p x).submatrix ρ id) ≠ 0` for `x ∈ {![1, 0], ![0, 1]}`.
4. `shear_retarget` + `movement_on_component` yields a derivation `δ : Derivation ℝ L L` fixing
   every jet coordinate `(r, γ)` of degree `≤ 4 ≤ a + 1` on every component `r ≠ r_*` and moving
   `gradient p f'` to `x`. By the homogeneous degree-13 derivation lemma `deriv_pow_det_dn39`,
   `δ^[13] (det M₃₉(p, Df')) = 13! * det M₃₉(p, x) ≠ 0`, so `det M₃₉(p, Df') ≠ 0`.
5. `clearsDN_contradiction_of_dn39` yields `False`, establishing `psi2_exclusion_n2`,
   `psi2_avoids_n2`, `psi2_cover_n2`, `higher_isometric_all_points_openness_2_9`, and
   `higher_isometric_all_points_openness_n2`!
-/

set_option autoImplicit false
noncomputable section

open scoped BigOperators
open MvPolynomial Matrix
open Gromov Gromov.Jets Gromov.Universal Gromov.TwoJet
open Gromov.Curved.Poly Gromov.Curved.Descent
open HigherOrderPDE HigherOrderPDE.Engine HigherOrderPDE.Waring HigherOrderPDE.HigherIsometric

namespace HigherOrderPDE.HigherIsometric.AllPoints

/-! ### 1. Independence, Cramer Kernels, and Two-Equation Elimination -/

section Rank39Analysis

/-- Full 4-jet variable set on the 7 clean ambient components `R : Fin 7 ↪ Fin q`. -/
def S7 {q : ℕ} (R : Fin 7 ↪ Fin q) : Finset (Index 2 q) :=
  Finset.univ.image fun p : Fin 7 × Fin 14 => (R p.1, j4MI p.2)

/-- 4-jet variable set on `R` plus `r₁` with at most one omitted `γ`-coordinate `g_omit`. -/
def T1 {q : ℕ} (R : Fin 7 ↪ Fin q) (r₁ : Fin q) (g_omit : Option (Fin 14)) : Finset (Index 2 q) :=
  S7 R ∪ (Finset.univ.filter fun g : Fin 14 => some g ≠ g_omit).image fun g => (r₁, j4MI g)

private lemma mem_S7_of {q : ℕ} (R : Fin 7 ↪ Fin q) (i : Fin 7) (g : Fin 14) :
    (R i, j4MI g) ∈ S7 R :=
  Finset.mem_image.mpr ⟨(i, g), Finset.mem_univ _, rfl⟩

private lemma S7_subset_T1 {q : ℕ} (R : Fin 7 ↪ Fin q) (r₁ : Fin q) (g_omit : Option (Fin 14)) :
    S7 R ⊆ T1 R r₁ g_omit :=
  Finset.subset_union_left

private lemma independent_S7_of_T1 {q : ℕ} {L : Type} [Field L] [Algebra ℝ L]
    {p : Point 2 q L} {R : Fin 7 ↪ Fin q} {r₁ : Fin q} {g_omit : Option (Fin 14)}
    (hind : Independent p (T1 R r₁ g_omit)) : Independent p (S7 R) :=
  fun f hf => hind f (subring_mono (S7_subset_T1 R r₁ g_omit) hf)

private lemma swapRing_X {q : ℕ} (r : Fin q) (γ : MI 2) :
    swapRing q (X (r, γ) : RingX 2 q) = (X (r, swapMI γ) : RingX 2 q) := by
  simp [swapRing, swapIndexEquiv, swapIndex]

private lemma swapRing_subringOf_S7 {q : ℕ} (R : Fin 7 ↪ Fin q) {f : RingX 2 q}
    (hf : f ∈ subringOf (S7 R)) : swapRing q f ∈ subringOf (S7 R) := by
  rw [subringOf, supported_eq_adjoin_X] at hf ⊢
  induction hf using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨t, ht, rfl⟩ := hz
    obtain ⟨⟨i, g⟩, _, rfl⟩ := Finset.mem_image.mp ht
    rw [swapRing_X, swapMI_j4MI]
    exact Algebra.subset_adjoin ⟨(R i, j4MI (swapJ4 g)), mem_S7_of R i (swapJ4 g), rfl⟩
  | algebraMap c =>
    rw [AlgEquiv.commutes]
    exact Subalgebra.algebraMap_mem _ c
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

private lemma swapRing_subringOf_T1 {q : ℕ} (R : Fin 7 ↪ Fin q) (r₁ : Fin q)
    (g_omit : Option (Fin 14)) {f : RingX 2 q}
    (hf : f ∈ subringOf (T1 R r₁ (g_omit.map swapJ4))) :
    swapRing q f ∈ subringOf (T1 R r₁ g_omit) := by
  rw [subringOf, supported_eq_adjoin_X] at hf ⊢
  induction hf using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨t, ht, rfl⟩ := hz
    rcases Finset.mem_union.mp ht with hS | h1
    · obtain ⟨⟨i, g⟩, _, rfl⟩ := Finset.mem_image.mp hS
      rw [swapRing_X, swapMI_j4MI]
      exact Algebra.subset_adjoin
        ⟨(R i, j4MI (swapJ4 g)), S7_subset_T1 R r₁ g_omit (mem_S7_of R i (swapJ4 g)), rfl⟩
    · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp h1
      have hne : some g ≠ g_omit.map swapJ4 := (Finset.mem_filter.mp hg).2
      have hne' : some (swapJ4 g) ≠ g_omit := by
        intro he
        apply hne
        rw [← he, Option.map_some, swapJ4_swapJ4]
      rw [swapRing_X, swapMI_j4MI]
      refine Algebra.subset_adjoin ⟨(r₁, j4MI (swapJ4 g)), ?_, rfl⟩
      exact Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨swapJ4 g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne'⟩, rfl⟩)
  | algebraMap c =>
    rw [AlgEquiv.commutes]
    exact Subalgebra.algebraMap_mem _ c
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

private lemma independent_swapPoint_T1 {q : ℕ} {L : Type} [Field L] [Algebra ℝ L]
    {p : Point 2 q L} {R : Fin 7 ↪ Fin q} {r₁ : Fin q} {g_omit : Option (Fin 14)}
    (hind : Independent p (T1 R r₁ g_omit)) :
    Independent (swapPoint p) (T1 R r₁ (g_omit.map swapJ4)) := by
  intro f hf h0
  have h1 : swapRing q f = 0 :=
    hind (swapRing q f) (swapRing_subringOf_T1 R r₁ g_omit hf) h0
  exact (swapRing q).injective (h1.trans (map_zero _).symm)

private lemma pderiv_zero_of_not_mem_subring {q : ℕ} {S : Finset (Index 2 q)}
    {t : Index 2 q} (ht : t ∉ S) {f : RingX 2 q} (hf : f ∈ subringOf S) :
    pderiv t f = 0 := by
  rw [subringOf, supported_eq_adjoin_X] at hf
  induction hf using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨u, hu, rfl⟩ := hz
    have hne : u ≠ t := fun e => ht (e ▸ hu)
    rw [pderiv_X, Pi.single_apply, ite_eq_right hne]
  | algebraMap c => exact MvPolynomial.derivation_C _ c
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | mul x y _ _ hx hy => rw [Derivation.leibniz, hx, hy, smul_zero, smul_zero, add_zero]

private lemma pderiv_linear_r1 {q : ℕ} {R : Fin 7 ↪ Fin q} {r₁ : Fin q}
    (hr₁ : r₁ ∉ Set.range R) (w : Fin 14 → RingX 2 q) (hw : ∀ g, w g ∈ subringOf (S7 R))
    (g₀ : Fin 14) :
    pderiv (r₁, j4MI g₀) (∑ g : Fin 14, w g * X (r₁, j4MI g)) = w g₀ := by
  have hnot (g : Fin 14) : (r₁, j4MI g) ∉ S7 R := by
    intro hm
    obtain ⟨⟨i, _⟩, _, he⟩ := Finset.mem_image.mp hm
    exact hr₁ ⟨i, congrArg Prod.fst he⟩
  rw [map_sum, Finset.sum_eq_single_of_mem g₀ (Finset.mem_univ _)]
  · rw [Derivation.leibniz, pderiv_zero_of_not_mem_subring (hnot g₀) (hw g₀), smul_zero, add_zero,
      pderiv_X, Pi.single_apply, ite_eq_left rfl, smul_eq_mul, mul_one]
  · intro g _ hne
    have hne' : (r₁, j4MI g) ≠ (r₁, j4MI g₀) := fun e => hne (j4MI_injective (congrArg Prod.snd e))
    rw [Derivation.leibniz, pderiv_zero_of_not_mem_subring (hnot g₀) (hw g), smul_zero, add_zero,
      pderiv_X, Pi.single_apply, ite_eq_right hne', smul_zero]

/-- **Two-Equation Elimination Lemma**: given `Independent p (T1 R r₁ g_omit)` (omitting at most
one variable on `r₁`), two linear equations over `subringOf (S7 R)` on `X (r₁, j4MI ·)` whose
`2 × 2` minor on some pair `(g_a, g_b)` is nonzero at `p` yield `False`! -/
private lemma two_indep_eqs_contra {q : ℕ} {L : Type} [Field L] [Algebra ℝ L]
    {p : Point 2 q L} {R : Fin 7 ↪ Fin q} {r₁ : Fin q} {g_omit : Option (Fin 14)}
    (hr₁ : r₁ ∉ Set.range R) (hind : Independent p (T1 R r₁ g_omit))
    (w₀ w₁ : Fin 14 → RingX 2 q)
    (hw₀ : ∀ g, w₀ g ∈ subringOf (S7 R)) (hw₁ : ∀ g, w₁ g ∈ subringOf (S7 R))
    (g_a g_b : Fin 14) (hminor : p (w₀ g_a * w₁ g_b - w₀ g_b * w₁ g_a) ≠ 0)
    (heq₀ : ∑ g : Fin 14, p (w₀ g) * p (X (r₁, j4MI g)) = 0)
    (heq₁ : ∑ g : Fin 14, p (w₁ g) * p (X (r₁, j4MI g)) = 0) :
    False := by
  have hS7 : Independent p (S7 R) := independent_S7_of_T1 hind
  have single_contra (w : Fin 14 → RingX 2 q) (hw : ∀ g, w g ∈ subringOf (S7 R))
      (heq : ∑ g : Fin 14, p (w g) * p (X (r₁, j4MI g)) = 0)
      (hom : ∀ g_star, g_omit = some g_star → w g_star = 0) : ∀ g, w g = 0 := by
    let F : RingX 2 q := ∑ g : Fin 14, w g * X (r₁, j4MI g)
    have hF_mem : F ∈ subringOf (T1 R r₁ g_omit) := by
      refine (subringOf _).sum_mem fun g _ => ?_
      by_cases hg : some g = g_omit
      · rw [hom g hg.symm, zero_mul]; exact zero_mem _
      · refine mul_mem (subring_mono (S7_subset_T1 R r₁ g_omit) (hw g)) (subring_X ?_)
        exact Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩, rfl⟩)
    have hF0 : p F = 0 := by simpa [F, map_sum, map_mul] using heq
    have hFz : F = 0 := hind F hF_mem hF0
    intro g
    have hpd := congrArg (pderiv (r₁, j4MI g)) hFz
    rw [pderiv_linear_r1 hr₁ w hw g, map_zero] at hpd
    exact hpd
  cases hgom : g_omit with
  | none =>
    have hw0z := single_contra w₀ hw₀ heq₀ (fun _ h => by simp [hgom] at h)
    apply hminor
    simp [hw0z]
  | some g_star =>
    by_cases h0s : w₀ g_star = 0
    · have hw0z := single_contra w₀ hw₀ heq₀ (fun g hg => by
        have : g = g_star := Option.some.inj (hg.symm.trans hgom)
        exact this ▸ h0s)
      apply hminor
      simp [hw0z]
    · have hp0s : p (w₀ g_star) ≠ 0 := fun hz => h0s (hS7 (w₀ g_star) (hw₀ g_star) hz)
      let w_elim : Fin 14 → RingX 2 q := fun g => w₁ g_star * w₀ g - w₀ g_star * w₁ g
      have hwe_mem (g : Fin 14) : w_elim g ∈ subringOf (S7 R) :=
        sub_mem (mul_mem (hw₁ g_star) (hw₀ g)) (mul_mem (hw₀ g_star) (hw₁ g))
      have hwe_eq : ∑ g : Fin 14, p (w_elim g) * p (X (r₁, j4MI g)) = 0 := by
        have h1 : (∑ g : Fin 14, p (w_elim g) * p (X (r₁, j4MI g))) =
            p (w₁ g_star) * (∑ g : Fin 14, p (w₀ g) * p (X (r₁, j4MI g))) -
            p (w₀ g_star) * (∑ g : Fin 14, p (w₁ g) * p (X (r₁, j4MI g))) := by
          simp only [w_elim, map_sub, map_mul, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
          congr 1 <;> refine Finset.sum_congr rfl fun _ _ => by ring
        rw [h1, heq₀, heq₁, mul_zero, mul_zero, sub_zero]
      have hwe_om : ∀ g, g_omit = some g → w_elim g = 0 := by
        intro g hg
        have : g = g_star := Option.some.inj (hg.symm.trans hgom)
        subst this
        simp [w_elim, mul_comm]
      have hwe_z := single_contra w_elim hwe_mem hwe_eq hwe_om
      have hrel (g : Fin 14) : w₀ g_star * w₁ g = w₁ g_star * w₀ g :=
        (sub_eq_zero.mp (hwe_z g)).symm
      have hprod : w₀ g_star * (w₀ g_a * w₁ g_b - w₀ g_b * w₁ g_a) = 0 := by
        calc w₀ g_star * (w₀ g_a * w₁ g_b - w₀ g_b * w₁ g_a)
            = w₀ g_a * (w₀ g_star * w₁ g_b) - w₀ g_b * (w₀ g_star * w₁ g_a) := by ring
          _ = w₀ g_a * (w₁ g_star * w₀ g_b) - w₀ g_b * (w₁ g_star * w₀ g_a) := by
              rw [hrel g_b, hrel g_a]
          _ = 0 := by ring
      have hpprod := congrArg p hprod
      rw [map_mul, map_zero] at hpprod
      exact hminor ((mul_eq_zero.mp hpprod).resolve_left hp0s)

/-- Canonical `I_k` evaluation point `zDiag` sending `(R i, j4MI (G i)) ↦ 1` and all other
variables to `0`. -/
private def zDiag {q k : ℕ} (hk : k ≤ 7) (R : Fin 7 ↪ Fin q) (G : Fin k ↪ Fin 14) :
    Index 2 q → ℝ :=
  fun t => by
    classical
    exact if ∃ i : Fin k, t = (R ⟨i.val, by omega⟩, j4MI (G i)) then 1 else 0

private lemma eval_zDiag_X {q k : ℕ} (hk : k ≤ 7) (R : Fin 7 ↪ Fin q) (G : Fin k ↪ Fin 14)
    (i : Fin k) (g : Fin 14) :
    MvPolynomial.eval (zDiag hk R G) (X (R ⟨i.val, by omega⟩, j4MI g) : RingX 2 q) =
      if g = G i then 1 else 0 := by
  classical
  simp only [MvPolynomial.eval_X, zDiag]
  by_cases hg : g = G i
  · subst hg
    rw [ite_eq_left ⟨i, rfl⟩, ite_eq_left rfl]
  · rw [ite_eq_right hg]
    refine ite_eq_right ?_
    rintro ⟨j, hj⟩
    have h1 : (⟨i.val, by omega⟩ : Fin 7) = ⟨j.val, by omega⟩ := R.injective (congrArg Prod.fst hj)
    have hij : i = j := Fin.ext (congrArg (Fin.val : Fin 7 → ℕ) h1)
    subst hij
    exact hg (j4MI_injective (congrArg Prod.snd hj))

/-- The `k × k` jet submatrix `ZSub hk R G` on rows `R 0 .. R (k-1)` and columns `G 0 .. G (k-1)`. -/
private def ZSub {q k : ℕ} (hk : k ≤ 7) (R : Fin 7 ↪ Fin q) (G : Fin k ↪ Fin 14) :
    Matrix (Fin k) (Fin k) (RingX 2 q) :=
  Matrix.of fun i j => X (R ⟨i.val, by omega⟩, j4MI (G j))

private lemma ZSub_det_mem_S7 {q k : ℕ} (hk : k ≤ 7) (R : Fin 7 ↪ Fin q) (G : Fin k ↪ Fin 14) :
    (ZSub hk R G).det ∈ subringOf (S7 R) := by
  rw [Matrix.det_apply]
  refine (subringOf (S7 R)).sum_mem fun σ _ => ?_
  rw [Units.smul_def]
  refine zsmul_mem ?_ _
  exact (subringOf (S7 R)).prod_mem fun j _ => subring_X (mem_S7_of R _ (G j))

private lemma ZSub_adjugate_mem_S7 {q k : ℕ} (hk : k ≤ 7) (R : Fin 7 ↪ Fin q) (G : Fin k ↪ Fin 14)
    (i j : Fin k) :
    (ZSub hk R G).adjugate i j ∈ subringOf (S7 R) := by
  rw [Matrix.adjugate_apply, Matrix.det_apply]
  refine (subringOf (S7 R)).sum_mem fun σ _ => ?_
  rw [Units.smul_def]
  refine zsmul_mem ?_ _
  refine (subringOf (S7 R)).prod_mem fun m _ => ?_
  simp only [Matrix.updateRow_apply]
  split_ifs
  · simp only [Pi.single_apply]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  · exact subring_X (mem_S7_of R _ (G m))

private lemma eval_zDiag_ZSub_det {q k : ℕ} (hk : k ≤ 7) (R : Fin 7 ↪ Fin q) (G : Fin k ↪ Fin 14) :
    MvPolynomial.eval (zDiag hk R G) (ZSub hk R G).det = 1 := by
  rw [RingHom.map_det]
  have hId : (MvPolynomial.eval (zDiag hk R G)).mapMatrix (ZSub hk R G) = 1 := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, ZSub, Matrix.of_apply,
      eval_zDiag_X, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp
    · rw [ite_eq_right (fun h => hij (G.injective h).symm), ite_eq_right hij]
  rw [hId, Matrix.det_one]

private lemma ZSub_det_p_ne_zero {q k : ℕ} {L : Type} [Field L] [Algebra ℝ L]
    {p : Point 2 q L} (hk : k ≤ 7) {R : Fin 7 ↪ Fin q} (hS7 : Independent p (S7 R))
    (G : Fin k ↪ Fin 14) :
    p (ZSub hk R G).det ≠ 0 := by
  intro hz
  have h0 : (ZSub hk R G).det = 0 := hS7 _ (ZSub_det_mem_S7 hk R G) hz
  have hev := congrArg (MvPolynomial.eval (zDiag hk R G)) h0
  rw [eval_zDiag_ZSub_det, map_zero] at hev
  exact one_ne_zero hev

/-- Any vector `v : Fin 14 → L` supported on `≤ 7` columns `G : Fin k ↪ Fin 14` and killed by the
7 independent rows `R : Fin 7 ↪ Fin q` vanishes identically! -/
private lemma indep_cols_kill {q k : ℕ} {L : Type} [Field L] [Algebra ℝ L]
    {p : Point 2 q L} (hk : k ≤ 7) {R : Fin 7 ↪ Fin q} (hS7 : Independent p (S7 R))
    (G : Fin k ↪ Fin 14) (v : Fin 14 → L)
    (hsupp : ∀ g : Fin 14, g ∉ Set.range G → v g = 0)
    (hkill : ∀ i : Fin 7, ∑ g : Fin 14, p (X (R i, j4MI g)) * v g = 0) :
    ∀ g : Fin 14, v g = 0 := by
  let M : Matrix (Fin k) (Fin k) L := p.toRingHom.mapMatrix (ZSub hk R G)
  have hMdet : M.det ≠ 0 := by
    rw [← RingHom.map_det]
    exact ZSub_det_p_ne_zero hk hS7 G
  let vG : Fin k → L := fun j => v (G j)
  have hMv : M *ᵥ vG = 0 := by
    ext i
    have hk_i := hkill ⟨i.val, by omega⟩
    have hsum : (∑ g : Fin 14, p (X (R ⟨i.val, by omega⟩, j4MI g)) * v g) =
        ∑ j : Fin k, p (X (R ⟨i.val, by omega⟩, j4MI (G j))) * v (G j) := by
      have hsub : (Finset.univ.image G) ⊆ (Finset.univ : Finset (Fin 14)) := Finset.subset_univ _
      rw [← Finset.sum_subset hsub (fun g _ hg => by
        rw [hsupp g (fun ⟨j, hj⟩ => hg (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩)), mul_zero])]
      exact Finset.sum_image fun a _ b _ h => G.injective h
    rw [hsum] at hk_i
    simpa [M, ZSub, Matrix.mulVec, dotProduct, vG] using hk_i
  have hvG0 : vG = 0 := by
    have hmul := congrArg (M.adjugate *ᵥ ·) hMv
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
      Matrix.one_mulVec, Matrix.mulVec_zero] at hmul
    exact (smul_eq_zero.mp hmul).resolve_left hMdet
  intro g
  by_cases hg : g ∈ Set.range G
  · obtain ⟨j, rfl⟩ := hg
    exact congrFun hvG0 j
  · exact hsupp g hg

/-- Linear evaluation `W_e0 u ai gi = ∑ c, cE0 ai gi c * u c`. -/
private def W_e0 {L : Type} [Field L] (u : Fin 39 → L) (ai : Fin 6) (gi : Fin 14) : L :=
  ∑ c : Fin 39, (cE0 ai gi c : L) * u c

private lemma dnMatrix2L_e0_mulVec {q : ℕ} {L : Type} [Field L] [Algebra ℝ L]
    (p : Point 2 q L) (u : Fin 39 → L) (r : Fin q) (ai : Fin 6) :
    (dnMatrix2L p ![1, 0] *ᵥ u) (r, ai) =
      ∑ gi : Fin 14, p (X (r, j4MI gi)) * W_e0 u ai gi := by
  simp only [Matrix.mulVec, dotProduct, dnMatrix2L_e0, W_e0, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun gi _ => Finset.sum_congr rfl fun c _ => by ring

/-- Fact 4 (`LEFT_INV`): vanishing of `W_e0 u` on all `(ai, gi)` implies `u = 0`! -/
private lemma W_e0_eq_zero_imp {L : Type} [Field L] [CharZero L]
    (u : Fin 39 → L) (h : ∀ ai gi, W_e0 u ai gi = 0) : u = 0 := by
  funext i
  have hlin : ∀ (terms : List (Fin 39 × Int)),
      (terms.map fun t => (t.2 : L) * W_e0 u (selRow t.1).1 (selRow t.1).2).sum =
      ∑ j : Fin 39, (sparseSum terms (fun k => cE0 (selRow k).1 (selRow k).2 j) : L) * u j := by
    intro terms
    induction terms with
    | nil => simp [sparseSum]
    | cons t rest ih =>
      simp only [List.map_cons, List.sum_cons, ih, sparseSum, Int.cast_add, Int.cast_mul,
        add_mul, Finset.sum_add_distrib]
      congr 1
      simp only [W_e0, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
  have hlhs : ((leftInvTerms i).map fun t => (t.2 : L) * W_e0 u (selRow t.1).1 (selRow t.1).2).sum = 0 :=
    List.sum_eq_zero (by intro x hx; obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx; rw [h, mul_zero])
  rw [hlin] at hlhs
  have hdiag : (∑ j : Fin 39,
      (sparseSum (leftInvTerms i) (fun k => cE0 (selRow k).1 (selRow k).2 j) : L) * u j) =
      (36 : L) * u i := by
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · rw [leftInv_identity i i, ite_eq_left rfl]; norm_num
    · intro j _ hji
      rw [leftInv_identity i j, ite_eq_right hji.symm, Int.cast_zero, zero_mul]
  rw [hdiag] at hlhs
  have h36 : (36 : L) ≠ 0 := by norm_num
  exact (mul_eq_zero.mp hlhs).resolve_left h36

/-- Step A: vanishing on the 7 clean rows kills `W_e0 u ai` for all `ai ∈ {0, 1, 2}`! -/
private lemma stepA_kill_deg_le_one {q : ℕ} {L : Type} [Field L] [Algebra ℝ L]
    {p : Point 2 q L} {R : Fin 7 ↪ Fin q} (hS7 : Independent p (S7 R))
    (u : Fin 39 → L) (hkill : ∀ (i : Fin 7) (ai : Fin 6), (dnMatrix2L p ![1, 0] *ᵥ u) (R i, ai) = 0) :
    (∀ gi, W_e0 u 0 gi = 0) ∧ (∀ gi, W_e0 u 1 gi = 0) ∧ (∀ gi, W_e0 u 2 gi = 0) := by
  have hrow (i : Fin 7) (ai : Fin 6) :
      ∑ gi : Fin 14, p (X (R i, j4MI gi)) * W_e0 u ai gi = 0 := by
    rw [← dnMatrix2L_e0_mulVec]; exact hkill i ai
  -- 1. `ai = 0`: supported on `0..4` (5 columns).
  have hW0 : ∀ gi, W_e0 u 0 gi = 0 := by
    let G0 : Fin 5 ↪ Fin 14 :=
      ⟨fun j => ⟨j.val, by omega⟩, fun a b h => Fin.ext (congrArg (Fin.val : Fin 14 → ℕ) h)⟩
    refine indep_cols_kill (by decide : 5 ≤ 7) hS7 G0 (W_e0 u 0) (fun g hg => ?_) (fun i => hrow i 0)
    have hge5 : 5 ≤ g.val := by
      by_contra hlt
      exact hg ⟨⟨g.val, by omega⟩, Fin.ext rfl⟩
    exact Finset.sum_eq_zero fun c _ => by rw [cE0_syz_zero_high g hge5 c, Int.cast_zero, zero_mul]
  -- 2. `ai = 1`: vanishes on `5, 6, 7` (from `hW0`) and `9..13`, supported on `{0,1,2,3,4,8}` (6 cols).
  have hW1 : ∀ gi, W_e0 u 1 gi = 0 := by
    let f1 : Fin 6 → Fin 14
      | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 2 | ⟨3, _⟩ => 3 | ⟨4, _⟩ => 4 | ⟨5, _⟩ => 8
    let G1 : Fin 6 ↪ Fin 14 := ⟨f1, by intro a b h; fin_cases a <;> fin_cases b <;> simp_all [f1]⟩
    refine indep_cols_kill (by decide : 6 ≤ 7) hS7 G1 (W_e0 u 1) (fun g hg => ?_) (fun i => hrow i 1)
    have hcase : g = 5 ∨ g = 6 ∨ g = 7 ∨ 9 ≤ g.val := by
      fin_cases g
      all_goals first
        | (exfalso; exact hg ⟨0, rfl⟩) | (exfalso; exact hg ⟨1, rfl⟩)
        | (exfalso; exact hg ⟨2, rfl⟩) | (exfalso; exact hg ⟨3, rfl⟩)
        | (exfalso; exact hg ⟨4, rfl⟩) | (exfalso; exact hg ⟨5, rfl⟩)
        | exact Or.inl rfl | exact Or.inr (Or.inl rfl)
        | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr (by decide)))
    rcases hcase with rfl | rfl | rfl | h9
    · calc W_e0 u 1 5 = ∑ c : Fin 39, (3 : L) * ((cE0 0 2 c : L) * u c) :=
            Finset.sum_congr rfl fun c _ => by rw [cE0_syz_10_30 c]; push_cast; ring
        _ = (3 : L) * W_e0 u 0 2 := by rw [← Finset.mul_sum]; rfl
        _ = 0 := by rw [hW0 2, mul_zero]
    · calc W_e0 u 1 6 = ∑ c : Fin 39, (4 : L) * ((cE0 0 3 c : L) * u c) :=
            Finset.sum_congr rfl fun c _ => by rw [cE0_syz_10_21 c]; push_cast; ring
        _ = (4 : L) * W_e0 u 0 3 := by rw [← Finset.mul_sum]; rfl
        _ = 0 := by rw [hW0 3, mul_zero]
    · calc W_e0 u 1 7 = ∑ c : Fin 39, (7 : L) * ((cE0 0 4 c : L) * u c) :=
            Finset.sum_congr rfl fun c _ => by rw [cE0_syz_10_12 c]; push_cast; ring
        _ = (7 : L) * W_e0 u 0 4 := by rw [← Finset.mul_sum]; rfl
        _ = 0 := by rw [hW0 4, mul_zero]
    · exact Finset.sum_eq_zero fun c _ => by rw [cE0_syz_10_j4 g h9 c, Int.cast_zero, zero_mul]
  -- 3. `ai = 2`: vanishes on `5, 9..13` and `6, 7, 8` (from `hW0`), supported on `0..4` (5 cols).
  have hW2 : ∀ gi, W_e0 u 2 gi = 0 := by
    let G0 : Fin 5 ↪ Fin 14 :=
      ⟨fun j => ⟨j.val, by omega⟩, fun a b h => Fin.ext (congrArg (Fin.val : Fin 14 → ℕ) h)⟩
    refine indep_cols_kill (by decide : 5 ≤ 7) hS7 G0 (W_e0 u 2) (fun g hg => ?_) (fun i => hrow i 2)
    have hcase : g = 6 ∨ g = 7 ∨ g = 8 ∨ (g.val = 5 ∨ 9 ≤ g.val) := by
      fin_cases g
      all_goals first
        | (exfalso; exact hg ⟨0, rfl⟩) | (exfalso; exact hg ⟨1, rfl⟩)
        | (exfalso; exact hg ⟨2, rfl⟩) | (exfalso; exact hg ⟨3, rfl⟩)
        | (exfalso; exact hg ⟨4, rfl⟩)
        | exact Or.inl rfl | exact Or.inr (Or.inl rfl)
        | exact Or.inr (Or.inr (Or.inl rfl))
        | exact Or.inr (Or.inr (Or.inr (by decide)))
    rcases hcase with rfl | rfl | rfl | hz
    · calc W_e0 u 2 6 = W_e0 u 0 2 := Finset.sum_congr rfl fun c _ => by rw [cE0_syz_01_21 c]
        _ = 0 := hW0 2
    · calc W_e0 u 2 7 = W_e0 u 0 3 := Finset.sum_congr rfl fun c _ => by rw [cE0_syz_01_12 c]
        _ = 0 := hW0 3
    · calc W_e0 u 2 8 = W_e0 u 0 4 := Finset.sum_congr rfl fun c _ => by rw [cE0_syz_01_03 c]
        _ = 0 := hW0 4
    · exact Finset.sum_eq_zero fun c _ => by rw [cE0_syz_01_zero g hz c, Int.cast_zero, zero_mul]
  exact ⟨hW0, hW1, hW2⟩

/-- Explicit `7 × 7` Cramer kernel generator for a 7-pivot subset `G : Fin 7 ↪ Fin 14` and a free
column `g_free ∉ Set.range G`. -/
private def cramerVec {q : ℕ} (R : Fin 7 ↪ Fin q) (G : Fin 7 ↪ Fin 14) (g_free : Fin 14) :
    Fin 14 → RingX 2 q := fun g => by
  classical
  let Z := ZSub (le_refl 7) R G
  let col : Fin 7 → RingX 2 q := fun i => X (R i, j4MI g_free)
  exact if g = g_free then Z.det
    else if h : ∃ j : Fin 7, G j = g then -(Z.adjugate *ᵥ col) h.choose
    else 0

private lemma cramerVec_mem_S7 {q : ℕ} (R : Fin 7 ↪ Fin q) (G : Fin 7 ↪ Fin 14) (g_free : Fin 14)
    (g : Fin 14) :
    cramerVec R G g_free g ∈ subringOf (S7 R) := by
  classical
  unfold cramerVec
  split_ifs with h1 h2
  · exact ZSub_det_mem_S7 (le_refl 7) R G
  · simp only [Matrix.mulVec, dotProduct]
    refine neg_mem ((subringOf (S7 R)).sum_mem fun k _ => ?_)
    exact mul_mem (ZSub_adjugate_mem_S7 (le_refl 7) R G _ k) (subring_X (mem_S7_of R k g_free))
  · exact zero_mem _

private lemma cramerVec_at_free {q : ℕ} (R : Fin 7 ↪ Fin q) (G : Fin 7 ↪ Fin 14) (g_free : Fin 14) :
    cramerVec R G g_free g_free = (ZSub (le_refl 7) R G).det := by
  classical
  simp [cramerVec]

private lemma cramerVec_at_other {q : ℕ} (R : Fin 7 ↪ Fin q) (G : Fin 7 ↪ Fin 14) (g_free : Fin 14)
    {g : Fin 14} (h1 : g ≠ g_free) (h2 : g ∉ Set.range G) :
    cramerVec R G g_free g = 0 := by
  classical
  unfold cramerVec
  have h2' : ¬ ∃ j : Fin 7, G j = g := h2
  rw [ite_eq_right h1, dite_eq_right h2']

private lemma eval_zDiag_cramerVec {q : ℕ} (R : Fin 7 ↪ Fin q) (G : Fin 7 ↪ Fin 14)
    {g_free : Fin 14} (hfree : g_free ∉ Set.range G) (g : Fin 14) :
    MvPolynomial.eval (zDiag (le_refl 7) R G) (cramerVec R G g_free g) =
      if g = g_free then 1 else 0 := by
  classical
  unfold cramerVec
  by_cases hg : g = g_free
  · rw [ite_eq_left hg, ite_eq_left hg]
    exact eval_zDiag_ZSub_det (le_refl 7) R G
  · rw [ite_eq_right hg, ite_eq_right hg]
    split_ifs with hex
    · rw [map_neg]
      simp only [Matrix.mulVec, dotProduct, map_sum, map_mul]
      have hcol0 (k : Fin 7) :
          MvPolynomial.eval (zDiag (le_refl 7) R G) (X (R k, j4MI g_free) : RingX 2 q) = 0 := by
        rw [eval_zDiag_X]
        exact ite_eq_right (fun e => hfree ⟨k, e.symm⟩)
      simp [hcol0]
    · simp

/-- Cramer kernel identity for a vector `v : Fin 14 → L` supported on `Set.range G ∪ {g_a, g_b}`
and killed by the 7 rows `R`! -/
private lemma cramer_expand_2d {q : ℕ} {L : Type} [Field L] [Algebra ℝ L]
    (p : Point 2 q L) (R : Fin 7 ↪ Fin q) (G : Fin 7 ↪ Fin 14)
    {g_a g_b : Fin 14} (ha : g_a ∉ Set.range G) (hb : g_b ∉ Set.range G) (hab : g_a ≠ g_b)
    (v : Fin 14 → L)
    (hsupp : ∀ g : Fin 14, g ∉ Set.range G → g ≠ g_a → g ≠ g_b → v g = 0)
    (hkill : ∀ i : Fin 7, ∑ g : Fin 14, p (X (R i, j4MI g)) * v g = 0)
    (g : Fin 14) :
    p (ZSub (le_refl 7) R G).det * v g =
      v g_a * p (cramerVec R G g_a g) + v g_b * p (cramerVec R G g_b g) := by
  classical
  let Z := ZSub (le_refl 7) R G
  let M : Matrix (Fin 7) (Fin 7) L := p.toRingHom.mapMatrix Z
  have hrow (i : Fin 7) :
      (∑ j : Fin 7, M i j * v (G j)) +
        p (X (R i, j4MI g_a)) * v g_a + p (X (R i, j4MI g_b)) * v g_b = 0 := by
    have hk := hkill i
    let S_supp : Finset (Fin 14) := insert g_a (insert g_b (Finset.univ.image G))
    rw [← Finset.sum_subset (Finset.subset_univ S_supp) (fun x _ hx => by
      have hx1 : x ≠ g_a := fun e => hx (e ▸ Finset.mem_insert_self _ _)
      have hx2 : x ≠ g_b := fun e => hx (Finset.mem_insert_of_mem (e ▸ Finset.mem_insert_self _ _))
      have hx3 : x ∉ Set.range G := fun ⟨j, hj⟩ =>
        hx (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩)))
      rw [hsupp x hx3 hx1 hx2, mul_zero])] at hk
    have ha_not : g_a ∉ insert g_b (Finset.univ.image G) := by
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or]
      exact ⟨hab, fun ⟨j, hj⟩ => ha ⟨j, hj⟩⟩
    have hb_not : g_b ∉ Finset.univ.image G := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact fun ⟨j, hj⟩ => hb ⟨j, hj⟩
    rw [Finset.sum_insert ha_not, Finset.sum_insert hb_not,
      Finset.sum_image (fun x _ y _ h => G.injective h)] at hk
    have heq : (∑ j : Fin 7, M i j * v (G j)) = ∑ j : Fin 7, p (X (R i, j4MI (G j))) * v (G j) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [M, Z, ZSub]
    rw [heq]; linear_combination hk
  by_cases hga : g = g_a
  · subst hga
    rw [cramerVec_at_free, cramerVec_at_other R G g_b hab ha, map_zero, mul_zero, add_zero, mul_comm]
  · by_cases hgb : g = g_b
    · subst hgb
      rw [cramerVec_at_free, cramerVec_at_other R G g_a hab.symm hb, map_zero, mul_zero, zero_add,
        mul_comm]
    · by_cases hG : ∃ j : Fin 7, G j = g
      · let j₀ := hG.choose
        have hj₀ : G j₀ = g := hG.choose_spec
        have hvec : M *ᵥ (fun j => v (G j)) =
            -(v g_a • (fun i => p (X (R i, j4MI g_a))) +
              v g_b • (fun i => p (X (R i, j4MI g_b)))) := by
          ext i
          simp only [Matrix.mulVec, dotProduct, Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          linear_combination hrow i
        have hmul := congrArg (fun x => (M.adjugate *ᵥ x) j₀) hvec
        rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
          Pi.smul_apply, smul_eq_mul, Matrix.mulVec_neg, Matrix.mulVec_add,
          Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.neg_apply, Pi.add_apply,
          Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul] at hmul
        have hdetM : M.det = p Z.det := (RingHom.map_det p.toRingHom Z).symm
        rw [hdetM, hj₀] at hmul
        have hcr (g_f : Fin 14) (hgf : g ≠ g_f) :
            p (cramerVec R G g_f g) = -(M.adjugate *ᵥ (fun i => p (X (R i, j4MI g_f)))) j₀ := by
          unfold cramerVec
          rw [ite_eq_right hgf, dite_eq_left hG, map_neg]
          congr 1
          simp only [Matrix.mulVec, dotProduct, map_sum, map_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          congr 1
          have hadj := congrFun (congrFun (p.toRingHom.map_adjugate Z) j₀) k
          simpa [M] using hadj
        rw [hcr g_a hga, hcr g_b hgb]
        linear_combination hmul
      · rw [hsupp g hG hga hgb, mul_zero,
          cramerVec_at_other R G g_a hga hG, cramerVec_at_other R G g_b hgb hG]
        simp

/-- **Step B (`stepB_kill_11_02`)**: vanishing of `dnMatrix2L p ![1, 0] *ᵥ u` on `R ∪ {r₁}`
kills `W_e0 u 4` (`(1, 1)`) and `W_e0 u 5` (`(0, 2)`) via the `I_7` Cramer kernel, the 3 magic
syzygies, and `two_indep_eqs_contra`! -/
private lemma stepB_kill_11_02 {q : ℕ} {L : Type} [Field L] [Algebra ℝ L]
    {p : Point 2 q L} {R : Fin 7 ↪ Fin q} {r₁ : Fin q} {g_omit : Option (Fin 14)}
    (hr₁ : r₁ ∉ Set.range R) (hind : Independent p (T1 R r₁ g_omit))
    (u : Fin 39 → L)
    (hW0 : ∀ gi, W_e0 u 0 gi = 0) (hW1 : ∀ gi, W_e0 u 1 gi = 0) (hW2 : ∀ gi, W_e0 u 2 gi = 0)
    (hrowR : ∀ (i : Fin 7) (ai : Fin 6), ∑ gi : Fin 14, p (X (R i, j4MI gi)) * W_e0 u ai gi = 0)
    (hrow1 : ∀ ai : Fin 6, ∑ gi : Fin 14, p (X (r₁, j4MI gi)) * W_e0 u ai gi = 0) :
    (∀ g, W_e0 u 4 g = 0) ∧ (∀ g, W_e0 u 5 g = 0) := by
  have hS7 : Independent p (S7 R) := independent_S7_of_T1 hind
  have hge9_cases (g : Fin 14) (hg : 9 ≤ g.val) :
      g = 9 ∨ g = 10 ∨ g = 11 ∨ g = 12 ∨ g = 13 := by
    have hlt := g.isLt
    rcases (by omega : g.val = 9 ∨ g.val = 10 ∨ g.val = 11 ∨ g.val = 12 ∨ g.val = 13) with
      h | h | h | h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext h))))
  have hW4_j4 : ∀ g : Fin 14, 9 ≤ g.val → W_e0 u 4 g = 0 := by
    intro g hg
    rcases hge9_cases g hg with rfl | rfl | rfl | rfl | rfl
    · exact Finset.sum_eq_zero fun c _ => by rw [cE0_syz_11_40 c, Int.cast_zero, zero_mul]
    · calc W_e0 u 4 10 = (3 : L) * W_e0 u 0 2 := by
            simp only [W_e0, Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => ?_
            rw [cE0_syz_11_31 c]; push_cast; ring
        _ = 0 := by rw [hW0 2, mul_zero]
    · calc W_e0 u 4 11 = (4 : L) * W_e0 u 0 3 := by
            simp only [W_e0, Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => ?_
            rw [cE0_syz_11_22 c]; push_cast; ring
        _ = 0 := by rw [hW0 3, mul_zero]
    · calc W_e0 u 4 12 = (7 : L) * W_e0 u 0 4 := by
            simp only [W_e0, Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => ?_
            rw [cE0_syz_11_13 c]; push_cast; ring
        _ = 0 := by rw [hW0 4, mul_zero]
    · calc W_e0 u 4 13 = W_e0 u 1 8 := Finset.sum_congr rfl fun c _ => by rw [cE0_syz_11_04 c]
        _ = 0 := hW1 8
  have hW5_j4 : ∀ g : Fin 14, 9 ≤ g.val → W_e0 u 5 g = 0 := by
    intro g hg
    rcases hge9_cases g hg with rfl | rfl | rfl | rfl | rfl
    · exact Finset.sum_eq_zero fun c _ => by rw [cE0_syz_02_40 c, Int.cast_zero, zero_mul]
    · exact Finset.sum_eq_zero fun c _ => by rw [cE0_syz_02_31 c, Int.cast_zero, zero_mul]
    · calc W_e0 u 5 11 = W_e0 u 0 2 := Finset.sum_congr rfl fun c _ => by rw [cE0_syz_02_22 c]
        _ = 0 := hW0 2
    · calc W_e0 u 5 12 = W_e0 u 0 3 := Finset.sum_congr rfl fun c _ => by rw [cE0_syz_02_13 c]
        _ = 0 := hW0 3
    · calc W_e0 u 5 13 = W_e0 u 0 4 := Finset.sum_congr rfl fun c _ => by rw [cE0_syz_02_04 c]
        _ = 0 := hW0 4
  have hmag1 : (3 : L) * W_e0 u 4 5 + W_e0 u 5 6 = 0 := by
    calc (3 : L) * W_e0 u 4 5 + W_e0 u 5 6
        = ∑ c : Fin 39, ((3 * cE0 4 5 c + cE0 5 6 c : Int) : L) * u c := by
            simp only [W_e0, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun c _ => by push_cast; ring
      _ = (11 : L) * W_e0 u 2 2 := by
            simp only [W_e0, Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ => by rw [cE0_magic1 c]; push_cast; ring
      _ = 0 := by rw [hW2 2, mul_zero]
  have hmag2 : W_e0 u 4 6 + W_e0 u 5 7 = 0 := by
    calc W_e0 u 4 6 + W_e0 u 5 7
        = ∑ c : Fin 39, ((cE0 4 6 c + cE0 5 7 c : Int) : L) * u c := by
            simp only [W_e0, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun c _ => by push_cast; ring
      _ = (-5 : L) * W_e0 u 0 0 + W_e0 u 1 2 + (6 : L) * W_e0 u 2 3 := by
            simp only [W_e0, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun c _ => by rw [cE0_magic2 c]; push_cast; ring
      _ = 0 := by rw [hW0 0, hW1 2, hW2 3]; ring
  have hmag3 : W_e0 u 4 7 + (3 : L) * W_e0 u 5 8 = 0 := by
    calc W_e0 u 4 7 + (3 : L) * W_e0 u 5 8
        = ∑ c : Fin 39, ((cE0 4 7 c + 3 * cE0 5 8 c : Int) : L) * u c := by
            simp only [W_e0, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun c _ => by push_cast; ring
      _ = (-10 : L) * W_e0 u 0 1 + W_e0 u 1 3 + (13 : L) * W_e0 u 2 4 := by
            simp only [W_e0, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun c _ => by rw [cE0_magic3 c]; push_cast; ring
      _ = 0 := by rw [hW0 1, hW1 3, hW2 4]; ring
  -- Pivot columns `G_B = [0,1,2,3,4,5,8]`, free columns `6, 7`.
  let fB : Fin 7 → Fin 14
    | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 2 | ⟨3, _⟩ => 3
    | ⟨4, _⟩ => 4 | ⟨5, _⟩ => 5 | ⟨6, _⟩ => 8
  let G_B : Fin 7 ↪ Fin 14 := ⟨fB, by intro a b h; fin_cases a <;> fin_cases b <;> simp_all [fB]⟩
  have h6_not : (6 : Fin 14) ∉ Set.range G_B := by
    rintro ⟨j, hj⟩
    change fB j = 6 at hj
    fin_cases j <;> simp [fB] at hj
  have h7_not : (7 : Fin 14) ∉ Set.range G_B := by
    rintro ⟨j, hj⟩
    change fB j = 7 at hj
    fin_cases j <;> simp [fB] at hj
  have hsupp_B (v : Fin 14 → L) (hj4 : ∀ g : Fin 14, 9 ≤ g.val → v g = 0) :
      ∀ g : Fin 14, g ∉ Set.range G_B → g ≠ 6 → g ≠ 7 → v g = 0 := by
    intro g hg h6 h7
    refine hj4 g ?_
    have hne_val (j : Fin 7) : g.val ≠ (fB j).val := fun hv => hg ⟨j, Fin.ext hv.symm⟩
    have h0 := hne_val 0; have h1 := hne_val 1; have h2 := hne_val 2; have h3 := hne_val 3
    have h4 := hne_val 4; have h5 := hne_val 5; have h8 := hne_val 6
    have h6' : g.val ≠ 6 := fun hv => h6 (Fin.ext hv)
    have h7' : g.val ≠ 7 := fun hv => h7 (Fin.ext hv)
    simp only [fB] at h0 h1 h2 h3 h4 h5 h8
    omega
  let D_B : RingX 2 q := (ZSub (le_refl 7) R G_B).det
  let aP : Fin 14 → RingX 2 q := cramerVec R G_B 6
  let bP : Fin 14 → RingX 2 q := cramerVec R G_B 7
  have hD_ne : p D_B ≠ 0 := ZSub_det_p_ne_zero (le_refl 7) hS7 G_B
  have hW4_exp (g : Fin 14) :
      p D_B * W_e0 u 4 g = W_e0 u 4 6 * p (aP g) + W_e0 u 4 7 * p (bP g) :=
    cramer_expand_2d p R G_B h6_not h7_not (by decide) (W_e0 u 4) (hsupp_B _ hW4_j4) (fun i => hrowR i 4) g
  have hW5_exp (g : Fin 14) :
      p D_B * W_e0 u 5 g = W_e0 u 5 6 * p (aP g) + W_e0 u 5 7 * p (bP g) :=
    cramer_expand_2d p R G_B h6_not h7_not (by decide) (W_e0 u 5) (hsupp_B _ hW5_j4) (fun i => hrowR i 5) g
  -- Solve the `2 × 2` system for `(W_e0 u 5 6, W_e0 u 4 7)` in terms of `λ₁ = W_e0 u 4 6`!
  let Δ₂ : RingX 2 q := D_B ^ 2 - 9 * aP 8 * bP 5
  let lam2P : RingX 2 q := -3 * D_B * aP 5 - 9 * bP 5 * bP 8
  let mu1P : RingX 2 q := 3 * D_B * bP 8 + 9 * aP 8 * aP 5
  let W1P : Fin 14 → RingX 2 q := fun g => Δ₂ * aP g + mu1P * bP g
  let W2P : Fin 14 → RingX 2 q := fun g => lam2P * aP g - Δ₂ * bP g
  let zB : Index 2 q → ℝ := zDiag (le_refl 7) R G_B
  have hev_D : MvPolynomial.eval zB D_B = 1 := eval_zDiag_ZSub_det (le_refl 7) R G_B
  have hev_a (g : Fin 14) : MvPolynomial.eval zB (aP g) = if g = 6 then 1 else 0 :=
    eval_zDiag_cramerVec R G_B h6_not g
  have hev_b (g : Fin 14) : MvPolynomial.eval zB (bP g) = if g = 7 then 1 else 0 :=
    eval_zDiag_cramerVec R G_B h7_not g
  have hΔ₂_mem : Δ₂ ∈ subringOf (S7 R) :=
    sub_mem (pow_mem (ZSub_det_mem_S7 (le_refl 7) R G_B) 2)
      (mul_mem (mul_mem (ofNat_mem _ 9) (cramerVec_mem_S7 R G_B 6 8))
        (cramerVec_mem_S7 R G_B 7 5))
  have hΔ₂_ev : MvPolynomial.eval zB Δ₂ = 1 := by
    have ha8 : MvPolynomial.eval zB (aP 8) = 0 := by rw [hev_a, ite_eq_right (by decide)]
    have hb5 : MvPolynomial.eval zB (bP 5) = 0 := by rw [hev_b, ite_eq_right (by decide)]
    simp only [Δ₂, map_sub, map_pow, map_mul, map_ofNat, hev_D, ha8, hb5]
    norm_num
  have hΔ₂_ne : p Δ₂ ≠ 0 := by
    intro hz
    have h0 := hS7 Δ₂ hΔ₂_mem hz
    have hev := congrArg (MvPolynomial.eval zB) h0
    rw [hΔ₂_ev, map_zero] at hev
    exact one_ne_zero hev
  -- Exact `2 × 2` algebraic identities:
  have hsys1 : p D_B * W_e0 u 5 6 + (3 : L) * p (bP 5) * W_e0 u 4 7 =
      -(3 : L) * p (aP 5) * W_e0 u 4 6 := by
    have h := hW4_exp 5
    linear_combination p D_B * hmag1 - 3 * h
  have hsys2 : (3 : L) * p (aP 8) * W_e0 u 5 6 + p D_B * W_e0 u 4 7 =
      (3 : L) * p (bP 8) * W_e0 u 4 6 := by
    have h := hW5_exp 8
    linear_combination p D_B * hmag3 - 3 * h - 3 * p (bP 8) * hmag2
  have hlam2 : p Δ₂ * W_e0 u 5 6 = W_e0 u 4 6 * p lam2P := by
    simp only [Δ₂, lam2P, map_sub, map_pow, map_mul, map_neg, map_ofNat]
    linear_combination p D_B * hsys1 - 3 * p (bP 5) * hsys2
  have hmu1 : p Δ₂ * W_e0 u 4 7 = W_e0 u 4 6 * p mu1P := by
    simp only [Δ₂, mu1P, map_add, map_sub, map_pow, map_mul, map_ofNat]
    linear_combination p D_B * hsys2 - 3 * p (aP 8) * hsys1
  have hW4_scale (g : Fin 14) : p (Δ₂ * D_B) * W_e0 u 4 g = W_e0 u 4 6 * p (W1P g) := by
    simp only [W1P, map_mul, map_add]
    linear_combination p Δ₂ * hW4_exp g + p (bP g) * hmu1
  have hW5_scale (g : Fin 14) : p (Δ₂ * D_B) * W_e0 u 5 g = W_e0 u 4 6 * p (W2P g) := by
    simp only [W2P, map_mul, map_sub]
    linear_combination p Δ₂ * hW5_exp g + p (aP g) * hlam2 + p Δ₂ * p (bP g) * hmag2
  have hlam1_zero : W_e0 u 4 6 = 0 := by
    by_contra hne
    have hW1P_mem (g : Fin 14) : W1P g ∈ subringOf (S7 R) := by
      have hmu1_mem : mu1P ∈ subringOf (S7 R) :=
        add_mem (mul_mem (mul_mem (ofNat_mem _ 3) (ZSub_det_mem_S7 (le_refl 7) R G_B))
            (cramerVec_mem_S7 R G_B 7 8))
          (mul_mem (mul_mem (ofNat_mem _ 9) (cramerVec_mem_S7 R G_B 6 8))
            (cramerVec_mem_S7 R G_B 6 5))
      exact add_mem (mul_mem hΔ₂_mem (cramerVec_mem_S7 R G_B 6 g))
        (mul_mem hmu1_mem (cramerVec_mem_S7 R G_B 7 g))
    have hW2P_mem (g : Fin 14) : W2P g ∈ subringOf (S7 R) := by
      have hlam2_mem : lam2P ∈ subringOf (S7 R) :=
        sub_mem (mul_mem (mul_mem (neg_mem (ofNat_mem _ 3))
            (ZSub_det_mem_S7 (le_refl 7) R G_B)) (cramerVec_mem_S7 R G_B 6 5))
          (mul_mem (mul_mem (ofNat_mem _ 9) (cramerVec_mem_S7 R G_B 7 5))
            (cramerVec_mem_S7 R G_B 7 8))
      exact sub_mem (mul_mem hlam2_mem (cramerVec_mem_S7 R G_B 6 g))
        (mul_mem hΔ₂_mem (cramerVec_mem_S7 R G_B 7 g))
    have hmin_ne : p (W1P 6 * W2P 7 - W1P 7 * W2P 6) ≠ 0 := by
      intro hz
      have hm_mem : W1P 6 * W2P 7 - W1P 7 * W2P 6 ∈ subringOf (S7 R) :=
        sub_mem (mul_mem (hW1P_mem 6) (hW2P_mem 7)) (mul_mem (hW1P_mem 7) (hW2P_mem 6))
      have h0 := hS7 _ hm_mem hz
      have hev := congrArg (MvPolynomial.eval zB) h0
      have ha5 : MvPolynomial.eval zB (aP 5) = 0 := by rw [hev_a, ite_eq_right (by decide)]
      have ha6 : MvPolynomial.eval zB (aP 6) = 1 := by rw [hev_a, ite_eq_left rfl]
      have ha7 : MvPolynomial.eval zB (aP 7) = 0 := by rw [hev_a, ite_eq_right (by decide)]
      have ha8 : MvPolynomial.eval zB (aP 8) = 0 := by rw [hev_a, ite_eq_right (by decide)]
      have hb5 : MvPolynomial.eval zB (bP 5) = 0 := by rw [hev_b, ite_eq_right (by decide)]
      have hb6 : MvPolynomial.eval zB (bP 6) = 0 := by rw [hev_b, ite_eq_right (by decide)]
      have hb7 : MvPolynomial.eval zB (bP 7) = 1 := by rw [hev_b, ite_eq_left rfl]
      have hb8 : MvPolynomial.eval zB (bP 8) = 0 := by rw [hev_b, ite_eq_right (by decide)]
      have hlam2_ev : MvPolynomial.eval zB lam2P = 0 := by
        simp only [lam2P, map_sub, map_mul, map_neg, map_ofNat, hev_D, ha5, hb5, hb8]; norm_num
      have hmu1_ev : MvPolynomial.eval zB mu1P = 0 := by
        simp only [mu1P, map_add, map_mul, map_ofNat, hev_D, ha5, ha8, hb8]; norm_num
      have h16 : MvPolynomial.eval zB (W1P 6) = 1 := by
        simp only [W1P, map_add, map_mul, hΔ₂_ev, hmu1_ev, ha6, hb6]; norm_num
      have h17 : MvPolynomial.eval zB (W1P 7) = 0 := by
        simp only [W1P, map_add, map_mul, hΔ₂_ev, hmu1_ev, ha7, hb7]; norm_num
      have h26 : MvPolynomial.eval zB (W2P 6) = 0 := by
        simp only [W2P, map_sub, map_mul, hΔ₂_ev, hlam2_ev, ha6, hb6]; norm_num
      have h27 : MvPolynomial.eval zB (W2P 7) = -1 := by
        simp only [W2P, map_sub, map_mul, hΔ₂_ev, hlam2_ev, ha7, hb7]; norm_num
      rw [map_sub, map_mul, map_mul, h16, h27, h17, h26, map_zero] at hev
      norm_num at hev
    have heq1 : ∑ g : Fin 14, p (W1P g) * p (X (r₁, j4MI g)) = 0 := by
      have hsc : W_e0 u 4 6 * ∑ g : Fin 14, p (W1P g) * p (X (r₁, j4MI g)) = 0 := by
        calc W_e0 u 4 6 * ∑ g : Fin 14, p (W1P g) * p (X (r₁, j4MI g))
            = ∑ g : Fin 14, p (X (r₁, j4MI g)) * (W_e0 u 4 6 * p (W1P g)) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
          _ = ∑ g : Fin 14, p (X (r₁, j4MI g)) * (p (Δ₂ * D_B) * W_e0 u 4 g) :=
                Finset.sum_congr rfl fun g _ => by rw [hW4_scale g]
          _ = p (Δ₂ * D_B) * ∑ g : Fin 14, p (X (r₁, j4MI g)) * W_e0 u 4 g := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
          _ = 0 := by rw [hrow1 4, mul_zero]
      exact (mul_eq_zero.mp hsc).resolve_left hne
    have heq2 : ∑ g : Fin 14, p (W2P g) * p (X (r₁, j4MI g)) = 0 := by
      have hsc : W_e0 u 4 6 * ∑ g : Fin 14, p (W2P g) * p (X (r₁, j4MI g)) = 0 := by
        calc W_e0 u 4 6 * ∑ g : Fin 14, p (W2P g) * p (X (r₁, j4MI g))
            = ∑ g : Fin 14, p (X (r₁, j4MI g)) * (W_e0 u 4 6 * p (W2P g)) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
          _ = ∑ g : Fin 14, p (X (r₁, j4MI g)) * (p (Δ₂ * D_B) * W_e0 u 5 g) :=
                Finset.sum_congr rfl fun g _ => by rw [hW5_scale g]
          _ = p (Δ₂ * D_B) * ∑ g : Fin 14, p (X (r₁, j4MI g)) * W_e0 u 5 g := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
          _ = 0 := by rw [hrow1 5, mul_zero]
      exact (mul_eq_zero.mp hsc).resolve_left hne
    exact two_indep_eqs_contra hr₁ hind W1P W2P hW1P_mem hW2P_mem 6 7 hmin_ne heq1 heq2
  have hΔD_ne : p (Δ₂ * D_B) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hΔ₂_ne hD_ne
  refine ⟨fun g => ?_, fun g => ?_⟩
  · have h := hW4_scale g
    rw [hlam1_zero, zero_mul] at h
    exact (mul_eq_zero.mp h).resolve_left hΔD_ne
  · have h := hW5_scale g
    rw [hlam1_zero, zero_mul] at h
    exact (mul_eq_zero.mp h).resolve_left hΔD_ne

/-- **Step C (`ker_e0_gives_eq`)**: any nonzero kernel vector `u` of `dnMatrix2L p ![1, 0]` on
`R ∪ {r₁}` forces a single `S7`-linear relation `∑ g, p(w g) p(X(r₁, j4MI g)) = 0` with
`p (w 13) ≠ 0` (`(0, 4)`) and `w 9 = 0` (`(4, 0)`)! -/
private lemma ker_e0_gives_eq {q : ℕ} {L : Type} [Field L] [Algebra ℝ L] [CharZero L]
    {p : Point 2 q L} {R : Fin 7 ↪ Fin q} {r₁ : Fin q} {g_omit : Option (Fin 14)}
    (hr₁ : r₁ ∉ Set.range R) (hind : Independent p (T1 R r₁ g_omit))
    {u : Fin 39 → L} (hu : u ≠ 0)
    (hkillR : ∀ (i : Fin 7) (ai : Fin 6), (dnMatrix2L p ![1, 0] *ᵥ u) (R i, ai) = 0)
    (hkill1 : ∀ ai : Fin 6, (dnMatrix2L p ![1, 0] *ᵥ u) (r₁, ai) = 0) :
    ∃ w : Fin 14 → RingX 2 q,
      (∀ g, w g ∈ subringOf (S7 R)) ∧
      p (w 13) ≠ 0 ∧ w 9 = 0 ∧
      ∑ g : Fin 14, p (w g) * p (X (r₁, j4MI g)) = 0 := by
  have hS7 : Independent p (S7 R) := independent_S7_of_T1 hind
  have ⟨hW0, hW1, hW2⟩ := stepA_kill_deg_le_one hS7 u hkillR
  have hrowR (i : Fin 7) (ai : Fin 6) :
      ∑ gi : Fin 14, p (X (R i, j4MI gi)) * W_e0 u ai gi = 0 := by
    rw [← dnMatrix2L_e0_mulVec]; exact hkillR i ai
  have hrow1 (ai : Fin 6) :
      ∑ gi : Fin 14, p (X (r₁, j4MI gi)) * W_e0 u ai gi = 0 := by
    rw [← dnMatrix2L_e0_mulVec]; exact hkill1 ai
  have ⟨hW4, hW5⟩ := stepB_kill_11_02 hr₁ hind u hW0 hW1 hW2 hrowR hrow1
  -- Step C: Now `W_e0 u 3` is supported on `E_0 = {0,1,2,3,4,7,8,13}` (omitting `9 = (4,0)`!).
  let fE : Fin 7 → Fin 14
    | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 2 | ⟨3, _⟩ => 3
    | ⟨4, _⟩ => 4 | ⟨5, _⟩ => 7 | ⟨6, _⟩ => 8
  let G_E : Fin 7 ↪ Fin 14 := ⟨fE, by intro a b h; fin_cases a <;> fin_cases b <;> simp_all [fE]⟩
  have h13_not : (13 : Fin 14) ∉ Set.range G_E := by
    rintro ⟨j, hj⟩
    change fE j = 13 at hj
    fin_cases j <;> simp [fE] at hj
  have h9_not : (9 : Fin 14) ∉ Set.range G_E := by
    rintro ⟨j, hj⟩
    change fE j = 9 at hj
    fin_cases j <;> simp [fE] at hj
  have hW3_out : ∀ g : Fin 14, g ∉ Set.range G_E → g ≠ 13 → W_e0 u 3 g = 0 := by
    intro g hg h13
    have hcase : g = 5 ∨ g = 6 ∨ g = 9 ∨ g = 10 ∨ g = 11 ∨ g = 12 := by
      have hne_val (j : Fin 7) : g.val ≠ (fE j).val := fun hv => hg ⟨j, Fin.ext hv.symm⟩
      have h0 := hne_val 0; have h1 := hne_val 1; have h2 := hne_val 2; have h3 := hne_val 3
      have h4 := hne_val 4; have h5 := hne_val 5; have h6 := hne_val 6
      have h13' : g.val ≠ 13 := fun hv => h13 (Fin.ext hv)
      have hlt := g.isLt
      simp only [fE] at h0 h1 h2 h3 h4 h5 h6
      rcases (by omega : g.val = 5 ∨ g.val = 6 ∨ g.val = 9 ∨ g.val = 10 ∨ g.val = 11 ∨ g.val = 12) with
        h | h | h | h | h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext h)))))
    rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl
    · have h3 : (3 : L) * W_e0 u 3 5 = 0 := by
        calc (3 : L) * W_e0 u 3 5
            = (-16 : L) * W_e0 u 0 0 + (13 : L) * W_e0 u 1 2 + W_e0 u 2 3 - W_e0 u 4 6 := by
                simp only [W_e0, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun c _ => ?_
                have hs := congrArg (Int.cast (R := L)) (cE0_syz_20_30 c)
                push_cast at hs
                linear_combination u c * hs
          _ = 0 := by rw [hW0 0, hW1 2, hW2 3, hW4 6]; ring
      exact (mul_eq_zero.mp h3).resolve_left (by norm_num)
    · calc W_e0 u 3 6
          = (-11 : L) * W_e0 u 0 1 + (6 : L) * W_e0 u 1 3 + W_e0 u 2 4 - W_e0 u 4 7 := by
              simp only [W_e0, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun c _ => by rw [cE0_syz_20_21 c]; push_cast; ring
        _ = 0 := by rw [hW0 1, hW1 3, hW2 4, hW4 7]; ring
    · calc W_e0 u 3 9 = (6 : L) * W_e0 u 0 2 := by
            simp only [W_e0, Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ => by rw [cE0_syz_20_40 c]; push_cast; ring
        _ = 0 := by rw [hW0 2, mul_zero]
    · calc W_e0 u 3 10 = (9 : L) * W_e0 u 0 3 := by
            simp only [W_e0, Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ => by rw [cE0_syz_20_31 c]; push_cast; ring
        _ = 0 := by rw [hW0 3, mul_zero]
    · calc W_e0 u 3 11 = (19 : L) * W_e0 u 0 4 := by
            simp only [W_e0, Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ => by rw [cE0_syz_20_22 c]; push_cast; ring
        _ = 0 := by rw [hW0 4, mul_zero]
    · calc W_e0 u 3 12 = (4 : L) * W_e0 u 1 8 := by
            simp only [W_e0, Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ => by rw [cE0_syz_20_13 c]; push_cast; ring
        _ = 0 := by rw [hW1 8, mul_zero]
  let wPoly : Fin 14 → RingX 2 q := cramerVec R G_E 13
  have hDE_ne : p (ZSub (le_refl 7) R G_E).det ≠ 0 := ZSub_det_p_ne_zero (le_refl 7) hS7 G_E
  have hW3_exp (g : Fin 14) : p (ZSub (le_refl 7) R G_E).det * W_e0 u 3 g = W_e0 u 3 13 * p (wPoly g) := by
    have h := cramer_expand_2d p R G_E h13_not h9_not (by decide) (W_e0 u 3)
      (fun g' hg' h13' _ => hW3_out g' hg' h13') (fun i => hrowR i 3) g
    rw [hW3_out 9 h9_not (by decide), zero_mul, add_zero] at h
    exact h
  have hW3_13_ne : W_e0 u 3 13 ≠ 0 := by
    intro h0
    apply hu
    refine W_e0_eq_zero_imp u fun ai gi => ?_
    fin_cases ai
    · exact hW0 gi
    · exact hW1 gi
    · exact hW2 gi
    · have h := hW3_exp gi
      rw [h0, zero_mul] at h
      exact (mul_eq_zero.mp h).resolve_left hDE_ne
    · exact hW4 gi
    · exact hW5 gi
  refine ⟨wPoly, cramerVec_mem_S7 R G_E 13, ?_, cramerVec_at_other R G_E 13 (by decide) h9_not, ?_⟩
  · dsimp only [wPoly]; rw [cramerVec_at_free]; exact hDE_ne
  · have hsc : W_e0 u 3 13 * ∑ g : Fin 14, p (wPoly g) * p (X (r₁, j4MI g)) = 0 := by
      calc W_e0 u 3 13 * ∑ g : Fin 14, p (wPoly g) * p (X (r₁, j4MI g))
          = ∑ g : Fin 14, p (X (r₁, j4MI g)) * (W_e0 u 3 13 * p (wPoly g)) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ = ∑ g : Fin 14, p (X (r₁, j4MI g)) * (p (ZSub (le_refl 7) R G_E).det * W_e0 u 3 g) :=
              Finset.sum_congr rfl fun g _ => by rw [hW3_exp g]
        _ = p (ZSub (le_refl 7) R G_E).det * ∑ g : Fin 14, p (X (r₁, j4MI g)) * W_e0 u 3 g := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ = 0 := by rw [hrow1 3, mul_zero]
    exact (mul_eq_zero.mp hsc).resolve_left hW3_13_ne

/-- **Step D (`dn_rank39_e0_or_e1`)**: on the 48 rows `(R ∪ {r₁}) × Fin 6`, EITHER
`dnMatrix2L p ![1, 0]` OR `dnMatrix2L p ![0, 1]` has injective `mulVec`! -/
theorem dn_rank39_e0_or_e1 {q : ℕ} {L : Type} [Field L] [Algebra ℝ L] [CharZero L]
    {p : Point 2 q L} {R : Fin 7 ↪ Fin q} {r₁ : Fin q} {g_omit : Option (Fin 14)}
    (hr₁ : r₁ ∉ Set.range R) (hind : Independent p (T1 R r₁ g_omit)) :
    let rows8 : Option (Fin 7) × Fin 6 → Fin q × Fin 6 := fun x => (x.1.elim r₁ R, x.2)
    Function.Injective ((dnMatrix2L p ![1, 0]).submatrix rows8 id).mulVec ∨
    Function.Injective ((dnMatrix2L p ![0, 1]).submatrix rows8 id).mulVec := by
  intro rows8
  by_contra hboth
  push Not at hboth
  rcases hboth with ⟨hnot0, hnot1⟩
  have exists_ker {ι : Type} [Fintype ι] (M : Matrix ι (Fin 39) L)
      (hnot : ¬ Function.Injective M.mulVec) : ∃ u : Fin 39 → L, u ≠ 0 ∧ M *ᵥ u = 0 := by
    by_contra hnone
    push Not at hnone
    apply hnot
    intro a b hab
    have hdiff : M *ᵥ (a - b) = 0 := by rw [Matrix.mulVec_sub, hab, sub_self]
    by_contra hne
    exact hnone (a - b) (sub_ne_zero.mpr hne) hdiff
  obtain ⟨u, hu_ne, hu_ker⟩ := exists_ker _ hnot0
  obtain ⟨v, hv_ne, hv_ker⟩ := exists_ker _ hnot1
  have huR (i : Fin 7) (ai : Fin 6) : (dnMatrix2L p ![1, 0] *ᵥ u) (R i, ai) = 0 := by
    simpa [rows8, Matrix.mulVec, dotProduct] using congrFun hu_ker (some i, ai)
  have hu1 (ai : Fin 6) : (dnMatrix2L p ![1, 0] *ᵥ u) (r₁, ai) = 0 := by
    simpa [rows8, Matrix.mulVec, dotProduct] using congrFun hu_ker (none, ai)
  obtain ⟨w₀, hw₀_mem, hw₀_13, hw₀_9, heq₀⟩ := ker_e0_gives_eq hr₁ hind hu_ne huR hu1
  -- Map `v ∈ ker(dnMatrix2L p ![0, 1])` to `v' ∈ ker(dnMatrix2L (swapPoint p) ![1, 0])` via `qSwap`!
  let v' : Fin 39 → L := fun k => ∑ j : Fin 39, (qSwapEntry k j : L) * v j
  have hv'_ne : v' ≠ 0 := by
    intro h0
    apply hv_ne
    funext i
    have h144 : (144 : L) * v i = 0 := by
      calc (144 : L) * v i
          = ∑ j : Fin 39, (if i = j then (144 : L) else 0) * v j := by
              rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
              · simp
              · intro j _ hji; simp [hji.symm]
        _ = ∑ j : Fin 39, (∑ k : Fin 39, (qSwapEntry i k : L) * (qSwapEntry k j : L)) * v j := by
              refine Finset.sum_congr rfl fun j _ => ?_
              congr 1
              have hsq := congrArg (Int.cast (R := L)) (qSwap_sq i j)
              by_cases hij : i = j <;> simpa [hij, Int.cast_sum, Int.cast_mul] using hsq.symm
        _ = ∑ k : Fin 39, (qSwapEntry i k : L) * v' k := by
              simp only [v', Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
        _ = 0 := by simp [h0]
    exact (mul_eq_zero.mp h144).resolve_left (by norm_num)
  have hv'_row (r : Fin q) (ai : Fin 6)
      (hv0 : (dnMatrix2L p ![0, 1] *ᵥ v) (r, swapBall ai) = 0) :
      (dnMatrix2L (swapPoint p) ![1, 0] *ᵥ v') (r, ai) = 0 := by
    calc (dnMatrix2L (swapPoint p) ![1, 0] *ᵥ v') (r, ai)
        = ∑ j : Fin 39, (∑ k : Fin 39,
            dnMatrix2L (swapPoint p) ![1, 0] (r, swapBall (swapBall ai)) k * (qSwapEntry k j : L)) * v j := by
            simp only [Matrix.mulVec, dotProduct, v', swapBall_swapBall, Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ j : Fin 39, ((12 : L) * dnMatrix2L p ![0, 1] (r, swapBall ai) j) * v j :=
            Finset.sum_congr rfl fun j _ => by rw [← dnMatrix2L_e1_swap]
      _ = (12 : L) * (dnMatrix2L p ![0, 1] *ᵥ v) (r, swapBall ai) := by
            simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
      _ = 0 := by rw [hv0, mul_zero]
  have hv'R (i : Fin 7) (ai : Fin 6) : (dnMatrix2L (swapPoint p) ![1, 0] *ᵥ v') (R i, ai) = 0 :=
    hv'_row (R i) ai (by simpa [rows8, Matrix.mulVec, dotProduct] using congrFun hv_ker (some i, swapBall ai))
  have hv'1 (ai : Fin 6) : (dnMatrix2L (swapPoint p) ![1, 0] *ᵥ v') (r₁, ai) = 0 :=
    hv'_row r₁ ai (by simpa [rows8, Matrix.mulVec, dotProduct] using congrFun hv_ker (none, swapBall ai))
  obtain ⟨wt, hwt_mem, hwt_13, hwt_9, heqt⟩ :=
    ker_e0_gives_eq hr₁ (independent_swapPoint_T1 hind) hv'_ne hv'R hv'1
  -- Pull `wt` back via `swapRing q` and `swapJ4` to get `w₁`!
  let w₁ : Fin 14 → RingX 2 q := fun g => swapRing q (wt (swapJ4 g))
  have hw₁_mem (g : Fin 14) : w₁ g ∈ subringOf (S7 R) := swapRing_subringOf_S7 R (hwt_mem (swapJ4 g))
  have hw₁_9 : p (w₁ 9) ≠ 0 := by
    have hsw : swapJ4 (9 : Fin 14) = 13 := rfl
    change p (swapRing q (wt (swapJ4 9))) ≠ 0
    rw [hsw]; exact hwt_13
  have hw₁_13 : w₁ 13 = 0 := by
    have hsw : swapJ4 (13 : Fin 14) = 9 := rfl
    change swapRing q (wt (swapJ4 13)) = 0
    rw [hsw, hwt_9, map_zero]
  have heq₁ : ∑ g : Fin 14, p (w₁ g) * p (X (r₁, j4MI g)) = 0 := by
    let e : Fin 14 ≃ Fin 14 := ⟨swapJ4, swapJ4, swapJ4_swapJ4, swapJ4_swapJ4⟩
    rw [← Equiv.sum_comp e]
    refine Eq.trans ?_ heqt
    refine Finset.sum_congr rfl fun g _ => ?_
    simp only [e, Equiv.coe_fn_mk, w₁, swapJ4_swapJ4, swapPoint_X, swapMI_j4MI]
    rfl
  have hminor : p (w₀ 13 * w₁ 9 - w₀ 9 * w₁ 13) ≠ 0 := by
    rw [hw₀_9, hw₁_13, mul_zero, sub_zero, map_mul]
    exact mul_ne_zero hw₀_13 hw₁_9
  exact two_indep_eqs_contra hr₁ hind w₀ w₁ hw₀_mem hw₁_mem 13 9 hminor heq₀ heq₁

end Rank39Analysis

/-! ### 2. Homogeneous Degree-13 Derivation Lemma (`δ^[13] (det A) = 13! * det B`) -/

section Degree13Derivation

/-- Iterated Leibniz rule for an `ℝ`-derivation `δ : Derivation ℝ L L`. -/
private lemma deriv_iterate_mul {L : Type} [Field L] [Algebra ℝ L]
    (δ : Derivation ℝ L L) (m : ℕ) (a b : L) :
    δ^[m] (a * b) = ∑ i ∈ Finset.range (m + 1), (Nat.choose m i : L) * δ^[i] a * δ^[m - i] b := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    have hstep (i : ℕ) :
        δ ((Nat.choose m i : L) * δ^[i] a * δ^[m - i] b) =
          (Nat.choose m i : L) * δ^[i + 1] a * δ^[m - i] b +
          (Nat.choose m i : L) * δ^[i] a * δ^[m - i + 1] b := by
      have hC : δ (Nat.choose m i : L) = 0 := by
        rw [show (Nat.choose m i : L) = algebraMap ℝ L (Nat.choose m i : ℝ) by simp]
        exact δ.map_algebraMap _
      rw [Derivation.leibniz, Derivation.leibniz, hC, smul_zero, add_zero,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, Function.iterate_succ_apply',
        Function.iterate_succ_apply']
      ring
    simp_rw [hstep, Finset.sum_add_distrib]
    have h1 : (∑ i ∈ Finset.range (m + 1), (Nat.choose m i : L) * δ^[i + 1] a * δ^[m - i] b) =
        ∑ j ∈ Finset.range (m + 2),
          (if j = 0 then 0 else (Nat.choose m (j - 1) : L) * δ^[j] a * δ^[m + 1 - j] b) := by
      conv_rhs => rw [Finset.sum_range_succ']
      rw [ite_eq_left rfl, add_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ite_eq_right (Nat.succ_ne_zero i), Nat.add_sub_cancel, Nat.succ_sub_succ_eq_sub]
    have h2 : (∑ i ∈ Finset.range (m + 1), (Nat.choose m i : L) * δ^[i] a * δ^[m - i + 1] b) =
        ∑ j ∈ Finset.range (m + 2),
          (if j = m + 1 then 0 else (Nat.choose m j : L) * δ^[j] a * δ^[m + 1 - j] b) := by
      conv_rhs => rw [Finset.sum_range_succ]
      rw [ite_eq_left rfl, add_zero]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hilt : i < m + 1 := Finset.mem_range.mp hi
      rw [ite_eq_right (by omega), show m + 1 - i = m - i + 1 by omega]
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjle : j ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    cases j with
    | zero => simp
    | succ k =>
      by_cases hkm : k = m
      · subst hkm; simp
      · rw [ite_eq_right (Nat.succ_ne_zero k), ite_eq_right (by omega),
          Nat.add_sub_cancel, Nat.choose_succ_succ m k, Nat.cast_add]
        ring

/-- Iterated derivation of a finite product of nilpotent factors `δ^[d j + 1] (f j) = 0`. -/
private lemma deriv_iterate_prod {L : Type} [Field L] [Algebra ℝ L]
    {ι : Type*} (δ : Derivation ℝ L L) (s : Finset ι) (d : ι → ℕ) (f : ι → L)
    (hvan : ∀ j ∈ s, ∀ r, d j < r → δ^[r] (f j) = 0) :
    (∀ r, (∑ j ∈ s, d j) < r → δ^[r] (∏ j ∈ s, f j) = 0) ∧
    ((∏ j ∈ s, (Nat.factorial (d j) : L)) * δ^[∑ j ∈ s, d j] (∏ j ∈ s, f j) =
      (Nat.factorial (∑ j ∈ s, d j) : L) * ∏ j ∈ s, δ^[d j] (f j)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun r hr => ?_, by simp⟩
    simp only [Finset.sum_empty, Finset.prod_empty] at hr ⊢
    cases r with
    | zero => omega
    | succ k =>
      rw [Function.iterate_succ_apply, Derivation.map_one_eq_zero]
      clear hr
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', ih, map_zero]
  | insert a t ha ih =>
    have ⟨ih_van, ih_top⟩ := ih (fun j hj => hvan j (Finset.mem_insert_of_mem hj))
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.prod_insert ha, Finset.prod_insert ha]
    refine ⟨fun r hr => ?_, ?_⟩
    · rw [deriv_iterate_mul]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hile : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      by_cases hdi : d a < i
      · rw [hvan a (Finset.mem_insert_self _ _) i hdi, mul_zero, zero_mul]
      · rw [ih_van (r - i) (by omega), mul_zero]
    · rw [deriv_iterate_mul, Finset.sum_eq_single_of_mem (d a) (Finset.mem_range.mpr (by omega))]
      · rw [Nat.add_sub_cancel_left]
        have hch : (Nat.choose (d a + ∑ j ∈ t, d j) (d a) : L) * (Nat.factorial (d a) : L) *
            (Nat.factorial (∑ j ∈ t, d j) : L) = (Nat.factorial (d a + ∑ j ∈ t, d j) : L) := by
          have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right (d a) (∑ j ∈ t, d j))
          rw [Nat.add_sub_cancel_left] at h
          have h' := congrArg (Nat.cast (R := L)) h
          push_cast at h'
          exact h'
        calc (Nat.factorial (d a) : L) * (∏ j ∈ t, (Nat.factorial (d j) : L)) *
              ((Nat.choose (d a + ∑ j ∈ t, d j) (d a) : L) * δ^[d a] (f a) *
                δ^[∑ j ∈ t, d j] (∏ j ∈ t, f j))
            = (Nat.choose (d a + ∑ j ∈ t, d j) (d a) : L) * (Nat.factorial (d a) : L) *
                δ^[d a] (f a) *
                ((∏ j ∈ t, (Nat.factorial (d j) : L)) * δ^[∑ j ∈ t, d j] (∏ j ∈ t, f j)) := by ring
          _ = (Nat.choose (d a + ∑ j ∈ t, d j) (d a) : L) * (Nat.factorial (d a) : L) *
                δ^[d a] (f a) *
                ((Nat.factorial (∑ j ∈ t, d j) : L) * ∏ j ∈ t, δ^[d j] (f j)) := by rw [ih_top]
          _ = ((Nat.choose (d a + ∑ j ∈ t, d j) (d a) : L) * (Nat.factorial (d a) : L) *
                (Nat.factorial (∑ j ∈ t, d j) : L)) *
                (δ^[d a] (f a) * ∏ j ∈ t, δ^[d j] (f j)) := by ring
          _ = (Nat.factorial (d a + ∑ j ∈ t, d j) : L) *
                (δ^[d a] (f a) * ∏ j ∈ t, δ^[d j] (f j)) := by rw [hch]
      · intro i hi hne
        have hile : i ≤ d a + ∑ j ∈ t, d j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        by_cases hdi : d a < i
        · rw [hvan a (Finset.mem_insert_self _ _) i hdi, mul_zero, zero_mul]
        · rw [ih_van (d a + ∑ j ∈ t, d j - i) (by omega), mul_zero]

/-- Column degree in `ξ` of `dnMatrix2L`: `0` on `0..30`, `1` on `31..33`, `2` on `34..38`. -/
private def dnColDeg (c : Fin 39) : ℕ :=
  if c.val < 31 then 0 else if c.val < 34 then 1 else 2

private lemma sum_dnColDeg : ∑ c : Fin 39, dnColDeg c = 13 := by decide

/-- **Homogeneous Degree-13 Derivation Lemma**: if `δ : Derivation ℝ L L` fixes all 4-jet
coordinates on the 39 selected rows `ρ` and maps `Df` to a constant direction `x ∈ {![1,0], ![0,1]}`
(so `δ (x i) = 0`), then `det ((dnMatrix2L p x).submatrix ρ id) ≠ 0` forces
`det ((dnMatrix2L p Df).submatrix ρ id) ≠ 0`! -/
theorem det_dn39_ne_zero_of_deriv {q : ℕ} {L : Type} [Field L] [Algebra ℝ L] [CharZero L]
    (p : Point 2 q L) (δ : Derivation ℝ L L) (ρ : Fin 39 → Fin q × Fin 6)
    (Df x : Fin 2 → L)
    (hfix : ∀ (k : Fin 39) (gi : Fin 14), δ (p (X ((ρ k).1, j4MI gi))) = 0)
    (hDf : ∀ i : Fin 2, δ (Df i) = x i)
    (hx : ∀ i : Fin 2, δ (x i) = 0)
    (hdetx : ((dnMatrix2L p x).submatrix ρ id).det ≠ 0) :
    ((dnMatrix2L p Df).submatrix ρ id).det ≠ 0 := by
  let A : Matrix (Fin 39) (Fin 39) L := (dnMatrix2L p Df).submatrix ρ id
  let B : Matrix (Fin 39) (Fin 39) L := (dnMatrix2L p x).submatrix ρ id
  have hδ_int (z : Int) : δ (z : L) = 0 := by
    rw [show (z : L) = algebraMap ℝ L (z : ℝ) by simp]
    exact δ.map_algebraMap _
  have hδ_const_mul (c a : L) (hc : δ c = 0) : δ (c * a) = c * δ a := by
    rw [Derivation.leibniz, hc, smul_zero, add_zero, smul_eq_mul]
  have hδ_iter_zero (m : ℕ) : δ^[m] 0 = 0 := by
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', ih, map_zero]
  have hδ_iter_add (m : ℕ) (a b : L) : δ^[m] (a + b) = δ^[m] a + δ^[m] b := by
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        Function.iterate_succ_apply', ih, map_add]
  have hδ_iter_sum (s : Finset (Equiv.Perm (Fin 39))) (m : ℕ) (g : Equiv.Perm (Fin 39) → L) :
      δ^[m] (∑ j ∈ s, g j) = ∑ j ∈ s, δ^[m] (g j) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp [hδ_iter_zero]
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, hδ_iter_add, ih]
  have hδ_iter_zsmul (m : ℕ) (z : ℤ) (a : L) : δ^[m] (z • a) = z • δ^[m] a := by
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_zsmul]
  -- Check each entry `A k j`: vanishes for `r > dnColDeg j` and equals `(dnColDeg j)! * B k j` at `dnColDeg j`!
  have hentry (k j : Fin 39) :
      (∀ r, dnColDeg j < r → δ^[r] (A k j) = 0) ∧
      δ^[dnColDeg j] (A k j) = (Nat.factorial (dnColDeg j) : L) * B k j := by
    have hA_eq : A k j = ∑ gi : Fin 14, p (X ((ρ k).1, j4MI gi)) * dnColPoly (ρ k).2 gi Df j := rfl
    have hB_eq : B k j = ∑ gi : Fin 14, p (X ((ρ k).1, j4MI gi)) * dnColPoly (ρ k).2 gi x j := rfl
    unfold dnColDeg
    by_cases h1 : j.val < 31
    · rw [ite_eq_left h1]
      have hδ0 : δ (A k j) = 0 := by
        rw [hA_eq, map_sum]
        refine Finset.sum_eq_zero fun gi _ => ?_
        rw [Derivation.leibniz, hfix k gi, smul_zero, add_zero, smul_eq_mul]
        simp only [dnColPoly, h1, ↓reduceDIte, hδ_int, mul_zero]
      refine ⟨fun r hr => ?_, ?_⟩
      · cases r with
        | zero => omega
        | succ r' => rw [Function.iterate_succ_apply, hδ0, hδ_iter_zero]
      · simp only [Function.iterate_zero, id_eq, Nat.factorial_zero, Nat.cast_one, one_mul,
          hA_eq, hB_eq]
        refine Finset.sum_congr rfl fun gi _ => ?_
        simp [dnColPoly, h1]
    · rw [ite_eq_right h1]
      by_cases h2 : j.val < 34
      · rw [ite_eq_left h2]
        have hδ1 : δ (A k j) = B k j := by
          rw [hA_eq, hB_eq, map_sum]
          refine Finset.sum_congr rfl fun gi _ => ?_
          rw [hδ_const_mul _ _ (hfix k gi)]
          congr 1
          simp only [dnColPoly, h1, h2, ↓reduceDIte, map_add, hδ_const_mul _ _ (hδ_int _), hDf]
        have hδ2 : δ (B k j) = 0 := by
          rw [hB_eq, map_sum]
          refine Finset.sum_eq_zero fun gi _ => ?_
          rw [hδ_const_mul _ _ (hfix k gi)]
          simp only [dnColPoly, h1, h2, ↓reduceDIte, map_add, hδ_const_mul _ _ (hδ_int _), hx,
            mul_zero, add_zero]
        refine ⟨fun r hr => ?_, by simpa using hδ1⟩
        match r, hr with
        | r' + 2, _ =>
          rw [Function.iterate_succ_apply, hδ1, Function.iterate_succ_apply, hδ2, hδ_iter_zero]
      · rw [ite_eq_right h2]
        have hδ_sq (i l : Fin 2) :
            δ (δ (Df i * Df l)) = (2 : L) * (x i * x l) ∧ δ (x i * x l) = 0 := by
          have h1' : δ (Df i * Df l) = x i * Df l + Df i * x l := by
            rw [Derivation.leibniz, hDf, hDf, smul_eq_mul, smul_eq_mul]; ring
          have h2' : δ (x i * x l) = 0 := by
            rw [Derivation.leibniz, hx, hx, smul_zero, smul_zero, add_zero]
          refine ⟨?_, h2'⟩
          rw [h1', map_add, Derivation.leibniz, Derivation.leibniz, hx, hx, hDf, hDf]
          simp only [smul_eq_mul, mul_zero, add_zero, zero_add]
          ring
        have hδ2 : δ (δ (A k j)) = (2 : L) * B k j := by
          rw [hA_eq, hB_eq, map_sum, map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun gi _ => ?_
          rw [hδ_const_mul _ _ (hfix k gi), hδ_const_mul _ _ (hfix k gi)]
          have hterm : δ (δ (dnColPoly (ρ k).2 gi Df j)) = (2 : L) * dnColPoly (ρ k).2 gi x j := by
            simp only [dnColPoly, h1, h2, ↓reduceDIte, sq, map_add,
              hδ_const_mul _ _ (hδ_int _), (hδ_sq _ _).1]
            ring
          rw [hterm]; ring
        have hδ3 : δ (B k j) = 0 := by
          rw [hB_eq, map_sum]
          refine Finset.sum_eq_zero fun gi _ => ?_
          rw [hδ_const_mul _ _ (hfix k gi)]
          simp only [dnColPoly, h1, h2, ↓reduceDIte, sq, map_add,
            hδ_const_mul _ _ (hδ_int _), (hδ_sq _ _).2, mul_zero, add_zero]
        refine ⟨fun r hr => ?_, ?_⟩
        · match r, hr with
          | r' + 3, _ =>
            have hδtwo : δ (2 : L) = 0 := by simpa using hδ_int 2
            rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hδ2,
              Function.iterate_succ_apply, hδ_const_mul _ _ hδtwo,
              hδ3, mul_zero, hδ_iter_zero]
        · simpa [Function.iterate_succ_apply, Nat.factorial] using hδ2
  -- Compute `δ^[13] (A.det)` term-by-term!
  have hprod_fact_ne : (∏ j : Fin 39, (Nat.factorial (dnColDeg j) : L)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hperm (σ : Equiv.Perm (Fin 39)) :
      δ^[13] (∏ j : Fin 39, A (σ j) j) = (Nat.factorial 13 : L) * ∏ j : Fin 39, B (σ j) j := by
    have ⟨_, htop⟩ := deriv_iterate_prod δ Finset.univ dnColDeg (fun j => A (σ j) j)
      (fun j _ r hr => (hentry (σ j) j).1 r hr)
    rw [sum_dnColDeg] at htop
    have hrhs : (∏ j : Fin 39, δ^[dnColDeg j] (A (σ j) j)) =
        (∏ j : Fin 39, (Nat.factorial (dnColDeg j) : L)) * ∏ j : Fin 39, B (σ j) j := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ => (hentry (σ j) j).2
    rw [hrhs] at htop
    have hmul : (∏ j : Fin 39, (Nat.factorial (dnColDeg j) : L)) *
        (δ^[13] (∏ j : Fin 39, A (σ j) j) - (Nat.factorial 13 : L) * ∏ j : Fin 39, B (σ j) j) = 0 := by
      linear_combination htop
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hprod_fact_ne)
  have hdet13 : δ^[13] A.det = (Nat.factorial 13 : L) * B.det := by
    rw [Matrix.det_apply, Matrix.det_apply, hδ_iter_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, Units.smul_def, hδ_iter_zsmul, hperm σ, zsmul_eq_mul, zsmul_eq_mul]
    ring
  intro hA0
  rw [hA0, hδ_iter_zero] at hdet13
  have h13 : (Nat.factorial 13 : L) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero 13)
  exact hdetx ((mul_eq_zero.mp hdet13.symm).resolve_left h13)

end Degree13Derivation

/-! ### 3. Main Codimension-3 Exclusion and Global All-Points Openness for `n = 2, q ≥ 9` -/

section MainTheoremsN2

/-- **Codimension-3 Minimal-Prime Exclusion for `Psi2` (`n = 2`, ALL `q > qThreshold 2 = 8`)**:
no minimal prime `P = ker p` of `idealPsi2 2 q` can omit a set `B` of `≤ 2` jet coordinates! -/
theorem psi2_exclusion_n2 {q : ℕ} (hq : qThreshold 2 < q)
    (L : Type) [Field L] [Algebra ℝ L] [CharZero L]
    (p : Point 2 q L) (hP : RingHom.ker p.toRingHom ∈ (idealPsi2 2 q).minimalPrimes)
    (B : Finset (Index 2 q)) (hB : B.card ≤ 2) (homit : Omit p B) :
    False := by
  classical
  have hq9 : 9 ≤ q := by
    have hqt : qThreshold 2 = 8 := by decide
    omega
  have hind2 : Independent p (indices 2 q 2) :=
    independent_twoJet_of_omit (by decide : 0 < 2) hq p hP hB homit
  obtain ⟨a, ha3, hact, hfree⟩ :=
    last_active_ge_three (by decide : 0 < 2) hq p hP hB homit
  -- 1. Choose `r_*` touching `B`, then `r₁ ≠ r_*` catching any remaining element of `B`,
  --    and `R : Fin 7 ↪ Fin q` completely disjoint from `{r_*, r₁}` (hence from `B`!).
  obtain ⟨r_star, r₁, hr_ne, g_omit, R, hr₁_not, hR_star, hdisj⟩ :
      ∃ (r_star r₁ : Fin q), r₁ ≠ r_star ∧
      ∃ (g_omit : Option (Fin 14)) (R : Fin 7 ↪ Fin q),
        r₁ ∉ Set.range R ∧ r_star ∉ Set.range R ∧ Disjoint (T1 R r₁ g_omit) B := by
    let r_star : Fin q := if h : B.Nonempty then h.choose.1 else ⟨0, by omega⟩
    let B' : Finset (Index 2 q) := B.filter fun t => t.1 ≠ r_star
    have hB'_card : B'.card ≤ 1 := by
      by_cases hne : B.Nonempty
      · have hm : hne.choose ∈ B := hne.choose_spec
        have hnot : hne.choose ∉ B' := by simp [B', r_star, hne]
        have hsub : B' ⊆ B.erase hne.choose := fun t ht =>
          Finset.mem_erase.mpr ⟨fun e => hnot (e ▸ ht), (Finset.mem_filter.mp ht).1⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hm] at hle
        omega
      · have hBe : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        simp [B', hBe]
    obtain ⟨r₁, hr₁_ne, hB'_in_r1⟩ : ∃ r₁ : Fin q, r₁ ≠ r_star ∧ ∀ t ∈ B', t.1 = r₁ := by
      by_cases hne' : B'.Nonempty
      · refine ⟨hne'.choose.1, (Finset.mem_filter.mp hne'.choose_spec).2, fun t ht => ?_⟩
        have heq : t = hne'.choose :=
          Finset.card_le_one.mp hB'_card t ht hne'.choose hne'.choose_spec
        rw [heq]
      · have hcard : 1 ≤ (Finset.univ.erase r_star).card := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
          omega
        obtain ⟨r₁, hr₁⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.erase r_star).card)
        exact ⟨r₁, (Finset.mem_erase.mp hr₁).1, fun t ht => absurd ⟨t, ht⟩ hne'⟩
    let g_omit : Option (Fin 14) :=
      if h : ∃ g : Fin 14, (r₁, j4MI g) ∈ B' then some h.choose else none
    let rem : Finset (Fin q) := (Finset.univ.erase r_star).erase r₁
    have hrem_card : 7 ≤ rem.card := by
      have h1 : (Finset.univ.erase r_star).card = q - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      have hmem : r₁ ∈ Finset.univ.erase r_star :=
        Finset.mem_erase.mpr ⟨hr₁_ne, Finset.mem_univ _⟩
      rw [Finset.card_erase_of_mem hmem, h1]
      omega
    obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le (by simpa using hrem_card :
      Fintype.card (Fin 7) ≤ Fintype.card ↥rem)
    let R : Fin 7 ↪ Fin q := ι.trans ⟨Subtype.val, Subtype.val_injective⟩
    have hr₁_not : r₁ ∉ Set.range R := by
      rintro ⟨i, hi⟩
      exact (Finset.mem_erase.mp (ι i).2).1 hi
    have hR_star : r_star ∉ Set.range R := by
      rintro ⟨i, hi⟩
      exact (Finset.mem_erase.mp (Finset.mem_erase.mp (ι i).2).2).1 hi
    have hdisj : Disjoint (T1 R r₁ g_omit) B := by
      refine Finset.disjoint_left.mpr fun t ht htB => ?_
      rcases Finset.mem_union.mp ht with hS | h1
      · obtain ⟨⟨i, g⟩, _, rfl⟩ := Finset.mem_image.mp hS
        have hne_star : R i ≠ r_star := fun e => hR_star ⟨i, e⟩
        have htB' : (R i, j4MI g) ∈ B' := Finset.mem_filter.mpr ⟨htB, hne_star⟩
        exact hr₁_not ⟨i, hB'_in_r1 _ htB'⟩
      · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp h1
        have hne_gom : some g ≠ g_omit := (Finset.mem_filter.mp hg).2
        have htB' : (r₁, j4MI g) ∈ B' := Finset.mem_filter.mpr ⟨htB, hr₁_ne⟩
        have hex : ∃ g' : Fin 14, (r₁, j4MI g') ∈ B' := ⟨g, htB'⟩
        have hch : (r₁, j4MI hex.choose) ∈ B' := hex.choose_spec
        have heq_t : (r₁, j4MI g) = (r₁, j4MI hex.choose) :=
          Finset.card_le_one.mp hB'_card _ htB' _ hch
        have heq_g : g = hex.choose := j4MI_injective (congrArg Prod.snd heq_t)
        apply hne_gom
        simp [g_omit, hex, heq_g]
    exact ⟨r_star, r₁, hr₁_ne, g_omit, R, hr₁_not, hR_star, hdisj⟩
  -- 2. Apply `dn_rank39_e0_or_e1` to get `x ∈ {![1, 0], ![0, 1]}` with injective `mulVec`!
  have hindT1 : Independent p (T1 R r₁ g_omit) := homit (T1 R r₁ g_omit) hdisj
  let rows8 : Option (Fin 7) × Fin 6 → Fin q × Fin 6 := fun x => (x.1.elim r₁ R, x.2)
  have hrank := dn_rank39_e0_or_e1 hr₁_not hindT1
  obtain ⟨x, hx_const, hinj⟩ : ∃ x : Fin 2 → L,
      (∀ (δ : Derivation ℝ L L) (i : Fin 2), δ (x i) = 0) ∧
      Function.Injective ((dnMatrix2L p x).submatrix rows8 id).mulVec := by
    rcases hrank with h0 | h1
    · refine ⟨![1, 0], fun δ i => ?_, h0⟩
      fin_cases i
      · exact Derivation.map_one_eq_zero δ
      · exact map_zero δ
    · refine ⟨![0, 1], fun δ i => ?_, h1⟩
      fin_cases i
      · exact map_zero δ
      · exact Derivation.map_one_eq_zero δ
  -- 3. Select 39 rows `ρ` inside `rows8` (all components `≠ r_star`) with `det ≠ 0`!
  obtain ⟨σ, hdetx⟩ := select_rows _ hinj
  let ρ : Fin 39 → Fin q × Fin 6 := rows8 ∘ σ
  have hdetx' : ((dnMatrix2L p x).submatrix ρ id).det ≠ 0 := by
    simpa [ρ, Matrix.submatrix_submatrix] using hdetx
  have hρ_ne_star (k : Fin 39) : (ρ k).1 ≠ r_star := by
    dsimp only [ρ, Function.comp_apply, rows8]
    cases hσ : (σ k).1 with
    | none => exact hr_ne
    | some i => exact fun e => hR_star ⟨i, e⟩
  -- 4. Retarget an active polynomial `f ∈ P ∩ subringOf (indices 2 q a)` onto component `r_star`
  --    and move `gradient p f'` to `x` while fixing EVERY 4-jet variable on components `≠ r_star`!
  obtain ⟨f, hf_sub, hf0, u, hu_deg, hu_ne⟩ := hact
  obtain ⟨f', hf'_sub, hf'0, hf'_act⟩ := shear_retarget p hP hf_sub hf0 u.1 r_star u.2 hu_ne
  have hu'_lev : (r_star, u.2) ∈ level 2 q a := mem_level.mpr ⟨fun h0 => by
    rw [h0, show deg (0 : MI 2) = 0 by simp [deg]] at hu_deg; omega, hu_deg.le⟩
  obtain ⟨δ, _, hδ_other, hδ_grad⟩ :=
    movement_on_component (by omega : 1 ≤ a) p (hfree (a + 1) (by omega))
      hf'_sub (r_star, u.2) hu'_lev hu_deg hf'_act x
  have hfix (k : Fin 39) (gi : Fin 14) : δ (p (X ((ρ k).1, j4MI gi))) = 0 := by
    refine hδ_other ((ρ k).1, j4MI gi) ?_ (hρ_ne_star k)
    exact included.mpr ((j4MI_deg_le_four gi).trans (by omega))
  -- 5. Degree-13 derivation lift + Cramer DN contradiction!
  have hdet_grad : ((dnMatrix2L p (gradient p f')).submatrix ρ id).det ≠ 0 :=
    det_dn39_ne_zero_of_deriv p δ ρ (gradient p f') x hfix hδ_grad (hx_const δ) hdetx'
  exact clearsDN_contradiction_of_dn39 hq p hP hind2 hf'0 ρ hdet_grad

/-- Codimension-3 small-set avoidance for `idealPsi2 2 q` (`∀ q > qThreshold 2 = 8`). -/
theorem psi2_avoids_n2 {q : ℕ} (hq : qThreshold 2 < q) : AvoidsSmallSetsPsi2 2 q :=
  avoids_of_exclusion fun L _ _ _ p hP B hB homit => psi2_exclusion_n2 hq L p hP B hB homit

/-- Existence of an actual multiplier `b ∈ idealPsi2 2 q` carrying a finite regular
codimension-3 cover `Curved.Poly.Cover S G b` for ALL `q > qThreshold 2 = 8`. -/
theorem psi2_cover_n2 {q : ℕ} (hq : qThreshold 2 < q) : HasRegularCoverPsi2 2 q :=
  hasRegularCoverPsi2_of_avoids (Nat.zero_lt_of_lt hq) (psi2_avoids_n2 hq)

/-- **Global All-Points Smooth Openness for Gromov 73–74 in `n = 2, q = 9`** (sharp threshold
`qThreshold 2 + 1 = 9`): removes the fixed-point restriction `x₀` completely, with a single
common order `d`, smooth `GenMachine`, and strong Whitney open-dense `U ⊆ C^∞(ℝ², ℝ⁹)`. -/
theorem higher_isometric_all_points_openness_2_9 : AllPointsOpenness2 2 9 :=
  allPointsOpenness2_of_cover (psi2_cover_n2 (by decide : qThreshold 2 < 9))

/-- **Global All-Points Smooth Openness for Gromov 73–74 in `n = 2` for ALL `q > qThreshold 2 = 8`**. -/
theorem higher_isometric_all_points_openness_n2 {q : ℕ} (hq : qThreshold 2 < q) :
    AllPointsOpenness2 2 q :=
  allPointsOpenness2_of_cover (psi2_cover_n2 hq)

end MainTheoremsN2

end HigherOrderPDE.HigherIsometric.AllPoints
end
