module

public import polya_eigenvalues.box_polya
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Tactic

/-!
# Pólya's 1961 Tiling Domain Theorem and Explicit Lattice-Tiling Instances

This module formalizes **Pólya's 1961 theorem** proving Pólya's Conjecture for every open domain
`Ω ⊂ ℝ^d` that tiles Euclidean space `ℝ^d` by congruent copies (and more generally, asymptotically
packs cubes at density `1`), together with completely unconditional proofs that every exact
isometry tiling, every lattice fundamental domain, every parallelepiped `A((0, 1)^d)`
(`A ∈ GL_d(ℝ)`), every rectangular box, and every finite disjoint union of tiling domains
satisfies Pólya's conjecture:

- `DirichletCountingSystem.count_biUnion_finset` & `sum_count_le_of_pairwiseDisjoint`:
  finite disjoint-union additivity and superadditivity from the four spectral axioms.
- `polya_tiling_counting` & `polya_tiling_eigenvalue`: Pólya's 1961 tiling proof
  `N(Λ; Ω) ≤ (2π)^(-d) ω_d |Ω| Λ^(d/2)` and `λ_{k+1}(Ω) ≥ (2π)^2 ((k+1) / (ω_d |Ω|))^(2/d)`.
- `exactTiling_tilesEuclideanSpace` & `polya_exact_tiling`: unconditional density-`1` cube
  packing `m(R) * |Ω| / R^d → 1` for ANY bounded open domain admitting an arbitrary Euclidean
  isometry tiling of `ℝ^d` up to measure zero (translations, rotations, reflections, glide
  reflections, etc.).
- `polya_lattice_tiling`: Pólya's conjecture for ANY bounded open fundamental domain of ANY
  full-rank lattice `Γ = A(ℤ^d)` (`A ∈ GL_d(ℝ)`).
- `polya_parallelepiped`: explicit parallelepiped instance `A '' openBox (fun _ => 1)` with
  exact volume `|det A|`.
- `polya_openBox_tiling`: explicit rectangular box tiling instance.
- `polya_disjoint_union` & `polya_finite_congruent_union`: closure under arbitrary finite
  disjoint unions of tiling domains.
-/

@[expose] public section
set_option autoImplicit false

namespace PolyaEigenvalues

open MeasureTheory Filter Topology Real

section CountingSystemHelpers

lemma DirichletCountingSystem.count_empty {d : ℕ} (S : DirichletCountingSystem d) (Λ : ℝ) :
    S.count ∅ Λ = 0 := by
  have h := S.disjoint_union_add isOpen_empty isOpen_empty (Set.disjoint_empty ∅) Λ
  rw [Set.union_empty] at h
  omega

lemma DirichletCountingSystem.count_biUnion_finset {d : ℕ} (S : DirichletCountingSystem d)
    {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {U : ι → Set (EuclideanSpace ℝ (Fin d))}
    (hopen : ∀ j ∈ s, IsOpen (U j))
    (hdisj : (s : Set ι).PairwiseDisjoint U) (Λ : ℝ) :
    S.count (⋃ j ∈ s, U j) Λ = ∑ j ∈ s, S.count (U j) Λ := by
  induction s using Finset.induction_on with
  | empty =>
    simp [S.count_empty]
  | insert a s ha ih =>
    have hopen_a : IsOpen (U a) := hopen a (Finset.mem_insert_self a s)
    have hopen_s : ∀ j ∈ s, IsOpen (U j) := fun j hj => hopen j (Finset.mem_insert_of_mem hj)
    have hopen_U : IsOpen (⋃ j ∈ s, U j) := isOpen_biUnion hopen_s
    have hdisj_s : (s : Set ι).PairwiseDisjoint U :=
      hdisj.subset (by intro x hx; exact Finset.mem_insert_of_mem hx)
    have hdisj_a : Disjoint (U a) (⋃ j ∈ s, U j) := by
      rw [Set.disjoint_iUnion₂_right]
      intro j hj
      have hne : a ≠ j := fun h => ha (h ▸ hj)
      exact hdisj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hj) hne
    have hunion : (⋃ j ∈ insert a s, U j) = U a ∪ ⋃ j ∈ s, U j := by
      ext x
      simp
    rw [hunion, S.disjoint_union_add hopen_a hopen_U hdisj_a Λ,
      ih hopen_s hdisj_s, Finset.sum_insert ha]

lemma DirichletCountingSystem.sum_count_le_of_pairwiseDisjoint {d : ℕ}
    (S : DirichletCountingSystem d) {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {U : ι → Set (EuclideanSpace ℝ (Fin d))} {V : Set (EuclideanSpace ℝ (Fin d))}
    (hopen : ∀ j ∈ s, IsOpen (U j)) (hV : IsOpen V)
    (hsub : ∀ j ∈ s, U j ⊆ V)
    (hdisj : (s : Set ι).PairwiseDisjoint U) (Λ : ℝ) :
    ∑ j ∈ s, S.count (U j) Λ ≤ S.count V Λ := by
  rw [← S.count_biUnion_finset s hopen hdisj Λ]
  exact S.mono_domain (isOpen_biUnion hopen) hV (Set.iUnion₂_subset hsub) Λ

end CountingSystemHelpers

section IsometryMeasurePreservation

/-- On a Euclidean space, any isometry fixing `0` preserves inner products and is hence a
linear isometry equivalence (via polarization, avoiding heavy affine imports). -/
private noncomputable def isometryEquivToLinearOfMapZero {d : ℕ}
    (g : EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d)) (hg0 : g 0 = 0) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) := by
  have hnorm : ∀ x, ‖g x‖ = ‖x‖ := fun x => by
    have := g.dist_eq x 0
    simpa [hg0, dist_zero_right] using this
  have hinner : ∀ x y, inner ℝ (g x) (g y) = inner ℝ x y := fun x y => by
    have hd : ‖g x - g y‖ = ‖x - y‖ := by
      simpa [dist_eq_norm] using g.dist_eq x y
    have h1 := norm_sub_sq_real (g x) (g y)
    have h2 := norm_sub_sq_real x y
    rw [hd, hnorm x, hnorm y] at h1
    linarith
  exact
    { toFun := g
      invFun := g.symm
      left_inv := g.left_inv
      right_inv := g.right_inv
      map_add' := fun x y => by
        rw [← sub_eq_zero, ← norm_eq_zero]
        have hsq : ‖g (x + y) - (g x + g y)‖ ^ 2 = 0 := by
          rw [norm_sub_sq_real, norm_add_sq_real, inner_add_right,
            hnorm, hnorm, hnorm, hinner, hinner, hinner,
            norm_add_sq_real, inner_add_left, inner_add_left,
            real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
            real_inner_comm y x]
          ring
        nlinarith [norm_nonneg (g (x + y) - (g x + g y))]
      map_smul' := fun c x => by
        dsimp only [RingHom.id_apply]
        rw [← sub_eq_zero, ← norm_eq_zero]
        have hsq : ‖g (c • x) - c • g x‖ ^ 2 = 0 := by
          rw [norm_sub_sq_real, norm_smul, inner_smul_right,
            hnorm, hnorm, hinner, norm_smul, inner_smul_left,
            real_inner_self_eq_norm_sq, mul_pow, Real.norm_eq_abs, sq_abs]
          simp only [conj_trivial]
          ring
        nlinarith [norm_nonneg (g (c • x) - c • g x)]
      norm_map' := hnorm }

/-- Every Euclidean isometry equivalence on `ℝ^d` preserves Lebesgue measure. -/
lemma isometryEquiv_measurePreserving {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d)) :
    MeasurePreserving f volume volume := by
  let g : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
    isometryEquivToLinearOfMapZero (f.trans (IsometryEquiv.addRight (f 0)).symm) (by simp)
  have hcomp : (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =
      (fun x => x + f 0) ∘ (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) := by
    ext x
    simp [g, isometryEquivToLinearOfMapZero]
  rw [hcomp]
  exact (measurePreserving_add_right volume (f 0)).comp g.measurePreserving

lemma volume_isometryEquiv_image {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d))
    {s : Set (EuclideanSpace ℝ (Fin d))} (hs : NullMeasurableSet s volume) :
    volume (f '' s) = volume s := by
  have himg : f '' s = f.symm ⁻¹' s := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa using hx
    · intro hy
      exact ⟨f.symm y, hy, by simp⟩
  rw [himg]
  exact (isometryEquiv_measurePreserving f.symm).measure_preimage hs

end IsometryMeasurePreservation

section PolyaTilingTheorem

/-- Pólya's asymptotic tiling condition: `Ω ⊂ ℝ^d` is an open set of positive finite volume
such that for all sufficiently large `R`, the open cube `(0, R)^d` contains `m(R)` pairwise
disjoint congruent copies of `Ω` with asymptotic volume density `m(R) * |Ω| / R^d → 1`. -/
def TilesEuclideanSpace {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsOpen Ω ∧ 0 < (volume Ω).toReal ∧ volume Ω ≠ ⊤ ∧
  ∃ m : ℝ → ℕ,
    (∀ᶠ R : ℝ in atTop,
      ∃ copies : Fin (m R) → (EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d)),
        (∀ j, (copies j) '' Ω ⊆ openBox (fun _ => R)) ∧
        Pairwise (Function.onFun Disjoint (fun j => (copies j) '' Ω))) ∧
    Tendsto (fun R : ℝ => (m R : ℝ) * (volume Ω).toReal / R ^ d) atTop (𝓝 1)

/-- **Pólya's 1961 Tiling Domain Theorem (Counting Form):**
For every `d ≥ 1`, every `DirichletCountingSystem d`, every tiling domain `Ω ⊂ ℝ^d`, and
every `Λ ≥ 0`,
`N(Λ; Ω) ≤ (2π)^(-d) * ω_d * |Ω| * Λ^(d/2)`. -/
theorem polya_tiling_counting {d : ℕ} (hd : 1 ≤ d) (S : DirichletCountingSystem d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TilesEuclideanSpace Ω)
    {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    (S.count Ω Λ : ℝ) ≤
      (2 * Real.pi) ^ (-(d : ℝ)) * omega_d d * (volume Ω).toReal * Λ ^ ((d : ℝ) / 2) := by
  obtain ⟨hopen, hvol_pos, _, m, hpack, hdens⟩ := hΩ
  have hbound : ∀ᶠ R : ℝ in atTop,
      ((m R : ℝ) * (volume Ω).toReal / R ^ d) * (S.count Ω Λ : ℝ) ≤
        (2 * Real.pi) ^ (-(d : ℝ)) * omega_d d * (volume Ω).toReal * Λ ^ ((d : ℝ) / 2) := by
    filter_upwards [hpack, Filter.eventually_gt_atTop (0 : ℝ)] with R hR_pack hR_pos
    obtain ⟨copies, hsub, hdisj⟩ := hR_pack
    have hcopies_open : ∀ j ∈ (Finset.univ : Finset (Fin (m R))), IsOpen ((copies j) '' Ω) :=
      fun j _ => (copies j).toHomeomorph.isOpenMap Ω hopen
    have hcopies_disj : ((Finset.univ : Finset (Fin (m R))) : Set (Fin (m R))).PairwiseDisjoint
        (fun j => (copies j) '' Ω) :=
      fun i _ j _ hne => hdisj hne
    have hsum_le : ∑ j : Fin (m R), S.count ((copies j) '' Ω) Λ ≤
        S.count (openBox (fun _ : Fin d => R)) Λ :=
      S.sum_count_le_of_pairwiseDisjoint Finset.univ hcopies_open (isOpen_openBox _)
        (fun j _ => hsub j) hcopies_disj Λ
    simp_rw [fun j => S.isometry_inv (copies j) hopen Λ] at hsum_le
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      S.eq_boxCount (fun _ => R) (fun _ => hR_pos) Λ] at hsum_le
    have hreal : (m R : ℝ) * (S.count Ω Λ : ℝ) ≤ (boxCount (fun _ : Fin d => R) Λ : ℝ) := by
      exact_mod_cast hsum_le
    have hbox := polya_box_counting hd (L := fun _ : Fin d => R) (fun _ => hR_pos) hΛ
    have hprodR : (∏ _i : Fin d, R) = R ^ d := by simp
    rw [hprodR] at hbox
    have hRpow_pos : 0 < R ^ d := pow_pos hR_pos d
    have hcomb : (m R : ℝ) * (S.count Ω Λ : ℝ) ≤
        (2 * Real.pi) ^ (-(d : ℝ)) * omega_d d * R ^ d * Λ ^ ((d : ℝ) / 2) :=
      le_trans hreal hbox
    have hfac_nonneg : 0 ≤ (volume Ω).toReal / R ^ d := div_nonneg hvol_pos.le hRpow_pos.le
    have hmul := mul_le_mul_of_nonneg_left hcomb hfac_nonneg
    have hlhs_eq : ((volume Ω).toReal / R ^ d) * ((m R : ℝ) * (S.count Ω Λ : ℝ)) =
        ((m R : ℝ) * (volume Ω).toReal / R ^ d) * (S.count Ω Λ : ℝ) := by ring
    have hrhs_eq : ((volume Ω).toReal / R ^ d) *
        ((2 * Real.pi) ^ (-(d : ℝ)) * omega_d d * R ^ d * Λ ^ ((d : ℝ) / 2)) =
        (2 * Real.pi) ^ (-(d : ℝ)) * omega_d d * (volume Ω).toReal * Λ ^ ((d : ℝ) / 2) := by
      field_simp [hRpow_pos.ne']
    linarith
  have htend : Tendsto
      (fun R : ℝ => ((m R : ℝ) * (volume Ω).toReal / R ^ d) * (S.count Ω Λ : ℝ))
      atTop (𝓝 (S.count Ω Λ : ℝ)) := by
    simpa [one_mul] using hdens.mul_const (S.count Ω Λ : ℝ)
  exact le_of_tendsto htend hbound

/-- **Pólya's 1961 Tiling Domain Theorem (Eigenvalue Form):**
For every `d ≥ 1`, every tiling domain `Ω ⊂ ℝ^d`, every compatible `DirichletSpectrum d S Ω`,
and every `k : ℕ`,
`(2π)^2 * ((k + 1) / (ω_d * |Ω|))^(2/d) ≤ λ_{k+1}(Ω)`. -/
theorem polya_tiling_eigenvalue {d : ℕ} (hd : 1 ≤ d) (S : DirichletCountingSystem d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TilesEuclideanSpace Ω)
    (spec : DirichletSpectrum d S Ω) (k : ℕ) :
    (2 * Real.pi) ^ 2 * ((k + 1 : ℝ) / (omega_d d * (volume Ω).toReal)) ^ ((2 : ℝ) / d) ≤
      spec.eigval k := by
  have hvol_pos : 0 < (volume Ω).toReal := hΩ.2.1
  have hΛ : 0 ≤ spec.eigval k := spec.nonneg k
  have hk_le : (k + 1 : ℝ) ≤ weylCount d (volume Ω).toReal (spec.eigval k) := by
    calc (k + 1 : ℝ)
        = ((k + 1 : ℕ) : ℝ) := by norm_cast
      _ ≤ (S.count Ω (spec.eigval k) : ℝ) := Nat.cast_le.mpr (spec.rank_le_count k)
      _ ≤ weylCount d (volume Ω).toReal (spec.eigval k) :=
          polya_tiling_counting hd S hΩ hΛ
  exact polya_eigenvalue_of_counting hd hvol_pos hΛ (by positivity) hk_le

end PolyaTilingTheorem

section ExactCongruentTilings

/-- **Unconditional Density-`1` Cube Packing for Arbitrary Exact Congruent Tilings:**
If `Ω ⊂ ℝ^d` (`d ≥ 1`) is open and bounded, and `{f n '' Ω | n : ι}` is ANY family of
pairwise-disjoint Euclidean-congruent copies of `Ω` covering `ℝ^d` up to measure zero, then `Ω`
satisfies `TilesEuclideanSpace Ω` (in particular `m(R) * |Ω| / R^d → 1` as `R → +∞`). -/
theorem exactTiling_tilesEuclideanSpace {d : ℕ} (hd : 1 ≤ d)
    {ι : Type*} (f : ι → (EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d)))
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    (hdisj : Pairwise (Function.onFun Disjoint (fun n : ι => f n '' Ω)))
    (hcover : volume ((⋃ n : ι, f n '' Ω)ᶜ) = 0) :
    TilesEuclideanSpace Ω := by
  classical
  -- Step 1: `Ω` is nonempty, hence `0 < volume Ω < ⊤`.
  have huniv_ne_zero : volume (Set.univ : Set (EuclideanSpace ℝ (Fin d))) ≠ 0 := by
    intro h0
    have hball_le : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≤
        volume (Set.univ : Set (EuclideanSpace ℝ (Fin d))) := measure_mono (Set.subset_univ _)
    rw [h0, nonpos_iff_eq_zero, volume_ball_eq_omega_d hd zero_le_one 0, one_pow, mul_one,
      ENNReal.ofReal_eq_zero] at hball_le
    exact not_lt_of_ge hball_le (omega_d_pos d)
  have hΩ_nonempty : Ω.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hU : (⋃ n : ι, f n '' Ω) = ∅ := by simp [hempty]
    rw [hU, Set.compl_empty] at hcover
    exact huniv_ne_zero hcover
  obtain ⟨x₀, hx₀⟩ := hΩ_nonempty
  obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp hopen x₀ hx₀
  obtain ⟨D₀, hD₀_sub⟩ := hbdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  let D : ℝ := max D₀ 1
  have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_right D₀ 1)
  have hΩ_ball : Ω ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) D :=
    hD₀_sub.trans (Metric.closedBall_subset_closedBall (le_max_left D₀ 1))
  have hvol_ne_top : volume Ω ≠ ⊤ := by
    refine ne_of_lt (lt_of_le_of_lt (measure_mono hΩ_ball) ?_)
    rw [volume_closedBall_eq_omega_d hd hD_pos.le 0]
    exact ENNReal.ofReal_lt_top
  have hvol_pos_enn : 0 < volume Ω := by
    refine lt_of_lt_of_le ?_ (measure_mono hε_sub)
    rw [volume_ball_eq_omega_d hd hε_pos.le x₀, ENNReal.ofReal_pos]
    exact mul_pos (omega_d_pos d) (pow_pos hε_pos d)
  have hvol_pos : 0 < (volume Ω).toReal := ENNReal.toReal_pos hvol_pos_enn.ne' hvol_ne_top
  -- Step 2: For every `R > 0`, define `I R = {n : ι | f n '' Ω ⊆ openBox (fun _ => R)}` and prove
  -- it is finite by volume comparison.
  let I : ℝ → Set ι := fun R => {n : ι | f n '' Ω ⊆ openBox (fun _ : Fin d => R)}
  have hI_fin : ∀ R : ℝ, 0 < R → (I R).Finite := by
    intro R hR_pos
    by_contra hinf
    let N : ℕ := Nat.floor (R ^ d / (volume Ω).toReal) + 1
    obtain ⟨F, hF_sub, hF_card⟩ := (Set.not_finite.mp hinf).exists_subset_card_eq N
    have hF_disj : (F : Set ι).PairwiseDisjoint (fun n => f n '' Ω) :=
      fun a _ b _ hne => hdisj hne
    have hF_meas : ∀ n ∈ F, MeasurableSet (f n '' Ω) :=
      fun n _ => ((f n).toHomeomorph.isOpenMap Ω hopen).measurableSet
    have hvol_le : ∑ n ∈ F, volume (f n '' Ω) ≤ volume (openBox (fun _ : Fin d => R)) := by
      rw [← measure_biUnion_finset hF_disj hF_meas]
      exact measure_mono (Set.iUnion₂_subset fun n hn => hF_sub hn)
    simp_rw [fun n => volume_isometryEquiv_image (f n) hopen.measurableSet.nullMeasurableSet]
      at hvol_le
    rw [Finset.sum_const, hF_card, nsmul_eq_mul,
      volume_openBox (fun _ => hR_pos.le)] at hvol_le
    have hprodR : (∏ _i : Fin d, R) = R ^ d := by simp
    rw [hprodR] at hvol_le
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_le
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (pow_nonneg hR_pos.le d)] at hreal
    have hN_gt : R ^ d / (volume Ω).toReal < (N : ℝ) := by
      dsimp only [N]
      push_cast
      exact Nat.lt_floor_add_one _
    have hmul_gt : R ^ d < (N : ℝ) * (volume Ω).toReal := (div_lt_iff₀ hvol_pos).mp hN_gt
    linarith
  -- Step 3: Set `m R := (I R).ncard`, construct the packing, and squeeze `m R * |Ω| / R^d → 1`.
  let m : ℝ → ℕ := fun R => (I R).ncard
  refine ⟨hopen, hvol_pos, hvol_ne_top, m, ?_, ?_⟩
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR_pos
    let F : Finset ι := (hI_fin R hR_pos).toFinset
    have hF_card : F.card = m R := by
      dsimp only [m]
      rw [Set.ncard_eq_toFinset_card (I R) (hI_fin R hR_pos)]
    let e : Fin (m R) ≃ F := (Fintype.equivFinOfCardEq (by simp [hF_card])).symm
    refine ⟨fun j => f (e j).1, ?_, ?_⟩
    · intro j
      exact (Set.Finite.mem_toFinset _).mp (e j).2
    · intro j₁ j₂ hne
      have hval_ne : (e j₁).1 ≠ (e j₂).1 := fun heq => hne (e.injective (Subtype.ext heq))
      exact hdisj hval_ne
  · -- Prove `Tendsto (fun R => (m R : ℝ) * (volume Ω).toReal / R^d) atTop (𝓝 1)` by squeezing
    -- between `(1 - 4 * D / R)^d` and `1`.
    have hupper : ∀ᶠ R : ℝ in atTop,
        (m R : ℝ) * (volume Ω).toReal / R ^ d ≤ 1 := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR_pos
      let F : Finset ι := (hI_fin R hR_pos).toFinset
      have hF_card : F.card = m R := by
        dsimp only [m]
        rw [Set.ncard_eq_toFinset_card (I R) (hI_fin R hR_pos)]
      have hF_disj : (F : Set ι).PairwiseDisjoint (fun n => f n '' Ω) :=
        fun a _ b _ hne => hdisj hne
      have hF_meas : ∀ n ∈ F, MeasurableSet (f n '' Ω) :=
        fun n _ => ((f n).toHomeomorph.isOpenMap Ω hopen).measurableSet
      have hvol_le : ∑ n ∈ F, volume (f n '' Ω) ≤ volume (openBox (fun _ : Fin d => R)) := by
        rw [← measure_biUnion_finset hF_disj hF_meas]
        exact measure_mono (Set.iUnion₂_subset fun n hn => (Set.Finite.mem_toFinset _).mp hn)
      simp_rw [fun n => volume_isometryEquiv_image (f n) hopen.measurableSet.nullMeasurableSet]
        at hvol_le
      rw [Finset.sum_const, hF_card, nsmul_eq_mul, volume_openBox (fun _ => hR_pos.le)] at hvol_le
      have hprodR : (∏ _i : Fin d, R) = R ^ d := by simp
      rw [hprodR] at hvol_le
      have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_le
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast,
        ENNReal.toReal_ofReal (pow_nonneg hR_pos.le d)] at hreal
      exact (div_le_one (pow_pos hR_pos d)).mpr hreal
    have hlower : ∀ᶠ R : ℝ in atTop,
        (1 - 4 * D / R) ^ d ≤ (m R : ℝ) * (volume Ω).toReal / R ^ d := by
      filter_upwards [Filter.eventually_gt_atTop (4 * D)] with R hR_gt
      have hR_pos : 0 < R := by linarith
      let F : Finset ι := (hI_fin R hR_pos).toFinset
      have hF_card : F.card = m R := by
        dsimp only [m]
        rw [Set.ncard_eq_toFinset_card (I R) (hI_fin R hR_pos)]
      let U : Set (EuclideanSpace ℝ (Fin d)) := ⋃ n ∈ F, f n '' Ω
      let Qin : Set (EuclideanSpace ℝ (Fin d)) :=
        {y | ∀ i : Fin d, 2 * D < y i ∧ y i < R - 2 * D}
      have hQin_open : IsOpen Qin := by
        have h : Qin = ⋂ i : Fin d, (fun y : EuclideanSpace ℝ (Fin d) => y i) ⁻¹'
            Set.Ioo (2 * D) (R - 2 * D) := by
          ext y
          simp [Qin, Set.mem_Ioo]
        rw [h]
        exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (EuclideanSpace.proj i).continuous
      have hQin_vol : volume Qin = ENNReal.ofReal ((R - 4 * D) ^ d) := by
        have hpre : (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) ⁻¹' Qin =
            Set.univ.pi (fun _ : Fin d => Set.Ioo (2 * D) (R - 2 * D)) := by
          ext x
          simp [Qin, Set.mem_pi, Set.mem_Ioo]
        rw [← (PiLp.volume_preserving_toLp (Fin d)).measure_preimage
          hQin_open.measurableSet.nullMeasurableSet, hpre, volume_pi_pi]
        simp only [Real.volume_Ioo]
        have hsub_eq : R - 2 * D - 2 * D = R - 4 * D := by ring
        rw [hsub_eq, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← ENNReal.ofReal_pow (by linarith)]
      -- Every point in `Qin ∩ (⋃ n, f n '' Ω)` lies in `U = ⋃ n ∈ F, f n '' Ω`.
      have hdiff_sub : Qin \ U ⊆ (⋃ n : ι, f n '' Ω)ᶜ := by
        intro y hy hy_all
        obtain ⟨n, hn_mem⟩ := Set.mem_iUnion.mp hy_all
        obtain ⟨x, hxΩ, rfl⟩ := hn_mem
        have hn_in_I : n ∈ I R := by
          intro y' hy'
          obtain ⟨x', hx'Ω, rfl⟩ := hy'
          have hdist_le : dist (f n x') (f n x) ≤ 2 * D := by
            rw [(f n).dist_eq x' x]
            have hx_norm : ‖x‖ ≤ D := by simpa [Metric.mem_closedBall, dist_zero_right] using hΩ_ball hxΩ
            have hx'_norm : ‖x'‖ ≤ D := by simpa [Metric.mem_closedBall, dist_zero_right] using hΩ_ball hx'Ω
            calc dist x' x = ‖x' - x‖ := dist_eq_norm x' x
              _ ≤ ‖x'‖ + ‖x‖ := norm_sub_le x' x
              _ ≤ D + D := add_le_add hx'_norm hx_norm
              _ = 2 * D := by ring
          intro i
          have hcoord_le : |(f n x') i - (f n x) i| ≤ 2 * D := by
            have h1 : |(f n x') i - (f n x) i| = ‖(f n x' - f n x) i‖ := by
              simp [Real.norm_eq_abs]
            have h2 : ‖(f n x' - f n x) i‖ ≤ ‖f n x' - f n x‖ :=
              PiLp.norm_apply_le (f n x' - f n x) i
            rw [← dist_eq_norm] at h2
            linarith
          have hyi := hy.1 i
          have habs := abs_le.mp hcoord_le
          constructor <;> linarith
        have hn_in_F : n ∈ F := (Set.Finite.mem_toFinset _).mpr hn_in_I
        exact hy.2 (Set.mem_biUnion hn_in_F ⟨x, hxΩ, rfl⟩)
      have hdiff_zero : volume (Qin \ U) = 0 := measure_mono_null hdiff_sub hcover
      have hU_meas : MeasurableSet U :=
        MeasurableSet.biUnion F.countable_toSet fun n _ =>
          ((f n).toHomeomorph.isOpenMap Ω hopen).measurableSet
      have hQin_le_U : volume Qin ≤ volume U := by
        have hsplit := measure_inter_add_sdiff (μ := volume) Qin hU_meas
        rw [hdiff_zero, add_zero] at hsplit
        calc volume Qin = volume (Qin ∩ U) := hsplit.symm
          _ ≤ volume U := measure_mono Set.inter_subset_right
      have hU_vol : volume U = (m R : ENNReal) * volume Ω := by
        have hF_disj : (F : Set ι).PairwiseDisjoint (fun n => f n '' Ω) :=
          fun a _ b _ hne => hdisj hne
        have hF_meas : ∀ n ∈ F, MeasurableSet (f n '' Ω) :=
          fun n _ => ((f n).toHomeomorph.isOpenMap Ω hopen).measurableSet
        dsimp only [U]
        rw [measure_biUnion_finset hF_disj hF_meas]
        simp_rw [fun n => volume_isometryEquiv_image (f n) hopen.measurableSet.nullMeasurableSet]
        rw [Finset.sum_const, hF_card, nsmul_eq_mul]
      rw [hQin_vol, hU_vol] at hQin_le_U
      have hfin_rhs : (m R : ENNReal) * volume Ω ≠ ⊤ :=
        ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hvol_ne_top
      have hreal := ENNReal.toReal_mono hfin_rhs hQin_le_U
      rw [ENNReal.toReal_ofReal (pow_nonneg (by linarith) d),
        ENNReal.toReal_mul, ENNReal.toReal_natCast] at hreal
      have hRpow_pos : 0 < R ^ d := pow_pos hR_pos d
      rw [le_div_iff₀ hRpow_pos]
      have hfac : (1 - 4 * D / R) ^ d * R ^ d = (R - 4 * D) ^ d := by
        rw [← mul_pow]
        congr 1
        field_simp [hR_pos.ne']
      linarith
    have hlow_tend : Tendsto (fun R : ℝ => (1 - 4 * D / R) ^ d) atTop (𝓝 1) := by
      have hdiv : Tendsto (fun R : ℝ => 4 * D / R) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have hsub : Tendsto (fun R : ℝ => 1 - 4 * D / R) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub hdiv
      simpa using hsub.pow d
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_tend tendsto_const_nhds hlower hupper

/-- **Pólya's Conjecture for Arbitrary Exact Congruent-Tiling Domains:**
Combines `exactTiling_tilesEuclideanSpace` with `polya_tiling_counting`. -/
theorem polya_exact_tiling {d : ℕ} (hd : 1 ≤ d) (S : DirichletCountingSystem d)
    {ι : Type*} (f : ι → (EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d)))
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    (hdisj : Pairwise (Function.onFun Disjoint (fun n : ι => f n '' Ω)))
    (hcover : volume ((⋃ n : ι, f n '' Ω)ᶜ) = 0)
    {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    (S.count Ω Λ : ℝ) ≤
      (2 * Real.pi) ^ (-(d : ℝ)) * omega_d d * (volume Ω).toReal * Λ ^ ((d : ℝ) / 2) :=
  polya_tiling_counting hd S
    (exactTiling_tilesEuclideanSpace hd f hopen hbdd hdisj hcover) hΛ

end ExactCongruentTilings

section LatticeAndParallelepipedTilings

/-- Lattice vector `A (z_1, ..., z_d) ∈ ℝ^d` for an invertible linear map `A ∈ GL_d(ℝ)`
and integer vector `z : Fin d → ℤ`. -/
def latticePoint {d : ℕ} (A : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (z : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  A (WithLp.toLp 2 (fun i => (z i : ℝ)))

/-- Translation by `latticePoint A z` as a Euclidean isometry equivalence. -/
noncomputable def latticeTranslate {d : ℕ} (A : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (z : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d) :=
  IsometryEquiv.addRight (latticePoint A z)

/-- **Unconditional Lattice-Tiling Density Theorem:**
Every bounded open fundamental domain `Ω ⊂ ℝ^d` of ANY full-rank lattice `Γ = A(ℤ^d)`
(`A ∈ GL_d(ℝ)`) satisfies `TilesEuclideanSpace Ω`. -/
theorem lattice_fundamental_domain_tiles {d : ℕ} (hd : 1 ≤ d)
    (A : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    (hdisj : Pairwise (Function.onFun Disjoint (fun z : Fin d → ℤ => latticeTranslate A z '' Ω)))
    (hcover : volume ((⋃ z : Fin d → ℤ, latticeTranslate A z '' Ω)ᶜ) = 0) :
    TilesEuclideanSpace Ω :=
  exactTiling_tilesEuclideanSpace hd (latticeTranslate A) hopen hbdd hdisj hcover

/-- **Pólya's Conjecture for ALL Lattice-Tiling Fundamental Domains:**
For every `d ≥ 1`, every invertible linear map `A ∈ GL_d(ℝ)`, and every bounded open
fundamental domain `Ω` of `A(ℤ^d)`, Pólya's counting inequality holds unconditionally. -/
theorem polya_lattice_tiling {d : ℕ} (hd : 1 ≤ d) (S : DirichletCountingSystem d)
    (A : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    (hdisj : Pairwise (Function.onFun Disjoint (fun z : Fin d → ℤ => latticeTranslate A z '' Ω)))
    (hcover : volume ((⋃ z : Fin d → ℤ, latticeTranslate A z '' Ω)ᶜ) = 0)
    {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    (S.count Ω Λ : ℝ) ≤
      (2 * Real.pi) ^ (-(d : ℝ)) * omega_d d * (volume Ω).toReal * Λ ^ ((d : ℝ) / 2) :=
  polya_tiling_counting hd S
    (lattice_fundamental_domain_tiles hd A hopen hbdd hdisj hcover) hΛ

/-- The open parallelepiped `A((0, 1)^d)` generated by an invertible linear map `A ∈ GL_d(ℝ)`. -/
def openParallelepiped {d : ℕ}
    (A : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  A '' openBox (fun _ : Fin d => (1 : ℝ))

lemma isOpen_openParallelepiped {d : ℕ}
    (A : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :
    IsOpen (openParallelepiped A) :=
  A.toContinuousLinearEquiv.toHomeomorph.isOpenMap _ (isOpen_openBox _)

lemma isBounded_openBox {d : ℕ} (L : Fin d → ℝ) :
    Bornology.IsBounded (openBox L) := by
  let M : ℝ := ∑ i : Fin d, max (|L i|) 1
  rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin d))]
  refine ⟨M, fun x hx => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hnorm_le : ‖x‖ ≤ ∑ i : Fin d, ‖x i‖ := by
    have hsq : ‖x‖ ^ 2 ≤ (∑ i : Fin d, ‖x i‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => norm_nonneg _
    nlinarith [norm_nonneg x, Finset.sum_nonneg (s := Finset.univ) (fun i _ => norm_nonneg (x i))]
  refine le_trans hnorm_le (Finset.sum_le_sum fun i _ => ?_)
  have hxi := hx i
  rw [Real.norm_eq_abs, abs_of_pos hxi.1]
  exact le_trans hxi.2.le (le_trans (le_abs_self (L i)) (le_max_left _ _))

lemma isBounded_openParallelepiped {d : ℕ}
    (A : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :
    Bornology.IsBounded (openParallelepiped A) := by
  obtain ⟨M, hM⟩ := (isBounded_openBox (fun _ : Fin d => (1 : ℝ))).subset_closedBall
    (0 : EuclideanSpace ℝ (Fin d))
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    A.toContinuousLinearEquiv.toContinuousLinearMap
  rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin d))]
  refine ⟨‖L‖ * max M 0, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hx_norm : ‖x‖ ≤ max M 0 :=
    le_trans (by simpa [Metric.mem_closedBall, dist_zero_right] using hM hx) (le_max_left M 0)
  calc ‖A x‖ = ‖L x‖ := rfl
    _ ≤ ‖L‖ * ‖x‖ := L.le_opNorm x
    _ ≤ ‖L‖ * max M 0 := mul_le_mul_of_nonneg_left hx_norm (norm_nonneg L)

lemma volume_openParallelepiped_toReal {d : ℕ}
    (A : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :
    (volume (openParallelepiped A)).toReal = |LinearMap.det A.toLinearMap| := by
  change (volume (A.toLinearMap '' openBox (fun _ : Fin d => (1 : ℝ)))).toReal = _
  rw [Measure.addHaar_image_linearMap volume A.toLinearMap (openBox (fun _ : Fin d => (1 : ℝ))),
    volume_openBox (fun _ => zero_le_one)]
  simp [ENNReal.toReal_ofReal (abs_nonneg _)]

private lemma volume_coord_eq_int_zero {d : ℕ} (i : Fin d) (k : ℤ) :
    volume {x : EuclideanSpace ℝ (Fin d) | x i = (k : ℝ)} = 0 := by
  have hmeas : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | x i = (k : ℝ)} :=
    (isClosed_eq (EuclideanSpace.proj i).continuous continuous_const).measurableSet
  have hpre : (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) ⁻¹'
      {x : EuclideanSpace ℝ (Fin d) | x i = (k : ℝ)} =
      Set.univ.pi (fun j => if j = i then ({(k : ℝ)} : Set ℝ) else Set.univ) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ_pi]
    constructor
    · intro hx j
      by_cases hji : j = i
      · subst hji; simpa using hx
      · simp [hji]
    · intro hx
      simpa using hx i
  rw [← (PiLp.volume_preserving_toLp (Fin d)).measure_preimage hmeas.nullMeasurableSet,
    hpre, volume_pi_pi]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  simp

/-- Every open parallelepiped `A((0, 1)^d)` (`A ∈ GL_d(ℝ)`) tiles `ℝ^d` by `A(ℤ^d)`-translates. -/
theorem openParallelepiped_tilesEuclideanSpace {d : ℕ} (hd : 1 ≤ d)
    (A : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :
    TilesEuclideanSpace (openParallelepiped A) := by
  refine lattice_fundamental_domain_tiles hd A
    (isOpen_openParallelepiped A) (isBounded_openParallelepiped A) ?_ ?_
  · intro z₁ z₂ hne
    change Disjoint _ _
    rw [Set.disjoint_left]
    intro y hy₁ hy₂
    obtain ⟨_, ⟨x₁, hx₁, rfl⟩, rfl⟩ := hy₁
    obtain ⟨_, ⟨x₂, hx₂, rfl⟩, heq⟩ := hy₂
    have hsum : A (x₂ + WithLp.toLp 2 (fun i => (z₂ i : ℝ))) =
        A (x₁ + WithLp.toLp 2 (fun i => (z₁ i : ℝ))) := by
      simpa [latticeTranslate, latticePoint, map_add] using heq
    have hxeq := A.injective hsum
    have hex : ∃ i : Fin d, z₁ i ≠ z₂ i := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    obtain ⟨i, hi⟩ := hex
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin d) => v i) hxeq
    simp only [PiLp.add_apply] at hcoord
    have h1 := hx₁ i
    have h2 := hx₂ i
    rcases lt_or_gt_of_ne hi with hlt | hgt
    · have hle : (z₁ i : ℝ) + 1 ≤ (z₂ i : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hlt
      linarith
    · have hle : (z₂ i : ℝ) + 1 ≤ (z₁ i : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
      linarith
  · -- Show `((⋃ z, latticeTranslate A z '' openParallelepiped A)ᶜ)` is contained in `A` applied
    -- to the union of integer coordinate hyperplanes, which has Lebesgue measure zero.
    let H : Set (EuclideanSpace ℝ (Fin d)) :=
      ⋃ (i : Fin d) (k : ℤ), {x : EuclideanSpace ℝ (Fin d) | x i = (k : ℝ)}
    have hH_zero : volume H = 0 :=
      measure_iUnion_null fun i => measure_iUnion_null fun k => volume_coord_eq_int_zero i k
    have hsub : (⋃ z : Fin d → ℤ, latticeTranslate A z '' openParallelepiped A)ᶜ ⊆ A '' H := by
      intro y hy
      refine ⟨A.symm y, ?_, by simp⟩
      by_contra hnotH
      simp only [H, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists] at hnotH
      let x : EuclideanSpace ℝ (Fin d) := A.symm y
      let z : Fin d → ℤ := fun i => Int.floor (x i)
      let u : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i => x i - (z i : ℝ))
      have hu_box : u ∈ openBox (fun _ : Fin d => (1 : ℝ)) := by
        intro i
        have hle : (z i : ℝ) ≤ x i := Int.floor_le (x i)
        have hlt : x i < (z i : ℝ) + 1 := Int.lt_floor_add_one (x i)
        have hne : x i ≠ (z i : ℝ) := hnotH i (z i)
        have hpos : 0 < x i - (z i : ℝ) := sub_pos.mpr (lt_of_le_of_ne hle hne.symm)
        have hlt1 : x i - (z i : ℝ) < 1 := by linarith
        exact ⟨hpos, hlt1⟩
      have hy_eq : latticeTranslate A z (A u) = y := by
        have hux : u + WithLp.toLp 2 (fun i => (z i : ℝ)) = x := by
          ext i
          simp [u]
        calc latticeTranslate A z (A u)
            = A u + A (WithLp.toLp 2 (fun i => (z i : ℝ))) := rfl
          _ = A (u + WithLp.toLp 2 (fun i => (z i : ℝ))) := (map_add A _ _).symm
          _ = A x := by rw [hux]
          _ = y := by simp [x]
      exact hy (Set.mem_iUnion.mpr ⟨z, ⟨A u, ⟨u, hu_box, rfl⟩, hy_eq⟩⟩)
    refine measure_mono_null hsub ?_
    change volume (A.toLinearMap '' H) = 0
    rw [Measure.addHaar_image_linearMap volume A.toLinearMap H, hH_zero, mul_zero]

/-- **Pólya's Conjecture for ALL `d`-Dimensional Parallelepipeds `A((0, 1)^d)` (`A ∈ GL_d(ℝ)`):**
`N(Λ; A((0, 1)^d)) ≤ (2π)^(-d) * ω_d * |det A| * Λ^(d/2)`. -/
theorem polya_parallelepiped {d : ℕ} (hd : 1 ≤ d) (S : DirichletCountingSystem d)
    (A : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    (S.count (openParallelepiped A) Λ : ℝ) ≤
      (2 * Real.pi) ^ (-(d : ℝ)) * omega_d d * |LinearMap.det A.toLinearMap| *
        Λ ^ ((d : ℝ) / 2) := by
  have h := polya_tiling_counting hd S (openParallelepiped_tilesEuclideanSpace hd A) hΛ
  rwa [volume_openParallelepiped_toReal A] at h

/-- **Explicit Rectangular Box Tiling Instance:**
Every open rectangular box `openBox L` (`∀ i, 0 < L i`) is an open parallelepiped (hence tiles
`ℝ^d` unconditionally). -/
theorem openBox_tilesEuclideanSpace {d : ℕ} (hd : 1 ≤ d) {L : Fin d → ℝ}
    (hL : ∀ i, 0 < L i) :
    TilesEuclideanSpace (openBox L) := by
  let diagA : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := fun x => WithLp.toLp 2 (fun i => L i * x i)
      invFun := fun x => WithLp.toLp 2 (fun i => (L i)⁻¹ * x i)
      left_inv := fun x => by
        ext i
        change (L i)⁻¹ * (L i * x i) = x i
        field_simp [(hL i).ne']
      right_inv := fun x => by
        ext i
        change L i * ((L i)⁻¹ * x i) = x i
        field_simp [(hL i).ne']
      map_add' := fun x y => by
        ext i
        change L i * (x i + y i) = L i * x i + L i * y i
        ring
      map_smul' := fun c x => by
        ext i
        change L i * (c * x i) = c * (L i * x i)
        ring }
  have hbox_eq : openBox L = openParallelepiped diagA := by
    ext y
    constructor
    · intro hy
      refine ⟨WithLp.toLp 2 (fun i => y i / L i), ?_, ?_⟩
      · intro i
        exact ⟨div_pos (hy i).1 (hL i), (div_lt_one (hL i)).mpr (hy i).2⟩
      · ext i
        change L i * (y i / L i) = y i
        field_simp [(hL i).ne']
    · rintro ⟨x, hx, rfl⟩ i
      change 0 < L i * x i ∧ L i * x i < L i
      exact ⟨mul_pos (hL i) (hx i).1, by nlinarith [(hx i).2, hL i]⟩
  rw [hbox_eq]
  exact openParallelepiped_tilesEuclideanSpace hd diagA

end LatticeAndParallelepipedTilings

section FiniteDisjointUnions

/-- **Closure Under Arbitrary Finite Disjoint Unions:**
If `U j` (`j ∈ s`) are pairwise-disjoint open sets of finite volume each satisfying Pólya's
counting inequality, then their union `⋃ j ∈ s, U j` also satisfies Pólya's counting inequality. -/
theorem polya_disjoint_union {d : ℕ} (S : DirichletCountingSystem d)
    {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {U : ι → Set (EuclideanSpace ℝ (Fin d))}
    (hopen : ∀ j ∈ s, IsOpen (U j))
    (hfin : ∀ j ∈ s, volume (U j) ≠ ⊤)
    (hdisj : (s : Set ι).PairwiseDisjoint U)
    {Λ : ℝ}
    (hpolya : ∀ j ∈ s, (S.count (U j) Λ : ℝ) ≤
      (2 * Real.pi) ^ (-(d : ℝ)) * omega_d d * (volume (U j)).toReal * Λ ^ ((d : ℝ) / 2)) :
    (S.count (⋃ j ∈ s, U j) Λ : ℝ) ≤
      (2 * Real.pi) ^ (-(d : ℝ)) * omega_d d * (volume (⋃ j ∈ s, U j)).toReal *
        Λ ^ ((d : ℝ) / 2) := by
  rw [S.count_biUnion_finset s hopen hdisj Λ, Nat.cast_sum]
  have hvol_union : (volume (⋃ j ∈ s, U j)).toReal = ∑ j ∈ s, (volume (U j)).toReal := by
    rw [measure_biUnion_finset hdisj (fun j hj => (hopen j hj).measurableSet),
      ENNReal.toReal_sum hfin]
  rw [hvol_union]
  calc ∑ j ∈ s, (S.count (U j) Λ : ℝ)
      ≤ ∑ j ∈ s, (2 * Real.pi) ^ (-(d : ℝ)) * omega_d d * (volume (U j)).toReal *
          Λ ^ ((d : ℝ) / 2) := Finset.sum_le_sum hpolya
    _ = (2 * Real.pi) ^ (-(d : ℝ)) * omega_d d * (∑ j ∈ s, (volume (U j)).toReal) *
          Λ ^ ((d : ℝ) / 2) := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]

/-- **Finite Disjoint Union of Congruent Copies of a Tiling Domain:**
For any tiling domain `Ω ⊂ ℝ^d` and any finite family of pairwise-disjoint congruent copies
`copies j '' Ω` (`j ∈ s`), the composite domain `⋃ j ∈ s, copies j '' Ω` satisfies Pólya's
counting inequality. -/
theorem polya_finite_congruent_union {d : ℕ} (hd : 1 ≤ d) (S : DirichletCountingSystem d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TilesEuclideanSpace Ω)
    {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (copies : ι → (EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d)))
    (hdisj : (s : Set ι).PairwiseDisjoint (fun j => copies j '' Ω))
    {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    (S.count (⋃ j ∈ s, copies j '' Ω) Λ : ℝ) ≤
      (2 * Real.pi) ^ (-(d : ℝ)) * omega_d d *
        (volume (⋃ j ∈ s, copies j '' Ω)).toReal * Λ ^ ((d : ℝ) / 2) := by
  refine polya_disjoint_union S s (U := fun j => copies j '' Ω)
    (fun j _ => (copies j).toHomeomorph.isOpenMap Ω hΩ.1)
    (fun j _ => by
      rw [volume_isometryEquiv_image (copies j) hΩ.1.measurableSet.nullMeasurableSet]
      exact hΩ.2.2.1)
    hdisj
    (fun j _ => ?_)
  rw [S.isometry_inv (copies j) hΩ.1 Λ,
    volume_isometryEquiv_image (copies j) hΩ.1.measurableSet.nullMeasurableSet]
  exact polya_tiling_counting hd S hΩ hΛ

end FiniteDisjointUnions

end PolyaEigenvalues
