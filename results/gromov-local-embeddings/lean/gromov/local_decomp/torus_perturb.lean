module

public import gromov.local_decomp.flat_germ_one
public import gromov.local_decomp.flat_germ_two
public import gromov.local_decomp.free_flat_germ
public import gromov.local_decomp.local_embed
public import gromov.local_decomp.torus_obstruct
public import gromov.rounds
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-!
Goal 2 (Gromov Item 4, p. 5) — Positive Perturbation Theorems on Flat Tori:
1. `torus_perturbation_of_regular`: any `RegularFlatTorusImmersion n q f₀` (including any
   `UniversalRegularFlatTorus n q f₀`) satisfies `TorusPerturbationProperty n q f₀`: every
   sufficiently `C^∞`-small smooth perturbation `h` of the flat metric on `Tⁿ` is induced
   smoothly by an immersion `Y : Tⁿ → ℝ^q` arbitrarily `C^∞`-close to `f₀`.
2. Unconditional `T¹ → ℝ²` (`q = s_1 + 1 = 2`): `torus_one_regular_and_perturb`.
3. Unconditional `T² → S³ ⊂ ℝ⁴` (`q = s_2 + 1 = 4`): global closed flat Hopf torus
   `hopfTorus` constructed via IVT on the phase increment `Δφ(b)` over `b ∈ [43/50, 1)`,
   inheriting global universal regularity from `FlatGermTwo.hopfMap_universal_regular`,
   proving `torus_two_hopf_regular_and_perturb`.
4. Unconditional free flat tori `T³ → ℝ¹²` (`2 s_3`, octahedral 6-circle flat torus) and
   `Tⁿ → ℝ^{2 n²}` (for ALL `n ≥ 1`), proving `torus_three_free_perturb` and
   `torus_free_flat_perturb`.
-/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold Matrix
open Filter Metric Set Topology
open Gromov Gromov.Jets Gromov.Universal Gromov.Targets Gromov.Nash Gromov.Patching
open Gromov.LocalDecomp.FlatGermTwo Gromov.LocalDecomp.FreeFlatGerm

namespace Gromov.LocalDecomp.TorusPerturb

-- ============================================================================
-- Part 1: General Flat Torus Perturbation Engine
-- ============================================================================

/-- Any `UniversalRegularFlatTorus` gives a `RegularFlatTorusImmersion`. -/
theorem regularFlatTorus_of_universal {n q : ℕ} {f₀ : Torus n → R q}
    (h : UniversalRegularFlatTorus n q f₀) : RegularFlatTorusImmersion n q f₀ := by
  obtain ⟨b, hb_coeff, hi, _, hsm, hflat, hdom⟩ := h
  obtain ⟨A, hA⟩ := Plan.of_multiplier hi
  refine ⟨hsm, hflat, Expr.budget A b, fromPlan hA, ?_⟩
  intro c x hx
  have hw1 : Expr.weight b ≤ Expr.budget A b := le_max_left _ _
  have hw2 : Expr.weight b ≤ limit n := weight_le_of_mem_coeffs hb_coeff
  change denom b (Expr.budget A b) (jet (Expr.budget A b) (localMap f₀ c) x) ≠ 0
  rw [denom_eq_of_weight hw1 hw2]
  exact hdom c x hx

/-- Interleave two strong Whitney windows into a single window refining both. -/
def mergeWindow {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    (u₁ u₂ : Window n M) : Window n M where
  order := max u₁.order u₂.order
  chart i := if i % 2 = 0 then u₁.chart (i / 2) else u₂.chart (i / 2)
  K i := if i % 2 = 0 then u₁.K (i / 2) else u₂.K (i / 2)
  compact i := by split_ifs <;> [exact u₁.compact _; exact u₂.compact _]
  inside i := by split_ifs <;> [exact u₁.inside _; exact u₂.inside _]
  localFinite := by
    intro p
    obtain ⟨V₁, hV₁, hfin₁⟩ := u₁.localFinite p
    obtain ⟨V₂, hV₂, hfin₂⟩ := u₂.localFinite p
    refine ⟨V₁ ∩ V₂, Filter.inter_mem hV₁ hV₂, ?_⟩
    have hsub : {i : ℕ | ((if i % 2 = 0 then u₁.K (i / 2) else u₂.K (i / 2)) ∩ (V₁ ∩ V₂)).Nonempty} ⊆
        ((fun j => 2 * j) '' {j : ℕ | (u₁.K j ∩ V₁).Nonempty}) ∪
        ((fun j => 2 * j + 1) '' {j : ℕ | (u₂.K j ∩ V₂).Nonempty}) := by
      intro i hi
      by_cases he : i % 2 = 0
      · left
        refine ⟨i / 2, ?_, by dsimp only; omega⟩
        simp only [Set.mem_ofPred_eq, he, ↓reduceIte] at hi
        obtain ⟨q, hqK, hqV₁, _⟩ := hi
        exact ⟨q, hqK, hqV₁⟩
      · right
        refine ⟨i / 2, ?_, by dsimp only; omega⟩
        simp only [Set.mem_ofPred_eq, he, ↓reduceIte] at hi
        obtain ⟨q, hqK, _, hqV₂⟩ := hi
        exact ⟨q, hqK, hqV₂⟩
    exact ((hfin₁.image _).union (hfin₂.image _)).subset hsub
  eps i := if i % 2 = 0 then u₁.eps (i / 2) else u₂.eps (i / 2)
  pos i := by split_ifs <;> [exact u₁.pos _; exact u₂.pos _]

lemma norm_jet_sub_le_of_le {n a b : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hab : a ≤ b) (f g : R n → F) (x : R n) :
    ‖jet a f x - jet a g x‖ ≤ ‖jet b f x - jet b g x‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_
  have hj : (j.val : ℕ) < b + 1 := Nat.lt_succ_of_le (Nat.le_trans (Nat.lt_succ_iff.mp j.isLt) hab)
  have heq : (jet a f x - jet a g x) j = (jet b f x - jet b g x) ⟨j.val, hj⟩ := rfl
  rw [heq]
  exact norm_le_pi_norm (jet b f x - jet b g x) ⟨j.val, hj⟩

lemma close_mergeWindow_left {n : ℕ} {M F : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {u₁ u₂ : Window n M}
    {f g : Chart n M → R n → F} (h : Close (mergeWindow u₁ u₂) f g) :
    Close u₁ f g := by
  intro i p hp
  have h2 := h (2 * i) p (by simpa [mergeWindow] using hp)
  have hmod : (2 * i) % 2 = 0 := by omega
  have hdiv : (2 * i) / 2 = i := by omega
  simp only [mergeWindow, hmod, ↓reduceIte, hdiv] at h2
  exact (norm_jet_sub_le_of_le (le_max_left u₁.order u₂.order) _ _ _).trans_lt h2

lemma close_mergeWindow_right {n : ℕ} {M F : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {u₁ u₂ : Window n M}
    {f g : Chart n M → R n → F} (h : Close (mergeWindow u₁ u₂) f g) :
    Close u₂ f g := by
  intro i p hp
  have hmod : (2 * i + 1) % 2 ≠ 0 := by omega
  have hdiv : (2 * i + 1) / 2 = i := by omega
  have h2 := h (2 * i + 1) p (by simpa [mergeWindow, hmod, hdiv] using hp)
  simp only [mergeWindow, hmod, ↓reduceIte, hdiv] at h2
  exact (norm_jet_sub_le_of_le (le_max_right u₁.order u₂.order) _ _ _).trans_lt h2

/-- Helper: `flatTorusMetric n` equals `Torus.flatMetric n` in every angular chart. -/
lemma flatTorusMetric_eq_flatMetric {n : ℕ} (c : Chart n (Torus n)) (x : R n) :
    Torus.flatTorusMetric n c x = Torus.flatMetric n := by
  obtain ⟨a, ha⟩ := c.property
  have hloc : localMap (Torus.clifford n) c = TorusObstruct.cliffordCoord n := by
    funext y
    simp only [localMap, Function.comp_apply]
    have hsymm : c.val.symm y = Torus.expMap n y := by rw [← ha]; rfl
    rw [hsymm, TorusObstruct.clifford_expMap_eq]
  funext i j
  change ∑ r : Fin (2 * n), partialMap (Torus.clifford n) c x i r *
    partialMap (Torus.clifford n) c x j r = Torus.flatMetric n i j
  simp only [partialMap, hloc]
  simp_rw [TorusObstruct.cliffordCoord_fderiv]
  by_cases hij : i = j
  · subst hij
    have hsplit : (∑ r : Fin (2 * n),
        (if i.val = r.val / 2 then if r.val % 2 = 0 then -Real.sin (x i) else Real.cos (x i) else 0) *
        (if i.val = r.val / 2 then if r.val % 2 = 0 then -Real.sin (x i) else Real.cos (x i) else 0)) =
        (-Real.sin (x i)) * (-Real.sin (x i)) + Real.cos (x i) * Real.cos (x i) := by
      let r₀ : Fin (2 * n) := ⟨2 * i.val, by omega⟩
      let r₁ : Fin (2 * n) := ⟨2 * i.val + 1, by omega⟩
      have hr01 : r₀ ≠ r₁ := by intro h; have := congrArg Fin.val h; simp [r₀, r₁] at this
      have hsub : ({r₀, r₁} : Finset (Fin (2 * n))) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_pair hr01]
        have hd0 : r₀.val / 2 = i.val := by simp [r₀]
        have hm0 : r₀.val % 2 = 0 := by simp [r₀]
        have hd1 : r₁.val / 2 = i.val := by simp [r₁]; omega
        have hm1 : r₁.val % 2 ≠ 0 := by simp [r₁]
        simp [hd0, hm0, hd1, hm1]
      · intro r _ hrnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hrnot
        have hne : i.val ≠ r.val / 2 := by
          intro h
          have hcase : r.val = 2 * i.val ∨ r.val = 2 * i.val + 1 := by omega
          rcases hcase with h0 | h1
          · exact hrnot.1 (Fin.ext h0)
          · exact hrnot.2 (Fin.ext h1)
        simp [hne]
    rw [hsplit]
    simp only [Torus.flatMetric, ↓reduceIte]
    nlinarith [Real.sin_sq_add_cos_sq (x i)]
  · simp only [Torus.flatMetric, hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun r _ => ?_
    by_cases h1 : i.val = r.val / 2
    · have h2 : j.val ≠ r.val / 2 := fun hj => hij (Fin.ext (h1.trans hj.symm))
      simp [h1, h2]
    · simp [h1]

/-- If `h` is a smooth symmetric 2-tensor on `Torus n` that is `C⁰`-close to `flatTorusMetric n`
within `1 / (2 * n + 1)` on a cover `D`, then `h c x` is strictly positive definite in every
angular chart `c` and at every point `x ∈ c.val.target`. -/
lemma posDef_of_close_flatTorus {n : ℕ} (D : Cover n (Torus n)) {h : Tensors n (Torus n)}
    (hh : SmoothTensor h)
    (hclose : Close (D.window 0 (fun _ => 1 / (2 * (n : ℝ) + 1)) (fun _ => by positivity))
      (Torus.flatTorusMetric n) h)
    (c : Chart n (Torus n)) {x : R n} (hx : x ∈ c.val.target)
    {v : R n} (hv : v ≠ 0) :
    0 < ∑ i : Fin n, ∑ j : Fin n, v i * v j * h c x i j := by
  let p : Torus n := c.val.symm x
  obtain ⟨k, hk⟩ := D.covers p
  have hpk : p ∈ D.K k := interior_subset hk
  have hck := hclose k p hpk
  -- `h c x = h (D.chart k) ((D.chart k).val p)` because all transitions on `Torus n` are translations!
  have heq_chart : h c x = h (D.chart k) ((D.chart k).val p) := by
    have hpd : c.val.symm x ∈ (D.chart k).val.source := D.small_inside k hpk
    have hJ (a b : Fin n) : J c (D.chart k) x a b = if b = a then 1 else 0 := by
      obtain ⟨ac, hac⟩ := c.property
      obtain ⟨ad, had⟩ := (D.chart k).property
      have hsrc : x ∈ (c.val.symm.trans (D.chart k).val).source := ⟨hx, hpd⟩
      have htr : (c.val.symm.trans (D.chart k).val) =ᶠ[𝓝 x]
          fun y => y + ((D.chart k).val (Torus.expMap n x) - x) := by
        rw [← hac, ← had] at hsrc ⊢
        exact Torus.angularChart_transition_local ac ad x hsrc
      unfold J
      have hfd : fderiv ℝ ((D.chart k).val ∘ c.val.symm) x = ContinuousLinearMap.id ℝ (R n) := by
        change fderiv ℝ (c.val.symm.trans (D.chart k).val) x = _
        rw [htr.fderiv_eq]
        exact ((hasFDerivAt_id x).add (hasFDerivAt_const _ x)).fderiv.trans (by simp)
      rw [hfd]
      simp [basisVector, Pi.single_apply]
    funext i j
    rw [hh.2.2 c (D.chart k) x hx hpd i j]
    simp_rw [hJ]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp [p]
      · intro b _ hbj; simp [hbj]
      · intro hj; exact (hj (Finset.mem_univ _)).elim
    · intro a _ hai; exact Finset.sum_eq_zero fun b _ => by simp [hai]
    · intro hi; exact (hi (Finset.mem_univ _)).elim
  rw [heq_chart]
  -- Extract entrywise bound `|δ_{ij} - h (D.chart k) y i j| < 1 / (2 * n + 1)`.
  set y : R n := (D.chart k).val p
  have hentry (i j : Fin n) :
      |Torus.flatMetric n i j - h (D.chart k) y i j| < 1 / (2 * (n : ℝ) + 1) := by
    have h0 : ‖(jet 0 (Torus.flatTorusMetric n (D.chart k)) y -
        jet 0 (h (D.chart k)) y) ⟨0, Nat.zero_lt_one⟩‖ < 1 / (2 * (n : ℝ) + 1) := by
      have hle := norm_le_pi_norm (jet 0 (Torus.flatTorusMetric n (D.chart k)) y -
        jet 0 (h (D.chart k)) y) ⟨0, Nat.zero_lt_one⟩
      exact hle.trans_lt hck
    have hmat : ‖Torus.flatMetric n - h (D.chart k) y‖ < 1 / (2 * (n : ℝ) + 1) := by
      have hnorm0 : ‖(jet 0 (Torus.flatTorusMetric n (D.chart k)) y -
          jet 0 (h (D.chart k)) y) ⟨0, Nat.zero_lt_one⟩‖ =
          ‖Torus.flatTorusMetric n (D.chart k) y - h (D.chart k) y‖ := by
        have heval : ((jet 0 (Torus.flatTorusMetric n (D.chart k)) y -
            jet 0 (h (D.chart k)) y) ⟨0, Nat.zero_lt_one⟩) ![] =
            Torus.flatTorusMetric n (D.chart k) y - h (D.chart k) y := by
          simp [jet]
        apply le_antisymm
        · rw [ContinuousMultilinearMap.opNorm_le_iff (norm_nonneg _)]
          intro m
          have hm : m = ![] := Subsingleton.elim m ![]
          rw [hm, heval]
          simp
        · calc
            ‖Torus.flatTorusMetric n (D.chart k) y - h (D.chart k) y‖
              = ‖((jet 0 (Torus.flatTorusMetric n (D.chart k)) y -
                  jet 0 (h (D.chart k)) y) ⟨0, Nat.zero_lt_one⟩) ![]‖ := by rw [heval]
            _ ≤ ‖(jet 0 (Torus.flatTorusMetric n (D.chart k)) y -
                  jet 0 (h (D.chart k)) y) ⟨0, Nat.zero_lt_one⟩‖ * ∏ a : Fin 0, ‖(![] : Fin 0 → R n) a‖ :=
                  ContinuousMultilinearMap.le_opNorm _ ![]
            _ = ‖(jet 0 (Torus.flatTorusMetric n (D.chart k)) y -
                  jet 0 (h (D.chart k)) y) ⟨0, Nat.zero_lt_one⟩‖ := by simp
      rw [hnorm0, flatTorusMetric_eq_flatMetric] at h0
      exact h0
    have hle1 : ‖(Torus.flatMetric n - h (D.chart k) y) i‖ ≤ ‖Torus.flatMetric n - h (D.chart k) y‖ :=
      norm_le_pi_norm _ i
    have hle2 : ‖(Torus.flatMetric n - h (D.chart k) y) i j‖ ≤ ‖(Torus.flatMetric n - h (D.chart k) y) i‖ :=
      norm_le_pi_norm _ j
    simpa [Real.norm_eq_abs] using (hle2.trans hle1).trans_lt hmat
  -- Show quadratic form > 0 using Cauchy-Schwarz `(∑ |v i|)^2 ≤ n * ∑ (v i)^2`.
  have hv_sq_pos : 0 < ∑ i : Fin n, (v i) ^ 2 := by
    have hex : ∃ i, v i ≠ 0 := by
      by_contra h0; push Not at h0; exact hv (funext h0)
    obtain ⟨i₀, hi₀⟩ := hex
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hi₀)
      (Finset.single_le_sum (fun i _ => sq_nonneg (v i)) (Finset.mem_univ i₀))
  have hcs : (∑ i : Fin n, |v i|) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, (v i) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) (fun _ => (1 : ℝ)) (fun i => |v i|)
    simpa [Finset.card_univ, Fintype.card_fin, sq_abs] using h
  have hdiff_le : |∑ i : Fin n, ∑ j : Fin n, v i * v j * (Torus.flatMetric n i j - h (D.chart k) y i j)| ≤
      (1 / (2 * (n : ℝ) + 1)) * (∑ i : Fin n, |v i|) ^ 2 := by
    calc
      |∑ i, ∑ j, v i * v j * (Torus.flatMetric n i j - h (D.chart k) y i j)|
        ≤ ∑ i, |∑ j, v i * v j * (Torus.flatMetric n i j - h (D.chart k) y i j)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ∑ j, |v i * v j * (Torus.flatMetric n i j - h (D.chart k) y i j)| :=
            Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ∑ j, |v i| * |v j| * (1 / (2 * (n : ℝ) + 1)) := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul, abs_mul]
            exact mul_le_mul_of_nonneg_left (le_of_lt (hentry i j)) (by positivity)
      _ = (1 / (2 * (n : ℝ) + 1)) * (∑ i : Fin n, |v i|) ^ 2 := by
            rw [sq, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by ring
  have hflat_quad : ∑ i : Fin n, ∑ j : Fin n, v i * v j * Torus.flatMetric n i j =
      ∑ i : Fin n, (v i) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp [Torus.flatMetric, sq]
    · intro j _ hji; simp [Torus.flatMetric, Ne.symm hji]
    · intro hi; exact (hi (Finset.mem_univ _)).elim
  have hsub_eq : (∑ i, ∑ j, v i * v j * Torus.flatMetric n i j) -
      (∑ i, ∑ j, v i * v j * h (D.chart k) y i j) =
      ∑ i, ∑ j, v i * v j * (Torus.flatMetric n i j - h (D.chart k) y i j) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hle_abs := le_abs_self (∑ i, ∑ j, v i * v j * (Torus.flatMetric n i j - h (D.chart k) y i j))
  rw [← hsub_eq, hflat_quad] at hle_abs
  have h1 : (1 / (2 * (n : ℝ) + 1)) * (∑ i : Fin n, |v i|) ^ 2 ≤
      ((n : ℝ) / (2 * (n : ℝ) + 1)) * ∑ i : Fin n, (v i) ^ 2 := by
    calc
      (1 / (2 * (n : ℝ) + 1)) * (∑ i : Fin n, |v i|) ^ 2
        ≤ (1 / (2 * (n : ℝ) + 1)) * ((n : ℝ) * ∑ i : Fin n, (v i) ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = ((n : ℝ) / (2 * (n : ℝ) + 1)) * ∑ i : Fin n, (v i) ^ 2 := by ring
  have hlt_one : (n : ℝ) / (2 * (n : ℝ) + 1) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  have hsub_lt : (∑ i : Fin n, (v i) ^ 2) - (∑ i, ∑ j, v i * v j * h (D.chart k) y i j) <
      ∑ i : Fin n, (v i) ^ 2 := by
    calc
      (∑ i : Fin n, (v i) ^ 2) - (∑ i, ∑ j, v i * v j * h (D.chart k) y i j)
        ≤ |∑ i, ∑ j, v i * v j * (Torus.flatMetric n i j - h (D.chart k) y i j)| := by
            rw [← hsub_eq, hflat_quad]; exact hle_abs
      _ ≤ (1 / (2 * (n : ℝ) + 1)) * (∑ i : Fin n, |v i|) ^ 2 := hdiff_le
      _ ≤ ((n : ℝ) / (2 * (n : ℝ) + 1)) * ∑ i : Fin n, (v i) ^ 2 := h1
      _ < 1 * ∑ i : Fin n, (v i) ^ 2 := mul_lt_mul_of_pos_right hlt_one hv_sq_pos
      _ = ∑ i : Fin n, (v i) ^ 2 := one_mul _
  linarith

/-- Main conditional perturbation theorem for Goal 2:
every regular flat torus immersion `f₀ : Tⁿ → ℝ^q` admits smooth local realizations
of all sufficiently small smooth perturbations of the flat metric on `Tⁿ`. -/
theorem torus_perturbation_of_regular {n q : ℕ} {f₀ : Torus n → R q}
    (hreg : RegularFlatTorusImmersion n q f₀) :
    TorusPerturbationProperty n q f₀ := by
  obtain ⟨hf₀_sm, hf₀_flat, k, S, hdom⟩ := hreg
  obtain ⟨C⟩ := Cover.exists_cover n (Torus n)
  obtain ⟨D, H⟩ := refine_cover C
  obtain ⟨ρ, hρ⟩ := D.split
  have P : Prepared D S f₀ := by
    refine ⟨hf₀_sm, ?_⟩
    rintro i x ⟨p, hp, rfl⟩
    exact hdom (D.chart i) _ ((D.chart i).val.map_source (D.inside i hp))
  intro v
  obtain ⟨u, hu⟩ := nonlinear H hρ P v v
  let wPos : Window n (Torus n) :=
    D.window 0 (fun _ => 1 / (2 * (n : ℝ) + 1)) (fun _ => by positivity)
  refine ⟨mergeWindow u wPos, fun h hh hclose => ?_⟩
  have hclose_u : Close u (metric f₀) h := by
    intro i p hp
    have hu_i := close_mergeWindow_left hclose i p hp
    have hpt := (u.chart i).val.map_source (u.inside i hp)
    have heq_jet : jet u.order (metric f₀ (u.chart i)) ((u.chart i).val p) =
        jet u.order (Torus.flatTorusMetric n (u.chart i)) ((u.chart i).val p) := by
      have hev : metric f₀ (u.chart i) =ᶠ[𝓝 ((u.chart i).val p)] Torus.flatTorusMetric n (u.chart i) := by
        filter_upwards [(u.chart i).val.open_target.mem_nhds hpt] with y hy
        exact hf₀_flat (u.chart i) hy
      funext j
      exact (hev.iteratedFDeriv ℝ j.val).self_of_nhds
    rw [heq_jet]
    exact hu_i
  obtain ⟨Y, hY_sm, hYv, _, hY_met⟩ := hu h hh hclose_u
  have hY_imm : Immersion n Y := by
    refine ⟨hY_sm, fun c x hx => ?_⟩
    rw [injective_iff_map_eq_zero]
    intro w hw
    by_contra hw_ne
    have hpos := posDef_of_close_flatTorus D hh (close_mergeWindow_right hclose) c hx hw_ne
    have hsum : ∑ i : Fin n, ∑ j : Fin n, w i * w j * metric Y c x i j =
        ∑ r : Fin q, (fderiv ℝ (localMap Y c) x w r) ^ 2 := by
      trans ∑ r : Fin q, (∑ i : Fin n, w i * partialMap Y c x i r) *
          (∑ j : Fin n, w j * partialMap Y c x j r)
      · trans ∑ i, ∑ j, ∑ r,
            (w i * partialMap Y c x i r) * (w j * partialMap Y c x j r)
        · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          change w i * w j * (∑ r : Fin q, partialMap Y c x i r * partialMap Y c x j r) = _
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun r _ => by ring
        · trans ∑ r, ∑ i, ∑ j,
              (w i * partialMap Y c x i r) * (w j * partialMap Y c x j r)
          · calc
              ∑ i, ∑ j, ∑ r, (w i * partialMap Y c x i r) * (w j * partialMap Y c x j r)
                = ∑ i, ∑ r, ∑ j, (w i * partialMap Y c x i r) * (w j * partialMap Y c x j r) :=
                    Finset.sum_congr rfl fun i _ => Finset.sum_comm
              _ = ∑ r, ∑ i, ∑ j, (w i * partialMap Y c x i r) * (w j * partialMap Y c x j r) :=
                    Finset.sum_comm
          · refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.mul_sum]
      · refine Finset.sum_congr rfl fun r _ => ?_
        rw [LocalEmbed.clm_apply_coord_sum (fderiv ℝ (localMap Y c) x) w r, sq]
        rfl
    rw [hY_met c hx, hw] at hsum
    simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero] at hsum
    linarith
  exact ⟨Y, hY_imm, hYv, hY_met⟩

-- ============================================================================
-- Part 2: Unconditional 1-Torus `T¹ → ℝ²` (`q = s_1 + 1 = 2`)
-- ============================================================================

theorem torus_one_regular_and_perturb :
    UniversalRegularFlatTorus 1 2 (Torus.clifford 1) ∧
    RegularFlatTorusImmersion 1 2 (Torus.clifford 1) ∧
    TorusPerturbationProperty 1 2 (Torus.clifford 1) := by
  have hloc (c : Chart 1 (Torus 1)) : localMap (Torus.clifford 1) c = circleMap := by
    obtain ⟨a, ha⟩ := c.property
    funext x r
    have hsymm : c.val.symm x = Torus.expMap 1 x := by rw [← ha]; rfl
    simp only [localMap, Function.comp_apply, hsymm, Torus.clifford, Torus.expMap,
      Circle.coe_exp, Complex.exp_mul_I, circleMap]
    fin_cases r <;> simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hsm : SmoothMap 1 (Torus.clifford 1) := fun c => by
    rw [hloc c]; exact circleMap_smooth.contDiffOn
  have hflat : same (metric (Torus.clifford 1)) (Torus.flatTorusMetric 1) := fun _ _ _ => rfl
  obtain ⟨b, hb_c, hb_i, hb_p, hne⟩ := circleMap_universal_regular
  have huniv : UniversalRegularFlatTorus 1 2 (Torus.clifford 1) :=
    ⟨b, hb_c, hb_i, hb_p, hsm, hflat, fun c x _ => by rw [hloc c]; exact hne x⟩
  have hreg := regularFlatTorus_of_universal huniv
  exact ⟨huniv, hreg, torus_perturbation_of_regular hreg⟩

-- ============================================================================
-- Part 3: Unconditional Closed Flat Hopf 2-Torus `T² → S³ ⊂ ℝ⁴` (`q = s_2 + 1 = 4`)
-- ============================================================================

/-- Total phase increment `Δφ(b) = ∫_0^{2π} hopfPhiDeriv b s ds`. -/
def hopfDeltaPhi (b : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..(2 * Real.pi), hopfPhiDeriv b s

lemma hopfPhiDeriv_continuousOn {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : a₂ < 1) :
    ContinuousOn (fun p : ℝ × ℝ => hopfPhiDeriv p.1 p.2)
      (Icc a₁ a₂ ×ˢ Icc (0 : ℝ) (2 * Real.pi)) := by
  have hQ : ContinuousOn (fun p : ℝ × ℝ => hopfQ p.1 p.2)
      (Icc a₁ a₂ ×ˢ Icc (0 : ℝ) (2 * Real.pi)) := by
    unfold hopfQ
    exact (((continuous_const.sub (continuous_fst.pow 2)).sub
      ((continuous_const.mul (continuous_fst.pow 2)).mul
        ((Real.continuous_sin.comp continuous_snd).pow 2)))).continuousOn
  have hD : ContinuousOn (fun p : ℝ × ℝ => hopfD p.1 p.2)
      (Icc a₁ a₂ ×ˢ Icc (0 : ℝ) (2 * Real.pi)) := by
    unfold hopfD
    exact (continuous_const.sub
      ((continuous_fst.pow 2).mul ((Real.continuous_sin.comp continuous_snd).pow 2))).continuousOn
  unfold hopfPhiDeriv
  refine (Real.continuous_sqrt.comp_continuousOn hQ).div hD ?_
  rintro ⟨b, s⟩ ⟨⟨hb1, hb2⟩, _⟩
  exact ne_of_gt (hopfD_pos (lt_of_lt_of_le ha₁ hb1) (lt_of_le_of_lt hb2 ha₂) s)

lemma hopfDeltaPhi_continuousOn {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : a₂ < 1) :
    ContinuousOn hopfDeltaPhi (Icc a₁ a₂) := by
  have hcomp : IsCompact (Icc a₁ a₂ ×ˢ Icc (0 : ℝ) (2 * Real.pi)) :=
    isCompact_Icc.prod isCompact_Icc
  have huc := hcomp.uniformContinuousOn_of_continuous (hopfPhiDeriv_continuousOn ha₁ ha₂)
  rw [Metric.continuousOn_iff]
  intro b hb ε hε
  obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuousOn_iff.mp huc
    (ε / (2 * Real.pi + 1)) (div_pos hε (by positivity))
  refine ⟨δ, hδ, fun b' hb' hdist => ?_⟩
  have hcb : ContinuousOn (hopfPhiDeriv b) (uIcc (0 : ℝ) (2 * Real.pi)) := by
    rw [uIcc_of_le Real.two_pi_pos.le]
    exact (contDiff_hopfPhiDeriv (lt_of_lt_of_le ha₁ hb.1) (lt_of_le_of_lt hb.2 ha₂)).continuous.continuousOn
  have hcb' : ContinuousOn (hopfPhiDeriv b') (uIcc (0 : ℝ) (2 * Real.pi)) := by
    rw [uIcc_of_le Real.two_pi_pos.le]
    exact (contDiff_hopfPhiDeriv (lt_of_lt_of_le ha₁ hb'.1) (lt_of_le_of_lt hb'.2 ha₂)).continuous.continuousOn
  rw [Real.dist_eq]
  unfold hopfDeltaPhi
  rw [← intervalIntegral.integral_sub (hcb'.intervalIntegrable) (hcb.intervalIntegrable)]
  have hbd : ∀ s ∈ uIoc (0 : ℝ) (2 * Real.pi),
      ‖hopfPhiDeriv b' s - hopfPhiDeriv b s‖ ≤ ε / (2 * Real.pi + 1) := by
    intro s hs
    have hs_mem : s ∈ Icc (0 : ℝ) (2 * Real.pi) := by
      rw [uIoc_of_le Real.two_pi_pos.le] at hs; exact ⟨le_of_lt hs.1, hs.2⟩
    have hpd : dist (b', s) (b, s) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hdist
    exact le_of_lt (by simpa [Real.dist_eq] using hδ_unif (b', s) ⟨hb', hs_mem⟩ (b, s) ⟨hb, hs_mem⟩ hpd)
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos Real.two_pi_pos] at hint
  calc
    |∫ s in (0 : ℝ)..(2 * Real.pi), (hopfPhiDeriv b' s - hopfPhiDeriv b s)|
      ≤ (ε / (2 * Real.pi + 1)) * (2 * Real.pi) := hint
    _ < (ε / (2 * Real.pi + 1)) * (2 * Real.pi + 1) :=
        mul_lt_mul_of_pos_left (by linarith) (div_pos hε (by positivity))
    _ = ε := div_mul_cancel₀ ε (by positivity)

lemma hopfDeltaPhi_lo : hopfDeltaPhi ((43 : ℝ) / 50) < 8 * Real.pi := by
  set b : ℝ := 43 / 50
  have hb0 : 0 < b := by norm_num [b]
  have hb1 : b < 1 := by norm_num [b]
  have hconst_lt : 2 / Real.sqrt (1 - b ^ 2) < 4 := by
    have h1 : (1 : ℝ) / 4 < 1 - b ^ 2 := by norm_num [b]
    have h1_pos : (0 : ℝ) < 1 - b ^ 2 := by norm_num [b]
    have h2 : (1 : ℝ) / 2 < Real.sqrt (1 - b ^ 2) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num [b])
    rw [div_lt_iff₀ (Real.sqrt_pos.mpr h1_pos), show (2 : ℝ) = 4 * (1 / 2) by norm_num]
    exact mul_lt_mul_of_pos_left h2 (by norm_num)
  have hle_pt (s : ℝ) : hopfPhiDeriv b s ≤ 2 / Real.sqrt (1 - b ^ 2) := by
    unfold hopfPhiDeriv
    have hD : 0 < hopfD b s := hopfD_pos hb0 hb1 s
    have h1b : 1 - b ^ 2 ≤ hopfD b s := by
      unfold hopfD; nlinarith [Real.sin_sq_le_one s, sq_nonneg b]
    have hQle : hopfQ b s ≤ 4 * hopfD b s := by
      unfold hopfQ hopfD; nlinarith [Real.sin_sq_le_one s, sq_nonneg b]
    have hsqQ : Real.sqrt (hopfQ b s) ≤ 2 * Real.sqrt (hopfD b s) := by
      calc
        Real.sqrt (hopfQ b s) ≤ Real.sqrt (4 * hopfD b s) := Real.sqrt_le_sqrt hQle
        _ = Real.sqrt 4 * Real.sqrt (hopfD b s) := Real.sqrt_mul (by norm_num) _
        _ = 2 * Real.sqrt (hopfD b s) := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hdiv1 : Real.sqrt (hopfQ b s) / hopfD b s ≤ 2 / Real.sqrt (hopfD b s) := by
      rw [div_le_div_iff₀ hD (Real.sqrt_pos.mpr hD)]
      calc
        Real.sqrt (hopfQ b s) * Real.sqrt (hopfD b s)
          ≤ (2 * Real.sqrt (hopfD b s)) * Real.sqrt (hopfD b s) :=
              mul_le_mul_of_nonneg_right hsqQ (Real.sqrt_nonneg _)
        _ = 2 * (Real.sqrt (hopfD b s) * Real.sqrt (hopfD b s)) := by ring
        _ = 2 * hopfD b s := by rw [Real.mul_self_sqrt (le_of_lt hD)]
    have hdiv2 : 2 / Real.sqrt (hopfD b s) ≤ 2 / Real.sqrt (1 - b ^ 2) :=
      div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr (by norm_num [b]))
        (Real.sqrt_le_sqrt h1b)
    exact hdiv1.trans hdiv2
  have hcb : IntervalIntegrable (hopfPhiDeriv b) MeasureTheory.volume 0 (2 * Real.pi) :=
    (contDiff_hopfPhiDeriv hb0 hb1).continuous.intervalIntegrable _ _
  have hint_le : hopfDeltaPhi b ≤ ∫ _ in (0 : ℝ)..(2 * Real.pi), (2 / Real.sqrt (1 - b ^ 2)) :=
    intervalIntegral.integral_mono_on Real.two_pi_pos.le hcb intervalIntegrable_const fun s _ => hle_pt s
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hint_le
  have hlt : 2 * Real.pi * (2 / Real.sqrt (1 - b ^ 2)) < 2 * Real.pi * 4 :=
    mul_lt_mul_of_pos_left hconst_lt Real.two_pi_pos
  linarith

lemma hopfDeltaPhi_hi :
    ∃ b₁ : ℝ, (43 : ℝ) / 50 < b₁ ∧ b₁ < 1 ∧ 8 * Real.pi < hopfDeltaPhi b₁ := by
  let ε₀ : ℝ := Real.exp (-33)
  have hε0_pos : 0 < ε₀ := Real.exp_pos _
  have hε0_lt_half : ε₀ < 1 / 10 := by
    have h1 : Real.exp 33 > 10 := by
      have := Real.add_one_le_exp (33 : ℝ); linarith
    have h2 : ε₀ = (Real.exp 33)⁻¹ := Real.exp_neg 33
    rw [h2, inv_lt_iff_one_lt_mul₀ (Real.exp_pos 33)]
    linarith
  let b₁ : ℝ := Real.sqrt (1 - ε₀ ^ 2)
  have hb1_sq : b₁ ^ 2 = 1 - ε₀ ^ 2 := Real.sq_sqrt (by nlinarith)
  have hb1_gt : (43 : ℝ) / 50 < b₁ := by
    have h1 : ((43 : ℝ) / 50) ^ 2 < 1 - ε₀ ^ 2 := by nlinarith
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 43 / 50)]
    exact Real.sqrt_lt_sqrt (by norm_num) h1
  have hb1_pos : 0 < b₁ := by linarith
  have hb1_lt1 : b₁ < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith [sq_pos_of_pos hε0_pos])
  refine ⟨b₁, hb1_gt, hb1_lt1, ?_⟩
  let a : ℝ := Real.pi / 2 + ε₀
  let c : ℝ := Real.pi / 2 + 1
  have ha0 : 0 ≤ a := by positivity
  have hac : a ≤ c := by unfold a c; linarith
  have hc2pi : c ≤ 2 * Real.pi := by unfold c; linarith [Real.pi_gt_three]
  have hf_cont : Continuous (hopfPhiDeriv b₁) := (contDiff_hopfPhiDeriv hb1_pos hb1_lt1).continuous
  have hf_nn (s : ℝ) : 0 ≤ hopfPhiDeriv b₁ s :=
    div_nonneg (Real.sqrt_nonneg _) (le_of_lt (hopfD_pos hb1_pos hb1_lt1 s))
  -- Split `[0, 2π]` into `[0, a]`, `[a, c]`, `[c, 2π]` and drop the nonnegative outer parts.
  have hsplit : hopfDeltaPhi b₁ =
      (∫ s in (0 : ℝ)..a, hopfPhiDeriv b₁ s) +
      (∫ s in a..c, hopfPhiDeriv b₁ s) +
      (∫ s in c..(2 * Real.pi), hopfPhiDeriv b₁ s) := by
    unfold hopfDeltaPhi
    rw [intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable 0 a) (hf_cont.intervalIntegrable a c),
      intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable 0 c) (hf_cont.intervalIntegrable c (2 * Real.pi))]
  have h0a : 0 ≤ ∫ s in (0 : ℝ)..a, hopfPhiDeriv b₁ s :=
    intervalIntegral.integral_nonneg ha0 fun s _ => hf_nn s
  have hc2 : 0 ≤ ∫ s in c..(2 * Real.pi), hopfPhiDeriv b₁ s :=
    intervalIntegral.integral_nonneg hc2pi fun s _ => hf_nn s
  -- Lower bound `hopfPhiDeriv b₁ s ≥ (s - π/2)⁻¹` on `[a, c]`.
  have hlower (s : ℝ) (hs : s ∈ Icc a c) : (s - Real.pi / 2)⁻¹ ≤ hopfPhiDeriv b₁ s := by
    set u : ℝ := s - Real.pi / 2
    have hu_ge : ε₀ ≤ u := by dsimp only [u, a] at *; linarith [hs.1]
    have hu_pos : 0 < u := lt_of_lt_of_le hε0_pos hu_ge
    have hcos_le : |Real.cos s| ≤ u := by
      have h1 : Real.cos s = -Real.sin u := by
        have hs' : s = u + Real.pi / 2 := by dsimp only [u]; ring
        rw [hs', Real.cos_add_pi_div_two]
      rw [h1, abs_neg]
      have hlip := Convex.norm_image_sub_le_of_norm_deriv_le (f := Real.sin) (s := Set.univ)
        (fun t _ => Real.differentiableAt_sin)
        (fun t _ => by rw [Real.deriv_sin, Real.norm_eq_abs]; exact Real.abs_cos_le_one t)
        convex_univ (Set.mem_univ 0) (Set.mem_univ u)
      rw [Real.sin_zero, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
        abs_of_pos hu_pos] at hlip
      exact hlip
    have hD_le : hopfD b₁ s ≤ 2 * u ^ 2 := by
      have hD_eq : hopfD b₁ s = ε₀ ^ 2 + b₁ ^ 2 * Real.cos s ^ 2 := by
        unfold hopfD
        have := Real.sin_sq_add_cos_sq s
        nlinarith [hb1_sq]
      rw [hD_eq]
      have hcs2 : Real.cos s ^ 2 ≤ u ^ 2 := by
        rw [← sq_abs (Real.cos s)]
        exact pow_le_pow_left₀ (abs_nonneg _) hcos_le 2
      have hb12 : b₁ ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg (Real.cos s), sq_nonneg u]
    have hQ_ge : 3 * hopfD b₁ s ≤ hopfQ b₁ s := by
      unfold hopfQ hopfD
      have := Real.sin_sq_add_cos_sq s
      nlinarith [hb1_sq, sq_nonneg (Real.cos s), sq_nonneg b₁]
    have hD_pos : 0 < hopfD b₁ s := hopfD_pos hb1_pos hb1_lt1 s
    have hphi_ge : Real.sqrt 3 / Real.sqrt (hopfD b₁ s) ≤ hopfPhiDeriv b₁ s := by
      unfold hopfPhiDeriv
      rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hD_pos) hD_pos]
      calc
        Real.sqrt 3 * hopfD b₁ s
          = Real.sqrt 3 * (Real.sqrt (hopfD b₁ s) * Real.sqrt (hopfD b₁ s)) := by
              rw [Real.mul_self_sqrt (le_of_lt hD_pos)]
        _ = (Real.sqrt 3 * Real.sqrt (hopfD b₁ s)) * Real.sqrt (hopfD b₁ s) := by ring
        _ = Real.sqrt (3 * hopfD b₁ s) * Real.sqrt (hopfD b₁ s) := by
              rw [Real.sqrt_mul (by norm_num)]
        _ ≤ Real.sqrt (hopfQ b₁ s) * Real.sqrt (hopfD b₁ s) :=
              mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hQ_ge) (Real.sqrt_nonneg _)
    have hsqrtD_le : Real.sqrt (hopfD b₁ s) ≤ Real.sqrt 2 * u := by
      calc
        Real.sqrt (hopfD b₁ s) ≤ Real.sqrt (2 * u ^ 2) := Real.sqrt_le_sqrt hD_le
        _ = Real.sqrt 2 * Real.sqrt (u ^ 2) := Real.sqrt_mul (by norm_num) _
        _ = Real.sqrt 2 * u := by rw [Real.sqrt_sq (le_of_lt hu_pos)]
    have hsqrt23 : Real.sqrt 2 ≤ Real.sqrt 3 := Real.sqrt_le_sqrt (by norm_num)
    calc
      u⁻¹ = Real.sqrt 2 / (Real.sqrt 2 * u) := by
            have h2ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
            have hune : u ≠ 0 := ne_of_gt hu_pos
            field_simp
      _ ≤ Real.sqrt 3 / (Real.sqrt 2 * u) :=
            div_le_div_of_nonneg_right hsqrt23 (by positivity)
      _ ≤ Real.sqrt 3 / Real.sqrt (hopfD b₁ s) :=
            div_le_div_of_nonneg_left (Real.sqrt_nonneg 3) (Real.sqrt_pos.mpr hD_pos) hsqrtD_le
      _ ≤ hopfPhiDeriv b₁ s := hphi_ge
  have hlog_int : ∫ s in a..c, (s - Real.pi / 2)⁻¹ = 33 := by
    have hderiv : ∀ s ∈ uIcc a c,
        HasDerivAt (fun t => Real.log (t - Real.pi / 2)) ((s - Real.pi / 2)⁻¹) s := by
      intro s hs
      rw [uIcc_of_le hac] at hs
      have hpos : 0 < s - Real.pi / 2 := by dsimp only [a] at hs; linarith [hs.1]
      have h1 : HasDerivAt (fun t => t - Real.pi / 2) 1 s := (hasDerivAt_id s).sub_const _
      have hcomp := (Real.hasDerivAt_log (ne_of_gt hpos)).comp s h1
      rw [mul_one] at hcomp
      exact hcomp
    have hcont_inv : ContinuousOn (fun s => (s - Real.pi / 2)⁻¹) (uIcc a c) := by
      rw [uIcc_of_le hac]
      refine ContinuousOn.inv₀ (continuous_id.sub continuous_const).continuousOn fun s hs => ?_
      dsimp only [a] at hs; linarith [hs.1]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_inv.intervalIntegrable]
    have hc' : c - Real.pi / 2 = 1 := by unfold c; ring
    have ha' : a - Real.pi / 2 = ε₀ := by unfold a; ring
    rw [hc', ha', Real.log_one, Real.log_exp]
    ring
  have hcont_inv : IntervalIntegrable (fun s => (s - Real.pi / 2)⁻¹) MeasureTheory.volume a c := by
    have hcont : ContinuousOn (fun s => (s - Real.pi / 2)⁻¹) (uIcc a c) := by
      rw [uIcc_of_le hac]
      refine ContinuousOn.inv₀ (continuous_id.sub continuous_const).continuousOn fun s hs => ?_
      dsimp only [a] at hs; linarith [hs.1]
    exact hcont.intervalIntegrable
  have hmid : (33 : ℝ) ≤ ∫ s in a..c, hopfPhiDeriv b₁ s := by
    rw [← hlog_int]
    exact intervalIntegral.integral_mono_on hac hcont_inv (hf_cont.intervalIntegrable a c) hlower
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  linarith

/-- Existence of a closed-torus parameter `b* ∈ [43/50, 1)` with `Δφ(b*) = 8π`. -/
lemma exists_closed_hopf_param :
    ∃ b : ℝ, (43 : ℝ) / 50 ≤ b ∧ b < 1 ∧ hopfDeltaPhi b = 8 * Real.pi := by
  obtain ⟨b₁, hb1_gt, hb1_lt, hhi⟩ := hopfDeltaPhi_hi
  have hlo := hopfDeltaPhi_lo
  have hcont := hopfDeltaPhi_continuousOn (a₁ := (43 : ℝ) / 50) (a₂ := b₁) (by norm_num) hb1_lt
  have hmem : (8 * Real.pi : ℝ) ∈ Icc (hopfDeltaPhi ((43 : ℝ) / 50)) (hopfDeltaPhi b₁) :=
    ⟨le_of_lt hlo, le_of_lt hhi⟩
  obtain ⟨b, hb_mem, hb_eq⟩ := intermediate_value_Icc (le_of_lt hb1_gt) hcont hmem
  exact ⟨b, hb_mem.1, lt_of_le_of_lt hb_mem.2 hb1_lt, hb_eq⟩

lemma hopfPhiDeriv_add_pi (b s : ℝ) : hopfPhiDeriv b (s + Real.pi) = hopfPhiDeriv b s := by
  unfold hopfPhiDeriv hopfQ hopfD
  rw [Real.sin_add_pi, neg_sq]

lemma hopfAlphaDeriv_add_two_pi (b s : ℝ) :
    hopfAlphaDeriv b (s + 2 * Real.pi) = hopfAlphaDeriv b s := by
  unfold hopfAlphaDeriv
  have h1 : s + 2 * Real.pi = (s + Real.pi) + Real.pi := by ring
  rw [Real.sin_add_two_pi, h1, hopfPhiDeriv_add_pi, hopfPhiDeriv_add_pi]

lemma hopfBetaDeriv_add_two_pi (b s : ℝ) :
    hopfBetaDeriv b (s + 2 * Real.pi) = hopfBetaDeriv b s := by
  unfold hopfBetaDeriv
  have h1 : s + 2 * Real.pi = (s + Real.pi) + Real.pi := by ring
  rw [Real.sin_add_two_pi, h1, hopfPhiDeriv_add_pi, hopfPhiDeriv_add_pi]

lemma hopf_sum_integral_zero {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    ∫ s in (0 : ℝ)..(2 * Real.pi), (hopfAlphaDeriv b s + hopfBetaDeriv b s) = 0 := by
  have hf_eq : (fun s => hopfAlphaDeriv b s + hopfBetaDeriv b s) =
      fun s => b * Real.sin s * hopfPhiDeriv b s := by
    funext s; unfold hopfAlphaDeriv hopfBetaDeriv; ring
  rw [hf_eq]
  have hcont : Continuous (fun s => b * Real.sin s * hopfPhiDeriv b s) :=
    (continuous_const.mul Real.continuous_sin).mul (contDiff_hopfPhiDeriv hb0 hb1).continuous
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 Real.pi) (hcont.intervalIntegrable Real.pi (2 * Real.pi))]
  have hshift : ∫ s in Real.pi..(2 * Real.pi), b * Real.sin s * hopfPhiDeriv b s =
      ∫ s in (0 : ℝ)..Real.pi, b * Real.sin (s + Real.pi) * hopfPhiDeriv b (s + Real.pi) := by
    have h := intervalIntegral.integral_comp_add_right
      (fun s => b * Real.sin s * hopfPhiDeriv b s) Real.pi (a := 0) (b := Real.pi)
    rw [zero_add, show Real.pi + Real.pi = 2 * Real.pi by ring] at h
    exact h.symm
  rw [hshift]
  have hneg : (fun s => b * Real.sin (s + Real.pi) * hopfPhiDeriv b (s + Real.pi)) =
      fun s => -(b * Real.sin s * hopfPhiDeriv b s) := by
    funext s; rw [Real.sin_add_pi, hopfPhiDeriv_add_pi]; ring
  rw [hneg, intervalIntegral.integral_neg, add_neg_cancel]

lemma hopf_alpha_beta_shift {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    (hΔ : hopfDeltaPhi b = 8 * Real.pi) (s : ℝ) :
    hopfAlpha b (s + 2 * Real.pi) = hopfAlpha b s - 4 * Real.pi ∧
    hopfBeta b (s + 2 * Real.pi) = hopfBeta b s + 4 * Real.pi := by
  have ha_cont : Continuous (hopfAlphaDeriv b) := (contDiff_hopfAlphaDeriv hb0 hb1).continuous
  have hb_cont : Continuous (hopfBetaDeriv b) := (contDiff_hopfBetaDeriv hb0 hb1).continuous
  have hsum : (∫ u in (0 : ℝ)..(2 * Real.pi), hopfAlphaDeriv b u) +
      (∫ u in (0 : ℝ)..(2 * Real.pi), hopfBetaDeriv b u) = 0 := by
    rw [← intervalIntegral.integral_add (ha_cont.intervalIntegrable _ _) (hb_cont.intervalIntegrable _ _)]
    exact hopf_sum_integral_zero hb0 hb1
  have hdiff : (∫ u in (0 : ℝ)..(2 * Real.pi), hopfBetaDeriv b u) -
      (∫ u in (0 : ℝ)..(2 * Real.pi), hopfAlphaDeriv b u) = 8 * Real.pi := by
    rw [← intervalIntegral.integral_sub (hb_cont.intervalIntegrable _ _) (ha_cont.intervalIntegrable _ _)]
    have heq : (fun u => hopfBetaDeriv b u - hopfAlphaDeriv b u) = hopfPhiDeriv b := by
      funext u; unfold hopfBetaDeriv hopfAlphaDeriv; ring
    rw [heq]; exact hΔ
  have hIα : ∫ u in (0 : ℝ)..(2 * Real.pi), hopfAlphaDeriv b u = -4 * Real.pi := by linarith
  have hIβ : ∫ u in (0 : ℝ)..(2 * Real.pi), hopfBetaDeriv b u = 4 * Real.pi := by linarith
  constructor
  · unfold hopfAlpha
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (ha_cont.intervalIntegrable 0 (2 * Real.pi)) (ha_cont.intervalIntegrable (2 * Real.pi) (s + 2 * Real.pi)),
      hIα]
    have hshift : ∫ u in (2 * Real.pi)..(s + 2 * Real.pi), hopfAlphaDeriv b u =
        ∫ u in (0 : ℝ)..s, hopfAlphaDeriv b u := by
      have h := intervalIntegral.integral_comp_add_right (hopfAlphaDeriv b) (2 * Real.pi) (a := 0) (b := s)
      rw [zero_add] at h
      rw [← h]
      exact intervalIntegral.integral_congr fun u _ => hopfAlphaDeriv_add_two_pi b u
    rw [hshift]; ring
  · unfold hopfBeta
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hb_cont.intervalIntegrable 0 (2 * Real.pi)) (hb_cont.intervalIntegrable (2 * Real.pi) (s + 2 * Real.pi)),
      hIβ]
    have hshift : ∫ u in (2 * Real.pi)..(s + 2 * Real.pi), hopfBetaDeriv b u =
        ∫ u in (0 : ℝ)..s, hopfBetaDeriv b u := by
      have h := intervalIntegral.integral_comp_add_right (hopfBetaDeriv b) (2 * Real.pi) (a := 0) (b := s)
      rw [zero_add] at h
      rw [← h]
      exact intervalIntegral.integral_congr fun u _ => hopfBetaDeriv_add_two_pi b u
    rw [hshift]; ring

lemma hopfMap_periodic_int {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    (hΔ : hopfDeltaPhi b = 8 * Real.pi) (x : R 2) (k₀ k₁ : ℤ) :
    hopfMap b (fun i => match i with | ⟨0, _⟩ => x 0 + k₀ * (2 * Real.pi) | ⟨1, _⟩ => x 1 + k₁ * (2 * Real.pi)) =
      hopfMap b x := by
  have hshift_int (k : ℤ) :
      hopfAlpha b (x 0 + k * (2 * Real.pi)) = hopfAlpha b (x 0) + (-2 * k : ℤ) * (2 * Real.pi) ∧
      hopfBeta b (x 0 + k * (2 * Real.pi)) = hopfBeta b (x 0) + (2 * k : ℤ) * (2 * Real.pi) := by
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have hadd : x 0 + (((n : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi) =
          (x 0 + ((n : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by
        push_cast; ring
      rw [hadd, (hopf_alpha_beta_shift hb0 hb1 hΔ _).1, (hopf_alpha_beta_shift hb0 hb1 hΔ _).2, ih.1, ih.2]
      constructor <;> (push_cast; ring)
    | pred n ih =>
      have hsub : (x 0 + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi =
          x 0 + ((-(n : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
        push_cast; ring
      have h1 := (hopf_alpha_beta_shift hb0 hb1 hΔ (x 0 + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi))).1
      have h2 := (hopf_alpha_beta_shift hb0 hb1 hΔ (x 0 + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi))).2
      rw [hsub, ih.1] at h1
      rw [hsub, ih.2] at h2
      constructor <;> (push_cast at h1 h2 ⊢; linarith)
  have hR1 : hopfR1 b (x 0 + k₀ * (2 * Real.pi)) = hopfR1 b (x 0) := by
    unfold hopfR1; rw [Real.sin_add_int_mul_two_pi]
  have hR2 : hopfR2 b (x 0 + k₀ * (2 * Real.pi)) = hopfR2 b (x 0) := by
    unfold hopfR2; rw [Real.sin_add_int_mul_two_pi]
  have hA : hopfAlpha b (x 0 + k₀ * (2 * Real.pi)) + (x 1 + k₁ * (2 * Real.pi)) =
      (hopfAlpha b (x 0) + x 1) + (-2 * k₀ + k₁ : ℤ) * (2 * Real.pi) := by
    rw [(hshift_int k₀).1]; push_cast; ring
  have hB : hopfBeta b (x 0 + k₀ * (2 * Real.pi)) + (x 1 + k₁ * (2 * Real.pi)) =
      (hopfBeta b (x 0) + x 1) + (2 * k₀ + k₁ : ℤ) * (2 * Real.pi) := by
    rw [(hshift_int k₀).2]; push_cast; ring
  funext r
  fin_cases r
  · change hopfR1 b (x 0 + k₀ * (2 * Real.pi)) *
        Real.cos (hopfAlpha b (x 0 + k₀ * (2 * Real.pi)) + (x 1 + k₁ * (2 * Real.pi))) =
      hopfR1 b (x 0) * Real.cos (hopfAlpha b (x 0) + x 1)
    rw [hR1, hA, Real.cos_add_int_mul_two_pi]
  · change hopfR1 b (x 0 + k₀ * (2 * Real.pi)) *
        Real.sin (hopfAlpha b (x 0 + k₀ * (2 * Real.pi)) + (x 1 + k₁ * (2 * Real.pi))) =
      hopfR1 b (x 0) * Real.sin (hopfAlpha b (x 0) + x 1)
    rw [hR1, hA, Real.sin_add_int_mul_two_pi]
  · change hopfR2 b (x 0 + k₀ * (2 * Real.pi)) *
        Real.cos (hopfBeta b (x 0 + k₀ * (2 * Real.pi)) + (x 1 + k₁ * (2 * Real.pi))) =
      hopfR2 b (x 0) * Real.cos (hopfBeta b (x 0) + x 1)
    rw [hR2, hB, Real.cos_add_int_mul_two_pi]
  · change hopfR2 b (x 0 + k₀ * (2 * Real.pi)) *
        Real.sin (hopfBeta b (x 0 + k₀ * (2 * Real.pi)) + (x 1 + k₁ * (2 * Real.pi))) =
      hopfR2 b (x 0) * Real.sin (hopfBeta b (x 0) + x 1)
    rw [hR2, hB, Real.sin_add_int_mul_two_pi]

/-- Helper: `Complex.arg (Circle.exp t)` differs from `t` by an integer multiple of `2π`. -/
lemma arg_circle_exp_sub_int (t : ℝ) :
    ∃ k : ℤ, Complex.arg (Circle.exp t : ℂ) = t + k * (2 * Real.pi) := by
  have hdiff : Circle.exp (Complex.arg (Circle.exp t : ℂ) - t) = 1 := by
    rw [Circle.exp_sub, Torus.circle_exp_arg, div_self']
  have hce : Complex.exp ((Complex.arg (Circle.exp t : ℂ) - t : ℝ) * Complex.I) = 1 := by
    rw [← Circle.coe_exp, hdiff, Circle.coe_one]
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hce
  refine ⟨k, ?_⟩
  have h2 : ((Complex.arg (Circle.exp t : ℂ) - t : ℝ) : ℂ) * Complex.I =
      ((k * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using hk
  have h3 : Complex.arg (Circle.exp t : ℂ) - t = k * (2 * Real.pi) := by
    exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero h2
  linarith

/-- Unconditional 2D flat torus theorem (Gromov Item 4 for `n = 2, q = s_2 + 1 = 4`):
there exists a global smooth flat isometric immersion `f₀ : T² → S³ ⊂ ℝ⁴` avoiding the
universal denominator `b(j^{limit 2} f₀) = 0` at every point, so EVERY sufficiently
`C^∞`-small smooth perturbation of the flat metric on `T²` is induced smoothly in `ℝ⁴`. -/
theorem torus_two_hopf_regular_and_perturb :
    ∃ f₀ : Torus 2 → R 4,
      (∀ p : Torus 2, ∑ r : Fin 4, (f₀ p r) ^ 2 = 1) ∧
      UniversalRegularFlatTorus 2 4 f₀ ∧
      RegularFlatTorusImmersion 2 4 f₀ ∧
      TorusPerturbationProperty 2 4 f₀ := by
  obtain ⟨b, hb_lo, hb1, hΔ⟩ := exists_closed_hopf_param
  have hb0 : 0 < b := by linarith
  let f₀ : Torus 2 → R 4 := fun p => hopfMap b (Torus.centerOf p)
  have hloc (c : Chart 2 (Torus 2)) : localMap f₀ c = hopfMap b := by
    obtain ⟨a, ha⟩ := c.property
    funext x
    have hsymm : c.val.symm x = Torus.expMap 2 x := by rw [← ha]; rfl
    change hopfMap b (Torus.centerOf (c.val.symm x)) = hopfMap b x
    rw [hsymm]
    obtain ⟨k₀, hk₀⟩ := arg_circle_exp_sub_int (x 0)
    obtain ⟨k₁, hk₁⟩ := arg_circle_exp_sub_int (x 1)
    have hcx : Torus.centerOf (Torus.expMap 2 x) =
        fun i => match i with
          | ⟨0, _⟩ => x 0 + k₀ * (2 * Real.pi)
          | ⟨1, _⟩ => x 1 + k₁ * (2 * Real.pi) := by
      funext i
      fin_cases i
      · exact hk₀
      · exact hk₁
    rw [hcx]
    exact hopfMap_periodic_int hb0 hb1 hΔ x k₀ k₁
  have hsphere (p : Torus 2) : ∑ r : Fin 4, (f₀ p r) ^ 2 = 1 := by
    rw [Fin.sum_univ_four]
    change (hopfR1 b (Torus.centerOf p 0) * Real.cos (hopfAlpha b (Torus.centerOf p 0) + Torus.centerOf p 1)) ^ 2 +
        (hopfR1 b (Torus.centerOf p 0) * Real.sin (hopfAlpha b (Torus.centerOf p 0) + Torus.centerOf p 1)) ^ 2 +
        (hopfR2 b (Torus.centerOf p 0) * Real.cos (hopfBeta b (Torus.centerOf p 0) + Torus.centerOf p 1)) ^ 2 +
        (hopfR2 b (Torus.centerOf p 0) * Real.sin (hopfBeta b (Torus.centerOf p 0) + Torus.centerOf p 1)) ^ 2 = 1
    have h1 := Real.sin_sq_add_cos_sq (hopfAlpha b (Torus.centerOf p 0) + Torus.centerOf p 1)
    have h2 := Real.sin_sq_add_cos_sq (hopfBeta b (Torus.centerOf p 0) + Torus.centerOf p 1)
    have h3 := hopfR1_sq_add_R2_sq hb0 hb1 (Torus.centerOf p 0)
    nlinarith
  have hsm : SmoothMap 2 f₀ := fun c => by
    rw [hloc c]; exact (hopfMap_smooth hb0 hb1).contDiffOn
  have hflat : same (metric f₀) (Torus.flatTorusMetric 2) := by
    intro c x _
    rw [flatTorusMetric_eq_flatMetric c x]
    change phi (localMap f₀ c) x = Torus.flatMetric 2
    rw [hloc c]
    exact hopfMap_flat hb0 hb1 x
  obtain ⟨b₀, hb_c, hb_i, hb_p, hne⟩ := hopfMap_universal_regular hb_lo hb1
  have huniv : UniversalRegularFlatTorus 2 4 f₀ :=
    ⟨b₀, hb_c, hb_i, hb_p, hsm, hflat, fun c x _ => by rw [hloc c]; exact hne x⟩
  have hreg := regularFlatTorus_of_universal huniv
  exact ⟨f₀, hsphere, huniv, hreg, torus_perturbation_of_regular hreg⟩

-- ============================================================================
-- Part 4: Free Flat Tori `T³ → ℝ¹²` (`2 s_3`) and `Tⁿ → ℝ^{2 n²}` (All `n ≥ 1`)
-- ============================================================================

/-- Multi-circle trigonometric map `ℝⁿ → ℝ^{2 m}` with integer frequencies `v : Fin m → Fin n → ℤ`
and positive weights `w : Fin m → ℝ`:
`x ↦ (√(w a) * cos(∑ i, v a i * x i), √(w a) * sin(∑ i, v a i * x i))_{a : Fin m}`. -/
def multiCircleCoord {n m : ℕ} (v : Fin m → Fin n → ℤ) (w : Fin m → ℝ) (x : R n) : R (2 * m) :=
  fun r =>
    let a : Fin m := ⟨r.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩
    let θ : ℝ := ∑ i : Fin n, (v a i : ℝ) * x i
    if r.val % 2 = 0 then Real.sqrt (w a) * Real.cos θ else Real.sqrt (w a) * Real.sin θ

/-- `multiCircleCoord` descended to `Torus n → R (2 * m)`. -/
def multiCircleTorus {n m : ℕ} (v : Fin m → Fin n → ℤ) (w : Fin m → ℝ) (p : Torus n) : R (2 * m) :=
  multiCircleCoord v w (Torus.centerOf p)

lemma multiCircleCoord_smooth {n m : ℕ} (v : Fin m → Fin n → ℤ) (w : Fin m → ℝ) :
    ContDiff ℝ ∞ (multiCircleCoord v w) := by
  refine contDiff_pi.mpr fun r => ?_
  dsimp only [multiCircleCoord]
  have hθ : ContDiff ℝ ∞ (fun x : R n => ∑ i : Fin n, (v ⟨r.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩ i : ℝ) * x i) :=
    ContDiff.sum fun i _ => contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin n => ℝ) i)
  split_ifs
  · exact contDiff_const.mul (Real.contDiff_cos.comp hθ)
  · exact contDiff_const.mul (Real.contDiff_sin.comp hθ)

lemma multiCircleTorus_local {n m : ℕ} (v : Fin m → Fin n → ℤ) (w : Fin m → ℝ)
    (c : Chart n (Torus n)) :
    localMap (multiCircleTorus v w) c = multiCircleCoord v w := by
  obtain ⟨a₀, ha₀⟩ := c.property
  funext x r
  have hsymm : c.val.symm x = Torus.expMap n x := by rw [← ha₀]; rfl
  change multiCircleCoord v w (Torus.centerOf (c.val.symm x)) r = multiCircleCoord v w x r
  rw [hsymm]
  choose ks hks using fun i : Fin n => arg_circle_exp_sub_int (x i)
  set a : Fin m := ⟨r.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩
  have hθ_eq : ∑ i : Fin n, (v a i : ℝ) * Torus.centerOf (Torus.expMap n x) i =
      (∑ i : Fin n, (v a i : ℝ) * x i) + ((∑ i : Fin n, v a i * ks i : ℤ) : ℝ) * (2 * Real.pi) := by
    have hterm (i : Fin n) : (v a i : ℝ) * Torus.centerOf (Torus.expMap n x) i =
        (v a i : ℝ) * x i + ((v a i * ks i : ℤ) : ℝ) * (2 * Real.pi) := by
      change (v a i : ℝ) * Complex.arg (Circle.exp (x i) : ℂ) = _
      rw [hks i]; push_cast; ring
    simp_rw [hterm, Finset.sum_add_distrib, Int.cast_sum, Finset.sum_mul]
  dsimp only [multiCircleCoord]
  rw [hθ_eq]
  split_ifs
  · rw [Real.cos_add_int_mul_two_pi]
  · rw [Real.sin_add_int_mul_two_pi]

lemma multiCircleCoord_fderiv {n m : ℕ} (v : Fin m → Fin n → ℤ) (w : Fin m → ℝ)
    (x : R n) (j : Fin n) (r : Fin (2 * m)) :
    fderiv ℝ (multiCircleCoord v w) x (basisVector j) r =
      let a : Fin m := ⟨r.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩
      let θ : ℝ := ∑ i : Fin n, (v a i : ℝ) * x i
      if r.val % 2 = 0 then -Real.sqrt (w a) * (v a j : ℝ) * Real.sin θ
      else Real.sqrt (w a) * (v a j : ℝ) * Real.cos θ := by
  set a : Fin m := ⟨r.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩
  let L : R n →L[ℝ] ℝ := ∑ i : Fin n, (v a i : ℝ) •
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i
  have hL_val (y : R n) : L y = ∑ i : Fin n, (v a i : ℝ) * y i := by
    have h1 := map_sum (ContinuousLinearMap.apply ℝ ℝ y)
      (fun i : Fin n => (v a i : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i)
      Finset.univ
    exact h1
  have hL_basis : L (basisVector j) = (v a j : ℝ) := by
    rw [hL_val, Finset.sum_eq_single j]
    · simp [basisVector]
    · intro i _ hij; simp [basisVector, hij]
    · intro hj; exact (hj (Finset.mem_univ _)).elim
  have hproj : fderiv ℝ (multiCircleCoord v w) x (basisVector j) r =
      fderiv ℝ (fun y => multiCircleCoord v w y r) x (basisVector j) := by
    have hd := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * m) => ℝ) r).hasFDerivAt.comp x
      ((multiCircleCoord_smooth v w).differentiable (by simp) x).hasFDerivAt).fderiv
    exact (congrArg (fun M : R n →L[ℝ] ℝ => M (basisVector j)) hd).symm
  rw [hproj]
  by_cases hpar : r.val % 2 = 0
  · simp only [hpar, ↓reduceIte]
    have hfn : (fun y => multiCircleCoord v w y r) = fun y => Real.sqrt (w a) * Real.cos (L y) := by
      funext y; simp [multiCircleCoord, a, hpar, hL_val]
    rw [hfn]
    have hd : HasFDerivAt (fun y => Real.sqrt (w a) * Real.cos (L y))
        (Real.sqrt (w a) • ((-Real.sin (L x)) • L)) x :=
      ((Real.hasDerivAt_cos (L x)).comp_hasFDerivAt x L.hasFDerivAt).const_mul (Real.sqrt (w a))
    rw [hd.fderiv]
    change Real.sqrt (w a) * (-Real.sin (L x) * L (basisVector j)) = _
    rw [hL_basis, hL_val]; ring
  · simp only [hpar, ↓reduceIte]
    have hfn : (fun y => multiCircleCoord v w y r) = fun y => Real.sqrt (w a) * Real.sin (L y) := by
      funext y; simp [multiCircleCoord, a, hpar, hL_val]
    rw [hfn]
    have hd : HasFDerivAt (fun y => Real.sqrt (w a) * Real.sin (L y))
        (Real.sqrt (w a) • ((Real.cos (L x)) • L)) x :=
      ((Real.hasDerivAt_sin (L x)).comp_hasFDerivAt x L.hasFDerivAt).const_mul (Real.sqrt (w a))
    rw [hd.fderiv]
    change Real.sqrt (w a) * (Real.cos (L x) * L (basisVector j)) = _
    rw [hL_basis, hL_val]; ring

lemma multiCircleCoord_snd_fderiv {n m : ℕ} (v : Fin m → Fin n → ℤ) (w : Fin m → ℝ)
    (x : R n) (i j : Fin n) (r : Fin (2 * m)) :
    fderiv ℝ (fun y => fderiv ℝ (multiCircleCoord v w) y (basisVector j) r) x (basisVector i) =
      let a : Fin m := ⟨r.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩
      let θ : ℝ := ∑ l : Fin n, (v a l : ℝ) * x l
      if r.val % 2 = 0 then -Real.sqrt (w a) * (v a i : ℝ) * (v a j : ℝ) * Real.cos θ
      else -Real.sqrt (w a) * (v a i : ℝ) * (v a j : ℝ) * Real.sin θ := by
  set a : Fin m := ⟨r.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩
  let L : R n →L[ℝ] ℝ := ∑ l : Fin n, (v a l : ℝ) •
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) l
  have hL_val (y : R n) : L y = ∑ l : Fin n, (v a l : ℝ) * y l :=
    map_sum (ContinuousLinearMap.apply ℝ ℝ y)
      (fun l : Fin n => (v a l : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) l)
      Finset.univ
  have hL_basis : L (basisVector i) = (v a i : ℝ) := by
    rw [hL_val, Finset.sum_eq_single i]
    · simp [basisVector]
    · intro l _ hli; simp [basisVector, hli]
    · intro hi; exact (hi (Finset.mem_univ _)).elim
  have hfn : (fun y => fderiv ℝ (multiCircleCoord v w) y (basisVector j) r) =
      fun y => if r.val % 2 = 0 then (-Real.sqrt (w a) * (v a j : ℝ)) * Real.sin (L y)
        else (Real.sqrt (w a) * (v a j : ℝ)) * Real.cos (L y) := by
    funext y; rw [multiCircleCoord_fderiv]; dsimp only [a]; rw [hL_val]
  rw [hfn]
  by_cases hpar : r.val % 2 = 0
  · simp only [hpar, ↓reduceIte]
    have hd : HasFDerivAt (fun y => (-Real.sqrt (w a) * (v a j : ℝ)) * Real.sin (L y))
        ((-Real.sqrt (w a) * (v a j : ℝ)) • ((Real.cos (L x)) • L)) x :=
      ((Real.hasDerivAt_sin (L x)).comp_hasFDerivAt x L.hasFDerivAt).const_mul _
    rw [hd.fderiv]
    change (-Real.sqrt (w a) * (v a j : ℝ)) * (Real.cos (L x) * L (basisVector i)) = _
    rw [hL_basis, hL_val]; ring
  · simp only [hpar, ↓reduceIte]
    have hd : HasFDerivAt (fun y => (Real.sqrt (w a) * (v a j : ℝ)) * Real.cos (L y))
        ((Real.sqrt (w a) * (v a j : ℝ)) • ((-Real.sin (L x)) • L)) x :=
      ((Real.hasDerivAt_cos (L x)).comp_hasFDerivAt x L.hasFDerivAt).const_mul _
    rw [hd.fderiv]
    change (Real.sqrt (w a) * (v a j : ℝ)) * (-Real.sin (L x) * L (basisVector i)) = _
    rw [hL_basis, hL_val]; ring

/-- General free flat torus criterion: if `v : Fin m → Fin n → ℤ` and `w : Fin m → ℝ` (`0 < w a`)
satisfy isotropic balancing `∑ a, w a * v_a i * v_a j = δ_{ij}`, linear spanning of `{v_a}`, and
symmetric-square spanning of `{v_a ⊗ v_a}`, then `multiCircleTorus v w : Tⁿ → ℝ^{2 m}` is a global
smooth free flat immersion satisfying `RegularFlatTorusImmersion` and `TorusPerturbationProperty`. -/
theorem multiCircleTorus_regular_and_perturb {n m : ℕ}
    (v : Fin m → Fin n → ℤ) (w : Fin m → ℝ)
    (hw : ∀ a, 0 < w a)
    (hiso : ∀ i j : Fin n, ∑ a : Fin m, w a * (v a i : ℝ) * (v a j : ℝ) = Torus.flatMetric n i j)
    (hspan1 : ∀ c : Fin n → ℝ, (∀ a : Fin m, ∑ i : Fin n, c i * (v a i : ℝ) = 0) → c = 0)
    (hspan2 : ∀ d : SymSlot n → ℝ,
      (∀ a : Fin m, ∑ s : SymSlot n, d s * (v a s.out.1 : ℝ) * (v a s.out.2 : ℝ) = 0) → d = 0) :
    RegularFlatTorusImmersion n (2 * m) (multiCircleTorus v w) ∧
    TorusPerturbationProperty n (2 * m) (multiCircleTorus v w) := by
  have hsm : SmoothMap n (multiCircleTorus v w) := fun c => by
    rw [multiCircleTorus_local]; exact (multiCircleCoord_smooth v w).contDiffOn
  have hflat : same (metric (multiCircleTorus v w)) (Torus.flatTorusMetric n) := by
    intro c x _
    rw [flatTorusMetric_eq_flatMetric c x]
    funext i j
    change ∑ r : Fin (2 * m), partialMap (multiCircleTorus v w) c x i r *
      partialMap (multiCircleTorus v w) c x j r = Torus.flatMetric n i j
    simp only [partialMap, multiCircleTorus_local]
    -- Group pairs `(2*a, 2*a + 1)` via `Equiv` `Fin m × Fin 2 ≃ Fin (2 * m)`.
    let e : Fin m × Fin 2 ≃ Fin (2 * m) :=
      { toFun := fun p => ⟨2 * p.1.val + p.2.val, by omega⟩
        invFun := fun r => (⟨r.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩, ⟨r.val % 2, Nat.mod_lt _ (by decide)⟩)
        left_inv := fun ⟨a, b⟩ => by
          ext <;> simp <;> omega
        right_inv := fun r => by ext; simp; omega }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    rw [← hiso i j]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fin.sum_univ_two]
    rw [multiCircleCoord_fderiv, multiCircleCoord_fderiv, multiCircleCoord_fderiv, multiCircleCoord_fderiv]
    have hd0 : (e (a, 0)).val / 2 = a.val := by simp [e]
    have hm0 : (e (a, 0)).val % 2 = 0 := by simp [e]
    have hd1 : (e (a, 1)).val / 2 = a.val := by simp [e]; omega
    have hm1 : (e (a, 1)).val % 2 ≠ 0 := by simp [e]
    simp only [hd0, hm0, hd1, hm1, ↓reduceIte, Fin.eta]
    set θ : ℝ := ∑ l : Fin n, (v a l : ℝ) * x l
    have hsq := Real.sq_sqrt (le_of_lt (hw a))
    have htrig := Real.sin_sq_add_cos_sq θ
    calc
      (-Real.sqrt (w a) * (v a i : ℝ) * Real.sin θ) * (-Real.sqrt (w a) * (v a j : ℝ) * Real.sin θ) +
          (Real.sqrt (w a) * (v a i : ℝ) * Real.cos θ) * (Real.sqrt (w a) * (v a j : ℝ) * Real.cos θ)
        = (Real.sqrt (w a)) ^ 2 * (v a i : ℝ) * (v a j : ℝ) * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
      _ = w a * (v a i : ℝ) * (v a j : ℝ) := by rw [hsq, htrig, mul_one]
  have hfree : ∀ c : Chart n (Torus n), ∀ x ∈ c.val.target,
      jet 2 (localMap (multiCircleTorus v w) c) x ∈ (freeMachine n (2 * m)).domain := by
    intro c x _
    rw [multiCircleTorus_local]
    apply mem_freeDomain_of_rows_indep
    intro u hu
    have hreg : Reg (multiCircleCoord v w) x := Reg.of_global (multiCircleCoord_smooth v w)
    -- For each circle `a`, project `hu` onto `(2a, 2a+1)` and decouple via orthonormal `(-sin θ, cos θ)` & `(-cos θ, -sin θ)`!
    have hdec (a : Fin m) :
        (∑ i : Fin n, u (Sum.inl i) * (v a i : ℝ) = 0) ∧
        (∑ s : SymSlot n, u (Sum.inr s) * (v a s.out.1 : ℝ) * (v a s.out.2 : ℝ) = 0) := by
      set r₀ : Fin (2 * m) := ⟨2 * a.val, by omega⟩
      set r₁ : Fin (2 * m) := ⟨2 * a.val + 1, by omega⟩
      set θ : ℝ := ∑ l : Fin n, (v a l : ℝ) * x l
      set A : ℝ := ∑ i : Fin n, u (Sum.inl i) * (v a i : ℝ)
      set B : ℝ := ∑ s : SymSlot n, u (Sum.inr s) * (v a s.out.1 : ℝ) * (v a s.out.2 : ℝ)
      have heval (r : Fin (2 * m)) :
          ∑ idx : FreeIdx n, u idx * freeMat (jet 2 (multiCircleCoord v w) x) idx r =
            (∑ i : Fin n, u (Sum.inl i) * fderiv ℝ (multiCircleCoord v w) x (basisVector i) r) +
            (∑ s : SymSlot n, u (Sum.inr s) *
              fderiv ℝ (fun y => fderiv ℝ (multiCircleCoord v w) y (basisVector s.out.2) r) x
                (basisVector s.out.1)) := by
        rw [Fintype.sum_sum_type]
        congr 1
        · refine Finset.sum_congr rfl fun i _ => ?_
          rw [jet2_entry1 hreg i r]
        · refine Finset.sum_congr rfl fun s _ => ?_
          have hs : s = Sym2.mk s.out.1 s.out.2 := (Sym2.mk_fst_out_snd_out s).symm
          conv_lhs => rw [hs]
          rw [jet2_entry2 hreg s.out.1 s.out.2 r, ← hs]
      have h0 := hu r₀
      have h1 := hu r₁
      rw [heval r₀] at h0
      rw [heval r₁] at h1
      have hd0 : r₀.val / 2 = a.val := by simp [r₀]
      have hm0 : r₀.val % 2 = 0 := by simp [r₀]
      have hd1 : r₁.val / 2 = a.val := by simp [r₁]; omega
      have hm1 : r₁.val % 2 ≠ 0 := by simp [r₁]
      have h0' : -Real.sqrt (w a) * Real.sin θ * A - Real.sqrt (w a) * Real.cos θ * B = 0 := by
        have hA0 : ∑ i : Fin n, u (Sum.inl i) * fderiv ℝ (multiCircleCoord v w) x (basisVector i) r₀ =
            -Real.sqrt (w a) * Real.sin θ * A := by
          dsimp only [A]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [multiCircleCoord_fderiv]
          simp only [hd0, hm0, ↓reduceIte, Fin.eta]
          ring
        have hB0 : ∑ s : SymSlot n, u (Sum.inr s) *
            fderiv ℝ (fun y => fderiv ℝ (multiCircleCoord v w) y (basisVector s.out.2) r₀) x
              (basisVector s.out.1) = -Real.sqrt (w a) * Real.cos θ * B := by
          dsimp only [B]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [multiCircleCoord_snd_fderiv]
          simp only [hd0, hm0, ↓reduceIte, Fin.eta]
          ring
        rw [hA0, hB0] at h0
        linarith
      have h1' : Real.sqrt (w a) * Real.cos θ * A - Real.sqrt (w a) * Real.sin θ * B = 0 := by
        have hA1 : ∑ i : Fin n, u (Sum.inl i) * fderiv ℝ (multiCircleCoord v w) x (basisVector i) r₁ =
            Real.sqrt (w a) * Real.cos θ * A := by
          dsimp only [A]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [multiCircleCoord_fderiv]
          simp only [hd1, hm1, ↓reduceIte, Fin.eta]
          ring
        have hB1 : ∑ s : SymSlot n, u (Sum.inr s) *
            fderiv ℝ (fun y => fderiv ℝ (multiCircleCoord v w) y (basisVector s.out.2) r₁) x
              (basisVector s.out.1) = -Real.sqrt (w a) * Real.sin θ * B := by
          dsimp only [B]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [multiCircleCoord_snd_fderiv]
          simp only [hd1, hm1, ↓reduceIte, Fin.eta]
          ring
        rw [hA1, hB1] at h1
        linarith
      have hsq_pos : 0 < Real.sqrt (w a) := Real.sqrt_pos.mpr (hw a)
      have htrig := Real.sin_sq_add_cos_sq θ
      have hA_zero : A = 0 := by
        have hcomb : Real.sqrt (w a) * (Real.sin θ ^ 2 + Real.cos θ ^ 2) * A = 0 := by
          linear_combination -Real.sin θ * h0' + Real.cos θ * h1'
        rw [htrig, mul_one] at hcomb
        exact (mul_eq_zero.mp hcomb).resolve_left (ne_of_gt hsq_pos)
      have hB_zero : B = 0 := by
        have hcomb : Real.sqrt (w a) * (Real.sin θ ^ 2 + Real.cos θ ^ 2) * B = 0 := by
          linear_combination -Real.cos θ * h0' - Real.sin θ * h1'
        rw [htrig, mul_one] at hcomb
        exact (mul_eq_zero.mp hcomb).resolve_left (ne_of_gt hsq_pos)
      exact ⟨hA_zero, hB_zero⟩
    have hu1 : (fun i => u (Sum.inl i)) = 0 := hspan1 _ fun a => (hdec a).1
    have hu2 : (fun s => u (Sum.inr s)) = 0 := hspan2 _ fun a => (hdec a).2
    funext idx
    cases idx with
    | inl i => exact congrFun hu1 i
    | inr s => exact congrFun hu2 s
  have hreg : RegularFlatTorusImmersion n (2 * m) (multiCircleTorus v w) :=
    ⟨hsm, hflat, 2, freeMachine n (2 * m), hfree⟩
  exact ⟨hreg, torus_perturbation_of_regular hreg⟩

/-- Octahedral 6-circle free flat 3-torus `T³ → ℝ¹²` (`q = 12 = 2 * s_3`):
unconditionally regular with full small-perturbation realization property. -/
theorem torus_three_free_perturb :
    ∃ f₀ : Torus 3 → R 12,
      RegularFlatTorusImmersion 3 12 f₀ ∧ TorusPerturbationProperty 3 12 f₀ := by
  let v : Fin 6 → Fin 3 → ℤ :=
    ![![1, 1, 0], ![1, -1, 0], ![1, 0, 1], ![1, 0, -1], ![0, 1, 1], ![0, 1, -1]]
  let w : Fin 6 → ℝ := fun _ => 1 / 4
  refine ⟨multiCircleTorus v w, multiCircleTorus_regular_and_perturb v w (fun _ => by norm_num) ?_ ?_ ?_⟩
  · intro i j
    rw [Fin.sum_univ_six]
    fin_cases i <;> fin_cases j <;> norm_num [v, w, Torus.flatMetric]
  · intro c hc
    have h0 := hc 0; have h1 := hc 1; have h2 := hc 2; have h3 := hc 3
    rw [Fin.sum_univ_three] at h0 h1 h2 h3
    norm_num [v] at h0 h1 h2 h3
    have hc0 : c 0 = 0 := by linarith
    have hc1 : c 1 = 0 := by linarith
    have hc2 : c 2 = 0 := by linarith
    funext i
    fin_cases i
    · exact hc0
    · exact hc1
    · exact hc2
  · intro d hd
    have hsplit (a : Fin 6) :
        d (Sym2.mk 0 0) * (v a 0 : ℝ) * (v a 0 : ℝ) +
        d (Sym2.mk 1 1) * (v a 1 : ℝ) * (v a 1 : ℝ) +
        d (Sym2.mk 2 2) * (v a 2 : ℝ) * (v a 2 : ℝ) +
        d (Sym2.mk 0 1) * (v a 0 : ℝ) * (v a 1 : ℝ) +
        d (Sym2.mk 0 2) * (v a 0 : ℝ) * (v a 2 : ℝ) +
        d (Sym2.mk 1 2) * (v a 1 : ℝ) * (v a 2 : ℝ) = 0 := by
      have ha := hd a
      have hout (s : SymSlot 3) :
          (v a s.out.1 : ℝ) * (v a s.out.2 : ℝ) =
            if s = Sym2.mk 0 0 then (v a 0 : ℝ) * (v a 0 : ℝ)
            else if s = Sym2.mk 1 1 then (v a 1 : ℝ) * (v a 1 : ℝ)
            else if s = Sym2.mk 2 2 then (v a 2 : ℝ) * (v a 2 : ℝ)
            else if s = Sym2.mk 0 1 then (v a 0 : ℝ) * (v a 1 : ℝ)
            else if s = Sym2.mk 0 2 then (v a 0 : ℝ) * (v a 2 : ℝ)
            else (v a 1 : ℝ) * (v a 2 : ℝ) := by
        have hmk : Sym2.mk s.out.1 s.out.2 = s := Sym2.mk_fst_out_snd_out s
        revert hmk
        generalize s.out.1 = p; generalize s.out.2 = q
        fin_cases p <;> fin_cases q <;> intro hmk <;> subst hmk
        · simp
        · simp [show Sym2.mk (0 : Fin 3) 1 ≠ Sym2.mk 0 0 by decide,
            show Sym2.mk (0 : Fin 3) 1 ≠ Sym2.mk 1 1 by decide,
            show Sym2.mk (0 : Fin 3) 1 ≠ Sym2.mk 2 2 by decide]
        · simp [show Sym2.mk (0 : Fin 3) 2 ≠ Sym2.mk 0 0 by decide,
            show Sym2.mk (0 : Fin 3) 2 ≠ Sym2.mk 1 1 by decide,
            show Sym2.mk (0 : Fin 3) 2 ≠ Sym2.mk 2 2 by decide,
            show Sym2.mk (0 : Fin 3) 2 ≠ Sym2.mk 0 1 by decide]
        · rw [Sym2.eq_swap]
          simp [show Sym2.mk (0 : Fin 3) 1 ≠ Sym2.mk 0 0 by decide,
            show Sym2.mk (0 : Fin 3) 1 ≠ Sym2.mk 1 1 by decide,
            show Sym2.mk (0 : Fin 3) 1 ≠ Sym2.mk 2 2 by decide]
          ring
        · simp [show Sym2.mk (1 : Fin 3) 1 ≠ Sym2.mk 0 0 by decide]
        · simp [show Sym2.mk (1 : Fin 3) 2 ≠ Sym2.mk 0 0 by decide,
            show Sym2.mk (1 : Fin 3) 2 ≠ Sym2.mk 1 1 by decide,
            show Sym2.mk (1 : Fin 3) 2 ≠ Sym2.mk 2 2 by decide,
            show Sym2.mk (1 : Fin 3) 2 ≠ Sym2.mk 0 1 by decide,
            show Sym2.mk (1 : Fin 3) 2 ≠ Sym2.mk 0 2 by decide]
        · rw [Sym2.eq_swap]
          simp [show Sym2.mk (0 : Fin 3) 2 ≠ Sym2.mk 0 0 by decide,
            show Sym2.mk (0 : Fin 3) 2 ≠ Sym2.mk 1 1 by decide,
            show Sym2.mk (0 : Fin 3) 2 ≠ Sym2.mk 2 2 by decide,
            show Sym2.mk (0 : Fin 3) 2 ≠ Sym2.mk 0 1 by decide]
          ring
        · rw [Sym2.eq_swap]
          simp [show Sym2.mk (1 : Fin 3) 2 ≠ Sym2.mk 0 0 by decide,
            show Sym2.mk (1 : Fin 3) 2 ≠ Sym2.mk 1 1 by decide,
            show Sym2.mk (1 : Fin 3) 2 ≠ Sym2.mk 2 2 by decide,
            show Sym2.mk (1 : Fin 3) 2 ≠ Sym2.mk 0 1 by decide,
            show Sym2.mk (1 : Fin 3) 2 ≠ Sym2.mk 0 2 by decide]
          ring
        · simp [show Sym2.mk (2 : Fin 3) 2 ≠ Sym2.mk 0 0 by decide,
            show Sym2.mk (2 : Fin 3) 2 ≠ Sym2.mk 1 1 by decide]
      have hlist : (Finset.univ : Finset (SymSlot 3)) =
          {Sym2.mk 0 0, Sym2.mk 1 1, Sym2.mk 2 2, Sym2.mk 0 1, Sym2.mk 0 2, Sym2.mk 1 2} := by
        ext s
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        induction s using Sym2.ind with
        | _ p q => fin_cases p <;> fin_cases q <;> decide
      rw [hlist] at ha
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        show (Sym2.mk (0 : Fin 3) 0) ≠ Sym2.mk 1 1 by decide,
        show (Sym2.mk (0 : Fin 3) 0) ≠ Sym2.mk 2 2 by decide,
        show (Sym2.mk (0 : Fin 3) 0) ≠ Sym2.mk 0 1 by decide,
        show (Sym2.mk (0 : Fin 3) 0) ≠ Sym2.mk 0 2 by decide,
        show (Sym2.mk (0 : Fin 3) 0) ≠ Sym2.mk 1 2 by decide,
        show (Sym2.mk (1 : Fin 3) 1) ≠ Sym2.mk 2 2 by decide,
        show (Sym2.mk (1 : Fin 3) 1) ≠ Sym2.mk 0 1 by decide,
        show (Sym2.mk (1 : Fin 3) 1) ≠ Sym2.mk 0 2 by decide,
        show (Sym2.mk (1 : Fin 3) 1) ≠ Sym2.mk 1 2 by decide,
        show (Sym2.mk (2 : Fin 3) 2) ≠ Sym2.mk 0 1 by decide,
        show (Sym2.mk (2 : Fin 3) 2) ≠ Sym2.mk 0 2 by decide,
        show (Sym2.mk (2 : Fin 3) 2) ≠ Sym2.mk 1 2 by decide,
        show (Sym2.mk (0 : Fin 3) 1) ≠ Sym2.mk 0 2 by decide,
        show (Sym2.mk (0 : Fin 3) 1) ≠ Sym2.mk 1 2 by decide,
        show (Sym2.mk (0 : Fin 3) 2) ≠ Sym2.mk 1 2 by decide,
        or_self, not_false_eq_true] at ha
      have hterm (s : SymSlot 3) :
          d s * (v a s.out.1 : ℝ) * (v a s.out.2 : ℝ) = d s * ((v a s.out.1 : ℝ) * (v a s.out.2 : ℝ)) := by
        ring
      simp_rw [hterm, hout] at ha
      simp only [↓reduceIte,
        show (Sym2.mk (1 : Fin 3) 1) ≠ Sym2.mk 0 0 by decide,
        show (Sym2.mk (2 : Fin 3) 2) ≠ Sym2.mk 0 0 by decide,
        show (Sym2.mk (2 : Fin 3) 2) ≠ Sym2.mk 1 1 by decide,
        show (Sym2.mk (0 : Fin 3) 1) ≠ Sym2.mk 0 0 by decide,
        show (Sym2.mk (0 : Fin 3) 1) ≠ Sym2.mk 1 1 by decide,
        show (Sym2.mk (0 : Fin 3) 1) ≠ Sym2.mk 2 2 by decide,
        show (Sym2.mk (0 : Fin 3) 2) ≠ Sym2.mk 0 0 by decide,
        show (Sym2.mk (0 : Fin 3) 2) ≠ Sym2.mk 1 1 by decide,
        show (Sym2.mk (0 : Fin 3) 2) ≠ Sym2.mk 2 2 by decide,
        show (Sym2.mk (0 : Fin 3) 2) ≠ Sym2.mk 0 1 by decide,
        show (Sym2.mk (1 : Fin 3) 2) ≠ Sym2.mk 0 0 by decide,
        show (Sym2.mk (1 : Fin 3) 2) ≠ Sym2.mk 1 1 by decide,
        show (Sym2.mk (1 : Fin 3) 2) ≠ Sym2.mk 2 2 by decide,
        show (Sym2.mk (1 : Fin 3) 2) ≠ Sym2.mk 0 1 by decide,
        show (Sym2.mk (1 : Fin 3) 2) ≠ Sym2.mk 0 2 by decide] at ha
      linarith
    have e0 := hsplit 0; have e1 := hsplit 1; have e2 := hsplit 2
    have e3 := hsplit 3; have e4 := hsplit 4; have e5 := hsplit 5
    norm_num [v] at e0 e1 e2 e3 e4 e5
    have d00 : d (Sym2.mk 0 0) = 0 := by linarith
    have d11 : d (Sym2.mk 1 1) = 0 := by linarith
    have d22 : d (Sym2.mk 2 2) = 0 := by linarith
    have d01 : d (Sym2.mk 0 1) = 0 := by linarith
    have d02 : d (Sym2.mk 0 2) = 0 := by linarith
    have d12 : d (Sym2.mk 1 2) = 0 := by linarith
    funext s
    induction s using Sym2.ind with
    | _ p q =>
      fin_cases p <;> fin_cases q
      · exact d00
      · exact d01
      · exact d02
      · rw [Sym2.eq_swap]; exact d01
      · exact d11
      · exact d12
      · rw [Sym2.eq_swap]; exact d02
      · rw [Sym2.eq_swap]; exact d12
      · exact d22

/-- Unconditional free flat `n`-torus `Tⁿ → ℝ^{2 n²}` for EVERY `n ≥ 1`, with full
`RegularFlatTorusImmersion` and `TorusPerturbationProperty`. -/
theorem torus_free_flat_perturb {n : ℕ} (hn : 0 < n) :
    ∃ f₀ : Torus n → R (2 * (n * n)),
      RegularFlatTorusImmersion n (2 * (n * n)) f₀ ∧
      TorusPerturbationProperty n (2 * (n * n)) f₀ := by
  let e : Fin n × Fin n ≃ Fin (n * n) := finProdFinEquiv
  let vPair (p : Fin n × Fin n) (k : Fin n) : ℤ :=
    if p.1 = p.2 then if k = p.1 then 1 else 0
    else if p.1.val < p.2.val then (if k = p.1 then 1 else 0) + (if k = p.2 then 1 else 0)
    else (if k = p.2 then 1 else 0) - (if k = p.1 then 1 else 0)
  let v : Fin (n * n) → Fin n → ℤ := fun a => vPair (e.symm a)
  let w : Fin (n * n) → ℝ := fun _ => 1 / (2 * (n : ℝ) - 1)
  have hw_pos : ∀ a, 0 < w a := fun _ => by
    dsimp only [w]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hden : (0 : ℝ) < 2 * (n : ℝ) - 1 := by linarith
    positivity
  refine ⟨multiCircleTorus v w, multiCircleTorus_regular_and_perturb v w hw_pos ?_ ?_ ?_⟩
  · -- Isotropic balance `∑ a, w a * v_a i * v_a j = δ_{ij}`
    intro i j
    rw [← Equiv.sum_comp e]
    simp only [v, Equiv.symm_apply_apply, w]
    have hpull : ∑ p : Fin n × Fin n, (1 / (2 * (n : ℝ) - 1)) * (vPair p i : ℝ) * (vPair p j : ℝ) =
        (1 / (2 * (n : ℝ) - 1)) * ∑ p : Fin n × Fin n, (vPair p i : ℝ) * (vPair p j : ℝ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by ring
    rw [hpull, Fintype.sum_prod_type]
    by_cases hij : i = j
    · subst hij
      have hdiag : ∑ a : Fin n, ∑ b : Fin n, (vPair (a, b) i : ℝ) * (vPair (a, b) i : ℝ) =
          2 * (n : ℝ) - 1 := by
        have hterm (a b : Fin n) : (vPair (a, b) i : ℝ) * (vPair (a, b) i : ℝ) =
            if a = i ∧ b = i then 1
            else if a = i ∧ b ≠ i then 1
            else if a ≠ i ∧ b = i then 1
            else 0 := by
          dsimp only [vPair]
          by_cases ha : a = i <;> by_cases hb : b = i
          · subst ha; subst hb; simp
          · subst ha
            have hne : a ≠ b := Ne.symm hb
            by_cases hlt : a.val < b.val <;> simp [hne, hlt, hb]
          · subst hb
            have hne : a ≠ b := ha
            by_cases hlt : a.val < b.val <;> simp [hne, hlt, Ne.symm hne]
          · have ha' : ¬(i = a) := Ne.symm ha
            have hb' : ¬(i = b) := Ne.symm hb
            by_cases hab : a = b
            · subst hab; simp [ha', ha]
            · by_cases hlt : a.val < b.val <;> simp [hab, hlt, ha', hb', ha, hb]
        simp_rw [hterm]
        have hsum_a (a : Fin n) :
            (∑ b : Fin n, (if a = i ∧ b = i then (1 : ℝ)
              else if a = i ∧ b ≠ i then 1 else if a ≠ i ∧ b = i then 1 else 0)) =
            if a = i then (n : ℝ) else 1 := by
          by_cases ha : a = i
          · subst ha
            have h1 (b : Fin n) : (if a = a ∧ b = a then (1 : ℝ)
                else if a = a ∧ b ≠ a then 1 else if a ≠ a ∧ b = a then 1 else 0) = 1 := by
              by_cases hb : b = a <;> simp [hb]
            rw [Finset.sum_congr rfl fun b _ => h1 b]
            simp
          · simp only [ha, ↓reduceIte, false_and, ne_eq, not_false_eq_true, true_and]
            rw [Finset.sum_eq_single i]
            · simp
            · intro b _ hbi; simp [hbi]
            · intro hi; exact (hi (Finset.mem_univ _)).elim
        simp_rw [hsum_a]
        have hsum_if : (∑ a : Fin n, if a = i then (n : ℝ) else (1 : ℝ)) =
            (n : ℝ) + ((n : ℝ) - 1) := by
          have hsub : (∑ a : Fin n, if a = i then (n : ℝ) else (1 : ℝ)) =
              (∑ a : Fin n, (1 : ℝ)) + ∑ a : Fin n, if a = i then ((n : ℝ) - 1) else 0 := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
          rw [hsub]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        linarith
      rw [hdiag]
      simp only [Torus.flatMetric, ↓reduceIte]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hne : 2 * (n : ℝ) - 1 ≠ 0 := by linarith
      field_simp
    · have hoff : ∑ a : Fin n, ∑ b : Fin n, (vPair (a, b) i : ℝ) * (vPair (a, b) j : ℝ) = 0 := by
        have hterm (a b : Fin n) : (vPair (a, b) i : ℝ) * (vPair (a, b) j : ℝ) =
            if a = i ∧ b = j then (if i.val < j.val then 1 else -1)
            else if a = j ∧ b = i then (if j.val < i.val then 1 else -1)
            else 0 := by
          dsimp only [vPair]
          by_cases ha : a = i
          · subst ha
            by_cases hb : b = j
            · subst hb
              by_cases hlt : a.val < b.val <;> simp [hij, Ne.symm hij, hlt]
            · have hb' : ¬(j = b) := Ne.symm hb
              by_cases hab : a = b
              · subst hab; simp [Ne.symm hij, hb]
              · by_cases hlt : a.val < b.val <;> simp [hab, hlt, hij, Ne.symm hij, hb, hb']
          · by_cases ha2 : a = j
            · subst ha2
              by_cases hb2 : b = i
              · subst hb2
                by_cases hlt : a.val < b.val <;> simp [hij, Ne.symm hij, hlt]
              · have hb2' : ¬(i = b) := Ne.symm hb2
                by_cases hab : a = b
                · subst hab; simp [hij, hb2]
                · by_cases hlt : a.val < b.val <;> simp [hab, hlt, hij, Ne.symm hij, hb2, hb2']
            · have ha' : ¬(i = a) := Ne.symm ha
              have ha2' : ¬(j = a) := Ne.symm ha2
              by_cases hab : a = b
              · subst hab; simp [ha', ha2', ha, ha2]
              · by_cases hbi : b = i
                · subst hbi
                  by_cases hlt : a.val < b.val <;> simp [hab, hlt, ha', ha2', hij, Ne.symm hij, ha2]
                · have hbi' : ¬(i = b) := Ne.symm hbi
                  by_cases hlt : a.val < b.val <;> simp [hab, hlt, ha', hbi', ha, ha2]
        simp_rw [hterm]
        have hpair : (∑ a : Fin n, ∑ b : Fin n,
            if a = i ∧ b = j then (if i.val < j.val then (1 : ℝ) else -1)
            else if a = j ∧ b = i then (if j.val < i.val then 1 else -1)
            else 0) = (if i.val < j.val then (1 : ℝ) else -1) + (if j.val < i.val then 1 else -1) := by
          have h1 : ∀ a : Fin n, (∑ b : Fin n,
              if a = i ∧ b = j then (if i.val < j.val then (1 : ℝ) else -1)
              else if a = j ∧ b = i then (if j.val < i.val then 1 else -1)
              else 0) = if a = i then (if i.val < j.val then 1 else -1)
                else if a = j then (if j.val < i.val then 1 else -1) else 0 := by
            intro a
            by_cases hai : a = i
            · subst hai
              simp only [↓reduceIte, true_and, hij, false_and]
              rw [Finset.sum_eq_single j]
              · simp
              · intro b _ hbj; simp [hbj]
              · intro hj; exact (hj (Finset.mem_univ _)).elim
            · by_cases haj : a = j
              · subst haj
                simp only [hai, ↓reduceIte, false_and, true_and]
                rw [Finset.sum_eq_single i]
                · simp
                · intro b _ hbi; simp [hbi]
                · intro hi; exact (hi (Finset.mem_univ _)).elim
              · simp only [hai, haj, ↓reduceIte, false_and]
                exact Finset.sum_const_zero
          simp_rw [h1]
          rw [← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset (Fin n)))]
          · rw [Finset.sum_pair hij]
            simp [Ne.symm hij]
          · intro a _ ha
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
            simp [ha.1, ha.2]
        rw [hpair]
        rcases lt_trichotomy i.val j.val with hlt | heq | hgt
        · have hnlt : ¬(j.val < i.val) := by omega
          simp [hlt, hnlt]
        · exact (hij (Fin.ext heq)).elim
        · have hnlt : ¬(i.val < j.val) := by omega
          simp [hgt, hnlt]
      rw [hoff, mul_zero]
      simp [Torus.flatMetric, hij]
  · -- Linear spanning of `{v_a}`: test on `(i, i) ↦ e_i`.
    intro c hc
    funext i
    have hi := hc (e (i, i))
    simp only [v, Equiv.symm_apply_apply] at hi
    rw [Finset.sum_eq_single i] at hi
    · simpa [vPair] using hi
    · intro k _ hki; simp [vPair, hki]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · -- Symmetric-square spanning of `{v_a ⊗ v_a}`: first diagonals `(i, i)`, then off-diagonals `(i, j)`.
    intro d hd
    have hdiag (i : Fin n) : d (Sym2.mk i i) = 0 := by
      have hi := hd (e (i, i))
      simp only [v, Equiv.symm_apply_apply] at hi
      rw [Finset.sum_eq_single (Sym2.mk i i)] at hi
      · have hmk : (Sym2.mk i i).out.1 = i ∧ (Sym2.mk i i).out.2 = i := by
          have := Sym2.mk_fst_out_snd_out (Sym2.mk i i)
          rcases Sym2.eq_iff.mp this with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨h1, h2⟩
        simp [vPair, hmk.1, hmk.2] at hi
        exact hi
      · intro s _ hs
        by_cases h1 : s.out.1 = i
        · have h2 : s.out.2 ≠ i := by
            intro h2; apply hs
            rw [← Sym2.mk_fst_out_snd_out s, h1, h2]
          simp [vPair, h1, h2]
        · simp [vPair, h1]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    have hoff {i j : Fin n} (hij : i.val < j.val) : d (Sym2.mk i j) = 0 := by
      have hij_ne : i ≠ j := fun h => by rw [h] at hij; exact lt_irrefl _ hij
      have hij_lt : i < j := Fin.lt_def.mpr hij
      have hv_i : (vPair (i, j) i : ℝ) = 1 := by
        simp [vPair, hij_lt, hij_ne]
      have hv_j : (vPair (i, j) j : ℝ) = 1 := by
        simp [vPair, hij_lt, hij_ne, Ne.symm hij_ne]
      have h1 := hd (e (i, j))
      simp only [v, Equiv.symm_apply_apply] at h1
      rw [Finset.sum_eq_single (Sym2.mk i j)] at h1
      · have hmk := Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out (Sym2.mk i j))
        rcases hmk with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
        · rw [h1', h2', hv_i, hv_j, mul_one, mul_one] at h1; exact h1
        · rw [h1', h2', hv_j, hv_i, mul_one, mul_one] at h1; exact h1
      · intro s _ hs
        by_cases hs1 : s.out.1 = s.out.2
        · have hsmk : s = Sym2.mk s.out.1 s.out.1 := by
            conv_lhs => rw [← Sym2.mk_fst_out_snd_out s, ← hs1]
          rw [hsmk, hdiag, zero_mul, zero_mul]
        · have hnot : ¬((s.out.1 = i ∨ s.out.1 = j) ∧ (s.out.2 = i ∨ s.out.2 = j)) := by
            rintro ⟨h1' | h1', h2' | h2'⟩
            · exact hs1 (h1'.trans h2'.symm)
            · exact hs (by rw [← Sym2.mk_fst_out_snd_out s, h1', h2'])
            · exact hs (by rw [← Sym2.mk_fst_out_snd_out s, h1', h2', Sym2.eq_swap])
            · exact hs1 (h1'.trans h2'.symm)
          by_cases h1' : s.out.1 = i ∨ s.out.1 = j
          · have h2' : s.out.2 ≠ i ∧ s.out.2 ≠ j := by tauto
            simp [vPair, hij_ne, h2'.1, h2'.2]
          · have h1'' : s.out.1 ≠ i ∧ s.out.1 ≠ j := by tauto
            simp [vPair, hij_ne, h1''.1, h1''.2]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    funext s
    induction s using Sym2.ind with
    | _ i j =>
      rcases lt_trichotomy i.val j.val with hlt | heq | hgt
      · exact hoff hlt
      · rw [Fin.ext heq]; exact hdiag j
      · rw [Sym2.eq_swap]; exact hoff hgt

end Gromov.LocalDecomp.TorusPerturb
end
