module
public import reverse_burnett.interactions
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
@[expose] public section
noncomputable section

/-!
# Continuum-of-Points Stability and Uniform Lacunary Separation

This module upgrades `Wave3.Burnett.selection` and `finite_interactions` from fixed finite
sample points to arbitrary compact domains `S` (continuum of spacetime points):

1. `selection_margin` & `finite_interactions_margin`: grid-counting selection with arbitrary
   prescribed quantitative lower margin `μ > 0`.
2. `exists_eps_net` & `compact_net_selection`: compactness-based finite `ε`-net discretization
   with explicit Lipschitz/oscillation perturbation bounds, yielding a single weight assignment
   valid simultaneously at every point `x ∈ S`.
3. `local_ball_continuum_selection`: on a small metric ball `Metric.closedBall x₀ r`, a single
   weight assignment in `[d, d (2 |J| + 1)]` (linear in test count `|J|`) separates all tests
   uniformly across the entire ball.
4. `lacunary_linear_lower` & `lacunary_null_quadratic_lower`: Huneau–Luk successive domination
   (`w(k+1) ≥ R * w(k)`) with lacunary ratio `R` completely independent of the beam count `N`,
   separating all linear and multi-beam null-quadratic combinations simultaneously.
5. `compact_continuum_lacunary_selection`: for arbitrary compact topological spaces `S` and
   continuous nondegenerate covector/bilinear families, compactness extracts uniform `δ > 0`
   and `M ≥ 0` and produces a single explicit geometric weight assignment `w a = w₀ * R ^ a`
   separating all linear and multi-beam null-quadratic tests at every point `x ∈ S`.
-/

namespace Wave3.Burnett

open Function Filter Topology Set

/-! ### 1. Scaled grid-counting selection with arbitrary margin `μ > 0` -/

lemma pivot_div_const {I : Type} [DecidableEq I] {f g : Weights I → ℝ} {i : I}
    (hp : Pivot f i g) (μ : ℝ) :
    Pivot (fun w => f w / μ) i (fun w => g w / μ) := by
  intro w t
  have h := hp w t
  have hdiv : (f (update w i t) - f w) / μ = ((t - w i) * g w) / μ := congrArg (· / μ) h
  simpa [sub_div, mul_div_assoc] using hdiv

lemma separated_div_const {I : Type} [DecidableEq I] {δ μ : ℝ} (hμ : 0 < μ)
    {f : Weights I → ℝ} (hf : Separated δ f) :
    Separated (δ / μ) (fun w => f w / μ) := by
  obtain ⟨i, g, hp, hrest⟩ := hf
  refine ⟨i, fun w => g w / μ, pivot_div_const hp μ, ?_⟩
  rcases hrest with hg | ⟨j, h, hq, hh⟩
  · left
    intro w
    rw [abs_div, abs_of_pos hμ]
    exact div_le_div_of_nonneg_right (hg w) hμ.le
  · right
    refine ⟨j, fun w => h w / μ, pivot_div_const hq μ, fun w => ?_⟩
    rw [abs_div, abs_of_pos hμ]
    exact div_le_div_of_nonneg_right (hh w) hμ.le

/-- Grid-counting beam-weight selection with an arbitrary prescribed quantitative margin `μ > 0`. -/
theorem selection_margin {I J : Type} [DecidableEq I] [Fintype I] [Fintype J]
    {δ d μ : ℝ} (hδ : 0 < δ) (hμ : 0 < μ) (hd : 1 ≤ d) (gap : 4 * μ < d * δ)
    (F : J → Weights I → ℝ) (hf : ∀ j, Separated δ (F j)) :
    ∃ w : Weights I, (∀ i, d ≤ w i ∧ w i ≤ d * (2 * Fintype.card J + 1)) ∧
      ∀ j, μ < |F j w| := by
  have hδ' : 0 < δ / μ := div_pos hδ hμ
  have hgap' : 4 < d * (δ / μ) := by
    rw [← mul_div_assoc, lt_div_iff₀ hμ]
    exact gap
  obtain ⟨w, hbox, hval⟩ := selection I J (δ / μ) d hδ' hd hgap'
    (fun j x => F j x / μ) (fun j => separated_div_const hμ (hf j))
  refine ⟨w, hbox, fun j => ?_⟩
  have hj := hval j
  rw [abs_div, abs_of_pos hμ, one_lt_div hμ] at hj
  exact hj

/-- Interaction-form version of `selection_margin` with arbitrary quantitative margin `μ > 0`. -/
theorem finite_interactions_margin {I J E : Type} [DecidableEq I] [Fintype I] [Fintype J]
    [AddCommGroup E] [Module ℝ E] {δ d μ : ℝ}
    (hδ : 0 < δ) (hμ : 0 < μ) (hd : 1 ≤ d) (gap : 4 * μ < d * δ)
    (F : J → Weights I → ℝ) (hf : ∀ j, Interaction (E := E) δ (F j)) :
    ∃ w : Weights I, (∀ i, d ≤ w i ∧ w i ≤ d * (2 * Fintype.card J + 1)) ∧
      ∀ j, μ < |F j w| :=
  selection_margin hδ hμ hd gap F fun j => (hf j).sep

/-! ### 2. Compact `ε`-net discretization and Lipschitz continuum stability -/

/-- Every compact set `S` in a pseudometric space admits a finite `ε`-net `P ⊆ S`. -/
theorem exists_eps_net {K : Type*} [PseudoMetricSpace K] {S : Set K}
    (hS : IsCompact S) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Finset K, (∀ p ∈ P, p ∈ S) ∧ ∀ x ∈ S, ∃ p ∈ P, dist x p < ε := by
  classical
  have hcov : S ⊆ ⋃ p ∈ S, Metric.ball p ε := fun x hx =>
    Set.mem_biUnion hx (Metric.mem_ball_self hε)
  obtain ⟨P, hPS, hPfin, hsub⟩ :=
    hS.elim_finite_subcover_image (fun p _ => Metric.isOpen_ball) hcov
  refine ⟨hPfin.toFinset, fun p hp => hPS (hPfin.mem_toFinset.mp hp), fun x hx => ?_⟩
  obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.mp (hsub hx)
  exact ⟨p, hPfin.mem_toFinset.mpr hp, Metric.mem_ball.mp hxp⟩

/-- Quantitative `ε`-net selection over a compact set `S`: given a finite `ε`-net `P ⊆ S` and
uniform oscillation control `|F j x w - F j p w| ≤ μ - γ` on the resulting weight box, a SINGLE
weight assignment `w` satisfies `γ < |F j x w|` simultaneously at every point `x ∈ S`. -/
theorem compact_net_selection {K : Type} [PseudoMetricSpace K]
    {I J : Type} [DecidableEq I] [Fintype I] [Fintype J]
    {S : Set K} {P : Finset K} {ε δ d μ γ : ℝ}
    (hnet : ∀ x ∈ S, ∃ p ∈ P, dist x p < ε)
    (hδ : 0 < δ) (hμ : 0 < μ) (hd : 1 ≤ d) (gap : 4 * μ < d * δ)
    (F : J → K → Weights I → ℝ)
    (hsep : ∀ j, ∀ p ∈ P, Separated δ (F j p))
    (hstab : ∀ w : Weights I,
      (∀ i, d ≤ w i ∧ w i ≤ d * (2 * (Fintype.card J * P.card) + 1)) →
      ∀ j x, x ∈ S → ∀ p ∈ P, dist x p < ε → |F j x w - F j p w| ≤ μ - γ) :
    ∃ w : Weights I,
      (∀ i, d ≤ w i ∧ w i ≤ d * (2 * (Fintype.card J * P.card) + 1)) ∧
      ∀ x ∈ S, ∀ j : J, γ < |F j x w| := by
  let J' := J × {p : K // p ∈ P}
  have hcard : Fintype.card J' = Fintype.card J * P.card := by
    simp [J', Fintype.card_prod, Fintype.card_coe]
  obtain ⟨w, hbox, hval⟩ := selection_margin (J := J') hδ hμ hd gap
    (fun jp w => F jp.1 jp.2.1 w) (fun jp => hsep jp.1 jp.2.1 jp.2.2)
  rw [hcard] at hbox
  push_cast at hbox
  refine ⟨w, hbox, fun x hx j => ?_⟩
  obtain ⟨p, hp, hdist⟩ := hnet x hx
  have hp_val : μ < |F j p w| := hval (j, ⟨p, hp⟩)
  have hosc : |F j x w - F j p w| ≤ μ - γ := hstab w hbox j x hx p hp hdist
  have htri : |F j p w| ≤ |F j x w| + |F j x w - F j p w| := by
    have := abs_sub_abs_le_abs_sub (F j p w) (F j x w)
    rw [abs_sub_comm] at this
    linarith
  linarith

/-- Local continuum-of-points stability on a metric ball `closedBall x₀ r` with polynomial-in-`|J|`
weight bound `[d, d (2 |J| + 1)]`: a single weight assignment separates all tests uniformly on
the entire closed ball whenever `L * r ≤ μ - γ`. -/
theorem local_ball_continuum_selection {K : Type*} [PseudoMetricSpace K]
    {I J : Type} [DecidableEq I] [Fintype I] [Fintype J]
    {x₀ : K} {r L δ d μ γ : ℝ}
    (hδ : 0 < δ) (hμ : 0 < μ) (hd : 1 ≤ d) (gap : 4 * μ < d * δ)
    (F : J → K → Weights I → ℝ)
    (hsep : ∀ j, Separated δ (F j x₀))
    (hlip : ∀ w : Weights I, (∀ i, d ≤ w i ∧ w i ≤ d * (2 * Fintype.card J + 1)) →
      ∀ j, ∀ x ∈ Metric.closedBall x₀ r, |F j x w - F j x₀ w| ≤ L * dist x x₀)
    (hr : 0 ≤ L) (hsmall : L * r ≤ μ - γ) :
    ∃ w : Weights I, (∀ i, d ≤ w i ∧ w i ≤ d * (2 * Fintype.card J + 1)) ∧
      ∀ x ∈ Metric.closedBall x₀ r, ∀ j : J, γ < |F j x w| := by
  obtain ⟨w, hbox, hval⟩ := selection_margin hδ hμ hd gap (fun j => F j x₀) hsep
  refine ⟨w, hbox, fun x hx j => ?_⟩
  have h0 : μ < |F j x₀ w| := hval j
  have hd_le : dist x x₀ ≤ r := Metric.mem_closedBall.mp hx
  have hosc : |F j x w - F j x₀ w| ≤ μ - γ :=
    (hlip w hbox j x hx).trans ((mul_le_mul_of_nonneg_left hd_le hr).trans hsmall)
  have htri : |F j x₀ w| ≤ |F j x w| + |F j x w - F j x₀ w| := by
    have := abs_sub_abs_le_abs_sub (F j x₀ w) (F j x w)
    rw [abs_sub_comm] at this
    linarith
  linarith

/-! ### 3. Huneau–Luk Lacunary Successive Domination (Uniform in Beam Count `N`) -/

/-- A weight vector `w : Fin N → ℝ` is `R`-lacunary if it is positive and satisfies the
successive-domination recursion `R * w(k) ≤ w(k + 1)` (cf. Huneau–Luk, Lemma 4.16 / (4.27)). -/
def IsLacunary {N : ℕ} (R : ℝ) (w : Fin N → ℝ) : Prop :=
  (∀ a, 0 < w a) ∧ ∀ (k : ℕ) (hk : k + 1 < N), R * w ⟨k, Nat.lt_of_succ_lt hk⟩ ≤ w ⟨k + 1, hk⟩

/-- The canonical geometric lacunary weight sequence `w_a = w₀ * R ^ a`. -/
def geomWeights (N : ℕ) (w₀ R : ℝ) : Fin N → ℝ := fun a => w₀ * R ^ (a : ℕ)

lemma geomWeights_isLacunary {N : ℕ} {w₀ R : ℝ} (hw₀ : 0 < w₀) (hR : 0 < R) :
    IsLacunary R (geomWeights N w₀ R) := by
  refine ⟨fun a => mul_pos hw₀ (pow_pos hR a.val), fun k hk => ?_⟩
  simp only [geomWeights, pow_succ]
  linarith

lemma lacunary_step_le {N : ℕ} {R : ℝ} {w : Fin N → ℝ}
    (hw : IsLacunary R w) (hR : 1 ≤ R) {p m : Fin N} (hpm : p < m) :
    R * w p ≤ w m := by
  obtain ⟨hpos, hstep⟩ := hw
  have hgen : ∀ (d : ℕ) (hd : p.val + d + 1 < N),
      R * w p ≤ w ⟨p.val + d + 1, hd⟩ := by
    intro d
    induction d with
    | zero =>
      intro hd
      simpa using hstep p.val hd
    | succ d ih =>
      intro hd
      have hprev := ih (by omega)
      have hnext := hstep (p.val + d + 1) hd
      have h1 : w ⟨p.val + d + 1, by omega⟩ ≤ R * w ⟨p.val + d + 1, by omega⟩ :=
        le_mul_of_one_le_left (hpos _).le hR
      exact hprev.trans (h1.trans hnext)
  have hd : m.val = p.val + (m.val - p.val - 1) + 1 := by omega
  have hlt : p.val + (m.val - p.val - 1) + 1 < N := by omega
  have hres := hgen (m.val - p.val - 1) hlt
  have hfin : (⟨p.val + (m.val - p.val - 1) + 1, hlt⟩ : Fin N) = m := Fin.ext hd.symm
  rwa [hfin] at hres

lemma lacunary_sum_lt_le {N : ℕ} {R : ℝ} {w : Fin N → ℝ}
    (hw : IsLacunary R w) (hR : 1 < R) (m : Fin N) :
    ∑ a ∈ Finset.univ.filter (fun a : Fin N => a < m), w a ≤ w m / (R - 1) := by
  obtain ⟨hpos, hstep⟩ := hw
  have hR1 : 0 < R - 1 := sub_pos.mpr hR
  suffices ∀ (k : ℕ) (hk : k < N),
      ∑ a ∈ Finset.univ.filter (fun a : Fin N => a.val < k), w a ≤ w ⟨k, hk⟩ / (R - 1) by
    exact this m.val m.isLt
  intro k
  induction k with
  | zero =>
    intro hk
    have hemp : Finset.univ.filter (fun a : Fin N => a.val < 0) = ∅ := by
      ext a; simp
    rw [hemp, Finset.sum_empty]
    exact div_nonneg (hpos _).le hR1.le
  | succ k ih =>
    intro hk
    have hk' : k < N := Nat.lt_of_succ_lt hk
    let pk : Fin N := ⟨k, hk'⟩
    have hsplit : Finset.univ.filter (fun a : Fin N => a.val < k + 1) =
        insert pk (Finset.univ.filter (fun a : Fin N => a.val < k)) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, pk]
      omega
    have hnotmem : pk ∉ Finset.univ.filter (fun a : Fin N => a.val < k) := by
      simp [pk]
    rw [hsplit, Finset.sum_insert hnotmem]
    have hih := ih hk'
    have hst := hstep k hk
    have hcomb : w pk + w pk / (R - 1) = R * w pk / (R - 1) := by
      field_simp [hR1.ne']
      ring
    calc
      w pk + ∑ a ∈ Finset.univ.filter (fun a : Fin N => a.val < k), w a
        ≤ w pk + w pk / (R - 1) := add_le_add le_rfl hih
      _ = R * w pk / (R - 1) := hcomb
      _ ≤ w ⟨k + 1, hk⟩ / (R - 1) := div_le_div_of_nonneg_right hst hR1.le

lemma lacunary_sum_le_le {N : ℕ} {R : ℝ} {w : Fin N → ℝ}
    (hw : IsLacunary R w) (hR : 1 < R) (p : Fin N) :
    ∑ a ∈ Finset.univ.filter (fun a : Fin N => a ≤ p), w a ≤ R / (R - 1) * w p := by
  have hR1 : 0 < R - 1 := sub_pos.mpr hR
  have hsplit : Finset.univ.filter (fun a : Fin N => a ≤ p) =
      insert p (Finset.univ.filter (fun a : Fin N => a < p)) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    exact le_iff_eq_or_lt
  have hnotmem : p ∉ Finset.univ.filter (fun a : Fin N => a < p) := by simp
  rw [hsplit, Finset.sum_insert hnotmem]
  have hlt := lacunary_sum_lt_le hw hR p
  have hcomb : w p + w p / (R - 1) = R / (R - 1) * w p := by
    field_simp [hR1.ne']
    ring
  linarith

/-- Lacunary lower bound for any linear beam combination `∑ c_a w_a v_a` with top active index `m`:
the required ratio `R ≥ 1 + 2 C M / δ` is **completely independent of the beam count `N`**. -/
theorem lacunary_linear_lower {N : ℕ} {R δ M C : ℝ} {w c v : Fin N → ℝ} {m : Fin N}
    (hw : IsLacunary R w) (hR : 1 < R) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (htop : ∀ a, m < a → c a = 0)
    (hcm : 1 ≤ |c m|) (hc : ∀ a, |c a| ≤ C)
    (hvm : δ ≤ |v m|) (hv : ∀ a, |v a| ≤ M)
    (hgap : 2 * C * M ≤ (R - 1) * δ) :
    (δ / 2) * w m ≤ |∑ a : Fin N, c a * w a * v a| := by
  have hR1 : 0 < R - 1 := sub_pos.mpr hR
  have hwm : 0 < w m := hw.1 m
  let Slt := Finset.univ.filter (fun a : Fin N => a < m)
  have hsum_eq : ∑ a : Fin N, c a * w a * v a =
      c m * w m * v m + ∑ a ∈ Slt, c a * w a * v a := by
    have hsub : ∑ a : Fin N, c a * w a * v a =
        ∑ a ∈ insert m Slt, c a * w a * v a := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha => ?_
      have hgt : m < a := by
        simp only [Finset.mem_insert, Slt, Finset.mem_filter, Finset.mem_univ, true_and,
          not_or, not_lt] at ha
        exact lt_of_le_of_ne ha.2 (Ne.symm ha.1)
      simp [htop a hgt]
    rw [hsub, Finset.sum_insert (by simp [Slt])]
  rw [hsum_eq]
  have hlead : δ * w m ≤ |c m * w m * v m| := by
    rw [abs_mul, abs_mul, abs_of_pos hwm]
    have hδ0 : 0 ≤ δ := by nlinarith [mul_nonneg hC hM]
    calc
      δ * w m = 1 * w m * δ := by ring
      _ ≤ |c m| * w m * |v m| := by
        have h1 : 1 * w m ≤ |c m| * w m := mul_le_mul_of_nonneg_right hcm hwm.le
        have h2 : |c m| * w m * δ ≤ |c m| * w m * |v m| :=
          mul_le_mul_of_nonneg_left hvm (by positivity)
        have h3 : 1 * w m * δ ≤ |c m| * w m * δ := mul_le_mul_of_nonneg_right h1 hδ0
        exact h3.trans h2
  have herr : |∑ a ∈ Slt, c a * w a * v a| ≤ C * M * (w m / (R - 1)) := by
    calc
      |∑ a ∈ Slt, c a * w a * v a|
        ≤ ∑ a ∈ Slt, |c a * w a * v a| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a ∈ Slt, (C * M) * w a := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [abs_mul, abs_mul, abs_of_pos (hw.1 a)]
        have h1 : |c a| * |v a| ≤ C * M :=
          mul_le_mul (hc a) (hv a) (abs_nonneg _) hC
        have h2 : |c a| * w a * |v a| = (|c a| * |v a|) * w a := by ring
        rw [h2]
        exact mul_le_mul_of_nonneg_right h1 (hw.1 a).le
      _ = C * M * ∑ a ∈ Slt, w a := by rw [← Finset.mul_sum]
      _ ≤ C * M * (w m / (R - 1)) :=
        mul_le_mul_of_nonneg_left (lacunary_sum_lt_le hw hR m) (mul_nonneg hC hM)
  have herr2 : C * M * (w m / (R - 1)) ≤ (δ / 2) * w m := by
    have hcm_div : C * M / (R - 1) ≤ δ / 2 := by
      rw [div_le_div_iff₀ hR1 (by norm_num : (0 : ℝ) < 2)]
      linarith
    calc
      C * M * (w m / (R - 1)) = (C * M / (R - 1)) * w m := by ring
      _ ≤ (δ / 2) * w m := mul_le_mul_of_nonneg_right hcm_div hwm.le
  have htri : |c m * w m * v m| - |∑ a ∈ Slt, c a * w a * v a| ≤
      |c m * w m * v m + ∑ a ∈ Slt, c a * w a * v a| := by
    have := abs_sub_abs_le_abs_sub (c m * w m * v m) (-(∑ a ∈ Slt, c a * w a * v a))
    rw [abs_neg, sub_neg_eq_add] at this
    exact this
  linarith

/-- Lacunary lower bound for any null-quadratic interaction `∑_{a,b} c_a c_b w_a w_b B(a,b)`
with top two active indices `p < m` and `B m m = 0`: the required ratio
`R ≥ max 2 (1 + 8 C² M / δ)` is **completely independent of the beam count `N`**. -/
theorem lacunary_null_quadratic_lower {N : ℕ} {R δ M C : ℝ} {w c : Fin N → ℝ}
    {B : Fin N → Fin N → ℝ} {p m : Fin N}
    (hw : IsLacunary R w) (hR : 2 ≤ R) (hC : 0 ≤ C) (hM : 0 ≤ M) (hδ : 0 < δ)
    (hpm : p < m)
    (htop : ∀ a, m < a → c a = 0)
    (hmid : ∀ a, p < a → a < m → c a = 0)
    (hcm : 1 ≤ |c m|) (hcp : 1 ≤ |c p|) (hc : ∀ a, |c a| ≤ C)
    (hnull : B m m = 0)
    (hcross : δ ≤ |B m p + B p m|)
    (hB : ∀ a b, |B a b| ≤ M)
    (hgap : 8 * C ^ 2 * M ≤ (R - 1) * δ) :
    (δ / 2) * (w m * w p) ≤ |∑ a : Fin N, ∑ b : Fin N, c a * c b * w a * w b * B a b| := by
  have hR1_gt : 1 < R := by linarith
  have hR1 : 0 < R - 1 := by linarith
  have hwm : 0 < w m := hw.1 m
  have hwp : 0 < w p := hw.1 p
  let Sle := Finset.univ.filter (fun a : Fin N => a ≤ p)
  let Slt := Finset.univ.filter (fun a : Fin N => a < p)
  let T : Fin N → Fin N → ℝ := fun a b => c a * c b * w a * w b * B a b
  have hactive : ∀ a : Fin N, a ∉ insert m Sle → c a = 0 := by
    intro a ha
    simp only [Finset.mem_insert, Sle, Finset.mem_filter, Finset.mem_univ, true_and,
      not_or, not_le] at ha
    rcases lt_or_gt_of_ne ha.1 with hlt | hgt
    · exact hmid a ha.2 hlt
    · exact htop a hgt
  have hm_not_Sle : m ∉ Sle := by
    simp only [Sle, Finset.mem_filter, Finset.mem_univ, true_and, not_le]
    exact hpm
  have hp_not_Slt : p ∉ Slt := by simp [Slt]
  have hSle_eq : Sle = insert p Slt := by
    ext a
    simp only [Sle, Slt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    exact le_iff_eq_or_lt
  have hrow_eq : ∀ a : Fin N, ∑ b : Fin N, T a b = T a m + ∑ b ∈ Sle, T a b := by
    intro a
    have hsub : ∑ b : Fin N, T a b = ∑ b ∈ insert m Sle, T a b := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun b _ hb => ?_
      simp [T, hactive b hb]
    rw [hsub, Finset.sum_insert hm_not_Sle]
  have hdecomp : ∑ a : Fin N, ∑ b : Fin N, T a b =
      (T m p + T p m) + (∑ a ∈ Slt, (T m a + T a m)) + ∑ a ∈ Sle, ∑ b ∈ Sle, T a b := by
    have houter : ∑ a : Fin N, (∑ b : Fin N, T a b) =
        ∑ a ∈ insert m Sle, (∑ b : Fin N, T a b) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha => ?_
      refine Finset.sum_eq_zero fun b _ => ?_
      simp [T, hactive a ha]
    rw [houter, Finset.sum_insert hm_not_Sle]
    simp_rw [hrow_eq]
    rw [Finset.sum_add_distrib]
    have hTmm : T m m = 0 := by simp [T, hnull]
    rw [hTmm, zero_add]
    have hm_split : ∑ b ∈ Sle, T m b = T m p + ∑ b ∈ Slt, T m b := by
      rw [hSle_eq, Finset.sum_insert hp_not_Slt]
    have hcol_split : ∑ a ∈ Sle, T a m = T p m + ∑ a ∈ Slt, T a m := by
      rw [hSle_eq, Finset.sum_insert hp_not_Slt]
    rw [hm_split, hcol_split, Finset.sum_add_distrib]
    ring
  change (δ / 2) * (w m * w p) ≤ |∑ a : Fin N, ∑ b : Fin N, T a b|
  rw [hdecomp]
  -- Leading term: T m p + T p m = c m * c p * w m * w p * (B m p + B p m)
  have hlead_eq : T m p + T p m = c m * c p * (w m * w p) * (B m p + B p m) := by
    simp only [T]; ring
  have hlead : δ * (w m * w p) ≤ |T m p + T p m| := by
    rw [hlead_eq, abs_mul, abs_mul, abs_mul, abs_of_pos (mul_pos hwm hwp)]
    have h1 : 1 ≤ |c m| * |c p| := one_le_mul_of_one_le_of_one_le hcm hcp
    have h2 : 1 * (w m * w p) * δ ≤ |c m| * |c p| * (w m * w p) * |B m p + B p m| := by
      calc
        1 * (w m * w p) * δ ≤ (|c m| * |c p|) * (w m * w p) * δ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (mul_pos hwm hwp).le) hδ.le
        _ ≤ |c m| * |c p| * (w m * w p) * |B m p + B p m| :=
          mul_le_mul_of_nonneg_left hcross (by positivity)
    linarith
  -- Error 1: cross terms (m, a) + (a, m) for a < p
  have herr1 : |∑ a ∈ Slt, (T m a + T a m)| ≤ 2 * C ^ 2 * M * (w m * w p) / (R - 1) := by
    calc
      |∑ a ∈ Slt, (T m a + T a m)|
        ≤ ∑ a ∈ Slt, |T m a + T a m| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a ∈ Slt, (2 * C ^ 2 * M * w m) * w a := by
        refine Finset.sum_le_sum fun a _ => ?_
        have hfac : T m a + T a m = c m * c a * w m * w a * (B m a + B a m) := by
          simp only [T]; ring
        rw [hfac, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hwm, abs_of_pos (hw.1 a)]
        have hcc : |c m| * |c a| ≤ C ^ 2 := by
          rw [sq]; exact mul_le_mul (hc m) (hc a) (abs_nonneg _) hC
        have hbb : |B m a + B a m| ≤ 2 * M := by
          calc
            |B m a + B a m| ≤ |B m a| + |B a m| := abs_add_le _ _
            _ ≤ M + M := add_le_add (hB m a) (hB a m)
            _ = 2 * M := by ring
        have hprod : (|c m| * |c a|) * |B m a + B a m| ≤ C ^ 2 * (2 * M) :=
          mul_le_mul hcc hbb (abs_nonneg _) (sq_nonneg C)
        have hrew : |c m| * |c a| * w m * w a * |B m a + B a m| =
            (|c m| * |c a| * |B m a + B a m|) * (w m * w a) := by ring
        rw [hrew]
        calc
          (|c m| * |c a| * |B m a + B a m|) * (w m * w a)
            ≤ (C ^ 2 * (2 * M)) * (w m * w a) :=
              mul_le_mul_of_nonneg_right hprod (mul_pos hwm (hw.1 a)).le
          _ = (2 * C ^ 2 * M * w m) * w a := by ring
      _ = (2 * C ^ 2 * M * w m) * ∑ a ∈ Slt, w a := by rw [← Finset.mul_sum]
      _ ≤ (2 * C ^ 2 * M * w m) * (w p / (R - 1)) :=
        mul_le_mul_of_nonneg_left (lacunary_sum_lt_le hw hR1_gt p) (by positivity)
      _ = 2 * C ^ 2 * M * (w m * w p) / (R - 1) := by ring
  -- Error 2: lower block (a, b) with a ≤ p, b ≤ p
  have hsum_sq : (∑ a ∈ Sle, w a) ^ 2 ≤ 2 / (R - 1) * (w m * w p) := by
    have hle := lacunary_sum_le_le hw hR1_gt p
    have hnonneg : 0 ≤ ∑ a ∈ Sle, w a := Finset.sum_nonneg fun a _ => (hw.1 a).le
    have hsq1 : (∑ a ∈ Sle, w a) ^ 2 ≤ (R / (R - 1) * w p) ^ 2 :=
      pow_le_pow_left₀ hnonneg hle 2
    have hstep_pm : R * w p ≤ w m := lacunary_step_le hw (by linarith) hpm
    have hR_le : R / (R - 1) ^ 2 ≤ 2 / (R - 1) := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hR1) hR1]
      nlinarith
    calc
      (∑ a ∈ Sle, w a) ^ 2 ≤ (R / (R - 1) * w p) ^ 2 := hsq1
      _ = (R / (R - 1) ^ 2) * ((R * w p) * w p) := by field_simp [hR1.ne']
      _ ≤ (R / (R - 1) ^ 2) * (w m * w p) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hstep_pm hwp.le) (by positivity)
      _ ≤ (2 / (R - 1)) * (w m * w p) :=
        mul_le_mul_of_nonneg_right hR_le (mul_pos hwm hwp).le
  have herr2 : |∑ a ∈ Sle, ∑ b ∈ Sle, T a b| ≤ 2 * C ^ 2 * M * (w m * w p) / (R - 1) := by
    calc
      |∑ a ∈ Sle, ∑ b ∈ Sle, T a b|
        ≤ ∑ a ∈ Sle, |∑ b ∈ Sle, T a b| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a ∈ Sle, ∑ b ∈ Sle, |T a b| :=
        Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a ∈ Sle, ∑ b ∈ Sle, (C ^ 2 * M) * (w a * w b) := by
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
        simp only [T, abs_mul, abs_of_pos (hw.1 a), abs_of_pos (hw.1 b)]
        have hcc : |c a| * |c b| ≤ C ^ 2 := by
          rw [sq]; exact mul_le_mul (hc a) (hc b) (abs_nonneg _) hC
        have hccb : |c a| * |c b| * |B a b| ≤ C ^ 2 * M :=
          mul_le_mul hcc (hB a b) (abs_nonneg _) (sq_nonneg C)
        have hrew : |c a| * |c b| * w a * w b * |B a b| =
            (|c a| * |c b| * |B a b|) * (w a * w b) := by ring
        rw [hrew]
        exact mul_le_mul_of_nonneg_right hccb (mul_pos (hw.1 a) (hw.1 b)).le
      _ = C ^ 2 * M * (∑ a ∈ Sle, w a) ^ 2 := by
        rw [pow_two (∑ a ∈ Sle, w a), Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
      _ ≤ C ^ 2 * M * (2 / (R - 1) * (w m * w p)) :=
        mul_le_mul_of_nonneg_left hsum_sq (by positivity)
      _ = 2 * C ^ 2 * M * (w m * w p) / (R - 1) := by ring
  -- Combine leading term and both errors
  have herr_tot : |∑ a ∈ Slt, (T m a + T a m)| + |∑ a ∈ Sle, ∑ b ∈ Sle, T a b| ≤
      (δ / 2) * (w m * w p) := by
    have hcoeff : 4 * C ^ 2 * M / (R - 1) ≤ δ / 2 := by
      rw [div_le_div_iff₀ hR1 (by norm_num : (0 : ℝ) < 2)]
      linarith
    calc
      |∑ a ∈ Slt, (T m a + T a m)| + |∑ a ∈ Sle, ∑ b ∈ Sle, T a b|
        ≤ 2 * C ^ 2 * M * (w m * w p) / (R - 1) + 2 * C ^ 2 * M * (w m * w p) / (R - 1) :=
          add_le_add herr1 herr2
      _ = (4 * C ^ 2 * M / (R - 1)) * (w m * w p) := by ring
      _ ≤ (δ / 2) * (w m * w p) :=
        mul_le_mul_of_nonneg_right hcoeff (mul_pos hwm hwp).le
  have htri : |T m p + T p m| - |∑ a ∈ Slt, (T m a + T a m) + ∑ a ∈ Sle, ∑ b ∈ Sle, T a b| ≤
      |(T m p + T p m) + (∑ a ∈ Slt, (T m a + T a m) + ∑ a ∈ Sle, ∑ b ∈ Sle, T a b)| := by
    have := abs_sub_abs_le_abs_sub (T m p + T p m)
      (-(∑ a ∈ Slt, (T m a + T a m) + ∑ a ∈ Sle, ∑ b ∈ Sle, T a b))
    rw [abs_neg, sub_neg_eq_add] at this
    exact this
  have hadd_assoc : (T m p + T p m) + (∑ a ∈ Slt, (T m a + T a m)) +
      ∑ a ∈ Sle, ∑ b ∈ Sle, T a b =
      (T m p + T p m) + (∑ a ∈ Slt, (T m a + T a m) + ∑ a ∈ Sle, ∑ b ∈ Sle, T a b) := by ring
  rw [hadd_assoc]
  have herr_add := abs_add_le (∑ a ∈ Slt, (T m a + T a m)) (∑ a ∈ Sle, ∑ b ∈ Sle, T a b)
  linarith

/-! ### 4. Compact-Domain Continuum Separation via Lacunary Weights -/

private lemma compact_pos_min_of_finset {K ι : Type*} [TopologicalSpace K]
    {S : Set K} (hS : IsCompact S) (hne : S.Nonempty)
    (T : Finset ι) (f : ι → K → ℝ)
    (hcont : ∀ i ∈ T, ContinuousOn (f i) S)
    (hpos : ∀ i ∈ T, ∀ x ∈ S, 0 < f i x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i ∈ T, ∀ x ∈ S, δ ≤ f i x := by
  classical
  induction T using Finset.induction with
  | empty =>
    exact ⟨1, one_pos, fun _ hi => (Finset.notMem_empty _ hi).elim⟩
  | insert i s hi ih =>
    obtain ⟨δ₁, hδ₁, hle₁⟩ := ih
      (fun j hj => hcont j (Finset.mem_insert_of_mem hj))
      (fun j hj => hpos j (Finset.mem_insert_of_mem hj))
    obtain ⟨x₀, hx₀, hmin⟩ := hS.exists_isMinOn hne (hcont i (Finset.mem_insert_self i s))
    have hfx₀ : 0 < f i x₀ := hpos i (Finset.mem_insert_self i s) x₀ hx₀
    refine ⟨min δ₁ (f i x₀), lt_min hδ₁ hfx₀, fun j hj x hx => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hjs
    · exact (min_le_right _ _).trans (hmin hx)
    · exact (min_le_left _ _).trans (hle₁ j hjs x hx)

private lemma compact_nonneg_max_of_finset {K ι : Type*} [TopologicalSpace K]
    {S : Set K} (hS : IsCompact S)
    (T : Finset ι) (f : ι → K → ℝ)
    (hcont : ∀ i ∈ T, ContinuousOn (f i) S) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ i ∈ T, ∀ x ∈ S, f i x ≤ M := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, le_rfl, fun _ _ _ hx => hx.elim⟩
  induction T using Finset.induction with
  | empty =>
    exact ⟨0, le_rfl, fun _ hi => (Finset.notMem_empty _ hi).elim⟩
  | insert i s hi ih =>
    obtain ⟨M₁, hM₁, hle₁⟩ := ih (fun j hj => hcont j (Finset.mem_insert_of_mem hj))
    obtain ⟨x₀, _, hmax⟩ := hS.exists_isMaxOn hne (hcont i (Finset.mem_insert_self i s))
    refine ⟨max M₁ (f i x₀), le_max_of_le_left hM₁, fun j hj x hx => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hjs
    · exact (hmax hx).trans (le_max_right _ _)
    · exact (hle₁ j hjs x hx).trans (le_max_left _ _)

/-- **Full Compact-Domain Continuum Separation Theorem (Lacunary):**
On ANY compact topological space `S` (arbitrary dimension, no `U(1)` symmetry, no small-radius
assumption), given continuous linear tests `L` and continuous null-bilinear interaction forms `B`
that are pointwise nondegenerate at every `x ∈ S`, there exist uniform constants `δ > 0`, `M ≥ 0`,
and a single geometric weight vector `w_a = w₀ * R ^ a` (with `R ≥ 2` depending only on `C, M, δ`,
independent of the beam count `N`) such that at **every point `x ∈ S` simultaneously**:
- every nontrivial bounded linear combination `c` is bounded below by `(δ / 2) * w(m) ≥ μ`, and
- every multi-beam null-quadratic combination `c` is bounded below by `(δ / 2) * w(m) * w(p) ≥ μ`. -/
theorem compact_continuum_lacunary_selection {K : Type*} [TopologicalSpace K]
    {N : ℕ} {J_L J_Q : Type} [Fintype J_L] [Fintype J_Q]
    {S : Set K} (hS : IsCompact S)
    {C μ : ℝ} (hC : 1 ≤ C)
    (L : J_L → K → Fin N → ℝ)
    (B : J_Q → K → Fin N → Fin N → ℝ)
    (hL_cont : ∀ j a, ContinuousOn (fun x => L j x a) S)
    (hB_cont : ∀ j a b, ContinuousOn (fun x => B j x a b) S)
    (hL_ne : ∀ j, ∀ x ∈ S, ∀ a, L j x a ≠ 0)
    (hB_null : ∀ j, ∀ x ∈ S, ∀ a, B j x a a = 0)
    (hB_cross : ∀ j, ∀ x ∈ S, ∀ a b, a ≠ b → B j x a b + B j x b a ≠ 0) :
    ∃ (δ M R w₀ : ℝ), 0 < δ ∧ 0 ≤ M ∧ 2 ≤ R ∧ 1 ≤ w₀ ∧
      let w := geomWeights N w₀ R
      (∀ x ∈ S, ∀ j : J_L, ∀ (c : Fin N → ℝ) (m : Fin N),
        (∀ a, m < a → c a = 0) → 1 ≤ |c m| → (∀ a, |c a| ≤ C) →
        μ ≤ (δ / 2) * w m ∧ (δ / 2) * w m ≤ |∑ a : Fin N, c a * w a * L j x a|) ∧
      (∀ x ∈ S, ∀ j : J_Q, ∀ (c : Fin N → ℝ) (p m : Fin N),
        p < m → (∀ a, m < a → c a = 0) → (∀ a, p < a → a < m → c a = 0) →
        1 ≤ |c m| → 1 ≤ |c p| → (∀ a, |c a| ≤ C) →
        μ ≤ (δ / 2) * (w m * w p) ∧
          (δ / 2) * (w m * w p) ≤
            |∑ a : Fin N, ∑ b : Fin N, c a * c b * w a * w b * B j x a b|) := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hne
  · refine ⟨1, 0, 2, max 1 (2 * μ), one_pos, le_rfl, le_rfl, le_max_left _ _, ?_, ?_⟩
    · intro _ hx; exact hx.elim
    · intro _ hx; exact hx.elim
  -- Extract uniform positive lower bound δ on |L j x a| and |B j x a b + B j x b a| (a ≠ b)
  obtain ⟨δL, hδL_pos, hδL⟩ := compact_pos_min_of_finset hS hne
    (Finset.univ : Finset (J_L × Fin N))
    (fun ja x => |L ja.1 x ja.2|)
    (fun ja _ => (hL_cont ja.1 ja.2).abs)
    (fun ja _ x hx => abs_pos.mpr (hL_ne ja.1 x hx ja.2))
  let offDiag : Finset (J_Q × Fin N × Fin N) :=
    Finset.univ.filter (fun p => p.2.1 ≠ p.2.2)
  obtain ⟨δQ, hδQ_pos, hδQ⟩ := compact_pos_min_of_finset hS hne offDiag
    (fun p x => |B p.1 x p.2.1 p.2.2 + B p.1 x p.2.2 p.2.1|)
    (fun p _ => ((hB_cont p.1 p.2.1 p.2.2).add (hB_cont p.1 p.2.2 p.2.1)).abs)
    (fun p hp x hx => abs_pos.mpr (hB_cross p.1 x hx p.2.1 p.2.2 (Finset.mem_filter.mp hp).2))
  -- Extract uniform upper bound M on |L j x a| and |B j x a b|
  obtain ⟨ML, hML_nn, hML⟩ := compact_nonneg_max_of_finset hS
    (Finset.univ : Finset (J_L × Fin N))
    (fun ja x => |L ja.1 x ja.2|)
    (fun ja _ => (hL_cont ja.1 ja.2).abs)
  obtain ⟨MQ, hMQ_nn, hMQ⟩ := compact_nonneg_max_of_finset hS
    (Finset.univ : Finset (J_Q × Fin N × Fin N))
    (fun p x => |B p.1 x p.2.1 p.2.2|)
    (fun p _ => (hB_cont p.1 p.2.1 p.2.2).abs)
  let δ := min δL δQ
  let M := max ML MQ
  have hδ_pos : 0 < δ := lt_min hδL_pos hδQ_pos
  have hM_nn : 0 ≤ M := le_max_of_le_left hML_nn
  let R := max 2 (1 + 8 * C ^ 2 * M / δ)
  have hR2 : 2 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := by linarith
  have hR1 : 1 < R := by linarith
  have hgapQ : 8 * C ^ 2 * M ≤ (R - 1) * δ := by
    have h1 : 8 * C ^ 2 * M / δ ≤ R - 1 := by
      have : 1 + 8 * C ^ 2 * M / δ ≤ R := le_max_right _ _
      linarith
    exact (div_le_iff₀ hδ_pos).mp h1
  have hgapL : 2 * C * M ≤ (R - 1) * δ := by
    have hC1 : C ≤ C ^ 2 := by nlinarith
    have h1 : 2 * C * M ≤ 8 * C ^ 2 * M := by nlinarith
    exact h1.trans hgapQ
  let w₀ := max 1 (2 * μ / δ)
  have hw₀1 : 1 ≤ w₀ := le_max_left _ _
  have hw₀_pos : 0 < w₀ := by linarith
  have hw_lac : IsLacunary R (geomWeights N w₀ R) := geomWeights_isLacunary hw₀_pos hR_pos
  have hw_ge_w0 : ∀ a : Fin N, w₀ ≤ geomWeights N w₀ R a := fun a => by
    unfold geomWeights
    have hpow : (1 : ℝ) ≤ R ^ (a : ℕ) := one_le_pow₀ (by linarith)
    nlinarith
  have hmargin1 : μ ≤ (δ / 2) * w₀ := by
    have h1 : 2 * μ / δ ≤ w₀ := le_max_right _ _
    have h2 : 2 * μ ≤ w₀ * δ := (div_le_iff₀ hδ_pos).mp h1
    linarith
  refine ⟨δ, M, R, w₀, hδ_pos, hM_nn, hR2, hw₀1, ?_, ?_⟩
  · intro x hx j c m htop hcm hc
    constructor
    · exact hmargin1.trans (mul_le_mul_of_nonneg_left (hw_ge_w0 m) (by positivity))
    · exact lacunary_linear_lower hw_lac hR1 (by linarith) hM_nn htop hcm hc
        ((min_le_left _ _).trans (hδL (j, m) (Finset.mem_univ _) x hx))
        (fun a => (hML (j, a) (Finset.mem_univ _) x hx).trans (le_max_left _ _))
        hgapL
  · intro x hx j c p m hpm htop hmid hcm hcp hc
    constructor
    · have hw_prod : w₀ ≤ geomWeights N w₀ R m * geomWeights N w₀ R p := by
        have h1 := hw_ge_w0 m
        have h2 := hw_ge_w0 p
        nlinarith
      exact hmargin1.trans (mul_le_mul_of_nonneg_left hw_prod (by positivity))
    · exact lacunary_null_quadratic_lower hw_lac hR2 (by linarith) hM_nn hδ_pos hpm htop hmid
        hcm hcp hc (hB_null j x hx m)
        ((min_le_right _ _).trans (hδQ (j, m, p)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpm.ne'⟩) x hx))
        (fun a b => (hMQ (j, a, b) (Finset.mem_univ _) x hx).trans (le_max_right _ _))
        hgapQ

end Wave3.Burnett
