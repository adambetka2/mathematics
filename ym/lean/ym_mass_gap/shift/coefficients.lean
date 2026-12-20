module

public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Haar nullity for a determinant of representative functions

An elementary proof, with no analytic charts or unique continuation
hypotheses. A finite-dimensional space of functions cannot acquire new
relations on every positive-measure subset. A maximal space of relations
propagates locally by Haar invariance, then globally by connectedness.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Topology Set Module

namespace YMMassGap.Shift

variable {G : Type*}

/-- Finite rank of the multiplication kernel. -/
def Representative [Mul G] (f : G → ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (u v : G → ι → ℝ), ∀ a b, f (a * b) = ∑ i, u a i * v b i

namespace Representative

section Algebra
variable [Mul G] {f g : G → ℝ}

theorem const (c : ℝ) : Representative (fun _ : G => c) :=
  ⟨Unit, inferInstance, fun _ _ => c, fun _ _ => 1, by simp⟩

theorem add (hf : Representative f) (hg : Representative g) :
    Representative (fun x => f x + g x) := by
  obtain ⟨ι, _, u, v, hu⟩ := hf
  obtain ⟨κ, _, r, s, hr⟩ := hg
  refine ⟨ι ⊕ κ, inferInstance, fun a => Sum.elim (u a) (r a),
    fun b => Sum.elim (v b) (s b), ?_⟩
  intro a b
  simp [hu, hr, Fintype.sum_sum_type]

theorem mul (hf : Representative f) (hg : Representative g) :
    Representative (fun x => f x * g x) := by
  obtain ⟨ι, _, u, v, hu⟩ := hf
  obtain ⟨κ, _, r, s, hr⟩ := hg
  refine ⟨ι × κ, inferInstance, fun a i => u a i.1 * r a i.2,
    fun b i => v b i.1 * s b i.2, ?_⟩
  intro a b
  simp only [hu, hr, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => mul_mul_mul_comm (u a i) (v b i) (r a j) (s b j)

theorem sub (hf : Representative f) (hg : Representative g) :
    Representative (fun x => f x - g x) := by
  simpa [sub_eq_add_neg] using hf.add ((const (-1)).mul hg)

theorem sum {ι : Type*} (I : Finset ι) {r : ι → G → ℝ} (hr : ∀ i, Representative (r i)) :
    Representative (fun x => ∑ i ∈ I, r i x) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using const (G := G) 0
  | @insert i I h ih => simpa [Finset.sum_insert h] using (hr i).add ih

theorem prod {ι : Type*} (I : Finset ι) {r : ι → G → ℝ} (hr : ∀ i, Representative (r i)) :
    Representative (fun x => ∏ i ∈ I, r i x) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using const (G := G) 1
  | @insert i I h ih => simpa [Finset.prod_insert h] using (hr i).mul ih

theorem det {ι : Type*} [Fintype ι] [DecidableEq ι] {M : G → Matrix ι ι ℝ}
    (h : ∀ i j, Representative (fun x => M x i j)) :
    Representative (fun x => (M x).det) := by
  simp only [Matrix.det_apply']
  exact sum _ fun σ => (const _).mul (prod _ fun i => h (σ i) i)

theorem entry {ι : Type} [Fintype ι] {M : G → Matrix ι ι ℝ}
    (h : ∀ a b, M (a * b) = M a * M b) (i j : ι) :
    Representative (fun x => M x i j) :=
  ⟨ι, inferInstance, fun a k => M a i k, fun b k => M b k j,
    fun a b => by simp only [h, Matrix.mul_apply]⟩

theorem finite_span (hf : Representative f) :
    ∃ W : Submodule ℝ (G → ℝ), Module.Finite ℝ W ∧ ∀ a, (fun x => f (a * x)) ∈ W := by
  obtain ⟨ι, _, u, v, h⟩ := hf
  let L : (ι → ℝ) →ₗ[ℝ] (G → ℝ) :=
    { toFun := fun c x => ∑ i, c i * v x i
      map_add' := by intros; ext; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by intros; ext; simp [Finset.mul_sum, mul_assoc] }
  refine ⟨L.range, Module.Finite.range _, fun a => ⟨u a, ?_⟩⟩
  exact funext fun b => (h a b).symm

end Algebra

private def vanishing (W : Submodule ℝ (G → ℝ)) (A : Set G) : Submodule ℝ W where
  carrier := {u | ∀ x ∈ A, (u : G → ℝ) x = 0}
  add_mem' {u v} hu hv x hx := by simp [hu x hx, hv x hx]
  zero_mem' := fun _ _ => rfl
  smul_mem' c u hu x hx := by simp [hu x hx]

variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [MeasurableMul G]
  (μ : Measure G) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] [μ.OuterRegular]

private theorem overlap {A : Set G} (hA : IsClosed A) (ha : μ A ≠ 0) :
    ∀ᶠ g in 𝓝 (1 : G), μ (A ∩ (fun x => g * x) ⁻¹' A) ≠ 0 := by
  obtain ⟨O, hAO, hO, _, ho⟩ := hA.measurableSet.exists_isOpen_sdiff_lt
    (μ := μ) (measure_ne_top μ A) ha
  have ht : ({1} : Set G) ×ˢ A ⊆ (fun p : G × G => p.1 * p.2) ⁻¹' O := by
    rintro ⟨g, x⟩ ⟨(hg : g = 1), hx⟩
    exact show g * x ∈ O from by rw [hg, one_mul]; exact hAO hx
  obtain ⟨U, V, hu, _, hu1, hav, huv⟩ := generalized_tube_lemma isCompact_singleton
    hA.isCompact (hO.preimage continuous_mul) ht
  filter_upwards [hu.mem_nhds (hu1 rfl)] with g hg
  intro he
  have hs : A ⊆ (A ∩ (fun x => g * x) ⁻¹' A) ∪ ((fun x => g * x) ⁻¹' (O \ A)) := by
    intro x hx
    by_cases h : g * x ∈ A
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr ⟨huv (show (g,x) ∈ U ×ˢ V from ⟨hg, hav hx⟩), h⟩
  have hb := (measure_mono (μ := μ) hs).trans (measure_union_le _ _)
  rw [he, zero_add, measure_preimage_mul] at hb
  exact ho.not_ge hb

variable [PreconnectedSpace G] {f : G → ℝ}

/-- The zero set of a nonzero continuous representative function is Haar null. -/
theorem zero_null (hf : Representative f) (hc : Continuous f) (hn : ∃ x, f x ≠ 0) :
    μ {x | f x = 0} = 0 := by
  classical
  by_contra hp
  obtain ⟨W, hW, hw⟩ := hf.finite_span
  let K := vanishing W
  let r (A : Set G) := finrank ℝ (K A)
  let P (n : ℕ) := ∃ A : Set G, IsClosed A ∧ μ A ≠ 0 ∧ (∀ x ∈ A, f x = 0) ∧ r A = n
  let M := finrank ℝ W
  have hi : P (r {x | f x = 0}) :=
    ⟨_, isClosed_eq hc continuous_const, hp, fun _ hx => hx, rfl⟩
  have hmax : P (Nat.findGreatest P M) := Nat.findGreatest_spec (K _).finrank_le hi
  obtain ⟨A, hA, ha, hfA, hr⟩ := hmax
  let S := {a : G | ∀ x ∈ A, f (a * x) = 0}
  have hcl : IsClosed S := by
    unfold S
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun x => ?_
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_eq (hc.comp (continuous_id.mul continuous_const))
      continuous_const
  have hop : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro a haS
    have ht : Tendsto (fun b => a⁻¹ * b) (𝓝 a) (𝓝 1) := by
      have ht := (continuous_const.mul continuous_id : Continuous (fun b => a⁻¹ * b)).tendsto a
      change Tendsto (fun b => a⁻¹ * b) (𝓝 a) (𝓝 (a⁻¹ * a)) at ht
      rwa [inv_mul_cancel] at ht
    filter_upwards [ht.eventually (overlap μ hA ha)] with b hb
    let B := A ∩ (fun x => a⁻¹ * b * x) ⁻¹' A
    have hB : IsClosed B := hA.inter (hA.preimage (continuous_const.mul continuous_id))
    have hle : K A ≤ K B := fun _ hu x hx => hu x hx.1
    have hb' : P (r B) := ⟨B, hB, hb, fun x hx => hfA x hx.1, rfl⟩
    have hd : r B ≤ r A := hr.symm ▸ (Nat.le_findGreatest (n := M) (K B).finrank_le hb')
    have he := Submodule.eq_of_le_of_finrank_le hle hd
    let u : W := ⟨fun x => f (b * x), hw b⟩
    have hu : u ∈ K B := by
      intro x hx
      change f (b * x) = 0
      simpa [← mul_assoc] using haS (a⁻¹ * b * x) hx.2
    rw [← he] at hu
    exact hu
  have h1 : (1 : G) ∈ S := fun x hx => by simpa using hfA x hx
  have hall := (show IsClopen S from ⟨hcl, hop⟩).eq_univ ⟨1, h1⟩
  obtain ⟨x, hx⟩ := nonempty_of_measure_ne_zero ha
  obtain ⟨y, hy⟩ := hn
  have h : y * x⁻¹ ∈ S := hall.symm ▸ mem_univ _
  exact hy (by simpa using h x hx)

theorem sublevel {ν : Measure G} [IsFiniteMeasure ν] (hν : ν ≪ μ)
    (hf : Representative f) (hc : Continuous f) (hn : ∃ x, f x ≠ 0) :
    Tendsto (fun r : ℝ => ν {x | |f x| ≤ r}) (𝓝[>] 0) (𝓝 0) := by
  let S (r : ℝ) := {x | |f x| ≤ r}
  have e : (⋂ r, ⋂ (_ : r > 0), S r) = {x | f x = 0} := by
    ext x
    simp only [mem_iInter, S, mem_ofPred_eq]
    exact ⟨fun h => abs_nonpos_iff.mp (le_of_forall_gt_imp_ge_of_dense h),
      fun h _ hr => by rw [h, abs_zero]; exact le_of_lt hr⟩
  have he := tendsto_measure_biInter_gt (μ := ν) (s := S) (a := 0)
    (fun _ _ => (isClosed_le hc.abs continuous_const).measurableSet.nullMeasurableSet)
    (fun _ _ _ hij _ hx => le_trans hx hij) ⟨1, zero_lt_one, measure_ne_top _ _⟩
  rw [e, hν (hf.zero_null μ hc hn)] at he
  exact he

theorem det_ae {ν : Measure G} (hν : ν ≪ μ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {M : G → Matrix ι ι ℝ}
    (h : ∀ i j, Representative (fun x => M x i j))
    (hc : Continuous M) (hn : ∃ x, Function.Injective (M x).mulVec) :
    ∀ᵐ x ∂ν, Function.Injective (M x).mulVec := by
  simp only [Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero] at hn ⊢
  rw [ae_iff]
  simp only [not_not, ne_eq]
  exact hν ((det h).zero_null μ hc.matrix_det hn)

end Representative
end YMMassGap.Shift

