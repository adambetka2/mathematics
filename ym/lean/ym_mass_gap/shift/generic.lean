module

public import ym_mass_gap.shift.coefficients
public import ym_mass_gap.shift.hodge
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# A single test configuration suffices for almost sure injectivity of the curl

Each link may be any finite-dimensional continuous representation of the
configuration group. This allows arbitrary periodic grids and correlated
densities with respect to Haar measure on all links. The witness is local
and may be different at each site.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000

open MeasureTheory Filter Topology Set Module

namespace YMMassGap.Shift.Curl

variable {G V W : Type*} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

private def Regular (f : G → V) : Prop :=
  ∀ l : V →ₗ[ℝ] ℝ, Continuous (fun x => l (f x)) ∧ Representative (fun x => l (f x))

namespace Regular

variable {f g : G → V}

private theorem const (v : V) : Regular (fun _ : G => v) :=
  fun _ => ⟨continuous_const, Representative.const _⟩

private theorem add (hf : Regular f) (hg : Regular g) :
    Regular (fun x => f x + g x) := by
  intro l
  simp only [map_add]
  exact ⟨(hf l).1.add (hg l).1, (hf l).2.add (hg l).2⟩

private theorem sub (hf : Regular f) (hg : Regular g) :
    Regular (fun x => f x - g x) := by
  intro l
  simp only [map_sub]
  exact ⟨(hf l).1.sub (hg l).1, (hf l).2.sub (hg l).2⟩

private theorem neg (hf : Regular f) : Regular (fun x => -f x) := by
  simpa only [zero_sub] using (const (G := G) (0 : V)).sub hf

private theorem pair {g : G → W} (hf : Regular f) (hg : Regular g) :
    Regular (fun x => (f x, g x)) := by
  intro l
  have e : ∀ a b, l (a,b) = l.comp (LinearMap.inl ℝ V W) a + l.comp (LinearMap.inr ℝ V W) b :=
    fun a b => by simp [← map_add]
  simp only [e]
  exact ⟨(hf _).1.add (hg _).1, (hf _).2.add (hg _).2⟩

variable [FiniteDimensional ℝ V]

private theorem action {U : G → V →ₗ[ℝ] V}
    (hm : ∀ a b v, U (a * b) v = U a (U b v))
    (hc : ∀ v, Continuous (fun a => U a v))
    (hf : Regular f) : Regular (fun a => U a (f a)) := by
  let b := finBasis ℝ V
  intro l
  have hu (v : V) : Representative (fun x => l (U x v)) := by
    refine ⟨Fin (finrank ℝ V), inferInstance, fun x i => l (U x (b i)),
      fun x i => b.coord i (U x v), ?_⟩
    intro x y
    simp only [hm, Basis.coord_apply]
    conv => lhs; arg -1; arg -1; rw [← b.sum_repr (U y v)]
    simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
  have e (x : G) : l (U x (f x)) = ∑ i, b.coord i (f x) * l (U x (b i)) := by
    conv => lhs; arg -1; arg -1; rw [← b.sum_repr (f x)]
    simp only [map_sum, map_smul, smul_eq_mul, Basis.coord_apply]
  simp only [e]
  exact ⟨continuous_finsetSum _ fun i _ =>
    (hf (b.coord i)).1.mul (l.continuous_of_finiteDimensional.comp (hc (b i))),
    Representative.sum _ fun i => (hf (b.coord i)).2.mul (hu (b i))⟩

end Regular

variable {X : Type*} [AddCommGroup X] (e : Axis → X)
  (U : G → Axis → X → V →ₗ[ℝ] V)

def field (g : G) (i : Axis) (x : X) := (U g i x).toAddMonoidHom

def test (z : X) (g : G) : Four V →ₗ[ℝ] Four V where
  toFun := block e (field U g) z
  map_add' a b := by
    simp only [block, row, turn, Prod.fst_add, Prod.snd_add, map_add,
      Prod.mk_add_mk, Prod.mk.injEq]
    exact ⟨by abel, by abel, by abel, by abel⟩
  map_smul' c a := by
    simp only [block, row, turn, field, LinearMap.toAddMonoidHom_coe, Prod.smul_fst,
      Prod.smul_snd, map_smul, RingHom.id_apply, Prod.smul_mk, smul_sub, smul_add, smul_neg]

variable [FiniteDimensional ℝ V]

private theorem regular_test
    (hm : ∀ a b i x v, U (a * b) i x v = U a i x (U b i x v))
    (hc : ∀ i x v, Continuous (fun a => U a i x v))
    (z : X) (v : Four V) : Regular (fun g => test e U z g v) := by
  have act (i x) {f : G → V} (hf : Regular f) :
      Regular (fun g => field U g i x (f g)) :=
    Regular.action (U := fun g => U g i x) (fun a b => hm a b i x) (hc i x) hf
  have ht (i j x w) : Regular (fun g => turn e (field U g) i j x w) :=
    (act i x (act j (x + e i) (Regular.const w))).sub
      (act j x (act i (x + e j) (Regular.const w)))
  have hr (i j k a b c) : Regular (fun g => row e (field U g) z i j k a b c) :=
    let x := base e z i j k
    ((ht i j x c).sub (ht i k x b)).add (ht j k x a)
  exact (hr 1 2 3 v.2.1 v.2.2.1 v.2.2.2).pair ((hr 0 2 3 v.1 v.2.2.1 v.2.2.2).neg.pair
    ((hr 0 1 3 v.1 v.2.1 v.2.2.2).pair (hr 0 1 2 v.1 v.2.1 v.2.2.1).neg))

private theorem det_criterion (L : V →ₗ[ℝ] V) :
    LinearMap.det L ≠ 0 ↔ Function.Injective L := by
  rw [← isUnit_iff_ne_zero, ← LinearMap.isUnit_iff_isUnit_det, LinearMap.isUnit_iff_ker_eq_bot,
    LinearMap.ker_eq_bot]

variable [IsTopologicalGroup G] [CompactSpace G] [PreconnectedSpace G]
  [MeasurableSpace G] [BorelSpace G] [MeasurableMul G]
  (μ : Measure G) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] [μ.OuterRegular]
  {ν : Measure G}

theorem generic_block (hν : ν ≪ μ)
    (hm : ∀ a b i x v, U (a * b) i x v = U a i x (U b i x v))
    (hc : ∀ i x v, Continuous (fun a => U a i x v)) (z : X)
    (witness : ∃ g, Function.Injective (block e (field U g) z)) :
    ∀ᵐ g ∂ν, Function.Injective (block e (field U g) z) := by
  let b := finBasis ℝ (Four V)
  let M (g : G) := LinearMap.toMatrix b b (test e U z g)
  have he (i j) : Continuous (fun g => M g i j) ∧ Representative (fun g => M g i j) :=
    by simpa only [M, LinearMap.toMatrix_apply, Basis.coord_apply] using
        regular_test e U hm hc z (b j) (b.coord i)
  have hd : Representative (fun g => LinearMap.det (test e U z g)) := by
    simpa only [M, LinearMap.det_toMatrix] using Representative.det (M := M) fun i j => (he i j).2
  have hd' : Continuous (fun g => LinearMap.det (test e U z g)) := by
    simpa only [M, LinearMap.det_toMatrix] using
      (continuous_matrix (f := M) fun i j => (he i j).1).matrix_det
  obtain ⟨g, hg⟩ := witness
  have he' := hν (hd.zero_null μ hd' ⟨g, (det_criterion _).mpr hg⟩)
  change ∀ᵐ a ∂ν, Function.Injective (test e U z a)
  simp only [← det_criterion, ae_iff, ne_eq, not_not]
  exact he'

theorem generic_curl [Countable X] (hν : ν ≪ μ)
    (hm : ∀ a b i x v, U (a * b) i x v = U a i x (U b i x v))
    (hc : ∀ i x v, Continuous (fun a => U a i x v))
    (witness : ∀ z, ∃ g, Function.Injective (block e (field U g) z)) :
    ∀ᵐ g ∂ν, Function.Injective (curl e (field U g)) := by
  have hall := ae_all_iff.mpr fun z => generic_block e U μ hν hm hc z (witness z)
  exact hall.mono fun g hg => injective_curl e (field U g) hg

end YMMassGap.Shift.Curl

