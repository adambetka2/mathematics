module

public import JetDimension.Symbol
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset Filter Topology

namespace Wave3.JetDimension.Graded

open Gromov Gromov.Jets Gromov.Jets.RealChart HigherOrderPDE HigherOrderPDE.Waring HigherOrderPDE.HigherIsometric Module LinearMap
open scoped ContDiff
variable {n q m d k : ℕ}

variable {T : Type} [Fintype T] {R : T → Splits n}

lemma mean_deriv {I : Type} (L : List I) (f : ℝ → I → ℝ) (g : I → ℝ)
    (h : ∀ i, HasDerivAt (fun s => f s i) (g i) 0) :
    HasDerivAt (fun s => mean L (f s)) (mean L g) 0 := by
  unfold mean
  apply HasDerivAt.const_mul
  induction L with
  | nil => exact hasDerivAt_const _ _
  | cons i L ih =>
    simp only [List.map_cons,List.sum_cons]
    exact (h i).add ih

lemma pairing_deriv (L : Splits n) (z w : Jet n (Fin q) ℝ) (α : MI n) :
    HasDerivAt (fun s : ℝ => pairing L (z+s • w) α) (first L z w α) 0 := by
  have hd (r : Fin q) (y b : MI n) :
      HasDerivAt (fun s : ℝ => shift ((z+s • w) r) y b) (shift (w r) y b) 0 := by
    simpa [shift] using ((hasDerivAt_id' (0 : ℝ)).mul_const (w r (b+y))).const_add (z r (b+y))
  unfold pairing first
  apply mean_deriv
  intro t
  apply HasDerivAt.fun_sum
  intro r _
  simpa only [zero_smul,add_zero] using
    hasDerivAt_times (f := fun s : ℝ => shift ((z+s • w) r) t.1)
      (g := fun s : ℝ => shift ((z+s • w) r) t.2)
      (f' := shift (w r) t.1) (g' := shift (w r) t.2) (hd r t.1) (hd r t.2) α

def derivative (R : T → Splits n) (k m : ℕ) (z : Jet n (Fin q) ℝ) :=
  fderiv ℝ (output R k m) (trim k m z)

lemma derivative_eval (H : Pattern R m) (z w : Jet n (Fin q) ℝ) (t : T) (α : Box n k) :
    derivative R k m z (trim k m w) (t,α) = first (R t) z w (coord α) := by
  let L : Output n k T →L[ℝ] ℝ := ContinuousLinearMap.proj (t,α)
  let v := trim k m w
  let g := fun s : ℝ => trim k m z + s • v
  have hg : HasDerivAt g v 0 := by
    simpa only [g,one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add (trim k m z)
  have he : HasFDerivAt (output R k m) (derivative R k m z) (g 0) := by
    rw [show g 0 = trim k m z by simp [g]]
    exact ((smooth_output R q k m).differentiable (by simp) _).hasFDerivAt
  have hd := L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (he.comp_hasDerivAt _ hg)
  have hh : L ∘ output R k m ∘ g =
      fun s => pairing (R t) (z+s • w) (coord α) :=
    funext fun s => congrArg L (finite H k (z+s • w))
  rw [hh] at hd
  exact hd.unique (pairing_deriv (R t) z w (coord α))

theorem onto (H : Pattern R m) (hq : Fintype.card T ≤ q) :
    ∃ U : Fin q → Vec n, ∀ k, Function.Surjective
      (derivative R k m (fun r => wave (U r))) := by
  obtain ⟨B,hB⟩ := select_waves H
  let e := Fin.castLEEmb hq
  let U := Function.extend e B 0
  refine ⟨U,fun k => ?_⟩
  let z : Jet n (Fin q) ℝ := fun r => wave (U r)
  apply LinearMap.range_eq_top.mp
  apply test_family _ (fun v i t => signal (R t) (B i) v) _ hB
  · intro v i
    refine ⟨trim k m (channel (e i) (v-U (e i))),?_⟩
    funext ⟨t,b⟩
    rw [ContinuousLinearMap.coe_coe,derivative_eval H,first_wave]
    change signal (R t) (U (e i)) v * _ = signal (R t) (B i) v * _
    rw [show U (e i) = B i from e.injective.extend_apply _ _ _]
  · exact continuous_pi fun i => continuous_pi fun t => signal_continuous _ _

theorem interior_formal (H : Pattern R m) (hq : Fintype.card T ≤ q) (k : ℕ) :
    (interior (Set.range (formal (q := q) R k))).Nonempty := by
  obtain ⟨U,hU⟩ := onto H hq
  let z := trim k m (fun r => wave (U r))
  have hd := smooth_output R q k m
  have he := hd.contDiffAt.hasStrictFDerivAt
    ((hd.differentiable (by simp) z).hasFDerivAt) (by simp)
  have hh := he.map_nhds_eq_of_surj (range_eq_top.mpr (hU k))
  refine ⟨output R k m z,mem_interior_iff_mem_nhds.mpr ?_⟩
  rw [← hh]
  exact Filter.mem_of_superset Filter.range_mem_map fun _ ⟨y,hy⟩ => ⟨unpack y,hy⟩

end Wave3.JetDimension.Graded
end
