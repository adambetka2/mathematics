module

public import Gromov.Physics.Sobolev

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.WeakConstraint
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Shrinking Gromov.Physics.Dilation Sobolev
open scoped NNReal ENNReal Topology

open Filter

variable {V W T : Type} [NormedAddCommGroup V] [NormedAddCommGroup W]
  {i : T → V} {f : T → W} {δ A : ℝ}

def Estimate (i : T → V) (f : T → W) (δ A : ℝ) : Prop :=
  ∀ x y, ‖i x‖ ≤ δ → ‖i y‖ ≤ δ → ‖f x - f y‖ ≤ A * max ‖i x‖ ‖i y‖ * ‖i x - i y‖

def Graph (i : T → V) (f : T → W) (x : V) (y : W) : Prop :=
  ∃ u : ℕ → T, Tendsto (fun n => i (u n)) atTop (𝓝 x) ∧ Tendsto (fun n => f (u n)) atTop (𝓝 y)

theorem Graph.test (v : T) : Graph i f (i v) (f v) :=
  ⟨fun _ => v,tendsto_const_nhds,tendsto_const_nhds⟩

theorem Graph.compare (he : Estimate i f δ A) {x z : V} {y w : W}
    (hx : ‖x‖ < δ) (hz : ‖z‖ < δ) (hu : Graph i f x y) (hv : Graph i f z w) :
    ‖y-w‖ ≤ A * max ‖x‖ ‖z‖ * ‖x-z‖ := by
  obtain ⟨u,hu,hu'⟩ := hu
  obtain ⟨v,hv,hv'⟩ := hv
  refine le_of_tendsto_of_tendsto (hu'.sub hv').norm
    ((tendsto_const_nhds.mul (hu.norm.max hv.norm)).mul (hu.sub hv).norm) ?_
  filter_upwards [hu.norm.eventually (gt_mem_nhds hx),hv.norm.eventually (gt_mem_nhds hz)]
    with n hn hm
  exact he _ _ (le_of_lt hn) (le_of_lt hm)

theorem Graph.unique (he : Estimate i f δ A) {x : V} {y w : W}
    (hx : ‖x‖ < δ) (hu : Graph i f x y) (hv : Graph i f x w) : y = w := by
  simpa [sub_eq_zero] using Graph.compare he hx hx hu hv

theorem approximation (hi : DenseRange i) (x : V) :
    ∃ u : ℕ → T, Tendsto (fun n => i (u n)) atTop (𝓝 x) := by
  obtain ⟨v,hv,h⟩ := mem_closure_iff_seq_limit.mp (hi x)
  choose u hu using hv
  exact ⟨u,by simp_rw [hu]; exact h⟩

theorem Graph.exists_of_small [CompleteSpace W] (hA : 0 < A) (hi : DenseRange i)
    (he : Estimate i f δ A) (x : V) (hx : ‖x‖ < δ) : ∃ y, Graph i f x y := by
  obtain ⟨u,hu⟩ := approximation hi x
  have hp := lt_of_le_of_lt (norm_nonneg _) hx
  have hc : CauchySeq (fun n => f (u n)) := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hu.cauchySeq (ε/(A*δ)) (by positivity)
    obtain ⟨M,hM⟩ := eventually_atTop.1 (hu.norm.eventually (gt_mem_nhds hx))
    refine ⟨max N M,fun m hm n hn => ?_⟩
    obtain ⟨hm1,hm2⟩ := max_le_iff.mp hm
    obtain ⟨hn1,hn2⟩ := max_le_iff.mp hn
    have h1 : ‖i (u m)‖ ≤ δ := le_of_lt (hM m hm2)
    have h2 : ‖i (u n)‖ ≤ δ := le_of_lt (hM n hn2)
    have hh := (lt_div_iff₀' (by positivity : 0 < A*δ)).mp (hN m hm1 n hn1)
    rw [dist_eq_norm] at hh ⊢
    exact lt_of_le_of_lt ((he _ _ h1 h2).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (max_le h1 h2) hA.le)
        (norm_nonneg _))) hh
  obtain ⟨y,hy⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨y,u,hu,hy⟩

open Classical in
def extend (i : T → V) (f : T → W) (x : V) : W :=
  if h : ∃ y, Graph i f x y then h.choose else 0

theorem graph [CompleteSpace W] (hA : 0 < A) (hi : DenseRange i)
    (he : Estimate i f δ A) (x : V) (hx : ‖x‖ < δ) : Graph i f x (extend i f x) := by
  have hh := Graph.exists_of_small hA hi he x hx
  rw [extend,dite_eq_left hh]
  exact hh.choose_spec

end Gromov.Physics.WeakConstraint
