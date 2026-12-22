module

public import Gromov.Physics.Modes.Bound
public import Gromov.Physics.WeakConstraint.Coordinates

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Modes
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Shrinking Gromov.Physics.Dilation Curvature
open scoped Topology
open Filter

open WeakConstraint

theorem separated {h : Test} (hh : field h = curl potential) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧ ∀ n m, m < n →
      ε ≤ ‖tensor (sequence h (φ n)) - tensor (sequence h (φ m))‖ := by
  let z n := tensor (sequence h n)
  have he : ¬ TotallyBounded (Set.range z) := by
    intro ht
    have hc : IsCompact (closure (Set.range z)) :=
      isCompact_iff_totallyBounded_isComplete.mpr ⟨ht.closure,isClosed_closure.isComplete⟩
    obtain ⟨u,_,φ,hφ,hu⟩ := hc.tendsto_subseq (x := z) fun n => subset_closure ⟨n,rfl⟩
    exact escapes hh hφ u hu
  rw [Metric.totallyBounded_iff] at he
  push Not at he
  obtain ⟨ε,hε,hc⟩ := he
  have hn (s : Set ℕ) (hs : s.Finite) : ∃ n, ∀ m ∈ s, ε ≤ ‖z n - z m‖ := by
    obtain ⟨_,⟨n,rfl⟩,hx⟩ := Set.not_subset.mp (hc (z '' s) (hs.image z))
    refine ⟨n,fun m hm => le_of_not_gt fun hu => hx ?_⟩
    exact Set.mem_iUnion₂.mpr ⟨z m,⟨m,hm,rfl⟩,Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact hu)⟩
  obtain ⟨φ,hφ⟩ := Set.seq_of_forall_finite_exists hn
  have hd (n m : ℕ) (hm : m < n) := hφ n (φ m) ⟨m,hm,rfl⟩
  refine ⟨ε,hε,φ,Function.Injective.nat_tendsto_atTop ?_,hd⟩
  intro i j hij
  rcases lt_trichotomy i j with hi|hi|hi
  · have hb := hd j i hi
    rw [hij,sub_self,norm_zero] at hb
    exact (hε.not_ge hb).elim
  · exact hi
  · have hb := hd i j hi
    rw [hij,sub_self,norm_zero] at hb
    exact (hε.not_ge hb).elim

theorem packets : ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧
    ∀ t r : ℝ, ∀ R : Y →L[ℝ] X, (∀ f, L t r (R f) = f) →
    ∃ z : ℕ → X, (∀ n, L t r (z n) = 0 ∧ ‖z n‖ ≤ C) ∧
      ∀ n m, m < n → ε ≤ ‖tensor (z n) - tensor (z m)‖ := by
  obtain ⟨h,hh,_⟩ := seed
  obtain ⟨ε,hε,φ,hφ,hd⟩ := separated hh
  refine ⟨‖embedH02 h‖ + 1,ε/2,by positivity,by positivity,fun t r R hR => ?_⟩
  let u n := sequence h (φ n)
  let v n := R (L t r (u n))
  have hv : Tendsto v atTop (𝓝 0) := by
    simpa only [map_zero] using! (R.continuous.tendsto 0).comp ((constraint_limit t r hh).comp hφ)
  have hw : Tendsto (fun n => tensor (v n)) atTop (𝓝 0) := by
    simpa only [map_zero] using! (tensor.continuous.tendsto 0).comp hv
  obtain ⟨N,hN⟩ := eventually_atTop.1
    ((hv.norm.eventually_le_const (by rw [norm_zero]; exact one_pos)).and
      (hw.norm.eventually_le_const (show ‖(0:Out)‖ < ε/4 by rw [norm_zero]; positivity)))
  let z n := u (N+n) - v (N+n)
  refine ⟨z,fun n => ⟨hidden_zero hR _,(norm_sub_le _ _).trans
    (add_le_add (uniform h _) (hN _ (Nat.le_add_right N n)).1)⟩,fun n m hm => ?_⟩
  have he : tensor (u (N+n)) - tensor (u (N+m)) =
      (tensor (z n) - tensor (z m)) + (tensor (v (N+n)) - tensor (v (N+m))) := by
    simp only [z,map_sub]
    abel
  have hl := hd (N+n) (N+m) (Nat.add_lt_add_left hm N)
  change ε ≤ ‖tensor (u (N+n)) - tensor (u (N+m))‖ at hl
  rw [he] at hl
  have hb := hl.trans ((norm_add_le _ _).trans
    (add_le_add le_rfl ((norm_sub_le _ _).trans
      (add_le_add (hN _ (Nat.le_add_right N n)).2 (hN _ (Nat.le_add_right N m)).2))))
  linarith

end Gromov.Physics.Modes
