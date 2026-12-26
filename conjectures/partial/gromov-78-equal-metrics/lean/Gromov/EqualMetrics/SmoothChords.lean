module

public import Gromov.EqualMetrics.LocalChords

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Topology

namespace Gromov.EqualMetrics.Folding

variable {n q k : ℕ}
open Set Gromov.Targets
open scoped ContDiff
variable {T J : Type} [Fintype T] {B : Set (Set (A T))} {hT : q < Fintype.card T}


namespace Fine

structure Weights (hT : q < Fintype.card T) (B : Set (Set (A T))) (J : Type)
    extends Samples T J B where
  r : J → Shift T → ℝ
  smooth : ∀ i, ContDiff ℝ ∞ (r i)
  pos : ∀ i x, 0 ≤ r i x
  active : ∀ i w, r i w ≠ 0 ↔ 0 < depth hT w ∧ Good B (travel hT w) (u i) (v i)

lemma smooth_samples (hT : q < Fintype.card T) (hB : Sparse B) (hc : ∀ U ∈ B, IsClosed U) :
    ∃ J : Type, Countable J ∧ Nonempty (Weights hT B J) := by
  obtain ⟨J,c,⟨s⟩⟩ := samples_exist hB
  let L (i : J) := {w | 0 < depth hT w ∧ Good B (travel hT w) (s.u i) (s.v i)}
  have hl (i : J) : IsOpen (L i) := by
    refine isOpen_iff_mem_nhds.mpr fun w hw => ?_
    have ho := good_open hB hc (s.u i) (s.v i)
    filter_upwards [(isOpen_lt continuous_const (continuous_depth hT)).mem_nhds hw.1,
      (travel_continuous hw.1) (ho.mem_nhds hw.2)] with w' hp hg
    exact ⟨hp,hg⟩
  choose r hr hd hp using fun i => (hl i).exists_contDiff_support_eq (n := ⊤)
  refine ⟨J,c,⟨⟨s,r,hd,fun i w => (hp i (mem_range_self w)).1,?_⟩⟩⟩
  intro i w
  show w ∈ Function.support (r i) ↔ w ∈ L i
  rw [hr]

namespace Weights

variable (s : Weights hT B J) {w : Shift T}

def mass (S : Finset J) (w : Shift T) : ℝ := ∑ i : S, s.r i w

lemma mass_smooth (S : Finset J) : ContDiff ℝ ∞ (s.mass S) :=
  ContDiff.sum fun _ _ => s.smooth _

lemma mass_nonneg (S : Finset J) (w : Shift T) : 0 ≤ s.mass S w :=
  Finset.sum_nonneg fun _ _ => s.pos _ _

def Hosts (S : Finset J) (w : Shift T) := ∀ j, s.r j w ≠ 0 → j ∈ S

lemma hosts_near (hw : 0 < depth hT w) :
    ∃ S : Finset J, ∀ᶠ z in 𝓝 w, s.Hosts S z := by
  let y := travel hT w
  let K := Metric.closedBall y 2
  have hf := s.sparse K (isCompact_closedBall _ _)
  refine ⟨hf.toFinset,?_⟩
  filter_upwards [(travel_continuous hw) (Metric.ball_mem_nhds y zero_lt_one)] with z hz
  intro i hi
  rw [hf.mem_toFinset]
  have h₁ := ((s.active i z).mp hi).2.2.2
  have h₂ : dist (travel hT z) y < 1 := hz
  show dist (s.u i) y ≤ 2
  linarith [dist_triangle (s.u i) (travel hT z) y]

lemma mass_pos (hw : 0 < depth hT w) {S : Finset J} (hs : s.Hosts S w) :
    S.Nonempty ∧ 0 < s.mass S w := by
  obtain ⟨i,hi⟩ := s.covers (travel hT w)
  have he := (s.active i w).mpr ⟨hw,hi⟩
  have hm := hs i he
  exact ⟨⟨i,hm⟩,Finset.sum_pos' (fun _ _ => s.pos _ _)
    ⟨⟨i,hm⟩,Finset.mem_univ _,(s.pos _ _).lt_of_ne he.symm⟩⟩

end Weights

end Fine

end Gromov.EqualMetrics.Folding
end
