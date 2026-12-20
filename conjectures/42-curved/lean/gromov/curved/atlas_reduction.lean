module

public import gromov.curved.atlas_inverse

@[expose] public section

/-! A local-to-global criterion in arbitrary signature. Extend a metric germ by sampling it inside a coordinate ball. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Atlas

variable {n q : ℕ}

variable {k b : ℕ} {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (R n) M] [ChartedSpace (R q) N]
    {C : Cover n M} {D : Cover q N} {f g : M → N}
    {c : Chart n M} {d : Chart q N} {x : M}
    {O : ℕ → Set (Tower n k (R q))}

variable {a : Chart n M} {e : Chart q N} {u : R n}
    {ρ : Partition n M} {σ : Partition q N} {i j : ℕ}
    {h : Tensors q N} {t : Tensors n M} {z : Inputs n q k}

lemma compress {U : Set (R q)} (ho : IsOpen U) {z : R q} (hz : z ∈ U) :
    ∃ F : R q → R q, ContDiff ℝ ∞ F ∧ (∀ w, F w ∈ U) ∧ F =ᶠ[𝓝 z] id := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hz)
  let χ : ContDiffBump z := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  have hc : ContDiff ℝ ∞ (fun w => χ w) := χ.contDiff
  refine ⟨fun w => (1-χ w) • z + χ w • w,
    (contDiff_const.sub hc).smul contDiff_const |>.add (hc.smul contDiff_id),?_,?_⟩
  · intro w
    by_cases hw : w ∈ Metric.ball z r
    · exact hs (convex_ball z r (Metric.mem_ball_self hr) hw
        (sub_nonneg.mpr (χ.le_one (x := w))) χ.nonneg (sub_add_cancel _ _))
    · have h0 := χ.zero_of_le_dist (le_of_not_gt (mt Metric.mem_ball.mpr hw))
      simpa only [h0,sub_zero,one_smul,zero_smul,add_zero] using hz
  · filter_upwards [Metric.ball_mem_nhds z (half_pos hr)] with w hw
    have he := χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hw)
    simp [he]

lemma extend (hh : PseudoMetric h) (p : N) :
    let a := centerChart q p
    ∃ (m : R q → Mat q) (W : Set N), Metric m ∧ IsOpen W ∧ p ∈ W ∧
      ∀ y ∈ W, m =ᶠ[𝓝 (a.val y)] h a := by
  let a := centerChart q p
  have hp : p ∈ a.val.source := mem_chart_source (R q) p
  obtain ⟨F,hF,hU,hE⟩ := compress a.val.open_target (a.val.map_source hp)
  obtain ⟨S,hs,ho,hy⟩ := _root_.mem_nhds_iff.mp hE
  refine ⟨h a ∘ F,_,⟨?_,fun w => hh.1.2.1 a _ (hU w),fun w => hh.2 a _ (hU w)⟩,
    a.val.isOpen_inter_preimage ho,⟨hp,hy⟩,?_⟩
  · exact contDiff_iff_contDiffAt.mpr fun w =>
      ((hh.1.1 a).contDiffAt (a.val.open_target.mem_nhds (hU w))).comp (f := F) w hF.contDiffAt
  · intro y h
    filter_upwards [ho.eventually_mem h.2] with z hz
    exact congrArg _ (show F z = z from hs hz)

def Coordinate (n q k : ℕ) : Prop :=
  ∀ m : R q → Mat q, Metric m → Nonempty (Solver n k m)

theorem local_to_global (H : Coordinate n q k) (M N : Type)
    [Nonempty M] [Nonempty N] [TopologicalSpace M] [TopologicalSpace N]
    [T2Space M] [T2Space N] [SecondCountableTopology M] [SecondCountableTopology N]
    [ChartedSpace (R n) M] [ChartedSpace (R q) N]
    [IsManifold 𝓘(ℝ,R n) ∞ M] [IsManifold 𝓘(ℝ,R q) ∞ N]
    {h : Tensors q N} (hh : PseudoMetric h) :
    ∃ U : Set (M → N), Generic n q U ∧ Inverts n h U := by
  choose m W hm ho hp he using extend hh
  obtain ⟨D,s,hd,hs⟩ := adapted_chart q N W ho hp
  have ha (j : ℕ) (y : N) (hy : y ∈ D.K j) :
      m (s j) =ᶠ[𝓝 ((D.chart j).val y)] h (D.chart j) := by
    rw [hd j]
    exact he _ _ (hs _ (interior_subset (D.nested j hy)))
  exact of_book M hh.1 (D := D) (n := n) (k := k)
    ⟨fun j => m (s j),ha,fun j => (H _ (hm (s j))).some.restrictTo _⟩

theorem sufficient (H : ∀ n q, 0 < n → slots n < q → ∃ k, Coordinate n q k) :
    Conjecture42 := by
  intro n q hn hq M N _ _ _ _ _ _ _ _ _ _ _ _ h hh
  obtain ⟨k,hk⟩ := H n q hn hq
  exact local_to_global hk M N hh

end Gromov.Curved.Atlas
end
