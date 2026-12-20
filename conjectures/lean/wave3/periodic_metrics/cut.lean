module
public import wave3.periodic_metrics.tile
public import gromov.gauge
@[expose] public section
noncomputable section
namespace Wave3.PeriodicMetrics
open Gromov.Targets Gromov.Nash HigherOrderPDE HigherOrderPDE.Engine HigherOrderPDE.HigherIsometric
open Set Filter Topology Metric
open scoped ContDiff
variable {n q m d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

open scoped Manifold
variable {a : R n} {φ : R n → ℝ} {r : ℝ}

structure Cut (a : R n) (φ : R n → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  one : ∀ x ∈ core a, φ =ᶠ[𝓝 x] 1
  off : Off (mid a) φ

lemma cutoff (a : R n) : ∃ φ, Cut a φ := by
  have hd : Disjoint (ball a (1/4))ᶜ (core a) :=
    Set.disjoint_left.mpr fun _ h h' => h (mem_ball.mpr (by linarith [mem_closedBall.mp h']))
  obtain ⟨b,hb,hb',_⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ,R n) (n := ⊤)
    isOpen_ball.isClosed_compl isClosed_closedBall hd
  refine ⟨b,b.contMDiff.contDiff,fun _ h => hb'.filter_mono (nhds_le_nhdsSet h),fun x h => ?_⟩
  have hx : x ∈ (ball a (1/4))ᶜ := fun e => h (ball_subset_closedBall e)
  exact (hb.filter_mono (nhds_le_nhdsSet hx)).self_of_nhds

lemma nested (a : R n) : mid a ⊆ interior (outer a) :=
  subset_trans (closedBall_subset_ball (by norm_num : (1:ℝ)/4 < 1/3))
    (interior_maximal ball_subset_closedBall isOpen_ball)

def piece (φ : R n → ℝ) (f : R n → E) := fun x => φ x • f x

lemma Cut.off_mid (h : Cut a φ) (f : R n → E) : Off (mid a) (piece φ f) :=
  fun x hx => by simp [piece,h.off x hx]

lemma Cut.off_outer (h : Cut a φ) (f : R n → E) : Off (outer a) (piece φ f) :=
  fun x hx => h.off_mid f x (fun e => hx (interior_subset (nested a e)))

lemma Cut.on_core (h : Cut a φ) (f : R n → E) {x : R n} (hx : x ∈ core a) :
    tile (piece φ f) =ᶠ[𝓝 x] f := by
  have ho : x ∈ outer a := closedBall_subset_closedBall (by norm_num : (1:ℝ)/8 ≤ 1/3) hx
  refine (tile_local (h.off_outer f) ho).trans ?_
  filter_upwards [h.one x hx] with y hy
  simp [piece,hy]

lemma Cut.control (h : Cut a φ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℕ) (hr : 0 < r) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ f : R n → E, ContDiff ℝ ∞ f →
    (∀ x ∈ outer a, Control m f x ε) → Small m (piece φ f) r := by
  let L : Lin ℝ (Lin E E) := ContinuousLinearMap.lsmul ℝ ℝ
  obtain ⟨B,hB,H⟩ := compact_control (isCompact_closedBall a (1/3))
    (u := φ) (fun _ _ => h.smooth.contDiffAt) m
  have he : ContinuousAt (fun t : ℝ => ‖L‖ * 2^(m+0) * B * t) 0 := by fun_prop
  obtain ⟨ε,hε⟩ := Gromov.Patching.soon_pos (P := fun t => ‖L‖ * 2^(m+0) * B * t < r)
    (he.eventually (gt_mem_nhds (by simpa)))
  refine ⟨ε.val,ε.property,fun f hf hc x => ?_⟩
  by_cases hx : x ∈ outer a
  · exact (((H x hx).growth (j := 0) (t := 1) le_rfl).bilin
      ((hc x hx).growth (j := 0) le_rfl) le_rfl (Reg.of_global h.smooth) (Reg.of_global hf) L).low.mono
        le_rfl hε.le
  · rw [control_iff,jet_zero ((h.off_outer f).near isClosed_closedBall hx),norm_zero]
    exact hr.le
end Wave3.PeriodicMetrics
