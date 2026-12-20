module
public import wave3.periodic_metrics.statement
@[expose] public section
noncomputable section
namespace Wave3.PeriodicMetrics
open Gromov.Targets Gromov.Nash HigherOrderPDE HigherOrderPDE.Engine HigherOrderPDE.HigherIsometric
open Set Filter Topology Metric
open scoped ContDiff
variable {n q m d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {f g : R n → E} {r : ℝ} {a : R n}

lemma Torus.add (hf : Torus f) (hg : Torus g) : Torus (f+g) :=
  ⟨hf.1.add hg.1,fun x z => by simp [hf.2,hg.2]⟩
lemma Torus.sub (hf : Torus f) (hg : Torus g) : Torus (f-g) :=
  ⟨hf.1.sub hg.1,fun x z => by simp [hf.2,hg.2]⟩

lemma Torus.jets (hf : Torus f) (d : ℕ) (x : R n) (z : Lattice n) :
    jet d f (x+shift z) = jet d f x := by
  funext j
  unfold jet
  rw [← iteratedFDeriv_comp_add_right,show (fun y => f (y+shift z)) = f from funext (hf.2 · z)]

def tile (f : R n → E) (x : R n) := ∑ᶠ z : Lattice n, f (x+shift z)
abbrev outer (a : R n) := closedBall a (1/3)
abbrev mid (a : R n) := closedBall a (1/4)
abbrev core (a : R n) := closedBall a (1/8)

omit [NormedSpace ℝ E] in
lemma tile_period (f : R n → E) (x : R n) (z : Lattice n) : tile f (x+shift z) = tile f x := by
  have add (w : Lattice n) : shift (z+w) = shift z + shift w := by ext; simp [shift]
  simpa only [tile,show ∀ w, (Equiv.addLeft z) w = z+w from fun _ => rfl,add,add_assoc] using
    (finsum_comp_equiv (Equiv.addLeft z) (f := fun w => f (x+shift w)))

lemma separate (x : R n) {z w : Lattice n} (h : w ≠ z) :
    1 ≤ dist (x+shift w) (x+shift z) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  rw [dist_add_left,dist_eq_norm]
  refine le_trans ?_ (norm_le_pi_norm (shift w - shift z) i)
  simp only [shift,Pi.sub_apply,Real.norm_eq_abs]
  rcases lt_or_gt_of_ne hi with h'|h'
  · exact le_abs.mpr (.inr (by linarith [show (w i:ℝ)+1 ≤ z i by exact_mod_cast h']))
  · exact le_abs.mpr (.inl (by linarith [show (z i:ℝ)+1 ≤ w i by exact_mod_cast h']))

omit [NormedSpace ℝ E] in
lemma tile_near (hf : Off (outer a) f) (x : R n) (z : Lattice n)
    (hx : dist (x+shift z) a < 1/2) : tile f x = f (x+shift z) := by
  apply finsum_eq_single _ z
  intro w hw
  apply hf
  rw [outer,mem_closedBall,not_le]
  linarith [separate x hw,dist_triangle_right (x+shift w) (x+shift z) a]

lemma tile_germ (a x : R n) :
    ∃ z : Lattice n, ∀ {E : Type} [NormedAddCommGroup E] (f : R n → E),
      Off (outer a) f → tile f =ᶠ[𝓝 x] fun y => f (y+shift z) := by
  by_cases h : ∃ z, dist (x+shift z) a < 1/2
  · obtain ⟨z,hz⟩ := h
    refine ⟨z,fun f hf => ?_⟩
    have hc : Continuous (fun y => dist (y+shift z) a) := by fun_prop
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hz)] with y hy
    exact tile_near hf y z hy
  push Not at h
  refine ⟨0,fun f hf => ?_⟩
  filter_upwards [ball_mem_nhds x (by norm_num : (0:ℝ) < 1/8)] with y hy
  apply finsum_eq_single _ 0
  intro w _
  apply hf
  rw [outer,mem_closedBall,not_le]
  have H := dist_triangle (x+shift w) (y+shift w) a
  rw [dist_add_right,dist_comm x y] at H
  linarith [h w,mem_ball.mp hy]

omit [NormedSpace ℝ E] in
lemma tile_local (hf : Off (outer a) f) {x : R n} (hx : x ∈ outer a) :
    tile f =ᶠ[𝓝 x] f := by
  filter_upwards [isOpen_ball.mem_nhds (show x ∈ ball a (1/2) from
    mem_ball.mpr (by linarith [mem_closedBall.mp hx]))] with y hy
  have e : shift (0 : Lattice n) = 0 := by ext; simp [shift]
  simpa [e] using tile_near hf y 0 (by rw [e,add_zero]; exact mem_ball.mp hy)

lemma tiled (h : ContDiff ℝ ∞ f) (hf : Off (outer a) f) : Torus (tile f) := by
  refine ⟨contDiff_iff_contDiffAt.mpr fun x => ?_,tile_period f⟩
  obtain ⟨z,hz⟩ := tile_germ a x
  exact (h.comp (contDiff_id.add contDiff_const)).contDiffAt.congr_of_eventuallyEq (hz f hf)

lemma small_tile (hf : Off (outer a) f) (h : ∀ x ∈ outer a, Control m f x r) (hr : 0 < r) :
    Small m (tile f) r := by
  intro x i hi
  obtain ⟨z,hz⟩ := tile_germ a x
  rw [((hz f hf).iteratedFDeriv ℝ i).eq_of_nhds,iteratedFDeriv_comp_add_right]
  by_cases he : x+shift z ∈ outer a
  · exact h _ he i hi
  exact (control_iff.mpr (by rw [jet_zero (hf.near isClosed_closedBall he),norm_zero];exact hr.le)
    : Control m f (x+shift z) r) i hi
end Wave3.PeriodicMetrics
