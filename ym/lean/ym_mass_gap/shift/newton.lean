module

public import ym_mass_gap.shift.halfplane

/-!
# Propagating the exact decay rate to complex time coordinates

Newton interpolation from distinct Euclidean points preserves the
decay rate. The interpolation error is uniform over the whole half
plane, even when the Euclidean constants are not uniform. This proves
analytic propagation without assuming vector-valued holomorphy.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Complex Set Filter Metric
open scoped Topology

namespace YMMassGap.Shift.Wave

variable {γ K r : ℝ} {a c w : ℂ} {s : Set ℂ} {F : ℂ → ℂ → ℂ}

theorem slope_bound {f : ℂ → ℂ} (hr : 0 < r) (ha : a ∈ ball c (r/16))
    (d : DifferentiableOn ℂ f (closedBall c r))
    (b : ∀ u ∈ closedBall c r, ‖f u‖ ≤ K) (hw : w ∈ closedBall c r) :
    ‖dslope f a w‖ ≤ 4*K/r := by
  have ha' : a ∈ ball c r := ball_subset_ball (by linarith : r/16 ≤ r) ha
  have da := (Complex.differentiableOn_dslope
    (closedBall_mem_nhds_of_mem ha')).mpr d
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (da.diffContOnCl_ball subset_rfl) ?_ (by rwa [closure_ball _ hr.ne'])
  intro u hu
  have eq := mem_sphere.mp (frontier_ball_subset_sphere hu)
  have low : r/2 ≤ ‖u-a‖ := by
    rw [← dist_eq_norm]
    linarith only [dist_triangle u a c,eq,mem_ball.mp ha,hr]
  have qa := b a (ball_subset_closedBall ha')
  have qu := b u (mem_closedBall.mpr eq.le)
  have e : ‖u-a‖ * ‖dslope f a u‖ = ‖f u-f a‖ :=
    (norm_smul _ _).symm.trans (congrArg (fun z : ℂ => ‖z‖) (sub_smul_dslope f a u))
  rw [le_div_iff₀ hr]
  linarith only [mul_le_mul_of_nonneg_right low (norm_nonneg (dslope f a u)), e,
    (norm_sub_le _ _).trans (add_le_add qu qa)]

/-- Interpolate at n good parameters in a small ball. The resulting
linear combination is good and the sup error is at most K/2ⁿ. -/
theorem approximate (hr : 0 < r) (hw : w ∈ ball c (r/16))
    (d : ∀ z ∈ closed, DifferentiableOn ℂ (fun u => F u z) (closedBall c r))
    (b : ∀ u ∈ closedBall c r, ∀ z ∈ closed, ‖F u z‖ ≤ K)
    (many : s.Infinite) (near : s ⊆ ball c (r/16))
    (good : ∀ u ∈ s, Fast γ (F u)) (n : ℕ) :
    ∃ g, Fast γ g ∧ ∀ z ∈ closed, ‖F w z - g z‖ ≤ K*(1/2)^n := by
  induction n generalizing F s K with
  | zero =>
    have h := ball_subset_closedBall (ball_subset_ball (by linarith : r/16 ≤ r) hw)
    exact ⟨0,Fast.zero _,by simpa using b w h⟩
  | succ n ih =>
    obtain ⟨a,ha⟩ := many.nonempty
    have na := near ha
    have ha' : a ∈ ball c r := ball_subset_ball (by linarith : r/16 ≤ r) na
    let G := fun u z => dslope (fun x => F x z) a u
    have dg (z) (hz : z ∈ closed) : DifferentiableOn ℂ (fun u => G u z) (closedBall c r) :=
      (Complex.differentiableOn_dslope (closedBall_mem_nhds_of_mem ha')).mpr (d z hz)
    have bg (u) (hu : u ∈ closedBall c r) (z) (hz : z ∈ closed) : ‖G u z‖ ≤ 4*K/r :=
      slope_bound hr na (d z hz) (fun v hv => b v hv z hz) hu
    have gg (u) (hu : u ∈ s \ {a}) : Fast γ (G u) := by
      have e : G u = (u-a)⁻¹ • (F u - F a) := by
        ext z
        rw [show G u z = dslope (fun x => F x z) a u from rfl,dslope_of_ne _ (show u ≠ a from hu.2),
          slope_def_module]
        rfl
      rw [e]
      exact ((good u hu.1).sub (good a ha)).smul _
    obtain ⟨g,hg,eg⟩ := ih dg bg (many.sdiff (finite_singleton a))
      (sdiff_subset.trans near) gg
    refine ⟨F a + (w-a) • g,(good a ha).add (hg.smul _),fun z hz => ?_⟩
    have e : F w z - (F a + (w-a) • g) z = (w-a) * (G w z - g z) := by
      rw [mul_sub]
      change _ = (w-a) • dslope (fun u => F u z) a w - _
      rw [sub_smul_dslope,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      ring
    have small : ‖w-a‖ ≤ r/8 := by
      rw [← dist_eq_norm]
      linarith only [dist_triangle_right w a c,mem_ball.mp hw, mem_ball.mp na]
    rw [e,norm_mul]
    refine (mul_le_mul small (eg z hz) (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [pow_succ]
    field_simp
    ring


theorem local_fast (hγ : 0 ≤ γ) (hr : 0 < r)
    (d : ∀ z ∈ closed, DifferentiableOn ℂ (fun u => F u z) (closedBall c r))
    (h : ∀ u ∈ closedBall c r, DiffContOnCl ℂ (F u) half)
    (b : ∀ u ∈ closedBall c r, ∀ z ∈ closed, ‖F u z‖ ≤ K)
    (many : (ball c (r/16) ∩ {u | Fast γ (F u)}).Infinite) :
    ball c (r/16) ⊆ {u | Fast γ (F u)} := by
  intro u hu
  have hc := ball_subset_closedBall (ball_subset_ball (by linarith : r/16 ≤ r) hu)
  apply fast_limit hγ (h _ hc) (b _ hc)
  intro ε he
  have t : Tendsto (fun n : ℕ => K*(1/2:ℝ)^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 < 1)).const_mul K
  obtain ⟨n,hn⟩ := (t.eventually (gt_mem_nhds he)).exists
  obtain ⟨g,hg,e⟩ := approximate hr hu d b many inter_subset_left (fun _ hx => hx.2) n
  exact ⟨g,hg,fun z hz => (e z hz).trans hn.le⟩

/-- An accumulation set of parameters giving the rate forces it at
every parameter in the same connected region. -/
theorem propagate {U : Set ℂ} (o : IsOpen U) (conn : IsPreconnected U)
    (hγ : 0 ≤ γ) (d : ∀ z ∈ closed, DifferentiableOn ℂ (fun u => F u z) U)
    (h : ∀ u ∈ U, DiffContOnCl ℂ (F u) half)
    (b : ∀ u ∈ U, ∀ z ∈ closed, ‖F u z‖ ≤ K)
    (hc : c ∈ U) (start : ∀ r : ℝ, 0 < r → (ball c r ∩ {u | Fast γ (F u)}).Infinite) :
    ∀ w ∈ U, Fast γ (F w) := by
  let V := {u | Fast γ (F u)}
  have nb (u : ℂ) (hu : u ∈ U) (many : ∀ r : ℝ, 0 < r → (ball u r ∩ V).Infinite) :
      u ∈ interior V := by
    obtain ⟨r,hr,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (o.mem_nhds hu)
    have k : ball u (r/16) ⊆ V := local_fast hγ hr (fun z hz => (d z hz).mono sub)
      (fun a ha => h _ (sub ha)) (fun a ha => b _ (sub ha)) (many _ (by positivity))
    exact mem_interior_iff_mem_nhds.mpr (mem_of_superset (ball_mem_nhds _ (by positivity)) k)
  have incl : U ⊆ interior V := by
    apply conn.subset_of_closure_inter_subset isOpen_interior ⟨c,hc,nb c hc start⟩
    rintro u ⟨cl,hu⟩
    apply nb u hu
    intro r hr
    obtain ⟨a,ha,hi⟩ := mem_closure_iff_nhds.mp cl _ (ball_mem_nhds u hr)
    exact infinite_of_mem_nhds a (inter_mem (isOpen_ball.mem_nhds ha)
      (mem_interior_iff_mem_nhds.mp hi))
  exact fun _ hw => interior_subset (incl hw)

end YMMassGap.Shift.Wave
