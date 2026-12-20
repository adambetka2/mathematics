module

public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Complex.RemovableSingularity
public import ym_mass_gap.shift.vanishing
public import ym_mass_gap.shift.run

/-!
# A complex estimate on one pair of Wilson integrals

The relative phase condition is sufficient. A bounded analytic
multiple of the relative contrast also works and allows poles.
The cost of that multiplier is measured only at the physical coupling.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open MeasureTheory Metric Real Filter Set
open scoped Topology
open YMMassGap.Torus

namespace YMMassGap.Shift

/-- Only the order along the positive real ray enters. No uniformity
of the local constants in the order or the box is necessary. -/
theorem ray_schwarz {f : ℂ → ℂ} {n : ℕ} {B : ℝ} {w : ℂ}
    (hd : DifferentiableOn ℂ f (ball 0 1)) (hb : ∀ z ∈ ball (0:ℂ) 1, ‖f z‖ ≤ 1)
    (h : ∀ᶠ x : ℝ in 𝓝[>] (0:ℝ), ‖f x‖ ≤ B*x^n) (hw : w ∈ ball (0:ℂ) 1) :
    ‖f w‖ ≤ ‖w‖^n := by
  induction n generalizing f with
  | zero => simpa using hb _ hw
  | succ n ih =>
    have hc := hd.continuousOn.continuousAt (ball_mem_nhds _ zero_lt_one)
    have h₁ : Tendsto (fun x : ℝ => ‖f x‖) (𝓝[>] 0) (𝓝 ‖f 0‖) := by
      have h₀ : Tendsto Complex.ofReal (𝓝[>] 0) (𝓝 0) := by
        simpa using (Complex.continuous_ofReal.tendsto 0).mono_left
          (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
      exact (hc.tendsto.comp h₀).norm
    have h₂ : Tendsto (fun x : ℝ => B*x^(n+1)) (𝓝[>] 0) (𝓝 0) := by
      have u : Continuous (fun x : ℝ => B*x^(n+1)) := by fun_prop
      simpa using (u.continuousWithinAt (x:=(0:ℝ)) (s:=Ioi 0)).tendsto
    have e : f 0 = 0 := norm_le_zero_iff.mp (le_of_tendsto_of_tendsto h₁ h₂ h)
    have mp : MapsTo f (ball 0 1) (closedBall (f 0) 1) := by
      intro z hz
      simpa [e,mem_closedBall] using hb z hz
    have eq (z : ℂ) : ‖z‖ * ‖dslope f 0 z‖ = ‖f z‖ := by
      simpa only [sub_zero, e, norm_smul] using congrArg (fun z : ℂ => ‖z‖) (sub_smul_dslope f 0 z)
    have d : DifferentiableOn ℂ (dslope f 0) (ball 0 1) :=
      (Complex.differentiableOn_dslope (ball_mem_nhds _ zero_lt_one)).mpr hd
    have b : ∀ z ∈ ball (0:ℂ) 1, ‖dslope f 0 z‖ ≤ 1 :=
      fun z hz => by simpa using Complex.norm_dslope_le_div_of_mapsTo_ball hd mp hz
    have l : ∀ᶠ x : ℝ in 𝓝[>] (0:ℝ), ‖dslope f 0 x‖ ≤ B*x^n := by
      filter_upwards [h,self_mem_nhdsWithin] with x hx (px : 0 < x)
      rw [← eq, Complex.norm_real,Real.norm_eq_abs,abs_of_pos px,pow_succ',mul_left_comm B] at hx
      exact le_of_mul_le_mul_left hx px
    rw [← eq,pow_succ']
    exact mul_le_mul_of_nonneg_left (ih d b l) (norm_nonneg _)

/-- The Cayley transform, oriented to vanish when the
shifted and ordinary integrals agree. -/
def cayley (q : ℂ) := (1-q)/(1+q)

theorem cayley_ne {q : ℂ} (hq : 0 ≤ q.re) : 1+q ≠ 0 := by
  intro e
  have h := congrArg Complex.re e
  simp at h
  linarith

theorem cayley_norm {q : ℂ} (hq : 0 ≤ q.re) : ‖cayley q‖ ≤ 1 := by
  rw [cayley,norm_div,div_le_iff₀ (norm_pos_iff.mpr (cayley_ne hq)),one_mul]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  simp [Complex.sq_norm,Complex.normSq_apply]
  linarith

theorem cayley_real {d : ℝ} (hd : 0 ≤ d) (hb : d ≤ 2) :
    ‖cayley ↑(1-d/2)‖ = d/(4-d) := by
  have h : (cayley ↑(1-d/2)) = (↑(d/(4-d)) : ℂ) := by
    have e : (1-(1-d/2))/(1+(1-d/2)) = d/(4-d) := by
      have ha : 0 < 4-d := by linarith
      have hh : 0 < 1+(1-d/2) := by linarith
      field_simp
      ring
    rw [← e]
    simp [cayley]
  rw [h,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
    (div_nonneg hd (by linarith))]


/-- A parameter on the radial interval [0,r] running from the product
Haar point to the prescribed physical Wilson weight. -/
structure Path (r : ℝ) (b : ℝ → ℝ) : Prop where
  start : b 0 = 0
  stop : b r = 1
  cont : ContinuousAt b 0
  slope : ∃ M : ℝ, 0 < M ∧ ∀ᶠ x : ℝ in 𝓝[>] 0, |b x| ≤ M*x

/-- An analytic multiplier U may cancel poles and damp boundary
growth. Its size c at the testing point is the only cost. -/
def Compensated (d : ℝ → ℝ) (r c : ℝ) :=
  ∃ (b : ℝ → ℝ) (U V : ℂ → ℂ), Path r b ∧
    DifferentiableOn ℂ U (ball 0 1) ∧ DifferentiableOn ℂ V (ball 0 1) ∧
    (∀ z ∈ ball (0:ℂ) 1, ‖V z‖ ≤ 1) ∧ c ≤ ‖U r‖ ∧
    ∀ x ∈ Icc 0 r, V x = U x * cayley ↑(1-d (b x)/2)

/-- A sufficient condition involving only the relative complex phase.
The shared analytic factors of the two partition functions disappear. -/
def Aligned (d : ℝ → ℝ) (r : ℝ) :=
  ∃ (b : ℝ → ℝ) (Q : ℂ → ℂ), Path r b ∧ DifferentiableOn ℂ Q (ball 0 1) ∧
    (∀ z ∈ ball (0:ℂ) 1, 0 ≤ (Q z).re) ∧
    ∀ x ∈ Icc 0 r, Q x = ↑(1-d (b x)/2)

variable {r c : ℝ} {d : ℝ → ℝ}

theorem Aligned.unit (h : Aligned d r) : Compensated d r 1 := by
  obtain ⟨b,Q,p,qd,qp,e⟩ := h
  refine ⟨b,fun _ => 1,cayley ∘ Q,p,differentiableOn_const _,
    (differentiableOn_const _ |>.sub qd).div
      (differentiableOn_const _ |>.add qd) (fun z hz => cayley_ne (qp z hz)),
    fun z hz => cayley_norm (qp z hz),by simp,fun x hx => ?_⟩
  simp [e x hx]

theorem Compensated.bound (h : Compensated d r c) (hr : 0 < r) (hs : r < 1)
    (bounds : ∀ b, 0 ≤ d b ∧ d b ≤ 2) {n : ℕ}
    (unit : ∃ B : ℝ, 0 < B ∧ ∀ᶠ b : ℝ in 𝓝 0, d b ≤ 4*(B*|b|)^n) :
    c * d 1 ≤ 4 * r^n := by
  obtain ⟨b,U,V,p,du,dv,bv,cu,e⟩ := h
  obtain ⟨B,hB,f⟩ := unit
  obtain ⟨M,hM,m⟩ := p.slope
  have eq (x) (hx : x ∈ Icc 0 r) : ‖V x‖ = ‖U x‖ * (d (b x)/(4-d (b x))) := by
    rw [e x hx,norm_mul,cayley_real (bounds _).1 (bounds _).2]
  have atzero : Tendsto b (𝓝[>] 0) (𝓝 0) := by
    simpa [p.start] using (p.cont.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0)))
  have far : Tendsto (fun x : ℝ => ‖U x‖) (𝓝[>] 0) (𝓝 ‖U 0‖) := by
    have hc := du.continuousOn.continuousAt (ball_mem_nhds _ zero_lt_one)
    have h₀ : Tendsto Complex.ofReal (𝓝[>] 0) (𝓝 0) := by
      simpa using (Complex.continuous_ofReal.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    exact (hc.tendsto.comp h₀).norm
  have small : ∀ᶠ x : ℝ in 𝓝[>] 0, ‖V x‖ ≤ ((‖U 0‖+1)*(4*(B*M)^n))*x^n := by
    filter_upwards [Ioc_mem_nhdsGT hr,m,atzero.eventually f,
      far.eventually (gt_mem_nhds (lt_add_one ‖U 0‖))] with x hx h1 h2 h3
    rw [eq x ⟨hx.1.le,hx.2⟩,mul_assoc,mul_assoc (4:ℝ), ← mul_pow, mul_assoc B]
    have l := bounds (b x)
    refine mul_le_mul h3.le ?_ (div_nonneg l.1 (by linarith [l.2])) (by positivity)
    apply le_trans (div_le_self l.1 (by linarith [l.2] : 1 ≤ 4-d (b x))) (h2.trans ?_)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left h1 hB.le) n) (by norm_num)
  have w : (r:ℂ) ∈ ball (0:ℂ) 1 := by simpa [mem_ball,abs_of_pos hr] using hs
  have out := ray_schwarz dv bv small w
  rw [eq r ⟨hr.le,le_rfl⟩,p.stop,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr] at out
  have l := bounds 1
  rw [← mul_div_assoc,div_le_iff₀ (by linarith [l.2] : 0 < 4-d 1)] at out
  exact (mul_le_mul_of_nonneg_right cu l.1).trans (out.trans (by
    linarith only [mul_nonneg (pow_nonneg hr.le n) l.1]))

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {ν : Measure G}
  [IsProbabilityMeasure ν] [ν.IsInvInvariant] [ν.IsOpenPosMeasure]
  {A : Action G} {t h : ℕ} {γ : ℝ}

theorem defect_range (ht : 0 < t) (h : ℕ) (A : Action G) :
    0 ≤ defect A ν t h ∧ defect A ν t h ≤ 2 := by
  obtain ⟨_,_,_,d⟩ := (slab_gluing (ν:=ν) A (spatial t)).levels
  have a := d t ht
  exact ⟨drift_nonneg, drift_le_two a.cont a.pos ((pow_pos a.lp 2).trans_le a.lower)
    (move_cont _) (move_preserving _)⟩

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] in
theorem action_one (A : Action G) : A.at 1 = A := by
  cases A
  simp [Action.at, Action.none, Action.along]

theorem compensated_defect (ht : 0 < t) (hr : 0 < r) (hs : r < 1)
    (u : Compensated (fun b => defect (A.at b) ν t h) r c) :
    c * defect A ν t h ≤ 4 * r^(2*t) := by
  simpa only [action_one] using u.bound hr hs (fun b => defect_range ht h (A.at b))
    (origin ν A ht h)


/-- The extra constant A is independent of the mesh. The exponent η
is allowed to use part of the decay coming from the zero at the origin. -/
theorem compensated_pass {η A₀ : ℝ} (a : Run G)
    (test : ∃ᶠ p in atTop, ∃ᶠ N in atTop,
      0 < (γ+η)*a.R p ∧ 0 < A₀ ∧
      Compensated (fun b => defect ((a.action p N).at b) ν (a.t p N) (a.shift p N))
        (exp (-((γ+η)*a.R p) / (2*(a.t p N:ℝ)))) (exp (-(η*a.R p)) / A₀)) :
    Pass a.R (a.cost ν) γ := by
  refine ⟨4*A₀,test.mono fun p hp => hp.mono fun N hN => ?_⟩
  obtain ⟨hpos,ha,hu⟩ := hN
  have ht := a.tp p N
  have hh : 0 < 2*(a.t p N:ℝ) := by positivity
  have v := compensated_defect ht (exp_pos _) (exp_lt_one_iff.mpr
    (div_neg_of_neg_of_pos (neg_lt_zero.mpr hpos) hh)) hu
  rw [← exp_natCast_mul,Nat.cast_mul,Nat.cast_ofNat,mul_div_cancel₀ _ hh.ne'] at v
  unfold Run.cost
  rw [div_mul_eq_mul_div, div_le_iff₀ ha] at v
  have w := mul_le_mul_of_nonneg_left v (exp_pos ((γ+η)*a.R p)).le
  rwa [← mul_assoc, ← exp_add, show (γ+η)*a.R p + -(η*a.R p) = γ*a.R p by ring,
    ← mul_assoc, mul_left_comm (exp ((γ+η)*a.R p)) 4, ← exp_add,add_neg_cancel,
    exp_zero,mul_one] at w

theorem aligned_pass (a : Run G)
    (test : ∃ᶠ p in atTop, ∃ᶠ N in atTop, 0 < γ*a.R p ∧
      Aligned (fun b => defect ((a.action p N).at b) ν (a.t p N) (a.shift p N))
        (exp (-(γ*a.R p) / (2*(a.t p N:ℝ))))) :
    Pass a.R (a.cost ν) γ := by
  refine compensated_pass (η:=0) (A₀:=1) a (test.mono fun p hp => hp.mono fun N hN => ?_)
  simpa using And.intro hN.1 hN.2.unit

end YMMassGap.Shift
