import ShiftRealizes

/-!
A short continuum criterion for a positive edge. Only the two- and four-copy
bounds are used. The other phases need elementary reflection inequalities
for scalar readings. No Hilbert spaces, vector construction or spectral
identifications in those phases enter this proof.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open YangMills YangMills.Wilson MeasureTheory Filter Set Real
open YMMassGap.OpenAIContinuumAdapter

namespace YMMassGap.Shift.OpenAI

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}
    {q : ℕ → ℕ} {B : Maxwell.Reference g} {lat : WilsonData B C}
    {F : PeriodPointTable C} {γ : ℝ}

/-- The diagonal of a reflected Euclidean word and the square of that
word minus a real multiple of its unit time translate. -/
def Reflected (f : ℕ → ℝ) : Prop :=
  (∀ n, 0 ≤ f n) ∧ ∀ n : ℕ, ∀ c : ℝ, 0 ≤ c →
    0 ≤ f n - 2*c*f (n+1) + c^2*f (n+2)

theorem Reflected.tilted {f : ℕ → ℝ} (h : Reflected f) (d : ℝ) :
    Periods.ConvexLoss (fun n => exp (d*n) * f n) := by
  refine ⟨fun n => mul_nonneg (exp_pos _).le (h.1 n), monotone_nat_of_le_succ ?_⟩
  intro n
  have b := mul_nonneg (exp_pos (d*n)).le (h.2 n (exp d) (exp_pos _).le)
  simp only [Nat.cast_add, Nat.cast_one, mul_add, mul_one, exp_add]
  linarith only [b]

/-- At the selected character it suffices to dominate the translated
Laplace values by one local word times a fixed finite constant. -/
def SimpleMatch (T : Hierarchy C) (q : ℕ → ℕ) :=
  ∃ D : Set T.H.carrier, Dense (Submodule.span ℂ D : Set T.H.carrier) ∧
    ∀ u ∈ D, ∃ (W : LocalData C q 1) (c : ℝ), 0 ≤ c ∧
      (∀ a, Reflected (fun n => (W.expr n).value T (some a))) ∧
      ∀ n, laplace ((T.theory.energyMomentum.diagonal (diff T.theory 1 u)).map time) n ≤
        c * (W.expr n).value T (some T.selected)

/-- A nonnegative energy measure gives the scalar reflection tests by
discrete convexity. This is only used to compare the two interfaces. -/
theorem reflected_laplace {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    (hn : ∀ᵐ E ∂ρ, 0 ≤ E) : Reflected (laplace ρ) := by
  have pos (n : ℕ) : 0 ≤ laplace ρ n := integral_nonneg fun _ => (exp_pos _).le
  refine ⟨pos, fun n c hc => ?_⟩
  rcases hc.eq_or_lt with h|h
  · subst c
    simpa using pos n
  have b := (YMMassGap.Shift.convex hn (log c)).2 (Nat.le_succ n)
  simp only [tilt, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one, mul_add, mul_one, exp_add, exp_log h] at b
  apply le_of_mul_le_mul_left _ (exp_pos (log c * n))
  rw [mul_zero]
  linarith only [b]

/-- Every old identification at just k = 1 gives the simplified input. -/
theorem Identified.simple (h : Identified T q 1) : SimpleMatch T q := by
  obtain ⟨D,d,t⟩ := h
  refine ⟨D,d,fun u hu => ?_⟩
  obtain ⟨W,ρ,fin,nn,eq,f⟩ := t u hu
  refine ⟨W,1,zero_le_one,fun a => ?_,fun n => ?_⟩
  · simp_rw [← f]
    exact reflected_laplace (nn a)
  · rw [← eq,one_mul,f]

theorem simple_projection (he : EvenPeriods C) (hq : StrictMono q)
    (fixed : FixedPointReturns C F) (lim : ContinuumLimit lat F q T)
    (hp : 0 < γ) (test : Pass (model C he q).R ((model C he q).cost C.haar) γ)
    (link : SimpleMatch T q) :
    T.theory.energyMomentum.projection (time ⁻¹' Ioo 0 (γ/2)) = 0 := by
  have r := lim.reconstruction
  have := r.normalized
  have := r.fullSupport
  let S := openai_wightman_to_stripped_spectral_core T.theory r.axioms.w0 r.axioms.w1
  obtain ⟨D,dense,h⟩ := link
  refine projection_zero T.theory r.axioms.w0 (by norm_num : (0:ℝ) < 1) dense ?_
  intro u hu
  obtain ⟨W,c,hc,rp,le⟩ := h u hu
  let v := fun (n : ℕ) a => exp (γ/2*n) * (W.expr n).value T (some a)
  have ct (n) : Continuous (v n) := continuous_const.mul ((W.expr n).cont r)
  obtain ⟨M,hm⟩ := (W.samples he hq fixed lim).bounded hp.le test
  have avg (n) : (∫ a, v n a ∂T.phaseMeasure) ≤ M := by
    unfold v
    rw [integral_const_mul, (W.expr n).mixture r]
    have e : rate γ 1 = γ/2 := by norm_num [rate]
    simpa only [e] using hm n
  have bound := bounded_phases (fun n => (ct n).integrable_of_hasCompactSupport
    (.of_compactSpace _)) ct (fun a => (rp a).tilted (γ/2)) avg T.selected
  let z := diff T.theory 1 u
  let fin := S.diag_finite z
  refine measure_mono_null Ioo_subset_Iio_self
    (no_low (S.diag_nonneg z) (M := c * v 0 T.selected) ?_)
  intro n
  unfold tilt
  refine (mul_le_mul_of_nonneg_left (le n) (exp_pos _).le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (bound n) hc

theorem simple_selected {run : Construction g} (r : run.Realizes B)
    (hp : 0 < γ) (test : Test run.family γ) :
    ∃ (p : ℕ → ℕ) (h : StrictMono p),
      let v := run.refine p h
      v.hierarchy.theory.Axioms ∧
      (SimpleMatch v.hierarchy (p ∘ v.indices) → Edge v.hierarchy (γ/2)) := by
  obtain ⟨schedule,lat,F,fixed,limit⟩ := r
  have he : EvenPeriods run.family :=
    fun p => dvd_trans (by decide : 2 ∣ 4) (schedule.periodFour p)
  obtain ⟨p,h,pay⟩ := select run.family he test
  let v := run.refine p h
  have l : ContinuumLimit lat F (p ∘ v.indices) v.hierarchy := limit p h
  have recn := l.reconstruction
  refine ⟨p,h,recn.axioms,fun link => ?_⟩
  have gap := simple_projection he (h.comp v.increasing) fixed l hp (pay v.indices) link
  exact ⟨gap, sharp v.hierarchy.theory recn.axioms.w0 recn.axioms.w1 recn.faithful _
    (trace_label recn l.trace) l.trace.centered (by positivity) gap⟩

section Localization
variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {ν : Measure X} [IsFiniteMeasure ν] [ν.IsOpenPosMeasure]

/-- Localize a real reflection inequality using polynomial weights.
Positive weighted averages suffice, even for characters of zero point mass. -/
theorem localize_reflection {f : X → ℝ} (hf : Continuous f)
    (test : ∀ t : ℝ, 0 < t → ∀ n : ℕ, 0 ≤ ∫ x, f x * (1 - t*f x)^(2*n) ∂ν) :
    ∀ x, 0 ≤ f x := by
  obtain ⟨K,hK⟩ := (isCompact_range hf).bddAbove
  let t := (max 1 K)⁻¹
  have ht : 0 < t := by unfold t; positivity
  let g (x : X) := (min 0 (f x))^2
  have cg : Continuous g := (continuous_const.min hf).pow 2
  have ig : Integrable g ν := cg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have nn (x : X) : 0 ≤ g x := sq_nonneg _
  have estimate (n : ℕ) (x : X) :
      f x * (1 - t*f x)^(2*n) ≤ f x - (2*(n:ℝ)*t)*g x := by
    rcases le_total 0 (f x) with h|h
    · simp only [g,min_eq_left h, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero]
      have h1 : t * f x ≤ 1 :=
        (inv_mul_le_iff₀ (by positivity : 0 < max (1:ℝ) K)).mpr
          (by simpa using (hK (mem_range_self x)).trans (le_max_right 1 K))
      exact mul_le_of_le_one_right h (pow_le_one₀ (by linarith)
        (sub_le_self _ (mul_nonneg ht.le h)))
    · have b := one_add_mul_le_pow (show (-2:ℝ) ≤ -(t*f x) by
        linarith [mul_nonpos_of_nonneg_of_nonpos ht.le h]) (2*n)
      rw [← sub_eq_add_neg] at b
      push_cast at b
      simp only [g, min_eq_right h]
      linarith only [mul_le_mul_of_nonpos_left b h]
  have z : (∫ x, g x ∂ν) = 0 := by
    refine le_antisymm ?_ (integral_nonneg nn)
    by_contra! h
    obtain ⟨n,hn⟩ := exists_nat_gt ((∫ x, f x ∂ν) / (2*t*(∫ x, g x ∂ν)))
    rw [div_lt_iff₀ (by positivity)] at hn
    have ff : Integrable f ν := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have cf : Continuous (fun x => f x * (1-t*f x)^(2*n)) := by fun_prop
    have w := (test t ht n).trans (integral_mono
      (cf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (ff.sub (ig.const_mul _)) (estimate n))
    simp only [Pi.sub_apply] at w
    rw [integral_sub ff (ig.const_mul _), integral_const_mul] at w
    linarith only [hn,w]
  have ae := (integral_eq_zero_iff_of_nonneg nn ig).mp z
  have eq : g = fun _ => 0 := (cg.ae_eq_iff_eq ν continuous_const).mp ae
  intro x
  have e : min 0 (f x) = 0 := sq_eq_zero_iff.mp (congrFun eq x)
  exact e.symm.le.trans (min_le_right _ _)

/-- Optional check using only scalar averages. Use it for the ordinary
reflected word and for each two-term combination of its translates. -/
theorem Reflected.of_averages {f : ℕ → X → ℝ} (hf : ∀ n, Continuous (f n))
    (one : ∀ n, ∀ t : ℝ, 0 < t → ∀ m : ℕ,
      0 ≤ ∫ x, f n x * (1 - t*f n x)^(2*m) ∂ν)
    (two : ∀ n : ℕ, ∀ c : ℝ, 0 ≤ c →
      let g := fun x => f n x - 2*c*f (n+1) x + c^2*f (n+2) x
      ∀ t : ℝ, 0 < t → ∀ m : ℕ, 0 ≤ ∫ x, g x * (1 - t*g x)^(2*m) ∂ν)
    (x : X) : Reflected (fun n => f n x) := by
  refine ⟨fun n => localize_reflection (hf n) (one n) x, fun n c hc => ?_⟩
  exact localize_reflection
    (((hf n).sub (continuous_const.mul (hf (n+1)))).add (continuous_const.mul (hf (n+2))))
    (two n c hc) x

end Localization

end YMMassGap.Shift.OpenAI

#print axioms YMMassGap.Shift.OpenAI.Reflected.tilted
#print axioms YMMassGap.Shift.OpenAI.reflected_laplace
#print axioms YMMassGap.Shift.OpenAI.Identified.simple
#print axioms YMMassGap.Shift.OpenAI.simple_projection
#print axioms YMMassGap.Shift.OpenAI.simple_selected
#print axioms YMMassGap.Shift.OpenAI.localize_reflection
#print axioms YMMassGap.Shift.OpenAI.Reflected.of_averages
