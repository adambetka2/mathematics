import ShiftRadial
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# From a phase boost integral to stress power decay
The spectral representation, cone, damped integrability and vanishing
boost integral are inputs. Differentiation, averaging and finite tolerances
are derived here. There is no measurable choice of phase spectra.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open Real Set MeasureTheory Filter
open scoped Topology
namespace YMMassGap.Shift.OpenAI.Radial

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {E r : X → ℝ}

def damp (μ : Measure X) (E : X → ℝ) (t : ℝ) :=
  μ.withDensity fun x => ENNReal.ofReal (exp (-t * E x))

theorem damp_integral (hm : Measurable E) (t : ℝ) (g : X → ℝ) :
    (∫ x, g x ∂damp μ E t) = ∫ x, exp (-t*E x) * g x ∂μ := by
  unfold damp
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp)]
  simp only [ENNReal.toReal_ofReal (exp_pos _).le, smul_eq_mul]

theorem damp_int (hm : Measurable E) {t : ℝ} {g : X → ℝ}
    (h : Integrable g (damp μ E t)) :
    Integrable (fun x => exp (-t*E x)*g x) μ := by
  unfold damp at h
  rw [integrable_withDensity_iff_integrable_smul' (by fun_prop) (by simp)] at h
  simpa only [ENNReal.toReal_ofReal (exp_pos _).le, smul_eq_mul] using h

/-- Dominate all derivatives near t by the first moment at t/2. -/
theorem laplace (hm : Measurable E) (cone : ∀ x, 0 ≤ E x)
    {w : X → ℝ}
    (mass : ∀ t, 0 < t → Integrable w (damp μ E t))
    (moment : ∀ t, 0 < t → Integrable (fun x => E x * w x) (damp μ E t))
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => ∫ x, w x ∂damp μ E s)
      (-(∫ x, E x * w x ∂damp μ E t)) t := by
  let F (s : ℝ) (x : X) := exp (-s*E x) * w x
  let G (s : ℝ) (x : X) := -(exp (-s*E x) * (E x*w x))
  have g (s : ℝ) (hs : 0 < s) : Integrable (G s) μ := (damp_int hm (moment s hs)).neg
  have h : HasDerivAt (fun s => ∫ x, F s x ∂μ) (∫ x, G t x ∂μ) t := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F) (F' := G) (bound := fun x => ‖G (t/2) x‖)
      (Ioi_mem_nhds (half_lt_self ht)) ?_ (damp_int hm (mass t ht))
      (g t ht).aestronglyMeasurable ?_ (g _ (half_pos ht)).norm ?_).2
    · filter_upwards [Ioi_mem_nhds ht] with s hs
      exact (damp_int hm (mass s hs)).aestronglyMeasurable
    · refine Eventually.of_forall fun x s hs => ?_
      simp only [G, norm_neg, norm_mul, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
      exact mul_le_mul_of_nonneg_right
        (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (le_of_lt hs)) (cone x)))
        (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    · refine Eventually.of_forall fun x s _ => ?_
      convert ((((hasDerivAt_id' s).neg.mul_const (E x)).exp).mul_const (w x)) using 1
      unfold G
      simp only [Pi.neg_apply]
      ring
  simp_rw [damp_integral hm]
  unfold G at h
  rw [integral_neg] at h
  exact h

theorem phase_power (hm : Measurable E) (cone : ∀ x, 0 ≤ r x ∧ r x ≤ E x)
    (w : ∀ t, 0 < t → Integrable (fun x => weight (r x)) (damp μ E t))
    (e : ∀ t, 0 < t → Integrable (fun x => E x * weight (r x)) (damp μ E t))
    (z : ∀ t, 0 < t → Integrable (fun x => (t * (r x)^2 / E x + (r x)^2 / (E x)^2 - 7) *
        weight (r x) - radial (r x)) (damp μ E t))
    (boost : ∀ t, 0 < t → (∫ x, (t * (r x)^2 / E x + (r x)^2 / (E x)^2 - 7) *
        weight (r x) - radial (r x) ∂damp μ E t) = 0) :
    AntitoneOn (fun t => (t+1)^8 * ∫ x, weight (r x) ∂damp μ E t) (Ioi 0) := by
  apply power (d := fun t => -(∫ x, E x * weight (r x) ∂damp μ E t))
  · exact fun _ ht => laplace hm (fun x => (cone x).1.trans (cone x).2) w e ht
  · intro t ht
    rw [neg_neg]
    exact cost ht cone (w t ht) (e t ht) (z t ht) (boost t ht)

open YangMills YangMills.Wilson YangMills.Reconstruction TubeWave Ward
variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

/-- Radial data for a single phase, only linked to the stress readings
at the countably many required times. -/
structure Spectrum (a : ℕ → ℝ) where
  Space : Type
  measurable : MeasurableSpace Space
  law : @Measure Space measurable
  energy : Space → ℝ
  radius : Space → ℝ
  energy_meas : @Measurable Space ℝ measurable _ energy
  cone : ∀ x, 0 ≤ radius x ∧ radius x ≤ energy x
  mass : ∀ t, 0 < t → Integrable (fun x => weight (radius x)) (damp law energy t)
  moment : ∀ t, 0 < t → Integrable (fun x => energy x * weight (radius x)) (damp law energy t)
  integrable : ∀ t, 0 < t → Integrable (fun x =>
    (t * (radius x)^2 / energy x + (radius x)^2 / (energy x)^2 - 7) *
      weight (radius x) - radial (radius x)) (damp law energy t)
  boost : ∀ t, 0 < t → (∫ x, (t * (radius x)^2 / energy x + (radius x)^2 / (energy x)^2 - 7) *
        weight (radius x) - radial (radius x) ∂damp law energy t) = 0
  read : ∀ n : ℕ, a n = 2 * ∫ x, weight (radius x) ∂damp law energy (n+2)

def factor (n l : ℕ) := (((n:ℝ)+3)/(n+l+3))^8

theorem Spectrum.bound {a : ℕ → ℝ} (s : Spectrum a) (n l : ℕ) :
    a (n+l) ≤ factor n l * a n := by
  let inst := s.measurable
  have b := phase_power s.energy_meas s.cone s.mass s.moment s.integrable s.boost
    (show (n:ℝ)+2 ∈ Ioi (0:ℝ) from by rw [mem_Ioi]; positivity)
    (show (n:ℝ)+l+2 ∈ Ioi (0:ℝ) from by rw [mem_Ioi]; positivity)
    (by linarith [Nat.cast_nonneg (α := ℝ) l])
  dsimp only at b
  rw [show (n:ℝ)+2+1 = n+3 by ring, show (n:ℝ)+l+2+1 = n+l+3 by ring] at b
  rw [s.read, s.read, Nat.cast_add, factor, div_pow, div_mul_eq_mul_div,
    le_div_iff₀ (by positivity)]
  linarith only [b]

def Represented (R : T.Reconstructed) :=
  ∀ x : T.Character, Nonempty (Spectrum (fun n =>
    Block.raw R (originPin (T:=T) (label T)) (some x) n))

/-- The factor cancels before integrating. No measurability of a choice
of spectral data across phases is assumed. -/
theorem averaged (R : T.Reconstructed) (rep : Represented R) (n l : ℕ) :
    measured (label T) R (n+l) ≤ factor n l * measured (label T) R n := by
  have := R.normalized
  let U := originPin (T:=T) (label T)
  have i (k : ℕ) : Integrable (fun x => Block.raw R U (some x) k) T.phaseMeasure :=
    (Block.raw_cont R U (Nat.cast_nonneg k)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have e (k : ℕ) : measured (label T) R k = ∫ x, Block.raw R U (some x) k ∂T.phaseMeasure :=
    (Block.raw_mix R U (Nat.cast_nonneg k)).symm
  rw [e,e,← integral_const_mul]
  apply integral_mono (i _) ((i _).const_mul _)
  intro x
  obtain ⟨s⟩ := rep x
  exact s.bound n l

theorem doubling (R : T.Reconstructed) (rep : Represented R) (n : ℕ) :
    measured (label T) R (2*n+3) ≤ measured (label T) R n / 256 := by
  have b := averaged R rep n (n+3)
  have h : factor n (n+3) = 1/256 := by
    unfold factor
    rw [Nat.cast_add, Nat.cast_ofNat, show ((n:ℝ)+3)/(n+(n+3)+3) = 1/2 by
      field_simp; ring]
    norm_num
  rw [h, show n+(n+3)=2*n+3 by omega] at b
  linarith only [b]

variable {B : Maxwell.Reference g} {D : WilsonData B C} {p : ℕ → ℕ}
    {F : PeriodPointTable C}

theorem finite_power (hp : StrictMono p) (fixed : FixedPointReturns C F)
    (lim : ContinuumLimit D F p T)
    (v : Fin 1 → C.Token) (hv : (originPin (T:=T) (label T)).lifts v)
    (rep : Represented lim.reconstruction) (n l : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ i in iterated, 0 < (stressPair T D hp v n).finite i ∧
      (stressPair T D hp v (n+l)).finite i / (stressPair T D hp v n).finite i ≤
        factor n l + δ := by
  obtain ⟨ph⟩ := lim.vacuumSectors
  have pos := stress_pos lim.reconstruction lim.trace ph n
  have h := stress_limit hp fixed lim v hv
  have ratio := (h (n+l)).div (h n) pos.ne'
  have cmp := (div_le_iff₀ pos).mpr (averaged _ rep n l)
  exact ((h n).eventually_const_lt pos).and
    ((ratio.eventually_lt_const (cmp.trans_lt (lt_add_of_pos_right _ hd))).mono
      fun _ hi => hi.le)

end YMMassGap.Shift.OpenAI.Radial

#print axioms YMMassGap.Shift.OpenAI.Radial.laplace
#print axioms YMMassGap.Shift.OpenAI.Radial.phase_power
#print axioms YMMassGap.Shift.OpenAI.Radial.averaged
#print axioms YMMassGap.Shift.OpenAI.Radial.doubling
#print axioms YMMassGap.Shift.OpenAI.Radial.finite_power
