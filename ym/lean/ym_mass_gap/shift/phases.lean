module

public import ym_mass_gap.shift.transfer
public import ym_mass_gap.periodic_phase

/-!
# From a shifted periodic trace to the spectrum in every phase

No decay is required of individual phases. Full support and continuity
pass a bound on a positive mixture even to a phase of measure zero.
The matching below concerns translated differences, with no restriction
on the energy support except nonnegative energy.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Real Set Filter Topology
open YMMassGap.Periods

namespace YMMassGap.Shift

/-- At each fixed separation, positive-mode sections of the periodic
trace approximate the unselected reading. A bounds the translation
contrast and C the two endpoint moments. The same constants work for
every separation and every accuracy. Rounding up to an even link
separation is allowed. -/
def Approx (γ : ℝ) (k : ℕ) (u : ℕ → ℝ) : Prop :=
  ∃ A C : ℝ, ∀ n : ℕ, ∀ ε : ℝ, 0 < ε →
    ∃ (m : ℕ) (D : Table (Fin m)) (s : ℝ), (n:ℝ) ≤ s ∧ 2*s ≤ D.T ∧
      exp (γ*D.T) * D.contrast ≤ A ∧ D.Bounds k C ∧ |u n - D.reading s| ≤ ε

def rate (γ : ℝ) (k : ℕ) := (k:ℝ)*(γ/(k+1 : ℝ))

theorem Approx.bounded {γ : ℝ} {k : ℕ} {u : ℕ → ℝ} (h : Approx γ k u)
    (hp : 0 ≤ γ) : ∃ M, ∀ n : ℕ, exp (rate γ k * n) * u n ≤ M := by
  obtain ⟨A,C,t⟩ := h
  refine ⟨4*A + 32*C, fun n => ?_⟩
  let w := exp (rate γ k * n)
  have hw : 0 < w := exp_pos _
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨_,D,s,hs,ht,hc,hD,hu⟩ := t n (ε/w) (div_pos he hw)
  have g : γ = (k+1 : ℝ)*(γ/(k+1 : ℝ)) := (mul_div_cancel₀ _ (by positivity)).symm
  have b : w * D.reading s ≤ 4*A + 32*C := by
    refine le_trans ?_ (D.estimate ((Nat.cast_nonneg n).trans hs) ht (by positivity) g hc hD)
    refine mul_le_mul_of_nonneg_right (exp_monotone
      (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (k:ℝ)*(γ/(k+1 : ℝ))))) ?_
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (D.wt_nonneg s i j) (sq_nonneg _)
  have u' := (le_div_iff₀ hw).mp (abs_le.mp hu).2
  change w * u n ≤ _
  linarith only [u', b]

/-- Physical time is measured in fixed units. -/
def laplace (ρ : Measure ℝ) (n : ℕ) := ∫ E, exp (-(n:ℝ)*E) ∂ρ

def tilt (ρ : Measure ℝ) (d : ℝ) (n : ℕ) := exp (d*n) * laplace ρ n

section Spectrum
variable {ρ : Measure ℝ} [IsFiniteMeasure ρ] (hn : ∀ᵐ E ∂ρ, 0 ≤ E)
include hn

theorem integrable_exp (d : ℝ) (n : ℕ) :
    Integrable (fun E => exp ((n:ℝ) * (d-E))) ρ := by
  apply Integrable.of_bound (by fun_prop) (exp ((n:ℝ)*d))
  filter_upwards [hn] with E hE
  rw [Real.norm_of_nonneg (exp_pos _).le, exp_le_exp]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ hE) (Nat.cast_nonneg _)

omit hn [IsFiniteMeasure ρ] in
theorem tilt_eq (d : ℝ) (n : ℕ) :
    tilt ρ d n = ∫ E, exp ((n:ℝ) * (d-E)) ∂ρ := by
  unfold tilt laplace
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun E => by dsimp only; rw [← exp_add]; congr 1; ring)

theorem convex (d : ℝ) : ConvexLoss (tilt ρ d) := by
  constructor
  · intro n
    rw [tilt_eq]
    exact integral_nonneg fun _ => (exp_pos _).le
  apply monotone_nat_of_le_succ
  intro n
  simp only [tilt_eq]
  have hi := integrable_exp hn d
  rw [← integral_sub (hi _) (hi _), ← integral_sub (hi _) (hi _)]
  apply integral_mono ((hi _).sub (hi _)) ((hi _).sub (hi _))
  intro E
  simp only [Pi.sub_apply, Nat.cast_add, Nat.cast_one, add_mul, one_mul, exp_add]
  linarith only [mul_nonneg (exp_pos ((n:ℝ)*(d-E))).le (sq_nonneg (exp (d-E)-1))]

/-- A bound at the integers excludes the entire half-line below d,
including energy zero for a translated difference. -/
theorem no_low {d M : ℝ} (bound : ∀ n, tilt ρ d n ≤ M) :
    ρ (Iio d) = 0 := by
  have cover : Iio d = ⋃ k : ℕ, Iic (d - (k+1 : ℝ)⁻¹) := by
    ext x
    simp only [mem_Iio, mem_iUnion, mem_Iic]
    constructor
    · intro h
      obtain ⟨k,hk⟩ := exists_nat_one_div_lt (sub_pos.mpr h)
      rw [one_div] at hk
      exact ⟨k,by linarith⟩
    · rintro ⟨k,hk⟩
      linarith only [hk, show 0 < (k+1 : ℝ)⁻¹ by positivity]
  rw [cover]
  refine measure_iUnion_null fun k => ?_
  let b := (k+1 : ℝ)⁻¹
  let B := Iic (d-b)
  have bp : 0 < b := by unfold b; positivity
  have low (n : ℕ) : ρ.real B * exp ((n:ℝ)*b) ≤ M := by
    apply le_trans _ (bound n)
    rw [tilt_eq]
    have hi := integrable_exp hn d n
    apply le_trans _ (setIntegral_le_integral (s := B) hi
      (Eventually.of_forall fun _ => (exp_pos _).le))
    rw [← smul_eq_mul, ← setIntegral_const]
    apply integral_mono_ae (integrable_const _) hi.integrableOn
    filter_upwards [ae_restrict_mem (μ := ρ) (measurableSet_Iic (a:=d-b))] with E hE
    exact exp_monotone (mul_le_mul_of_nonneg_left (by linarith only [show E ≤ d-b from hE] :
      b ≤ d-E) (Nat.cast_nonneg _))
  have hz : ρ.real B ≤ 0 := by
    have lim := (tendsto_exp_atTop.comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const bp)).inv_tendsto_atTop.const_mul M
    rw [mul_zero] at lim
    apply ge_of_tendsto' lim
    intro n
    change ρ.real B ≤ M * (exp ((n:ℝ)*b))⁻¹
    rw [← div_eq_mul_inv]
    exact (le_div_iff₀ (exp_pos _)).mpr (low n)
  exact (measureReal_eq_zero_iff (measure_ne_top ρ B)).mp
    (le_antisymm hz ENNReal.toReal_nonneg)

end Spectrum

section Mixture
variable {A : Type*} [TopologicalSpace A] [MeasurableSpace A] {ν : Measure A}
    [ν.IsOpenPosMeasure]

theorem bounded_phases {u : ℕ → A → ℝ}
    (hi : ∀ n, Integrable (u n) ν) (hc : ∀ n, Continuous (u n))
    (hv : ∀ a, ConvexLoss (fun n => u n a))
    {M : ℝ} (hm : ∀ n, (∫ a, u n a ∂ν) ≤ M) :
    ∀ a n, u n a ≤ u 0 a := by
  let z (n : ℕ) := ∫ a, u n a ∂ν
  have inc : Monotone (fun n => z (n+1) - z n) := by
    intro n m h
    dsimp only [z]
    rw [← integral_sub (hi _) (hi _), ← integral_sub (hi _) (hi _)]
    exact integral_mono ((hi _).sub (hi _)) ((hi _).sub (hi _)) fun a => (hv a).2 h
  have anti (n) : z (n+1) ≤ z n := by
    by_contra! bad
    obtain ⟨m,hm'⟩ := exists_nat_gt ((M-z n)/(z (n+1)-z n))
    rw [div_lt_iff₀ (sub_pos.mpr bad)] at hm'
    have h (j : ℕ) : z n + j*(z (n+1)-z n) ≤ z (n+j) := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Nat.cast_succ, ← Nat.add_assoc]
        linarith only [ih, show z (n+1)-z n ≤ z (n+j+1)-z (n+j) from
          inc (Nat.le_add_right n j)]
    exact (not_lt_of_ge (show z (n+m) ≤ M from hm _)) (by linarith only [h m,hm'])
  have ht := mixture_convex hi hc hv (Eventually.of_forall anti).frequently
  intro a n
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact (ht a n).trans ih

/-- rho is the collection of laws of one translated word difference
across phases. No uniformity of the constants in the word is needed. -/
structure Family (ν : Measure A) (ρ : A → Measure ℝ) : Prop where
  finite : ∀ a, IsFiniteMeasure (ρ a)
  nonneg : ∀ a, ∀ᵐ E ∂ρ a, 0 ≤ E
  integ : ∀ n, Integrable (fun a => laplace (ρ a) n) ν
  cont : ∀ n, Continuous (fun a => laplace (ρ a) n)

def mix (ν : Measure A) (ρ : A → Measure ℝ) (n : ℕ) := ∫ a, laplace (ρ a) n ∂ν

theorem Family.exclusion {ρ : A → Measure ℝ} (h : Family ν ρ)
    {γ : ℝ} {k : ℕ} (hp : 0 ≤ γ) (p : Approx γ k (mix ν ρ)) (a : A) :
    ρ a (Iio (rate γ k)) = 0 := by
  have := h.finite
  let u := fun n a => tilt (ρ a) (rate γ k) n
  obtain ⟨M,hM⟩ := p.bounded hp
  have hu (n) : (∫ a, u n a ∂ν) ≤ M := by
    unfold u tilt
    rw [integral_const_mul]
    exact hM n
  exact no_low (h.nonneg a) (bounded_phases (u:=u)
    (fun n => (h.integ n).const_mul _) (fun n => continuous_const.mul (h.cont n))
    (fun i => convex (h.nonneg i) _) hu a)

/-- All fixed moments recover the full exponent, without taking moments
of growing order at any fixed lattice size. -/
theorem Family.full {ρ : A → Measure ℝ} (h : Family ν ρ)
    {γ : ℝ} (hp : 0 < γ) (p : ∀ k, Approx γ k (mix ν ρ)) (a : A) :
    ρ a (Iio γ) = 0 := by
  have sub : Iio γ ⊆ ⋃ k : ℕ, Iio (rate γ k) := by
    intro x hx
    obtain ⟨k,hk⟩ := exists_nat_gt (γ / (γ-x))
    rw [div_lt_iff₀ (sub_pos.mpr (show x < γ from hx))] at hk
    refine mem_iUnion.mpr ⟨k,?_⟩
    unfold rate
    rw [mem_Iio, ← mul_div_assoc, lt_div_iff₀ (by positivity)]
    nlinarith only [hk, show x < γ from hx]
  exact measure_mono_null sub (measure_iUnion_null fun k => h.exclusion hp.le (p k) a)

end Mixture

end YMMassGap.Shift
