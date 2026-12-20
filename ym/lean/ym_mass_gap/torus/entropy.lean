module

public import ym_mass_gap.torus.weak
public import ym_mass_gap.strip_response.energy

/-!
# Gauge orbit entropy and energy on periodic boxes

The flat-field count and the transfer vacuum give bounds on opposite sides
of the same logarithmic bulk term. Their discrepancy is controlled by one
pressure reading. A change of coupling then controls the Gibbs energy.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Real Topology Filter
open Gromov.Quantum.ThermalScale YMMassGap.RigidityStep YMMassGap.StripResponse
namespace YMMassGap.Torus

/-- Keep the first stretch in the pressure instead of the last. -/
theorem pressure_ge_cube {Z : Table} (h : Rectangles Z) {n : ℕ} (hn : 3 ≤ n) {r : ℝ}
    (line : Line (Z n n n) r) :
    54 * (Z n n n n - n*r) ≤ ThermalBridge.pressure Z n := by
  have big : 3 ≤ 3*n := by omega
  have triple {a b c : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) (hc : 3 ≤ c) :
      Z a b c (3*n) ≤ 3 * Z a b c n := by
    obtain ⟨_,_,hk⟩ := h.box
    have l := hk a b c ha hb hc
    have p := l.pos n hn
    have q := l.anti n (3*n) hn (by omega)
    push_cast at q
    linarith only [p,q]
  have first := line.anti n (3*n) hn (by omega)
  have e₁ := h.x (3*n) (3*n) (3*n) n big big big hn
  have e₂ := h.y n (3*n) (3*n) n hn big big hn
  have e₃ := h.z n n (3*n) n hn hn big hn
  unfold ThermalBridge.pressure ThermalBridge.cube
  push_cast at first
  linarith only [first,triple big big big,triple hn big big,triple hn hn big,e₁,e₂,e₃]

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {ν : Measure G}
  [IsProbabilityMeasure ν] {A : Action G}

/-- Log of the actual integral on the symmetric torus. -/
def logCube (A : Action G) (ν : Measure G) (n : ℕ) (b : ℝ) :=
  table (A.at b) ν n n n n

/-- A tangent inequality obtained inside the finite Haar integral. -/
theorem energy_tangent (A : Action G) (ν : Measure G) [IsProbabilityMeasure ν]
    (n : ℕ) (b y : ℝ) :
    (b-y)*meanEnergy A ν n b ≤ logCube A ν n y - logCube A ν n b := by
  let Z := fun x => torus (A.at x) ν (2*n) (2*n) (2*n) (2*n)
  let μ := links ν (Sites (2*n) (2*n) (2*n) (2*n) × Fin 4)
  let E := total A n
  let f := fun (x : ℝ) U => exp (-(x * E U))
  have pos (x : ℝ) : 0 < Z x := torus_pos _ _ _ _ _
  have int (x : ℝ) : Integrable (f x) μ := ci (continuous_const.mul (total_cont A n)).neg.rexp
  let m := (b-y)*meanEnergy A ν n b
  have h : ∫ U, (((b-y)*E U - m) + 1) * f b U ∂μ ≤
      ∫ U, exp (-m) * f y U ∂μ := by
    refine integral_mono (ci ?_) ((int y).const_mul _) fun U => ?_
    · have hE : Continuous E := total_cont A n
      unfold f
      fun_prop
    refine (mul_le_mul_of_nonneg_right (add_one_le_exp _) (exp_pos _).le).trans_eq ?_
    unfold f
    rw [← exp_add, ← exp_add]
    congr 1
    ring
  have eq (x : ℝ) : ∫ U, f x U ∂μ = Z x := (torus_at A n x).symm
  have ei : Integrable (fun U => E U * f b U) μ :=
    ci ((total_cont A n).mul (continuous_const.mul (total_cont A n)).neg.rexp)
  have cancel : (b-y) * (∫ U, E U * f b U ∂μ) = m * Z b := by
    change _ = (b-y) * ((∫ U, E U * f b U ∂μ) / Z b) * Z b
    rw [mul_assoc, div_mul_cancel₀ _ (pos b).ne']
  simp_rw [add_mul,sub_mul _ m,mul_assoc,one_mul] at h
  have si : Integrable (fun U => (b-y)*(E U*f b U) - m*f b U) μ :=
    (ei.const_mul _).sub ((int b).const_mul _)
  rw [integral_add si (int b),
    integral_sub (ei.const_mul _) ((int b).const_mul _), integral_const_mul,
    integral_const_mul, integral_const_mul, eq, eq, cancel, sub_self, zero_add] at h
  have g := log_le_log (pos b) h
  rw [log_mul (exp_pos _).ne' (pos y).ne', log_exp] at g
  change m ≤ log (Z y) - log (Z b)
  linarith only [g]

variable [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] [ν.IsInvInvariant] [ν.IsOpenPosMeasure]

/-- Same constants for all side lengths and couplings. No hypothesis on
which boxes pass or on the existence of a thermodynamic limit. -/
theorem Sized.entropy (H : Sized A ν) :
    ∃ C > 0, ∀ n : ℕ, 3 ≤ n → ∀ b : ℝ, (H.r₀^4)⁻¹ ≤ b →
      let V := sites4 n n n n
      let F := logCube A ν n b + 3/2*V*H.d*log b
      H.d/2*log b - C*V ≤ F ∧
        F ≤ C*V + ThermalBridge.pressure (table (A.at b) ν) n / 54 ∧
        (log b ≤ 2*n → F ≤ (C+3/2*H.d)*V) := by
  obtain ⟨C,p,h⟩ := H.flat_bounds
  refine ⟨C,p,fun n hn b hb => ?_⟩
  have b0 : 0 < b := lt_of_lt_of_le (by have := H.h₀; positivity) hb
  let ρ := exp (-(log b/4))
  have e : (ρ^4)⁻¹ = b := by
    unfold ρ
    rw [← exp_natCast_mul, ← exp_neg]
    push_cast
    rw [show -(4*-(log b/4)) = log b by ring, exp_log b0]
  have small : ρ ≤ H.r₀ := by
    have s := inv_anti₀ (by have := H.h₀; positivity) hb
    rw [inv_inv, ← e, inv_inv] at s
    exact (pow_le_pow_iff_left₀ (exp_pos _).le H.h₀.le four_ne_zero).mp s
  have rect := rectangles (ν := ν) (A.at b)
  obtain ⟨_,_,hl⟩ := rect.box
  have l := hl n n n hn hn hn
  have hn0 : 0 < n := by omega
  have g := h hn0 hn0 hn0 hn0 ρ (exp_pos _) small _ (by rw [e]; exact l)
  rw [e, show log ρ = -(log b/4) from log_exp _] at g
  dsimp only [logCube] at g ⊢
  constructor
  · linarith only [g.1]
  · refine ⟨by linarith only [g.2.1, pressure_ge_cube rect hn l], fun size => ?_⟩
    have V : 0 ≤ sites4 n n n n := by unfold sites4; positivity
    have np : (0:ℝ) < n := by exact_mod_cast hn0
    apply le_of_mul_le_mul_left _ np
    linarith only [g.2.2, mul_le_mul_of_nonneg_left size
      (mul_nonneg V (Nat.cast_nonneg (α := ℝ) H.d)), mul_nonneg p.le V]

/-- Uniform two-sided control of the cost of changing the coupling.
The upper tail uses b/2 and the lower tail a fixed multiple of b. -/
theorem Sized.tilts (H : Sized A ν) :
    ∃ B > 0, ∃ R > 1, ∃ K > 0, ∀ n : ℕ, 3 ≤ n → ∀ b : ℝ, B ≤ b → log b ≤ n →
      let V := sites4 n n n n
      (logCube A ν n (b/2) - logCube A ν n b ≤ K*V) ∧
      (logCube A ν n (R*b) - logCube A ν n b ≤ -2*V) := by
  obtain ⟨C,p,h⟩ := H.entropy
  let D := 2*C+3/2*H.d
  let s := D+2
  have sp : 0 < s := by unfold s D; positivity
  have ep : 1 < exp s := one_lt_exp_iff.mpr sp
  have r : 0 < (H.r₀^4)⁻¹ := by have := H.h₀; positivity
  have l2 : 0 < log 2 := log_pos (by norm_num)
  refine ⟨max (2*(H.r₀^4)⁻¹) (exp s), by positivity, exp s, ep,
    D+3/2*H.d*log 2, by unfold D; positivity, fun n hn b hb size => ?_⟩
  have lt := (le_max_left _ _).trans hb
  have ge := (le_max_right _ _).trans hb
  have bp : 0 < b := (exp_pos s).trans_le ge
  have large := log_le_log (exp_pos s) ge
  rw [log_exp] at large
  have rp : b ≤ exp s*b := le_mul_of_one_le_left bp.le ep.le
  have low := (h n hn b (by linarith)).1
  have up := (h n hn (b/2) (by linarith)).2.2
    (by rw [log_div bp.ne' (by norm_num)]; linarith)
  have dn := (h n hn (exp s*b) (by linarith)).2.2
    (by rw [log_mul (exp_pos _).ne' bp.ne',log_exp]; linarith)
  rw [log_div bp.ne' (by norm_num)] at up
  rw [log_mul (exp_pos _).ne' bp.ne',log_exp] at dn
  have V : 0 ≤ sites4 n n n n := by unfold sites4; positivity
  have hz := mul_nonneg (Nat.cast_nonneg (α := ℝ) H.d) (sp.le.trans large)
  dsimp only
  constructor
  · unfold D
    linarith only [up,low,hz]
  · have hd : (1:ℝ) ≤ H.d := by exact_mod_cast H.hd
    have g : s ≤ 3/2*H.d*s := by nlinarith
    have g := mul_le_mul_of_nonneg_right g V
    unfold s D at dn g
    linarith only [dn,low,hz,g]

/-- Uniform energy per site at weak coupling. No pressure or gap input. -/
theorem Sized.energy_window (H : Sized A ν) :
    ∃ B > 0, ∃ c > 0, ∃ C > 0, ∀ n : ℕ, 3 ≤ n → ∀ b : ℝ, B ≤ b → log b ≤ n →
      let V := sites4 n n n n
      c*V ≤ b*meanEnergy A ν n b ∧ b*meanEnergy A ν n b ≤ C*V := by
  obtain ⟨B,hB,R,hR,K,hK,h⟩ := H.tilts
  have rp := sub_pos.mpr hR
  refine ⟨B,hB,2/(R-1),by positivity,2*K,by positivity,fun n hn b hb size => ?_⟩
  obtain ⟨up,dn⟩ := h n hn b hb size
  dsimp only
  constructor
  · rw [div_mul_eq_mul_div,div_le_iff₀ rp]
    linarith only [dn,energy_tangent A ν n b (R*b)]
  · linarith only [up,energy_tangent A ν n b (b/2)]

/-- Gibbs probability of an event on the symmetric torus. -/
def probability (A : Action G) (ν : Measure G) (n : ℕ) (b : ℝ)
    (S : Set (Sites (2*n) (2*n) (2*n) (2*n) × Fin 4 → G)) : ℝ :=
  (∫ U in S, exp (-(b*total A n U))
    ∂links ν (Sites (2*n) (2*n) (2*n) (2*n) × Fin 4)) /
    torus (A.at b) ν (2*n) (2*n) (2*n) (2*n)

omit [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] [ν.IsInvInvariant] [ν.IsOpenPosMeasure] in
theorem probability_le_tilt (A : Action G) (n : ℕ) (b y z : ℝ)
    {S : Set (Sites (2*n) (2*n) (2*n) (2*n) × Fin 4 → G)}
    (hm : MeasurableSet S) (hs : ∀ U ∈ S, (y-b)*total A n U ≤ z) :
    probability A ν n b S ≤ exp (z + (logCube A ν n y - logCube A ν n b)) := by
  let μ := links ν (Sites (2*n) (2*n) (2*n) (2*n) × Fin 4)
  let f := fun (x : ℝ) U => exp (-(x * total A n U))
  have int (x : ℝ) : Integrable (f x) μ := ci (continuous_const.mul (total_cont A n)).neg.rexp
  unfold probability logCube table
  rw [exp_add,exp_sub,exp_log (torus_pos _ _ _ _ _), exp_log (torus_pos _ _ _ _ _),
    ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (torus_pos _ _ _ _ _).le
  rw [torus_at, ← integral_const_mul]
  have j := (int y).const_mul (exp z)
  refine (setIntegral_mono_on (int b).integrableOn j.integrableOn hm ?_).trans
    (setIntegral_le_integral j (Eventually.of_forall fun U =>
      mul_nonneg (exp_pos _).le (exp_pos _).le))
  intro U hu
  dsimp only [f]
  rw [← exp_add]
  exact exp_le_exp.mpr (by linarith only [hs U hu])

/-- Both exceptional tails have probability at most exp(-V). No
independence of plaquettes is used. -/
theorem Sized.energy_tails (H : Sized A ν) :
    ∃ B > 0, ∃ c > 0, ∃ C > 0, ∀ n : ℕ, 3 ≤ n → ∀ b : ℝ, B ≤ b → log b ≤ n →
      let V := sites4 n n n n
      probability A ν n b {U | b * total A n U ≤ c*V} ≤ exp (-V) ∧
      probability A ν n b {U | C*V ≤ b * total A n U} ≤ exp (-V) := by
  obtain ⟨B,hB,R,hR,K,hK,h⟩ := H.tilts
  have rp := sub_pos.mpr hR
  refine ⟨B,hB,1/(R-1),by positivity,2*(K+1),by positivity,fun n hn b hb size => ?_⟩
  let V := sites4 n n n n
  obtain ⟨up,dn⟩ := h n hn b hb size
  have ct : Continuous (fun U => b * total A n U) := continuous_const.mul (total_cont A n)
  constructor
  · refine (probability_le_tilt A n b (R*b) V
      (isClosed_le ct continuous_const).measurableSet ?_).trans
      (exp_le_exp.mpr (by unfold V; linarith only [dn]))
    intro U hu
    change b*total A n U ≤ 1/(R-1)*V at hu
    rw [div_mul_eq_mul_div, le_div_iff₀ rp] at hu
    linarith only [hu]
  · refine (probability_le_tilt A n b (b/2) (-(K+1)*V)
      (isClosed_le continuous_const ct).measurableSet ?_).trans
      (exp_le_exp.mpr (by unfold V; linarith only [up]))
    intro U hu
    change 2*(K+1)*V ≤ b*total A n U at hu
    linarith only [hu]

end YMMassGap.Torus
