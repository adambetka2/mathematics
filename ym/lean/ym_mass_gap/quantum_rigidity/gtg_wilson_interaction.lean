module

public import ym_mass_gap.quantum_rigidity.sharp_4d_su2_decay_and_oneill
public import ym_mass_gap.lattice.excitation.haar_moments
public import ym_mass_gap.quantum_rigidity.complex_flow_shield
public import ym_mass_gap.quantum_rigidity.concrete_4d_weak_lattice

/-!
# GTG on the four-dimensional SU(2) Wilson measure

* `bare_wilson4` bounds a commutator directly under the original action.
* `wilson4_interaction` bounds its squared distance to all sums of two
  functions that each omit a different private link.
* `recover_prediction` integrates out independent shifted Wilson link
  densities on two edge-disjoint plaquettes. `inverse_step` quantifies
  the apparent running from these densities on flat predictions.

The bounds apply at finite cutoff. A long-time lower estimate on the
response of the cooled physical detector is a separate problem.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
open MeasureTheory Real
open YMMassGap YMMassGap.SU2 YMMassGap.Excitation
open YMMassGap.MasterAssembly.SU2SchwingerDyson
open YMMassGap.QuantumRigidity.DobrushinParamagneticShift
open YMMassGap.QuantumRigidity.Sharp4DSU2DecayAndOneill
open YMMassGap.QuantumRigidity.GTGCrossoverSimplification
open YMMassGap.QuantumRigidity.ComplexFlowShield
open YMMassGap.QuantumRigidity.Concrete4DWeakLattice
namespace YMMassGap.QuantumRigidity.GTGWilson

/-!
## Exact SU(2) commutator under the Wilson link kernel

The radial integral uses the project's normalized Haar probability on the
unit quaternions. The only parameter b is the coefficient of the trace in
the exponent. For a block transition b is the penalty times the input beta.
-/

/-- Single-link radial law, normalized after integrating. -/
def mean (b : ℝ) (f : SU2 → ℝ) :=
  (∫ u, f u * exp (b * normTrace u) ∂su2Haar) /
    (∫ u, exp (b * normTrace u) ∂su2Haar)

lemma radial (b : ℝ) (f : SU2 → ℝ) :
    mean b f = su2Expect (fun i => b * e0Vec i) f := by
  have he (u : SU2) : qdot u.1 (fun i => b * e0Vec i) = b * normTrace u := by
    unfold qdot e0Vec normTrace
    simp
    ring
  unfold mean su2Expect su2Z
  simp_rw [he]

lemma int_weight {f : SU2 → ℝ} (hf : Continuous f) (b : ℝ) :
    Integrable (fun u => f u * exp (b * normTrace u)) su2Haar :=
  (hf.mul (continuous_const.mul continuous_normTrace).rexp).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

lemma constant (b z : ℝ) : mean b (fun _ => z) = z := by
  have hp : 0 < ∫ u, exp (b * normTrace u) ∂su2Haar := by
    have hc : Continuous (fun u => exp (b * normTrace u)) :=
      (continuous_const.mul continuous_normTrace).rexp
    apply (integral_pos_iff_support_of_nonneg (fun _ => (exp_pos _).le)
      (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mpr
    simp [Function.support, (exp_pos _).ne']
  unfold mean
  rw [integral_const_mul, mul_div_cancel_right₀ _ hp.ne']

lemma add {f g : SU2 → ℝ} (b : ℝ) (hf : Continuous f) (hg : Continuous g) :
    mean b (fun u => f u + g u) = mean b f + mean b g := by
  unfold mean
  simp_rw [add_mul]
  rw [integral_add (int_weight hf b) (int_weight hg b), add_div]

lemma sub {f g : SU2 → ℝ} (b : ℝ) (hf : Continuous f) (hg : Continuous g) :
    mean b (fun u => f u - g u) = mean b f - mean b g := by
  unfold mean
  simp_rw [sub_mul]
  rw [integral_sub (int_weight hf b) (int_weight hg b), sub_div]

lemma scale (b z : ℝ) (f : SU2 → ℝ) :
    mean b (fun u => z * f u) = z * mean b f := by
  unfold mean
  simp_rw [mul_assoc]
  rw [integral_const_mul, mul_div_assoc]

lemma inv_noise (b : ℝ) (f : SU2 → ℝ) :
    mean b (fun u => f u⁻¹) = mean b f := by
  unfold mean
  have h := integral_su2Haar_inv (fun u => f u * exp (b*normTrace u))
  simp only [normTrace_inv] at h
  rw [h]

def rotate (v u : SU2) := v * u * v⁻¹

@[local fun_prop] lemma cont_rotate (v : SU2) : Continuous (rotate v) := by
  unfold rotate
  fun_prop

lemma invariant (b : ℝ) (v : SU2) (f : SU2 → ℝ) :
    mean b (fun u => f (rotate v u)) = mean b f := by
  unfold mean rotate
  have h := integral_su2Haar_conj v (fun u => f u * exp (b*normTrace u))
  simp only [normTrace_conj] at h
  rw [h]

lemma flip (b : ℝ) (f : SU2 → ℝ) (hc : Continuous f) :
    mean b (fun u => f u + f (rotate su2I u) + f (rotate su2J u) +
        f (rotate su2J (rotate su2I u))) = 4 * mean b f := by
  rw [add b (by fun_prop) (by fun_prop), add b (by fun_prop) (by fun_prop),
    add b hc (by fun_prop), invariant b su2I f, invariant b su2J f,
    invariant b su2I (fun u => f (rotate su2J u)), invariant b su2J f]
  ring

lemma cyclic (b : ℝ) (f : SU2 → ℝ) (hc : Continuous f) :
    mean b (fun u => f u + f (rotate su2Cycle u) +
        f (rotate su2Cycle (rotate su2Cycle u))) = 3 * mean b f := by
  rw [add b (by fun_prop) (by fun_prop), add b hc (by fun_prop),
    invariant b su2Cycle f, invariant b su2Cycle (fun u => f (rotate su2Cycle u)),
    invariant b su2Cycle f]
  ring

def diag (p u : SU2) : ℝ :=
  (u.1 0)^2 * (p.1 0)^2 + (u.1 1)^2 * (p.1 1)^2 +
    (u.1 2)^2 * (p.1 2)^2 + (u.1 3)^2 * (p.1 3)^2

@[local fun_prop] lemma cont_diag (p : SU2) : Continuous (diag p) := by
  have h (i : Fin 4) : Continuous (fun u : SU2 => (u.1 i)^2 * (p.1 i)^2) :=
    ((continuous_su2_coord i).pow 2).mul continuous_const
  exact (((h 0).add (h 1)).add (h 2)).add (h 3)

lemma trace_flip (p u : SU2) :
    normTrace (u*p)^2 + normTrace (rotate su2I u*p)^2 + normTrace (rotate su2J u*p)^2 +
        normTrace (rotate su2J (rotate su2I u)*p)^2 = 4 * diag p u := by
  have h (g : SU2) : normTrace (g*p) =
      g.1 0 * p.1 0 - g.1 1 * p.1 1 - g.1 2 * p.1 2 - g.1 3 * p.1 3 := rfl
  obtain ⟨i0,i1,i2,i3⟩ := su2I_conj_coords u
  obtain ⟨j0,j1,j2,j3⟩ := su2J_conj_coords u
  obtain ⟨k0,k1,k2,k3⟩ := su2J_conj_coords (rotate su2I u)
  unfold rotate at *
  simp only [h, k0,k1,k2,k3,i0,i1,i2,i3,j0,j1,j2,j3,diag]
  ring

lemma diag_cycle (p u : SU2) :
    diag p u + diag p (rotate su2Cycle u) + diag p (rotate su2Cycle (rotate su2Cycle u)) =
      3 * normTrace p ^ 2 + (1 - 4 * normTrace p ^ 2) * (1 - u.1 0 ^ 2) := by
  obtain ⟨i0,i1,i2,i3⟩ := su2Cycle_conj_coords u
  obtain ⟨j0,j1,j2,j3⟩ := su2Cycle_conj_coords (rotate su2Cycle u)
  unfold rotate at *
  simp only [diag,normTrace,j0,j1,j2,j3,i0,i1,i2,i3]
  have hp : p.1 1 ^ 2 + p.1 2 ^ 2 + p.1 3 ^ 2 = 1 - p.1 0 ^ 2 := by linarith [p.2]
  have hu : u.1 1 ^ 2 + u.1 2 ^ 2 + u.1 3 ^ 2 = 1 - u.1 0 ^ 2 := by linarith [u.2]
  linarith only [congrArg₂ (· * ·) hp hu]

/-- Eigenvalue on the nonconstant quadratic harmonics. -/
def a (b : ℝ) := 1 - 4 * su2Mean b / b

@[local fun_prop] lemma cont_nt : Continuous normTrace := continuous_normTrace

theorem trace_sq {b : ℝ} (hb : 0 < b) (p : SU2) :
    mean b (fun u => normTrace (u*p)^2) =
      a b * normTrace p ^ 2 + (1 - a b) / 4 := by
  have hf := flip b (fun u => normTrace (u*p)^2) (by fun_prop)
  simp_rw [trace_flip,scale] at hf
  have hc := cyclic b (diag p) (cont_diag p)
  simp_rw [diag_cycle] at hc
  have hg : Continuous (fun u : SU2 => (1 - 4 * normTrace p^2) * (1 - u.1 0 ^ 2)) :=
    continuous_const.mul (continuous_const.sub ((continuous_su2_coord 0).pow 2))
  rw [add b continuous_const hg, constant, scale, radial b (fun u => 1-u.1 0^2),
    (su2_fourth_moment_identities hb).1] at hc
  unfold a
  simp only [show 4 * su2Mean b / b = 4 * (su2Mean b / b) by ring,
    show 3 * su2Mean b / b = 3 * (su2Mean b / b) by ring] at hc ⊢
  linarith only [hf,hc]

/-!
## Two edge-disjoint plaquettes based at the same vertex

Use the repository's exact GTG observable. Conditional on the predictions
and tags, product Wilson noise acts diagonally on its separate angular modes.
-/

def C (p q : SU2) := su2GTGComm p.1 q.1
def d (p : SU2) := 1 - normTrace p ^ 2

lemma C_symm (p q : SU2) : C p q = C q p := su2GTGComm_symm _ _
lemma C_nonneg (p q : SU2) : 0 ≤ C p q := by unfold C su2GTGComm quatCrossSq; positivity
lemma d_nonneg (p : SU2) : 0 ≤ d p := by
  have h := abs_normTrace_le_one p
  unfold d
  nlinarith [sq_abs (normTrace p), abs_nonneg (normTrace p)]

lemma C_eq (p q : SU2) : C p q = 1 - normTrace (p*q*p⁻¹*q⁻¹) := by
  rw [show p*q*p⁻¹*q⁻¹ = p*q*(q*p)⁻¹ by group, normTrace_mul_inv]
  simp only [C, su2GTGComm, quatCrossSq, SU2.inner, su2_mul_val, qmul]
  linarith only [congrArg₂ (· * ·) p.2 q.2]

@[local fun_prop] lemma cont_C (q : SU2) : Continuous (fun p => C p q) := by
  simp_rw [C_eq]
  have hc : Continuous (fun p : SU2 => p*q*p⁻¹*q⁻¹) :=
    ((continuous_id'.mul continuous_const).mul continuous_id'.inv).mul continuous_const
  exact continuous_const.sub (cont_nt.comp hc)

@[local fun_prop] lemma cont_d : Continuous d := by unfold d; fun_prop

lemma C_trace (p q : SU2) :
    C p q = 2 * d q + (-2 + 4 * normTrace q ^ 2) * normTrace p ^ 2 -
      normTrace (p*q)^2 - normTrace (p*q⁻¹)^2 := by
  have hp : p.1 1 ^ 2 + p.1 2 ^ 2 + p.1 3 ^ 2 = 1 - p.1 0 ^ 2 := by linarith [p.2]
  have hq : q.1 1 ^ 2 + q.1 2 ^ 2 + q.1 3 ^ 2 = 1 - q.1 0 ^ 2 := by linarith [q.2]
  simp only [C, d, su2GTGComm, quatCrossSq, normTrace, su2_mul_val, su2_inv_val, qmul, qconj]
  linarith only [congrArg₂ (· * ·) hp hq]

lemma step_C_core {b z : ℝ}
    (htt : ∀ p : SU2, mean b (fun u => normTrace (u*p)^2) = z * normTrace p^2 + (1-z)/4)
    (p q : SU2) :
    mean b (fun u => C (u*p) q) = z * C p q + (1-z)*d q := by
  have ht (r : SU2) : Continuous (fun u : SU2 => normTrace (u*r)^2) :=
    (cont_nt.comp (continuous_id'.mul continuous_const)).pow 2
  have hk : Continuous (fun u : SU2 => (-2 + 4 * normTrace q ^ 2) * normTrace (u*p)^2) :=
    continuous_const.mul (ht p)
  have hl : Continuous (fun u : SU2 => 2 * d q +
      (-2 + 4 * normTrace q ^ 2) * normTrace (u*p)^2) :=
    continuous_const.add hk
  have hj : Continuous (fun u : SU2 => 2 * d q +
      (-2 + 4 * normTrace q ^ 2) * normTrace (u*p)^2 - normTrace (u*(p*q))^2) :=
    hl.sub (ht (p*q))
  simp_rw [C_trace, mul_assoc]
  rw [sub b hj (ht (p*q⁻¹)), sub b hl (ht (p*q)),
    add b continuous_const hk, constant, scale, htt, htt, htt]
  unfold d
  ring

lemma step_C {b : ℝ} (hb : 0 < b) (p q : SU2) :
    mean b (fun u => C (u*p) q) = a b * C p q + (1-a b)*d q :=
  step_C_core (trace_sq hb) p q

lemma step_d_core {b z : ℝ}
    (htt : ∀ p : SU2, mean b (fun u => normTrace (u*p)^2) = z * normTrace p^2 + (1-z)/4)
    (p : SU2) :
    mean b (fun u => d (u*p)) = z * d p + (1-z)* (3/4) := by
  unfold d
  rw [sub b continuous_const (by fun_prop), constant, htt]
  ring

lemma step_d {b : ℝ} (hb : 0 < b) (p : SU2) :
    mean b (fun u => d (u*p)) = a b * d p + (1-a b)* (3/4) :=
  step_d_core (trace_sq hb) p

/-- Left convolution by k independent copies of the single-link noise. -/
def walk (b : ℝ) : ℕ → (SU2 → ℝ) → SU2 → ℝ
  | 0, f, p => f p
  | k+1, f, p => mean b fun u => walk b k f (u*p)

lemma walk_C {b : ℝ} (hb : 0 < b) (k : ℕ) (p q : SU2) :
    walk b k (fun x => C x q) p = (a b)^k * C p q + (1-(a b)^k) * d q := by
  induction k generalizing p with
  | zero => simp [walk]
  | succ k ih =>
    simp_rw [walk, ih]
    have hc : Continuous (fun u : SU2 => C (u*p) q) :=
      (cont_C q).comp (continuous_id'.mul continuous_const)
    have hz : Continuous (fun u : SU2 => a b ^ k * C (u*p) q) :=
      continuous_const.mul hc
    rw [add b hz continuous_const, scale, constant, step_C hb, pow_succ]
    ring

lemma walk_C_rev {b : ℝ} (hb : 0 < b) (k : ℕ) (p q : SU2) :
    walk b k (fun y => C p y) q = (a b)^k * C p q + (1-(a b)^k) * d p := by
  rw [show (fun y => C p y) = (fun y => C y p) from funext (C_symm p), walk_C hb, C_symm q p]

lemma walk_d {b : ℝ} (hb : 0 < b) (k : ℕ) (p : SU2) :
    walk b k d p = (a b)^k * d p + (1-(a b)^k) * (3/4) := by
  induction k generalizing p with
  | zero => simp [walk]
  | succ k ih =>
    simp_rw [walk, ih]
    rw [add b (by fun_prop) continuous_const, scale, constant, step_d hb, pow_succ]
    ring

lemma walk_CD {b : ℝ} (hb : 0 < b) (k : ℕ) (p q : SU2) (x y : ℝ) :
    walk b k (fun z => x * C z p + y * d z) q =
      x * walk b k (fun z => C z p) q + y * walk b k d q := by
  induction k generalizing q with
  | zero => rfl
  | succ k ih =>
    simp_rw [walk, ih, walk_C hb, walk_d hb]
    have hc : Continuous (fun u : SU2 => C (u*q) p) :=
      (cont_C p).comp (continuous_id'.mul continuous_const)
    rw [add b (by fun_prop) (by fun_prop), scale, scale]

/-- Joint average on two disjoint words. -/
def pair (b : ℝ) (k : ℕ) (f : SU2 → SU2 → ℝ) (p q : SU2) :=
  walk b k (fun x => walk b k (fun y => f x y) q) p

/-- The measured commutator has a term from the predictions, two single-loop
terms, and a strictly positive constant term even at trivial predictions. -/
theorem conditional_pair {b : ℝ} (hb : 0 < b) (k : ℕ) (p q : SU2) :
    let u := a b ^ k
    pair b k C p q =
      u^2 * C p q + u*(1-u)*(d p + d q) + 3/4*(1-u)^2 := by
  intro u
  unfold pair u
  simp_rw [walk_C_rev hb]
  rw [walk_CD hb, walk_C hb, walk_d hb]
  ring

/-- After subtracting the marginal contributions there is an exact
reconstruction, including under further integration against signed weights. -/
theorem subtraction {b : ℝ} (hb : 0 < b) (k : ℕ) (p q : SU2) :
    let u := a b ^ k
    pair b k C p q - (1-u)*(walk b k d p + walk b k d q) + 3/4*(1-u)^2 =
      u^2 * C p q := by
  intro u
  unfold u
  rw [conditional_pair hb, walk_d hb, walk_d hb]
  ring

/-- A signed test that removes the isotropic part also at fixed loop sizes. -/
theorem angular {b : ℝ} (hb : 0 < b) (k : ℕ) (p q : SU2) :
    pair b k C p q - 4/3 * walk b k d p * walk b k d q =
      (a b ^ k)^2 * (C p q - 4/3 * d p * d q) := by
  rw [conditional_pair hb, walk_d hb, walk_d hb]
  ring

/-!
## Size and running of the commutator generated by the last kernel alone

No predicted curvature or mass bound is assumed here. The inverse square
root of the conditional response on the flat input grows linearly with b.
-/

lemma a_pos {b : ℝ} (hb : 0 < b) : 0 < a b := by
  have hc : Continuous (fun u : SU2 => (1 - u.1 0 ^ 2)^2) :=
    (continuous_const.sub ((continuous_su2_coord 0).pow 2)).pow 2
  have h : 0 < mean b (fun u => (1 - u.1 0 ^ 2)^2) := by
    have hw : Continuous (fun u => exp (b * normTrace u)) :=
      (continuous_const.mul continuous_normTrace).rexp
    apply div_pos
    · apply integral_pos_of_integrable_nonneg_ne_zero (x := su2I) (hc.mul hw)
        (int_weight hc b) (fun u => mul_nonneg (sq_nonneg _) (exp_pos _).le)
      exact mul_ne_zero (by change ((1 - (0 : ℝ)^2)^2 ≠ 0); norm_num) (exp_pos _).ne'
    · apply integral_pos_of_integrable_nonneg_ne_zero (x := su2I) hw
        (hw.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (fun _ => (exp_pos _).le) (exp_pos _).ne'
  rw [radial, (su2_fourth_moment_identities hb).2] at h
  have ht := (lt_div_iff₀ (pow_pos hb 3)).mp h
  unfold a
  apply sub_pos.mpr
  rw [div_lt_iff₀ hb]
  linarith

lemma a_bounds {b : ℝ} (hb : 0 < b) :
    (2*b-5)/(2*b+3) ≤ a b ∧ a b ≤ (2*b^2+b)/(2*b^2+9*b+24) := by
  have hlo := su2Mean_ge_rational_subsolution hb.le
  unfold su2RationalLower at hlo
  have hr := su2Mean_le_riccati_upper hb
  have hhi := hr.1.trans_lt hr.2
  have he : 0 < 2*b^2+9*b+24 := by positivity
  have hf : 0 < 2*b+3 := by positivity
  unfold a
  constructor
  · field_simp
    linarith only [(lt_div_iff₀ hf).mp hhi]
  · field_simp
    linarith only [(div_le_iff₀ he).mp hlo]

lemma a_small {b : ℝ} (hb : 0 < b) : a b ≤ b / (b+4) := by
  apply (a_bounds hb).2.trans
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg b]

theorem loss_bounds {b : ℝ} (hb : 0 < b) :
    16 / (b+16) ≤ 1 - a b ^ 4 ∧ 1 - a b ^ 4 ≤ 16 / b := by
  have hp := a_pos hb
  constructor
  · rw [le_sub_comm]
    apply (pow_le_pow_left₀ hp.le (a_small hb) 4).trans
    rw [div_pow]
    field_simp
    linarith only [show 96*b^3+256*b^2+256*b ≥ 0 by positivity]
  · have hm := su2Mean_le_riccati_upper hb
    have hm' : su2Mean b ≤ 1 := (hm.1.trans hm.2.le).trans (by
      rw [div_le_iff₀ (by positivity)]; linarith)
    have h : 1 - a b ≤ 4 / b := by
      unfold a
      rw [sub_sub_cancel, div_le_div_iff_of_pos_right hb]
      linarith
    have hz : 0 ≤ (1-a b)^2*(a b ^ 2 + 2*a b + 3) := by positivity
    rw [show (16:ℝ) / b = 4 * (4/b) by ring]
    linarith only [hz,h]

def flat (b : ℝ) : ℝ := 3/4*(1-a b^4)^2
def invFlat (b : ℝ) : ℝ := 16/(1-a b^4)

lemma loss_pos {b : ℝ} (hb : 0 < b) : 0 < 1-a b ^ 4 :=
  lt_of_lt_of_le (by positivity) (loss_bounds hb).1

lemma invFlat_eq {b : ℝ} (hb : 0 < b) :
    invFlat b = √192 / √(flat b) := by
  have h := loss_pos hb
  have hp : (0 : ℝ) < 3/4 := by norm_num
  have he : (192 : ℝ) = 16^2 * (3/4) := by norm_num
  unfold invFlat flat
  rw [he, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num),
    Real.sqrt_mul hp.le, Real.sqrt_sq h.le]
  field_simp

theorem flat_bounds {b : ℝ} (hb : 0 < b) :
    192 / (b+16)^2 ≤ flat b ∧ flat b ≤ 192 / b^2 := by
  obtain ⟨hl,hh⟩ := loss_bounds hb
  have hx (x : ℝ) : 192 / x^2 = 3/4 * (16 / x)^2 := by ring
  unfold flat
  rw [hx, hx]
  exact ⟨mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hl 2) (by norm_num),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (loss_pos hb).le hh 2) (by norm_num)⟩


/-- Explicit second-order control. The error in the inverse square root,
with the factor √192 removed, tends to zero from above. -/
theorem inverse_asymptotic {b : ℝ} (hb : 3 ≤ b) :
    b + 15/2 ≤ invFlat b ∧ invFlat b ≤ b + 15/2 + 55/(2*b) := by
  have hp : 0 < b := by linarith
  obtain ⟨hl,hh⟩ := a_bounds hp
  have hs := loss_pos hp
  unfold invFlat
  rw [le_div_iff₀ hs, div_le_iff₀ hs]
  constructor
  · have hn : 0 ≤ (2*b-5)/(2*b+3) :=
      div_nonneg (by linarith) (by positivity)
    have h := pow_le_pow_left₀ hn hl 4
    refine le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left h 1)
      (by positivity : 0 ≤ b+15/2)) ?_
    field_simp
    linarith only [sq_nonneg (2*b-1)]
  · have h := pow_le_pow_left₀ (a_pos hp).le hh 4
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (sub_le_sub_left h 1)
      (by positivity : 0 ≤ b+15/2 + 55/(2*b)))
    field_simp
    linarith only [show 0 ≤ 6400*b^6 + 139648*b^5 + 1163456*b^4 + 5048352*b^3 +
        13682304*b^2 + 21731328*b + 18247680 by positivity]

/-- An additive step on the flat input follows from a step in the kernel
strength. It does not need any response in the predicted plaquettes. -/
theorem inverse_step {b t : ℝ} (hb : 3 ≤ b) (ht : 0 ≤ t) :
    t - 55/(2*b) ≤ √192 / √(flat (b+t)) - √192 / √(flat b) := by
  rw [← invFlat_eq (by linarith : 0 < b+t), ← invFlat_eq (by linarith : 0 < b)]
  linarith only [(inverse_asymptotic hb).2,
    (inverse_asymptotic (by linarith : 3 ≤ b+t)).1]

/-!
## Oriented links with the actual shifted Wilson density

A different Haar variable is used at each occurrence in a word. The product
law therefore represents edge-simple words, disjoint also across the pair.
-/

/-- The factor in the product of link densities, integrated against a test. -/
def link (b : ℝ) (q : SU2) (f : SU2 → ℝ) : ℝ :=
  (∫ v, f v * exp (-b * (1 - normTrace (v*q⁻¹))) ∂su2Haar) /
    (∫ v, exp (-b * (1 - normTrace v)) ∂su2Haar)

lemma link_eq (b : ℝ) (q : SU2) (f : SU2 → ℝ) :
    link b q f = mean b (fun u => f (u*q)) := by
  have h (u : SU2) : exp (-b * (1 - normTrace u)) =
      exp (b * normTrace u) * exp (-b) := by
    rw [← Real.exp_add]
    congr 1
    ring
  unfold link mean
  rw [← integral_su2Haar_mul_right q (fun v => f v * exp (-b * (1 - normTrace (v*q⁻¹))))]
  simp only [mul_inv_cancel_right, h, ← mul_assoc]
  rw [integral_mul_const, integral_mul_const, mul_div_mul_right _ _ (exp_pos _).ne']

/-- The flag is true when the link is traversed backwards. -/
def orient (rev : Bool) (x : SU2) := if rev then x⁻¹ else x

def hol : List (SU2 × Bool) → SU2
  | [] => 1
  | (g,r)::l => orient r g * hol l

def sample (b : ℝ) : List (SU2 × Bool) → (SU2 → ℝ) → ℝ
  | [], f => f 1
  | (g,r)::l, f => link b g (fun v => sample b l (fun x => f (orient r v * x)))

lemma walk_mul (b : ℝ) (k : ℕ) (g : SU2) (f : SU2 → ℝ) (p : SU2) :
    walk b k (fun x => f (g*x)) p = walk b k f (g*p) := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    rw [walk, walk]
    simp_rw [ih]
    conv =>
      rhs
      rw [← invariant b g (fun u => walk b k f (u*(g*p)))]
    have he (u : SU2) : rotate g u * (g*p) = g * (u*p) := by unfold rotate; group
    simp_rw [he]

lemma oriented_link (b : ℝ) (rev : Bool) (g p : SU2) (f : SU2 → ℝ) :
    link b g (fun v => f (orient rev v * p)) =
      mean b (fun u => f (u * (orient rev g * p))) := by
  rw [link_eq]
  cases rev with
  | false => simp only [orient, Bool.false_eq_true, ite_false, mul_assoc]
  | true =>
    simp only [orient, ite_true, mul_inv_rev]
    rw [inv_noise b (fun u => f (g⁻¹ * u * p))]
    conv =>
      rhs
      rw [← invariant b g⁻¹ (fun u => f (u*(g⁻¹*p)))]
    have he (u : SU2) : rotate g⁻¹ u * (g⁻¹*p) = g⁻¹*u*p := by unfold rotate; group
    simp_rw [he]

theorem sample_eq (b : ℝ) (l : List (SU2 × Bool)) (f : SU2 → ℝ) :
    sample b l f = walk b l.length f (hol l) := by
  induction l generalizing f with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨g,r⟩ := e
    rw [sample, hol, List.length_cons, walk]
    simp_rw [ih, walk_mul]
    exact oriented_link b r g (hol l) (walk b l.length f)

def observe (b : ℝ) (l r : List (SU2 × Bool)) :=
  sample b l (fun p => sample b r (C p))

theorem observe_eq {b : ℝ} (hb : 0 < b) (l r : List (SU2 × Bool))
    (hl : l.length = 4) (hr : r.length = 4) :
    let u := a b ^ 4
    observe b l r = u^2 * C (hol l) (hol r) +
      u*(1-u)*(d (hol l) + d (hol r)) + flat b := by
  intro u
  unfold observe
  simp_rw [sample_eq, hl, hr]
  exact conditional_pair hb 4 (hol l) (hol r)

theorem observe_floor {b : ℝ} (hb : 0 < b) (l r : List (SU2 × Bool))
    (hl : l.length = 4) (hr : r.length = 4) :
    192/(b+16)^2 ≤ observe b l r := by
  have hp := a_pos hb
  have ht := loss_pos hb
  rw [observe_eq hb l r hl hr]
  exact (flat_bounds hb).1.trans (le_add_of_nonneg_left (add_nonneg
    (mul_nonneg (sq_nonneg _) (C_nonneg _ _))
    (mul_nonneg (mul_nonneg (pow_nonneg hp.le 4) ht.le) (add_nonneg (d_nonneg _) (d_nonneg _)))))

theorem observe_flat {b : ℝ} (hb : 0 < b) (l r : List (SU2 × Bool))
    (hl : l.length = 4) (hr : r.length = 4) (hp : hol l = 1) (hq : hol r = 1) :
    observe b l r = flat b := by
  have ho : normTrace 1 = 1 := rfl
  rw [observe_eq hb l r hl hr]
  simp [hp, hq, C_eq, d, ho]

theorem recover_prediction {b : ℝ} (hb : 0 < b) (l r : List (SU2 × Bool))
    (hl : l.length = 4) (hr : r.length = 4) :
    (observe b l r - (1-a b^4) * (sample b l d + sample b r d) + flat b) /
        (a b ^ 4)^2 = C (hol l) (hol r) := by
  have ha := a_pos hb
  rw [div_eq_iff (by positivity : (a b ^ 4)^2 ≠ 0), mul_comm (C _ _)]
  unfold observe
  simp_rw [sample_eq, hl, hr]
  exact subtraction hb 4 (hol l) (hol r)

/-!
## Response of a private link to the literal 4D SU(2) Wilson law

The six surrounding staples may have *any* orientation or cancel exactly.
No independence between the two private links is needed.
-/

section

lemma polar (V : Fin 4 → ℝ) :
    ∃ r : ℝ, 0 ≤ r ∧ r^2 = qnormSq V ∧ ∃ q : SU2, ∀ k, V k = r * q.1 k := by
  rcases (qnormSq_nonneg V).eq_or_lt with h | h
  · have hs : V 0 ^ 2 + V 1 ^ 2 + V 2 ^ 2 + V 3 ^ 2 = 0 := by
      unfold qnormSq qdot at h
      linarith
    refine ⟨0, le_rfl, by simpa using h, 1, fun k => ?_⟩
    rw [zero_mul]
    fin_cases k <;> simp <;>
      nlinarith [sq_nonneg (V 0), sq_nonneg (V 1), sq_nonneg (V 2), sq_nonneg (V 3)]
  · let r := √(qnormSq V)
    have hr : 0 < r := Real.sqrt_pos.mpr h
    have hr' : r ^ 2 = qnormSq V := Real.sq_sqrt h.le
    refine ⟨r, hr.le, hr', ⟨fun k => V k/r, ?_⟩, fun k => ?_⟩
    · have he : V 0 ^ 2 + V 1 ^ 2 + V 2 ^ 2 + V 3 ^ 2 = r^2 := by
        unfold qnormSq qdot at hr'
        linarith
      field_simp
      linarith
    · change V k = r * (V k / r)
      field_simp

lemma rotate_field (b : ℝ) (q : SU2) (f : SU2 → ℝ) :
    su2Expect (fun k => b*q.1 k) f = mean b (fun u => f (u*q)) := by
  have he (u : SU2) : qdot (u*q).1 (fun k => b*q.1 k) = b * normTrace u := by
    calc
      _ = b * qdot (u*q).1 q.1 := by unfold qdot; ring
      _ = _ := by rw [qdot_su2_eq_normTrace_mul_inv, mul_inv_cancel_right]
  unfold su2Expect su2Z mean
  rw [← integral_su2Haar_mul_right q (fun v => f v * exp (qdot v.1 (fun k => b*q.1 k))),
    ← integral_su2Haar_mul_right q (fun v => exp (qdot v.1 (fun k => b*q.1 k)))]
  simp_rw [he]

lemma zero_trace_sq (p : SU2) :
    mean 0 (fun u => normTrace (u*p)^2) =
      0 * normTrace p^2 + (1-0)/4 := by
  unfold mean
  simp only [zero_mul, Real.exp_zero, mul_one, sub_zero, zero_add]
  rw [integral_su2Haar_mul_right p (fun v => normTrace v^2), integral_su2Haar_normTrace_sq]
  simp

def gain (β : ℝ) := 4 / (6*β+4)

lemma gain_pos {β : ℝ} (hβ : 0 ≤ β) : 0 < gain β := by unfold gain; positivity

lemma bounds_all {β b : ℝ} (hb : 0 ≤ b) (hu : b ≤ 6*β) :
    ∃ z, 0 ≤ z ∧ gain β ≤ 1 - z ∧
      ∀ p : SU2, mean b (fun u => normTrace (u*p)^2) = z * normTrace p^2 + (1-z)/4 := by
  have hg : gain β ≤ 4 / (b+4) := div_le_div_of_nonneg_left (by norm_num)
    (by positivity) (by linarith)
  rcases hb.eq_or_lt with h|h
  · subst b
    exact ⟨0, le_rfl, hg.trans (by norm_num), zero_trace_sq⟩
  · refine ⟨a b, (a_pos h).le, hg.trans ?_, trace_sq h⟩
    rw [le_sub_comm]
    exact (a_small h).trans (by field_simp; linarith)

variable {L T : ℕ} [NeZero L] [NeZero T]
lemma staple_mean (hL : 2 ≤ L) (hT : 2 ≤ T) {β : ℝ} (hβ : 0 ≤ β)
    (e : Link4 L T) (U : Config4 L T) :
    ∃ (q : SU2) (b : ℝ), 0 ≤ b ∧ b ≤ 6*β ∧ ∀ F : Config4 L T → ℝ,
      singleLinkCond (wilsonAction4 β) e F U =
        mean b (fun u => F (Function.update U e (u*q))) := by
  obtain ⟨r,hr,hr',q,hq⟩ := polar (stapleSum4 U e)
  have hr6 : r ≤ 6 := by nlinarith [qnormSq_stapleSum4_le U e]
  refine ⟨q, β*r, mul_nonneg hβ hr, by nlinarith, fun F => ?_⟩
  have hh : (fun k => β * stapleSum4 U e k) = fun k => β*r*q.1 k := by
    funext k
    rw [hq k, mul_assoc]
  rw [singleLinkCond_wilsonAction4_eq_su2Expect hL hT, hh, rotate_field]

/-- At fixed exterior the new link occurs once, on the left of the rest
of the word. The second loop is independent of that link. -/
theorem conditional_C (hL : 2 ≤ L) (hT : 2 ≤ T) {β : ℝ} (hβ : 0 ≤ β)
    (e : Link4 L T) (F : Config4 L T → ℝ) (U : Config4 L T) (p q : SU2)
    (hf : ∀ v, F (Function.update U e v) = C (v*p) q) :
    gain β * d q ≤ singleLinkCond (wilsonAction4 β) e F U := by
  obtain ⟨g,b,hb,hu,he⟩ := staple_mean hL hT hβ e U
  obtain ⟨z,hz,hg,hz'⟩ := bounds_all hb hu
  rw [he]
  simp_rw [hf, mul_assoc]
  rw [step_C_core hz']
  exact (mul_le_mul_of_nonneg_right hg (d_nonneg q)).trans
    (le_add_of_nonneg_left (mul_nonneg hz (C_nonneg _ _)))

theorem conditional_d (hL : 2 ≤ L) (hT : 2 ≤ T) {β : ℝ} (hβ : 0 ≤ β)
    (e : Link4 L T) (F : Config4 L T → ℝ) (U : Config4 L T) (p : SU2)
    (hf : ∀ v, F (Function.update U e v) = d (v*p)) :
    gain β * (3/4) ≤ singleLinkCond (wilsonAction4 β) e F U := by
  obtain ⟨g,b,hb,hu,he⟩ := staple_mean hL hT hβ e U
  obtain ⟨z,hz,hg,hz'⟩ := bounds_all hb hu
  rw [he]
  simp_rw [hf, mul_assoc]
  rw [step_d_core hz']
  exact (mul_le_mul_of_nonneg_right hg (by norm_num : (0:ℝ) ≤ 3/4)).trans
    (le_add_of_nonneg_left (mul_nonneg hz (d_nonneg _)))

end

/-!
## A commutator bound on the four-dimensional Wilson measure

This file uses the original finite 4D action at every nonnegative coupling.
The weight may depend arbitrarily and continuously on the other links.
-/

section

lemma compactBound {X : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    {f : X → ℝ} (hf : Continuous f) : ∃ b, ∀ x, |f x| ≤ b := by
  obtain ⟨x, _, h⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hf.abs.continuousOn
  exact ⟨|f x|, fun y => h (Set.mem_univ y)⟩

lemma compare {E : Type*} [Fintype E] [DecidableEq E] (e : E)
    {S F H W : (E → SU2) → ℝ}
    (hs : Continuous S) (hf : Continuous F) (hh : Continuous H)
    (hw : Continuous W) (hw0 : ∀ U, 0 ≤ W U)
    (hi : ∀ U v, W (Function.update U e v) = W U)
    (h : ∀ U, H U ≤ singleLinkCond S e F U) :
    gibbsExpect S (fun U => H U * W U) ≤ gibbsExpect S (fun U => F U * W U) := by
  have hsb := compactBound hs
  obtain ⟨M,hM⟩ := compactBound hf
  obtain ⟨R,hR⟩ := compactBound hw
  rw [← gibbsExpect_singleLinkCond_mul hs.measurable hsb hf.measurable ⟨_,hM⟩
      hw.measurable ⟨_,hR⟩ e hi]
  have hm : Measurable (fun U => singleLinkCond S e F U * W U) :=
    (measurable_singleLinkCond hs.measurable hf.measurable e).mul hw.measurable
  have hb : ∀ U, |singleLinkCond S e F U * W U| ≤ M * R := by
    intro U
    rw [abs_mul]
    have hF := abs_singleLinkCond_le hs.measurable hsb hf.measurable hM e U
    exact mul_le_mul hF (hR U) (abs_nonneg _) ((abs_nonneg _).trans hF)
  have hc : Continuous (fun U => H U * W U) := hh.mul hw
  unfold gibbsExpect
  apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr (gibbsPartition_pos hs.measurable hsb)).le
  apply integral_mono (integrable_mul_gibbsWeight hs.measurable hsb hc.measurable
      (compactBound hc)) (integrable_mul_gibbsWeight hs.measurable hsb hm ⟨_,hb⟩)
  intro U
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h U) (hw0 U)) (exp_pos _).le

lemma C_cont {X : Type*} [TopologicalSpace X] {P Q : X → SU2}
    (hp : Continuous P) (hq : Continuous Q) : Continuous (fun x => C (P x) (Q x)) := by
  simp_rw [C_eq]
  exact continuous_const.sub (cont_nt.comp (((hp.mul hq).mul hp.inv).mul hq.inv))

variable {L T : ℕ} [NeZero L] [NeZero T]

/-- Valid for any two continuous loop words with the indicated private
links, including long words. The second link need not be private to Q. -/
theorem weighted_words (hL : 2 ≤ L) (hT : 2 ≤ T) {β : ℝ} (hβ : 0 ≤ β)
    {P Q : Config4 L T → SU2} (hp : Continuous P) (hq : Continuous Q)
    (e f : Link4 L T)
    (he : ∀ U, ∃ p, ∀ v, P (Function.update U e v) = v*p)
    (hQ : ∀ U v, Q (Function.update U e v) = Q U)
    (hf : ∀ U, ∃ q, ∀ v, Q (Function.update U f v) = v*q)
    {W : Config4 L T → ℝ} (hw : Continuous W) (hw0 : ∀ U, 0 ≤ W U)
    (hi : ∀ U v, W (Function.update U e v) = W U)
    (hj : ∀ U v, W (Function.update U f v) = W U) :
    12 / (6*β+4)^2 * wilsonExpect4 L T β W ≤
      wilsonExpect4 L T β (fun U => C (P U) (Q U) * W U) := by
  have hs : Continuous (wilsonAction4 (L:=L) (T:=T) β) := continuous_wilsonAction4 β
  have hD : Continuous (fun U => d (Q U)) := cont_d.comp hq
  have hD' : Continuous (fun U => gain β * d (Q U)) := continuous_const.mul hD
  have hx := compare e hs (C_cont hp hq) hD' hw hw0 hi (fun U => by
    obtain ⟨p,hp'⟩ := he U
    apply conditional_C hL hT hβ e _ U p (Q U)
    intro v
    rw [hp' v,hQ])
  have hy := compare f hs hD (H:=fun _ => gain β * (3/4)) continuous_const hw hw0 hj
    (fun U => by
      obtain ⟨q,hq'⟩ := hf U
      apply conditional_d hL hT hβ f _ U q
      intro v
      rw [hq' v])
  simp only [mul_assoc, gibbsExpect_const_mul] at hx hy
  rw [wilsonExpect4_eq_gibbsExpect, wilsonExpect4_eq_gibbsExpect]
  have hcoeff : 12 / (6*β+4)^2 = gain β * (gain β * (3/4)) := by
    unfold gain
    field_simp
    ring
  rw [hcoeff, mul_assoc, mul_assoc]
  exact (mul_le_mul_of_nonneg_left hy (gain_pos hβ).le).trans hx

lemma plaq_head (hL : 2 ≤ L) (hT : 2 ≤ T) (x : Site4 L T) {μ ν : Fin 4} (h : μ ≠ ν)
    (U : Config4 L T) :
    ∃ p, ∀ v, plaquetteHol4 (Function.update U (x,μ) v) x μ ν = v*p := by
  refine ⟨U (stepSite4 x μ, ν) * (U (stepSite4 x ν, μ))⁻¹ * (U (x, ν))⁻¹, fun v => ?_⟩
  have h1 : (stepSite4 x μ, ν) ≠ (x,μ) := fun he => h.symm (congrArg Prod.snd he)
  have h2 : (stepSite4 x ν, μ) ≠ (x,μ) :=
    fun he => stepSite4_ne_self hL hT x ν (congrArg Prod.fst he)
  have h3 : (x,ν) ≠ (x,μ) := fun he => h.symm (congrArg Prod.snd he)
  simp only [plaquetteHol4, Function.update_self, Function.update_of_ne h1,
    Function.update_of_ne h2, Function.update_of_ne h3, mul_assoc]

/-- A direct all-coupling bound. The planes may share an edge.
P is oriented to start with a direction outside Q's plane. -/
theorem bare_wilson4 (hL : 2 ≤ L) (hT : 2 ≤ T) {β : ℝ} (hβ : 0 ≤ β)
    (x : Site4 L T) {μ ν ρ σ : Fin 4} (hp : μ ≠ ν) (hq : ρ ≠ σ)
    (hμρ : μ ≠ ρ) (hμσ : μ ≠ σ)
    {W : Config4 L T → ℝ} (hw : Continuous W) (hw0 : ∀ U, 0 ≤ W U)
    (hi : ∀ U v, W (Function.update U (x,μ) v) = W U)
    (hj : ∀ U v, W (Function.update U (x,ρ) v) = W U) :
    12 / (6*β+4)^2 * wilsonExpect4 L T β W ≤
      wilsonExpect4 L T β (fun U => C (plaquetteHol4 U x μ ν) (plaquetteHol4 U x ρ σ) * W U) := by
  refine weighted_words hL hT hβ (continuous_plaquetteHol4 x μ ν)
    (continuous_plaquetteHol4 x ρ σ) (x,μ) (x,ρ)
    (plaq_head hL hT x hp) ?_ (plaq_head hL hT x hq) hw hw0 hi hj
  intro U v
  have hr (y : Site4 L T) : (y,ρ) ≠ (x,μ) := fun he => hμρ.symm (congrArg Prod.snd he)
  have hv (y : Site4 L T) : (y,σ) ≠ (x,μ) := fun he => hμσ.symm (congrArg Prod.snd he)
  simp only [plaquetteHol4, Function.update_of_ne (hr _), Function.update_of_ne (hv _)]

theorem complementary (hL : 2 ≤ L) (hT : 2 ≤ T) {β : ℝ} (hβ : 0 ≤ β)
    (x : Site4 L T) :
    12 / (6*β+4)^2 ≤ wilsonExpect4 L T β
      (fun U => C (plaquetteHol4 U x 0 1) (plaquetteHol4 U x 2 3)) := by
  have hs : Continuous (wilsonAction4 (L:=L) (T:=T) β) := continuous_wilsonAction4 β
  have h := bare_wilson4 hL hT hβ x (μ:=0) (ν:=1) (ρ:=2) (σ:=3) (by decide)
    (by decide) (by decide) (by decide) (W:=fun _ => 1) continuous_const (fun _ => zero_le_one)
    (fun _ _ => rfl) (fun _ _ => rfl)
  have ho : wilsonExpect4 L T β (fun _ => 1) = 1 :=
    gibbsExpect_const hs.measurable (compactBound hs) _
  simpa only [ho, mul_one] using h

end

/-!
## Resolving the two-link component of the Wilson commutator

Only the GTG observable is polynomial. The two one-loop terms being fitted
can be arbitrary. The small rotations and their coefficients are fixed
before the Wilson configuration is sampled.
-/

section

/-- The mixed difference with respect to the two left rotations. -/
def mixed (r s p q : SU2) : ℝ := C (r*p) (s*q) - C (r*p) q - C p (s*q) + C p q

lemma mixed_symm (r s p q : SU2) : mixed r s p q = mixed s r q p := by
  unfold mixed
  rw [C_symm (r*p) (s*q), C_symm (r*p) q, C_symm p (s*q), C_symm p q]
  ring

lemma mixed_cont (r s : SU2) :
    Continuous (fun z : SU2 × SU2 => mixed r s z.1 z.2) := by
  have hp : Continuous (fun z : SU2 × SU2 => r*z.1) := continuous_const.mul continuous_fst
  have hq : Continuous (fun z : SU2 × SU2 => s*z.2) := continuous_const.mul continuous_snd
  exact (((C_cont hp hq).sub (C_cont hp continuous_snd)).sub
    (C_cont continuous_fst hq)).add (C_cont continuous_fst continuous_snd)

lemma large_rotation (p q : SU2) : ∃ r s, 1/4 < |mixed r s p q| := by
  have ho : normTrace (1 : SU2) = 1 := rfl
  have hl (g : SU2) : C 1 g = 0 := by simp [C_eq,ho]
  have hr (g : SU2) : C g 1 = 0 := by rw [C_symm,hl]
  have hij : C su2I su2J = 2 := by
    change 2 * (((0:ℝ)*0-0*1)^2+(0*0-1*0)^2+(1*1-0*0)^2) = 2
    norm_num
  by_contra! h
  have he (r s : SU2) : |C r s - C r q - C p s + C p q| ≤ 1/4 := by
    simpa only [mixed, mul_assoc, inv_mul_cancel, mul_one] using h (r*p⁻¹) (s*q⁻¹)
  have h1 := (abs_le.mp (he su2I su2J)).2
  have h2 := (abs_le.mp (he 1 1)).2
  have h3 := (abs_le.mp (he su2I 1)).1
  have h4 := (abs_le.mp (he 1 su2J)).1
  simp only [hl,hr,hij] at h1 h2 h3 h4
  linarith

theorem finite_rotations : ∃ A : Finset (SU2 × SU2), ∀ p q,
    1/4 ≤ ∑ z ∈ A, |mixed z.1 z.2 p q| := by
  classical
  let V (z : SU2 × SU2) := {w : SU2 × SU2 | 1/4 < |mixed z.1 z.2 w.1 w.2|}
  have ho (z) : IsOpen (V z) := isOpen_lt continuous_const (mixed_cont z.1 z.2).abs
  have hc : (Set.univ : Set (SU2 × SU2)) ⊆ ⋃ z, V z := by
    rintro ⟨p,q⟩ -
    obtain ⟨r,s,h⟩ := large_rotation p q
    exact Set.mem_iUnion.mpr ⟨(r,s), h⟩
  obtain ⟨A,hA⟩ := isCompact_univ.elim_finite_subcover V ho hc
  refine ⟨A, fun p q => ?_⟩
  obtain ⟨z,hz,he⟩ := Set.mem_iUnion₂.mp (hA (Set.mem_univ (p,q)))
  have ht : 1/4 < |mixed z.1 z.2 p q| := he
  exact ht.le.trans (Finset.single_le_sum (f:=fun a : SU2 × SU2 => |mixed a.1 a.2 p q|)
    (fun _ _ => abs_nonneg _) hz)

/-- Normalize 1+t r. This direction does not depend on either input loop. -/
lemma normalize_step (t : ℝ) (ht : |t| ≤ 1/2) (r : SU2) :
    ∃ (g : SU2) (c : ℝ), 0 < c ∧ c^2 = 1+2*t*normTrace r+t^2 ∧
      1-2*t^2 ≤ normTrace g ∧
      ∀ p : SU2, c * normTrace (g*p) = normTrace p + t*normTrace (r*p) := by
  have h := abs_normTrace_le_one r
  have hl : 1/2 ≤ 1 + t * normTrace r := by
    have hu := mul_le_mul ht h (abs_nonneg _) (by norm_num)
    rw [← abs_mul] at hu
    linarith [(abs_le.mp hu).1]
  have hx : 0 ≤ t^2 * (1-(normTrace r)^2) :=
    mul_nonneg (sq_nonneg _) (by nlinarith [sq_abs (normTrace r),abs_nonneg (normTrace r)])
  have he : (1 + t*normTrace r)^2 ≤ 1+2*t*normTrace r+t^2 := by linarith
  let c := √(1+2*t*normTrace r+t^2)
  have hc : 1+t*normTrace r ≤ c :=
    (Real.le_sqrt (by linarith) ((sq_nonneg _).trans he)).mpr he
  have hc0 : 0 < c := by linarith
  have hc2 : c^2 = 1+2*t*normTrace r+t^2 := Real.sq_sqrt ((sq_nonneg _).trans he)
  let g : SU2 := ⟨![ (1+t*r.1 0)/c, t*r.1 1/c, t*r.1 2/c, t*r.1 3/c ], by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp
    unfold normTrace at hc2
    linarith only [hc2,congrArg (fun z : ℝ => t^2*z) r.2]⟩
  refine ⟨g,c,hc0,hc2,?_,?_⟩
  · have hb : 1/2 ≤ c*(c+1+t*normTrace r) := by
      nlinarith only [mul_le_mul (hl.trans hc)
        (show 1 ≤ c+1+t*normTrace r by linarith) (by norm_num) hc0.le]
    change 1-2*t^2 ≤ (1+t*normTrace r)/c
    rw [le_div_iff₀ hc0]
    apply le_of_mul_le_mul_right _ (show 0 < c+1+t*normTrace r by linarith)
    linarith only [hc2, mul_le_mul_of_nonneg_left hb (sq_nonneg t), sq_nonneg (t*normTrace r)]
  · intro p
    have hv (x : SU2) : normTrace (x*p) =
        x.1 0*p.1 0-x.1 1*p.1 1-x.1 2*p.1 2-x.1 3*p.1 3 := rfl
    rw [hv,hv]
    simp only [g, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, normTrace]
    field_simp
    ring

/-- A large mixed variation is exactly determined by two small variations. -/
theorem interpolate {t : ℝ} (ht : |t| ≤ 1/2) (r : SU2) :
    ∃ (g k : SU2) (x y : ℝ), 0 ≤ x ∧ 0 ≤ y ∧ x+y=2+2*t^2 ∧
      1-2*t^2 ≤ normTrace g ∧ 1-2*t^2 ≤ normTrace k ∧ ∀ s p q,
      2*t^2 * mixed r s p q = x * mixed g s p q + y * mixed k s p q := by
  obtain ⟨g,c,_,hc,hg,hc'⟩ := normalize_step t ht r
  obtain ⟨k,d',_,hd,hk,hd'⟩ := normalize_step (-t) (by rwa [abs_neg]) r
  have hsum : c^2+d'^2 = 2+2*t^2 := by linarith
  have ht' (p : SU2) :
      c^2 * normTrace (g*p)^2 + d'^2 * normTrace (k*p)^2 =
       2 * normTrace p^2 + 2*t^2 * normTrace (r*p)^2 := by
    rw [← mul_pow, ← mul_pow, hc',hd']
    ring
  have op (p q : SU2) :
      c^2 * C (g*p) q + d'^2 * C (k*p) q =
        2*C p q + 2*t^2*C (r*p) q := by
    simp_rw [C_trace, mul_assoc]
    linarith only [ht' (p*q), ht' (p*q⁻¹),
      congrArg (fun z => z * (-2 + 4 * normTrace q^2)) (ht' p),
      congrArg (fun z => z * d q) hsum]
  refine ⟨g,k,c^2,d'^2,sq_nonneg _,sq_nonneg _,hsum,hg,by simpa using hk,?_⟩
  intro s p q
  unfold mixed
  linarith only [op p (s*q), op p q, congrArg (fun z => z * (C p (s*q) - C p q)) hsum]

end

/-!
## Cost of two prescribed link rotations in the actual Wilson ensemble

The exponent inequality only uses second differences along one link, so
the two links can share plaquettes. Group translations preserve product Haar.
-/

section

lemma two_trace (g p : SU2) :
    normTrace (g*p) + normTrace (g⁻¹*p) = 2*normTrace g*normTrace p := by
  simp only [normTrace, su2_mul_val, su2_inv_val, qmul, qconj]
  ring

variable {L T : ℕ}

lemma mul_update (e : Link4 L T) (g : SU2) (U : Config4 L T) :
    singleLinkMul e g U = Function.update U e (g * U e) := by
  funext j
  by_cases h : j = e
  · subst j
    simp [singleLinkMul]
  · simp [singleLinkMul,h]

lemma mul_comp (e : Link4 L T) (g k : SU2) (U : Config4 L T) :
    singleLinkMul e g (singleLinkMul e k U) = singleLinkMul e (g*k) U := by
  funext j
  by_cases h : j = e <;> simp [singleLinkMul, h, mul_assoc]

lemma mul_one_link (e : Link4 L T) (U : Config4 L T) : singleLinkMul e 1 U = U := by
  funext j
  simp [singleLinkMul]

lemma mul_cont (e : Link4 L T) (g : SU2) :
    Continuous (singleLinkMul e g) := by
  apply continuous_pi
  intro j
  by_cases h : j = e
  · subst j
    simp only [singleLinkMul, ite_true]
    exact continuous_const.mul (continuous_apply _)
  · simp only [singleLinkMul, h, ite_false]
    exact continuous_apply _

lemma shift_int (e : Link4 L T) (g : SU2) (F : Config4 L T → ℝ) :
    (∫ U, F (singleLinkMul e g U) ∂configHaar4 L T) =
      ∫ U, F U ∂configHaar4 L T := by
  simp_rw [← singleLinkMulEquiv_apply]
  exact (measurePreserving_singleLinkMulEquiv e g).integral_comp' F

variable [NeZero L] [NeZero T]
lemma action_polar (hL : 2 ≤ L) (hT : 2 ≤ T) {β : ℝ} (hb : 0 ≤ β)
    (e : Link4 L T) (U : Config4 L T) :
    ∃ (c b : ℝ) (p : SU2), 0 ≤ b ∧ b ≤ 6*β ∧ ∀ g,
      wilsonAction4 β (singleLinkMul e g U) = c + b * normTrace (g*p) := by
  obtain ⟨r,hr,hr',q,hq⟩ := polar (stapleSum4 U e)
  have hr6 : r ≤ 6 := by nlinarith [qnormSq_stapleSum4_le U e]
  refine ⟨β*(wilsonAction4 1 U - linkPlaqSum4 U e),β*r,U e * q⁻¹,
    mul_nonneg hb hr, by nlinarith, fun g => ?_⟩
  rw [mul_update, wilsonAction4_update_eq_staple hL hT, ← mul_assoc g,
    ← qdot_su2_eq_normTrace_mul_inv]
  simp only [qdot, hq]
  ring

lemma action_second (hL : 2 ≤ L) (hT : 2 ≤ T) {β : ℝ} (hb : 0 ≤ β)
    (e : Link4 L T) {g : SU2} {t : ℝ} (hg : 1-2*t^2 ≤ normTrace g) (U : Config4 L T) :
    2 * wilsonAction4 β U ≤ wilsonAction4 β (singleLinkMul e g U) +
      wilsonAction4 β (singleLinkMul e g⁻¹ U) + 24*β*t^2 := by
  obtain ⟨c,b,p,hb0,hb6,he⟩ := action_polar hL hT hb e U
  have he1 := he 1
  rw [mul_one_link, one_mul] at he1
  rw [he1,he,he]
  have h1 : 0 ≤ 1 - normTrace g :=
    sub_nonneg.mpr ((le_abs_self _).trans (abs_normTrace_le_one _))
  have h2 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_normTrace_le_one p))
    (mul_nonneg hb0 h1)
  have h3 := mul_le_mul hb6 (show 1 - normTrace g ≤ 2*t^2 by linarith) h1 (by positivity)
  linarith only [h2,h3,congrArg (fun z => b*z) (two_trace g p)]

lemma action_powers (hL : 2 ≤ L) (hT : 2 ≤ T) {β : ℝ} (hb : 0 ≤ β)
    (e : Link4 L T) {g : SU2} {t : ℝ} (hg : 1-2*t^2 ≤ normTrace g) (U : Config4 L T) :
    3 * wilsonAction4 β (singleLinkMul e g U) - 2 * wilsonAction4 β U ≤
      wilsonAction4 β (singleLinkMul e (g^3) U) + 72*β*t^2 ∧
    4 * wilsonAction4 β (singleLinkMul e g U) - 3 * wilsonAction4 β U ≤
      wilsonAction4 β (singleLinkMul e (g^4) U) + 144*β*t^2 := by
  have h (k : ℕ) := action_second hL hT hb e hg (singleLinkMul e (g^(k+1)) U)
  have h1 (k : ℕ) : g * g^(k+1) = g^(k+2) := (pow_succ' g (k+1)).symm
  have h2 (k : ℕ) : g⁻¹ * g^(k+1) = g^k := by rw [pow_succ', inv_mul_cancel_left]
  simp only [mul_comp,h1,h2] at h
  have ha := h 0
  have hd := h 1
  have hc := h 2
  norm_num only [Nat.reduceAdd, pow_one, pow_zero, mul_one_link] at ha hd hc
  constructor <;> linarith only [ha,hd,hc]

theorem two_cost (hL : 2 ≤ L) (hT : 2 ≤ T) {β : ℝ} (hb : 0 ≤ β)
    (e f : Link4 L T) {g k : SU2} {t : ℝ}
    (hg : 1-2*t^2 ≤ normTrace g) (hk : 1-2*t^2 ≤ normTrace k)
    (U : Config4 L T) :
    wilsonWeight4 β (singleLinkMul e g (singleLinkMul f k U))^2 ≤
      exp (108*β*t^2) * wilsonWeight4 β U *
        ((wilsonWeight4 β (singleLinkMul e (g^4) (singleLinkMul f k U)) +
          wilsonWeight4 β (singleLinkMul f (k^3) U))/2) := by
  let A := wilsonAction4 β (singleLinkMul e (g^4) (singleLinkMul f k U))
  let B := wilsonAction4 β (singleLinkMul f (k^3) U)
  have h : 2 * wilsonAction4 β (singleLinkMul e g (singleLinkMul f k U)) ≤
      108*β*t^2 + wilsonAction4 β U + (A+B)/2 := by
    unfold A B
    linarith only [(action_powers hL hT hb e hg (singleLinkMul f k U)).2,
      (action_powers hL hT hb f hk U).1]
  have ha : exp ((A+B)/2) ≤ (exp A + exp B)/2 := by
    have hh := sq_nonneg (exp (A/2) - exp (B/2))
    have hu (v : ℝ) : exp (v/2)^2 = exp v := by rw [sq, ← exp_add, add_halves]
    rw [add_div, exp_add]
    linarith only [hh,hu A,hu B]
  unfold wilsonWeight4
  rw [sq, ← exp_add, ← two_mul]
  have hl := Real.exp_le_exp.mpr h
  rw [exp_add,exp_add] at hl
  exact hl.trans (mul_le_mul_of_nonneg_left ha (by positivity))

end

/-!
## Weighted change of variables under two link rotations
-/

section

variable {L T : ℕ}

def area (W F : Config4 L T → ℝ) : ℝ :=
  ∫ U, W U * F U ∂configHaar4 L T

lemma aint {W F : Config4 L T → ℝ} (hw : Continuous W) (hf : Continuous F) :
    Integrable (fun U => W U * F U) (configHaar4 L T) :=
  (hw.mul hf).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma aadd {W F G : Config4 L T → ℝ} (hw : Continuous W)
    (hf : Continuous F) (hg : Continuous G) :
    area W (fun U => F U + G U) = area W F + area W G := by
  unfold area
  simp only [mul_add]
  rw [integral_add (aint hw hf) (aint hw hg)]

lemma ascale (W : Config4 L T → ℝ) (c : ℝ) (F : Config4 L T → ℝ) :
    area W (fun U => c * F U) = c * area W F := by
  unfold area
  simp_rw [mul_left_comm _ c]
  rw [integral_const_mul]

lemma acmp {W F G : Config4 L T → ℝ} (hw : Continuous W) (hw0 : ∀ U, 0 ≤ W U)
    (hf : Continuous F) (hg : Continuous G) (h : ∀ U, F U ≤ G U) :
    area W F ≤ area W G :=
  integral_mono (aint hw hf) (aint hw hg) (fun U => mul_le_mul_of_nonneg_left (h U) (hw0 U))

lemma ashift {W : Config4 L T → ℝ} {e : Link4 L T}
    (hi : ∀ U v, W (Function.update U e v) = W U) (g : SU2) (F : Config4 L T → ℝ) :
    area W (fun U => F (singleLinkMul e g U)) = area W F := by
  have he (U) : W (singleLinkMul e g U) = W U := by rw [mul_update,hi]
  unfold area
  simpa only [he] using shift_int e g (fun U => W U * F U)

lemma shift_back {W : Config4 L T → ℝ} {e f : Link4 L T}
    (hi : ∀ U v, W (Function.update U e v) = W U)
    (hj : ∀ U v, W (Function.update U f v) = W U)
    (g k : SU2) (F G : Config4 L T → ℝ) :
    area W (fun U => F (singleLinkMul e g (singleLinkMul f k U)) * G U) =
      area W (fun U => F U * G (singleLinkMul f k⁻¹ (singleLinkMul e g⁻¹ U))) := by
  rw [← ashift hj k⁻¹ (fun U => F (singleLinkMul e g (singleLinkMul f k U)) * G U)]
  simp only [mul_comp,mul_inv_cancel,mul_one_link]
  rw [← ashift hi g⁻¹ (fun U => F (singleLinkMul e g U) * G (singleLinkMul f k⁻¹ U))]
  simp only [mul_comp,mul_inv_cancel,mul_one_link]

lemma young_density {u b k : ℝ} (hu : 0 < u) (hb : b^2 ≤ k*u) (a z : ℝ) :
    2*z*(|a| * b) ≤ a^2*u + z^2*k := by
  apply le_of_mul_le_mul_right _ hu
  have hs := sq_nonneg (|a| * u-z*b)
  rw [sub_sq, mul_pow, sq_abs] at hs
  linarith only [hs,mul_le_mul_of_nonneg_left hb (sq_nonneg z)]

variable [NeZero L] [NeZero T]
lemma wc (β : ℝ) : Continuous (wilsonWeight4 (L:=L) (T:=T) β) :=
  (continuous_wilsonAction4 β).rexp

/-- An integrated quadratic cost. z is a free Young parameter. -/
theorem move_two (hL : 2 ≤ L) (hT : 2 ≤ T) {β : ℝ} (hb : 0 ≤ β)
    {e f : Link4 L T} {W H : Config4 L T → ℝ}
    (hw : Continuous W) (hw0 : ∀ U, 0 ≤ W U)
    (hi : ∀ U v, W (Function.update U e v) = W U)
    (hj : ∀ U v, W (Function.update U f v) = W U)
    (hh : Continuous H) {g k : SU2} {t : ℝ}
    (hg : 1-2*t^2 ≤ normTrace g) (hk : 1-2*t^2 ≤ normTrace k)
    (z : ℝ) :
    2*z * area (fun U => W U * wilsonWeight4 β U)
      (fun U => |H (singleLinkMul e g (singleLinkMul f k U))|) ≤
    area (fun U => W U * wilsonWeight4 β U) (fun U => H U ^ 2) +
      z^2 * exp (108*β*t^2) * area W (wilsonWeight4 β) := by
  let R := wilsonWeight4 (L:=L) (T:=T) β
  let A (U) := R (singleLinkMul f (k⁻¹ ^ 4) (singleLinkMul e g⁻¹ U))
  let B (U) := R (singleLinkMul e (g⁻¹ ^ 3) U)
  let S (U) := R (singleLinkMul f k⁻¹ (singleLinkMul e g⁻¹ U))
  have hr : Continuous R := wc β
  have ha : Continuous A := hr.comp ((mul_cont _ _).comp (mul_cont _ _))
  have ha' : area W A = area W R :=
    (ashift hi g⁻¹ (fun U => R (singleLinkMul f (k⁻¹ ^ 4) U))).trans (ashift hj _ R)
  have hc : Continuous B := hr.comp (mul_cont _ _)
  have hc' : area W B = area W R := ashift hi _ R
  have hs : Continuous S := hr.comp ((mul_cont _ _).comp (mul_cont _ _))
  have hh' : Continuous (fun U => H U ^ 2 * R U) := (hh.pow 2).mul hr
  let c := z^2 * exp (108*β*t^2) / 2
  have hk' : 1-2*t^2 ≤ normTrace k⁻¹ := by rwa [normTrace_inv]
  have hg' : 1-2*t^2 ≤ normTrace g⁻¹ := by rwa [normTrace_inv]
  have h : area W (fun U => 2*z * (|H U| * S U)) ≤
      area W (fun U => H U^2 * R U + c * (A U + B U)) := by
    refine acmp hw hw0 (continuous_const.mul (hh.abs.mul hs))
      (hh'.add (continuous_const.mul (ha.add hc))) (fun U => ?_)
    have hx : S U ^2 ≤ (exp (108*β*t^2)*((A U+B U)/2)) * R U := by
      rw [mul_right_comm]
      exact two_cost hL hT hb f e hk' hg' U
    apply (young_density (show 0 < R U from exp_pos _) hx (H U) z).trans
    unfold c
    exact le_of_eq (by ring)
  have hG : Continuous (fun U => c * (A U + B U)) :=
    continuous_const.mul (ha.add hc)
  rw [ascale, aadd hw hh' hG, ascale, aadd hw ha hc, ha',hc'] at h
  have hid (V : Config4 L T → ℝ) :
      area (fun U => W U * R U) V = area W (fun U => V U * R U) := by
    unfold area
    congr 1
    funext U
    ring
  change 2*z * area (fun U => W U * R U)
    (fun U => |H (singleLinkMul e g (singleLinkMul f k U))|) ≤
      area (fun U => W U * R U) (fun U => H U^2) + z^2 * exp (108*β*t^2) * area W R
  rw [hid,hid,shift_back hi hj g k (fun U => |H U|) R]
  unfold c at h
  exact h.trans (le_of_eq (by ring))

end

/-!
## Resolving arbitrary rotations in the weighted norm
-/

section

variable {L T : ℕ}

def amount (V : Config4 L T → ℝ) (P Q : Config4 L T → SU2) (r s : SU2) :=
  area V (fun U => |mixed r s (P U) (Q U)|)

lemma mixed_obs {P Q : Config4 L T → SU2} (hp : Continuous P) (hq : Continuous Q)
    (r s : SU2) : Continuous (fun U => |mixed r s (P U) (Q U)|) :=
  ((mixed_cont r s).comp (hp.prodMk hq)).abs

lemma amount_symm (V : Config4 L T → ℝ) (P Q : Config4 L T → SU2) (r s : SU2) :
    amount V P Q r s = amount V Q P s r := by
  unfold amount
  simp_rw [mixed_symm r s]

lemma extend_one {V : Config4 L T → ℝ} (hv : Continuous V) (hv0 : ∀ U, 0 ≤ V U)
    {P Q : Config4 L T → SU2} (hp : Continuous P) (hq : Continuous Q)
    {t a D : ℝ} (ht : |t| ≤ 1/2) (ha : 0 ≤ a) (s : SU2)
    (h : ∀ g, 1-2*t^2 ≤ normTrace g → a * amount V P Q g s ≤ D)
    (r : SU2) : (t^2 * a) * amount V P Q r s ≤ (1+t^2)*D := by
  obtain ⟨g,k,x,y,hx,hy,hs,hg,hk,he⟩ := interpolate ht r
  have hc : Continuous (fun U => x * |mixed g s (P U) (Q U)|) :=
    continuous_const.mul (mixed_obs hp hq _ _)
  have hc' : Continuous (fun U => y * |mixed k s (P U) (Q U)|) :=
    continuous_const.mul (mixed_obs hp hq _ _)
  have hh : area V (fun U => (2*t^2)*|mixed r s (P U) (Q U)|) ≤
      area V (fun U => x*|mixed g s (P U) (Q U)| + y*|mixed k s (P U) (Q U)|) := by
    refine acmp hv hv0 (continuous_const.mul (mixed_obs hp hq _ _)) (hc.add hc') (fun U => ?_)
    have hz : 0 ≤ 2*t^2 := by positivity
    rw [← abs_of_nonneg hz, ← abs_mul, he]
    exact (abs_add_le (x*mixed g s (P U) (Q U)) (y*mixed k s (P U) (Q U))).trans
      (le_of_eq (by rw [abs_mul,abs_mul,abs_of_nonneg hx,abs_of_nonneg hy]))
  rw [ascale, aadd hv hc hc', ascale, ascale] at hh
  change 2*t^2 * amount V P Q r s ≤ x * amount V P Q g s + y * amount V P Q k s at hh
  linarith only [mul_le_mul_of_nonneg_left hh ha, mul_le_mul_of_nonneg_left (h g hg) hx,
    mul_le_mul_of_nonneg_left (h k hk) hy, congrArg (fun z => z * D) hs]

lemma extend_both {V : Config4 L T → ℝ} (hv : Continuous V) (hv0 : ∀ U, 0 ≤ V U)
    {P Q : Config4 L T → SU2} (hp : Continuous P) (hq : Continuous Q)
    {t a D : ℝ} (ht : |t| ≤ 1/2) (ha : 0 ≤ a)
    (h : ∀ g k, 1-2*t^2 ≤ normTrace g → 1-2*t^2 ≤ normTrace k → a * amount V P Q g k ≤ D)
    (r s : SU2) : t^4 * a * amount V P Q r s ≤ (1+t^2)^2*D := by
  have hi (k : SU2) (hk : 1-2*t^2 ≤ normTrace k) :
      t^2 * a * amount V Q P k r ≤ (1+t^2)*D := by
    rw [amount_symm]
    exact extend_one hv hv0 hp hq ht ha k (fun g hg => h g k hg hk) r
  have hx := extend_one hv hv0 hq hp ht (show 0 ≤ t^2*a by positivity) r hi s
  rw [amount_symm] at hx
  linarith only [hx]

lemma accumulate {V : Config4 L T → ℝ} (hv : Continuous V) (hv0 : ∀ U, 0 ≤ V U)
    {P Q : Config4 L T → SU2} (hp : Continuous P) (hq : Continuous Q)
    (A : Finset (SU2 × SU2)) (hA : ∀ p q, 1/4 ≤ ∑ z ∈ A, |mixed z.1 z.2 p q|) :
    1/4 * area V (fun _ => 1) ≤ ∑ z ∈ A, amount V P Q z.1 z.2 := by
  classical
  have hc (z : SU2 × SU2) := mixed_obs hp hq z.1 z.2
  have h := acmp hv hv0 (F:= fun _ => 1/4 * 1)
    (G:=fun U => ∑ z ∈ A, |mixed z.1 z.2 (P U) (Q U)|) continuous_const
    (continuous_finsetSum A (fun z _ => hc z)) (fun U => by rw [mul_one]; exact hA _ _)
  rw [ascale] at h
  unfold amount area at *
  simp_rw [Finset.mul_sum] at h
  rw [integral_finsetSum _ (fun z _ => aint hv (hc z))] at h
  exact h

end

/-!
## The irreducible two-link part of the four-dimensional Wilson observable

The result is a lower bound uniform in volume, beta, exterior weight,
and every additive fit by one-link terms. Its scale is that of a squared
commutator defect. It does not assert long-time spectral overlap.
-/

section

variable {L T : ℕ}

lemma four_abs (a b c d : ℝ) :
    |a-b-c+d| ≤ (|a|+|b|)+(|c|+|d|) := by
  rw [show a-b-c+d = (a-b)+(d-c) by ring]
  exact (abs_add_le _ _).trans (add_le_add (abs_sub _ _) ((abs_sub _ _).trans (add_comm _ _).le))

lemma amount_cost {V H : Config4 L T → ℝ} (hv : Continuous V) (hv0 : ∀ U, 0 ≤ V U)
    (hh : Continuous H) {e f : Link4 L T} {P Q : Config4 L T → SU2}
    (hp : Continuous P) (hq : Continuous Q)
    (hd : ∀ r s U, mixed r s (P U) (Q U) =
      H (singleLinkMul e r (singleLinkMul f s U)) -
      H (singleLinkMul e r U) - H (singleLinkMul f s U) + H U)
    {t a D : ℝ} (ha : 0 ≤ a)
    (h : ∀ g k, 1-2*t^2 ≤ normTrace g → 1-2*t^2 ≤ normTrace k →
        a * area V (fun U => |H (singleLinkMul e g (singleLinkMul f k U))|) ≤ D)
    (r s : SU2) (hr : 1-2*t^2 ≤ normTrace r) (hs : 1-2*t^2 ≤ normTrace s) :
    a * amount V P Q r s ≤ 4 * D := by
  have ho : 1-2*t^2 ≤ normTrace 1 := by change _ ≤ (1:ℝ); nlinarith
  let K (g k : SU2) (U) := |H (singleLinkMul e g (singleLinkMul f k U))|
  have hc (g k) : Continuous (K g k) :=
    (hh.comp ((mul_cont _ _).comp (mul_cont _ _))).abs
  have ha1 : Continuous (fun U => K r s U + K r 1 U) := (hc r s).add (hc r 1)
  have ha2 : Continuous (fun U => K 1 s U + K 1 1 U) := (hc 1 s).add (hc 1 1)
  have ht : amount V P Q r s ≤
      area V (fun U => (K r s U + K r 1 U) + (K 1 s U + K 1 1 U)) := by
    refine acmp hv hv0 (mixed_obs hp hq _ _) (ha1.add ha2) (fun U => ?_)
    simp only [hd, K, mul_one_link]
    exact four_abs _ _ _ _
  rw [aadd hv ha1 ha2, aadd hv (hc _ _) (hc _ _), aadd hv (hc _ _) (hc _ _)] at ht
  change ∀ g k, 1-2*t^2 ≤ normTrace g → 1-2*t^2 ≤ normTrace k →
    a * area V (K g k) ≤ D at h
  linarith only [mul_le_mul_of_nonneg_left ht ha,h r s hr hs,h r 1 hr ho,h 1 s ho hs,h 1 1 ho ho]

lemma all_scales {n t E m b : ℝ} (hn : 0 < n) (hb : 0 ≤ b) (hm : 0 ≤ m) (he : 0 ≤ E)
    (ht : t^2 = 1/(54*(1+b)))
    (h : ∀ z : ℝ, 0 ≤ z →
       t^4 * (2*z) * (1/4*m) ≤ n * ((1+t^2)^2*(4*(E + z^2 * exp (108*b*t^2) * m)))) :
    (1 / ((64*n*54^2)^2 * exp 2)) / (1+b)^4 * m ≤ E := by
  have hs : t^2 ≤ 1 := by rw [ht,div_le_iff₀ (by positivity)]; linarith
  have hc : (1+t^2)^2 ≤ 4 := by nlinarith [sq_nonneg t]
  have hx : exp (108*b*t^2) ≤ exp 2 := by
    apply exp_le_exp.mpr
    rw [ht, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  have hu (z : ℝ) (hz : 0 ≤ z) :
      t^4*z*m ≤ 32*n*(E+z^2*exp 2*m) := by
    have hi := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 4*(E+z^2*exp (108*b*t^2)*m))) hn.le
    have hk := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ n*z^2*m)
    linarith only [h z hz, hi,hk]
  have hh := hu (t^4/(64*n*exp 2)) (by positivity)
  have hy : (t^4)^2*m ≤ (64*n)^2 * exp 2 * E := by
    field_simp at hh
    linarith only [hh]
  rw [show t^4 = (t^2)^2 by ring, ht] at hy
  field_simp at hy ⊢
  linarith only [hy]

variable [NeZero L] [NeZero T]
theorem interaction_bound
    (A : Finset (SU2 × SU2)) (hA : ∀ p q, 1/4 ≤ ∑ z ∈ A, |mixed z.1 z.2 p q|)
    (hn : 0 < (A.card : ℝ))
    (hL : 2 ≤ L) (hT : 2 ≤ T) {β : ℝ} (hb : 0 ≤ β) {e f : Link4 L T}
    {W H : Config4 L T → ℝ} {P Q : Config4 L T → SU2}
    (hw : Continuous W) (hw0 : ∀ U, 0 ≤ W U)
    (hi : ∀ U v, W (Function.update U e v) = W U)
    (hj : ∀ U v, W (Function.update U f v) = W U)
    (hh : Continuous H) (hp : Continuous P) (hq : Continuous Q)
    (hd : ∀ r s U, mixed r s (P U) (Q U) =
      H (singleLinkMul e r (singleLinkMul f s U)) -
      H (singleLinkMul e r U) - H (singleLinkMul f s U) + H U) :
    (1 / ((64*(A.card : ℝ)*54^2)^2 * exp 2)) / (1+β)^4 * wilsonExpect4 L T β W ≤
      wilsonExpect4 L T β (fun U => H U ^ 2 * W U) := by
  let t := √(1/(54*(1+β)))
  have ht : t^2 = 1/(54*(1+β)) := Real.sq_sqrt (by positivity)
  have ht' : |t| ≤ 1/2 := by
    have hl : t^2 ≤ 1/4 := by
      rw [ht,div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    nlinarith [sq_abs t]
  let V (U) := W U * wilsonWeight4 β U
  have hv : Continuous V := hw.mul (wc β)
  have hv0 (U) : 0 ≤ V U := mul_nonneg (hw0 U) (exp_pos _).le
  have he : 0 ≤ area V (fun U => H U ^ 2) :=
    integral_nonneg (fun U => mul_nonneg (hv0 U) (sq_nonneg _))
  have hm : 0 ≤ area W (wilsonWeight4 β) := integral_nonneg hv0
  have hm' : area V (fun _ => 1) = area W (wilsonWeight4 β) := by
    simp only [area,mul_one,V]
  have h0 := accumulate hv hv0 hp hq A hA
  rw [hm'] at h0
  have hu : (1 / ((64*(A.card : ℝ)*54^2)^2 * exp 2)) / (1+β)^4 *
      area W (wilsonWeight4 β) ≤ area V (fun U => H U^2) := by
    apply all_scales hn hb hm he ht
    intro z hz
    have ha : 0 ≤ 2*z := by positivity
    have hx := amount_cost hv hv0 hh hp hq hd ha
      (fun g k hg hk => move_two hL hT hb hw hw0 hi hj hh hg hk z) (t:=t)
    have h1 := extend_both hv hv0 hp hq ht' ha hx
    apply (mul_le_mul_of_nonneg_left h0 (by positivity : 0 ≤ t^4 * (2*z))).trans
    rw [Finset.mul_sum]
    simpa only [Finset.sum_const,nsmul_eq_mul] using
      Finset.sum_le_sum (s:=A) (fun j _ => h1 j.1 j.2)
  have hid : (fun U => H U ^ 2 * W U * wilsonWeight4 β U) = fun U => V U * H U ^ 2 := by
    funext U
    unfold V
    ring
  unfold wilsonExpect4
  rw [hid, mul_left_comm]
  exact mul_le_mul_of_nonneg_left hu (inv_pos.mpr (wilsonPartition4_pos L T β)).le

end

/-!
## An unconditional mixed GTG response on literal 4D SU(2) plaquettes
-/

section

variable {L T : ℕ}

lemma moves_commute {e f : Link4 L T} (hef : e ≠ f) (g k : SU2) (U : Config4 L T) :
    singleLinkMul e g (singleLinkMul f k U) = singleLinkMul f k (singleLinkMul e g U) := by
  funext j
  by_cases h : j = e
  · subst j
    simp [singleLinkMul,hef]
  · simp [singleLinkMul,h]

variable [NeZero L] [NeZero T]
lemma moves_own (hL : 2 ≤ L) (hT : 2 ≤ T) (x : Site4 L T) {μ ν : Fin 4} (h : μ ≠ ν)
    (g : SU2) (U : Config4 L T) :
    plaquetteHol4 (singleLinkMul (x,μ) g U) x μ ν = g * plaquetteHol4 U x μ ν := by
  obtain ⟨p,hp⟩ := plaq_head hL hT x h U
  have he := hp (U (x,μ))
  rw [Function.update_eq_self] at he
  rw [mul_update,hp,he,mul_assoc]

lemma moves_other (x : Site4 L T) {μ ν ρ : Fin 4} (hμ : ρ ≠ μ) (hν : ρ ≠ ν)
    (g : SU2) (U : Config4 L T) :
    plaquetteHol4 (singleLinkMul (x,ρ) g U) x μ ν = plaquetteHol4 U x μ ν := by
  have hr (y : Site4 L T) : (y,μ) ≠ (x,ρ) := fun he => hμ.symm (congrArg Prod.snd he)
  have hv (y : Site4 L T) : (y,ν) ≠ (x,ρ) := fun he => hν.symm (congrArg Prod.snd he)
  simp only [plaquetteHol4, mul_update, Function.update_of_ne (hr _), Function.update_of_ne (hv _)]

/-- There is a single constant independent of all the displayed parameters.
F can read every link except (x,ρ). G can read every link except (x,μ).
W can read every link except those two. The bound includes both disjoint
and shared-edge pairs. No lattice spacing or spectral assumption enters. -/
theorem wilson4_interaction :
    ∃ c : ℝ, 0 < c ∧
    ∀ {L T : ℕ} [NeZero L] [NeZero T], 2 ≤ L → 2 ≤ T →
    ∀ {β : ℝ}, 0 ≤ β →
    ∀ (x : Site4 L T) {μ ν ρ σ : Fin 4}, μ ≠ ν → ρ ≠ σ → μ ≠ ρ → μ ≠ σ → ρ ≠ ν →
    ∀ {W F G : Config4 L T → ℝ}, Continuous W → (∀ U, 0 ≤ W U) →
    (∀ U v, W (Function.update U (x,μ) v) = W U) →
    (∀ U v, W (Function.update U (x,ρ) v) = W U) →
    Continuous F → Continuous G →
    (∀ U v, F (Function.update U (x,ρ) v) = F U) →
    (∀ U v, G (Function.update U (x,μ) v) = G U) →
    c / (1+β)^4 * wilsonExpect4 L T β W ≤
      wilsonExpect4 L T β (fun U =>
        (C (plaquetteHol4 U x μ ν) (plaquetteHol4 U x ρ σ) - F U - G U)^2 * W U) := by
  obtain ⟨A,hA⟩ := finite_rotations
  have hn : 0 < (A.card : ℝ) := by
    have hh : A ≠ ∅ := by
      intro hz
      have := hA 1 1
      rw [hz, Finset.sum_empty] at this
      norm_num at this
    exact_mod_cast Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hh)
  refine ⟨1 / ((64*(A.card : ℝ)*54^2)^2 * exp 2), by positivity, ?_⟩
  intro L T _ _ hL hT β hb x μ ν ρ σ hp hq hμρ hμσ hρν W F G hw hw0 hi hj hc hd hf hg
  have ch : Continuous (fun U : Config4 L T =>
      C (plaquetteHol4 U x μ ν) (plaquetteHol4 U x ρ σ) - F U - G U) :=
    ((C_cont (continuous_plaquetteHol4 _ _ _) (continuous_plaquetteHol4 _ _ _)).sub hc).sub hd
  refine interaction_bound A hA hn hL hT hb hw hw0 hi hj ch
    (continuous_plaquetteHol4 x μ ν) (continuous_plaquetteHol4 x ρ σ) ?_
  intro r s U
  have hne : (x,μ) ≠ (x,ρ) := fun he => hμρ (congrArg Prod.snd he)
  have h1 (V : Config4 L T) : F (singleLinkMul (x,ρ) s V) = F V := by rw [mul_update,hf]
  have h2 (V : Config4 L T) : G (singleLinkMul (x,μ) r V) = G V := by rw [mul_update,hg]
  have h3 : F (singleLinkMul (x,μ) r (singleLinkMul (x,ρ) s U)) = F (singleLinkMul (x,μ) r U) :=
    by rw [moves_commute hne,h1]
  simp only [mixed,moves_own hL hT x hp,moves_own hL hT x hq,
    moves_other x hμρ hμσ,moves_other x hμρ.symm hρν,h3,h1,h2]
  ring

end

end YMMassGap.QuantumRigidity.GTGWilson
