module

public import ym_mass_gap.entropy.rotation

/-! A gauge-invariant local noncommutativity bound for Wilson theory. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Real
open YMMassGap.MasterAssembly.SU2SchwingerDyson
namespace YMMassGap.LinkRotation

def sizeSq (p : Fin 4 → ℝ) := p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2

def torque (p : SU2) (q : Fin 4 → ℝ) :=
  (p.1 1*q 2 - p.1 2*q 1)^2 +
  (p.1 2*q 3 - p.1 3*q 2)^2 +
  (p.1 3*q 1 - p.1 1*q 3)^2

def imag (p : SU2) := sizeSq p.1

def cross (p q : SU2) := torque p q.1

theorem commutator (p q : SU2) :
    1 - SU2.normTrace (p*q*p⁻¹*q⁻¹) = 2*cross p q := by
  rw [show p*q*p⁻¹*q⁻¹ = p*q*(q*p)⁻¹ by group, ← qdot_su2_eq_normTrace_mul_inv]
  have e := qnormSq_su2 (p*q)
  refine (congrArg (fun z => z - qdot (p*q).1 (q*p).1) e.symm).trans ?_
  change qnormSq (SU2.qmul p.1 q.1) - qdot (SU2.qmul p.1 q.1) (SU2.qmul q.1 p.1) = _
  simp [qnormSq,qdot,SU2.qmul,cross,torque]
  ring

private theorem component {x y z s : ℝ} (eq : z = cos s*x + sin s*y) :
    sin s^2*y^2 ≤ 2*x^2 + 2*z^2 := by
  have h := mul_le_mul_of_nonneg_right (show cos s ^ 2 ≤ 1 by
    nlinarith [sin_sq_add_cos_sq s, sq_nonneg (sin s)]) (sq_nonneg x)
  rw [eq]
  linarith only [h, sq_nonneg (2*cos s*x + sin s*y)]

theorem imag_quad (i : Fin 3) (p : SU2) (s : ℝ) :
    sin s^2*imag (imagUnit i*p) ≤ 2*imag p + 2*imag (rotPath i s*p) := by
  have h (k) := component (rotPath_mul_coord i s p k)
  unfold imag sizeSq
  linarith only [h 1,h 2,h 3]

theorem torque_quad (i : Fin 3) (p : SU2) (q : Fin 4 → ℝ) (s : ℝ) :
    sin s^2*torque (imagUnit i*p) q ≤ 2*torque p q + 2*torque (rotPath i s*p) q := by
  let m := fun (r : SU2) (j k : Fin 4) => r.1 j*q k - r.1 k*q j
  have h (j k) : sin s^2*m (imagUnit i*p) j k ^ 2 ≤
      2*m p j k ^ 2 + 2*m (rotPath i s*p) j k ^ 2 := by
    apply component
    unfold m
    rw [rotPath_mul_coord,rotPath_mul_coord]
    ring
  unfold m at h
  unfold torque
  linarith only [h 1 2,h 2 3,h 3 1]

private theorem left_coord (p : SU2) (i : Fin 3) (k : Fin 4) :
    (imagUnit i*p).1 k = SU2.qmul (imagUnit i).1 p.1 k := rfl

theorem imag_sum (p : SU2) :
    imag p + ∑ i, imag (imagUnit i*p) = 3 := by
  rw [Fin.sum_univ_three]
  simp only [imag,sizeSq,left_coord]
  simp [imagUnit,SU2.qmul]
  linear_combination 3*p.2

theorem torque_sum (p : SU2) (q : Fin 4 → ℝ) :
    torque p q + ∑ i, torque (imagUnit i*p) q = 2*sizeSq q := by
  rw [Fin.sum_univ_three]
  simp only [torque,left_coord]
  simp [imagUnit,SU2.qmul,sizeSq]
  linear_combination (2*(q 1^2+q 2^2+q 3^2))*p.2

variable {L T : ℕ} [NeZero L] [NeZero T]

/-- The two loops need separate first links. Their remaining links need
not be independent under the Wilson measure. -/
theorem weighted_loop_floor (hL : 2 ≤ L) (hT : 2 ≤ T) {b : ℝ} (hb : 0 ≤ b)
    (e f : Link4 L T) (P Q : Config4 L T → SU2)
    (cp : Continuous P) (cq : Continuous Q)
    (pe : ∀ h U, P (singleLinkMul e h U) = h*P U)
    (qe : ∀ h U, Q (singleLinkMul e h U) = Q U)
    (qf : ∀ h U, Q (singleLinkMul f h U) = h*Q U)
    (W : Config4 L T → ℝ) (cw : Continuous W) (hw : ∀ U, 0 ≤ W U)
    (we : ∀ h U, W (singleLinkMul e h U) = W U)
    (wf : ∀ h U, W (singleLinkMul f h U) = W U) :
    12 * wilsonExpect4 L T b W ≤ loss b ^ 2 * wilsonExpect4 L T b
      (fun U => W U * (1 - SU2.normTrace (P U * Q U * (P U)⁻¹ * (Q U)⁻¹))) := by
  have pc (i) : Continuous (fun U => (P U).1 i) := (continuous_su2_coord i).comp cp
  have qc (i) : Continuous (fun U => (Q U).1 i) := (continuous_su2_coord i).comp cq
  have im := average hL hT hb f (F := fun U => W U * imag (Q U)) (G := fun U => 3*W U)
    (cw.mul (((qc 1).pow 2).add ((qc 2).pow 2) |>.add ((qc 3).pow 2)))
    (by intro U; exact mul_nonneg (hw _) (by unfold imag sizeSq; positivity))
    (by
      intro i U s
      simp only [wf,qf]
      linarith only [mul_le_mul_of_nonneg_left (imag_quad i (Q U) s) (hw U)])
    (by
      intro U
      simp only [wf, qf, ← Finset.mul_sum, ← mul_add,imag_sum]
      ring)
  have cr := average hL hT hb e (F := fun U => W U * cross (P U) (Q U))
    (G := fun U => 2 * (W U * imag (Q U)))
    (by
      have m (i j) := (((pc i).mul (qc j)).sub ((pc j).mul (qc i))).pow 2
      exact cw.mul (((m 1 2).add (m 2 3)).add (m 3 1)))
    (by intro U; exact mul_nonneg (hw _) (by unfold cross torque; positivity))
    (by
      intro i U s
      simp only [pe,qe,we,cross]
      linarith only [mul_le_mul_of_nonneg_left (torque_quad i (P U) (Q U).1 s) (hw U)])
    (by
      intro U
      simp only [pe,qe,we,← Finset.mul_sum,← mul_add,cross,torque_sum,imag]
      ring)
  have scale (k : ℝ) (F : Config4 L T → ℝ) :
      wilsonExpect4 L T b (fun U => k*F U) = k*wilsonExpect4 L T b F := by
    unfold wilsonExpect4
    simp_rw [mul_assoc]
    rw [integral_const_mul,mul_left_comm]
  rw [scale 3 W] at im
  rw [scale 2 (fun U => W U * imag (Q U))] at cr
  simp_rw [commutator,mul_left_comm (W _) 2]
  rw [scale 2 (fun U => W U * cross (P U) (Q U))]
  have pos : 0 ≤ loss b := by unfold loss; positivity
  linarith only [im,mul_le_mul_of_nonneg_left cr pos]

/-- The color mismatch of complementary plaquettes at one vertex. -/
def mismatch (x : Site4 L T) (U : Config4 L T) :=
  let p := plaquetteHol4 U x 0 1
  let q := plaquetteHol4 U x 2 3
  1 - SU2.normTrace (p*q*p⁻¹*q⁻¹)

theorem mismatch_gauge (x : Site4 L T) (g : Site4 L T → SU2) (U : Config4 L T) :
    mismatch x (gaugeTransform4 g U) = mismatch x U := by
  unfold mismatch
  simp only [plaquetteHol4_gaugeTransform]
  congr 1
  rw [← SU2.normTrace_conj (g x) (plaquetteHol4 U x 0 1 * plaquetteHol4 U x 2 3 *
    (plaquetteHol4 U x 0 1)⁻¹ * (plaquetteHol4 U x 2 3)⁻¹)]
  congr 1
  group

/-- The lower bound survives every continuous nonnegative reweighting
that leaves the two selected links free. -/
theorem exterior_floor (hL : 2 ≤ L) (hT : 2 ≤ T) {b : ℝ} (hb : 0 ≤ b) (x : Site4 L T)
    (W : Config4 L T → ℝ) (cw : Continuous W) (hw : ∀ U, 0 ≤ W U)
    (we : ∀ h U, W (singleLinkMul (x,0) h U) = W U)
    (wf : ∀ h U, W (singleLinkMul (x,2) h U) = W U) :
    12 * wilsonExpect4 L T b W ≤ loss b ^ 2 *
      wilsonExpect4 L T b (fun U => W U * mismatch x U) := by
  refine weighted_loop_floor hL hT hb (x,0) (x,2) (fun U => plaquetteHol4 U x 0 1)
    (fun U => plaquetteHol4 U x 2 3) (continuous_plaquetteHol4 _ _ _)
    (continuous_plaquetteHol4 _ _ _) ?_ ?_ ?_ W cw hw we wf
  · intro h U
    simp [plaquetteHol4,singleLinkMul,stepSite4_ne_self hL hT, mul_assoc]
  · intro h U
    simp [plaquetteHol4,singleLinkMul]
  · intro h U
    simp [plaquetteHol4,singleLinkMul,stepSite4_ne_self hL hT, mul_assoc]

/-- All volumes and all nonnegative couplings, with no spectral input. -/
theorem plaquette_floor (hL : 2 ≤ L) (hT : 2 ≤ T) {b : ℝ} (hb : 0 ≤ b) (x : Site4 L T) :
    12 ≤ loss b ^ 2 * wilsonExpect4 L T b (mismatch x) := by
  have one : wilsonExpect4 L T b (fun _ => 1) = 1 := by
    unfold wilsonExpect4
    simp only [one_mul]
    exact inv_mul_cancel₀ (wilsonPartition4_pos L T b).ne'
  simpa only [one,one_mul,mul_one] using exterior_floor hL hT hb x (fun _ => 1)
    continuous_const (fun _ => zero_le_one) (fun _ _ => rfl) (fun _ _ => rfl)

end YMMassGap.LinkRotation
