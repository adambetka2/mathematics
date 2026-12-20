module

public import ym_mass_gap.quantum_rigidity.gtg_wilson_interaction
public import ym_mass_gap.quantum_rigidity.master_loop_polchinski_push
public import ym_mass_gap.volume_gap.rect_wilson

/-!
# A mixed commutator response under the four-dimensional Wilson law

With P and Q two complementary plaquettes, apply the link Laplacian
to the commutator in Q and pair the P derivative with the physical
force. Both private links are based at the common origin.

* `wilson_private` and `wilson_mixed` prove the expectation identities
  under the actual periodic SU(2) measure.
* `weak_traces` is uniform in the volume and aspect ratio.
* `wilson_running` proves positivity of the mixed denominator at weak
  coupling and computes the resulting ratio.
* `inverse_control` and `stage_control` give tolerance bounds for the
  represented levels. Their analytic inputs are on paper.

See `ym/notes/quantum-rigidity/gtg-mixed-action.md`. No lower bound on
the price of the normalized late state is assumed or claimed here.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
open MeasureTheory Real Filter Topology
open YMMassGap YMMassGap.SU2 YMMassGap.Excitation
open YMMassGap.MasterAssembly.SU2SchwingerDyson
open YMMassGap.QuantumRigidity.ComplexFlowShield
open YMMassGap.QuantumRigidity.MasterLoopPolchinskiPush
open YMMassGap.QuantumRigidity.WassersteinSU2BesselPush
open YMMassGap.QuantumRigidity.GTGWilson
namespace YMMassGap.QuantumRigidity.GTGMixedAction

/-! ## Quadratic forms on the quaternion sphere -/

section

def form (v : Quat4) (p : SU2) := qdot p.1 v ^ 2
def vel (v : Quat4) (p : SU2) (i : Fin 3) :=
  2 * qdot p.1 v * qdot (imagUnit i * p).1 v
def acc (v : Quat4) (p : SU2) (i : Fin 3) :=
  2 * (qdot (imagUnit i * p).1 v ^ 2 - qdot p.1 v ^ 2)

theorem at_zero (i : Fin 3) : rotPath i 0 = 1 := by
  apply Subtype.ext
  funext k
  change (rotPath i 0).1 k = qone k
  fin_cases k <;> simp [rotPath,qone]

theorem dot_deriv (v : Quat4) (p : SU2) (i : Fin 3) :
    HasDerivAt (fun t => qdot (rotPath i t * p).1 v) (qdot (imagUnit i * p).1 v) 0 := by
  simp_rw [qdot_rotPath_mul]
  simpa using! (((Real.hasDerivAt_cos 0).mul_const (qdot p.1 v)).add
    ((Real.hasDerivAt_sin 0).mul_const (qdot (imagUnit i * p).1 v)))

theorem dot_vel (v : Quat4) (p : SU2) (i : Fin 3) :
    HasDerivAt (fun t => qdot (imagUnit i * (rotPath i t * p)).1 v) (-qdot p.1 v) 0 := by
  simp_rw [qdot_imagUnit_rotPath_mul]
  simpa using! (((Real.hasDerivAt_cos 0).mul_const (qdot (imagUnit i * p).1 v)).sub
    ((Real.hasDerivAt_sin 0).mul_const (qdot p.1 v)))

theorem form_deriv (v : Quat4) (p : SU2) (i : Fin 3) :
    HasDerivAt (fun t => form v (rotPath i t * p)) (vel v p i) 0 := by
  simpa [form,vel,at_zero] using! (dot_deriv v p i).pow 2

theorem vel_deriv (v : Quat4) (p : SU2) (i : Fin 3) :
    HasDerivAt (fun t => vel v (rotPath i t * p) i) (acc v p i) 0 := by
  unfold vel acc
  convert ((dot_deriv v p i).const_mul 2).mul (dot_vel v p i) using 1
  simp only [at_zero,one_mul]
  ring

theorem acc_sum (v : Quat4) (p : SU2) :
    ∑ i, acc v p i = 2 * qnormSq v - 8 * form v p := by
  unfold acc form
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const]
  simp only [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  linarith only [su2_parseval p v]

end

/-! ## Mixed commutator Laplacian -/

section

def v0 : Quat4 := ![1,0,0,0]
def v1 (q : SU2) : Quat4 := ![0,0,q.1 3,-q.1 2]
def v2 (q : SU2) : Quat4 := ![0,-q.1 3,0,q.1 1]
def v3 (q : SU2) : Quat4 := ![0,q.1 2,-q.1 1,0]

theorem d_eq (p : SU2) : d p = 1 - form v0 p := by
  simp [d,form,qdot,v0,normTrace]

theorem comm_eq (p q : SU2) : C p q =
    2*(form (v1 q) p + form (v2 q) p + form (v3 q) p) := by
  simp [C,su2GTGComm,quatCrossSq,form,qdot,v1,v2,v3]
  ring

theorem cross_trace (q : SU2) :
    qnormSq (v1 q) + qnormSq (v2 q) + qnormSq (v3 q) = 2*d q := by
  simp [qnormSq,qdot,v1,v2,v3,d,normTrace]
  linarith only [q.2]

def first (p q : SU2) (i : Fin 3) :=
  2*(vel (v1 q) p i + vel (v2 q) p i + vel (v3 q) p i)
def second (p q : SU2) (i : Fin 3) :=
  2*(acc (v1 q) p i + acc (v2 q) p i + acc (v3 q) p i)

theorem comm_deriv (p q : SU2) (i : Fin 3) :
    HasDerivAt (fun t => C (rotPath i t * p) q) (first p q i) 0 := by
  simp_rw [comm_eq]
  exact (((form_deriv (v1 q) p i).add (form_deriv (v2 q) p i)).add
    (form_deriv (v3 q) p i)).const_mul 2

theorem first_deriv (p q : SU2) (i : Fin 3) :
    HasDerivAt (fun t => first (rotPath i t * p) q i) (second p q i) 0 :=
  (((vel_deriv (v1 q) p i).add (vel_deriv (v2 q) p i)).add
    (vel_deriv (v3 q) p i)).const_mul 2

theorem laplace (p q : SU2) : ∑ i, second p q i = 8*(d q-C p q) := by
  unfold second
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib,
    acc_sum,acc_sum,acc_sum,comm_eq]
  linarith only [cross_trace q]

def lapQ (p q : SU2) := ∑ j, second q p j

def third (p q : SU2) (i : Fin 3) := 8*(-vel v0 p i-first p q i)
def fourth (p q : SU2) (i : Fin 3) := 8*(-acc v0 p i-second p q i)

theorem lapQ_eq (p q : SU2) : lapQ p q = 8*(d p-C p q) := by
  unfold lapQ
  rw [laplace,C_symm q]

theorem lapQ_deriv (p q : SU2) (i : Fin 3) :
    HasDerivAt (fun t => lapQ (rotPath i t * p) q) (third p q i) 0 := by
  simp_rw [lapQ_eq,d_eq]
  exact (((form_deriv v0 p i).const_sub 1).sub (comm_deriv p q i)).const_mul 8

theorem third_deriv (p q : SU2) (i : Fin 3) :
    HasDerivAt (fun t => third (rotPath i t * p) q i) (fourth p q i) 0 :=
  ((vel_deriv v0 p i).neg.sub (first_deriv p q i)).const_mul 8

def mixedLap (p q : SU2) := ∑ i, fourth p q i

theorem mixed_eq (p q : SU2) : mixedLap p q = 48-64*(d p+d q-C p q) := by
  unfold mixedLap fourth
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_neg_distrib,
    acc_sum,laplace,d_eq p]
  have h : qnormSq v0 = 1 := by simp [v0,qnormSq,qdot]
  rw [h]
  ring

end

/-! ## Continuity of the directional derivatives -/

section

variable {X : Type*} [TopologicalSpace X] {P Q : X → SU2}

theorem dot_cont {V : X → Quat4} (hp : Continuous P) (hv : Continuous V) :
    Continuous (fun x => qdot (P x).1 (V x)) := by
  have hi (k : Fin 4) : Continuous (fun x => (P x).1 k * V x k) :=
    ((continuous_apply k).comp (continuous_subtypeVal.comp hp)).mul
      ((continuous_apply k).comp hv)
  exact (((hi 0).add (hi 1)).add (hi 2)).add (hi 3)

theorem vel_cont {V : X → Quat4} (hp : Continuous P) (hv : Continuous V) (i : Fin 3) :
    Continuous (fun x => vel (V x) (P x) i) :=
  (continuous_const.mul (dot_cont hp hv)).mul
    (dot_cont (P:=fun x => imagUnit i * P x) (continuous_const.mul hp) hv)

theorem acc_cont {V : X → Quat4} (hp : Continuous P) (hv : Continuous V) (i : Fin 3) :
    Continuous (fun x => acc (V x) (P x) i) :=
  continuous_const.mul (((dot_cont (P:=fun x => imagUnit i * P x) (continuous_const.mul hp) hv).pow 2).sub
    ((dot_cont hp hv).pow 2))

theorem cross_cont (hq : Continuous Q) :
    Continuous (fun x => v1 (Q x)) ∧ Continuous (fun x => v2 (Q x)) ∧
    Continuous (fun x => v3 (Q x)) := by
  have hi (k : Fin 4) : Continuous (fun x => (Q x).1 k) :=
    (continuous_apply k).comp (continuous_subtypeVal.comp hq)
  refine ⟨?_,?_,?_⟩ <;> apply continuous_pi <;> intro k <;> fin_cases k
  · exact (continuous_const : Continuous (fun _ : X => (0:ℝ)))
  · exact (continuous_const : Continuous (fun _ : X => (0:ℝ)))
  · exact hi 3
  · exact (hi 2).neg
  · exact (continuous_const : Continuous (fun _ : X => (0:ℝ)))
  · exact (hi 3).neg
  · exact (continuous_const : Continuous (fun _ : X => (0:ℝ)))
  · exact hi 1
  · exact (continuous_const : Continuous (fun _ : X => (0:ℝ)))
  · exact hi 2
  · exact (hi 1).neg
  · exact (continuous_const : Continuous (fun _ : X => (0:ℝ)))

theorem first_cont (hp : Continuous P) (hq : Continuous Q) (i : Fin 3) :
    Continuous (fun x => first (P x) (Q x) i) :=
  continuous_const.mul (((vel_cont hp (cross_cont hq).1 i).add
    (vel_cont hp (cross_cont hq).2.1 i)).add (vel_cont hp (cross_cont hq).2.2 i))

theorem second_cont (hp : Continuous P) (hq : Continuous Q) (i : Fin 3) :
    Continuous (fun x => second (P x) (Q x) i) :=
  continuous_const.mul (((acc_cont hp (cross_cont hq).1 i).add
    (acc_cont hp (cross_cont hq).2.1 i)).add (acc_cont hp (cross_cont hq).2.2 i))

theorem third_cont (hp : Continuous P) (hq : Continuous Q) (i : Fin 3) :
    Continuous (fun x => third (P x) (Q x) i) :=
  continuous_const.mul ((vel_cont hp (V:=fun _ => v0) continuous_const i).neg.sub
    (first_cont hp hq i))

theorem fourth_cont (hp : Continuous P) (hq : Continuous Q) (i : Fin 3) :
    Continuous (fun x => fourth (P x) (Q x) i) :=
  continuous_const.mul ((acc_cont hp (V:=fun _ => v0) continuous_const i).neg.sub
    (second_cont hp hq i))

end

/-! ## Haar differentiation on the actual box -/

section

variable {L T : ℕ}

theorem haar_direction (e : Link4 L T) (i : Fin 3)
    {G G' : Config4 L T → ℝ} (hc : Continuous G) (hc' : Continuous G')
    (hd : ∀ U, HasDerivAt (fun t => G (singleLinkMul e (rotPath i t) U)) (G' U) 0) :
    ∫ U, G' U ∂configHaar4 L T = 0 := by
  let R (t : ℝ) := singleLinkMul e (rotPath i t)
  have hr (U : Config4 L T) (t : ℝ) :
      HasDerivAt (fun s => G (R s U)) (G' (R t U)) t := by
    have hh := hd (R t U)
    have h0 : HasDerivAt (fun s => G (R s (R t U))) (G' (R t U)) (t-t) := by
      rwa [sub_self]
    have he := h0.comp (h:=fun s : ℝ => s-t) t ((hasDerivAt_id t).sub_const t)
    have heq : ∀ s, R (s-t) (R t U) = R s U := fun s => by
      dsimp only [R]
      rw [mul_comp,← rotPath_add]
      ring_nf
    simpa only [Function.comp_def,id_eq,mul_one,heq] using! he
  obtain ⟨M,hM⟩ := compactBound hc'
  have hb (U) (t : ℝ) : ‖G' (R t U)‖ ≤ M := hM _
  have hi := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := configHaar4 L T) (F:=fun t U => G (R t U)) (F':=fun t U => G' (R t U))
    (bound:=fun _ => M) (Metric.ball_mem_nhds (0:ℝ) one_pos)
    (Eventually.of_forall fun _ => (hc.comp (mul_cont e _)).aestronglyMeasurable)
    ((hc.comp (mul_cont e _)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    (hc'.comp (mul_cont e _)).aestronglyMeasurable
    (Eventually.of_forall fun U t _ => hb U t) (integrable_const M)
    (Eventually.of_forall fun U t _ => hr U t)
  have hev : HasDerivAt (fun t => ∫ U, G (R t U) ∂configHaar4 L T)
      (∫ U, G' U ∂configHaar4 L T) 0 := by
    simpa only [R,at_zero,mul_one_link] using! hi.2
  have heq (t) := shift_int e (rotPath i t) G
  simp_rw [R,heq] at hev
  exact hev.unique (hasDerivAt_const _ _)

variable [NeZero L] [NeZero T]

/-- Derivative of the unit-coefficient positive plaquette energy, which
has the opposite sign from the logarithm used by wilsonWeight4. -/
def force (e : Link4 L T) (i : Fin 3) (U : Config4 L T) :=
  -qdot (imagUnit i * U e).1 (stapleSum4 U e)

theorem force_cont (e : Link4 L T) (i : Fin 3) : Continuous (force e i) :=
  (continuous_qdot_stapleSum4 e (imagUnit i)).neg

theorem action_deriv (hL : 2 ≤ L) (hT : 2 ≤ T) (β : ℝ) (e : Link4 L T)
    (i : Fin 3) (U : Config4 L T) :
    HasDerivAt (fun t => wilsonAction4 β (singleLinkMul e (rotPath i t) U))
      (-β * force e i U) 0 := by
  have he (V : Config4 L T) : wilsonAction4 β V = β * wilsonAction4 1 V := by
    simp [wilsonAction4]
  simp_rw [he,wilsonAction4_singleLinkMul hL hT]
  convert ((dot_deriv (stapleSum4 U e) (U e) i).const_add
        (wilsonAction4 1 U - linkPlaqSum4 U e)).const_mul β using 1
  unfold force
  ring

end

/-! ## Integration by parts with the Wilson force -/

section

variable {L T : ℕ} [NeZero L] [NeZero T]
theorem wilson_deriv (hL : 2 ≤ L) (hT : 2 ≤ T) (β : ℝ) (e : Link4 L T)
    (i : Fin 3) {G G' : Config4 L T → ℝ} (hc : Continuous G) (hc' : Continuous G')
    (hd : ∀ U, HasDerivAt (fun t => G (singleLinkMul e (rotPath i t) U)) (G' U) 0) :
    wilsonExpect4 L T β G' = β * wilsonExpect4 L T β (fun U => G U * force e i U) := by
  let W := wilsonWeight4 (L:=L) (T:=T) β
  let F (U) := G U * force e i U
  have hw : Continuous W := wc _
  have hf : Continuous F := hc.mul (force_cont e i)
  have he : ∫ U, (G' U*W U - β * (F U*W U)) ∂configHaar4 L T = 0 := by
    refine haar_direction e i (hc.mul hw)
      ((hc'.mul hw).sub (continuous_const.mul (hf.mul hw))) ?_
    intro U
    convert (hd U).mul (action_deriv hL hT β e i U).exp using 1
    · rfl
    simp only [at_zero,mul_one_link,F,W,wilsonWeight4]
    ring
  rw [integral_sub (aint hc' hw) ((aint hf hw).const_mul β),integral_const_mul,
    sub_eq_zero] at he
  unfold wilsonExpect4
  rw [mul_left_comm β,he]

theorem wilson_sum (β : ℝ) {k : ℕ} {G : Fin k → Config4 L T → ℝ}
    (h : ∀ i, Continuous (G i)) :
    wilsonExpect4 L T β (fun U => ∑ i, G i U) = ∑ i, wilsonExpect4 L T β (G i) := by
  unfold wilsonExpect4
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ => aint (h i) (wc β)),Finset.mul_sum]

theorem wilson_dot (hL : 2 ≤ L) (hT : 2 ≤ T) (β : ℝ) (e : Link4 L T)
    {G G' : Fin 3 → Config4 L T → ℝ}
    (hc : ∀ i, Continuous (G i)) (hc' : ∀ i, Continuous (G' i))
    (hd : ∀ i U, HasDerivAt (fun t => G i (singleLinkMul e (rotPath i t) U)) (G' i U) 0) :
    wilsonExpect4 L T β (fun U => ∑ i, G' i U) =
      β * wilsonExpect4 L T β (fun U => ∑ i, G i U * force e i U) := by
  have hh (i : Fin 3) : Continuous (fun U => G i U * force e i U) :=
    (hc i).mul (force_cont e i)
  rw [wilson_sum β hc',wilson_sum β hh,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => wilson_deriv hL hT β e i (hc i) (hc' i) (hd i)

end

/-! ## Private links and complementary plaquettes -/

section

variable {L T : ℕ} [NeZero L] [NeZero T]
variable {P Q : Config4 L T → SU2}

/-- A directional measurement of the first derivative of the commutator
and the actual force of the other five staples and the marked square. -/
def response (e : Link4 L T) (P Q : Config4 L T → SU2) (U : Config4 L T) :=
  ∑ i, first (P U) (Q U) i * force e i U

/-- Replace the commutator in the response by its Laplacian in the second mark. -/
def mixedResponse (e : Link4 L T) (P Q : Config4 L T → SU2) (U : Config4 L T) :=
  ∑ i, third (P U) (Q U) i * force e i U

theorem private_response (hL : 2 ≤ L) (hT : 2 ≤ T) (β : ℝ)
    (e : Link4 L T) (hp : Continuous P) (hq : Continuous Q)
    (he : ∀ g U, P (singleLinkMul e g U) = g * P U)
    (hh : ∀ g U, Q (singleLinkMul e g U) = Q U) :
    wilsonExpect4 L T β (fun U => 8*(d (Q U)-C (P U) (Q U))) =
      β * wilsonExpect4 L T β (response e P Q) := by
  simp_rw [← laplace]
  exact wilson_dot hL hT β e (first_cont hp hq) (second_cont hp hq)
    (fun i U => by simp_rw [he,hh]; exact first_deriv _ _ i)

theorem private_mixed (hL : 2 ≤ L) (hT : 2 ≤ T) (β : ℝ)
    (e : Link4 L T) (hp : Continuous P) (hq : Continuous Q)
    (he : ∀ g U, P (singleLinkMul e g U) = g * P U)
    (hh : ∀ g U, Q (singleLinkMul e g U) = Q U) :
    wilsonExpect4 L T β (fun U => mixedLap (P U) (Q U)) =
      β * wilsonExpect4 L T β (mixedResponse e P Q) :=
  wilson_dot hL hT β e (third_cont hp hq) (fourth_cont hp hq)
    (fun i U => by simp_rw [he,hh]; exact third_deriv _ _ i)

def faceP (x : Site4 L T) (U : Config4 L T) := plaquetteHol4 U x 0 1
def faceQ (x : Site4 L T) (U : Config4 L T) := plaquetteHol4 U x 2 3

theorem wilson_private (hL : 2 ≤ L) (hT : 2 ≤ T) (β : ℝ) (x : Site4 L T) :
    wilsonExpect4 L T β (fun U => 8*(d (faceQ x U)-C (faceP x U) (faceQ x U))) =
      β * wilsonExpect4 L T β (response (x,0) (faceP x) (faceQ x)) :=
  private_response hL hT β (x,0) (continuous_plaquetteHol4 x 0 1)
    (continuous_plaquetteHol4 x 2 3) (moves_own hL hT x (by decide))
    (moves_other x (by decide) (by decide))

def numerator (x : Site4 L T) (β : ℝ) :=
  wilsonExpect4 L T β (fun U => 48-64*(d (faceP x U)+d (faceQ x U)-C (faceP x U) (faceQ x U)))

def denominator (x : Site4 L T) (β : ℝ) :=
  wilsonExpect4 L T β (mixedResponse (x,0) (faceP x) (faceQ x))

theorem wilson_mixed (hL : 2 ≤ L) (hT : 2 ≤ T) (β : ℝ) (x : Site4 L T) :
    numerator x β = β * denominator x β := by
  unfold numerator denominator
  simp_rw [← mixed_eq]
  exact private_mixed hL hT β (x,0) (continuous_plaquetteHol4 x 0 1)
    (continuous_plaquetteHol4 x 2 3) (moves_own hL hT x (by decide))
    (moves_other x (by decide) (by decide))

end

/-! ## Translation invariance of the local trace sum -/

section

open YMMassGap.VolumeGap
variable {L T : ℕ} [NeZero L] [NeZero T]
def traces (x : Site4 L T) (U : Config4 L T) :=
  ∑ p ∈ plaqPairs4, normTrace (plaquetteHol4 U x p.1 p.2)

theorem traces_cont (x : Site4 L T) : Continuous (traces x) :=
  continuous_finsetSum _ fun p _ => continuous_normTrace.comp (continuous_plaquetteHol4 x p.1 p.2)

theorem succ_add {n : ℕ} [NeZero n] (a b : Fin n) : finSuccMod (a+b) = a + finSuccMod b := by
  apply Fin.ext
  simp only [finSuccMod,Fin.val_add,Nat.mod_add_mod,Nat.add_mod_mod,Nat.add_assoc]

theorem site_add (x y : Site4 L T) (μ : Fin 4) :
    stepSite4 (x + y) μ = x + stepSite4 y μ := by
  rcases x with ⟨a,b,c,d'⟩
  rcases y with ⟨u,v,w,q⟩
  change stepSite4 (a+u,b+v,c+w,d'+q) μ = _
  fin_cases μ <;> simp only [stepSite4,succ_add] <;> rfl

theorem traces_shift (β : ℝ) (x y : Site4 L T) :
    wilsonExpect4 L T β (traces x) = wilsonExpect4 L T β (traces y) := by
  let σ := Equiv.addLeft (x-y)
  let πL : Link4 L T ≃ Link4 L T := σ.prodCongr (Equiv.refl (Fin 4))
  have hs : σ y = x := sub_add_cancel x y
  have he (z) (i) : stepSite4 (σ z) i = σ (stepSite4 z i) := site_add _ _ _
  have hp (U : Config4 L T) (z : Site4 L T) (i j) :
      plaquetteHol4 (piEquiv πL U) z i j = plaquetteHol4 U (σ z) i j := by
    simp only [plaquetteHol4,piEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, πL,
       Equiv.prodCongr_apply,Prod.map_apply,Equiv.refl_apply,he]
  have hw (U) : wilsonWeight4 β (piEquiv πL U) = wilsonWeight4 β U := by
    unfold wilsonWeight4 wilsonAction4
    simp_rw [hp]
    exact congrArg (fun z => exp (β*z)) (Equiv.sum_comp σ (fun z => traces z U))
  have hm : MeasurePreserving (piEquiv πL) (configHaar4 L T) (configHaar4 L T) :=
    measurePreserving_piHaar_equiv πL
  unfold wilsonExpect4
  rw [← hm.integral_comp' (fun U => traces y U * wilsonWeight4 β U)]
  simp_rw [hw,traces,hp,hs]

theorem traces_total (β : ℝ) (x : Site4 L T) :
    wilsonExpect4 L T β (wilsonAction4 1) =
      Fintype.card (Site4 L T) * wilsonExpect4 L T β (traces x) := by
  have he : wilsonExpect4 L T β (wilsonAction4 1) =
      ∑ y : Site4 L T, wilsonExpect4 L T β (traces y) := by
    have hu (U : Config4 L T) : wilsonAction4 1 U = ∑ y, traces y U := one_mul _
    unfold wilsonExpect4
    simp_rw [hu,Finset.sum_mul]
    rw [integral_finsetSum _ (fun i _ => aint (traces_cont i) (wc β)),Finset.mul_sum]
  rw [he,Finset.sum_congr rfl (fun i _ => traces_shift β i x),Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul]

end

/-! ## A product event around the identity -/

section

theorem near_one {ε : ℝ} (hε : 0 < ε) :
    ∃ V : Set SU2, MeasurableSet V ∧ 0 < su2Haar.real V ∧
      ∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V, ∀ w ∈ V, 1-ε ≤ normTrace (a*b*c⁻¹*w⁻¹) := by
  let f (z : (SU2 × SU2) × (SU2 × SU2)) := normTrace (z.1.1*z.1.2*z.2.1⁻¹*z.2.2⁻¹)
  have hc : Continuous f := continuous_normTrace.comp
    ((((continuous_fst.fst).mul continuous_fst.snd).mul continuous_snd.fst.inv).mul continuous_snd.snd.inv)
  have he : f ((1,1),(1,1)) = 1 := by simp [f]; rfl
  have hh : {z | 1-ε < f z} ∈ 𝓝 ((1,1),(1,1)) :=
    hc.continuousAt.preimage_mem_nhds (Ioi_mem_nhds (show 1-ε < f ((1,1),(1,1)) by rw [he];linarith))
  obtain ⟨A,hA,B,hB,h⟩ := mem_nhds_prod_iff.mp hh
  obtain ⟨u,v,hu,h1,hv,h2,h12⟩ := mem_nhds_prod_iff'.mp hA
  obtain ⟨r,s,hr,h3,hs,h4,h34⟩ := mem_nhds_prod_iff'.mp hB
  have ho := (hu.inter hv).inter (hr.inter hs)
  have hp := ho.measure_pos su2Haar ⟨1,⟨h1,h2⟩,h3,h4⟩
  refine ⟨_,ho.measurableSet,ENNReal.toReal_pos hp.ne' (measure_ne_top _ _),?_⟩
  intro a ha b hb c hc' w hw
  exact le_of_lt (show 1-ε < f ((a,b),(c,w)) from h
    ⟨h12 ⟨ha.1.1,hb.1.2⟩,h34 ⟨hc'.2.1,hw.2.2⟩⟩)

def volume (L T : ℕ) := (Fintype.card (Site4 L T) : ℝ)

theorem volume_pos (L T : ℕ) [NeZero L] [NeZero T] : 0 < volume L T :=
  Nat.cast_pos.mpr Fintype.card_pos

theorem cube_mass (L T : ℕ) {V : Set SU2} (hv : 0 < su2Haar.real V) :
    (configHaar4 L T).real (Set.univ.pi (fun _ => V)) =
      exp (volume L T * (4*log (su2Haar.real V))) := by
  rw [measureReal_def,configHaar4,piHaar,Measure.pi_pi,Finset.prod_const, Finset.card_univ,
    ENNReal.toReal_pow]
  unfold volume
  have h4 : 4*log (su2Haar.real V) = (4:ℕ)*log (su2Haar.real V) := by norm_num
  rw [h4,exp_natCast_mul,exp_natCast_mul,exp_log hv,← pow_mul]
  simp [Link4,measureReal_def,mul_comm]

end

/-! ## Lower bound for the mean from the pressure -/

section

variable {L T : ℕ} [NeZero L] [NeZero T]
theorem box_exp {β ε : ℝ} (hb : 0 < β) {V : Set SU2}
    (hV : MeasurableSet V) (hp : 0 < su2Haar.real V)
    (ht : ∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V, ∀ w ∈ V, 1-ε ≤ normTrace (a*b*c⁻¹*w⁻¹)) :
    exp (volume L T * (4*log (su2Haar.real V) + β * (6*(1-ε)))) ≤
      wilsonPartition4 L T β := by
  let S : Set (Config4 L T) := Set.univ.pi (fun _ => V)
  let a := exp (volume L T * (β * (6*(1-ε))))
  have hm : MeasurableSet S := MeasurableSet.univ_pi (fun _ => hV)
  have he (U) (h : U ∈ S) : a ≤ wilsonWeight4 β U := by
    have hu (e) : U e ∈ V := h e (Set.mem_univ e)
    have hsum (x : Site4 L T) : 6*(1-ε) ≤ traces x U := by
      have hh := Finset.sum_le_sum (s:=plaqPairs4) (f:=fun _ => 1-ε)
        (g:=fun p => normTrace (plaquetteHol4 U x p.1 p.2))
        (fun p _ => ht _ (hu _) _ (hu _) _ (hu _) _ (hu _))
      rw [Finset.sum_const,show plaqPairs4.card = 6 by decide,nsmul_eq_mul] at hh
      simpa only [Nat.cast_ofNat] using! hh
    have hz := Finset.sum_le_sum (s:=Finset.univ) (fun x _ => hsum x)
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hz
    unfold a wilsonWeight4 wilsonAction4 volume
    rw [exp_le_exp,mul_left_comm]
    exact mul_le_mul_of_nonneg_left hz hb.le
  have hw : Integrable (wilsonWeight4 β) (configHaar4 L T) :=
    (wc β).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h := integral_mono ((integrable_const a).indicator hm) hw
    (show S.indicator (fun _ => a) ≤ wilsonWeight4 β from fun U => by
      by_cases hh : U ∈ S
      · rw [Set.indicator_of_mem hh]; exact he _ hh
      · rw [Set.indicator_of_notMem hh]; exact (exp_pos _).le)
  rw [integral_indicator_const a hm,smul_eq_mul,show (configHaar4 L T).real S = _
    from cube_mass L T hp] at h
  rw [mul_add,exp_add]
  exact h

theorem weighted_log (t s : ℝ) : exp s - exp t ≤ (s-t)*exp s := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (t-s)) (exp_pos s).le
  rw [← exp_add,sub_add_cancel] at h
  linarith

theorem mean_of_exp {β t : ℝ} (hb : 0 < β)
    (h : exp (β*t) ≤ wilsonPartition4 L T β) :
    t ≤ wilsonExpect4 L T β (wilsonAction4 1) := by
  let W := wilsonWeight4 (L:=L) (T:=T) β
  let S := wilsonAction4 (L:=L) (T:=T) 1
  let μ := configHaar4 L T
  have hw : Integrable W μ := (wc β).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hs : Integrable (fun U => S U * W U) μ := aint (continuous_wilsonAction4 1) (wc β)
  have hi := integral_mono (hw.sub (integrable_const (exp (β*t))))
    ((hs.const_mul β).sub (hw.const_mul (β*t))) (fun U => by
      change W U - exp (β*t) ≤ β * (S U * W U) - β*t * W U
      have ha := weighted_log (β*t) (wilsonAction4 β U)
      change W U - exp (β*t) ≤ (wilsonAction4 β U-β*t)*W U at ha
      rw [show wilsonAction4 β U = β*S U by simp [S,wilsonAction4]] at ha
      linarith only [ha])
  simp only [Pi.sub_apply] at hi
  rw [integral_sub hw (integrable_const _),
      integral_sub (hs.const_mul _) (hw.const_mul _),integral_const,
      probReal_univ,one_smul,integral_const_mul,integral_const_mul] at hi
  change exp (β*t) ≤ ∫ U, W U ∂μ at h
  unfold wilsonExpect4
  rw [le_inv_mul_iff₀ (wilsonPartition4_pos ..)]
  change (∫ U,W U ∂μ)*t ≤ ∫ U,S U*W U ∂μ
  apply le_of_mul_le_mul_left _ hb
  linarith only [h,hi]

end

/-! ## An estimate independent of box dimensions -/

section

/-- No relation between volume and coupling is imposed. -/
theorem weak_traces {ε : ℝ} (hε : 0 < ε) :
    ∃ B > 0, ∀ {L T : ℕ} [NeZero L] [NeZero T] (x : Site4 L T) (β : ℝ),
      B ≤ β → 6-ε ≤ wilsonExpect4 L T β (traces x) := by
  obtain ⟨V,hV,hp,ht⟩ := near_one (show 0 < ε/12 by positivity)
  refine ⟨max 1 (-8*log (su2Haar.real V)/ε),lt_max_of_lt_left zero_lt_one,?_⟩
  intro L T _ _ x β hb
  obtain ⟨hb1,hl⟩ := max_le_iff.mp hb
  have hb' : 0 < β := by linarith
  rw [div_le_iff₀ hε] at hl
  have he : exp (β*(volume L T*(6-ε))) ≤ wilsonPartition4 L T β := by
    refine le_trans ?_ (box_exp hb' hV hp ht)
    rw [exp_le_exp,mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (volume_pos _ _).le
    linarith
  have hm := mean_of_exp hb' he
  rw [traces_total β x] at hm
  exact le_of_mul_le_mul_left hm (volume_pos _ _)

variable {L T : ℕ} [NeZero L] [NeZero T]

theorem trace_price (p : SU2) : d p ≤ 2*(1-normTrace p) := by
  unfold d
  nlinarith only [sq_nonneg (1-normTrace p)]

theorem pair_price (x : Site4 L T) (U) :
    d (faceP x U) + d (faceQ x U) - C (faceP x U) (faceQ x U) ≤ 2*(6-traces x U) := by
  have hh (i j) := (le_abs_self _).trans (abs_normTrace_le_one (plaquetteHol4 U x i j))
  have ho : normTrace (faceP x U) + normTrace (faceQ x U) ≥ traces x U-4 := by
    unfold traces faceP faceQ
    have hp : plaqPairs4 = {(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)} := by decide
    rw [hp]
    simp only [Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,
      Prod.mk.injEq,Fin.reduceEq,and_false,false_and,or_self,not_false_eq_true,
      Finset.sum_singleton]
    linarith only [hh 0 2,hh 0 3,hh 1 2,hh 1 3]
  linarith only [ho,trace_price (faceP x U),trace_price (faceQ x U),
    C_nonneg (faceP x U) (faceQ x U)]

theorem num_lower (x : Site4 L T) (β : ℝ) :
    48-128*(6-wilsonExpect4 L T β (traces x)) ≤ numerator x β := by
  let W := wilsonWeight4 (L:=L) (T:=T) β
  let μ := configHaar4 L T
  have hp : Continuous (faceP x) := continuous_plaquetteHol4 x 0 1
  have hq : Continuous (faceQ x) := continuous_plaquetteHol4 x 2 3
  have hc := (((cont_d.comp hp).add (cont_d.comp hq)).sub (C_cont hp hq))
  have hw : Integrable W μ := (wc β).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  let A (U) := 48-64*(d (faceP x U)+d (faceQ x U)-C (faceP x U) (faceQ x U))
  have ha : Continuous A := continuous_const.sub (continuous_const.mul hc)
  have he := integral_mono (((aint (traces_cont x) (wc β)).const_mul 128).sub
      (hw.const_mul 720)) (aint ha (wc β)) (fun U => by
    change 128 * (traces x U * W U) - 720 * W U ≤ A U * W U
    rw [← mul_assoc,← sub_mul]
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    dsimp only [A]
    linarith only [pair_price x U])
  simp only [Pi.sub_apply] at he
  rw [integral_sub ((aint (traces_cont x) (wc β)).const_mul _) (hw.const_mul _),
    integral_const_mul,integral_const_mul] at he
  have hz := wilsonPartition4_pos L T β
  unfold numerator wilsonExpect4
  apply le_of_mul_le_mul_left _ hz
  change 128*(∫ U,traces x U*W U ∂μ) - 720*wilsonPartition4 L T β ≤
      ∫ U,A U*W U ∂μ at he
  change wilsonPartition4 L T β * (48-128*(6-(wilsonPartition4 L T β)⁻¹*
      (∫ U,traces x U*W U ∂μ))) ≤ wilsonPartition4 L T β *
      ((wilsonPartition4 L T β)⁻¹*(∫ U,A U*W U ∂μ))
  rw [mul_inv_cancel_left₀ hz.ne']
  field_simp
  linarith

end

/-! ## The mixed inverse reading on the bare law -/

section

theorem comm_le (p q : SU2) : C p q ≤ d p+d q := by
  have he (r : SU2) : d r = quatImSq r.1 := by
    unfold d normTrace quatImSq
    linarith only [r.2]
  have hs : C p q ≤ 2*d p*d q := by
    rw [he p,he q]
    unfold C su2GTGComm quatCrossSq quatImSq
    linarith only [sq_nonneg (p.1 1*q.1 1+p.1 2*q.1 2+p.1 3*q.1 3)]
  have h (r : SU2) : d r ≤ 1 := sub_le_self _ (sq_nonneg _)
  nlinarith only [hs,mul_le_mul_of_nonneg_right (h p) (d_nonneg q),
    mul_le_mul_of_nonneg_right (h q) (d_nonneg p)]

theorem num_upper {L T : ℕ} [NeZero L] [NeZero T] (x : Site4 L T) (β : ℝ) :
    numerator x β ≤ 48 := by
  let W := wilsonWeight4 (L:=L) (T:=T) β
  let μ := configHaar4 L T
  have hp : Continuous (faceP x) := continuous_plaquetteHol4 x 0 1
  have hq : Continuous (faceQ x) := continuous_plaquetteHol4 x 2 3
  have hc := (((cont_d.comp hp).add (cont_d.comp hq)).sub (C_cont hp hq))
  have hw : Integrable W μ := (wc β).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  let A (U) := 48-64*(d (faceP x U)+d (faceQ x U)-C (faceP x U) (faceQ x U))
  have ha : Continuous A := continuous_const.sub (continuous_const.mul hc)
  have he := integral_mono (aint ha (wc β)) (hw.const_mul 48) (fun U => by
    change A U * W U ≤ 48 * W U
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    dsimp only [A]
    linarith only [comm_le (faceP x U) (faceQ x U)])
  rw [integral_const_mul] at he
  unfold numerator wilsonExpect4
  rw [inv_mul_le_iff₀ (wilsonPartition4_pos ..),mul_comm _ (48:ℝ)]
  exact he

theorem uniform_mixed {ε : ℝ} (hε : 0 < ε) :
    ∃ B > 0, ∀ {L T : ℕ} [NeZero L] [NeZero T] (x : Site4 L T) (β : ℝ),
      B ≤ β → 48-ε ≤ numerator x β ∧ numerator x β ≤ 48 := by
  obtain ⟨B,hB,h⟩ := weak_traces (show 0 < ε/128 by positivity)
  refine ⟨B,hB,?_⟩
  intro L T _ _ x β hb
  exact ⟨by linarith only [num_lower x β,h x β hb],num_upper x β⟩

def strength (n d' : ℝ) := (d'/n)^2

theorem inverse_strength {n d' : ℝ} (hn : 0 < n) (hd : 0 < d') :
    1/√(strength n d') = n/d' := by
  rw [strength,Real.sqrt_sq (div_pos hd hn).le,one_div_div]

/-- At sufficiently weak coupling the mixed response ratio is defined and
gives the exact inverse coupling, uniformly over all rectangular volumes. -/
theorem wilson_running :
    ∃ B > 0, ∀ {L T : ℕ} [NeZero L] [NeZero T], 2 ≤ L → 2 ≤ T →
    ∀ x : Site4 L T, ∀ β : ℝ, B ≤ β →
      47 ≤ numerator x β ∧ numerator x β ≤ 48 ∧
      0 < denominator x β ∧ 0 < strength (numerator x β) (denominator x β) ∧
      1/√(strength (numerator x β) (denominator x β)) = β := by
  obtain ⟨B,hB,h⟩ := uniform_mixed zero_lt_one
  refine ⟨B,hB,?_⟩
  intro L T _ _ hL hT x β hb
  obtain ⟨hl,hu⟩ := h x β hb
  have he := wilson_mixed hL hT β x
  have hn : 0 < numerator x β := by linarith only [hl]
  have hd : 0 < denominator x β := pos_of_mul_pos_right (he ▸ hn) (hB.le.trans hb)
  refine ⟨by linarith,hu,hd,sq_pos_of_pos (div_pos hd hn),?_⟩
  rw [inverse_strength hn hd,div_eq_iff hd.ne']
  exact he

end

/-! ## Stability and interpolation -/

section

/-- No relative precision on separately large terms is needed if the
Schwinger-Dyson residual is small in absolute units. -/
theorem inverse_control {b n d' η : ℝ} (hb : 0 < b) (hn : 2 ≤ n)
    (hη : η ≤ 1) (he : |n-b*d'| ≤ η) :
    1 ≤ b*d' ∧ 0 < d' ∧ 0 < strength n d' ∧
    |1/√(strength n d') - b| ≤ b*η := by
  have hh : 1 ≤ b*d' := by linarith only [hn,hη,(abs_le.mp he).2]
  have hd : 0 < d' := pos_of_mul_pos_right (zero_lt_one.trans_le hh) hb.le
  have hp : 0 < n := by linarith
  refine ⟨hh,hd,sq_pos_of_pos (div_pos hd hp),?_⟩
  rw [inverse_strength hp hd,div_sub' hd.ne',mul_comm d' b,abs_div,abs_of_pos hd,div_le_iff₀ hd]
  linarith only [he,mul_le_mul_of_nonneg_right hh ((abs_nonneg _).trans he)]

theorem stage_control {b b' n n' d' d'' η η' σ h r : ℝ}
    (hb : 0 < b) (hb' : 0 < b') (hn : 2 ≤ n) (hn' : 2 ≤ n')
    (hη : η ≤ 1) (hη' : η' ≤ 1)
    (he : |n-b*d'| ≤ η) (he' : |n'-b'*d''| ≤ η')
    (hstep : |b'-b-σ*h| ≤ r) :
    |1/√(strength n' d'') - 1/√(strength n d') - σ*h| ≤ r + b*η + b'*η' := by
  have h1 := (inverse_control hb hn hη he).2.2.2
  have h2 := (inverse_control hb' hn' hη' he').2.2.2
  rw [abs_le] at h1 h2 hstep ⊢
  constructor <;> linarith

theorem interpolate_step {u v h σ ε x y : ℝ}
    (hh : 0 < h) (he : |v-u-σ*h| ≤ ε*h) (hxy : x ≤ y) :
    |(u+y/h*(v-u)) - (u+x/h*(v-u)) - σ*(y-x)| ≤ ε*(y-x) := by
  rw [show (u+y/h*(v-u)) - (u+x/h*(v-u)) - σ*(y-x) =
    (y-x)/h * (v-u-σ*h) by field_simp; ring,
    abs_mul,abs_of_nonneg (div_nonneg (sub_nonneg.mpr hxy) hh.le)]
  calc
    _ ≤ (y-x)/h*(ε*h) :=
      mul_le_mul_of_nonneg_left he (div_nonneg (sub_nonneg.mpr hxy) hh.le)
    _ = _ := by field_simp

theorem joined_steps {n : ℕ} (u x : ℕ → ℝ) (σ ε : ℝ)
    (h : ∀ j < n, |u (j+1) - u j - σ*(x (j+1)-x j)| ≤ ε*(x (j+1)-x j)) :
    |u n-u 0-σ*(x n-x 0)| ≤ ε*(x n-x 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := ih (fun j hj => h j (Nat.lt_succ_of_lt hj))
    have h2 := h n (Nat.lt_succ_self _)
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith

end

end YMMassGap.QuantumRigidity.GTGMixedAction
