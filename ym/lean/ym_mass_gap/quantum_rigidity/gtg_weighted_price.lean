module

public import ym_mass_gap.quantum_rigidity.gtg_marked_slab

/-!
# A Wilson commutator lower bound with a varying weight

The amplitude may depend on both private links. Only the squared
gradients on those two links enter the estimate.

* `spatial_weighted` gives a simple threshold for a complex amplitude.
* `wilson_tensor` gives a product bound for any finite array of real
  components, with arbitrary bases and pairs. It has no threshold.
* `inverse_bend` uses the two derivative costs in a common sum.

See `ym/notes/quantum-rigidity/gtg-weighted-price.md` for normalization
and the distinction between the local estimate and a spectral gap.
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
open YMMassGap.QuantumRigidity.GTGMixedAction
open YMMassGap.QuantumRigidity.GTGMarkedSlab
namespace YMMassGap.QuantumRigidity.GTGWeightedPrice

def scale (b : ℝ) := 1 + 9 * b
def factor (b : ℝ) := 8 + 4 * scale b

lemma scale_pos {b : ℝ} (hb : 0 ≤ b) : 0 < scale b := by unfold scale; positivity
lemma factor_pos {b : ℝ} (hb : 0 ≤ b) : 0 < factor b := by unfold factor scale; positivity

/-! ## Completing the square against the force -/

def component (b : ℝ) (p : SU2) (v : Quat4) (f g : ℝ) (i : Fin 3) :=
  f^2 * (scale b * vel v p i - b/2 * qnormSq v * g)

def componentD (b : ℝ) (p : SU2) (v : Quat4) (f g j l : ℝ) (i : Fin 3) :=
  2*f*j*(scale b * vel v p i - b/2 * qnormSq v * g) +
    f^2*(scale b * acc v p i - b/2 * qnormSq v * l)

lemma young (p : SU2) (v : Quat4) (z : ℝ) (s : Fin 3 → ℝ) :
    0 ≤ qnormSq v * ∑ i, s i ^ 2 +
      4*z * (∑ i, qdot (imagUnit i * p).1 v * s i) + 4*z^2 := by
  let a i := qdot (imagUnit i * p).1 v
  have ha : ∑ i, a i ^ 2 ≤ qnormSq v := by
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans (su2_parseval p v).le
  have h := (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a s).trans
    (mul_le_mul_of_nonneg_right ha (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  change 0 ≤ qnormSq v * ∑ i, s i ^ 2 + 4*z * (∑ i, a i * s i) + 4*z^2
  linarith only [h, sq_nonneg ((∑ i, a i * s i) + 2*z)]

lemma component_eq (b : ℝ) (p : SU2) (v : Quat4) (f g j l : ℝ) (i : Fin 3) :
    componentD b p v f g j l i - b*(component b p v f g i*g) =
      scale b * f^2 * acc v p i +
      4*(scale b*f*qdot p.1 v)*(qdot (imagUnit i*p).1 v*(j-b/2*f*g)) -
      b/2*qnormSq v*l*f^2 +
      qnormSq v*((j-b/2*f*g)^2-j^2) +
      qnormSq v*(b/2*f*g)^2 := by
  unfold componentD component vel
  ring

lemma one_form {b : ℝ} (hb : 0 ≤ b) (p : SU2) (v : Quat4)
    (f l : ℝ) (g j : Fin 3 → ℝ) (hl : l ≤ 6) :
    scale b * (qnormSq v*f^2) ≤
      scale b * factor b * (form v p*f^2) + qnormSq v * (∑ i, j i^2) +
      ∑ i, (componentD b p v f (g i) (j i) l i - b*(component b p v f (g i) i*g i)) := by
  have hv : 0 ≤ qnormSq v := by
    rw [← su2_parseval p]
    exact add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  let s i := j i - b/2*f*g i
  have hq := young p v (scale b*f*qdot p.1 v) s
  have hp : 0 ≤ ∑ i, qnormSq v*(b/2*f*g i)^2 :=
    Finset.sum_nonneg fun _ _ => mul_nonneg hv (sq_nonneg _)
  have hc : 0 ≤ qnormSq v*f^2*(1+3*b/2*(6-l)) :=
    mul_nonneg (by positivity) (add_nonneg zero_le_one
      (mul_nonneg (by positivity) (sub_nonneg.mpr hl)))
  simp_rw [component_eq]
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,acc_sum]
  simp only [← Finset.mul_sum] at hp
  dsimp only [s,scale] at hq
  unfold factor scale form
  linarith only [hq,hp,hc]

section
variable {L T : ℕ} [NeZero L] [NeZero T]
variable {P : Config4 L T → SU2} {V : Config4 L T → Quat4}
variable {F : Config4 L T → ℝ} {J : Fin 3 → Config4 L T → ℝ} {e : Link4 L T}

lemma force_d (hL : 2 ≤ L) (hT : 2 ≤ T) (e : Link4 L T) (i : Fin 3) (U : Config4 L T) :
    HasDerivAt (fun t => force e i (singleLinkMul e (rotPath i t) U))
      (linkPlaqSum4 U e) 0 := by
  have h (t) : singleLinkMul e (rotPath i t) U e = rotPath i t * U e := by
    simp [singleLinkMul]
  unfold force linkPlaqSum4
  simp_rw [h,stapleSum4_singleLinkMul hL hT]
  simpa only [neg_neg] using! (dot_vel (stapleSum4 U e) (U e) i).neg

lemma lap_bound (e : Link4 L T) (U : Config4 L T) : linkPlaqSum4 U e ≤ 6 := by
  have h := qdot_sq_le (U e).1 (stapleSum4 U e)
  rw [qnormSq_su2,one_mul] at h
  unfold linkPlaqSum4
  nlinarith only [h,qnormSq_stapleSum4_le U e]

lemma lap_cont (e : Link4 L T) : Continuous (fun U : Config4 L T => linkPlaqSum4 U e) := by
  simpa only [linkPlaqSum4,one_mul] using continuous_qdot_stapleSum4 e 1

omit [NeZero L] [NeZero T] in
lemma q_cont (hv : Continuous V) : Continuous (fun U => qnormSq (V U)) := by
  have hi (k : Fin 4) : Continuous (fun U => V U k) := (continuous_apply k).comp hv
  unfold qnormSq qdot
  exact (((hi 0).mul (hi 0)).add ((hi 1).mul (hi 1)) |>.add ((hi 2).mul (hi 2))).add
    ((hi 3).mul (hi 3))

lemma component_deriv (hL : 2 ≤ L) (hT : 2 ≤ T) (b : ℝ)
    (he : ∀ a U, P (singleLinkMul e a U) = a * P U)
    (ho : ∀ a U, V (singleLinkMul e a U) = V U)
    (hd : dlink e F J) (i : Fin 3) (U) :
    HasDerivAt (fun t =>
      let X := singleLinkMul e (rotPath i t) U
      component b (P X) (V X) (F X) (force e i X) i)
      (componentD b (P U) (V U) (F U) (force e i U) (J i U) (linkPlaqSum4 U e) i) 0 := by
  have hh := ((hd i U).pow 2).mul (((vel_deriv (V U) (P U) i).const_mul (scale b)).sub
    ((force_d hL hT e i U).const_mul (b/2*qnormSq (V U))))
  simp only [he,ho,component]
  simpa only [componentD,at_zero,one_mul,mul_one_link,Nat.cast_ofNat,Nat.reduceSub,
    pow_one,Pi.pow_apply,Pi.mul_apply,Pi.sub_apply] using! hh

lemma mean_le {A B : Config4 L T → ℝ} (b : ℝ) (ha : Continuous A) (hb : Continuous B)
    (h : ∀ U, A U ≤ B U) : wilsonExpect4 L T b A ≤ wilsonExpect4 L T b B := by
  unfold wilsonExpect4
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (wilsonPartition4_pos L T b).le)
  exact integral_mono (aint ha (wc b)) (aint hb (wc b))
    (fun U => mul_le_mul_of_nonneg_right (h U) (exp_pos _).le)

def grad (J : Fin 3 → Config4 L T → ℝ) (U : Config4 L T) := ∑ i, (J i U)^2

omit [NeZero L] [NeZero T] in
lemma grad_nc (J : Fin 3 → Config4 L T → ℝ) (U : Config4 L T) : 0 ≤ grad J U :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [NeZero L] [NeZero T] in
lemma grad_cont (hj : ∀ i, Continuous (J i)) : Continuous (grad J) :=
  continuous_finsetSum _ fun i _ => (hj i).pow 2

/-- A quadratic test in the rotated link with arbitrary spectator
coefficients. The derivative cost is weighted by the same spectator norm. -/
theorem sphere_form (hL : 2 ≤ L) (hT : 2 ≤ T) {b : ℝ} (hb : 0 ≤ b)
    (hp : Continuous P) (hv : Continuous V)
    (he : ∀ g U, P (singleLinkMul e g U) = g * P U)
    (ho : ∀ g U, V (singleLinkMul e g U) = V U)
    (hf : Continuous F) (hj : ∀ i, Continuous (J i)) (hd : dlink e F J) :
    scale b * wilsonExpect4 L T b (fun U => qnormSq (V U) * F U ^ 2) ≤
      scale b * factor b * wilsonExpect4 L T b (fun U => form (V U) (P U) * F U ^ 2) +
      wilsonExpect4 L T b (fun U => qnormSq (V U) * grad J U) := by
  let G (i : Fin 3) (U : Config4 L T) :=
    component b (P U) (V U) (F U) (force e i U) i
  let K (i : Fin 3) (U : Config4 L T) :=
    componentD b (P U) (V U) (F U) (force e i U) (J i U) (linkPlaqSum4 U e) i
  have hc (i) : Continuous (G i) := (hf.pow 2).mul
    ((continuous_const.mul (vel_cont hp hv i)).sub
      ((continuous_const.mul (q_cont hv)).mul (force_cont e i)))
  have hk (i) : Continuous (K i) :=
    (((continuous_const.mul hf).mul (hj i)).mul
      ((continuous_const.mul (vel_cont hp hv i)).sub
        ((continuous_const.mul (q_cont hv)).mul (force_cont e i)))).add
    ((hf.pow 2).mul ((continuous_const.mul (acc_cont hp hv i)).sub
      ((continuous_const.mul (q_cont hv)).mul (lap_cont e))))
  have h := wilson_dot (G:=G) (G':=K) hL hT b e hc hk
    (component_deriv hL hT b he ho hd)
  let A (U : Config4 L T) := scale b * (qnormSq (V U) * F U ^ 2)
  let B (U : Config4 L T) := scale b * factor b * (form (V U) (P U) * F U ^ 2)
  let H (U : Config4 L T) := qnormSq (V U) * grad J U
  let D (U : Config4 L T) := ∑ i, K i U
  let E (U : Config4 L T) := b * ∑ i, G i U * force e i U
  have ca : Continuous A := continuous_const.mul ((q_cont hv).mul (hf.pow 2))
  have cb : Continuous B := continuous_const.mul (((dot_cont hp hv).pow 2).mul (hf.pow 2))
  have ch : Continuous H := (q_cont hv).mul (grad_cont hj)
  have cd : Continuous D := continuous_finsetSum _ fun i _ => hk i
  have ce : Continuous E := continuous_const.mul
    (continuous_finsetSum _ fun i _ => (hc i).mul (force_cont e i))
  have hc' : Continuous (fun U => B U + H U) := cb.add ch
  have hh := mean_le b (A:=fun U => A U + E U) (B:=fun U => B U + H U + D U)
    (ca.add ce) (hc'.add cd) (fun U => by
      have hh := one_form hb (P U) (V U) (F U) (linkPlaqSum4 U e)
        (fun i => force e i U) (fun i => J i U) (lap_bound e U)
      rw [Finset.sum_sub_distrib,← Finset.mul_sum] at hh
      change A U ≤ B U + H U + (D U - E U) at hh
      linarith only [hh])
  rw [mean_add b ca ce,mean_add b hc' cd,mean_add b cb ch] at hh
  unfold A B E D H at hh
  rw [mean_scale,mean_scale,mean_scale,h] at hh
  exact le_of_add_le_add_right hh

theorem three_forms (hL : 2 ≤ L) (hT : 2 ≤ T) {b : ℝ} (hb : 0 ≤ b)
    (hp : Continuous P) (V : Fin 3 → Config4 L T → Quat4)
    (hv : ∀ i, Continuous (V i))
    (he : ∀ g U, P (singleLinkMul e g U) = g * P U)
    (ho : ∀ i g U, V i (singleLinkMul e g U) = V i U)
    (hf : Continuous F) (hj : ∀ i, Continuous (J i)) (hd : dlink e F J) :
    scale b * wilsonExpect4 L T b (fun U => (∑ i, qnormSq (V i U)) * F U ^ 2) ≤
      scale b * factor b * wilsonExpect4 L T b (fun U =>
        (∑ i, form (V i U) (P U)) * F U ^ 2) +
      wilsonExpect4 L T b (fun U => (∑ i, qnormSq (V i U)) * grad J U) := by
  have ha (i : Fin 3) : Continuous (fun U => qnormSq (V i U) * F U ^ 2) :=
    (q_cont (hv i)).mul (hf.pow 2)
  have hc (i : Fin 3) : Continuous (fun U => form (V i U) (P U) * F U ^ 2) :=
    ((dot_cont hp (hv i)).pow 2).mul (hf.pow 2)
  have hg (i : Fin 3) : Continuous (fun U => qnormSq (V i U) * grad J U) :=
    (q_cont (hv i)).mul (grad_cont hj)
  simp_rw [Finset.sum_mul]
  rw [wilson_sum b ha,wilson_sum b hc,wilson_sum b hg,Finset.mul_sum,
    Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => sphere_form hL hT hb hp (hv i) he (ho i) hf hj hd

def axis (i : Fin 3) : Quat4 :=
  ![(![0,1,0,0] : Quat4), (![0,0,1,0] : Quat4), (![0,0,0,1] : Quat4)] i

lemma sum_axis : ∑ i, qnormSq (axis i) = 3 := by
  simp [Fin.sum_univ_three,axis,qnormSq,qdot]
  norm_num

lemma axis_measure (p : SU2) : ∑ i, form (axis i) p = d p := by
  simp [Fin.sum_univ_three,axis,form,qdot,d,normTrace]
  linarith only [p.2]

theorem single_price (hL : 2 ≤ L) (hT : 2 ≤ T) {b : ℝ} (hb : 0 ≤ b)
    (hp : Continuous P) (he : ∀ g U, P (singleLinkMul e g U) = g * P U)
    (hf : Continuous F) (hj : ∀ i, Continuous (J i)) (hd : dlink e F J) :
    3 * scale b * wilsonExpect4 L T b (fun U => F U ^ 2) ≤
      scale b * factor b * wilsonExpect4 L T b (fun U => d (P U) * F U ^ 2) +
        3 * wilsonExpect4 L T b (grad J) := by
  have h := three_forms hL hT hb hp (fun i _ => axis i) (fun _ => continuous_const)
    he (fun _ _ _ => rfl) hf hj hd
  simp_rw [sum_axis,axis_measure,mean_scale] at h
  linarith only [h]

def crossBasis (q : SU2) (i : Fin 3) : Quat4 := ![v1 q,v2 q,v3 q] i

lemma sum_cross (q : SU2) : ∑ i, qnormSq (crossBasis q i) = 2*d q := by
  simpa [crossBasis,Fin.sum_univ_three] using cross_trace q

lemma cross_measure (p q : SU2) : ∑ i, form (crossBasis q i) p = (1/2)*C p q := by
  simp [crossBasis,Fin.sum_univ_three,comm_eq]

omit [NeZero L] [NeZero T] in
lemma crossBasis_cont {Q : Config4 L T → SU2} (hq : Continuous Q) (i : Fin 3) :
    Continuous (fun U => crossBasis (Q U) i) := by
  have h := cross_cont hq
  fin_cases i
  · exact h.1
  · exact h.2.1
  · exact h.2.2

theorem paired_price (hL : 2 ≤ L) (hT : 2 ≤ T) {b : ℝ} (hb : 0 ≤ b)
    {Q : Config4 L T → SU2} (hp : Continuous P) (hq : Continuous Q)
    (he : ∀ g U, P (singleLinkMul e g U) = g * P U)
    (ho : ∀ g U, Q (singleLinkMul e g U) = Q U)
    (hf : Continuous F) (hj : ∀ i, Continuous (J i)) (hd : dlink e F J) :
    4 * scale b * wilsonExpect4 L T b (fun U => d (Q U) * F U ^ 2) ≤
      scale b * factor b * wilsonExpect4 L T b (fun U => C (P U) (Q U) * F U ^ 2) +
        4 * wilsonExpect4 L T b (grad J) := by
  have h := three_forms hL hT hb hp (fun i U => crossBasis (Q U) i) (crossBasis_cont hq)
    he (fun i g U => by rw [ho]) hf hj hd
  simp_rw [sum_cross,cross_measure,mul_assoc,mean_scale] at h
  have hc : Continuous (fun U => d (Q U) * grad J U) := (cont_d.comp hq).mul (grad_cont hj)
  have ht := mean_le b hc (grad_cont hj) (fun U => mul_le_of_le_one_left (grad_nc J U)
    (show d (Q U) ≤ 1 from sub_le_self _ (sq_nonneg _)))
  linarith only [h,ht]

/-- The order b⁻² bound has two additive costs, one for each link. -/
theorem weighted_price (hL : 2 ≤ L) (hT : 2 ≤ T) {b : ℝ} (hb : 0 ≤ b)
    {Q : Config4 L T → SU2} (hp : Continuous P) (hq : Continuous Q)
    {f : Link4 L T} (he : ∀ g U, P (singleLinkMul e g U) = g * P U)
    (ho : ∀ g U, Q (singleLinkMul e g U) = Q U)
    (hq' : ∀ g U, Q (singleLinkMul f g U) = g * Q U)
    {K : Fin 3 → Config4 L T → ℝ} (hf : Continuous F)
    (hj : ∀ i, Continuous (J i)) (hk : ∀ i, Continuous (K i))
    (hd : dlink e F J) (hd' : dlink f F K) :
    12 * scale b * wilsonExpect4 L T b (fun U => F U ^ 2) ≤
      scale b * factor b ^ 2 * wilsonExpect4 L T b (fun U => C (P U) (Q U) * F U ^ 2) +
      4 * factor b * wilsonExpect4 L T b (grad J) + 12 * wilsonExpect4 L T b (grad K) := by
  have ha := single_price hL hT hb hq hq' hf hk hd'
  have hc := paired_price hL hT hb hp hq he ho hf hj hd
  linarith only [ha,mul_le_mul_of_nonneg_left hc (factor_pos hb).le]

lemma mean_gradient (b : ℝ) {K : Fin 3 → Config4 L T → ℝ}
    (hj : ∀ i, Continuous (J i)) (hk : ∀ i, Continuous (K i)) :
    wilsonExpect4 L T b (gradientSq J K) =
      wilsonExpect4 L T b (grad J) + wilsonExpect4 L T b (grad K) := by
  unfold gradientSq
  simp_rw [Finset.sum_add_distrib]
  exact mean_add b (grad_cont hj) (grad_cont hk)

lemma absorb {b m c u v : ℝ} (hb : 0 ≤ b) (hm : 0 ≤ m)
    (hv : 0 ≤ v) (hg : u+v ≤ m/8)
    (h : 12*scale b*m ≤ scale b*factor b^2*c + 4*factor b*u + 12*v) :
    6 / factor b^2 * m ≤ c := by
  have hf := factor_pos hb
  have hs := scale_pos hb
  rw [div_mul_eq_mul_div,div_le_iff₀ (sq_pos_of_pos hf)]
  apply le_of_mul_le_mul_left _ hs
  have he : 4*factor b*u + 12*v ≤ 6*scale b*m := by
    calc 4*factor b*u + 12*v ≤ 4*factor b*(u+v) := by
           unfold factor
           nlinarith only [hv,mul_nonneg hs.le hv]
      _ ≤ 4*factor b*(m/8) := mul_le_mul_of_nonneg_left hg (by positivity)
      _ ≤ 6*scale b*m := by
           unfold factor scale
           linarith only [mul_nonneg hb hm]
  linarith only [h,he]

/-- A complex variation on two private links of physical spatial plaquettes.
The derivative budget uses those links alone. -/
theorem spatial_weighted (hL : 2 ≤ L) (hT : 2 ≤ T) {b : ℝ} (hb : 0 ≤ b)
    (x : Site4 L T) {G : Config4 L T → ℝ}
    {J' K K' : Fin 3 → Config4 L T → ℝ}
    (hf : Continuous F) (hg : Continuous G)
    (hj : ∀ i, Continuous (J i)) (hj' : ∀ i, Continuous (J' i))
    (hk : ∀ i, Continuous (K i)) (hk' : ∀ i, Continuous (K' i))
    (df : dlink (x,0) F J) (dg : dlink (x,0) G J')
    (df' : dlink (x,2) F K) (dg' : dlink (x,2) G K')
    (hcost : wilsonExpect4 L T b (gradientSq J J') + wilsonExpect4 L T b (gradientSq K K') ≤
      wilsonExpect4 L T b (amplitude F G) / 8) :
    6 / (12+36*b)^2 * wilsonExpect4 L T b (amplitude F G) ≤
      wilsonExpect4 L T b (fun U =>
        C (plaquetteHol4 U x 0 1) (plaquetteHol4 U x 2 1) * amplitude F G U) := by
  let P (U : Config4 L T) := plaquetteHol4 U x 0 1
  let Q (U : Config4 L T) := plaquetteHol4 U x 2 1
  have hp : Continuous P := continuous_plaquetteHol4 x 0 1
  have hq : Continuous Q := continuous_plaquetteHol4 x 2 1
  have he : ∀ g U, P (singleLinkMul (x,0) g U) = g * P U := moves_own hL hT x (by decide)
  have ho : ∀ g U, Q (singleLinkMul (x,0) g U) = Q U := moves_other x (by decide) (by decide)
  have hq' : ∀ g U, Q (singleLinkMul (x,2) g U) = g * Q U := moves_own hL hT x (by decide)
  have hr := weighted_price hL hT hb hp hq he ho hq' hf hj hk df df'
  have hi := weighted_price hL hT hb hp hq he ho hq' hg hj' hk' dg dg'
  rw [show 12+36*b = factor b by unfold factor scale; ring]
  apply absorb (u:=wilsonExpect4 L T b (gradientSq J J')) hb
    (mean_pos b (W:=amplitude F G) (fun U => add_nonneg (sq_nonneg _) (sq_nonneg _)))
    (mean_pos b (W:=gradientSq K K') (fun _ => Finset.sum_nonneg fun _ _ =>
      add_nonneg (sq_nonneg _) (sq_nonneg _))) hcost
  have hC := C_cont hp hq
  have hm : wilsonExpect4 L T b (amplitude F G) =
      wilsonExpect4 L T b (fun U => F U ^ 2) + wilsonExpect4 L T b (fun U => G U ^ 2) :=
    mean_add b (hf.pow 2) (hg.pow 2)
  have hc : wilsonExpect4 L T b (fun U => C (P U) (Q U) * amplitude F G U) =
      wilsonExpect4 L T b (fun U => C (P U) (Q U) * F U ^ 2) +
        wilsonExpect4 L T b (fun U => C (P U) (Q U) * G U ^ 2) := by
    unfold amplitude
    simp_rw [mul_add]
    exact mean_add b (hC.mul (hf.pow 2)) (hC.mul (hg.pow 2))
  rw [hm,mean_gradient b hj hj',mean_gradient b hk hk']
  dsimp only [P,Q] at hr hi hc
  rw [hc]
  linarith only [hr,hi]

end

/-! ## A product lower bound without a derivative threshold -/

section
open Finset

lemma norm_nonneg (p : SU2) (v : Quat4) :
    (∑ i, qdot (imagUnit i*p).1 v ^ 2) ≤ qnormSq v :=
  (le_add_of_nonneg_left (sq_nonneg _)).trans (su2_parseval p v).le

lemma bound_first (p q : SU2) :
    ∑ i, first p q i ^ 2 ≤ 16*d q*C p q := by
  let a (j) := qdot p.1 (crossBasis q j)
  let v (j i) := qdot (imagUnit i*p).1 (crossBasis q j)
  have he (i) : first p q i = 4*∑ j, a j*v j i := by
    simp [first,vel,a,v,crossBasis,Fin.sum_univ_three]
    ring
  have hh : ∑ j, (∑ i, v j i ^ 2) ≤ 2*d q := by
    rw [← sum_cross]
    exact sum_le_sum fun _ _ => norm_nonneg _ _
  have hx : ∑ j, a j ^ 2 = 1/2*C p q := cross_measure p q
  calc
    _ ≤ ∑ i, 16*((∑ j, a j ^ 2)*∑ j, v j i ^ 2) := by
      apply sum_le_sum
      intro i _
      rw [he,mul_pow,show (4:ℝ)^2=16 by norm_num]
      exact mul_le_mul_of_nonneg_left
        (sum_mul_sq_le_sq_mul_sq univ a (fun j => v j i)) (by norm_num)
    _ = 16*((∑ j, a j ^ 2)*∑ j, ∑ i, v j i ^ 2) := by
      rw [← Finset.mul_sum,← Finset.mul_sum,Finset.sum_comm (f:=fun i j => v j i ^ 2)]
    _ ≤ _ := by
      rw [hx]
      linarith only [mul_le_mul_of_nonneg_left hh (C_nonneg p q)]

def dVel (p : SU2) (i : Fin 3) := -vel v0 p i
def dAcc (p : SU2) (i : Fin 3) := -acc v0 p i

lemma deriv_d (p : SU2) (i : Fin 3) :
    HasDerivAt (fun t => d (rotPath i t * p)) (dVel p i) 0 := by
  simp_rw [d_eq]
  exact (form_deriv v0 p i).const_sub 1

lemma deriv_dVel (p : SU2) (i : Fin 3) :
    HasDerivAt (fun t => dVel (rotPath i t * p) i) (dAcc p i) 0 :=
  (vel_deriv v0 p i).neg

lemma dVel_sq (p : SU2) : ∑ i, dVel p i ^ 2 = 4*(1-d p)*d p := by
  have h := su2_parseval p v0
  rw [show qnormSq v0 = 1 by norm_num [v0,qnormSq,qdot]] at h
  simp only [dVel,neg_sq,vel,mul_pow,← Finset.mul_sum]
  rw [d_eq,form,show (∑ i, qdot (imagUnit i * p).1 v0 ^ 2) =
    1 - qdot p.1 v0 ^ 2 by linarith only [h]]
  ring

lemma dAcc_sum (p : SU2) : ∑ i, dAcc p i = 6-8*d p := by
  simp only [dAcc,sum_neg_distrib,acc_sum,d_eq]
  rw [show qnormSq v0 = 1 by norm_num [v0,qnormSq,qdot]]
  ring

def radial (p : SU2) (δ : ℝ) (i : Fin 3) := dVel p i / (4*(d p+δ))

def radialD (p : SU2) (δ : ℝ) (i : Fin 3) :=
  (dAcc p i*(4*(d p+δ))-dVel p i*(4*dVel p i))/(4*(d p+δ))^2

lemma radial_deriv (p : SU2) {δ : ℝ} (hδ : 0 < δ) (i : Fin 3) :
    HasDerivAt (fun t => radial (rotPath i t * p) δ i) (radialD p δ i) 0 := by
  have h := d_nonneg p
  have hm := (deriv_dVel p i).div (((deriv_d p i).add_const δ).const_mul 4)
    (by simp only [at_zero,one_mul]; positivity)
  simpa only [radialD,radial,at_zero,one_mul] using! hm

def variation (A B : Fin 3 → ℝ) : ℝ := ∑ i, (B i - A i ^ 2)

lemma hardy (p : SU2) {δ : ℝ} (hδ : 0 < δ) :
    1/(4*(d p+δ))-1 ≤ variation (radial p δ) (radialD p δ) := by
  have hp := d_nonneg p
  have hh (i : Fin 3) : radialD p δ i - radial p δ i ^ 2 =
      (dAcc p i * (4*(d p+δ)) - 5*dVel p i ^ 2)/(4*(d p+δ))^2 := by
    rw [radialD,radial,div_pow,← sub_div]
    ring
  unfold variation
  simp_rw [hh]
  rw [← sum_div,sum_sub_distrib,← sum_mul,← Finset.mul_sum,dVel_sq,dAcc_sum]
  field_simp
  nlinarith only [hδ, mul_nonneg hp hδ.le,sq_nonneg (d p),sq_nonneg δ]
end

def angular (p q : SU2) (r δ : ℝ) (i : Fin 3) := r/(2*(d q+δ))*first p q i
def angularD (p q : SU2) (r δ : ℝ) (i : Fin 3) := r/(2*(d q+δ))*second p q i

lemma angle_bound (p q : SU2) {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) :
    4*r*d q/(d q+δ) - 4*r*(1+r)/δ*C p q ≤
      variation (angular p q r δ) (angularD p q r δ) := by
  have hd := d_nonneg q
  have hc := C_nonneg p q
  have hs : 0 < d q+δ := by positivity
  unfold variation angularD angular
  simp only [Finset.sum_sub_distrib,mul_pow,← Finset.mul_sum,laplace]
  apply le_trans _ (sub_le_sub_left (mul_le_mul_of_nonneg_left (bound_first p q)
    (sq_nonneg (r/(2*(d q+δ))))) _)
  have he : δ*(d q+δ + r*d q) ≤ (1+r)*(d q+δ)^2 := by
    linarith only [sq_nonneg (d q),mul_nonneg hd hδ.le,
      mul_nonneg hr.le (sq_nonneg (d q)),mul_nonneg hr.le (mul_nonneg hd hδ.le),
      mul_nonneg hr.le (sq_nonneg δ)]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left he hc]

lemma combined_bound (p q : SU2) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    let δ := 1/(8*s)
    4*r - 32*r*(1+r)*s*C p q - 2*r/s ≤
      variation (angular p q r δ) (angularD p q r δ) +
        2*r/s * variation (radial q δ) (radialD q δ) := by
  intro δ
  have hh : 0 < δ := by unfold δ; positivity
  apply le_trans _ (add_le_add (angle_bound p q hr hh)
    (mul_le_mul_of_nonneg_left (hardy q hh) (by positivity : 0 ≤ 2*r/s)))
  have hd := d_nonneg q
  have he : δ*(8*s) = 1 := one_div_mul_cancel (by positivity)
  have he' : 4*r*(1+r)/δ = 32*r*(1+r)*s := by
    unfold δ
    rw [div_div_eq_mul_div,div_one]
    ring
  rw [he']
  apply le_of_eq
  field_simp
  linarith only [he]

section
variable {L T : ℕ} [NeZero L] [NeZero T]
variable {P Q : Config4 L T → SU2}
variable {F : Config4 L T → ℝ} {J : Fin 3 → Config4 L T → ℝ} {e : Link4 L T}

/-- A test field along one link, derivative of component i only in direction i. -/
structure LinkTest (e : Link4 L T) where
  val : Config4 L T → Fin 3 → ℝ
  der : Config4 L T → Fin 3 → ℝ
  cv : ∀ i, Continuous (fun U => val U i)
  cd : ∀ i, Continuous (fun U => der U i)
  diff : ∀ i U, HasDerivAt (fun t => val (singleLinkMul e (rotPath i t) U) i) (der U i) 0

def LinkTest.rad {δ : ℝ} (hδ : 0 < δ) (hq : Continuous Q)
    (he : ∀ g U, Q (singleLinkMul e g U) = g * Q U) : LinkTest e where
  val U := radial (Q U) δ
  der U := radialD (Q U) δ
  cv i := by
    have hc : Continuous (fun U => 4*(d (Q U)+δ)) :=
      continuous_const.mul ((cont_d.comp hq).add continuous_const)
    apply ((vel_cont hq (V:=fun _ => v0) continuous_const i).neg).div hc
    intro U
    have h := d_nonneg (Q U)
    exact ne_of_gt (by positivity)
  cd i := by
    have hc : Continuous (fun U => 4*(d (Q U)+δ)) :=
      continuous_const.mul ((cont_d.comp hq).add continuous_const)
    have hv : Continuous (fun U => dVel (Q U) i) :=
      (vel_cont hq (V:=fun _ => v0) continuous_const i).neg
    have ha : Continuous (fun U => dAcc (Q U) i) :=
      (acc_cont hq (V:=fun _ => v0) continuous_const i).neg
    apply ((ha.mul hc).sub (hv.mul (continuous_const.mul hv))).div (hc.pow 2)
    intro U
    have h := d_nonneg (Q U)
    exact pow_ne_zero 2 (show 4*(d (Q U)+δ) ≠ 0 from ne_of_gt (by positivity))
  diff i U := by simp_rw [he]; exact radial_deriv (Q U) hδ i

def LinkTest.ang {δ : ℝ} (r : ℝ) (hδ : 0 < δ) (hp : Continuous P) (hq : Continuous Q)
    (he : ∀ g U, P (singleLinkMul e g U) = g * P U)
    (ho : ∀ g U, Q (singleLinkMul e g U) = Q U) : LinkTest e where
  val U := angular (P U) (Q U) r δ
  der U := angularD (P U) (Q U) r δ
  cv i := by
    have hc : Continuous (fun U => 2*(d (Q U)+δ)) :=
      continuous_const.mul ((cont_d.comp hq).add continuous_const)
    apply Continuous.mul _ (first_cont hp hq i)
    apply continuous_const.div hc
    intro U
    have h := d_nonneg (Q U)
    exact ne_of_gt (by positivity)
  cd i := by
    have hc : Continuous (fun U => 2*(d (Q U)+δ)) :=
      continuous_const.mul ((cont_d.comp hq).add continuous_const)
    apply Continuous.mul _ (second_cont hp hq i)
    apply continuous_const.div hc
    intro U
    have h := d_nonneg (Q U)
    exact ne_of_gt (by positivity)
  diff i U := by
    simp_rw [he,ho]
    exact (first_deriv (P U) (Q U) i).const_mul _

end

section
variable {L T : ℕ} [NeZero L] [NeZero T]
variable {P Q : Config4 L T → SU2}
variable {F : Config4 L T → ℝ} {J : Fin 3 → Config4 L T → ℝ} {e : Link4 L T}

def LinkTest.valSq (A : LinkTest e) (F : Config4 L T → ℝ) (U : Config4 L T) :=
  variation (A.val U) (A.der U) * F U ^ 2

omit [NeZero L] [NeZero T] in
lemma LinkTest.valSq_cont (A : LinkTest e) (hf : Continuous F) :
    Continuous (A.valSq F) :=
  (continuous_finsetSum _ fun i _ => (A.cd i).sub ((A.cv i).pow 2)).mul (hf.pow 2)

def trial (b : ℝ) (A : LinkTest e) (F : Config4 L T → ℝ) (i : Fin 3) (U : Config4 L T) :=
  F U ^ 2 * (A.val U i - b/2 * force e i U)

def trialD (b : ℝ) (A : LinkTest e) (F : Config4 L T → ℝ) (J : Fin 3 → Config4 L T → ℝ)
    (i : Fin 3) (U : Config4 L T) :=
  2*F U*J i U*(A.val U i - b/2 * force e i U) +
    F U ^ 2 * (A.der U i - b/2*linkPlaqSum4 U e)

lemma trial_deriv (hL : 2 ≤ L) (hT : 2 ≤ T) (b : ℝ) (A : LinkTest e)
    (hd : dlink e F J) (i : Fin 3) (U : Config4 L T) :
    HasDerivAt (fun t => trial b A F i (singleLinkMul e (rotPath i t) U))
      (trialD b A F J i U) 0 := by
  have hh := ((hd i U).pow 2).mul ((A.diff i U).sub ((force_d hL hT e i U).const_mul (b/2)))
  simpa only [trial,trialD,at_zero,mul_one_link,Nat.cast_ofNat,Nat.reduceSub,
    pow_one,Pi.pow_apply,Pi.mul_apply,Pi.sub_apply] using! hh

lemma component_lower {b : ℝ} (hb : 0 ≤ b) (A : LinkTest e)
    (F : Config4 L T → ℝ) (J : Fin 3 → Config4 L T → ℝ) (U) (i) :
    (A.der U i - A.val U i ^ 2)*F U^2 ≤
        (J i U ^ 2 + 3*b*F U^2) +
        (trialD b A F J i U - b*(trial b A F i U * force e i U)) := by
  unfold trialD trial
  linarith only [sq_nonneg (J i U + F U * (A.val U i-b/2*force e i U)),
    sq_nonneg (b/2 * F U * force e i U),
    mul_nonneg (mul_nonneg hb (sq_nonneg (F U))) (sub_nonneg.mpr (lap_bound e U))]

theorem square_bound (hL : 2 ≤ L) (hT : 2 ≤ T) {b : ℝ} (hb : 0 ≤ b) (A : LinkTest e)
    (hf : Continuous F) (hj : ∀ i, Continuous (J i)) (hd : dlink e F J) :
    wilsonExpect4 L T b (A.valSq F) ≤
      wilsonExpect4 L T b (grad J) + 9*b * wilsonExpect4 L T b (fun U => F U^2) := by
  have ht (i) : Continuous (trial b A F i) :=
    (hf.pow 2).mul ((A.cv i).sub (continuous_const.mul (force_cont e i)))
  have ht' (i) : Continuous (trialD b A F J i) :=
    (((continuous_const.mul hf).mul (hj i)).mul
      ((A.cv i).sub (continuous_const.mul (force_cont e i)))).add
      ((hf.pow 2).mul ((A.cd i).sub (continuous_const.mul (lap_cont e))))
  have h := wilson_dot hL hT b e ht ht' (trial_deriv hL hT b A hd)
  let Y (U : Config4 L T) := ∑ i, trialD b A F J i U
  let Z (U : Config4 L T) := b * ∑ i, trial b A F i U * force e i U
  let W (U : Config4 L T) := 9*b*F U^2
  have cy : Continuous Y := continuous_finsetSum _ fun i _ => ht' i
  have cz : Continuous Z := continuous_const.mul (continuous_finsetSum _ fun i _ =>
    (ht i).mul (force_cont e i))
  have cw : Continuous W := continuous_const.mul (hf.pow 2)
  have cg : Continuous (fun U => grad J U + W U) := (grad_cont hj).add cw
  have hh := mean_le b (A:=fun U => A.valSq F U + Z U) (B:=fun U => grad J U + W U + Y U)
    ((A.valSq_cont hf).add cz) (cg.add cy) (fun U => by
      have hh := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => component_lower hb A F J U i)
      rw [← Finset.sum_mul,Finset.sum_add_distrib,Finset.sum_add_distrib,
        Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const] at hh
      simp only [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hh
      unfold LinkTest.valSq variation Z grad Y W
      simp only [Finset.sum_sub_distrib,← Finset.mul_sum] at hh ⊢
      linarith only [hh])
  rw [mean_add b (A.valSq_cont hf) cz,mean_add b cg cy,mean_add b (grad_cont hj) cw] at hh
  unfold W Y Z at hh
  rw [mean_scale,mean_scale,h] at hh
  exact le_of_add_le_add_right hh

end

section
variable {L T : ℕ} [NeZero L] [NeZero T]
variable {P Q : Config4 L T → SU2}
variable {F : Config4 L T → ℝ} {J : Fin 3 → Config4 L T → ℝ} {e : Link4 L T}

def squareMean (b : ℝ) (F : Config4 L T → ℝ) :=
  wilsonExpect4 L T b (fun U => F U^2)
def slopeMean (b : ℝ) (J : Fin 3 → Config4 L T → ℝ) :=
  wilsonExpect4 L T b (grad J)
def priceMean (b : ℝ) (P Q : Config4 L T → SU2) (F : Config4 L T → ℝ) :=
  wilsonExpect4 L T b (fun U => C (P U) (Q U)*F U^2)

theorem linear_price (hL : 2 ≤ L) (hT : 2 ≤ T) {b r s : ℝ}
    (hb : 0 ≤ b) (hr : 0 < r) (hs : 0 < s) (hp : Continuous P) (hq : Continuous Q)
    {f : Link4 L T} (he : ∀ g U, P (singleLinkMul e g U) = g * P U)
    (ho : ∀ g U, Q (singleLinkMul e g U) = Q U)
    (hq' : ∀ g U, Q (singleLinkMul f g U) = g * Q U)
    {K : Fin 3 → Config4 L T → ℝ} (hf : Continuous F)
    (hj : ∀ i, Continuous (J i)) (hk : ∀ i, Continuous (K i))
    (hd : dlink e F J) (hd' : dlink f F K) :
    4*r*squareMean b F ≤
      slopeMean b J + 9*b*squareMean b F +
      2*r/s * (slopeMean b K + scale b*squareMean b F) +
      32*r*(1+r)*s*priceMean b P Q F := by
  let δ := 1/(8*s)
  have hδ : 0 < δ := by unfold δ; positivity
  let X := LinkTest.ang r hδ hp hq he ho
  let Y := LinkTest.rad hδ hq hq'
  have hu := square_bound hL hT hb X hf hj hd
  have hv := square_bound hL hT hb Y hf hk hd'
  let A (U : Config4 L T) := (4*r-2*r/s)*F U^2
  let B (U : Config4 L T) := 2*r/s*Y.valSq F U
  let H (U : Config4 L T) := 32*r*(1+r)*s*(C (P U) (Q U)*F U^2)
  have ca : Continuous A := continuous_const.mul (hf.pow 2)
  have cb : Continuous B := continuous_const.mul (Y.valSq_cont hf)
  have ch : Continuous H := continuous_const.mul ((C_cont hp hq).mul (hf.pow 2))
  have cx := X.valSq_cont hf
  have h := mean_le b ca (B:=fun U => X.valSq F U + B U + H U)
    ((cx.add cb).add ch) (fun U => by
      have hh := combined_bound (P U) (Q U) hr hs
      change 4*r - 32*r*(1+r)*s*C (P U) (Q U) - 2*r/s ≤
        variation (X.val U) (X.der U) + 2*r/s * variation (Y.val U) (Y.der U) at hh
      unfold A B H LinkTest.valSq
      linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg (F U))])
  rw [mean_add b (show Continuous (fun U => X.valSq F U+B U) from cx.add cb) ch,
    mean_add b cx cb] at h
  unfold A B H at h
  rw [mean_scale,mean_scale,mean_scale] at h
  unfold squareMean slopeMean priceMean scale
  linarith only [h,hu,mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 2*r/s)]

/-- Optimize both coefficients after integrating. -/
lemma balance {b m g h c : ℝ} (hb : 0 ≤ b) (hm : 0 < m)
    (hg : 0 ≤ g) (hh : 0 ≤ h)
    (hv : ∀ r s : ℝ, 0 < r → 0 < s →
        4*r*m ≤ g + 9*b*m + 2*r/s*(h + scale b*m) + 32*r*(1+r)*s*c) :
    m^3 ≤ 32 * (scale b*m + g) * (scale b*m + h) * c := by
  let r := scale b + g/m
  let s := scale b + h/m
  have ha := scale_pos hb
  have hr : 0 < r := add_pos_of_pos_of_nonneg ha (div_nonneg hg hm.le)
  have hs : 0 < s := add_pos_of_pos_of_nonneg ha (div_nonneg hh hm.le)
  have hr' : r*m = scale b*m + g := by unfold r; rw [add_mul,div_mul_cancel₀ _ hm.ne']
  have hs' : s*m = scale b*m + h := by unfold s; rw [add_mul,div_mul_cancel₀ _ hm.ne']
  have h1 := hv r s hr hs
  rw [add_comm h (scale b*m),← hs',← mul_assoc (2*r/s) s m,div_mul_cancel₀ _ hs.ne'] at h1
  have hm' : m ≤ 32*r*s*c := by
    apply le_of_mul_le_mul_left _ (show 0 < 1+r by positivity)
    have h2 : r*m = (1+9*b)*m + g := hr'
    linarith only [h2,h1]
  rw [← hr',← hs']
  linarith only [mul_le_mul_of_nonneg_right hm' (sq_nonneg m)]

/-- The non-Abelian price times the two local derivative budgets has
a uniform lower bound, even for an arbitrary finite vector of amplitudes. -/
theorem tensor_price {ι : Type*} [Fintype ι]
    (hL : 2 ≤ L) (hT : 2 ≤ T) {b : ℝ} (hb : 0 ≤ b)
    {P Q : ι → Config4 L T → SU2} {e f : ι → Link4 L T}
    (hp : ∀ i, Continuous (P i)) (hq : ∀ i, Continuous (Q i))
    (he : ∀ i g U, P i (singleLinkMul (e i) g U) = g * P i U)
    (ho : ∀ i g U, Q i (singleLinkMul (e i) g U) = Q i U)
    (hq' : ∀ i g U, Q i (singleLinkMul (f i) g U) = g * Q i U)
    (F : ι → Config4 L T → ℝ) (J K : ι → Fin 3 → Config4 L T → ℝ)
    (hf : ∀ i, Continuous (F i))
    (hj : ∀ i j, Continuous (J i j)) (hk : ∀ i j, Continuous (K i j))
    (hd : ∀ i, dlink (e i) (F i) (J i)) (hd' : ∀ i, dlink (f i) (F i) (K i))
    (hm : 0 < ∑ i, squareMean b (F i)) :
    let m := ∑ i, squareMean b (F i)
    m^3 ≤ 32 * (scale b*m + ∑ i, slopeMean b (J i)) *
      (scale b*m + ∑ i, slopeMean b (K i)) * ∑ i, priceMean b (P i) (Q i) (F i) := by
  intro m
  apply balance hb hm (Finset.sum_nonneg fun i _ => mean_pos b (grad_nc (J i)))
    (Finset.sum_nonneg fun i _ => mean_pos b (grad_nc (K i)))
  intro r s hr hs
  have h := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    linear_price hL hT hb hr hs (hp i) (hq i) (he i) (ho i) (hq' i)
      (hf i) (hj i) (hk i) (hd i) (hd' i)
  simpa only [Finset.sum_add_distrib,← Finset.mul_sum,slopeMean] using h

end

section
variable {L T : ℕ} [NeZero L] [NeZero T]
variable {P Q : Config4 L T → SU2}
variable {F : Config4 L T → ℝ} {J : Fin 3 → Config4 L T → ℝ} {e : Link4 L T}

/-- Each component may use a different physical base and orientation.
The two faces may share an edge. No bound on total support is needed. -/
theorem wilson_tensor {ι : Type*} [Fintype ι]
    (hL : 2 ≤ L) (hT : 2 ≤ T) {b : ℝ} (hb : 0 ≤ b)
    (x : ι → Site4 L T) (μ ν ρ σ : ι → Fin 4)
    (hp : ∀ i, μ i ≠ ν i) (hq : ∀ i, ρ i ≠ σ i)
    (hpq : ∀ i, μ i ≠ ρ i) (hpr : ∀ i, μ i ≠ σ i)
    (F : ι → Config4 L T → ℝ) (J K : ι → Fin 3 → Config4 L T → ℝ)
    (hf : ∀ i, Continuous (F i))
    (hj : ∀ i j, Continuous (J i j)) (hk : ∀ i j, Continuous (K i j))
    (hd : ∀ i, dlink (x i,μ i) (F i) (J i)) (hd' : ∀ i, dlink (x i,ρ i) (F i) (K i))
    (hm : 0 < ∑ i, squareMean b (F i)) :
    let m := ∑ i, squareMean b (F i)
    m^3 ≤ 32 * (scale b*m + ∑ i, slopeMean b (J i)) *
      (scale b*m + ∑ i, slopeMean b (K i)) *
        ∑ i, priceMean b (fun U => plaquetteHol4 U (x i) (μ i) (ν i))
                        (fun U => plaquetteHol4 U (x i) (ρ i) (σ i)) (F i) :=
  tensor_price hL hT hb
    (fun i => continuous_plaquetteHol4 (x i) (μ i) (ν i))
    (fun i => continuous_plaquetteHol4 (x i) (ρ i) (σ i))
    (e:=fun i => (x i,μ i)) (f:=fun i => (x i,ρ i))
    (fun i => moves_own hL hT (x i) (hp i))
    (fun i => moves_other (x i) (hpq i) (hpr i))
    (fun i => moves_own hL hT (x i) (hq i)) F J K hf hj hk hd hd' hm

end

/-- The measured commutator cannot be arbitrarily small at bounded
directional derivative cost. The derivative cost can include both
private directions in a larger sum. -/
theorem inverse_bend {b m g h c B : ℝ}
    (hb : 0 ≤ b) (hm : 0 < m) (hg : 0 ≤ g) (hh : 0 ≤ h)
    (hB : g+h ≤ B)
    (ht : m^3 ≤ 32 * (scale b*m + g) * (scale b*m + h) * c) :
    0 < c ∧ 1 / √(c/m) ≤ √8 * (2 * scale b + B / m) := by
  have ha := scale_pos hb
  have hc : 0 < c := pos_of_mul_pos_right ((pow_pos hm 3).trans_le ht) (by positivity)
  have hy : 0 ≤ 2*scale b*m+g+h := by positivity
  have hx : 0 ≤ B := (add_nonneg hg hh).trans hB
  have hz : m^3 ≤ 8 * (2*scale b*m+B)^2 * c := by
    have hu : (2*scale b*m+g+h)^2 ≤ (2*scale b*m+B)^2 :=
      pow_le_pow_left₀ hy (by linarith only [hB]) _
    linarith only [ht,mul_le_mul_of_nonneg_right hu hc.le,
      mul_nonneg (sq_nonneg (g-h)) hc.le]
  refine ⟨hc,?_⟩
  apply le_of_sq_le_sq _ (by positivity)
  rw [div_pow,one_pow,mul_pow,Real.sq_sqrt (by positivity : 0 ≤ c/m),
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 8)]
  field_simp
  linarith only [hz]

end YMMassGap.QuantumRigidity.GTGWeightedPrice
