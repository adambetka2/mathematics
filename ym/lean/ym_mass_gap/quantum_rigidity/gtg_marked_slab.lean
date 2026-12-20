module

public import ym_mass_gap.quantum_rigidity.gtg_mixed_action
public import Mathlib.Algebra.QuadraticDiscriminant

/-!
# A signed or positive insertion in the Wilson mixed-action identity

The finite calculation uses product Haar and the actual periodic SU(2)
action. The two faces may share an edge. A signed insertion away from
the active link contributes no correction. A positive squared modulus
contributes a term controlled by derivatives of its two real components.

The estimates of these derivatives on the physical hierarchy and the
Schatten norm argument are on paper in `ym/notes/wightman/gtg-marked-slab.md`.
No lower bound on the late spectral energy is claimed.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open MeasureTheory Real Filter Topology
open YMMassGap YMMassGap.SU2 YMMassGap.Excitation
open YMMassGap.MasterAssembly.SU2SchwingerDyson
open YMMassGap.QuantumRigidity.ComplexFlowShield
open YMMassGap.QuantumRigidity.MasterLoopPolchinskiPush
open YMMassGap.QuantumRigidity.WassersteinSU2BesselPush
open YMMassGap.QuantumRigidity.GTGWilson
open YMMassGap.QuantumRigidity.GTGMixedAction
namespace YMMassGap.QuantumRigidity.GTGMarkedSlab

section
variable {L T : ℕ} [NeZero L] [NeZero T]
variable {P Q : Config4 L T → SU2}
variable {W W₁ W₂ : Config4 L T → ℝ} {e : Link4 L T}

lemma mean_add (b : ℝ) (h₁ : Continuous W₁) (h₂ : Continuous W₂) :
    wilsonExpect4 L T b (fun U => W₁ U + W₂ U) =
      wilsonExpect4 L T b W₁ + wilsonExpect4 L T b W₂ := by
  unfold wilsonExpect4
  simp_rw [add_mul]
  rw [integral_add (aint h₁ (wc b)) (aint h₂ (wc b)),mul_add]

lemma mean_scale (b c : ℝ) (F : Config4 L T → ℝ) :
    wilsonExpect4 L T b (fun U => c * F U) = c * wilsonExpect4 L T b F := by
  unfold wilsonExpect4
  simp_rw [mul_assoc c,integral_const_mul]
  rw [mul_left_comm]

lemma mean_pos (b : ℝ) (hw : ∀ U, 0 ≤ W U) : 0 ≤ wilsonExpect4 L T b W := by
  apply mul_nonneg (inv_nonneg.mpr (wilsonPartition4_pos L T b).le)
  exact integral_nonneg fun U => mul_nonneg (hw U) (exp_pos _).le

def dlink (e : Link4 L T) (F : Config4 L T → ℝ)
    (J : Fin 3 → Config4 L T → ℝ) : Prop :=
  ∀ i U, HasDerivAt (fun t => F (singleLinkMul e (rotPath i t) U)) (J i U) 0

def insertionPairing (P Q : Config4 L T → SU2) (J : Fin 3 → Config4 L T → ℝ) (U : Config4 L T) :=
  ∑ i, J i U * third (P U) (Q U) i

def weightedLaplacian (P Q : Config4 L T → SU2) (W : Config4 L T → ℝ) (U : Config4 L T) :=
  W U * mixedLap (P U) (Q U)

def weightedForce (e : Link4 L T) (P Q : Config4 L T → SU2)
    (W : Config4 L T → ℝ) (U : Config4 L T) :=
  W U * mixedResponse e P Q U

omit [NeZero L] [NeZero T] in
lemma insertionPairing_cont {J : Fin 3 → Config4 L T → ℝ} (hp : Continuous P) (hq : Continuous Q)
    (hj : ∀ i, Continuous (J i)) : Continuous (insertionPairing P Q J) :=
  continuous_finsetSum _ fun i _ => (hj i).mul (third_cont hp hq i)

omit [NeZero L] [NeZero T] in
lemma weightedLaplacian_cont (hp : Continuous P) (hq : Continuous Q) (hw : Continuous W) :
    Continuous (weightedLaplacian P Q W) :=
  hw.mul (continuous_finsetSum _ fun i _ => fourth_cont hp hq i)

/-- The extra term is the derivative of the insertion paired with the
mixed derivative of the commutator. -/
theorem marked (hL : 2 ≤ L) (hT : 2 ≤ T) (b : ℝ)
    (hp : Continuous P) (hq : Continuous Q)
    (he : ∀ g U, P (singleLinkMul e g U) = g * P U)
    (hh : ∀ g U, Q (singleLinkMul e g U) = Q U)
    {J : Fin 3 → Config4 L T → ℝ} (hw : Continuous W)
    (hj : ∀ i, Continuous (J i)) (hd : dlink e W J) :
    wilsonExpect4 L T b (insertionPairing P Q J) + wilsonExpect4 L T b (weightedLaplacian P Q W) =
      b * wilsonExpect4 L T b (weightedForce e P Q W) := by
  have der (i : Fin 3) (U : Config4 L T) :
      HasDerivAt (fun t =>
        let V := singleLinkMul e (rotPath i t) U
        W V * third (P V) (Q V) i)
      (J i U * third (P U) (Q U) i + W U * fourth (P U) (Q U) i) 0 := by
    have hu := (hd i U).mul (third_deriv (P U) (Q U) i)
    simp only [he,hh]
    simpa only [at_zero,mul_one_link,one_mul] using! hu
  have h := wilson_dot hL hT b e (fun i => hw.mul (third_cont hp hq i))
    (fun i => ((hj i).mul (third_cont hp hq i)).add (hw.mul (fourth_cont hp hq i))) der
  rw [← mean_add b (insertionPairing_cont hp hq hj) (weightedLaplacian_cont hp hq hw)]
  unfold weightedForce mixedResponse
  simpa only [insertionPairing,weightedLaplacian,Pi.mul_apply,Pi.add_apply,mixedLap,Finset.sum_add_distrib,
    Finset.mul_sum,mul_assoc] using h

/-- Only the active link must be omitted. This applies separately to
the real and imaginary parts of the reflected product. -/
theorem off_link (hL : 2 ≤ L) (hT : 2 ≤ T) (b : ℝ)
    (hp : Continuous P) (hq : Continuous Q)
    (he : ∀ g U, P (singleLinkMul e g U) = g * P U)
    (hh : ∀ g U, Q (singleLinkMul e g U) = Q U)
    (hw : Continuous W) (ho : ∀ g U, W (singleLinkMul e g U) = W U) :
    wilsonExpect4 L T b (weightedLaplacian P Q W) = b * wilsonExpect4 L T b (weightedForce e P Q W) := by
  have hd : dlink e W (fun _ _ => 0) := by
    intro i U
    simp_rw [ho]
    exact hasDerivAt_const _ _
  have h := marked hL hT b hp hq he hh hw (fun _ => continuous_const) hd
  have hz : wilsonExpect4 L T b (insertionPairing P Q (fun _ _ => 0)) = 0 := by
    simp [insertionPairing,wilsonExpect4]
  rwa [hz,zero_add] at h

/-- Spatial pair 01, 21 with the first links private. -/
theorem spatial_pair (hL : 2 ≤ L) (hT : 2 ≤ T) (b : ℝ) (x : Site4 L T)
    (hw : Continuous W) (ho : ∀ g U, W (singleLinkMul (x,0) g U) = W U) :
    let P U := plaquetteHol4 U x 0 1
    let Q U := plaquetteHol4 U x 2 1
    wilsonExpect4 L T b (fun U => W U * (48-64*(d (P U)+d (Q U)-C (P U) (Q U)))) =
      b * wilsonExpect4 L T b (weightedForce (x,0) P Q W) := by
  intro P Q
  simp_rw [← mixed_eq]
  exact off_link hL hT b (continuous_plaquetteHol4 x 0 1) (continuous_plaquetteHol4 x 2 1)
    (moves_own hL hT x (by decide)) (moves_other x (by decide) (by decide)) hw ho

lemma mean_quadratic {A B C : Config4 L T → ℝ} (b : ℝ)
    (ha : Continuous A) (hb : Continuous B) (hc : Continuous C)
    (h : ∀ t U, 0 ≤ t*t*A U + t*B U + C U) :
    wilsonExpect4 L T b B ^ 2 ≤ 4 * wilsonExpect4 L T b A * wilsonExpect4 L T b C := by
  have hn (t : ℝ) :
      0 ≤ wilsonExpect4 L T b A * (t*t) + wilsonExpect4 L T b B * t + wilsonExpect4 L T b C := by
    have hh := mean_pos b (h t)
    have h₁ : Continuous (fun U => t*t*A U) := continuous_const.mul ha
    have h₂ : Continuous (fun U => t*B U) := continuous_const.mul hb
    rw [mean_add b (show Continuous (fun U => t*t*A U + t*B U) from h₁.add h₂) hc,
      mean_add b h₁ h₂, mean_scale b (t*t) A, mean_scale b t B, mul_comm (t*t),
      mul_comm t (wilsonExpect4 L T b B)] at hh
    exact hh
  simpa only [discrim,← sq,sub_nonpos] using discrim_le_zero hn

def amplitude (F G : Config4 L T → ℝ) (U : Config4 L T) := F U ^ 2 + G U ^ 2

def amplitudeDeriv (F G : Config4 L T → ℝ) (J K : Fin 3 → Config4 L T → ℝ)
    (i : Fin 3) (U : Config4 L T) := 2 * F U * J i U + 2 * G U * K i U

def gradientSq (J K : Fin 3 → Config4 L T → ℝ) (U : Config4 L T) :=
  ∑ i, (J i U ^ 2 + K i U ^ 2)

def weightedSlopeSq (P Q : Config4 L T → SU2) (W : Config4 L T → ℝ)
    (U : Config4 L T) := ∑ i, W U * third (P U) (Q U) i ^ 2

variable {F G : Config4 L T → ℝ} {J K : Fin 3 → Config4 L T → ℝ}

omit [NeZero L] [NeZero T] in
lemma dlink_amplitude (hf : dlink e F J) (hg : dlink e G K) :
    dlink e (amplitude F G) (amplitudeDeriv F G J K) := by
  intro i U
  simpa only [amplitude,amplitudeDeriv,at_zero,mul_one_link,Nat.cast_ofNat,Nat.reduceSub,
    pow_one] using! ((hf i U).pow 2).add ((hg i U).pow 2)

omit [NeZero L] [NeZero T] in
lemma amplitudeDeriv_cont (hf : Continuous F) (hg : Continuous G)
    (hj : ∀ i, Continuous (J i)) (hk : ∀ i, Continuous (K i)) (i : Fin 3) :
    Continuous (amplitudeDeriv F G J K i) :=
  ((continuous_const.mul hf).mul (hj i)).add ((continuous_const.mul hg).mul (hk i))

omit [NeZero L] [NeZero T] in
lemma slope_quadratic (P Q : Config4 L T → SU2) (F G : Config4 L T → ℝ)
    (J K : Fin 3 → Config4 L T → ℝ) (t : ℝ) (U : Config4 L T) :
    0 ≤ t*t*gradientSq J K U + t*insertionPairing P Q (amplitudeDeriv F G J K) U +
      weightedSlopeSq P Q (amplitude F G) U := by
  unfold gradientSq insertionPairing weightedSlopeSq
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_nonneg
  intro i _
  unfold amplitudeDeriv amplitude
  linarith only [sq_nonneg (t*J i U + F U * third (P U) (Q U) i),
    sq_nonneg (t*K i U + G U * third (P U) (Q U) i)]

/-- Bound the error for a squared complex amplitude, including the
dependence of both real components on the active link. -/
theorem positive_weight (hL : 2 ≤ L) (hT : 2 ≤ T) (b : ℝ)
    (hp : Continuous P) (hq : Continuous Q)
    (he : ∀ g U, P (singleLinkMul e g U) = g * P U)
    (hh : ∀ g U, Q (singleLinkMul e g U) = Q U)
    (hf : Continuous F) (hg : Continuous G)
    (hj : ∀ i, Continuous (J i)) (hk : ∀ i, Continuous (K i))
    (hf' : dlink e F J) (hg' : dlink e G K) :
    (wilsonExpect4 L T b (weightedLaplacian P Q (amplitude F G)) -
      b * wilsonExpect4 L T b (weightedForce e P Q (amplitude F G))) ^ 2 ≤
      4 * wilsonExpect4 L T b (gradientSq J K) *
         wilsonExpect4 L T b (weightedSlopeSq P Q (amplitude F G)) := by
  have hw : Continuous (amplitude F G) := (hf.pow 2).add (hg.pow 2)
  have hc := amplitudeDeriv_cont hf hg hj hk
  have h := marked hL hT b hp hq he hh hw hc (dlink_amplitude hf' hg')
  have h₁ : Continuous (gradientSq J K) :=
    continuous_finsetSum _ fun i _ => ((hj i).pow 2).add ((hk i).pow 2)
  have h₂ : Continuous (weightedSlopeSq P Q (amplitude F G)) :=
    continuous_finsetSum _ fun i _ => hw.mul ((third_cont hp hq i).pow 2)
  rw [← h,sub_add_cancel_right,neg_sq]
  exact mean_quadratic b h₁ (insertionPairing_cont hp hq hc) h₂ (slope_quadratic P Q F G J K)

/-- A rate comparison in the squared form before normalization.
The product of costs must be small on the scale of the squared norm. -/
theorem weighted_reading {b n d' J₀ J₁ B r : ℝ} (hb : 1 ≤ b) (hB : 0 < B)
    (hn : 2*B ≤ n) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (he : (n-b*d')^2 ≤ 4*J₀*J₁) (hc : 4*b^2*J₀*J₁ ≤ r^2*B^2) :
    0 < d' ∧ 0 < strength (n/B) (d'/B) ∧ |n/d'-b| ≤ r := by
  have hb' : 0 < b := zero_lt_one.trans_le hb
  have hsq : (b*(n-b*d'))^2 ≤ (r*B)^2 := by
    rw [mul_pow,mul_pow]
    refine (mul_le_mul_of_nonneg_left he (sq_nonneg b)).trans ?_
    linarith only [hc]
  have h₀ : |b*(n-b*d')| ≤ r*B := by
    rw [← Real.sqrt_sq_eq_abs,← Real.sqrt_sq (mul_nonneg hr hB.le)]
    exact Real.sqrt_le_sqrt hsq
  rw [abs_mul,abs_of_pos hb'] at h₀
  have hh : |n-b*d'| ≤ B := by
    linarith only [h₀,mul_le_mul_of_nonneg_right hr1 hB.le,
      mul_le_mul_of_nonneg_right hb (abs_nonneg (n-b*d'))]
  have hd : B ≤ b*d' := by linarith only [hn,(abs_le.mp hh).2]
  have hp := pos_of_mul_pos_right (hB.trans_le hd) hb'.le
  have hn' : 0 < n := by linarith only [hB,hn]
  refine ⟨hp,sq_pos_of_pos (div_pos (div_pos hp hB) (div_pos hn' hB)),?_⟩
  rw [div_sub' hp.ne',mul_comm d' b,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  apply le_of_mul_le_mul_left _ hb'
  calc b * |n-b*d'| ≤ r*B := h₀
    _ ≤ r*(b*d') := mul_le_mul_of_nonneg_left hd hr
    _ = b*(r*d') := by ring

/-- On a filter, the non-vanishing numerator and the scaled error
suffice for an additive estimate. -/
theorem reading_limit {ι : Type*} {l : Filter ι}
    {b n d' B r J₀ J₁ : ι → ℝ}
    (hb : ∀ᶠ i in l, 1 ≤ b i) (hB : ∀ᶠ i in l, 0 < B i)
    (hn : ∀ᶠ i in l, 2 * B i ≤ n i)
    (hr : ∀ᶠ i in l, 0 ≤ r i) (hl : Tendsto r l (𝓝 0))
    (he : ∀ᶠ i in l, (n i-b i*d' i)^2 ≤ 4*J₀ i*J₁ i)
    (hc : ∀ᶠ i in l, 4*(b i)^2*J₀ i*J₁ i ≤ (r i)^2*(B i)^2) :
    (∀ᶠ i in l, 0 < d' i) ∧ Tendsto (fun i => n i / d' i - b i) l (𝓝 0) := by
  have h : ∀ᶠ i in l, 0 < d' i ∧ |n i / d' i - b i| ≤ r i := by
    filter_upwards [hb,hB,hn,hr,hl.eventually (gt_mem_nhds zero_lt_one),he,hc]
      with i a c d e g m t
    have H := weighted_reading a c d e g.le m t
    exact ⟨H.1,H.2.2⟩
  refine ⟨h.mono (fun _ q => q.1),?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (show Tendsto (fun i => -r i) l (𝓝 0) by
    simpa using hl.neg) hl
  · exact h.mono (fun _ q => (abs_le.mp q.2).1)
  · exact h.mono (fun _ q => (abs_le.mp q.2).2)

end
end YMMassGap.QuantumRigidity.GTGMarkedSlab
