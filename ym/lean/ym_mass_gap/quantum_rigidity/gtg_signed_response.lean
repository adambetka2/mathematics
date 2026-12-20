module

public import ym_mass_gap.lattice.wilson4_d
public import Mathlib.Topology.ContinuousMap.Algebra

/-!
# Signed response on the four-dimensional periodic Wilson lattice

Rotate links in a time-zero spatial slice. The two half-action ratios
give an even trial of zero conditional mean and an odd trial that pairs
with a remote mark. For an ordered family of changes that share no
elementary face, the even trials are orthogonal. Reflection positivity
then bounds the cost of the sum of the odd trials by diagonal terms.

* `signed_pairing` is the change-of-variables identity.
* `ratio_local` restricts the ratio to incident plaquettes.
* `signed_sum` gives the parity, pairing and quadratic cost on the
  actual periodic measure for real continuous marks and coefficients.
* `test_fraction` converts a coefficient normalization to a lower bound
  on the variational quotient.

No uniform lower estimate on a distant response is assumed or proved.
See `ym/notes/wightman/stress-link-rotations.md` for the physical test.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open YMMassGap MeasureTheory Real
namespace YMMassGap.QuantumRigidity.GTGSigned

/-! ## Haar changes of variables and spatial reflection -/

section

abbrev Field (L M : ℕ) := Config4 L (2*M)
abbrev Reading (L M : ℕ) := C(Field L M, ℝ)
variable {L M : ℕ} [NeZero L] [NeZero (2*M)]

lemma wcont (β : ℝ) : Continuous (wilsonWeight4 (L:=L) (T:=2*M) β) :=
  (continuous_wilsonAction4 β).rexp

lemma wint (β : ℝ) (F : Reading L M) :
    Integrable (fun U => F U * wilsonWeight4 β U) (configHaar4 L (2*M)) :=
  (F.continuous.mul (wcont β)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

def avg (β : ℝ) : Reading L M →ₗ[ℝ] ℝ where
  toFun F := wilsonExpect4 L (2*M) β F
  map_add' F G := by
    unfold wilsonExpect4
    simp only [add_apply, add_mul]
    rw [integral_add (wint β F) (wint β G),mul_add]
  map_smul' c F := by
    unfold wilsonExpect4
    simp only [smul_apply, RingHom.id_apply, smul_eq_mul, mul_assoc]
    rw [integral_const_mul,mul_left_comm]

lemma avg_le (β : ℝ) {F G : Reading L M} (h : ∀ U, F U ≤ G U) :
    avg β F ≤ avg β G := by
  change wilsonExpect4 _ _ _ _ ≤ wilsonExpect4 _ _ _ _
  unfold wilsonExpect4
  apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr (wilsonPartition4_pos L (2*M) β)).le
  exact integral_mono (wint β _) (wint β _)
    (fun U => mul_le_mul_of_nonneg_right (h U) (exp_pos _).le)

omit [NeZero L] [NeZero (2*M)] in
lemma raw_shift (g : Field L M) (F : Field L M → ℝ) :
    (∫ U, F (g*U) ∂configHaar4 L (2*M)) = ∫ U, F U ∂configHaar4 L (2*M) := by
  have he (U : Field L M) : piMulEquiv g 1 U = g*U := by
    funext j
    simp [piMulEquiv]
  have hi := (measurePreserving_piHaar_mul g 1).integral_comp' F
  simp_rw [he] at hi
  exact hi

lemma transport (β : ℝ) (g : Field L M) (F G : Reading L M)
    (h : ∀ U, F (g*U) * wilsonWeight4 β (g*U) = G U * wilsonWeight4 β U) :
    avg β F = avg β G := by
  change wilsonExpect4 L (2*M) β F = wilsonExpect4 L (2*M) β G
  unfold wilsonExpect4
  rw [← raw_shift g (fun U => F U * wilsonWeight4 β U)]
  simp_rw [h]

/-- Fixed left translations of arbitrary collections of spatial links at time zero. -/
def Pin (g : Field L M) : Prop :=
  ∀ e, g e ≠ 1 → e.2.val < 3 ∧ e.1.2.2.2.val = 0

def ReadsPin (F : Reading L M) : Prop :=
  ∀ U V, (∀ e, e.2.val < 3 → e.1.2.2.2.val = 0 → U e = V e) → F U = F V

def PositiveHalf (F : Reading L M) : Prop :=
  ∀ U V, (∀ e, ¬isSiteNegLink e → U e = V e) → F U = F V

def flip (h : 1 ≤ M) : C(Field L M, Field L M) :=
  ⟨thetaLinkSite h, by
    apply continuous_pi
    intro e
    unfold thetaLinkSite linkTimeReflect
    split
    · exact continuous_apply _
    · exact (continuous_apply _).inv⟩

lemma flip_twice (h : 1 ≤ M) (U : Field L M) : flip h (flip h U) = U :=
  linkTimeReflect_involutive (thetaSite_involutive h) (thetaSite_step h) U

omit [NeZero L] in
lemma site_zero (h : 1 ≤ M) (x : Site4 L (2*M)) (hx : x.2.2.2.val = 0) :
    siteTimeReflect (thetaSite h) x = x := by
  have he : thetaSite h x.2.2.2 = x.2.2.2 := by
    apply Fin.ext
    simp [thetaSite,hx]
  simp [siteTimeReflect,he]

lemma flip_pin (h : 1 ≤ M) (U : Field L M) (e : Link4 L (2*M))
    (hs : e.2.val < 3) (hz : e.1.2.2.2.val = 0) :
    flip h U e = U e := by
  change linkTimeReflect _ _ _ = _
  rw [linkTimeReflect,ite_eq_left hs,site_zero h e.1 hz]

omit [NeZero L] [NeZero (2*M)] in
lemma pin_inv {g : Field L M} (hg : Pin g) : Pin g⁻¹ := by
  intro e he
  apply hg
  simpa only [Pi.inv_apply,inv_ne_one] using he

lemma flip_move (h : 1 ≤ M) {g : Field L M} (hg : Pin g) (U : Field L M) :
    flip h (g*U) = g*flip h U := by
  funext e
  change linkTimeReflect (thetaSite h) (g*U) e = g e * linkTimeReflect (thetaSite h) U e
  by_cases hs : e.2.val < 3
  · rw [linkTimeReflect,ite_eq_left hs,linkTimeReflect,ite_eq_left hs,Pi.mul_apply]
    by_cases hz : e.1.2.2.2.val = 0
    · rw [site_zero h _ hz]
    have h1 : g e = 1 := by by_contra hn; exact hz (hg _ hn).2
    have h2 : g (siteTimeReflect (thetaSite h) e.1,e.2) = 1 := by
      by_contra hn
      have hh := (hg _ hn).2
      have hx := site_zero h (siteTimeReflect (thetaSite h) e.1) hh
      rw [siteTimeReflect_involutive (thetaSite_involutive h)] at hx
      exact hz ((congrArg (fun x : Site4 L (2*M) => x.2.2.2.val) hx).trans hh)
    rw [h1,h2]
  · have h1 : g e = 1 := by by_contra hn; exact hs (hg _ hn).1
    have h2 (x : Site4 L (2*M)) : g (x,3) = 1 := by
      by_contra hn
      exact (by decide : ¬ (3 : Fin 4).val < 3) (hg _ hn).1
    simp only [linkTimeReflect,hs,ite_false,Pi.mul_apply,h1,h2,one_mul]

lemma rp (β : ℝ) (h : 1 ≤ M) (F : Reading L M) (hf : PositiveHalf F) :
    0 ≤ avg β (F * F.comp (flip h)) := by
  obtain ⟨U, _, hb⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty F.continuous.abs.continuousOn
  exact wilson4D_site_reflection_positive L M h β F.continuous.measurable
    ⟨|F U|,fun V => hb (Set.mem_univ V)⟩ hf

end

/-! ## Half-action ratios and exact pairings -/

section

variable {L M : ℕ} [NeZero L] [NeZero (2*M)]

def move (g : Field L M) : C(Field L M, Field L M) :=
  ⟨fun U => g*U, continuous_const.mul continuous_id'⟩

def ratio (β : ℝ) (g : Field L M) : Reading L M :=
  ⟨fun U => exp (wilsonAction4SitePos β (g*U) - wilsonAction4SitePos β U),
   (((continuous_wilsonAction4SitePos β).comp (move g).continuous).sub
      (continuous_wilsonAction4SitePos β)).rexp⟩

def mratio (h : 1 ≤ M) (β : ℝ) (g : Field L M) := (ratio β g).comp (flip h)

lemma rpos (β : ℝ) (g U : Field L M) : 0 < ratio β g U := exp_pos _

lemma mpos (h : 1 ≤ M) (β : ℝ) (g U : Field L M) : 0 < mratio h β g U :=
  rpos β g (flip h U)

lemma ratio_action (h : 1 ≤ M) (β : ℝ) {g : Field L M} (hg : Pin g) (U : Field L M) :
    wilsonWeight4 β (g*U) = ratio β g U * mratio h β g U * wilsonWeight4 β U := by
  change exp (wilsonAction4 β (g*U)) =
    exp (wilsonAction4SitePos β (g*U)-wilsonAction4SitePos β U) *
      exp (wilsonAction4SitePos β (g*flip h U)-wilsonAction4SitePos β (flip h U)) *
      exp (wilsonAction4 β U)
  rw [← exp_add,← exp_add,wilsonAction4_eq_sitePos_add_reflect h,
    wilsonAction4_eq_sitePos_add_reflect h β U,← flip_move h hg]
  congr 1
  change wilsonAction4SitePos β (g*U) + wilsonAction4SitePos β (flip h (g*U)) =
    _ + (wilsonAction4SitePos β U + wilsonAction4SitePos β (flip h U))
  ring

lemma rback (β : ℝ) (g U : Field L M) :
    ratio β g⁻¹ (g*U) = (ratio β g U)⁻¹ := by
  change exp (wilsonAction4SitePos β (g⁻¹*(g*U))-wilsonAction4SitePos β (g*U)) =
    (exp (wilsonAction4SitePos β (g*U)-wilsonAction4SitePos β U))⁻¹
  rw [inv_mul_cancel_left, ← exp_neg, neg_sub]

lemma mback (h : 1 ≤ M) (β : ℝ) {g : Field L M} (hg : Pin g) (U : Field L M) :
    mratio h β g⁻¹ (g*U) = (mratio h β g U)⁻¹ := by
  change ratio β g⁻¹ (flip h (g*U)) = (ratio β g (flip h U))⁻¹
  rw [flip_move h hg,rback]

def coeff (v : Reading L M) (g : Field L M) := v.comp (move g⁻¹)

def plus (β : ℝ) (g : Field L M) (v : Reading L M) :=
  v * ratio β g - coeff v g * ratio β g⁻¹

def minus (h : 1 ≤ M) (β : ℝ) (g : Field L M) (v : Reading L M) :=
  v * mratio h β g - coeff v g * mratio h β g⁻¹

def evenTrial (h : 1 ≤ M) (β : ℝ) (g : Field L M) (v : Reading L M) :=
  plus β g v + minus h β g v

def oddTrial (h : 1 ≤ M) (β : ℝ) (g : Field L M) (v : Reading L M) :=
  plus β g v - minus h β g v

def response (h : 1 ≤ M) (β : ℝ) (g : Field L M) (v A : Reading L M) :=
  avg β (v * (ratio β g - mratio h β g) * A)

omit [NeZero L] [NeZero (2*M)] in
lemma coeff_back (v : Reading L M) (g U : Field L M) :
    coeff v g (g*U) = v U := by
  change v (g⁻¹*(g*U)) = _
  rw [inv_mul_cancel_left]

lemma weighted_forward (h : 1 ≤ M) (β : ℝ) {g : Field L M} (hg : Pin g) (v A : Reading L M)
    (ha : ∀ U, A (g*U) = A U) :
    avg β (coeff v g * ratio β g⁻¹ * A) = avg β (v * mratio h β g * A) ∧
    avg β (coeff v g * mratio h β g⁻¹ * A) = avg β (v * ratio β g * A) := by
  constructor
  · apply transport β g
    intro U
    simp only [mul_apply,coeff_back,rback,ratio_action h β hg,ha]
    field_simp [(rpos β g U).ne']
  · apply transport β g
    intro U
    simp only [mul_apply,coeff_back,mback h β hg,ratio_action h β hg,ha]
    field_simp [(mpos h β g U).ne']

theorem signed_pairing (h : 1 ≤ M) (β : ℝ) {g : Field L M} (hg : Pin g) (v A : Reading L M)
    (ha : ∀ U, A (g*U) = A U) :
    avg β (evenTrial h β g v * A) = 0 ∧
    avg β (oddTrial h β g v * A) = 2 * response h β g v A := by
  obtain ⟨hp,hm⟩ := weighted_forward h β hg v A ha
  unfold evenTrial oddTrial plus minus response
  simp only [mul_sub,sub_mul,add_mul,map_sub,map_add,hp,hm]
  constructor <;> ring

def densityCost (h : 1 ≤ M) (β : ℝ) (g : Field L M) : Reading L M :=
  ⟨fun U => (ratio β g U + mratio h β g U)^2 *
      (1+(ratio β g U*mratio h β g U)⁻¹),
   (((ratio β g).continuous.add (mratio h β g).continuous).pow 2).mul
     (continuous_const.add
       (((ratio β g).continuous.mul (mratio h β g).continuous).inv₀
         (fun U => (mul_pos (rpos β g U) (mpos h β g U)).ne')))⟩

def cost (h : 1 ≤ M) (β : ℝ) (g : Field L M) (v : Reading L M) :=
  avg β (v^2 * densityCost h β g)

lemma cost_back (h : 1 ≤ M) (β : ℝ) {g : Field L M} (hg : Pin g) (v : Reading L M) :
    avg β ((v * (ratio β g + mratio h β g))^2) +
      avg β ((coeff v g * (ratio β g⁻¹ + mratio h β g⁻¹))^2) = cost h β g v := by
  unfold cost
  rw [← eq_sub_iff_add_eq', ← map_sub]
  apply transport β g
  intro U
  simp only [mul_apply,pow_apply,add_apply,sub_apply,coeff_back,rback,
    mback h β hg,ratio_action h β hg]
  have hD : densityCost h β g U = (ratio β g U + mratio h β g U)^2 *
      (1+(ratio β g U*mratio h β g U)⁻¹) := rfl
  rw [hD]
  field_simp [(rpos β g U).ne', (mpos h β g U).ne']
  ring

theorem cost_bound (h : 1 ≤ M) (β : ℝ) {g : Field L M} (hg : Pin g) (v : Reading L M) :
    avg β (evenTrial h β g v ^ 2) ≤ 2 * cost h β g v := by
  let A := v * (ratio β g + mratio h β g)
  let B := coeff v g * (ratio β g⁻¹ + mratio h β g⁻¹)
  have he : evenTrial h β g v = A - B := by
    unfold A B evenTrial plus minus
    ring
  have hc : avg β (A^2) + avg β (B^2) = cost h β g v := cost_back h β hg v
  have ht : avg β ((A-B)^2) ≤ avg β ((A^2 + B^2) + (A^2 + B^2)) := by
    apply avg_le
    intro U
    simp only [pow_apply,sub_apply,add_apply]
    linarith only [sq_nonneg (A U+B U)]
  simp only [map_add, hc] at ht
  rw [he,two_mul (cost h β g v)]
  exact ht

end

/-! ## Local dependence of the half-action ratios -/

section

variable {L M : ℕ} [NeZero L] [NeZero (2*M)]

/-- The links of all elementary faces that meet a changed link. -/
def Touch (g : Field L M) (e : Link4 L (2*M)) : Prop :=
  ∃ x, ∃ p ∈ plaqPairs4, e ∈ plaqLinks4 x p.1 p.2 ∧
    ∃ j ∈ plaqLinks4 x p.1 p.2, g j ≠ 1

/-- Two sets of links are disjoint and no square meets both. -/
def Apart (g k : Field L M) : Prop :=
  (∀ e, g e ≠ 1 → k e = 1) ∧ (∀ e, Touch g e → k e = 1)

lemma inv_apart {g k : Field L M} (h : Apart g k) : Apart g⁻¹ k := by
  constructor
  · intro e he
    exact h.1 e (by simpa only [Pi.inv_apply,inv_ne_one] using he)
  · rintro e ⟨x,p,hp,he,j,hj,hg⟩
    exact h.2 _ ⟨x,p,hp,he,j,hj,by simpa only [Pi.inv_apply,inv_ne_one] using hg⟩

lemma apart_comm {g k : Field L M} (h : Apart g k) (U : Field L M) :
    g*(k*U) = k*(g*U) := by
  funext e
  by_cases he : g e = 1
  · simp [he]
  · simp [h.1 e he]

lemma ratio_local (β : ℝ) (g U V : Field L M)
    (h : ∀ e, Touch g e → U e = V e) : ratio β g U = ratio β g V := by
  change exp (wilsonAction4SitePos β (g*U) - wilsonAction4SitePos β U) =
    exp (wilsonAction4SitePos β (g*V) - wilsonAction4SitePos β V)
  apply congrArg Real.exp
  unfold wilsonAction4SitePos
  rw [← mul_sub, ← mul_sub]
  apply congrArg (fun z : ℝ => β*z)
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun p hp => ?_
  by_cases hg : ∃ e ∈ plaqLinks4 x p.1 p.2, g e ≠ 1
  · have he (e) (he : e ∈ plaqLinks4 x p.1 p.2) := h _ ⟨x,p,hp,he,hg⟩
    have hh : plaquetteHol4 (g*U) x p.1 p.2 = plaquetteHol4 (g*V) x p.1 p.2 :=
      plaquetteHol4_congr_plaqLinks4 (fun e h0 => by simp only [Pi.mul_apply,he _ h0])
    rw [hh,plaquetteHol4_congr_plaqLinks4 he]
  · push Not at hg
    have he (X : Field L M) : plaquetteHol4 (g*X) x p.1 p.2 = plaquetteHol4 X x p.1 p.2 :=
      plaquetteHol4_congr_plaqLinks4 (fun e h0 => by simp only [Pi.mul_apply,hg _ h0,one_mul])
    rw [he,he,sub_self,sub_self]

lemma ratio_invariant (β : ℝ) {g k : Field L M} (h : Apart g k) (U : Field L M) :
    ratio β g (k*U) = ratio β g U :=
  ratio_local _ _ _ _ (fun e he => by simp only [Pi.mul_apply,h.2 e he,one_mul])

omit [NeZero L] [NeZero (2*M)] in
lemma coeff_pin {v : Reading L M} (hv : ReadsPin v) (g : Field L M) : ReadsPin (coeff v g) := by
  intro U V he
  apply hv
  intro e h1 h2
  change g⁻¹ e * U e = g⁻¹ e * V e
  rw [he _ h1 h2]

lemma plus_flip (h : 1 ≤ M) (β : ℝ) (g : Field L M) {v : Reading L M} (hv : ReadsPin v)
    (U : Field L M) : plus β g v (flip h U) = minus h β g v U := by
  have he := hv _ _ (flip_pin h U)
  have he' := coeff_pin hv g _ _ (flip_pin h U)
  simp only [plus,minus,sub_apply,mul_apply,he,he']
  rfl

lemma plus_half (h : 1 ≤ M) (β : ℝ) (g : Field L M) {v : Reading L M} (hv : ReadsPin v) :
    PositiveHalf (plus β g v) := by
  intro U V he
  have hev (e : Link4 L (2*M)) (hs : e.2.val < 3) (hz : e.1.2.2.2.val = 0) : U e = V e := by
    apply he
    simp [isSiteNegLink,hs,hz]
  have hr (k : Field L M) : ratio β k U = ratio β k V := by
    have he' (e) (hn : ¬isSiteNegLink e) : (k*U) e = (k*V) e := by
      simp only [Pi.mul_apply,he _ hn]
    change exp (wilsonAction4SitePos β (k*U) - wilsonAction4SitePos β U) =
      exp (wilsonAction4SitePos β (k*V) - wilsonAction4SitePos β V)
    rw [wilsonAction4SitePos_dep h _ _ _ he',wilsonAction4SitePos_dep h _ _ _ he]
  simp only [plus,sub_apply,mul_apply,hv U V hev,coeff_pin hv g U V hev,hr]

lemma even_invariant (h : 1 ≤ M) (β : ℝ) {g k : Field L M} (hk : Pin k)
    (ha : Apart g k) {v : Reading L M} (hv : ∀ U, v (k*U) = v U)
    (U : Field L M) : evenTrial h β g v (k*U) = evenTrial h β g v U := by
  have hc : coeff v g (k*U) = coeff v g U := by
    change v (g⁻¹*(k*U)) = v (g⁻¹*U)
    rw [apart_comm (inv_apart ha),hv]
  have hm (r : Field L M) (hr : Apart r k) :
      mratio h β r (k*U) = mratio h β r U := by
    change ratio β r (flip h (k*U)) = ratio β r (flip h U)
    rw [flip_move h hk,ratio_invariant _ hr]
  simp only [evenTrial,plus,minus,add_apply,sub_apply,mul_apply,hv,hc,ratio_invariant β ha,
    ratio_invariant β (inv_apart ha),hm _ ha,hm _ (inv_apart ha)]

end

/-! ## An ordered family of pin changes -/

section

variable {L M n : ℕ} [NeZero L] [NeZero (2*M)]

lemma energy_sum (β : ℝ) (Z : Fin n → Reading L M)
    (hz : ∀ i j, i < j → avg β (Z i * Z j) = 0) :
    avg β ((∑ i, Z i)^2) = ∑ i, avg β ((Z i)^2) := by
  rw [sq,Finset.sum_mul,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum,map_sum,Finset.sum_eq_single i,sq]
  · intro j _ hji
    rcases lt_or_gt_of_ne hji with h|h
    · rw [mul_comm (Z i),hz j i h]
    · exact hz i j h
  · simp

lemma rp_cost (h : 1 ≤ M) (β : ℝ) (P Q : Reading L M)
    (hp : PositiveHalf P) (hq : P.comp (flip h) = Q) :
    avg β ((P - Q)^2) ≤ avg β ((P + Q)^2) := by
  have hc := rp β h P hp
  rw [hq] at hc
  have he : (P+Q)^2 = (P-Q)^2 + (P*Q+P*Q) + (P*Q+P*Q) := by ring
  rw [he]
  simp only [map_add]
  linarith

/-- A fixed order permits the coefficient at index i to depend on
earlier links. It must remain unchanged by a later move. -/
theorem signed_sum (h : 1 ≤ M) (β : ℝ) (g : Fin n → Field L M)
    (hg : ∀ i, Pin (g i)) (ha : ∀ i j, i < j → Apart (g i) (g j))
    (v : Fin n → Reading L M) (hv : ∀ i, ReadsPin (v i))
    (order : ∀ i j, i < j → ∀ U, v i (g j * U) = v i U)
    (A : Reading L M) (hA : ∀ i U, A (g i * U) = A U) :
    let W := ∑ i, oddTrial h β (g i) (v i)
    (∀ U, W (flip h U) = -W U) ∧
    avg β (W*A) = 2 * ∑ i, response h β (g i) (v i) A ∧
    avg β (W^2) ≤ 2 * ∑ i, cost h β (g i) (v i) := by
  intro W
  let P := ∑ i, plus β (g i) (v i)
  let Q := ∑ i, minus h β (g i) (v i)
  let Z (i) := evenTrial h β (g i) (v i)
  have he : W = P-Q := by unfold W P Q oddTrial; rw [Finset.sum_sub_distrib]
  have hs : P+Q = ∑ i, Z i := by unfold P Q Z evenTrial; rw [Finset.sum_add_distrib]
  have hx (U) : P (flip h U) = Q U := by
    unfold P Q
    simp only [sum_apply]
    exact Finset.sum_congr rfl fun i _ => plus_flip h β _ (hv i) _
  have hp : PositiveHalf P := by
    intro U V huv
    unfold P
    simp only [sum_apply]
    exact Finset.sum_congr rfl fun i _ => plus_half h β _ (hv i) _ _ huv
  have hz (i j) (hij : i < j) : avg β (Z i * Z j) = 0 := by
    rw [mul_comm (Z i)]
    exact (signed_pairing h β (hg j) (v j) (Z i)
      (even_invariant h β (hg j) (ha _ _ hij) (order _ _ hij))).1
  refine ⟨?_,?_,?_⟩
  · intro U
    rw [he,sub_apply,sub_apply,hx,← hx (flip h U),flip_twice]
    ring
  · unfold W
    rw [Finset.sum_mul,map_sum,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (signed_pairing h β (hg i) _ _ (hA i)).2
  · rw [he]
    apply (rp_cost h β P Q hp (ContinuousMap.ext hx)).trans
    rw [hs,energy_sum β Z hz,Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => cost_bound h β (hg i) _

/-- Scalar conversion to a time-odd quotient. The case q=0 allows a null
trial. The complex version follows by applying the real result to the two
components in the corresponding real Hilbert space. -/
theorem test_fraction {q b w : ℝ} (hq : 0 ≤ q) (hb : b = 2*q)
    (hcost : w ≤ 2*q) (hnull : w ≤ 0 → b = 0) :
    4*q ≤ 2*b^2/w := by
  rcases hq.eq_or_lt with h|h
  · subst q
    simp [hb]
  have hw : 0 < w := lt_of_not_ge (fun he => by linarith [hnull he])
  rw [le_div_iff₀ hw,hb]
  nlinarith only [mul_le_mul_of_nonneg_left hcost h.le]

end

end YMMassGap.QuantumRigidity.GTGSigned
