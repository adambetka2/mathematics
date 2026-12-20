module

public import ym_mass_gap.angular.faces

/-! Prediction of a plaquette plane sum with field-dependent coefficients.
The input power is the sum of the squares of the coefficients, before
multiplication by the traces. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Real MeasureTheory Finset
namespace YMMassGap.Angular
open MasterAssembly.SU2SchwingerDyson Holonomy
variable {L T : ℕ} [NeZero L] [NeZero T]
variable {F G : Config4 L T → ℝ} {e : Link4 L T} {b : ℝ}

open Filter Topology
variable {C : Config4 L T → ℝ} {t : Fin T}

private lemma quarter (h : linearAt e F C) (b : ℝ) (hf : Observable F) :
    pair b C C = pair b F F +
      ∑ i : Fin 3, error b (fun U => F (singleLinkMul e (rotPath i (π/2)) U)) (fun _ => 0) := by
  let R := fun i U => F (singleLinkMul e (rotPath i (π/2)) U)
  have sq (U : Config4 L T) :
      C U * C U = F U * F U + ∑ i : Fin 3, R i U * R i U := by
    obtain ⟨v,p,q⟩ := h U
    have eq (i : Fin 3) : R i U = C U * qdot (imagUnit i * U e).1 v.1 := by
      unfold R
      rw [h.trig,cos_pi_div_two,sin_pi_div_two,zero_mul,zero_add,one_mul,q]
    have w := su2_parseval (U e) v.1
    rw [qnormSq_su2,Fin.sum_univ_three] at w
    rw [Fin.sum_univ_three,p,eq,eq,eq]
    linear_combination -(C U)^2 * w
  have hr (i : Fin 3) : Observable (fun U => R i U * R i U) :=
    (rotated hf e (rotPath i (π/2))).mul (rotated hf e (rotPath i (π/2)))
  simp_rw [zero_error]
  unfold pair
  simp_rw [sq,Fin.sum_univ_three]
  rw [add_exp b (hf.mul hf) (add_obs (add_obs (hr 0) (hr 1)) (hr 2)),
    add_exp b (add_obs (hr 0) (hr 1)) (hr 2),add_exp b (hr 0) (hr 1)]

theorem linearAt.coefficient (h : linearAt e F C)
    (hL : 2 ≤ L) (hT : 2 ≤ T) (hb : 0 ≤ b) (hf : Observable F)
    {k : ℕ} {a r : ℝ} (ha : 0 ≤ a) (hk : 4 / 2^k ≤ a^2)
    (cost : (8*k+9) * ((1:ℝ)+1) + 6*a*b ≤ r) :
    pair b C C ≤ (6 * exp r) * pair b F F := by
  have step (i : Fin 3) :
      error b (fun U => F (singleLinkMul e (rotPath i (π/2)) U)) (fun _ => 0) ≤
        factor 1 k a b * pair b F F := by
    rw [← zero_error]
    exact (h.band i).continue_loss hL hT hb hf (Observable.const 0) (fun _ _ => rfl) ha hk _
  rw [quarter h b hf,Fin.sum_univ_three]
  have budget := factor_bound 1 k ha hb
  push_cast at budget
  have w := budget.trans (exp_le_exp.mpr cost)
  have f : 0 ≤ factor 1 k a b := by unfold factor; positivity
  have u : 1 + 3*factor 1 k a b ≤ 6*exp r := by linarith only [w,f]
  linarith only [step 0,step 1,step 2,mul_le_mul_of_nonneg_right u (pair_pos b F)]

/-- A spatial plaquette sum. The coefficients need not be constant, and may
even encode information from the remaining links. -/
def plane (t : Fin T) (C : Site4 L T → Config4 L T → ℝ) :=
  superpose (slice L t) (fun x => face x (C x))

theorem plane_cost (hL : 3 ≤ L) (hT : 2 ≤ T) (hb : 0 ≤ b)
    {k : ℕ} {a r : ℝ} (ha : 0 ≤ a) (hk : 4 / 2^k ≤ a^2)
    (cost : (8*k+9) * ((1:ℝ)+1) + 6*a*b ≤ r)
    (C : Site4 L T → Config4 L T → ℝ) (obs : ∀ x ∈ slice L t, Observable (C x))
    (blind : ∀ x ∈ slice L t, ∀ e ∈ row L t, Blind e (C x))
    (hg : Observable G) (out : ∀ e ∈ row L t, Blind e G) :
    ∑ x ∈ slice L t, pair b (C x) (C x) ≤ (6 * exp r)^3 * error b (plane t C) G := by
  have l : 2 ≤ L := by omega
  let H := fun x => face x (C x)
  have h (x : Site4 L T) (hx : x ∈ slice L t) : Observable (H x) := face_obs _ (obs x hx)
  have w := overlap (m:=1) (d:=2) l hT hb ha hk (by simpa using cost : (8*(k:ℝ)+9) *
    ((↑(1:ℕ):ℝ)+1) + 6*a*b ≤ r) (ends_inj hL).injOn (fun _ hx => ends_size l hT hx)
    (fun x hx => face_tag l hT hx (blind x hx)) h
    (fun x hx e he => face_band l hT he (blind x hx e he)) hg out (by simp)
  have one (x : Site4 L T) (hx : x ∈ slice L t) :
      pair b (C x) (C x) ≤ (6 * exp r) * pair b (H x) (H x) := by
    have em : (x,(0:Fin 4)) ∈ ends x := mem_insert_self _ _
    have c := face_linear l hT em (blind x hx _ ((ends_size l hT hx).1 em))
    exact c.coefficient l hT hb (h x hx) ha hk cost
  refine (sum_le_sum one).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left w (by positivity : 0 ≤ 6*exp r)).trans ?_
  unfold plane
  exact le_of_eq (by ring)

/-- No loss depending on the volume for a whole plane with overlapping
supports. The exponent can be taken arbitrarily small. -/
theorem plane_limit {D : ℕ → ℕ} (mono : StrictMono D) {β : ℕ → ℝ}
    (run : Tendsto (fun n => β n / log (D n:ℝ)) atTop (𝓝 slope))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ {L T : ℕ} [NeZero L] [NeZero T], 3 ≤ L → 2 ≤ T →
      ∀ (t : Fin T) (C : Site4 L T → Config4 L T → ℝ) (G : Config4 L T → ℝ),
      (∀ x ∈ slice L t, Observable (C x)) →
      (∀ x ∈ slice L t, ∀ e ∈ row L t, Blind e (C x)) →
      Observable G → (∀ e ∈ row L t, Blind e G) →
      ∑ x ∈ slice L t, pair (β n) (C x) (C x) ≤
        exp (ε * log (D n:ℝ)) * error (β n) (plane t C) G := by
  obtain ⟨k,a,ha,hk,w⟩ := subpower mono run 1 (d:=3) (by decide) hε
  filter_upwards [w] with n hn
  intro L T _ _ hL hT t C G obs blind hg out
  have hi := hn.2
  push_cast at hi
  exact (plane_cost hL hT hn.1 ha.le hk le_rfl C obs blind hg out).trans
    (mul_le_mul_of_nonneg_right hi (error_nonneg _ _ _))

end YMMassGap.Angular
