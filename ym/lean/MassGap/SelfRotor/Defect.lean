module

public import MassGap.SelfRotor.Diagonal

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Real Filter Topology MeasureTheory
open scoped RealInnerProductSpace
namespace YMMassGap.SelfRotor

theorem reflect {A : Type*} [Finite A] (lost count : A → ℝ)
    (step : A → A → Prop) (price : ℝ)
    (mirror : ∀ a b, step a b → ∃ c, count b + count c = 2*count a ∧
      2*lost a ≤ lost b + lost c)
    (spread : ∀ a, ∃ d, Relation.ReflTransGen step a d ∧ lost d ≤ price*count d)
    (x : A) : lost x ≤ price*count x := by
  let f (z : A) := lost z - price*count z
  let _ : Nonempty A := ⟨x⟩
  obtain ⟨a,ha⟩ := Finite.exists_max f
  obtain ⟨d,hd,hu⟩ := spread a
  have move : ∀ z, Relation.ReflTransGen step a z → f a ≤ f z := by
    intro z path
    induction path with
    | refl => exact le_rfl
    | @tail b c _ h ih =>
      obtain ⟨e,he,hce⟩ := mirror b c h
      have ht : 2*f b ≤ f c + f e := by
        unfold f
        linarith only [hce,congrArg (price*·) he]
      linarith only [ha e,ht,ih]
  exact sub_nonpos.mp ((ha x).trans ((move d hd).trans (sub_nonpos.mpr hu)))

theorem zero_temp {f g h : ℕ → ℝ} {a b c : ℝ}
    (hf : Tendsto f atTop (𝓝 a)) (hg : Tendsto g atTop (𝓝 b))
    (hh : Tendsto h atTop (𝓝 c)) (hs : ∀ n, 2*f n ≤ g n+h n) :
    2*a ≤ b+c :=
  le_of_tendsto_of_tendsto (hf.const_mul _) (hg.add hh) (Eventually.of_forall hs)

theorem deletion {b v K E D p n z : ℝ} (hz : 0 ≤ z)
    (trial : D*z ≤ E*z+K-b*v) (loss : E-D ≤ p*n) :
    b*v ≤ K+p*n*z := by
  linarith only [trial,mul_le_mul_of_nonneg_right loss hz]

theorem weight_rate {G s v K g L z r : ℝ}
    (hs : 0 ≤ s) (hG : 0 < G) (ht : G*s ≤ 1) (hv : 0 ≤ v)
    (form : G^2*v ≤ K+L*z) (grad : g ≤ 8*v)
    (heat : r = 2*(-K+G^2/4*v+(G^2*s/4)^2*g)) :
    r ≤ 2*L*z := by
  have h₁ := mul_le_mul_of_nonneg_left grad (sq_nonneg (G^2*s/4))
  have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ht 2)
    (show 0 ≤ G^2*v by positivity)
  nlinarith only [form,heat,h₁,h₂,show 0 ≤ G^2*v by positivity]

theorem weighted_heat {u L : ℝ} (hu : 0 ≤ u) {z r : ℝ → ℝ}
    (hc : ContinuousOn z (Icc 0 u))
    (hd : ∀ s ∈ Ioo 0 u, HasDerivAt z (r s) s)
    (hr : ∀ s ∈ Ioo 0 u, r s ≤ 2*L*z s) :
    z u ≤ exp (2*L*u)*z 0 := by
  let f (s : ℝ) := exp (-2*L*s)*z s
  have hm : AntitoneOn f (Icc 0 u) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 u)
      ((show ContinuousOn (fun s : ℝ => exp (-2*L*s)) (Icc 0 u) by fun_prop).mul hc)
      (f' := fun s => exp (-2*L*s)*(-2*L)*z s + exp (-2*L*s)*r s)
    · rw [interior_Icc]
      intro s hs
      have h : HasDerivAt (fun t => -2*L*t) (-2*L) s := by
        simpa using (hasDerivAt_id' s).const_mul (-2*L)
      exact (h.exp.mul (hd s hs)).hasDerivWithinAt
    · rw [interior_Icc]
      intro s hs
      nlinarith only [mul_le_mul_of_nonneg_left (hr s hs) (exp_pos (-2*L*s)).le]
  have h := hm (left_mem_Icc.mpr hu) (right_mem_Icc.mpr hu) hu
  simp only [f,mul_zero,exp_zero,inv_one,one_mul,neg_mul,exp_neg] at h
  exact (inv_mul_le_iff₀ (exp_pos _)).mp h

theorem defects {G C n d E m : ℝ} (hG : 0 < G)
    {z r : ℝ → ℝ} (hc : ContinuousOn z (Icc 0 (1/G)))
    (hd : ∀ s ∈ Ioo 0 (1/G), HasDerivAt z (r s) s)
    (hr : ∀ s ∈ Ioo 0 (1/G), r s ≤ 2*(C*G*n)*z s)
    (init : z 0 ≤ exp (2*E/G)) (marked : exp (G*d*n/2)*m ≤ z (1/G)) :
    m ≤ exp (2*E/G + (2*C-G*d/2)*n) := by
  have hh := weighted_heat (by positivity) hc hd hr
  have hu := marked.trans (hh.trans (mul_le_mul_of_nonneg_left init (exp_pos _).le))
  apply le_of_mul_le_mul_left _ (exp_pos (G*d*n/2))
  rw [← exp_add] at hu ⊢
  exact hu.trans_eq (by congr 1; field_simp; ring)

theorem clusters {C G E d M D n p : ℝ}
    (union : p ≤ exp M * exp (D*n) * exp (2*E/G+(2*C-G*d/2)*n)) :
    p ≤ exp (M+2*E/G-(G*d/2-2*C-D)*n) := by
  rw [← exp_add,← exp_add] at union
  exact union.trans_eq (by congr 1; ring)

theorem cutoff {A C G E d M D n p : ℝ} (hG : 0 < G) (hn : 0 ≤ n)
    (hE : E ≤ G) (hv : M ≤ A*G) (hs : 2*C+D ≤ G*d/4)
    (size : 4*(A+1) ≤ d*n)
    (union : p ≤ exp M * exp (D*n) * exp (2*E/G+(2*C-G*d/2)*n)) :
    p ≤ exp (2-G) := by
  refine (clusters union).trans (exp_le_exp.mpr ?_)
  have he : 2*E/G ≤ 2 := (div_le_iff₀ hG).mpr (by linarith)
  nlinarith only [he,hv,mul_le_mul_of_nonneg_right hs hn,
    mul_le_mul_of_nonneg_left size hG.le]

end YMMassGap.SelfRotor
