module

public import MassGap.Bending.Square

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Real Filter Topology
namespace YMMassGap.Bending.Hankel

def minor (a b c : ℝ) : Prop := 0 ≤ a ∧ 0 ≤ c ∧ b^2 ≤ a*c

theorem minor.mul {a b c x y z : ℝ} (h : minor a b c) (k : minor x y z) :
    minor (a*x) (b*y) (c*z) := by
  refine ⟨mul_nonneg h.1 k.1,mul_nonneg h.2.1 k.2.1,?_⟩
  rw [mul_pow,mul_mul_mul_comm a x c z]
  exact mul_le_mul h.2.2 k.2.2 (sq_nonneg _) (mul_nonneg h.1 h.2.1)

theorem minor.form {a b c : ℝ} (h : minor a b c) (x y : ℝ) :
    0 ≤ a*x^2+2*b*x*y+c*y^2 := by
  have hh : 0 ≤ a*x^2+c*y^2 := add_nonneg (mul_nonneg h.1 (sq_nonneg _))
    (mul_nonneg h.2.1 (sq_nonneg _))
  have hl : (2*b*x*y)^2 ≤ (a*x^2+c*y^2)^2 := by
    linarith only [sq_nonneg (a*x^2-c*y^2),
      mul_le_mul_of_nonneg_right h.2.2 (sq_nonneg (x*y))]
  nlinarith only [hh,hl]

theorem minor.exponential {a b c : ℝ} (h : minor a b c) (x y : ℝ) :
    0 ≤ (exp a-1)*x^2+2*(exp b-1)*x*y+(exp c-1)*y^2 := by
  let f := fun t : ℝ => (exp (t*a)-1)*x^2+2*(exp (t*b)-1)*x*y+(exp (t*c)-1)*y^2
  have hd (t : ℝ) : HasDerivAt f
      (a*exp (t*a)*x^2 + 2*(b*exp (t*b))*x*y + c*exp (t*c)*y^2) t := by
    have d (r : ℝ) := (((hasDerivAt_id' t).mul_const r).exp.sub_const 1)
    convert ((((d a).mul_const (x^2)).add ((((d b).const_mul 2).mul_const x).mul_const y)).add
      ((d c).mul_const (y^2))) using 1
    ring
  have hm : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _) (fun t _ => (hd t).continuousAt.continuousWithinAt)
    · exact fun t _ => (hd t).differentiableAt.differentiableWithinAt
    intro t ht
    have hp : 0 ≤ t := interior_subset ht
    rw [(hd t).deriv]
    have he : minor (exp (t*a)) (exp (t*b)) (exp (t*c)) := by
      refine ⟨(exp_pos _).le,(exp_pos _).le,?_⟩
      rw [pow_two,← exp_add,← exp_add,exp_le_exp]
      linarith only [mul_le_mul_of_nonneg_left (h.form 1 (-1)) hp]
    exact (h.mul he).form x y
  simpa [f] using hm (show (0:ℝ) ≤ 0 from le_rfl) (show (0:ℝ) ≤ 1 by norm_num) zero_le_one

def gap (x h : ℝ) := 2*√(x+h)-√x-√(x+2*h)

theorem concave {x h : ℝ} (hx : 0 < x) (hh : 0 ≤ h) :
    √x+√(x+2*h) ≤ 2*√(x+h) := by
  have h₀ := Real.sq_sqrt hx.le
  have h₁ := Real.sq_sqrt (show 0 ≤ x+h by positivity)
  have h₂ := Real.sq_sqrt (show 0 ≤ x+2*h by positivity)
  have h₃ : (√x+√(x+2*h))^2 ≤ (2*√(x+h))^2 := by
    linarith only [h₀,h₁,h₂,sq_nonneg (√x-√(x+2*h))]
  exact (sq_le_sq₀ (by positivity) (by positivity)).mp h₃

theorem reciprocal {x y h : ℝ} (hx : 0 < x) (hy : 0 < y) (hh : 0 ≤ h) :
    minor (1/(√x+√y)) (1/(√(x+h)+√(y+h))) (1/(√(x+2*h)+√(y+2*h))) := by
  refine ⟨by positivity,by positivity,?_⟩
  rw [div_pow,one_pow,div_mul_div_comm,one_mul]
  apply one_div_le_one_div_of_le (by positivity)
  have h₀ := concave hx hh
  have h₁ := concave hy hh
  have h₂ := pow_le_pow_left₀ (show 0 ≤ √x+√(x+2*h)+(√y+√(y+2*h)) by positivity) (add_le_add h₀ h₁) 2
  linarith only [h₂,sq_nonneg ((√x+√y)-(√(x+2*h)+√(y+2*h)))]

theorem gap_eq {x h : ℝ} (hx : 0 < x) (hh : 0 ≤ h) :
    gap x h = 2*h^2*(1/(√x+√(x+h)))*(1/(√(x+h)+√(x+2*h)))*(1/(√x+√(x+2*h))) := by
  have h₀ := Real.sq_sqrt hx.le
  have h₁ := Real.sq_sqrt (show 0 ≤ x+h by positivity)
  have h₂ := Real.sq_sqrt (show 0 ≤ x+2*h by positivity)
  have hu : gap x h = h/(√x+√(x+h))-h/(√(x+h)+√(x+2*h)) := by
    rw [show h/(√x+√(x+h)) = √(x+h)-√x by rw [div_eq_iff (by positivity)];linarith,
      show h/(√(x+h)+√(x+2*h)) = √(x+2*h)-√(x+h) by rw [div_eq_iff (by positivity)];linarith]
    unfold gap
    ring
  rw [hu]
  field_simp
  rw [mul_comm h (2:ℝ)]
  linarith only [congrArg (fun r => h*r) h₀,congrArg (fun r => h*r) h₂]

theorem differences {x h : ℝ} (hx : 0 < x) (hh : 0 ≤ h) :
    minor (gap x h) (gap (x+h) h) (gap (x+2*h) h) := by
  have ht : minor (2*h^2) (2*h^2) (2*h^2) := ⟨by positivity,by positivity,by rw [pow_two]⟩
  have h₀ : 0 < x+h := by positivity
  have h₁ : 0 < x+2*h := by positivity
  have hu := ((ht.mul (reciprocal hx h₀ hh)).mul (reciprocal h₀ h₁ hh)).mul (reciprocal hx h₁ hh)
  rw [gap_eq hx hh,gap_eq h₀ hh,gap_eq h₁ hh]
  simpa only [show x+2*h+h = x+h+2*h by ring] using hu

theorem shift {a b c : ℝ} (h : minor a b c) :
    minor a (a+b) (a+2*b+c) := by
  refine ⟨h.1,by simpa using h.form 1 1,?_⟩
  linarith only [h.2.2]

def form (a b c v₀ v₁ v₂ v₃ v₄ : ℝ) : ℝ :=
  a^2*v₀+2*a*b*v₁+(b^2+2*a*c)*v₂+2*b*c*v₃+c^2*v₄

theorem exp_form (a b c x y z u v : ℝ)
    (h : minor (z+x-2*y) (u+x-y-z) (v+x-2*z)) :
    0 ≤ form a b c (exp x) (exp y) (exp z) (exp u) (exp v) := by
  have he := h.exponential (b*exp y) (c*exp z)
  have heq : exp x*form a b c (exp x) (exp y) (exp z) (exp u) (exp v) =
      (a*exp x+b*exp y+c*exp z)^2 +
      ((exp (z+x-2*y)-1)*(b*exp y)^2+2*(exp (u+x-y-z)-1)*(b*exp y)*(c*exp z)+
        (exp (v+x-2*z)-1)*(c*exp z)^2) := by
    have h₀ : exp (z+x-2*y)*exp y*exp y = exp x*exp z := by
      rw [← exp_add,← exp_add,← exp_add];congr 1;ring
    have h₁ : exp (u+x-y-z)*exp y*exp z = exp x*exp u := by
      rw [← exp_add,← exp_add,← exp_add];congr 1;ring
    have h₂ : exp (v+x-2*z)*exp z*exp z = exp x*exp v := by
      rw [← exp_add,← exp_add,← exp_add];congr 1;ring
    unfold form
    linarith only [congrArg (fun r => b^2*r) h₀,congrArg (fun r => b*c*r) h₁,
      congrArg (fun r => c^2*r) h₂]
  exact nonneg_of_mul_nonneg_right (heq.symm ▸ add_nonneg (sq_nonneg _) he) (exp_pos x)

def atom (E x : ℝ) := exp (-√x*E)

theorem atomic {E x h : ℝ} (he : 0 ≤ E) (hx : 0 < x) (hh : 0 ≤ h) (a b c : ℝ) :
    0 ≤ form a b c (atom E x) (atom E (x+h)) (atom E (x+2*h))
      (atom E (x+3*h)) (atom E (x+4*h)) := by
  apply exp_form
  have hs : minor E E E := ⟨he,he,by rw [pow_two]⟩
  have ht := hs.mul (shift (differences hx hh))
  unfold gap at ht
  rw [show x+h+h=x+2*h by ring,show x+h+2*h=x+3*h by ring,show x+2*h+h=x+3*h by ring,
      show x+2*h+2*h=x+4*h by ring] at ht
  convert ht using 1 <;> ring

def test (S : Spectrum) (t h a b c : ℝ) : ℝ :=
  form a b c (S.D t) (S.D (Square.r t h)) (S.D (Square.r t (2*h)))
    (S.D (Square.r t (3*h))) (S.D (Square.r t (4*h)))

theorem positive (S : Spectrum) {t h : ℝ} (ht : S.cut < t) (hh : 0 ≤ h) (a b c : ℝ) :
    0 ≤ test S t h a b c := by
  have hp := S.cut_nonneg.trans_lt ht
  have i₀ := (S.finite _ ht).const_mul (a^2)
  have i₁ := (S.finite _ (ht.trans_le (Square.near hh))).const_mul (2*a*b)
  have i₂ := (S.finite _ (ht.trans_le (Square.near (show 0 ≤ 2*h by positivity)))).const_mul (b^2+2*a*c)
  have i₃ := (S.finite _ (ht.trans_le (Square.near (show 0 ≤ 3*h by positivity)))).const_mul (2*b*c)
  have i₄ := (S.finite _ (ht.trans_le (Square.near (show 0 ≤ 4*h by positivity)))).const_mul (c^2)
  unfold test form Spectrum.D
  rw [← integral_const_mul,← integral_const_mul,← integral_const_mul,← integral_const_mul,
    ← integral_const_mul,← integral_add' i₀ i₁,← integral_add' (i₀.add i₁) i₂,
    ← integral_add' ((i₀.add i₁).add i₂) i₃,← integral_add' (((i₀.add i₁).add i₂).add i₃) i₄]
  apply integral_nonneg_of_ae
  filter_upwards [S.lower] with E hE
  simpa only [form,atom,sqrt_sq hp.le,Square.r] using! atomic (S.nonneg.trans hE)
    (sq_pos_of_pos hp) hh a b c

end YMMassGap.Bending.Hankel
