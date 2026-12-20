module
public import wave3.higher_freeness.oscillator

@[expose] public section
noncomputable section
namespace Wave3.HigherFreeness
open scoped ContDiff
open Real

structure SmoothRow (f : ℝ × ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  periodX : ∀ x y, f (x+2*π,y) = f (x,y)
  periodY : ∀ x y, f (x,y+2*π) = f (x,y)

def jet (f : ℝ × ℝ → ℝ) (p q : ℕ) (x y : ℝ) : ℝ :=
  iteratedDeriv p (fun u => iteratedDeriv q (fun v => f (u,v)) y) x

def axisX (f : ℝ → ℝ) (z : ℝ × ℝ) := f z.1
def axisY (f : ℝ → ℝ) (z : ℝ × ℝ) := f z.2
theorem Osc.axisX_ok {f : ℝ → ℝ} (hf : Osc f) : SmoothRow (axisX f) :=
  ⟨hf.smooth.comp contDiff_fst,fun x _ => hf.periodic x,fun _ _ => rfl⟩
theorem Osc.axisY_ok {f : ℝ → ℝ} (hf : Osc f) : SmoothRow (axisY f) :=
  ⟨hf.smooth.comp contDiff_snd,fun _ _ => rfl,fun _ y => hf.periodic y⟩

theorem jet_axisX (f : ℝ → ℝ) (p q : ℕ) (x y : ℝ) :
    jet (axisX f) p q x y = if q = 0 then iteratedDeriv p f x else 0 := by
  by_cases h : q = 0 <;> simp [jet,axisX,iteratedDeriv_const,h]

theorem jet_axisY (f : ℝ → ℝ) (p q : ℕ) (x y : ℝ) :
    jet (axisY f) p q x y = if p = 0 then iteratedDeriv q f y else 0 :=
  iteratedDeriv_const (n := p) (x := x) (c := iteratedDeriv q f y)

def cosRow (u v : ℕ) (z : ℝ × ℝ) := cos (u*z.1+v*z.2)
def sinRow (u v : ℕ) (z : ℝ × ℝ) := sin (u*z.1+v*z.2)

private theorem row_ok {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : Function.Periodic f (2*π)) (u v : ℕ) :
    SmoothRow (fun z => f (u*z.1+v*z.2)) := by
  constructor
  · fun_prop
  · intro x y
    rw [show (u:ℝ)*(x+2*π)+v*y = (u*x+v*y)+u*(2*π) by ring]
    exact hp.nat_mul u _
  · intro x y
    rw [show (u:ℝ)*x+v*(y+2*π) = (u*x+v*y)+v*(2*π) by ring]
    exact hp.nat_mul v _

theorem cosRow_ok (u v : ℕ) : SmoothRow (cosRow u v) :=
  row_ok contDiff_cos cos_periodic u v

theorem sinRow_ok (u v : ℕ) : SmoothRow (sinRow u v) :=
  row_ok contDiff_sin sin_periodic u v

private theorem affine {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (a b : ℝ) (s : ℕ) (t : ℝ) :
    iteratedDeriv s (fun z => f (a*z+b)) t = a^s * iteratedDeriv s f (a*t+b) := by
  induction s generalizing f with
  | zero => simp
  | succ s ih =>
    have e : deriv (fun z => f (a*z+b)) = fun z => a * deriv f (a*z+b) := by
      funext z
      have h := ((hf.differentiable (by simp) _).hasDerivAt.comp z
        (((hasDerivAt_id' z).const_mul a).add_const b)).deriv
      simpa [Function.comp_def,mul_comm] using h
    rw [iteratedDeriv_succ',e,iteratedDeriv_const_mul_field,ih
      (contDiff_infty_iff_deriv.mp hf).2,iteratedDeriv_succ',pow_succ]
    ring

theorem jet_phase {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (u v : ℝ) (p q : ℕ) (x y : ℝ) :
    jet (fun z => f (u*z.1+v*z.2)) p q x y =
      (u^p*v^q) * iteratedDeriv (p+q) f (u*x+v*y) := by
  have he (z : ℝ) :
      iteratedDeriv q (fun t => f (u*z+v*t)) y = v^q * iteratedDeriv q f (u*z+v*y) := by
    simpa only [add_comm (v*_)] using affine hf v (u*z) q y
  have e : iteratedDeriv (p+q) f = iteratedDeriv p (iteratedDeriv q f) := by
    simp only [iteratedDeriv_eq_iterate,Function.iterate_add_apply]
  simp only [jet,he,iteratedDeriv_const_mul_field]
  have hs (r : ℕ) : ContDiff ℝ ∞ (iteratedDeriv r f) := by
    induction r with
    | zero => simpa
    | succ r ihr => rw [iteratedDeriv_succ]; exact (contDiff_infty_iff_deriv.mp ihr).2
  rw [affine (hs q),e]
  ring

private theorem rotation (n : ℕ) (t a : ℝ) :
    (cos t * (a * iteratedDeriv n cos t) + sin t * (a * iteratedDeriv n sin t) =
       if Even n then (-1:ℝ)^(n/2) * a else 0) ∧
    (-sin t * (a * iteratedDeriv n cos t) + cos t * (a * iteratedDeriv n sin t) =
       if Odd n then (-1:ℝ)^(n/2) * a else 0) := by
  obtain ⟨k,h|h⟩ := Nat.even_or_odd' n
  · rw [h,Real.iteratedDeriv_even_cos,Real.iteratedDeriv_even_sin]
    simp only [Pi.mul_apply,Pi.pow_apply,Pi.neg_apply,Pi.one_apply]
    rw [ite_eq_left (by exact even_two_mul k),ite_eq_right (by simp),show 2*k/2=k by omega]
    constructor
    · calc
        _ = (cos t ^ 2 + sin t ^ 2) * ((-1:ℝ)^k * a) := by ring
        _ = _ := by rw [Real.cos_sq_add_sin_sq,one_mul]
    · ring
  · rw [h,Real.iteratedDeriv_odd_cos,Real.iteratedDeriv_odd_sin]
    simp only [Pi.mul_apply,Pi.pow_apply,Pi.neg_apply,Pi.one_apply]
    rw [ite_eq_right (by simp),ite_eq_left (by exact ⟨k,rfl⟩),show (2*k+1)/2=k by omega]
    constructor
    · ring
    · calc
        _ = (cos t ^ 2 + sin t ^ 2) * ((-1:ℝ)^k * a) := by ring
        _ = _ := by rw [Real.cos_sq_add_sin_sq,one_mul]

theorem rotate_even (u v p q : ℕ) (x y : ℝ) :
    cosRow u v (x,y) * jet (cosRow u v) p q x y + sinRow u v (x,y) * jet (sinRow u v) p q x y =
      if Even (p+q) then (-1:ℝ)^((p+q)/2) * ((u:ℝ)^p * (v:ℝ)^q) else 0 := by
  unfold cosRow sinRow
  rw [jet_phase contDiff_cos,jet_phase contDiff_sin]
  exact (rotation (p+q) (u*x+v*y) ((u:ℝ)^p * (v:ℝ)^q)).1

theorem rotate_odd (u v p q : ℕ) (x y : ℝ) :
    -sinRow u v (x,y) * jet (cosRow u v) p q x y + cosRow u v (x,y) * jet (sinRow u v) p q x y =
      if Odd (p+q) then (-1:ℝ)^((p+q)/2) * ((u:ℝ)^p * (v:ℝ)^q) else 0 := by
  unfold cosRow sinRow
  rw [jet_phase contDiff_cos,jet_phase contDiff_sin]
  exact (rotation (p+q) (u*x+v*y) ((u:ℝ)^p * (v:ℝ)^q)).2
end Wave3.HigherFreeness
