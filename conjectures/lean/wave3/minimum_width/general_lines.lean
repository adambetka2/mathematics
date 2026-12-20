module
public import wave3.minimum_width.general_support
@[expose] public section
noncomputable section
namespace Wave3.Width.General
open HigherOrderPDE.Waring.Cone (Plane e v)
open scoped ContDiff
open Filter Topology Finset

def S (b : V) := ∑ i, (b i)^2
def proj (b : V) (i j : Fin 5) := b i * b j / S b

lemma snz {b : V} (h : b ≠ 0) : S b ≠ 0 := by
  obtain ⟨i,hi⟩ : ∃ i, b i ≠ 0 := by
    by_contra! h'
    exact h (funext h')
  exact ne_of_gt ((sq_pos_of_ne_zero hi).trans_le
    (single_le_sum (f:=fun i => (b i)^2) (fun _ _ => sq_nonneg _) (mem_univ i)))

lemma stationary {b : ℝ → V} {c : V} {y : ℝ} (d : HasDerivAt b c y)
    (h : b y ≠ 0) (m : ∀ i j, b y i * c j - c i * b y j = 0) (i j : Fin 5) :
    HasDerivAt (fun t => proj (b t) i j) 0 y := by
  have ds := HasDerivAt.fun_sum (u:=univ) fun k _ => (hasDerivAt_pi.mp d k).pow 2
  have dd := ((hasDerivAt_pi.mp d i).fun_mul (hasDerivAt_pi.mp d j)).div ds (snz h)
  convert dd using 1
  · rfl
  · symm
    apply div_eq_zero_iff.mpr
    left
    simp only [Pi.pow_apply,mul_sum,←sum_sub_distrib]
    apply sum_eq_zero
    intro k _
    norm_num
    linear_combination -b y j * b y k * m i k - b y i * b y k * m j k

variable {H : Plane → V}
lemma project (hs : ContDiff ℝ ∞ H) (h : Realizes H) (hp : NullPlane H)
    (x y : ℝ) (i j : Fin 5) : proj (B H (x,y)) i j = proj (B H (x,0)) i j := by
  have d (t : ℝ) := stationary (dy (smoothB hs) x t) (nonvanish hs h (x,t)).1
    (parallel hs h hp (x,t)) i j
  exact is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) y 0

def param (H : Plane → V) (z : Plane) :=
  (∑ j, (H z j - H (z.1,0) j) * B H (z.1,0) j) / S (B H (z.1,0))

lemma smoothparam (hs : ContDiff ℝ ∞ H) (h : Realizes H) :
    ContDiff ℝ ∞ (param H) := by
  have hb := smoothB hs
  unfold param S
  apply ContDiff.div
  · fun_prop
  · fun_prop
  · exact fun z => snz (nonvanish hs h (z.1,0)).1

lemma affine (hs : ContDiff ℝ ∞ H) (h : Realizes H) (hp : NullPlane H) :
    H = parametrized (fun x => H (x,0)) (fun x => B H (x,0)) (param H) := by
  funext ⟨x,y⟩ i
  let f (t : ℝ) := H (x,t) i - ∑ j, (H (x,t) j - H (x,0) j) * proj (B H (x,0)) i j
  have df (t : ℝ) : HasDerivAt f 0 t := by
    have d := hasDerivAt_pi.mp (dy hs x t)
    have dd := (d i).sub (HasDerivAt.fun_sum (u:=univ) fun j _ =>
      ((d j).sub_const (H (x,0) j)).mul_const (proj (B H (x,0)) i j))
    convert dd using 1
    · symm
      apply sub_eq_zero.mpr
      simp only [←project hs h hp x t i]
      simp only [proj, ←mul_div_assoc, ←sum_div]
      apply (eq_div_iff (snz (nonvanish hs h (x,t)).1)).mpr
      unfold S
      rw [mul_sum]
      apply sum_congr rfl
      intros
      ring
  have eq := is_const_of_deriv_eq_zero (fun t => (df t).differentiableAt)
    (fun t => (df t).deriv) y 0
  simp only [f,sub_self,zero_mul,sum_const_zero,sub_zero] at eq
  simp only [parametrized,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [←eq]
  suffices (∑ j, (H (x,y) j - H (x,0) j) * proj (B H (x,0)) i j) =
      param H (x,y) * B H (x,0) i by linarith
  simp only [proj,param,←mul_div_assoc,←sum_div,div_mul_eq_mul_div,sum_mul]
  congr 1
  apply sum_congr rfl
  intros
  ring

theorem obstruction : Obstruction := by
  intro H hs h hp
  have hd : ContDiff ℝ ∞ (fun x : ℝ => H (x,0)) := by fun_prop
  have hb := smoothB hs
  have hz : ContDiff ℝ ∞ (fun x : ℝ => B H (x,0)) := by fun_prop
  apply no_lines hd hz (smoothparam hs h)
  rw [←affine hs h hp]
  exact h
end Wave3.Width.General
