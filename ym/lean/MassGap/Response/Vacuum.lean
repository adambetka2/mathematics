module

public import MassGap.Response.Signs

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Real Filter Topology
namespace YMMassGap.Response

variable {G : Type*} [Group G]

def reverseMirror (x z y : G) := z*y⁻¹*x

theorem inverse_mirrors (x y z : G) :
    reverseMirror x z (Feedback.mirror x z y) = y ∧
    Feedback.mirror x z (reverseMirror x z y) = y := by
  simp [reverseMirror,Feedback.mirror,mul_inv_rev,mul_assoc]

theorem two_orders (x u v : G) :
    Feedback.mirror x (x*u*v) (x*u) = x*v ∧
    reverseMirror x (x*u*v) (x*u) = x*(u*v*u⁻¹) := by
  simp [reverseMirror,Feedback.mirror,mul_inv_rev,mul_assoc]

theorem jets (a b : ℝ) :
    ((-a-b)/2)^2 + ((-a+b)/2)^2 = (a^2+b^2)/2 ∧
    ((-a+b)/2)^2 = (a-b)^2/4 := by
  constructor <;> ring

theorem su2_alternating (x y z : ℝ) :
    (x^2+(-x)^2+y^2+(-y)^2+z^2+(-z)^2)/4 = (x^2+y^2+z^2)/2 := by ring

theorem free_cancellation {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {l y v r : H} {d a b : ℝ} (hl : ‖l‖^2 = d) (hy : ‖y‖^2 = d)
    (hv : ‖v‖^2 = d) (hr : ‖r‖^2 = d)
    (h₁ : inner ℝ y l = a) (h₂ : inner ℝ y r = a)
    (h₃ : inner ℝ v l = a) (h₄ : inner ℝ v r = a)
    (he : inner ℝ y v = b) (hf : inner ℝ l r = b) :
    ‖y + v - (l+r)‖^2/4 = d - 2*a + b := by
  rw [norm_sub_sq_real,norm_add_sq_real,norm_add_sq_real,inner_add_left,
    inner_add_right,inner_add_right,h₁,h₂,h₃,h₄,he,hf,hl,hr,hy,hv]
  ring

theorem conjugate {κ f t g d p v e : ℝ} (h : -κ*(t+g)+v = e) :
    -κ*(d+2*p+f*(t+g)) + (v-e)*f = -κ*(d+2*p) := by
  linarith only [congrArg (fun z => z*f) h]

theorem differentiated {κ : ℝ} {d g V : ℝ → ℝ} {t a b p : ℝ}
    (hd : HasDerivAt d a t) (hg : HasDerivAt g (2*b) t) (hv : HasDerivAt V p t)
    (h : HasDerivAt (fun r => -κ*(d r+g r)+V r) 0 t) :
    κ*(a+2*b) = p := by
  have he := h.unique (((hd.add hg).const_mul (-κ)).add hv)
  linarith only [he]

def quadratic (d a b h : ℝ) := d - h*a + h^2*b/2

theorem second_moment {c : ℝ → ℝ} {a b : ℝ}
    (hc : Tendsto (fun h => (c h - quadratic (c 0) a b h)/h^2) (𝓝[>] (0:ℝ)) (𝓝 0)) :
    Tendsto (fun h => (c 0-2*c h+c (2*h))/h^2) (𝓝[>] (0:ℝ)) (𝓝 b) := by
  have hp : ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < h := self_mem_nhdsWithin
  have hz : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h₂ : Tendsto (fun h : ℝ => 2*h) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using hz.const_mul 2,
      hp.mono fun _ hh => mul_pos (by norm_num) hh⟩
  have hr := (((hc.comp h₂).const_mul 4).sub (hc.const_mul 2)).const_add b
  simp only [mul_zero,sub_zero,add_zero] at hr
  apply hr.congr'
  filter_upwards [hp] with h hh
  dsimp only [Function.comp_def,quadratic]
  field_simp
  ring

def excess (c S A : ℝ → ℝ) (h : ℝ) :=
  (c 0 - 2*c h + c (2*h) - (S h + A h)/4)/h^2

theorem measured_curvature {c S A : ℝ → ℝ} {a b κ H R L : ℝ}
    (hc : Tendsto (fun h => (c h - quadratic (c 0) a b h)/h^2) (𝓝[>] (0:ℝ)) (𝓝 0))
    (hs : Tendsto (fun h => S h/(4*h^2)) (𝓝[>] (0:ℝ)) (𝓝 (κ^2*H)))
    (ha : Tendsto (fun h => A h/(4*h^2)) (𝓝[>] (0:ℝ)) (𝓝 (κ^2*R)))
    (bochner : b = κ^2*(H+R-2*L)) :
    Tendsto (excess c S A) (𝓝[>] (0:ℝ)) (𝓝 (-2*κ^2*L)) := by
  have he := (second_moment hc).sub (hs.add ha)
  rw [show b-(κ^2*H+κ^2*R) = -2*κ^2*L by rw [bochner]; ring] at he
  apply he.congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hp : 0 < h := hh
  unfold excess
  field_simp

end YMMassGap.Response
