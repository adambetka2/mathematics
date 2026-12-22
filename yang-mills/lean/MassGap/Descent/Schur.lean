module

public import MassGap.Descent.Readout

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology Finset
namespace YMMassGap.Descent

def form {ι : Type*} [Fintype ι] (G : ι → ι → ℝ) (x : ι → ℝ) :=
  ∑ i, ∑ j, G i j * x i * x j

theorem weighted_pair {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (a x y : ℝ) :
    2*(a*x*y) ≤ |a| * v*(x^2/u) + |a| * u*(y^2/v) := by
  have h : 2*(a*x*y) ≤ 2*(|a| * |x| * |y|) := by
    simpa only [abs_mul] using mul_le_mul_of_nonneg_left
      (le_abs_self (a*x*y)) (show (0:ℝ) ≤ 2 by norm_num)
  refine h.trans ?_
  have hsq := mul_nonneg (abs_nonneg a) (sq_nonneg (v*|x|-u*|y|))
  rw [sub_sq,mul_pow,mul_pow,sq_abs,sq_abs] at hsq
  field_simp
  linarith only [hsq]

theorem schur {ι : Type*} [Fintype ι] (G : ι → ι → ℝ) (x h : ι → ℝ) {c : ℝ}
    (hs : ∀ i j, G i j = G j i) (hp : ∀ i, 0 < h i)
    (hr : ∀ i, ∑ j, |G i j| * h j ≤ c^2 * h i) :
    form G x ≤ c^2 * ∑ i, x i ^ 2 := by
  let L (i j : ι) := |G i j| * h j * (x i ^ 2 / h i)
  have he : ∑ i, ∑ j, L i j ≤ c^2 * ∑ i, x i ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    unfold L
    rw [← sum_mul]
    have hi := hp i
    refine (mul_le_mul_of_nonneg_right (hr i) (by positivity : 0 ≤ x i ^ 2 / h i)).trans ?_
    exact le_of_eq (by field_simp)
  have hu : 2 * form G x ≤ ∑ i, ∑ j, (L i j + L j i) := by
    unfold form
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    unfold L
    rw [hs j i]
    exact weighted_pair (hp i) (hp j) _ _ _
  simp only [sum_add_distrib] at hu
  have hc : ∑ i, ∑ j, L j i = ∑ i, ∑ j, L i j := sum_comm
  linarith only [hu,he,hc]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Frames (K : E →L[ℝ] E) where
  size : ℕ → ℕ
  G : ∀ n, Fin (size n) → Fin (size n) → ℝ
  symm : ∀ n i j, G n i j = G n j i
  coeff : ∀ n, E → Fin (size n) → ℝ
  input : ∀ x, Tendsto (fun n => ∑ i, (coeff n x i)^2) atTop (𝓝 (‖x‖^2))
  output : ∀ x, Tendsto (fun n => form (G n) (coeff n x)) atTop (𝓝 (‖K x‖^2))

namespace Frames
variable {K : E →L[ℝ] E} (D : Frames K)

def Rows (c : ℝ) : Prop :=
  ∀ᶠ n in atTop, ∃ h : Fin (D.size n) → ℝ, (∀ i, 0 < h i) ∧
    ∀ i, ∑ j, |D.G n i j| * h j ≤ c^2 * h i

theorem estimate {c : ℝ} (hc : 0 ≤ c) (h : D.Rows c) : ‖K‖ ≤ c := by
  apply K.opNorm_le_bound hc
  intro x
  have hx : ‖K x‖^2 ≤ c^2 * ‖x‖^2 := by
    apply le_of_tendsto_of_tendsto (D.output x) ((D.input x).const_mul (c^2))
    filter_upwards [h] with n hn
    obtain ⟨w,hw,hr⟩ := hn
    exact schur _ _ _ (D.symm n) hw hr
  exact le_of_sq_le_sq (by rwa [mul_pow]) (by positivity)

end Frames
end YMMassGap.Descent
