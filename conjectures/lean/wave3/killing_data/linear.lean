module
public import wave3.killing_data.seed
@[expose] public section
noncomputable section
namespace Wave3.KID
open Matrix Filter Topology Set
open scoped ContDiff
set_option maxHeartbeats 2000000

/-- Reassemble each functional on the ten-dimensional lapse-shift state. -/
def Row (f : State → ℝ) : Prop := ∀ w : State, (∑ i, f (Pi.single i 1)*w i) = f w

namespace Row
variable {f g : State → ℝ}
lemma coord (j : Fin 10) : Row (fun w => w j) := by
  intro w
  simp [Pi.single_apply,ite_mul]
lemma add (hf : Row f) (hg : Row g) : Row (fun w => f w + g w) := by
  intro w
  simp only [add_mul,Finset.sum_add_distrib,hf w,hg w]
lemma sub (hf : Row f) (hg : Row g) : Row (fun w => f w - g w) := by
  intro w
  simp only [sub_mul,Finset.sum_sub_distrib,hf w,hg w]
lemma neg (hf : Row f) : Row (fun w => -f w) := by
  intro w
  simp only [neg_mul,Finset.sum_neg_distrib,hf w]
lemma mul (c : ℝ) (hf : Row f) : Row (fun w => f w * c) := by
  intro w
  conv_rhs => dsimp; rw [←hf w,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intros
  ring
lemma left (c : ℝ) (hf : Row f) : Row (fun w => c * f w) := by
  intro w
  simp only [mul_assoc,←Finset.mul_sum,hf w]
lemma sum (g : I → State → ℝ) (h : ∀ i, Row (g i)) : Row (fun w => ∑ i, g i w) := by
  intro w
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => h i w
lemma rot (i j : I) : Row (fun w => F w i j) := by
  intro w
  fin_cases i <;> fin_cases j <;> simp [F,Pi.single_apply,ite_mul,neg_mul,Finset.sum_neg_distrib]
lemma shift (i : I) : Row (fun w => X w i) := coord _
lemma grad (i : I) : Row (fun w => P w i) := coord _
lemma deriv (z : Data) (i j : I) : Row (fun w => A z w i j) :=
  (rot i j).sub (mul _ (coord _))
lemma lapse (Λ : ℝ) (z : Data) (i j : I) : Row (fun w => Hess Λ z w i j) :=
  (mul _ (coord 0)).sub (sum (fun l w => X w l*B z l i j + A z w i l*K z l j +
    A z w j l*K z i l) (fun l => ((mul _ (shift l)).add (mul _ (deriv z i l))).add
      (mul _ (deriv z j l))))
lemma second (Λ : ℝ) (z : Data) (a b i j : I) : Row (fun w => DDNK Λ z w a b i j) := by
  unfold DDNK
  repeat' first | apply lapse | apply grad | apply coord | apply mul | apply add
lemma first (z : Data) (a i j : I) : Row (fun w => NK z w a i j) :=
  (mul _ (grad a)).add (mul _ (coord 0))
lemma connection (z : Data) (j a l : I) : Row (fun w => C z w j a l) :=
  (((first z j a l).add (first z a j l)).sub (first z l j a)).neg

lemma lie_row (Λ : ℝ) (z : Data) (i j : I) : Row (fun w => lie Λ z w i j) := by
  unfold lie
  apply sum
  intro l
  repeat' first | apply second | apply deriv | apply shift | apply mul | apply sub | apply add

lemma curl_row (Λ : ℝ) (z : Data) (a i j : I) : Row (fun w => curl Λ z w a i j) := by
  unfold curl
  apply sub
  · apply sum
    intro l
    repeat' first | apply connection | apply deriv | apply grad | apply shift | apply mul | apply left | apply sub | apply add
  · repeat' first | apply grad | apply coord | apply mul | apply sub | apply add
end Row

def stack (Λ : ℝ) (z : Data) : Matrix (Fin 10) (Fin 10) ℝ :=
  Matrix.of fun i j => test Λ z (Pi.single j 1) i

lemma action (Λ : ℝ) (z : Data) (w : State) : stack Λ z *ᵥ w = test Λ z w := by
  funext i
  have h : Row (fun v => test Λ z v i) := by
    fin_cases i <;> simp only [test,Fin.isValue]
      <;> first | apply Row.lie_row | apply Row.curl_row
  exact h w

lemma test_zero {Λ : ℝ} {z : Data} {w : State} (h : Compatible Λ z w) :
    test Λ z w = 0 := by
  funext i
  fin_cases i <;> simp [test,h.1,h.2]
end Wave3.KID
