module
public import wave3.local_embedding.statement
@[expose] public section
noncomputable section
namespace Wave3.Long
open Matrix
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def total : (n : ℕ) → (Fin n → ℤ) → ℤ
  | 0,_ => 0
  | n+1,f => f 0 + total n (fun i => f i.succ)
lemma total_eq (n : ℕ) (f : Fin n → ℤ) : total n f = ∑ i, f i := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,ih,Fin.sum_univ_succ]

variable {m n l : ℕ}
def check (A : Mat m n ℤ) (B : Mat n l ℤ) (i : Fin m) (j : Fin l) :=
  total n fun t => A i t * B t j

def test (f g : Fin m → Fin n → ℤ) := decide (∀ i j, f i j = g i j)
lemma valid {f g : Fin m → Fin n → ℤ} (h : test f g = true) : ∀ i j, f i j = g i j :=
  of_decide_eq_true h

lemma certify {A : Mat m n ℤ} {B : Mat n l ℤ} {C : Mat m l ℤ}
    (h : test (check A B) C = true) : A * B = C := by
  ext i j
  simpa only [check,total_eq,Matrix.mul_apply] using valid h i j

lemma cast_mul (A : Mat m n ℤ) (B : Mat n l ℤ) :
    cast (A * B) = cast A * cast B := Matrix.map_mul

lemma cast_one : cast (1 : Mat m m ℤ) = 1 := by
  ext i j
  simp [cast,Matrix.one_apply]

lemma cast_tr (A : Mat m n ℤ) : cast Aᵀ = (cast A)ᵀ := rfl
end Wave3.Long
