module

public import MinimumWidth.Powers.LinearSystem

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Wave3.Width.Powers

open PowerSeries Wave3.Width.CK

open Matrix

abbrev Slots (p : ℕ) := Fin (p+2)
abbrev Vec (p : ℕ) (R : Type) := Slots p → R

variable {p : ℕ} {R S : Type} [CommRing R] [CommRing S]

def moment (a b : Vec p R) (j k : ℕ) : R := ∑ i, a i ^ j * b i ^ k

def pair (a b : Vec p R) (j k : ℕ) (v : Vec p R) : R :=
  ∑ i, a i ^ j * b i ^ k * v i

def board (a b w : Vec p R) : Matrix (Slots p) (Slots p) R :=
  Matrix.of fun j i =>
    if (j : ℕ) < p then
      if j.val + 1 = p then w i else a i ^ j.val * b i ^ (p-1-j.val)
    else if j = i then 1 else 0

def basic (a b : Vec p R) := board a b (fun i => a i ^ (p-1))
def side (b d : Vec p R) (u : R) : Vec p R := fun i => u * (b i ^ (p-2) * d i)

lemma map_moment (r : R →+* S) (a b : Vec p R) (j k : ℕ) :
    r (moment a b j k) = moment (r ∘ a) (r ∘ b) j k := by
  simp only [moment, map_sum, map_mul, map_pow, Function.comp_apply]

lemma map_pair (r : R →+* S) (a b : Vec p R) (j k : ℕ) (v : Vec p R) :
    r (pair a b j k v) = pair (r ∘ a) (r ∘ b) j k (r ∘ v) := by
  simp only [pair, map_sum, map_mul, map_pow, Function.comp_apply]

lemma map_board (r : R →+* S) (a b w : Vec p R) :
    r.mapMatrix (board a b w) = board (r ∘ a) (r ∘ b) (r ∘ w) := by
  apply Matrix.ext
  intro i j
  simp [board, apply_ite r]

lemma map_basic (r : R →+* S) (a b : Vec p R) :
    r.mapMatrix (basic a b) = basic (r ∘ a) (r ∘ b) := by
  rw [basic, map_board]
  simp [basic, Function.comp_def]

lemma map_side (r : R →+* S) (b d : Vec p R) (u : R) :
    r ∘ side b d u = side (r ∘ b) (r ∘ d) (r u) := by
  funext i
  simp [side]

lemma basic_row (a b : Vec p R) (j i : Slots p) (hj : j.val < p) :
    basic a b j i = a i ^ j.val * b i ^ (p-1-j.val) := by
  rw [basic, board, of_apply, ite_eq_left hj]
  split
  · rw [show j.val = p-1 by omega, Nat.sub_self, pow_zero, mul_one]
  rfl

lemma basic_pair (a b v : Vec p R) (j : Slots p) (hj : j.val < p) :
    (basic a b *ᵥ v) j = pair a b j.val (p-1-j.val) v := by
  simp only [mulVec, dotProduct, basic_row a b j _ hj, pair]

lemma board_pair (a b w v : Vec p R) (j : Slots p) (hj : j.val+1 < p) :
    (board a b w *ᵥ v) j = pair a b j.val (p-1-j.val) v := by
  simp only [mulVec, dotProduct, board, of_apply, ite_eq_left (show j.val < p by omega),
    ite_eq_right hj.ne, pair]

lemma board_side (a b d v : Vec p R) (u : R) (j : Slots p) (hj : j.val+1 = p) :
    (board a b (side b d u) *ᵥ v) j = u * pair a b 0 (p-2) (fun i => d i * v i) := by
  simp only [mulVec, dotProduct, board, of_apply, ite_eq_left (show j.val < p by omega),
    ite_eq_left hj, pair, side, pow_zero, one_mul, Finset.mul_sum, mul_assoc]

lemma board_end (a b w v : Vec p R) (j : Slots p) (hj : p ≤ j.val) :
    (board a b w *ᵥ v) j = v j := by
  simp [mulVec, dotProduct, board, not_lt.mpr hj, ite_mul]

lemma pair_add (a b v u : Vec p R) (j k : ℕ) :
    pair a b j k (fun i => v i + u i) = pair a b j k v + pair a b j k u := by
  simp [pair, mul_add, Finset.sum_add_distrib]

lemma pair_mul (a b v : Vec p R) (j k : ℕ) (t : R) :
    pair a b j k (fun i => t * v i) = t * pair a b j k v := by
  rw [pair, pair, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma pair_fst (a b : Vec p R) (j k : ℕ) :
    pair a b j k a = moment a b (j+1) k := by
  rw [pair, moment]
  exact Finset.sum_congr rfl fun _ _ => by rw [pow_succ]; ring

lemma pair_snd (a b : Vec p R) (j k : ℕ) :
    pair a b j k b = moment a b j (k+1) := by
  rw [pair, moment]
  exact Finset.sum_congr rfl fun _ _ => by rw [pow_succ]; ring

section Deriv

variable {K : Type} [CommSemiring K] [Algebra K R] {M : Type} [Fintype M]

lemma diff_prod (D : Derivation K R R) (a b : R) (j k : ℕ) :
    D (a^j*b^k) = j * (a^(j-1)*b^k*D a) + k * (a^j*b^(k-1)*D b) := by
  simp only [Derivation.leibniz, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul]
  ring

lemma diff_moment (D : Derivation K R R) (a b : Vec p R) (j k : ℕ) :
    D (moment a b j k) =
      j * pair a b (j-1) k (D ∘ a) + k * pair a b j (k-1) (D ∘ b) := by
  simp only [moment, pair, map_sum, diff_prod, Finset.sum_add_distrib, Finset.mul_sum,
    Function.comp_apply]

lemma diff_pair (D : Derivation K R R) (a b v : Vec p R) (j k : ℕ) :
    D (pair a b j k v) =
      j * pair a b (j-1) k (fun i => D (a i)*v i) +
      k * pair a b j (k-1) (fun i => D (b i)*v i) + pair a b j k (D ∘ v) := by
  simp only [pair, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Function.comp_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [D.leibniz, diff_prod, smul_eq_mul, smul_eq_mul]
  ring

end Deriv

namespace Regular

variable {ι : Type} {h : ι → Curve} {a b d : (ι → Sheet) → Vec p Sheet}

lemma moment (ha : ∀ i, Regular h (fun u => a u i))
    (hb : ∀ i, Regular h (fun u => b u i)) (j k : ℕ) :
    Regular h (fun u => moment (a u) (b u) j k) :=
  sum fun i => ((ha i).pow _).mul ((hb i).pow _)

lemma pair (ha : ∀ i, Regular h (fun u => a u i))
    (hb : ∀ i, Regular h (fun u => b u i)) (j k : ℕ)
    (hd : ∀ i, Regular h (fun u => d u i)) :
    Regular h (fun u => pair (a u) (b u) j k (d u)) :=
  sum fun i => (((ha i).pow _).mul ((hb i).pow _)).mul (hd i)

lemma board (ha : ∀ i, Regular h (fun u => a u i))
    (hb : ∀ i, Regular h (fun u => b u i)) (hd : ∀ i, Regular h (fun u => d u i))
    (j i : Slots p) : Regular h (fun u => board (a u) (b u) (d u) j i) := by
  unfold Powers.board
  simp only [of_apply]
  split
  · split
    · exact hd _
    exact ((ha _).pow _).mul ((hb _).pow _)
  split
  · exact one
  exact zero

lemma basic (ha : ∀ i, Regular h (fun u => a u i)) (hb : ∀ i, Regular h (fun u => b u i))
    (j i : Slots p) : Regular h (fun u => basic (a u) (b u) j i) :=
  board ha hb (fun i => (ha i).pow _) j i

end Regular

end Wave3.Width.Powers
end
