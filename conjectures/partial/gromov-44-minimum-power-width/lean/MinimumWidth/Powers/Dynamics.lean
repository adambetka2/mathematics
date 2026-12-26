module

public import MinimumWidth.Powers.Transport

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Wave3.Width.Powers

open PowerSeries Wave3.Width.CK

namespace Evolution

open Matrix

abbrev Id (p : ℕ) := Option Bool × Slots p
abbrev Data (p : ℕ) := Inputs (Id p) → Sheet

variable {p : ℕ}

def init (m : Seed p) : Id p → Curve
  | (none,i) => m.a i
  | (some false,i) => m.b i
  | (some true,i) => pair m.a m.b i.val (p-1-i.val) (derivative ∘ m.b)

def a (y : Data p) : Vec p Sheet := fun i => y (false,none,i)
def b (y : Data p) : Vec p Sheet := fun i => y (false,some false,i)
def da (y : Data p) : Vec p Sheet := fun i => y (true,none,i)
def db (y : Data p) : Vec p Sheet := fun i => y (true,some false,i)
def w (y : Data p) (j : ℕ) :=
  if h : j < p+2 then y (false,some true,⟨j,h⟩) else 0
def dw (y : Data p) (j : ℕ) :=
  if h : j < p+2 then y (true,some true,⟨j,h⟩) else 0
def lifted (y : Data p) : Vec p Sheet := fun i => push p (a y i) (da y i)

variable (m : Seed p)

def matrix (y : Data p) := board (a y) (b y) (side (b y) (db y) (real m.scale⁻¹))

def force (y : Data p) (i : Slots p) :=
  if i.val+1=p then
    -(real m.scale⁻¹ * sourceTail (a y) (b y) (da y) (db y) 1 (p-2) (dw y 2))
  else
    -(invNat (i.val+1) * ((p-1-i.val : ℕ) : Sheet) *
      pair (a y) (b y) (i.val+1) (p-2-i.val) (lifted y))

def x (y : Data p) := linear (matrix m y) (force m y)
def excess (y : Data p) := (p : Sheet) * pair (a y) (b y) (p-1) 0 (x m y)
def shear (y : Data p) := -(real m.scale⁻¹ * flat (excess m y))
def adjust (y : Data p) := -(invNat p * real m.scale⁻¹ * shift (excess m y))

def velocity (y : Data p) : Id p → Sheet
  | (none,i) => x m y i + (adjust m y + shear m y * growth p) * a y i +
      shear m y * speed * da y i
  | (some false,i) => lifted y i + shear m y * growth p * b y i +
      shear m y * speed * db y i
  | (some true,i) =>
      source (a y) (b y) (da y) (db y) (x m y) i.val (p-1-i.val) (dw y (i.val+1)) +
      coefficient p i.val (adjust m y) (shear m y) * w y i.val +
      shear m y * speed * dw y i.val

def observation (y : Data p) : Inputs (Slots p) → Sheet
  | (false,i) => a y i + shear m y * b y i
  | (true,i) => b y i

lemma start_a {y : Data p} (hy : Same (firstBase (init m)) y) :
    initial ∘ a y = m.a := funext fun i => hy (false,none,i)

lemma start_b {y : Data p} (hy : Same (firstBase (init m)) y) :
    initial ∘ b y = m.b := funext fun i => hy (false,some false,i)

lemma start_db {y : Data p} (hy : Same (firstBase (init m)) y) :
    initial ∘ db y = derivative ∘ m.b := funext fun i => hy (true,some false,i)

lemma initial_matrix {y : Data p} (hy : Same (firstBase (init m)) y) :
    initial (matrix m y).det * m.g = 1 := by
  rw [matrix, RingHom.map_det, map_board, map_side, start_a m hy, start_b m hy, start_db m hy,
    initial_real, m.unit]

lemma equation {y : Data p} (hy : Same (firstBase (init m)) y) :
    matrix m y *ᵥ x m y = force m y := linear_spec _ (unit_linear (initial_matrix m hy)) _

lemma low {y : Data p} (hy : Same (firstBase (init m)) y)
    (j k : ℕ) (h : j+k=p) (hj : 0 < j) (hk : 0 < k) :
    j * pair (a y) (b y) (j-1) k (x m y) +
      k * pair (a y) (b y) j (k-1) (lifted y) = 0 := by
  let i : Slots p := ⟨j-1, by omega⟩
  have hi : i.val+1 < p := by dsimp [i]; omega
  have e := congrFun (equation m hy) i
  rw [matrix, board_pair _ _ _ _ _ hi, force, ite_eq_right hi.ne,
    show i.val=j-1 from rfl, Nat.sub_add_cancel hj,
    show p-1-(j-1)=k by omega, show p-2-(j-1)=k-1 by omega] at e
  rw [e, invNat, mul_neg, ← mul_assoc, ← mul_assoc, real_nat_inv j hj,
    one_mul, neg_add_cancel]

lemma reserved (hp : 3 ≤ p) {y : Data p} (hy : Same (firstBase (init m)) y) :
    source (a y) (b y) (da y) (db y) (x m y) 1 (p-2) (dw y 2) = 0 := by
  let i : Slots p := ⟨p-1,by omega⟩
  have hi : i.val+1=p := by dsimp [i]; omega
  have e := congrFun (equation m hy) i
  rw [matrix, board_side _ _ _ _ _ _ hi, force, ite_eq_left hi] at e
  have hs : IsUnit (real m.scale⁻¹) :=
    (isUnit_iff_ne_zero.mpr (inv_ne_zero m.pos.ne')).map _
  rw [source, Nat.cast_one, one_mul, Nat.sub_self]
  apply hs.mul_left_cancel
  rw [mul_add, e, neg_add_cancel, mul_zero]

lemma top (hp : 3 ≤ p) (y : Data p) :
    p * pair (a y) (b y) (p-1) 0 (x m y) +
      p * adjust m y * (real m.scale*z) + shear m y * real m.scale = 0 := by
  have hs : real m.scale⁻¹ * real m.scale = 1 := by
    rw [← map_mul, inv_mul_cancel₀ m.pos.ne', map_one]
  have hi : (p : Sheet) * invNat p = 1 := real_nat_inv p (by omega)
  change excess m y + _ + _ = 0
  rw [adjust, shear,
    show (p : Sheet) * -(invNat p * real m.scale⁻¹ * shift (excess m y)) * (real m.scale*z) =
      -(p * invNat p) * (real m.scale⁻¹ * real m.scale) * (z * shift (excess m y)) by ring,
    show -(real m.scale⁻¹ * flat (excess m y)) * real m.scale =
      -(real m.scale⁻¹ * real m.scale) * flat (excess m y) by ring,
    hi, hs, z_shift]
  ring

end Evolution

end Wave3.Width.Powers
end
