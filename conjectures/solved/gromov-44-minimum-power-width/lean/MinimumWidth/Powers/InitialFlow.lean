module

public import MinimumWidth.Powers.Nodes
public import MinimumWidth.Powers.Scaling

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Wave3.Width.Powers

open PowerSeries Wave3.Width.CK

open Matrix

variable {p : ℕ}

lemma initial_real (r : ℝ) : initial (real r) = C r := constantCoeff_C _

lemma eq_of_derivatives {f g : Sheet} (hd : Dx f = Dx g) (h0 : initial f = initial g) :
    f = g := by
  apply Agree.all
  rintro (_|n)
  · exact .of_init h0
  exact Agree.integrate (by rw [hd]; exact .refl _) h0

lemma real_nat_inv (n : ℕ) (hn : 0 < n) :
    (n : Sheet) * real ((n : ℝ)⁻¹) = 1 := by
  rw [← map_natCast real, ← map_mul, mul_inv_cancel₀ (by positivity), map_one]

namespace Nodes

variable (m : Nodes p)

def right : Vec p ℝ := basic m.a m.b *ᵥ m.d

def firstData : Inputs (Slots p) → Curve
  | (false,i) => C (m.a i)
  | (true,i) => C (m.b i)

abbrev Arg (p : ℕ) := Inputs (Inputs (Slots p))

def u (y : Arg p → Sheet) : Vec p Sheet := fun i => y (false,false,i)
def v (y : Arg p → Sheet) : Vec p Sheet := fun i => y (false,true,i)
def matrix (y : Arg p → Sheet) := basic (u y) (v y)

def velocity (y : Arg p → Sheet) : Vec p Sheet :=
  linear (matrix y) (real ∘ m.right)

def force (y : Arg p → Sheet) (j : Slots p) :=
  real (((j.val+1 : ℕ) : ℝ)⁻¹) * ((if j.val + 1 = p then 1 else 0) -
    ((p-1-j.val : ℕ) : Sheet) * pair (u y) (v y) (j.val+1) (p-2-j.val) (m.velocity y))

def rate (y : Arg p → Sheet) : Inputs (Slots p) → Sheet
  | (false,i) => linear (matrix y) (m.force y) i
  | (true,i) => m.velocity y i

def auxiliary (y : Arg p → Sheet) : Sheet :=
  Ring.inverse (board (u y) (v y) (side (v y) (m.velocity y) 1)).det

lemma regular_u (i : Slots p) :
    Regular (firstBase m.firstData) (fun y => u y i) :=
  Regular.coord (false,false,i) (Good.const _)

lemma regular_v (i : Slots p) :
    Regular (firstBase m.firstData) (fun y => v y i) :=
  Regular.coord (false,true,i) (Good.const _)

lemma at_u {y : Arg p → Sheet} (h : Same (firstBase m.firstData) y) :
    initial ∘ u y = C ∘ m.a := funext fun i => h (false,false,i)

lemma at_v {y : Arg p → Sheet} (h : Same (firstBase m.firstData) y) :
    initial ∘ v y = C ∘ m.b := funext fun i => h (false,true,i)

lemma at_matrix {y : Arg p → Sheet} (h : Same (firstBase m.firstData) y) :
    initial.mapMatrix (matrix y) = C.mapMatrix (basic m.a m.b) := by
  rw [matrix, map_basic, m.at_u h, m.at_v h, map_basic]

lemma at_det {y : Arg p → Sheet} (h : Same (firstBase m.firstData) y) :
    initial (matrix y).det = C (basic m.a m.b).det := by
  rw [RingHom.map_det, m.at_matrix h, RingHom.map_det]

def inverseDet : Curve := C (Ring.inverse (basic m.a m.b).det)

lemma at_inv {y : Arg p → Sheet} (h : Same (firstBase m.firstData) y) :
    initial (matrix y).det * m.inverseDet = 1 := by
  rw [m.at_det h, inverseDet, ← map_mul, Ring.mul_inverse_cancel _ m.regular, map_one]

lemma regular_linear {f : (Arg p → Sheet) → Vec p Sheet}
    (hf : ∀ i, Regular (firstBase m.firstData) (fun y => f y i)) (j : Slots p) :
    Regular (firstBase m.firstData) (fun y => linear (matrix y) (f y) j) :=
  Regular.linear (M := matrix) (b := f) (Regular.basic m.regular_u m.regular_v) hf
    (g := m.inverseDet) (Good.const _) (fun _ h => m.at_inv h) j

lemma regular_velocity (i : Slots p) :
    Regular (firstBase m.firstData) (fun y => m.velocity y i) :=
  m.regular_linear (f := fun _ => real ∘ m.right) (fun _ => Regular.scalar _) i

lemma vector_unique {R : Type} [CommRing R] {M : Matrix (Slots p) (Slots p) R}
    (hm : IsUnit M.det) : Function.Injective M.mulVec := by
  obtain ⟨N,rfl⟩ := (isUnit_iff_isUnit_det M).mpr hm
  intro x y he
  have hh := congrArg (mulVec (↑N⁻¹ : Matrix (Slots p) (Slots p) R)) he
  rwa [mulVec_mulVec, mulVec_mulVec, Units.inv_mul, one_mulVec, one_mulVec] at hh

lemma at_velocity {y : Arg p → Sheet} (h : Same (firstBase m.firstData) y) :
    initial ∘ m.velocity y = C ∘ m.d := by
  have he : matrix y *ᵥ m.velocity y = real ∘ m.right := linear_spec (matrix y) (unit_linear (m.at_inv h)) (real ∘ m.right)
  have hc : IsUnit (C.mapMatrix (basic m.a m.b) : Matrix (Slots p) (Slots p) Curve).det := by
    rw [← RingHom.map_det]
    exact m.regular.map _
  apply vector_unique hc
  funext i
  have hh := congrArg initial (congrFun he i)
  rw [RingHom.map_mulVec, ← RingHom.mapMatrix_apply, m.at_matrix h, Function.comp_apply,
    initial_real, right, RingHom.map_mulVec] at hh
  exact hh

lemma regular_force (j : Slots p) :
    Regular (firstBase m.firstData) (fun y => m.force y j) := by
  have hc : Regular (firstBase m.firstData) (fun _ => if j.val+1 = p then 1 else 0) := by
    split
    · exact Regular.one
    exact Regular.zero
  exact (Regular.scalar _).mul (hc.sub ((Regular.nat _).mul
    (Regular.pair m.regular_u m.regular_v _ _ m.regular_velocity)))

lemma regular_rate (i : Inputs (Slots p)) :
    Regular (firstBase m.firstData) (fun y => m.rate y i) := by
  rcases i with ⟨b,i⟩
  cases b
  · exact m.regular_linear m.regular_force i
  exact m.regular_velocity i

lemma at_side {y : Arg p → Sheet} (h : Same (firstBase m.firstData) y) :
    initial (board (u y) (v y) (side (v y) (m.velocity y) 1)).det * m.inverseDet = 1 := by
  rw [RingHom.map_det, map_board, map_side, map_one, m.at_u h, m.at_v h, m.at_velocity h]
  have hc := m.corner
  have ht := congrArg (RingHom.mapMatrix (C : ℝ →+* Curve)) hc
  rw [map_board, map_side, map_one, map_basic] at ht
  rw [ht, ← map_basic, ← RingHom.map_det, ← m.at_det h]
  exact m.at_inv h

lemma regular_auxiliary :
    Regular (firstBase m.firstData) m.auxiliary := by
  let w (y : Arg p → Sheet) := side (v y) (m.velocity y) 1
  have hw (i) : Regular (firstBase m.firstData) (fun y => w y i) :=
    Regular.one.mul (((m.regular_v i).pow _).mul (m.regular_velocity i))
  have hr := Regular.det (M := fun y => board (u y) (v y) (w y))
    (Regular.board m.regular_u m.regular_v hw)
  exact hr.inverse (g := m.inverseDet) (Good.const _) (fun _ h => m.at_side h)

end Nodes

end Wave3.Width.Powers
end
