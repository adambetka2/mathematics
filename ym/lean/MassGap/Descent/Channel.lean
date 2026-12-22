module

public import MassGap.Descent.Geometry
public import MassGap.Descent.Average
public import MassGap.Descent.Iteration

@[expose] public section
noncomputable section
set_option autoImplicit false
open YMMassGap.Bending
namespace YMMassGap.Descent

variable {A : Type*} [NormedRing A] [StarRing A] [NormedSpace ℝ A] {N : ℕ}

structure Channel (A : Type*) [NormedRing A] [StarRing A] [NormedSpace ℝ A] (N : ℕ) where
  cut : Cut A
  J : Jet A
  D : A
  X : A
  undo : X*D = cut.P 0
  restrict : X*cut.P 0 = X
  price : ‖X‖ ≤ 3
  shift : ℕ → A →ₗᵢ[ℝ] A
  zero : ∀ x, shift 0 x = x
  add : ∀ i n x, shift (i+n) x = shift i (shift n x)
  equiv : ∀ i j x, cut.low j (shift i x) = shift i (cut.low j x)
  phase : A →ₗᵢ[ℝ] A
  smear : ∀ j, Maps cut N j

namespace Channel
variable (U : Channel A N)

def Y := pair U.J
def Z := U.D * U.Y
def raw (i : ℕ) := U.shift i (U.Y * U.X)
def F (j i : ℕ) := U.cut.low j (U.raw i)
def d := bend U.raw 0

def Translation : Prop :=
  ∀ j, diff (bend (U.F (j+1))) 0 = U.phase
    (star ((U.smear j).Q U.d) * (U.smear j).B U.d -
     star ((U.smear j).B U.d) * (U.smear j).Q U.d)

theorem one (i : ℕ) : ‖U.raw i‖ ≤ 3 * ‖U.Y‖ := by
  rw [raw,LinearIsometry.norm_map,mul_comm (3:ℝ)]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left U.price (norm_nonneg _))

theorem two (i : ℕ) : ‖U.F 0 i‖ ≤ 9 * ‖U.Z‖ := by
  have he : U.cut.low 0 (U.Y * U.X) = U.X * U.Z * U.X := by
    rw [Cut.low,Z,← mul_assoc U.X U.D U.Y,U.undo,
      mul_assoc (U.cut.P 0) U.Y,mul_assoc (U.cut.P 0) (U.Y * U.X),
      mul_assoc U.Y U.X (U.cut.P 0),U.restrict]
  rw [F,raw,U.equiv,LinearIsometry.norm_map,he]
  have hl := (norm_mul_le U.X U.Z).trans
    (mul_le_mul_of_nonneg_right U.price (norm_nonneg _))
  refine (norm_mul_le _ _).trans ?_
  exact (mul_le_mul hl U.price (norm_nonneg _) (by positivity)).trans (le_of_eq (by ring))

theorem bend_eq (j : ℕ) : bend (U.F j) 0 = U.cut.low j U.d := by
  simp only [bend,d,diff,F,Cut.low,mul_sub,sub_mul]

theorem translated (j i n : ℕ) : U.F j (i+n) = U.shift i (U.F j n) := by
  rw [F,raw,U.add,U.equiv,F,raw]

theorem uniform (j i : ℕ) :
    ‖diff (bend (U.F j)) i‖ = ‖diff (bend (U.F j)) 0‖ := by
  have hd (n : ℕ) : diff (U.F j) (i+n) = U.shift i (diff (U.F j) n) := by
    rw [diff,Nat.add_assoc,U.translated j i (n+1),U.translated j i n,diff,map_sub]
  have hb (n : ℕ) : bend (U.F j) (i+n) = U.shift i (bend (U.F j) n) := by
    rw [bend,diff,Nat.add_assoc,hd (n+1),hd n,← map_sub]
    rfl
  have he : diff (bend (U.F j)) (i+0) = U.shift i (diff (bend (U.F j)) 0) := by
    rw [diff,Nat.add_assoc,hb,hb,diff,map_sub]
  exact (congrArg norm he).trans (LinearIsometry.norm_map _ _)

variable [NormedStarGroup A]

theorem run {B M : ℝ} (hb : Budget N B M) (hY : 3 * ‖U.Y‖ ≤ M)
    (hZ : 9 * ‖U.Z‖ ≤ B) (hw : U.Translation) : Run N B M U.F := by
  refine ⟨hb,fun i => (U.two i).trans hZ,
    fun j i => U.cut.nested (Nat.zero_le j) (U.raw i),?_⟩
  have hd : ‖U.d‖ ≤ 4*M := bend_le (fun i => (U.one i).trans hY)
  intro j i
  rw [U.bend_eq]
  refine ⟨_,?_,(U.smear j).ward U.d hd⟩
  rw [U.uniform,hw,LinearIsometry.norm_map]

end Channel
end YMMassGap.Descent
