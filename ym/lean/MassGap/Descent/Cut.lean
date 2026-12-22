module

public import MassGap.Descent.Blocks
public import Mathlib.Analysis.CStarAlgebra.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace YMMassGap.Descent
variable {A : Type*} [NormedRing A]

theorem left_contract {p : A} (hp : ‖p‖ ≤ 1) (x : A) : ‖p*x‖ ≤ ‖x‖ :=
  (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hp)

theorem right_contract {p : A} (hp : ‖p‖ ≤ 1) (x : A) : ‖x*p‖ ≤ ‖x‖ :=
  (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hp)

variable [StarRing A] [NormedStarGroup A]

structure Cut (A : Type*) [NormedRing A] [StarRing A] where
  P : ℕ → A
  self : ∀ j, star (P j) = P j
  le : ∀ j, ‖P j‖ ≤ 1
  other : ∀ j, ‖1-P j‖ ≤ 1
  meet : ∀ j k, j ≤ k → P j * P k = P k

theorem Box.adjoint {x y : A} {j : ℕ} (h : Box j x y) : Box j (star x) (star y) := by
  obtain ⟨L,R,z,hl,hr,hz,he⟩ := h.identity
  refine ⟨star L,star R,star z,by simpa,by simpa,by simpa,?_⟩
  rcases he with e|e
  · right
    simpa only [star_mul,star_add] using congrArg star e
  · left
    simpa only [star_mul,star_add] using congrArg star e

theorem Filtered.adjoint {j n : ℕ} {c : ℝ} {x : A} (h : Filtered j n c x) :
    Filtered j n c (star x) := by
  obtain ⟨q,hq,rfl,hb⟩ := h.chain
  exact ⟨fun i => star (q i),by simpa,rfl,fun i hi => (hb i hi).adjoint⟩

namespace Cut
variable (C : Cut A)

omit [NormedStarGroup A] in
theorem meet_rev {j k : ℕ} (hj : j ≤ k) : C.P k * C.P j = C.P k := by
  simpa only [star_mul,C.self] using congrArg star (C.meet j k hj)

def low (j : ℕ) (x : A) := C.P j * x * C.P j

omit [NormedStarGroup A] in
theorem nested {j k : ℕ} (hj : j ≤ k) (x : A) : ‖C.low k x‖ ≤ ‖C.low j x‖ := by
  have he : C.low k x = C.P k * C.low j x * C.P k := by
    unfold low
    rw [← mul_assoc,← mul_assoc,C.meet_rev hj,mul_assoc _ (C.P j),C.meet j k hj]
  rw [he]
  exact (right_contract (C.le k) _).trans (left_contract (C.le k) _)

omit [NormedStarGroup A] in
theorem split (j : ℕ) (x y : A) :
    star x * y = star (C.P j * x) * (C.P j * y) +
      star ((1-C.P j) * x) * ((1-C.P j) * y) := by
  have ho : (1-C.P j)*(1-C.P j) = 1-C.P j := by
    rw [mul_sub,mul_one,sub_mul,one_mul,C.meet j j le_rfl,sub_self,sub_zero]
  rw [star_mul,star_mul,C.self,star_sub,star_one,C.self,
    mul_assoc,mul_assoc (star x) (1-C.P j),← mul_assoc (C.P j),C.meet j j le_rfl,
    ← mul_assoc (1-C.P j),ho,← mul_add,← add_mul,add_sub_cancel,one_mul]

theorem commutator {j N : ℕ} {d M : ℝ} {q b : A}
    (hq : ‖C.P j*q‖ ≤ cost N * 32^j * d) (hb : ‖C.P j*b‖ ≤ d)
    (hf : Filtered j (steps N j) (cost N * 32^j * (4*M)) ((1-C.P j)*q))
    (hc : ‖b‖ ≤ 4*M) :
    Ward N j d M (star q*b - star b*q) := by
  have hu := (left_contract (C.other j) b).trans hc
  refine ⟨star q*b,star b*q,rfl,?_,?_⟩
  · exact ⟨star (C.P j*q),C.P j*b,star ((1-C.P j)*q),(1-C.P j)*b,
      by rwa [norm_star],hb,hf.adjoint,hu,Or.inl (C.split j q b)⟩
  · exact ⟨C.P j*q,star (C.P j*b),(1-C.P j)*q,star ((1-C.P j)*b),
      hq,by rwa [norm_star],hf,by rwa [norm_star],Or.inr (C.split j b q)⟩

end Cut
end YMMassGap.Descent
