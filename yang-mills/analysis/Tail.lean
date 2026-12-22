import MassGap.Vacuum.MagneticBounds

noncomputable section
set_option autoImplicit false
namespace YMMassGap.Vacuum.Magnetic.Core
variable {ι A : Type} [Fintype ι] [CommRing A] [Algebra ℝ A] (C : Core ι A)

def trialCost (i : ι) (u : A) :=
  C.contactCost i - 2 * C.avg (C.force i * u) + C.avg (grad C.X u u)

theorem cost_eq (i : ι) (u : A) :
    C.trialCost i u = C.avg (grad C.X (C.score i - u) (C.score i - u)) := by
  have split : grad C.X (C.score i - u) (C.score i - u) =
      grad C.X (C.score i) (C.score i) - grad C.X (C.score i) u -
      grad C.X (C.score i) u + grad C.X u u := by
    unfold grad
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_sub]
    ring
  unfold trialCost contactCost
  rw [split, map_add, map_sub, map_sub, C.contact, C.green (C.score i) u, C.source]
  ring

variable [DecidableEq ι]

theorem tail_le (i : ι) (S : Finset ι) (u : A)
    (locality : ∀ j ∉ S, C.X j u = 0) : C.farContact i S ≤ C.trialCost i u := by
  rw [C.cost_eq]
  unfold grad farContact
  rw [map_sum]
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ Sᶜ) (fun j _ _ => C.pos _))
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [map_sub, locality j (Finset.mem_compl.mp hj), sub_zero]

theorem far_bound (f : A) (i : ι) (S : Finset ι) (u : A)
    (locality : ∀ j ∉ S, C.X j u = 0) :
    C.farMixed f i S ≤ Real.sqrt (C.trialCost i u * C.farQuartic f i S) := by
  refine (C.farMixed_le f i S).trans (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_right (C.tail_le i S u locality) ?_))
  unfold farQuartic
  refine Finset.sum_nonneg fun j _ => ?_
  have h := C.pos (C.X i f * C.X j f)
  convert h using 1
  congr 1
  ring

#print axioms cost_eq
#print axioms tail_le
#print axioms far_bound
end YMMassGap.Vacuum.Magnetic.Core

namespace YMMassGap.Vacuum.Magnetic.Core
variable {ι A : Type} [Fintype ι] [CommRing A] [Algebra ℝ A] (C : Core ι A)

def shellPrice (f : A) (i : ι) (S : Finset ι) (u : A) (a : ℝ) :=
  2 * (∑ j ∈ S, C.avg (C.X j u * (C.X i f * C.X j f))) +
    a * C.trialCost i u + C.localQuartic f i S / a

theorem shell_bound (f : A) (i : ι) (S : Finset ι) (u : A) {a : ℝ} (ha : 0 < a) :
    2 * C.localMixed f i S ≤ C.shellPrice f i S u a := by
  let r := fun j => C.X j (C.score i - u)
  let t := fun j => C.X i f * C.X j f
  have residual : ∑ j ∈ S, C.avg (r j * r j) ≤ C.trialCost i u := by
    rw [C.cost_eq, grad, map_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun j _ _ => C.pos _)
  unfold shellPrice
  refine le_trans ?_ (add_le_add_left (add_le_add_right
    (mul_le_mul_of_nonneg_left residual ha.le) _) _)
  unfold localMixed localQuartic
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_div,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have pos := C.pos (a • r j - t j)
  rw [sub_mul,mul_sub,mul_sub,smul_mul_assoc,mul_smul_comm,smul_smul,
    smul_mul_assoc,mul_smul_comm,mul_comm (t j) (r j),map_sub,map_sub,map_sub,
    map_smul,map_smul] at pos
  simp only [smul_eq_mul] at pos
  rw [show C.X i f * (C.X j (C.score i) * C.X j f) =
    r j * t j + C.X j u * (C.X i f * C.X j f) by simp only [r,t,map_sub]; ring,
    map_add, show C.X i f * (C.X i f * (C.X j f * C.X j f)) = t j * t j by unfold t; ring]
  field_simp
  linarith only [pos]

#print axioms shell_bound
end YMMassGap.Vacuum.Magnetic.Core
