module

public import MassGap.Locality.Curl

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace YMMassGap.Vacuum.Magnetic.Core
variable {ι A : Type} [Fintype ι] [CommRing A] [Algebra ℝ A] (C : Core ι A)

def sizeSq {κ : Type} [Fintype κ] (z : κ → A) :=
  ∑ i, C.avg (z i * z i)

def derivativeSq (z : ι → A) :=
  ∑ i, C.avg (grad C.X (z i) (z i))

def meanDiv (z : ι → A) := ∑ i, C.avg (C.X i (z i))

def remnant (h : ℝ) (z : ι → A) (i : ι) := h • C.score i + z i

theorem sizeSq_nonneg {κ : Type} [Fintype κ] (z : κ → A) : 0 ≤ C.sizeSq z :=
  Finset.sum_nonneg fun _ _ => C.pos _

theorem norm_add (a : ℝ) (x y : A) :
    C.avg ((a • x + y)*(a • x + y)) =
      a^2*C.avg (x*x) + C.avg (y*y) + 2*a*C.avg (x*y) := by
  rw [add_mul,mul_add,mul_add,smul_mul_assoc,mul_smul_comm,smul_smul,
    smul_mul_assoc,mul_smul_comm,mul_comm y x,map_add,map_add,map_add,map_smul,map_smul]
  simp only [smul_eq_mul]
  ring

theorem mean_energy : C.E₀ = C.sizeSq C.score + C.avg C.V := by
  have vac := congrArg C.avg C.ground
  rw [map_add,map_sub,map_smul,smul_eq_mul,C.one,mul_one] at vac
  have hp : C.avg (lap C.X C.ℓ) = -2 * C.sizeSq C.score := by
    simp only [lap,map_sum,C.parts,sizeSq,score,Finset.mul_sum]
  have hg : C.avg (grad C.X C.ℓ C.ℓ) = C.sizeSq C.score := by
    rw [grad,map_sum]; rfl
  linarith only [vac,hp,hg]

theorem vector_identity (h : ℝ) (z : ι → A) :
    h^2*C.E₀ = h*C.meanDiv z + C.sizeSq (C.remnant h z) +
      (h^2*C.avg C.V - C.sizeSq z) := by
  have hs : C.sizeSq (C.remnant h z) =
      h^2*C.sizeSq C.score + C.sizeSq z - h*C.meanDiv z := by
    unfold sizeSq remnant meanDiv
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [C.norm_add,C.parts,score]; ring
  rw [C.mean_energy,hs]
  ring

theorem score_bound (h : ℝ) (z : ι → A)
    (contract : C.sizeSq z ≤ h^2*C.avg C.V) :
    C.sizeSq (C.remnant h z) ≤ h^2*C.E₀ - h*C.meanDiv z := by
  linarith only [C.vector_identity h z, contract]

theorem charge_pair (z : ι → A) :
    (∑ i, C.avg (grad C.X (C.score i) (z i))) =
      ∑ i, C.avg (C.force i * z i) := by
  simp only [C.green,C.source]

theorem contact_total :
    C.derivativeSq C.score = -(C.meanDiv C.force)/2 := by
  simp only [derivativeSq,C.contact,meanDiv,← Finset.sum_div,Finset.sum_neg_distrib]

theorem derivative_identity (h : ℝ) (z : ι → A) :
    C.derivativeSq (C.remnant h z) =
      C.derivativeSq z - h^2*C.derivativeSq C.score +
      2*h*∑ i, C.avg (C.force i * C.remnant h z i) := by
  have expand (i : ι) :
      C.avg (grad C.X (C.remnant h z i) (C.remnant h z i)) =
        h^2*C.avg (grad C.X (C.score i) (C.score i)) +
        C.avg (grad C.X (z i) (z i)) +
        2*h*C.avg (grad C.X (C.score i) (z i)) := by
    simp only [grad,map_sum,remnant,map_add,map_smul,C.norm_add,
      Finset.sum_add_distrib,Finset.mul_sum]
  unfold derivativeSq
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [expand,C.green (C.score i),C.green (C.score i),C.source,remnant,
    mul_add,mul_smul_comm,map_add,map_smul,smul_eq_mul]
  ring

theorem pair_le {κ : Type} [Fintype κ] (x y : κ → A) (a t : ℝ) :
    2*a*t*(∑ i, C.avg (x i * y i)) ≤ a^2*C.sizeSq x + t^2*C.sizeSq y := by
  unfold sizeSq
  rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have pos := C.pos (a • x i + (-t) • y i)
  rw [C.norm_add,smul_mul_assoc,mul_smul_comm,smul_smul,mul_smul_comm,
    map_smul,map_smul,smul_eq_mul,smul_eq_mul] at pos
  linarith only [pos]

theorem derivative_bound {h t : ℝ} (z : ι → A)
    (contract : C.sizeSq z ≤ h^2*C.avg C.V) :
    t*C.derivativeSq (C.remnant h z) ≤
      t*(C.derivativeSq z - h^2*C.derivativeSq C.score) +
      t^2*h^2*C.sizeSq C.force + (h^2*C.E₀ - h*C.meanDiv z) := by
  have p := C.pair_le C.force (C.remnant h z) (t*h) 1
  rw [C.derivative_identity]
  linarith only [p,C.score_bound h z contract]

end YMMassGap.Vacuum.Magnetic.Core
