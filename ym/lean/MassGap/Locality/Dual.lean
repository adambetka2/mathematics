module

public import MassGap.Locality.Polar

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace YMMassGap.Vacuum.Magnetic.Core
variable {ι J K A : Type} [Fintype ι] [Fintype J] [Fintype K]
  [CommRing A] [Algebra ℝ A] (C : Core ι A)

def dotAvg (x y : J → A) := ∑ i, C.avg (x i * y i)

def applyField (L : J → K → A) (v : K → A) (j : J) :=
  ∑ k, L j k * v k

theorem dot_flip (x y : J → A) : C.dotAvg x y = C.dotAvg y x := by
  unfold dotAvg
  exact Finset.sum_congr rfl fun _ _ => congrArg C.avg (mul_comm _ _)

theorem dot_transpose (L : J → K → A) (x : K → A) (y : J → A) :
    C.dotAvg (applyField L x) y = C.dotAvg x (applyField (fun k j => L j k) y) := by
  simp only [dotAvg,applyField,Finset.sum_mul,Finset.mul_sum,map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1; ring

theorem size_add (a : ℝ) (x y : J → A) :
    C.sizeSq (fun j => a • x j + y j) =
    a^2*C.sizeSq x + C.sizeSq y + 2*a*C.dotAvg x y := by
  simp only [sizeSq,C.norm_add,dotAvg,Finset.sum_add_distrib,Finset.mul_sum]

theorem dual_estimate (h : ℝ) (R : K → ι → A) (P : J → K → A) (X : J → A)
    (iso : C.sizeSq (applyField R C.score) = C.sizeSq C.score)
    (trial : C.sizeSq X = h^2*C.avg C.V)
    (contract : C.sizeSq (applyField P (applyField R C.score)) ≤
      C.sizeSq (applyField R C.score))
    (adjoint : C.sizeSq (applyField (fun k j => P j k) X) ≤ C.sizeSq X) :
    let T := applyField R C.score
    let Y := applyField (fun k j => P j k) X
    let Z := applyField (fun i k => R k i) Y
    let δ := h^2*C.E₀ - h*C.meanDiv Z
    C.sizeSq (fun k => h • T k + Y k) ≤ δ ∧
    C.sizeSq (fun j => h • applyField P T j + X j) ≤ δ := by
  intro T Y Z δ
  have hv : C.meanDiv Z = -2 * C.dotAvg T Y := by
    unfold T
    rw [C.dot_transpose]
    simp only [meanDiv, Z,C.parts, dotAvg, score,Finset.mul_sum]
  have pairing : C.dotAvg (applyField P T) X = C.dotAvg T Y :=
    C.dot_transpose P T X
  have defδ : δ = h^2*C.sizeSq T + C.sizeSq X + 2*h*C.dotAvg T Y := by
    unfold δ
    rw [hv,C.mean_energy,trial,show C.sizeSq T = _ from iso]
    ring
  change C.sizeSq (applyField P T) ≤ C.sizeSq T at contract
  change C.sizeSq Y ≤ C.sizeSq X at adjoint
  rw [C.size_add,C.size_add,defδ,pairing]
  exact ⟨by linarith only [adjoint],by linarith only [mul_le_mul_of_nonneg_left contract (sq_nonneg h)]⟩

theorem stein_identity (b : ℝ) (L : ι → A) (x f : A)
    (free : ∑ i, C.X i (L i) = 0) :
    C.avg (x*f) =
      (b/2)*C.dotAvg L (fun i => C.X i f) +
      C.avg ((x + b • (∑ i, L i * C.score i))*f) := by
  have parts (i : ι) :
      C.avg (L i * C.X i f) =
        -2*C.avg ((L i * C.score i)*f) - C.avg (C.X i (L i)*f) := by
    have d := C.parts i (L i * f)
    rw [C.product,map_add,← mul_assoc,mul_comm (C.X i C.ℓ) (L i)] at d
    unfold score; linarith only [d]
  have vanish : ∑ i, C.avg (C.X i (L i)*f) = 0 := by
    rw [← map_sum,← Finset.sum_mul,free,zero_mul,map_zero]
  rw [dotAvg,add_mul,smul_mul_assoc,map_add,map_smul,smul_eq_mul,Finset.sum_mul,map_sum]
  simp only [parts,Finset.sum_sub_distrib,← Finset.mul_sum,vanish]
  ring

theorem stein_bound (b t : ℝ) (L : ι → A) (x f : A)
    (free : ∑ i, C.X i (L i) = 0) :
    let e := x + b • (∑ i, L i * C.score i)
    2*t*(C.avg (x*f) - (b/2)*C.dotAvg L (fun i => C.X i f)) ≤
      t^2*C.avg (e*e) + C.avg (f*f) := by
  intro e
  have a := C.pos ((-t) • e + f)
  rw [C.norm_add] at a
  rw [C.stein_identity b L x f free]
  unfold e at a ⊢
  linarith only [a]

end YMMassGap.Vacuum.Magnetic.Core
