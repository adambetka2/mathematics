module

public import ym_mass_gap.opposite.mixed_dual

/-! Charges for unequal masses with a common input alphabet. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open MeasureTheory Real Set
open Gromov.Quantum.ThermalScale YMMassGap.RigidityStep

namespace YMMassGap.Opposite.Mixed
open Reveal YMMassGap.Opposite.Field

variable {J S : Type} [Fintype J] [Fintype S]

def charge (R : ℝ) (x y : ℝ) (a b : SU2) :=
  (√x-√y)^2 + √x*√y*min 2 (R/4*displacement (a,b))

theorem charge_eq (R : ℝ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (a b : SU2) :
    charge R x y a b = x+y-2*√x*√y*overlap R a b := by
  unfold charge overlap
  rw [sub_sq,Real.sq_sqrt hx,Real.sq_sqrt hy]
  rcases le_total (R/4*displacement (a,b)) 2 with h|h
  · rw [min_eq_right h,max_eq_right (by linarith)]
    ring
  · rw [min_eq_left h,max_eq_left (by linarith)]
    ring

variable {M : Observation SU2 J} {R : ℝ}

lemma atom_bound {l : StrongDual ℝ (Pair J)} {r u : ℝ} (test : Admissible M R l r u)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (a b : SU2) :
    l (x • (shellLaw M R a).mass,y • (shellLaw M R b).mass) ≤
      (x+y)*(u/2)+r*charge R x y a b := by
  obtain ⟨hl,hr,h⟩ := test a b
  let A := left M R l r u a
  let B := right M R l r u b
  have t : 2*√x*√y*(r*overlap R a b) ≤ x*A+y*B := by
    have la : 0 ≤ A := hl
    have lb : 0 ≤ B := hr
    apply (le_abs_self _).trans
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs,mul_pow,mul_pow,mul_pow,Real.sq_sqrt hx,Real.sq_sqrt hy]
    have k : (r*overlap R a b)^2 ≤ A*B := h
    linarith only [sq_nonneg (x*A-y*B),mul_le_mul_of_nonneg_left k
      (show 0 ≤ 4*x*y by positivity)]
  have eq : (x • (shellLaw M R a).mass,y • (shellLaw M R b).mass) =
      x • ((shellLaw M R a).mass,(0 : J → ℝ)) + y • ((0 : J → ℝ),(shellLaw M R b).mass) := by
    ext i <;> simp
  rw [eq,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,charge_eq R hx hy]
  unfold A B left right at t
  linarith only [t]

theorem reweight (w v : Law S) (a b : S → SU2)
    {p q : J → ℝ} (hp : ∀ j, p j = ∑ i, w.mass i * (shellLaw M R (a i)).mass j)
    (hq : ∀ j, q j = ∑ i, v.mass i * (shellLaw M R (b i)).mass j)
    {z : ℝ} (cost : ∑ i, charge R (w.mass i) (v.mass i) (a i) (b i) ≤ z) :
    Budget M R p q z := by
  intro l r u hr test
  have h := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    atom_bound test (w.nn i) (v.nn i) (a i) (b i)
  have eq : (∑ i, (w.mass i • (shellLaw M R (a i)).mass,
      v.mass i • (shellLaw M R (b i)).mass)) = (p,q) := by
    ext j <;> simp only [Prod.fst_sum,Prod.snd_sum,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,hp,hq]
  rw [← map_sum,eq,Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_add_distrib,
    w.unit,v.unit,← Finset.mul_sum] at h
  linarith only [h,mul_le_mul_of_nonneg_left cost hr]

theorem stationary (w v : Law S) (a : S → SU2)
    {p q : J → ℝ} (hp : ∀ j, p j = ∑ i, w.mass i * (shellLaw M R (a i)).mass j)
    (hq : ∀ j, q j = ∑ i, v.mass i * (shellLaw M R (a i)).mass j)
    {z : ℝ} (cost : Reveal.dist w.mass v.mass ≤ z) : Budget M R p q z := by
  apply reweight w v a a hp hq
  simpa [charge,displacement,MasterAssembly.SU2SchwingerDyson.qnormSq,
    MasterAssembly.SU2SchwingerDyson.qdot,Reveal.dist] using cost

lemma odds {η : ℝ} (h : |η| ≤ 1/2) :
    (√(1/2+η)-√(1/2))^2 + (√(1/2-η)-√(1/2))^2 ≤ 4*η^2 := by
  have k (x : ℝ) (hx : 0 ≤ x) : (√x-√(1/2))^2 ≤ 2*(x-1/2)^2 := by
    have m : (1:ℝ)/2 ≤ (√x+√(1/2))^2 := by
      rw [add_sq,Real.sq_sqrt hx,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2)]
      exact le_add_of_nonneg_left (by positivity)
    have d := mul_le_mul_of_nonneg_left m (sq_nonneg (√x-√(1/2)))
    rw [← mul_pow,mul_comm (√x-√(1/2)),← sq_sub_sq,Real.sq_sqrt hx,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2)] at d
    linarith
  obtain ⟨a,b⟩ := abs_le.mp h
  linarith only [k (1/2+η) (by linarith),k (1/2-η) (by linarith)]

end YMMassGap.Opposite.Mixed
