module

public import gromov.curved.gauge
public import gromov.immersion

@[expose] public section

/-! Smooth index raising and the lowered Levi-Civita term for an arbitrary nonsingular symmetric chart metric. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved

variable {n q : ℕ}

structure Metric (h : R q → Mat q) : Prop where
  smooth : ContDiff ℝ ∞ h
  sym : ∀ y i j, h y i j = h y j i
  nondegenerate : ∀ y u, (∀ v, contract (h y) u v = 0) → u = 0

def flatL (q : ℕ) : Mat q →L[ℝ] R q →L[ℝ] R q :=
  LinearMap.toContinuousLinearMap {
    toFun := fun m => LinearMap.toContinuousLinearMap {
      toFun := lower m
      map_add' := by
        intro a b
        ext i
        simp [lower,mul_add,Finset.sum_add_distrib]
      map_smul' := by
        intro r a
        ext i
        simp [lower,Finset.mul_sum,mul_left_comm r] }
    map_add' := by
      intro a b
      ext w i
      simp [lower,add_mul,Finset.sum_add_distrib]
    map_smul' := by
      intro r a
      ext w i
      simp [lower,Finset.mul_sum,mul_assoc] }

def sharp (h : R q → Mat q) (y : R q) := (flatL q (h y)).inverse

variable {h : R q → Mat q}

lemma Metric.equiv (m : Metric h) (y : R q) : ∃ e : R q ≃L[ℝ] R q, ↑e = flatL q (h y) := by
  let L := flatL q (h y)
  have hi : Function.Injective L.toLinearMap := by
    refine (injective_iff_map_eq_zero _).mpr fun w hw => m.nondegenerate y w fun v => ?_
    have he : lower (h y) w = 0 := hw
    rw [contract_comm (m.sym y),← contraction,he]
    simp
  exact ⟨ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hi)),rfl⟩

lemma Metric.dual (m : Metric h) (y w : R q) : lower (h y) (sharp h y w) = w := by
  obtain ⟨e,he⟩ := m.equiv y
  change flatL q (h y) ((flatL q (h y)).inverse w) = _
  rw [← he,ContinuousLinearMap.inverse_equiv]
  exact e.apply_symm_apply _

lemma Metric.raise (m : Metric h) : ContDiff ℝ ∞ (sharp h) := by
  apply contDiff_iff_contDiffAt.mpr
  intro y
  obtain ⟨e,he⟩ := m.equiv y
  have hc : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (flatL q (h y)) := by
    rw [← he]
    exact contDiffAt_map_inverse _
  exact hc.comp (f := (flatL q) ∘ h) y ((flatL q).contDiff.comp m.smooth).contDiffAt

def gamma (h : R q → Mat q) (z : R q × R q) : R q :=
  fun i => koszul h z.1 z.2 z.2 (sharp h z.1 (basisVector i)) / 2

lemma Metric.gamma_smooth (m : Metric h) : ContDiff ℝ ∞ (gamma h) := by
  have hh : ContDiff ℝ ∞ (fderiv ℝ h) := m.smooth.fderiv_right (by simp)
  have hs := m.raise
  apply contDiff_pi.mpr
  intro i
  unfold gamma koszul contract
  fun_prop

lemma gamma_eq (h : R q → Mat q) (y u w : R q) :
    koszul h y u u (sharp h y w) = 2 * dot (gamma h (y,u)) w := by
  let k : R q →ₗ[ℝ] ℝ := {
    toFun := fun v => koszul h y u u (sharp h y v)
    map_add' := by
      intro a b
      simp only [koszul,map_add,contract,Pi.add_apply,add_mul,mul_add,Finset.sum_add_distrib]
      ring
    map_smul' := by
      intro r a
      simp only [koszul,map_smul,contract,Pi.smul_apply,smul_eq_mul,← mul_assoc,
        mul_left_comm _ r,Finset.mul_sum,mul_add,mul_sub,RingHom.id_apply] }
  have he := congrArg k (basis_sum w).symm
  rw [map_sum] at he
  refine he.trans ?_
  unfold dot
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,smul_eq_mul]
  change w i * k (basisVector i) = 2 * (k (basisVector i) / 2 * w i)
  ring

end Gromov.Curved
end
