module

public import gromov.curved.uniform_program

@[expose] public section

/-! Interpret the abstract connection values and their target derivatives by the actual Levi-Civita connection in a chart. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Conormal.Ambient
open Gromov.Jets
variable {n q k : ℕ}

open Gromov.Jets.RealChart Gromov.Curved.FreeMap
variable {O : Set (R n)} {F W : R n → R q} {m : R q → Mat q} {g : R n → Mat n} {o : O}

def symbol (m : R q → Mat q) (g : Component q) (y : R q) :=
  kappa m y (basisVector g.2.1) (basisVector g.2.2) g.1

lemma expanded (m : R q → Mat q) (y u v : R q) (r : Fin q) :
    (∑ a, ∑ b, symbol m (r,a,b) y * u a * v b) = kappa m y u v r := by
  let L : R q →ₗ[ℝ] R q →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (fun x z => kappa m y x z r)
    (by intros; simp [kappa,koszul,contract,add_mul,mul_add,Finset.sum_add_distrib]; ring)
    (by intros; simp [kappa,koszul,contract,mul_assoc,mul_left_comm];
        simp only [← Finset.mul_sum]; ring)
    (by intros; simp [kappa,koszul,contract,add_mul,mul_add,Finset.sum_add_distrib]; ring)
    (by intros; simp [kappa,koszul,contract,mul_assoc,mul_left_comm];
        simp only [← Finset.mul_sum]; ring)
  change _ = L u v
  conv_rhs => rw [← basis_sum u,← basis_sum v]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    by simp only [L,symbol,LinearMap.mk₂_apply]; ring

lemma symbol_smooth (hm : Metric m) (g : Component q) : ContDiff ℝ ∞ (symbol m g) := by
  let φ : R q → R q × R q × R q := fun y => (y,basisVector g.2.1,basisVector g.2.2)
  have he : ContDiff ℝ ∞ φ := by unfold φ; fun_prop
  exact contDiff_pi.mp ((show ContDiff ℝ ∞ _ from kappa_smooth hm).comp he) g.1

def center (q : ℕ) : ↥(Set.univ : Set (R q)) := ⟨0,mem_univ _⟩
def atTarget (m : R q → Mat q) (g : Component q) (a : MI q) (y : R q) :=
  lift (center q) (fun u => symbol m g u.val) (retract (center q) y) a

lemma sym_global (hm : Metric m) (g : Component q) :
    RealChart.Smooth (center q) (fun u => symbol m g u.val) :=
  restrict_smooth isOpen_univ _ (fun _ => (symbol_smooth hm g).contDiffAt)

lemma target_smooth (hm : Metric m) (g : Component q) (a : MI q) :
    ContDiff ℝ ∞ (atTarget m g a) := by
  apply contDiff_iff_contDiffAt.mpr
  intro y
  exact (lift_regular (sym_global hm g) isOpen_univ).good a ⟨y,mem_univ _⟩

lemma target_zero (hm : Metric m) (g : Component q) (y : R q) :
    atTarget m g 0 y = symbol m g y := by
  rw [atTarget,lift_zero (sym_global hm g) isOpen_univ]
  simp [retract]

lemma target_deriv (hm : Metric m) (g : Component q) (a : MI q) (y w : R q) :
    fderiv ℝ (atTarget m g a) y w =
      ∑ r, atTarget m g (a + unitMI r) y * w r := by
  conv_lhs => rw [← basis_sum w]
  rw [map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_smul,smul_eq_mul,mul_comm]
  congr 1
  have he := (lift_regular (sym_global hm g) isOpen_univ).deriv r a ⟨y,mem_univ _⟩
  have hr : retract (center q) y = ⟨y,mem_univ _⟩ := by simp [retract]
  rw [show atTarget m g (a + unitMI r) y = _ from rfl,atTarget,hr]
  exact he

end Gromov.Curved.Conormal.Ambient
end
