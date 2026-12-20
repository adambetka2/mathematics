module
public import wave3.free_surfaces.polar
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
@[expose] public section
noncomputable section
namespace Wave3.FreeSurfaces
open scoped ContDiff Manifold
open Filter Topology Set Module
variable {M : Type} [TopologicalSpace M] [ChartedSpace Plane M]
local notation "I" => 𝓘(ℝ,Plane)

open Matrix Real
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def R (θ : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of ![orbit θ 1 0 0,turn θ 1 0,orbit θ 0 1 0,turn θ 0 (1/2),orbit θ 0 0 1]
def rows (θ a b p q r P Q T : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of ![orbit θ p q r,turn θ a b,orbit θ P Q T,turn θ p q,orbit θ (-a) (-(4*b)) 0]

lemma det_R (θ : ℝ) : (R θ).det = 1 := by
  rw [det_succ_row_zero]
  norm_num [Fin.sum_univ_succ,det_succ_row_zero (n := 3),det_fin_three,submatrix_apply,
    Fin.succAbove,R,orbit,turn]
  calc
    _ = (sin θ ^ 2 + cos θ ^ 2) * (sin (2*θ)^2 + cos (2*θ)^2) := by ring
    _ = _ := by simp

def scalar (a b p q r P Q T : ℝ) :=
  2*(a*q-b*p)*((4*b*p-a*q)*T + (a*Q-4*b*P)*r)

lemma det_axis (a b p q r P Q T : ℝ) :
    (rows 0 a b p q r P Q T).det = scalar a b p q r P Q T := by
  rw [det_succ_row_zero]
  norm_num [Fin.sum_univ_succ,det_succ_row_zero (n := 3),det_fin_three,submatrix_apply,
    Fin.succAbove,rows,orbit,turn,scalar]
  ring

lemma det_rows (θ a b p q r P Q T : ℝ) :
    (rows θ a b p q r P Q T).det = scalar a b p q r P Q T := by
  have he : rows θ a b p q r P Q T = rows 0 a b p q r P Q T * R θ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [rows,orbit,turn,R,mul_apply,Fin.sum_univ_succ] <;> ring
  rw [he,det_mul,det_R,mul_one,det_axis]

def score (a b c : ℝ → ℝ) (u : ℝ) :=
  scalar (a u) (b u) (deriv a u) (deriv b u) (deriv c u)
    (deriv (deriv a) u) (deriv (deriv b) u) (deriv (deriv c) u)

lemma polar_det {a b c : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hc : ContDiff ℝ ∞ c) (x : Plane) :
    (frame (polar a b c) x).det = score a b c x.1 := by
  unfold frame
  rw [du ha hb hc,dt ha hb hc,du (contDiff_infty_iff_deriv.mp ha).2 (contDiff_infty_iff_deriv.mp hb).2
    (contDiff_infty_iff_deriv.mp hc).2,dut ha hb,dtt ha hb]
  exact det_rows x.2 (a x.1) (b x.1) (deriv a x.1) (deriv b x.1) (deriv c x.1) (deriv (deriv a) x.1) (deriv (deriv b) x.1) (deriv (deriv c) x.1)
end Wave3.FreeSurfaces
