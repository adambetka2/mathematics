module

public import gromov.curved.convergence.analytic

@[expose] public section

/-! Recover the monomial coefficients from any converging sequence of
multilinear maps, without assuming that those maps are symmetric. -/

set_option autoImplicit false
noncomputable section

open scoped BigOperators
open MvPowerSeries

namespace Gromov.Curved.Convergence

open Filter Topology

variable {n k d : ℕ} {a b : Multi n} {f g : Series n} {c : ℝ} {x y : Space n}

open scoped NNReal ENNReal

abbrev Expansion (n : ℕ) := FormalMultilinearSeries ℝ (Space n) ℝ

def entry (p : Expansion n) (I : Fin d → Fin n) : ℝ :=
  p d (fun j => Pi.single (I j) 1)

lemma abs_entry (p : Expansion n) (I : Fin d → Fin n) :
    |entry p I| ≤ ‖p d‖ := by
  rw [← Real.norm_eq_abs]
  exact ((p d).le_opNorm _).trans (by simp [Pi.norm_single])

def recoverSeries (p : Expansion n) : Series n :=
  fun a => ∑ I : Fin (Finsupp.degree a) → Fin n, if index I = a then entry p I else 0

lemma coeff_recover (p : Expansion n) (ha : a ∈ group n d) :
    coeff a (recoverSeries p) = ∑ I : Fin d → Fin n, if index I = a then entry p I else 0 := by
  rw [← in_group.mp ha]
  rfl

lemma expand_coords (p : Expansion n) (d : ℕ) (y : Space n) :
    ∑ I : Fin d → Fin n, entry p I * power y (index I) = p d (fun _ => y) := by
  let v (i : Fin n) := y i • (Pi.single i (1 : ℝ) : Space n)
  have he : ∑ i, v i = y := by
    ext i
    simp [v,Finset.sum_apply,Pi.single_apply,mul_ite]
  nth_rw 1 [show (fun _ : Fin d => y) = (fun _ => ∑ i, v i) by rw [he]]
  rw [(p d).map_sum (α := fun _ => Fin n) (fun _ => v)]
  exact Finset.sum_congr rfl fun I _ => by
    unfold v
    rw [(p d).map_smul_univ,smul_eq_mul,power_index,mul_comm]
    rfl

lemma recover_group (p : Expansion n) (d : ℕ) (y : Space n) :
    ∑ a ∈ group n d, summand (recoverSeries p) y a = p d (fun _ => y) := by
  rw [← expand_coords]
  calc
    _ = ∑ a ∈ group n d, ∑ I : Fin d → Fin n,
        if index I = a then entry p I * power y a else 0 :=
      Finset.sum_congr rfl fun a ha => by
        rw [summand,coeff_recover p ha,Finset.sum_mul]
        simp only [ite_mul,zero_mul]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro I _
      simp [in_group,index_degree]

lemma recover_group_mass (p : Expansion n) (k d : ℕ) :
    ∑ a ∈ group n d, mass k (recoverSeries p) a ≤
    ∑ I : Fin d → Fin n, |entry p I| * rad k (index I) := by
  calc
    _ ≤ ∑ a ∈ group n d, ∑ I : Fin d → Fin n,
        if index I = a then |entry p I| * rad k a else 0 := by
      refine Finset.sum_le_sum ?_
      intro a ha
      rw [mass,coeff_recover p ha]
      refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (rad_pos _ _).le).trans ?_
      rw [Finset.sum_mul]
      exact le_of_eq (Finset.sum_congr rfl fun I _ => by split <;> simp)
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro I _
      simp [in_group,index_degree]

lemma rad_index_bound (k : ℕ) (I : Fin d → Fin n) :
    rad k (index I) ≤ ((2 : ℝ)⁻¹ ^ k)^d := by
  rw [rad_index,← Fin.prod_const]
  apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
  intro j _
  rw [inv_pow]
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity)
    (show (2 : ℝ) ≤ base (I j) by exact_mod_cast (prime _).two_le) k)

lemma group_bound (p : Expansion n) (d : ℕ) {r : ℝ} (h : n * (2 : ℝ)⁻¹^k ≤ r) :
    ∑ a ∈ group n d, mass k (recoverSeries p) a ≤ ‖p d‖ * r^d := by
  refine (recover_group_mass p k d).trans ?_
  calc
    _ ≤ ∑ _I : Fin d → Fin n, ‖p d‖ * ((2 : ℝ)⁻¹ ^ k)^d :=
      Finset.sum_le_sum fun I _ => mul_le_mul (abs_entry p I) (rad_index_bound k I)
        (rad_pos _ _).le (norm_nonneg _)
    _ = ‖p d‖ * (n * (2 : ℝ)⁻¹^k)^d := by
      simp [Finset.sum_const,mul_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h d) (norm_nonneg _)

end Gromov.Curved.Convergence
