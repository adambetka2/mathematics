module

public import gromov.curved.convergence.coordinates

@[expose] public section

/-! The series sums are real analytic in the usual sense. The loss of radius
in passing to multilinear maps is harmless for germs. -/

set_option autoImplicit false
noncomputable section

open scoped BigOperators
open MvPowerSeries

namespace Gromov.Curved.Convergence

open Filter Topology

variable {n k d : ℕ} {a b : Multi n} {f g : Series n} {c : ℝ} {x y : Space n}

open scoped NNReal ENNReal

lemma rad_index (k : ℕ) (I : Fin d → Fin n) :
    rad k (index I) = ∏ j, ((base (I j) : ℝ)^k)⁻¹ := by
  rw [← power_index (fun i : Fin n => ((base i : ℝ)^k)⁻¹) I]
  unfold rad weight power
  rw [Nat.cast_prod,← Finset.prod_pow,← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun i _ => by
    rw [inv_pow,Nat.cast_pow,← pow_mul,← pow_mul,mul_comm]

lemma rad_uniform (n k : ℕ) : ∃ r : ℝ≥0, 0 < r ∧
    ∀ d, ∀ a ∈ group n d, (r : ℝ)^d ≤ rad k a := by
  let L : ℝ := (∑ i : Fin n, (base i : ℝ)) + 1
  have hL : 0 < L := by unfold L; positivity
  refine ⟨⟨(L^k)⁻¹,by positivity⟩,NNReal.coe_pos.mp (by change 0 < (L^k)⁻¹; positivity),?_⟩
  intro d a ha
  obtain ⟨I,rfl⟩ := tuple_exists (in_group.mp ha)
  change ((L^k)⁻¹)^d ≤ _
  rw [rad_index,← Fin.prod_const]
  apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
  intro j _
  have hle : (base (I j) : ℝ) ≤ L := by
    exact (Finset.single_le_sum (f := fun i : Fin n => (base i : ℝ))
      (fun i _ => by positivity) (Finset.mem_univ (I j))).trans (le_add_of_nonneg_right zero_le_one)
  have := (prime (I j)).pos
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hle k)

theorem radius_pos (hf : Converges f) : 0 < (expansion f).radius := by
  obtain ⟨k,c,h⟩ := hf
  obtain ⟨r,hr,hb⟩ := rad_uniform n k
  refine lt_of_lt_of_le (show (0 : ℝ≥0∞) < r from ENNReal.coe_pos.mpr hr)
    ((expansion f).le_radius_of_bound c ?_)
  intro d
  refine (mul_le_mul_of_nonneg_right (expansion_bound _ _) (by positivity)).trans ?_
  rw [Finset.sum_mul]
  exact (Finset.sum_le_sum (fun a ha =>
    mul_le_mul_of_nonneg_left (hb d a ha) (abs_nonneg _))).trans (h _)

lemma read_grouped (hf : Summable (summand f y)) :
    HasSum (fun d => ∑ a ∈ group n d, summand f y a) (read f y) := by
  have h := hf.hasSum.tsum_fiberwise Finsupp.degree
  unfold read
  convert h using 1
  ext d
  have he : Finsupp.degree ⁻¹' {d} = (↑(group n d) : Set (Multi n)) := by
    ext a
    exact in_group.symm
  rw [he]
  exact (Finset.tsum_subtype _ (summand f y)).symm

theorem analytic_read (hf : Converges f) (x : Space n) :
    AnalyticAt ℝ (fun z => read f (z-x)) x := by
  have ha : AnalyticAt ℝ (fun z => (expansion f).sum (z-x)) x := by
    refine ⟨expansion f,_,le_rfl,radius_pos hf,?_⟩
    intro y hy
    rw [add_sub_cancel_left]
    exact (expansion f).hasSum hy
  apply ha.congr
  filter_upwards [abs_near hf x] with z hz
  change (∑' d, expansion f d (fun _ => z-x)) = _
  simp_rw [expansion_apply]
  exact (read_grouped hz.of_norm).tsum_eq

theorem analytic_of_mem {u : Space n → ℝ} (h : (↑u : Local x) ∈ (evaluate x).range) :
    AnalyticAt ℝ u x := by
  obtain ⟨f,hf⟩ := h
  exact (analytic_read f.property x).congr (Filter.Germ.coe_eq.mp hf)

end Gromov.Curved.Convergence
