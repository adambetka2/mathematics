module

public import gromov.curved.convergence.value

@[expose] public section

/-! From unordered monomials to ordered coordinate multilinear maps.
One ordering per monomial suffices in this direction. -/

set_option autoImplicit false
noncomputable section

open scoped BigOperators
open MvPowerSeries

namespace Gromov.Curved.Convergence

open Filter Topology

variable {n k d : ℕ} {a b : Multi n} {f g : Series n} {c : ℝ} {x y : Space n}

def index (I : Fin d → Fin n) : Multi n := ∑ j, Finsupp.single (I j) 1

lemma index_apply (I : Fin d → Fin n) (i : Fin n) :
    index I i = (Finset.univ.filter fun j => I j = i).card := by
  simp [index,sum_apply,Finsupp.single_apply,eq_comm]

lemma index_degree (I : Fin d → Fin n) : Finsupp.degree (index I) = d := by
  simp [index,Finsupp.degree_single]

lemma tuple_exists (h : Finsupp.degree a = d) : ∃ I : Fin d → Fin n, index I = a := by
  let m := Finsupp.toMultiset a
  let l := m.toList
  have he : l.length = d := by
    have hh : (↑l : Multiset (Fin n)) = m := Multiset.coe_toList _
    rw [← h]
    change (↑l : Multiset (Fin n)).card = _
    rw [hh,Finsupp.card_toMultiset]
    rfl
  rw [← he]
  refine ⟨l.get,?_⟩
  ext i
  rw [index_apply,← List.count_ofFn,List.ofFn_get,← Multiset.coe_count]
  exact (congrArg (Multiset.count i) (Multiset.coe_toList m)).trans (Finsupp.count_toMultiset a i)

lemma power_index (x : Space n) (I : Fin d → Fin n) :
    power x (index I) = ∏ j, x (I j) := by
  rw [power,← Finset.prod_fiberwise Finset.univ I (fun j => x (I j))]
  apply Finset.prod_congr rfl
  intro i _
  rw [index_apply,← Finset.prod_const]
  exact Finset.prod_congr rfl fun j hj => congrArg x (Finset.mem_filter.mp hj).2.symm

def group (n d : ℕ) : Finset (Multi n) :=
  Finset.univ.image (index (d := d))

lemma in_group : a ∈ group n d ↔ Finsupp.degree a = d := by
  constructor
  · intro h
    obtain ⟨I,_,rfl⟩ := Finset.mem_image.mp h
    exact index_degree I
  · intro h
    obtain ⟨I,rfl⟩ := tuple_exists h
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

abbrev Map (n d : ℕ) := ContinuousMultilinearMap ℝ (fun _ : Fin d => Space n) ℝ

def productMap (I : Fin d → Fin n) : Map n d :=
  (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin d) ℝ).compContinuousLinearMap
    (fun j => ContinuousLinearMap.proj (I j))

lemma product_apply (I : Fin d → Fin n) (u : Fin d → Space n) :
    productMap I u = ∏ j, u j (I j) := rfl

lemma product_norm (I : Fin d → Fin n) : ‖productMap I‖ ≤ 1 := by
  apply ContinuousMultilinearMap.opNorm_le_bound zero_le_one
  intro u
  rw [product_apply,one_mul,norm_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => norm_le_pi_norm _ _)

def coord (d : ℕ) (a : Multi n) : Map n d :=
  if h : Finsupp.degree a = d then productMap (tuple_exists h).choose else 0

lemma coord_norm (d : ℕ) (a : Multi n) : ‖coord d a‖ ≤ 1 := by
  unfold coord
  split
  · exact product_norm _
  · simp

lemma coord_apply (h : a ∈ group n d) (x : Space n) :
    coord d a (fun _ => x) = power x a := by
  have hd := in_group.mp h
  rw [coord,dite_eq_left hd,product_apply]
  exact (power_index x (tuple_exists hd).choose).symm.trans
    (congrArg (power x) (tuple_exists hd).choose_spec)

def expansion (f : Series n) : FormalMultilinearSeries ℝ (Space n) ℝ :=
  fun d => ∑ a ∈ group n d, coeff a f • coord d a

lemma expansion_apply (f : Series n) (d : ℕ) (y : Space n) :
    expansion f d (fun _ => y) = ∑ a ∈ group n d, summand f y a := by
  rw [expansion,sum_apply]
  exact Finset.sum_congr rfl fun a ha => by
    rw [smul_apply,coord_apply ha,smul_eq_mul,summand]

lemma expansion_bound (f : Series n) (d : ℕ) :
    ‖expansion f d‖ ≤ ∑ a ∈ group n d, |coeff a f| := by
  unfold expansion
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro a _
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (coord_norm _ _)

end Gromov.Curved.Convergence
