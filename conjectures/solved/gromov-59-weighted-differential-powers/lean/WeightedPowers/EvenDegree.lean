module

public import WeightedPowers.Degree

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Wave3.Weighted.EvenPowers

open MvPolynomial

variable {n p d : ℕ}

lemma below_top {P : Poly n} {k : ℕ} (hk : 0 < k) (h : P.totalDegree ≤ k) :
    (P - homogeneousComponent k P).totalDegree < k := by
  by_cases hz : P - homogeneousComponent k P = 0
  · simpa [hz] using hk
  obtain ⟨m,hm,hd⟩ := deg_attained hz
  rw [mem_support_iff,AddMonoidAlgebra.coeff_sub_apply,coeff_homogeneousComponent] at hm
  split at hm
  · simp at hm
  next hne =>
    rw [sub_zero] at hm
    exact hd.trans_lt (lt_of_le_of_ne ((deg_le (mem_support_iff.mpr hm)).trans h) hne)

lemma below_power {P Q : Poly n} {k : ℕ} (hP : P.totalDegree ≤ k) (hQ : Q.totalDegree ≤ k)
    (h : (P-Q).totalDegree < k) (hp : 0 < p) :
    (P^p-Q^p).totalDegree < k*p := by
  induction p, hp using Nat.le_induction with
  | base => simpa
  | succ p _ ih =>
    rw [pow_succ,pow_succ,show P^p*P-Q^p*Q = (P^p-Q^p)*P+Q^p*(P-Q) from by ring,
      Nat.mul_succ]
    apply lt_of_le_of_lt (totalDegree_add _ _)
    apply max_lt
    · exact lt_of_le_of_lt (totalDegree_mul _ _) (Nat.add_lt_add_of_lt_of_le ih hP)
    apply lt_of_le_of_lt (totalDegree_mul _ _)
    refine Nat.add_lt_add_of_le_of_lt ?_ h
    exact (totalDegree_pow _ _).trans (by rw [Nat.mul_comm k _]; exact Nat.mul_le_mul_left _ hQ)

lemma top_power {P : Poly n} {k : ℕ} (hk : 0 < k) (hP : P.totalDegree ≤ k) (hp : 0 < p) :
    homogeneousComponent (k*p) (P^p) = homogeneousComponent k P ^ p := by
  have hh := homogeneousComponent_isHomogeneous k P
  have hd := below_power hP hh.totalDegree_le (below_top hk hP) hp
  have e := homogeneousComponent_eq_zero _ _ hd
  rw [map_sub,homogeneousComponent_eq_self (hh.pow p)] at e
  exact sub_eq_zero.mp e

theorem even_degree {ι : Type} [Fintype ι] {P : ι → Poly n}
    (hp : 0 < p) (he : Even p) (hd : (∑ i, P i ^ p).totalDegree ≤ d) (i : ι) :
    (P i).totalDegree ≤ d/p := by
  classical
  let k := Finset.univ.sup (fun j => (P j).totalDegree)
  have hk (j : ι) : (P j).totalDegree ≤ k := Finset.le_sup
    (f := fun j => (P j).totalDegree) (Finset.mem_univ _)
  apply (hk i).trans
  by_contra! h
  have hk0 : 0 < k := lt_of_le_of_lt (Nat.zero_le _) h
  have hi := hd.trans_lt ((Nat.div_lt_iff_lt_mul hp).mp h)
  have htop := homogeneousComponent_eq_zero _ _ hi
  rw [map_sum] at htop
  obtain ⟨j,_,hj⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset ι)
    ⟨i,Finset.mem_univ _⟩ (fun j => (P j).totalDegree)
  change k = (P j).totalDegree at hj
  have hz : homogeneousComponent k (P j) = 0 := by
    apply MvPolynomial.funext
    intro x
    have hs := congrArg (eval x) htop
    rw [map_sum,map_zero] at hs
    have hf (l : ι) : eval x (homogeneousComponent (k*p) (P l ^ p)) =
        (eval x (homogeneousComponent k (P l)))^p := by
      rw [top_power hk0 (hk l) hp,map_pow]
    simp_rw [hf] at hs
    have h₀ := (Finset.sum_eq_zero_iff_of_nonneg
      (fun l _ => he.pow_nonneg (eval x (homogeneousComponent k (P l))))).mp hs j
        (Finset.mem_univ _)
    rw [map_zero]
    exact eq_zero_of_pow_eq_zero h₀
  have hlt := below_top hk0 (hk j)
  rw [hz,sub_zero,← hj] at hlt
  exact lt_irrefl _ hlt

theorem bounded_power {ι : Type} [Fintype ι] {P : ι → Poly n}
    (hp : 0 < p) (he : Even p) (hd : Degree d (fun x => ∑ i, (eval x (P i))^p)) (i : ι) :
    (P i).totalDegree ≤ d/p := by
  obtain ⟨Q,hq,eq⟩ := hd
  have h : ∑ i, P i ^ p = Q := by
    apply MvPolynomial.funext
    intro x
    simpa [applyPoly] using (congrFun eq x).symm
  exact even_degree hp he (h.symm ▸ hq) i

end Wave3.Weighted.EvenPowers
end
