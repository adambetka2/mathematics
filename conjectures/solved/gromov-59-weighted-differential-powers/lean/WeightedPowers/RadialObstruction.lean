module

public import WeightedPowers.Bounds

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Wave3.Weighted.EvenPowers

open MvPolynomial

variable {n p d : ℕ}

lemma degree_constant {f : Point n → ℝ} (h : Degree 0 f) (x y : Point n) : f x = f y := by
  obtain ⟨P,hP,rfl⟩ := h
  rw [totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hP),applyPoly_C]

theorem radial_rigidity {T : Form ℝ n} (hp : 0 < p) (he : Even p)
    (ht : Degree p (fun x => T (x,x))) (h : WeightedSum (polynomials ℝ n) p T)
    (x y v : Point n) : T (x,v) = T (y,v) := by
  obtain ⟨m,P,Q,_,hw⟩ := polynomial_iff.mp h
  have hd : Degree p (fun z => ∑ i, (eval z (P i * radial (Q i))) ^ p) := by
    convert ht using 1
    funext z
    rw [← hw z z]
    simp only [atom,radial_apply,map_mul,applyPoly]
  rw [← hw x v,← hw y v]
  apply Finset.sum_congr rfl
  intro i _
  by_cases ha : P i = 0
  · rw [ha,trivial_atom _ hp]
    rfl
  by_cases hb : (Q i).totalDegree = 0
  · rw [constant_atom _ _ hp hb]
    rfl
  have hv := bounded_power hp he hd i
  obtain ⟨h₁,h₂⟩ := radial_degree (Nat.pos_of_ne_zero hb)
  rw [totalDegree_mul_of_isDomain ha h₁,h₂,Nat.div_self hp] at hv
  have hs : small p 0 (P i) (Q i) := by simpa [small] using hv
  exact degree_constant ((atom_bounded hp hs).1 v) x y

lemma plane_radial (p : ℕ) (hp : 0 < p) :
    Degree p (fun x => planeForm p (x,x)) := by
  refine ⟨X (0:Fin 2)^p + X (1:Fin 2)^p, (totalDegree_add _ _).trans (by simp),?_⟩
  funext x
  simp [applyPoly,planeForm,mul_comm,zero_pow hp.ne']

lemma tensor_power {f : Form ℝ n} (h : f ∈ tensors (polynomials ℝ n) 1) (p : ℕ) :
    f^p ∈ tensors (polynomials ℝ n) p := by
  induction p with
  | zero =>
    rw [pow_zero]
    exact scalar (a := 1) (Subalgebra.one_mem _)
  | succ p ih =>
    rw [pow_succ]
    exact product ih h

lemma linear_term (i : Fin n) (a : Point n → ℝ) (ha : a ∈ polynomials ℝ n) :
    (fun w : Point n × Point n => a w.1 * w.2 i) ∈ tensors (polynomials ℝ n) 1 :=
  pureTerm (b := fun v => v i) ha (Wave3.linear (L := covectors ℝ n) ⟨ContinuousLinearMap.proj i,rfl⟩)

lemma plane_tensor (p : ℕ) : planeForm p ∈ tensors (polynomials ℝ 2) p := by
  have hc (i : Fin 2) : (fun x : Point 2 => x i) ∈ polynomials ℝ 2 :=
    (polynomial_closed 2).lin (ContinuousLinearMap.proj i)
  have he (i : Fin 2) : (fun w : Point 2 × Point 2 => w.2 i) ∈ tensors (polynomials ℝ 2) 1 :=
    by simpa using linear_term i 1 (Subalgebra.one_mem _)
  have hm := Submodule.sub_mem (tensors (polynomials ℝ 2) 1)
    (linear_term 1 _ (hc 0)) (linear_term 0 _ (hc 1))
  exact Submodule.add_mem _ (Submodule.add_mem _ (tensor_power (he 0) p) (tensor_power (he 1) p))
    (tensor_power hm p)

lemma plane_positive (he : Even p) (x v : Point 2) (hv : v ≠ 0) :
    0 < planeForm p (x,v) := by
  have hh : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra! e
    apply hv
    funext i
    fin_cases i
    · exact e.1
    exact e.2
  apply add_pos_of_pos_of_nonneg _ (he.pow_nonneg _)
  rcases hh with h | h
  · exact add_pos_of_pos_of_nonneg (he.pow_pos h) (he.pow_nonneg _)
  exact add_pos_of_nonneg_of_pos (he.pow_nonneg _) (he.pow_pos h)

theorem positive_obstruction : PositiveObstruction := by
  intro p hp he
  refine ⟨plane_tensor p,plane_positive he,?_⟩
  intro h
  have hp₀ : 0 < p := by omega
  have hh := radial_rigidity hp₀ he (plane_radial p hp₀) h
    (Pi.single 0 1) 0 (Pi.single 1 1)
  norm_num [planeForm,Pi.single_apply,zero_pow hp₀.ne'] at hh

end Wave3.Weighted.EvenPowers
end
