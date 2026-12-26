module

public import WeightedPowers.EvenDegree
public import WeightedPowers.Signs

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Wave3.Weighted.EvenPowers

open MvPolynomial

variable {n p d : ℕ}

lemma polynomial_iff {T : Form ℝ n} :
    WeightedSum (polynomials ℝ n) p T ↔ Restricted false false p T := by
  constructor
  · rintro ⟨m,f,g,hf,hg,h⟩
    choose P hP using fun i => poly_of_mem (hf i)
    choose Q hQ using fun i => poly_of_mem (hg i)
    refine ⟨m,P,Q,fun _ => by simp [SignRule],fun x v => ?_⟩
    simpa [atom,mul_pow,hP,hQ] using h x v
  rintro ⟨m,P,Q,_,h⟩
  refine ⟨m,applyPoly ∘ P,applyPoly ∘ Q,fun _ => applyPoly_mem _,fun _ => applyPoly_mem _,?_⟩
  intro x v
  simpa [atom,mul_pow] using h x v

lemma constant_atom (P Q : Poly n) (hp : 0 < p) (h : Q.totalDegree = 0) :
    atom p P Q = 0 := by
  rw [totalDegree_eq_zero_iff_eq_C.mp h]
  funext w
  simp [atom,applyPoly_C,zero_pow hp.ne']

lemma trivial_atom (Q : Poly n) (hp : 0 < p) : atom p 0 Q = 0 := by
  funext w
  simp [atom,applyPoly,zero_pow hp.ne']

lemma atom_nonzero {P Q : Poly n} (p : ℕ) (hP : P ≠ 0) (hQ : 0 < Q.totalDegree) :
    atom p P Q ≠ 0 := by
  obtain ⟨i,hi,_⟩ := top_partial hQ
  intro h
  apply pow_ne_zero p (mul_ne_zero hP hi)
  apply MvPolynomial.funext
  intro x
  have hh := congrFun h (x,Pi.single i 1)
  rwa [atom_evaluate,partial_eq,Pi.zero_apply,← map_zero (eval x)] at hh

lemma linear_degree (a : Point n) : (linearForm a).totalDegree ≤ 1 := by
  apply totalDegree_finsetSum_le
  intro i _
  exact (totalDegree_mul _ _).trans (by simp)

lemma degree_zero : Degree d (fun _ : Point n => (0:ℝ)) :=
  ⟨0,by simp,by funext x; simp [applyPoly]⟩

lemma degree_sum {ι : Type} [Fintype ι] {f : ι → Point n → ℝ}
    (h : ∀ i, Degree d (f i)) : Degree d (fun x => ∑ i, f i x) := by
  choose P hP he using h
  refine ⟨∑ i, P i,totalDegree_finsetSum_le (fun i _ => hP i),?_⟩
  funext x
  simp only [applyPoly, map_sum]
  exact Finset.sum_congr rfl fun i _ => congrFun (he i) x

lemma atom_bounded {P Q : Poly n} (hp : 0 < p) (hs : small p d P Q) :
    BoundedForm p d (atom p P Q) := by
  constructor
  · intro v
    by_cases h : Q.totalDegree = 0
    · rw [constant_atom P Q hp h]
      exact degree_zero
    refine ⟨(P * directional Q v)^p, ?_,funext fun x => (atom_evaluate _ _ _ _ _).symm⟩
    refine (totalDegree_pow _ _).trans ?_
    rw [mul_comm,← Nat.le_div_iff_mul_le hp]
    exact (totalDegree_mul _ _).trans (by
      have := directional_degree Q v
      unfold small at hs
      omega)
  intro x
  let L := fderiv ℝ (applyPoly Q) x
  let a := fun i => L (Pi.single i 1)
  refine ⟨(C (applyPoly P x) * linearForm a)^p,?_ ,?_⟩
  · refine (totalDegree_pow _ _).trans ?_
    have h : (C (applyPoly P x) * linearForm a).totalDegree ≤ 1 :=
      (totalDegree_mul _ _).trans (by simpa using linear_degree a)
    simpa using Nat.mul_le_mul_left p h
  funext v
  rw [applyPoly,map_pow,map_mul,eval_C,linearForm_apply,atom]
  exact congrArg (fun r => (applyPoly P x * r)^p) (expand L v).symm

lemma bounded_sum {ι : Type} [Fintype ι] {F : ι → Form ℝ n}
    (h : ∀ i, BoundedForm p d (F i)) : BoundedForm p d (fun w => ∑ i, F i w) :=
  ⟨fun v => degree_sum (f := fun i x => F i (x,v)) fun i => (h i).1 v,
    fun x => degree_sum (f := fun i v => F i (x,v)) fun i => (h i).2 x⟩


lemma degree_pair {ι : Type} [Fintype ι] {P Q : ι → Poly n} {T : Form ℝ n}
    (hp : 0 < p) (he : Even p) (ht : BoundedForm p d T)
    (h : ∀ x v, ∑ i, atom p (P i) (Q i) (x,v) = T (x,v))
    (i : ι) (hne : atom p (P i) (Q i) ≠ 0) : small p d (P i) (Q i) := by
  have ha : P i ≠ 0 := by intro e; exact hne (e ▸ trivial_atom _ hp)
  have hb : 0 < (Q i).totalDegree := Nat.pos_of_ne_zero fun e => hne (constant_atom _ _ hp e)
  obtain ⟨j,hj,hdeg⟩ := top_partial hb
  let v : Point n := Pi.single j 1
  have ht' : Degree d (fun x => ∑ l, (eval x (P l * directional (Q l) v))^p) := by
    convert ht.1 v using 1
    funext x
    rw [← h x v]
    simp [atom_evaluate]
  have hg := bounded_power hp he ht' i
  simp only [v,partial_eq,totalDegree_mul_of_isDomain ha hj] at hg
  unfold small
  omega

lemma limited {a b : Bool} {T : Form ℝ n} (hp : 0 < p) (he : Even p)
    (ht : BoundedForm p d T) (h : Restricted a b p T) :
    ∃ (m : ℕ) (P Q : Fin m → Poly n), (∀ i, small p d (P i) (Q i) ∧ SignRule a b (P i) (Q i)) ∧
      ∀ x v, ∑ i, atom p (P i) (Q i) (x,v) = T (x,v) := by
  classical
  obtain ⟨m,P,Q,hr,hw⟩ := h
  let A (i) := atom p (P i) (Q i)
  let f (i) := if A i = 0 then (1:Poly n) else P i
  let g (i) := if A i = 0 then (1:Poly n) else Q i
  refine ⟨m,f,g,fun i => ?_,fun x v => ?_⟩
  · by_cases hi : A i = 0
    · simp [f,g,hi,small,SignRule,applyPoly]
    simpa [f,g,hi] using And.intro (degree_pair hp he ht hw i hi) (hr i)
  rw [← hw x v]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : A i = 0
  · simp [f,g,hi,constant_atom (1:Poly n) 1 hp (by simp)]
    exact (congrFun hi (x,v)).symm
  simp [f,g,hi]

lemma some_bound {a b : Bool} {T : Form ℝ n} (hp : 0 < p) (h : Restricted a b p T) :
    ∃ d : ℕ, BoundedForm p d T := by
  obtain ⟨m,P,Q,_,hw⟩ := h
  let k := Finset.univ.sup fun i => (P i).totalDegree + (Q i).totalDegree
  have hs (i) : small p (k*p) (P i) (Q i) := by
    unfold small
    rw [Nat.mul_div_cancel _ hp]
    exact (Finset.le_sup (f := fun i => (P i).totalDegree + (Q i).totalDegree)
      (Finset.mem_univ i)).trans (Nat.le_succ _)
  have hT : T = (fun w => ∑ i, atom p (P i) (Q i) w) := funext fun w => (hw w.1 w.2).symm
  rw [hT]
  exact ⟨k*p,bounded_sum fun i => atom_bounded hp (hs i)⟩

end Wave3.Weighted.EvenPowers
end
