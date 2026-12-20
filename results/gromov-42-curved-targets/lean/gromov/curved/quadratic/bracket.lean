module

public import gromov.curved.quadratic.action

@[expose] public section

/-! The Hamiltonian of a minor fixes the evaluation point and acts on products by an explicit linear operator. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Quadratic


open MvPolynomial
variable {ι R K : Type} [Fintype ι] [CommRing R] [Algebra ℚ R] [Field K]
    {D : ι → Derivation ℚ R R} {p : MvPolynomial ι R →+* K}
    {J : Ideal (MvPolynomial ι R)} {f : I → MvPolynomial ι R} {z : State K}

def form (D : ι → Derivation ℚ R R) (p : MvPolynomial ι R →+* K)
    (f : I → MvPolynomial ι R) : Form K :=
  fun i j => p (poisson D (f i) (f j))

lemma form_skew : skew (form D p f) := by
  intro i j
  simp only [form,poisson,map_sum,←Finset.sum_neg_distrib,map_sub,neg_sub]

lemma p_sub (D : ι → Derivation ℚ R R) (a b c : MvPolynomial ι R) :
    poisson D (a-b) c = poisson D a c - poisson D b c := by
  simp only [poisson,map_sub,← deriv_apply,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma p_left (D : ι → Derivation ℚ R R) (a b c : MvPolynomial ι R) :
    poisson D (a*b) c = poisson D a c * b + poisson D b c * a := by
  simp only [poisson,pderiv_mul,dx_mul,Finset.sum_mul,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma p_right (D : ι → Derivation ℚ R R) (a b c : MvPolynomial ι R) :
    poisson D a (b*c) = poisson D a b * c + poisson D a c * b := by
  simp only [poisson,pderiv_mul,dx_mul,Finset.sum_mul,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma p_sum {κ : Type} [Fintype κ] (D : ι → Derivation ℚ R R)
    (a : MvPolynomial ι R) (v : κ → MvPolynomial ι R) :
    poisson D a (∑ i, v i) = ∑ i, poisson D a (v i) := by
  simp only [poisson,← deriv_apply,map_sum,Finset.sum_mul,Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]

lemma p_fixed (h : ∀ i, p (f i) = 0) (i : Cut) (v : MvPolynomial ι R) :
    p (poisson D (minor f i) v) = 0 := by
  simp only [minor,product,p_sub,p_left,map_sub,map_add,map_mul,h,mul_zero,add_zero,sub_zero]

lemma p_part (i j : Pair) : Rep p (product f) z (poisson D (product f i) (product f j))
    (part (form D p f) i z j) := by
  have he : poisson D (product f i) (product f j) =
      poisson D (f i.1) (f j.1) • product f (i.2,j.2) +
      poisson D (f i.2) (f j.1) • product f (i.1,j.2) +
      poisson D (f i.1) (f j.2) • product f (j.1,i.2) +
      poisson D (f i.2) (f j.2) • product f (j.1,i.1) := by
    simp only [product,p_left,p_right,smul_eq_mul]
    ring
  rw [he]
  unfold part form
  refine Rep.add (Rep.add (Rep.add ?_ ?_) ?_) ?_ <;> exact Rep.smul _ (Rep.base _)

lemma p_step (i : Cut) (j : Pair) : Rep p (product f) z (poisson D (minor f i) (product f j))
    (step (form D p f) i z j) := by
  rw [minor,p_sub]
  exact rep_sub (p_part _ _) (p_part _ _)

def Closed (D : ι → Derivation ℚ R R) (J : Ideal (MvPolynomial ι R)) :=
  ∀ F ∈ J, ∀ G ∈ J, poisson D F G ∈ J

lemma stable (hJ : Closed D J) (hm : ∀ i, minor f i ∈ J) (hf : ∀ i, p (f i) = 0)
    (h : Witness p J (product f) z) (i : Cut) :
    Witness p J (product f) (step (form D p f) i z) := by
  intro c hc
  have hh (j : Pair) : Rep p (product f) z
      (poisson D (minor f i) (c j • product f j)) (p (c j) * step (form D p f) i z j) := by
    rw [smul_eq_mul,p_right,mul_comm _ (c j)]
    have hk := ((Rep.base (p := p) (v := product f) (x := z) j).smul
      (poisson D (minor f i) (c j))).add ((p_step (D := D) i j).smul (c j))
    rw [p_fixed hf,zero_mul,zero_add] at hk
    exact hk
  apply (Rep.sum hh).zero h
  rw [← p_sum]
  exact hJ _ (hm i) _ hc

theorem obstruction (hp : J.IsPrime) (hl : J ≤ RingHom.ker p)
    (hJ : Closed D J) (hm : ∀ i, minor f i ∈ J) (hf : ∀ i, p (f i) = 0)
    (hn : ∃ i j, form D p f i j ≠ 0) : ∃ z, z ≠ 0 ∧ invisible (form D p f) z := by
  obtain ⟨i,j,hij⟩ := hn
  have hv : multipliers J (product f) ≤ RingHom.ker p := by
    intro a ha
    by_contra ht
    have hu (k) : f k ∈ J := hp.mem_of_pow_mem 2 (by
      rw [pow_two]
      exact (hp.mem_or_mem (show a * (f k * f k) ∈ J from ha (k,k))).resolve_left
        (fun h => ht (hl h)))
    exact hij (hl (hJ _ (hu i) _ (hu j)))
  obtain ⟨z,hz,h⟩ := witness hv
  have H := fun {y : State K} (hy : Witness p J (product f) y) => stable hJ hm hf hy
  exact ⟨z,hz,symmetric h,detected hm h,fun a => detected hm (H h a),
    fun a b => detected hm (H (H h b) a),fun a b c => detected hm (H (H (H h c) b) a)⟩

end Gromov.Curved.Conormal.Quadratic
end
