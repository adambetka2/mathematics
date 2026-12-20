module

public import gromov.curved.orbit.digits

@[expose] public section

/-! Three shifts encode multiplication by the three scalar parameters. The total degree tracks the power of the third parameter. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Orbit

variable {K : Type} [Field K]
variable {a : Input K} {d b c : ℕ} {k l : ℤ} {u v : K}

lemma shift (h : Code a d b k u) (f : Mon ↪ Mon) (r : ℤ) (s : K)
    (ht : ∀ i, width i ≤ d → width (f i) ≤ d+1)
    (he : ∀ i, a.radix ^ index (f i) = r * a.radix ^ index i)
    (hv : ∀ i, width i ≤ d → term a (d+1) (f i) = s * term a d i) :
    Code a (d+1) b (r*k) (s*u) := by
  obtain ⟨p,hp,rfl,rfl⟩ := h
  refine ⟨p.embDomain f,?_,?_,?_⟩
  · intro j hj
    by_cases hm : j ∈ Set.range f
    · obtain ⟨i,rfl⟩ := hm
      rw [Finsupp.mem_support_iff,Finsupp.embDomain_apply_self] at hj
      rw [Finsupp.embDomain_apply_self]
      have := hp i (Finsupp.mem_support_iff.mpr hj)
      exact ⟨ht i this.1,this.2⟩
    exact (Finsupp.mem_support_iff.mp hj (Finsupp.embDomain_of_notMem_range _ _ _ hm)).elim
  · simp only [pack,Finsupp.linearCombination_apply,Finsupp.sum_embDomain]
    simp only [Finsupp.sum,
      smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [he]; ring
  simp only [read,Finsupp.linearCombination_apply,Finsupp.sum_embDomain]
  simp only [Finsupp.sum,
    zsmul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi => by rw [hv i (hp i hi).1]; ring

lemma Code.x (h : Code a d b k u) : Code a (d+1) b (a.radix*k) (a.x*u) := by
  apply shift h ⟨fun i => (i.1+1,i.2),by rintro ⟨i,j⟩ ⟨l,m⟩; simp⟩
  · intro i hi; change i.1+1+i.2.1 ≤ _; unfold width at hi; omega
  · intro i
    change a.radix ^ (i.1+1+6*i.2.1+36*i.2.2) = _
    rw [show i.1+1+6*i.2.1+36*i.2.2 = index i+1 by unfold index; omega,pow_succ']
  intro i _
  change term a (d+1) (i.1+1,i.2) = _
  simp only [term,width,pow_succ,add_right_comm i.1 1,Nat.add_sub_add_right]; ring

lemma Code.y (h : Code a d b k u) : Code a (d+1) b (a.radix^6*k) (a.y*u) := by
  apply shift h ⟨fun i => (i.1,i.2.1+1,i.2.2),by rintro ⟨i,j,k⟩ ⟨l,m,n⟩; simp⟩
  · intro i hi; change i.1+(i.2.1+1) ≤ _; unfold width at hi; omega
  · intro i
    change a.radix ^ (i.1+6*(i.2.1+1)+36*i.2.2) = _
    rw [show i.1+6*(i.2.1+1)+36*i.2.2 = 6+index i by unfold index; omega,pow_add]
  intro i _
  change term a (d+1) (i.1,i.2.1+1,i.2.2) = _
  simp only [term,width,pow_succ,← Nat.add_assoc,Nat.add_sub_add_right]; ring

lemma Code.z (h : Code a d b k u) : Code a (d+1) b k (a.z*u) := by
  have hh := shift h (Function.Embedding.refl _) 1 a.z (fun _ hi => by exact Nat.le_succ_of_le hi)
    (fun i => (one_mul _).symm) (by
      intro i hi
      simp only [Function.Embedding.refl_apply,term,show d+1-width i = d-width i+1 by omega,pow_succ]
      ring)
  rwa [one_mul] at hh

end Gromov.Curved.Conormal.Orbit
end
