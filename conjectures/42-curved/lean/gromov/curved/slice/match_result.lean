module

public import gromov.curved.slice.combine

@[expose] public section

/-! Recover a positive partial derivative on an arbitrary finite polynomial list while fixing the translated covector. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Slice
open MvPowerSeries

open Gromov.Jets Ambient
variable {n q : ℕ} {K : Type} [Field K] [CharZero K]
    {p : Pol n q →+* K} {ξ : Fin n → K}

variable {η : Fin n → ℚ} {l : Fin q} {a : MI n} {δ : Derivation ℚ K K}
variable {L : Type} [Field L] [CharZero L] {π : Plane n K →+* L}

abbrev position (π : Plane n K →+* L) (p : Pol n q →+* K) (ξ : Fin n → K) (η : Fin n → ℚ) :=
  π.comp (pull p ξ η)

abbrev pencil (K : Type) [Field K] [CharZero K] (ξ : Fin n → K) (η : Fin n → ℚ) (i : Fin n) :
    Plane n K := C (ξ i) + X none * C (algebraMap ℚ K (η i))

def Answers (B : Pol n q →+* Plane n K) (π : Plane n K →+* L)
    (v : Plane n K → L) (t : Universal.Index n q) (f : Pol n q) :=
  v (B f) = π (B (Ambient.diff t f))

variable {B : Pol n q →+* Plane n K}

omit [CharZero L] in
lemma finite_list (B : Pol n q →+* Plane n K) (π : Plane n K →+* L) (t : Universal.Index n q)
    (f : Pol n q) :
    ∃ s : Finset (MI n), ∀ v ∈ motions π,
      (∀ r : ℝ, Answers B π v t (MvPolynomial.C r)) →
      (∀ g k, Answers B π v t (Ambient.gamma n g k)) →
      (∀ r b, b ∈ s → Answers B π v t (Ambient.coord r b)) → Answers B π v t f := by
  induction f using MvPolynomial.induction_on with
  | C r => exact ⟨∅,fun _ _ hc _ _ => hc r⟩
  | add f g hf hg =>
    obtain ⟨s,hs⟩ := hf
    obtain ⟨u,hu⟩ := hg
    refine ⟨s ∪ u,fun v hv hc hγ ht => ?_⟩
    have hh := hs v hv hc hγ (fun r b h => ht _ _ (Finset.mem_union_left _ h))
    have hi := hu v hv hc hγ (fun r b h => ht _ _ (Finset.mem_union_right _ h))
    obtain ⟨z,c,rfl⟩ := present hv
    unfold Answers Ambient.diff at *
    rw [map_add,sample_add,hh,hi,map_add,map_add,map_add]
  | mul_X f x hf =>
    obtain ⟨s,hs⟩ := hf
    let d : MI n := match x with | .inl t => t.2 | .inr _ => 0
    refine ⟨insert d s,fun v hv hc hγ ht => ?_⟩
    have hh := hs v hv hc hγ (fun r b h => ht _ _ (Finset.mem_insert_of_mem h))
    have hi : Answers B π v t (MvPolynomial.X x) := by
      rcases x with ⟨r,b⟩|⟨g,b⟩
      · exact ht r b (Finset.mem_insert_self _ _)
      · exact hγ g b
    obtain ⟨z,c,rfl⟩ := present hv
    unfold Answers Ambient.diff at hh hi ⊢
    rw [map_mul,sample_mul,hh,hi,Derivation.leibniz,smul_eq_mul,smul_eq_mul,
      map_add,map_add,map_mul,map_mul,map_mul,map_mul]

lemma real_const (r : ℝ) :
    pull p ξ η (MvPolynomial.C r) = C (p (MvPolynomial.C r)) := by
  ext d
  induction d using power_induction with
  | base => rw [coeff_zero_eq_constantCoeff_apply,pull,base_const,coeff_zero_eq_constantCoeff_apply,
      constantCoeff_C]
  | step a j _ =>
    apply next_coeff j
    rw [pderiv_C,pull]
    cases j with
    | none => rw [base_none]
    | some i =>
      have hh : horizontal q i (MvPolynomial.C r) = (0 : Pol n q) := by
        simp [horizontal,total]
      rw [base_some,hh,map_zero]

lemma vary_pencil (hξ : ∀ i, δ (ξ i) = 0) (i : Fin n) :
    vary δ (pencil K ξ η i) = 0 := by
  rw [pencil,map_add,vary_C,hξ,map_zero,zero_add,Derivation.leibniz,vary_C,
    Derivation.map_algebraMap,map_zero,vary_X,smul_zero,smul_zero,add_zero]

lemma realize_one (hb : Bounded (RingHom.ker p)) (hx : ∃ i, π (X (some i)) ≠ 0)
    {t : Universal.Index n q} (ht : t.2 ≠ 0) (s : Finset (MI n)) :
    ∃ v ∈ motions π, (∀ i, v (pencil K ξ η i) = 0) ∧
      (∀ r : ℝ, Answers (pull p ξ η) π v t (MvPolynomial.C r)) ∧
      (∀ g k, Answers (pull p ξ η) π v t (Ambient.gamma n g k)) ∧
      (∀ r b, b ∈ s → Answers (pull p ξ η) π v t (Ambient.coord r b)) := by
  obtain ⟨m,hm⟩ := high hb ξ
  obtain ⟨A,c,hc⟩ := interpolate hx (m+1) (insert 0 s) (fun b => if b = t.2 then 1 else 0)
  choose d hd he using fun a : A => hm t.1 a.val.val (le_trans (Nat.le_succ _) a.val.property)
  refine ⟨_,sampled π (fun a => vary (d a)) c,?_,?_,?_,?_⟩
  · intro i
    exact Finset.sum_eq_zero fun a _ => by rw [vary_pencil (he a),map_zero,mul_zero]
  · intro r
    simp only [Answers,sample,real_const,vary_C,hd,Ambient.diff,MvPolynomial.pderiv_C,map_zero,
      mul_zero,Finset.sum_const_zero]
  · intro g k
    have ha (a : A) : a.val.val ≠ 0 := by
      intro hz
      have hh := a.val.property
      simp [hz,deg] at hh
    have hh := hc 0 (Finset.mem_insert_self _ _)
    rw [ite_eq_right (Ne.symm ht)] at hh
    unfold Answers sample
    simp only [fun a => background (ξ := ξ) (η := η) (hd a) (ha a) g k,map_mul,
      mul_left_comm (c _) (π (pull _ _ _ _)),← Finset.mul_sum,hh,mul_zero]
    simp [Ambient.diff,Ambient.gamma]
  · intro r b h
    have hh := hc b (Finset.mem_insert_of_mem h)
    have hu : Ambient.diff t (Ambient.coord r b) = if r = t.1 ∧ b = t.2 then 1 else 0 := by
      rcases t with ⟨l,u⟩
      simp [Ambient.diff,Ambient.coord,Pi.single_apply]
    unfold Answers sample
    rw [hu]
    simp only [fun a => impulse (ξ := ξ) (η := η) (hd a) r b]
    by_cases hr : r = t.1
    · simp only [hr,ite_true,true_and,hh,apply_ite π,apply_ite (pull p ξ η),map_zero,map_one]
    · simp [hr]

theorem realize_list {ι : Type} [Fintype ι]
    (hb : Bounded (RingHom.ker p)) (hx : ∃ i, π (X (some i)) ≠ 0)
    {t : Universal.Index n q} (ht : t.2 ≠ 0) (f : ι → Pol n q) :
    ∃ v ∈ motions π, (∀ i, v (pencil K ξ η i) = 0) ∧
      ∀ j, v (pull p ξ η (f j)) = position π p ξ η (Ambient.diff t (f j)) := by
  classical
  choose s hs using fun j => finite_list (pull p ξ η) π t (f j)
  obtain ⟨v,hv,he,hc,hγ,hr⟩ := realize_one (ξ := ξ) (η := η) hb hx ht (Finset.univ.biUnion s)
  exact ⟨v,hv,he,fun j => hs j v hv hc hγ (fun r b h =>
    hr r b (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,h⟩))⟩

end Gromov.Curved.Conormal.Slice
end
