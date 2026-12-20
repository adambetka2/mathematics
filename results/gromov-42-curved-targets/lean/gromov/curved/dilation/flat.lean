module

public import gromov.curved.dilation.path

@[expose] public section

/-! The zero-connection prime is stable and has all map coordinates free. Vanishing there is equivalent to existence of a bounded stable obstruction. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Dilation

open Gromov.Jets Ambient Ambient.Graded MvPolynomial
variable {n q : ℕ} {K : Type} [Field K] [CharZero K]
    {p : Pol n q →+* K} {P : Ideal (Pol n q)}
    {c : ℝ} (z : Fin q → ℝ)

abbrev zeroPrime (n q : ℕ) := RingHom.ker (project (n := n) (q := q))

lemma project_total (i : Fin n) (f : Pol n q) :
    project (total q i f) = Universal.total q i (project f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [total,project,Universal.total]
  | add a b ha hb => simp only [map_add,ha,hb]
  | mul_X a i' ha =>
    have hh : project (total q i (X i')) = Universal.total q i (project (X i')) := by
      rcases i' with ⟨l,b⟩|⟨g,b⟩
      · change project (total q i (Ambient.coord l b)) = _
        rw [map_coord]
        simp [project,Ambient.coord]
      change project (total q i (Ambient.gamma n g b)) = _
      rw [map_gamma]
      simp [project,Ambient.gamma]
    simp only [Derivation.leibniz,smul_eq_mul,map_add,map_mul,hh,ha]

lemma project_partial (t : Universal.Index n q) (f : Pol n q) :
    project (Ambient.diff t f) = pderiv t (project f) := by
  unfold Ambient.diff
  induction f using MvPolynomial.induction_on with
  | C a => simp [project]
  | add a b ha hb => simp only [map_add,ha,hb]
  | mul_X a i ha =>
    rw [pderiv_mul,map_add,map_mul,map_mul,ha,map_mul,pderiv_mul]
    suffices project (pderiv (.inl t) (X i)) = pderiv t (project (X i)) by rw [this]
    cases i <;> simp [project,pderiv_X,Pi.single_apply,apply_ite]

lemma zero_stable (n q : ℕ) : Stable (horizontal q) (zeroPrime n q) := by
  intro i f hf
  change project (total q i f) = 0
  rw [project_total,show project f = 0 from hf,map_zero]

lemma zero_bound (n q : ℕ) : Bounded (zeroPrime n q) := by
  refine ⟨0,fun t _ f hf => ?_⟩
  rw [RingHom.mem_ker,project_partial,show project f = 0 from hf,map_zero]

lemma zero_mobile (n q : ℕ) : mobile (zeroPrime n q) := fun r a _ => (zero_bound' (r,a))
  where
    zero_bound' (t : Universal.Index n q) : ∀ f ∈ zeroPrime n q, Ambient.diff t f ∈ zeroPrime n q :=
      fun f hf => by rw [RingHom.mem_ker,project_partial,show project f = 0 from hf,map_zero]

def Lift (n q : ℕ) : Prop := ∃ f ∈ I n q, project f ≠ 0

theorem failure_iff (hn : 0 < n) :
    ¬ Lift n q ↔ ∃ P : Ideal (Pol n q), P.IsPrime ∧ I n q ≤ P ∧
      Stable (horizontal q) P ∧ Bounded P := by
  constructor
  · intro h
    exact ⟨zeroPrime n q,RingHom.ker_isPrime project,
      fun f hf => show project f = 0 from Classical.byContradiction fun hn => h ⟨f,hf,hn⟩,
      zero_stable n q,zero_bound n q⟩
  rintro ⟨P,hP,hI,hs,hb⟩ ⟨f,hf,he⟩
  obtain ⟨K,hK,p,rfl,_⟩ := fraction_at P hP
  have : CharZero K := (RingHom.charZero_iff
    (p.comp (algebraMap ℚ (Pol n q))).injective).mp inferInstance
  exact he (obstruction hn hs hb hI hf)

end Gromov.Curved.Conormal.Dilation
end
