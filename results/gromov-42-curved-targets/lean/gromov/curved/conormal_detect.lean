module

public import gromov.curved.conormal_pure

@[expose] public section

/-! Either a prime has n+1 triangular conditions in positive map derivatives, or every ambient Hessian row admits all the required probes. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal
open MvPolynomial

namespace Ambient
open Gromov.Jets
variable {n q : ℕ}

variable {P : Ideal (Pol n q)}

def evalD (f : Pol n q) : Derivation ℝ (Pol n q) (Pol n q) →ₗ[Pol n q] Pol n q where
  toFun := fun d => d f
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

lemma decompose (d : Derivation ℝ (Pol n q) (Pol n q)) (f : Pol n q) :
    d f = ∑ t ∈ f.vars, d (X t) * pderiv t f := by
  classical
  let v : Derivation ℝ (Pol n q) (Pol n q) := ∑ t ∈ f.vars, d (X t) • pderiv (R := ℝ) t
  have he (z : Pol n q) : v z = ∑ t ∈ f.vars, d (X t) * pderiv t z := by
    change evalD z v = _
    rw [show v = _ from rfl,map_sum]
    exact Finset.sum_congr rfl fun _ _ => rfl
  rw [← he]
  apply derivation_eq_of_forall_mem_vars
  intro i hi
  rw [he]
  simp [pderiv_X,Pi.single_apply,mul_ite,hi]

def diff (t : Universal.Index n q) (f : Pol n q) := pderiv (.inl t) f

def Conditions (P : Ideal (Pol n q)) (k : ℕ) :=
  ∃ (f : Fin k → Pol n q) (t : Fin k → Universal.Index n q),
    (∀ i, 2 ≤ deg (t i).2 ∧ f i ∈ P ∧ diff (t i) (f i) ∉ P) ∧
    ∀ i j, i < j → diff (t j) (f i) ∈ P

def Bounded (P : Ideal (Pol n q)) :=
  ∃ b, ∀ t : Universal.Index n q, b ≤ deg t.2 → ∀ f ∈ P, diff t f ∈ P

def height : Address n q → ℕ
  | .inl t => deg t.2
  | .inr _ => 0

lemma many (h : ¬Bounded P) (k : ℕ) : Conditions P k := by
  classical
  induction k with
  | zero => exact ⟨Fin.elim0,Fin.elim0,(fun i => Fin.elim0 i),(fun i => Fin.elim0 i)⟩
  | succ k ih =>
    obtain ⟨f,t,hf,ht⟩ := ih
    let s := Finset.univ.biUnion (fun i => (f i).vars)
    unfold Bounded at h
    push Not at h
    obtain ⟨v,hv,g,hg,hd⟩ := h (s.sup height + 2)
    have hn (i) : diff v (f i) = 0 := by
      apply pderiv_eq_zero_of_notMem_vars
      intro hi
      have hh : Sum.inl v ∈ s := Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hi⟩
      have hx : deg v.2 ≤ s.sup height := Finset.le_sup (f := height) hh
      omega
    refine ⟨Fin.snoc f g,Fin.snoc t v,?_,?_⟩
    · intro i
      cases i using Fin.lastCases with
      | last => simpa only [Fin.snoc_last] using
          (show 2 ≤ deg v.2 ∧ g ∈ P ∧ diff v g ∉ P from ⟨by omega,hg,hd⟩)
      | cast j => simpa only [Fin.snoc_castSucc] using hf j
    intro i j hij
    cases i using Fin.lastCases with
    | last => exact (not_lt_of_ge (Fin.le_last _) hij).elim
    | cast i =>
      cases j using Fin.lastCases with
      | last => rw [Fin.snoc_last,Fin.snoc_castSucc,hn]; exact P.zero_mem
      | cast j => rw [Fin.snoc_castSucc,Fin.snoc_castSucc]; exact ht i j (by simpa using hij)

lemma Bounded.stable (h : Bounded P) (l : Fin q) (u : Fin n → Pol n q) :
    EventuallyStable (vertical l u) P := by
  obtain ⟨b,hb⟩ := h
  refine ⟨b,fun m hm f hf => ?_⟩
  change motion l u m f ∈ P
  rw [decompose]
  apply P.sum_mem
  rintro (⟨r,a⟩|⟨g,a⟩) _
  · change motion l u m (coord r a) * diff (r,a) f ∈ P
    rw [move_coord]
    split
    · rename_i ht
      exact P.mul_mem_left _ (hb (r,a) (by change b ≤ deg a; omega) f hf)
    · rw [zero_mul]; exact P.zero_mem
  · rw [show motion l u m (X (.inr (g,a))) = 0 from move_gamma _ _ _ _ _,zero_mul]
    exact P.zero_mem

theorem Bounded.probe (h : Bounded P) (l : Fin q) : Probe (horizontal q) P U H l := by
  intro u hu
  refine ⟨vertical l u,shifts l hu,h.stable l u,move_U l u,?_,?_⟩
  · intro m r i j
    change motion l u (m+1) (H r i j) = 0
    simp [move_H]
  · intro r i j
    change motion l u 0 (H r i j) = _
    simp [move_H]

end Ambient

end Gromov.Curved.Conormal
end
