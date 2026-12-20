module

public import gromov.curved.degeneration.escape

@[expose] public section

/-! Set every map variable to zero. This preserves the omission of any finite list of target letters. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Degeneration

open Gromov.Jets Ambient Ambient.Graded MvPolynomial Coisotropic
variable {n q : ℕ} {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {P Q : Ideal (Pol n q)} {J : Ideal (Symb n q)}

variable (E : Finset (Address n q))

def discard : Address n q → Pol n q
  | .inl _ => 0
  | .inr j => X (.inr j)

def discardMap : Pol n q →+* Pol n q := eval₂Hom C discard

lemma discard_diff (f : Pol n q) (t : Universal.Index n q) :
    Ambient.diff t (discardMap f) = 0 := by
  unfold Ambient.diff
  induction f using MvPolynomial.induction_on with
  | C a => simp [discardMap]
  | add a b ha hb => rw [map_add,map_add,ha,hb,add_zero]
  | mul_X a i ha =>
    rw [map_mul,pderiv_mul,ha]
    cases i <;> simp [discardMap,discard,pderiv_X]

lemma discard_partial (f : Pol n q) (j : Component q × MI q) :
    pderiv (.inr j) (discardMap f) = discardMap (pderiv (.inr j) f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [discardMap]
  | add a b ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]
  | mul_X a i ha =>
    rw [map_mul,pderiv_mul,ha,pderiv_mul,map_add,map_mul,map_mul]
    suffices pderiv (.inr j) (discardMap (X i : Pol n q)) =
        discardMap (pderiv (.inr j) (X i : Pol n q)) by rw [this]
    cases i <;> simp [discardMap,discard,pderiv_X,Pi.single_apply,apply_ite]

lemma discard_tail {f : Pol n q} (h : f ∈ tail E) : discardMap f ∈ tail E := by
  rintro (t|j) hi
  · exact discard_diff f t
  rw [discard_partial,h _ hi,map_zero]

def keepOrigin : Address n q → Pol n q
  | .inl (l,a) => if a = 0 then X (.inl (l,a)) else 0
  | .inr j => X (.inr j)

def constantMap : Pol n q →+* Pol n q := eval₂Hom C keepOrigin

omit [CharZero K] in
lemma at_origin (p : Pol n q →+* K) (f : Pol n q) :
    p (constantMap f) = eval (fun _ => 0) (freeze p f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [constantMap,freeze]
  | add a b ha hb => simp only [map_add,ha,hb]
  | mul_X a i ha =>
    simp only [map_mul,ha]
    rcases i with ⟨l,a⟩|⟨j,a⟩
    · by_cases h : a = 0 <;> simp [constantMap,keepOrigin,h,freeze,letters,Ambient.coord]
    · simp [constantMap,keepOrigin,freeze,letters,Ambient.gamma]

lemma used {σ : Type} {f : MvPolynomial σ ℝ} {t : σ} (ht : t ∈ f.vars) : pderiv t f ≠ 0 := by
  obtain ⟨m,hm,hm'⟩ := (mem_vars_iff_mem_support t).mp ht
  have hs : Finsupp.single t 1 ≤ m :=
    Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hm'))
  apply support_nonempty.mp
  refine ⟨m - Finsupp.single t 1, mem_support_iff.mpr ?_⟩
  rw [coeff_pderiv,tsub_add_cancel_of_le hs]
  exact mul_ne_zero (mem_support_iff.mp hm) (by
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_add]
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))

omit [CharZero K] in
lemma at_zero (p : Pol n q →+* K) {f : Pol n q}
    (h : ∀ l, Ambient.diff (l,0) f = 0) :
    p (discardMap f) = eval (fun _ => 0) (freeze p f) := by
  rw [← at_origin]
  congr 1
  apply eval₂Hom_congr' rfl _ rfl
  rintro (⟨l,a⟩|j) hi _
  · have hn : a ≠ 0 := by rintro rfl; exact used hi (h l)
    simp [discard,keepOrigin,hn]
  rfl

end Gromov.Curved.Conormal.Degeneration
end
