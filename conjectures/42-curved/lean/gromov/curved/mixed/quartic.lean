module

public import gromov.curved.mixed.lift

@[expose] public section

/-! Pure fourth derivatives of the map fix all six residual entries and their first Poisson brackets. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Mixed

open Quadratic Ambient Ambient.Adapter Matrix LinearMap Module Gromov.Jets
variable {n q : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {M : Matrix ν (SymSlot n) K} {b c : Sym n K} {t : SymSlot n}

open MvPolynomial
variable {d : ℕ} {A : Adapter p ν} (B : Board A ξ d)
open Gromov.Curved.Conormal.Pencil (raw reads brackets atSymbol_field samples)
variable {ι : Type} [Fintype ι]

omit [CharZero K] in
lemma finite_quartic (f : ι → Pol n q) (l : Fin q) (u : Fin n → Pol n q) (i : Fin n) :
    ∃ (s : Finset (Address n q)) (v : ↥s → Universal.Index n q) (a : ↥s → K),
      (∀ j, (v j).2 ≠ 0) ∧ ∀ j, p (vertical l u 2 (f j)) =
        ∑ k, a k * p (Ambient.diff (v k) (f j)) := by
  classical
  let s := Finset.univ.biUnion (fun j => (f j).vars)
  let d := Ambient.motion l u 2
  let v : Address n q → Universal.Index n q
    | .inl (r,a) => if a = 0 then (l,unitMI i) else (r,a)
    | .inr _ => (l,unitMI i)
  have hi : unitMI i ≠ 0 := by
    intro he
    simpa [unitMI] using congrFun he i
  refine ⟨s,fun k => v k.val,fun k => p (d (X k.val)),?_,fun j => ?_⟩
  · intro j
    rcases j with ⟨⟨r,a⟩|⟨r,a⟩,_⟩
    · simp only [v]; split <;> first | exact hi | assumption
    · exact hi
  change p (d (f j)) = _
  rw [decompose,map_sum]
  have hs : (f j).vars ⊆ s := Finset.subset_biUnion_of_mem (fun j => (f j).vars)
    (Finset.mem_univ j)
  rw [Finset.sum_subset hs (by
    intro x _ hx
    rw [pderiv_eq_zero_of_notMem_vars hx,mul_zero,map_zero])]
  rw [← Finset.sum_attach]
  apply Finset.sum_congr rfl
  rintro ⟨⟨r,a⟩|⟨g,a⟩,_⟩ _
  · by_cases ha : a = 0
    · subst a
      have hh : d (X (.inl (r,0))) = 0 := by
        change Ambient.motion l u 2 (Ambient.coord r 0) = 0
        simp [move_coord,deg]
      simp only [hh,map_zero,zero_mul]
    · simp only [map_mul,v,ite_eq_right ha,Ambient.diff]
  · have hh : d (X (.inr (g,a))) = 0 := move_gamma _ _ _ _ _
    simp only [hh,map_zero,zero_mul]

lemma raw_fourth (l : Fin q) (u : Fin n → Pol n q) (hn : 8 ≤ n) :
    p ∘ vertical l u 2 ∈ raw A := by
  refine ⟨fun i s => ?_,fun g => ?_⟩
  · let V := vertical l u 2
    have hh (r j k) : V (Ambient.H r j k) = 0 := by
      change Ambient.motion l u 2 (Ambient.H r j k) = 0
      simp [move_H]
    have hm (r) := (A.fn i r).1 V (move_U l u 2)
    change p (V (A.normalEntry i s)) = 0
    simp [Adapter.normalEntry,Derivation.leibniz,hh,hm,unit_constant]
  obtain ⟨s,v,a,hv,ha⟩ := finite_quartic (p := p) g l u ⟨0,by omega⟩
  exact ⟨↥s,inferInstance,v,a,hv,ha⟩

variable (i : Cut) (u : Fin n → Pol n q)
lemma at_two (r : Fin n ⊕ ν) (s : SymSlot n) :
    dx (B.V i u 2) (A.bundle r s) = 0 := by
  let f : SymSlot n → Fin n ⊕ ν := fun _ => r
  change dx (B.V i u 2) (A.bundle.submatrix f _root_.id s s) = 0
  rw [A.sub]
  apply symbol_fixed (A.fc f) (A.fd f) (move_U _ _ _)
  intro k a b
  change Ambient.motion _ _ 2 (Ambient.H k a b) = 0
  simp [move_H]

lemma fixed_z₂ {m : ℕ} (hm : m = 0 ∨ m = 2) (a s : SymSlot n) :
    dx (B.V i u m) (B.Z a s) = 0 := by
  obtain ⟨j,rfl⟩ := B.e.surjective a
  rw [B.entry]
  have hv (r : Fin n ⊕ ν) (hr : r ≠ .inr (B.P.axis i)) :
      dx (B.V i u m) (A.bundle r s) = 0 := by
    rcases hm with rfl|rfl
    · rw [B.at_zero,A.miss _ _ hr,map_zero,zero_mul]
    exact at_two B i u r s
  rcases j with j|j|k
  · exact hv _ (by simp)
  · exact hv _ (by simp [Ne.symm (B.P.omit_row j i)])
  · rw [Board.pick,Pi.single_apply]
    split
    · rw [← C_1,dx_C,Derivation.map_one_eq_zero,map_zero]
    exact dx_zero _

lemma fixed_col₂ {m : ℕ} (hm : m = 0 ∨ m = 2) (k : Bool) (s : SymSlot n) :
    dx (B.V i u m) (B.col k s) = 0 := by
  rw [Board.col,adjugate_apply]
  apply fixed_det
  intro a j
  rw [updateRow_apply]
  split
  · rw [Pi.single_apply]
    split
    · rw [← C_1,dx_C,Derivation.map_one_eq_zero,map_zero]
    exact dx_zero _
  exact fixed_z₂ B i u hm a j

lemma still_out₂ (j k) : dx (B.V i u 2) (B.out j k) = 0 := by
  rw [Board.out,mulVec,dotProduct,← deriv_apply,map_sum]
  simp only [deriv_apply,dx_mul,at_two B,fixed_col₂ B i u (.inr rfl),zero_mul,mul_zero,
    add_zero,Finset.sum_const_zero]


lemma still_six₂ (a) : dx (B.V i u 2) (B.six a) = 0 := by
  obtain ⟨j,rfl|rfl⟩ := columns a <;> simp only [Board.six,join_fst,join_snd,still_out₂]

lemma still_bracket (hu : Integral u) (a b) : dx (B.V i u 2) (brackets B a b) = 0 := by
  have he : Shift (horizontal q) (B.V i u) u := shifts _ hu
  rw [brackets,leading (k := 1) he (still_six₂ B i u a) (still_six₂ B i u b),
    B.still_six,B.still_six,mul_zero,mul_zero,sub_zero]

lemma fourth_zero (hu : Integral u) : reads B (p ∘ B.V i u 2) = 0 := by
  funext a b
  change Pencil.atSymbol ξ (brackets B a b) _ = 0
  rw [Pencil.atSymbol_push,still_bracket B i u hu,map_zero]

end Gromov.Curved.Conormal.Mixed
end
