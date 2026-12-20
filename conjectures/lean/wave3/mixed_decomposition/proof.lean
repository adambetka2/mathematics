module
public import wave3.mixed_decomposition.statement
public import wave3.weighted_pullbacks.proof
public import wave3.weighted_pullbacks.smooth
public import higher_order_pde.monge_ampere.lower

@[expose] public section
noncomputable section
namespace Wave3.Mixed
open Gromov Gromov.Jets Gromov.Jets.RealChart HigherOrderPDE HigherOrderPDE.Waring
open HigherOrderPDE.Engine HigherOrderPDE.MongeAmpere Wave3.Pullbacks
variable {n a b d : ℕ} {O : Set (Space n)} {p : O}

theorem count : JetBound := by
  intro n a b k hk h
  have he : a+(a+b) = 2*a+b := by omega
  rw [← he] at hk ⊢
  exact gromov75 a (a+b) n k (assign a b) hk h

variable (hO : IsOpen O) (c : Assignment a d) (w : Fin a → O → ℝ) (z : Fin d → O → ℝ)
  (hw : ∀ i, Smooth p (w i)) (hz : ∀ r, Smooth p (z r))

include hO hw hz in
lemma make_row (i j : Fin n) :
    ∃ P : Formula (calculus p) (Vars a d), P.bound ≤ 1 ∧
      (∀ x r, P.value x (spike (.inr r) 0) = 0) ∧
      ∀ V : O → Jet n (Vars a d) ℝ, Holonomic (calculus p) V → ∀ x,
        P.value x (V x) = linear p c w z (fun s y => V y s 0) x i j := by
  unfold linear
  induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
  | empty => exact ⟨.zero,by simp [Formula.bound],fun _ _ => rfl,fun _ _ _ => by simp [Formula.value]⟩
  | @insert r s hr ih =>
    obtain ⟨P,hP,hC,hV⟩ := ih
    have hc : Smooth p (weight w (c r)) := by
      cases c r with
      | none => exact fun _ => contDiffAt_const
      | some l => exact hw l
    let B (i j : Fin n) : Formula (calculus p) (Vars a d) :=
      firstOrderTerm hO p (.inr r) i (fun x => weight w (c r) x * partialD p j (z r) x)
        (fun x => (hc x).mul ((hz r).partial hO j x))
    have bv (i j : Fin n) (x : O) (v : Jet n (Vars a d) ℝ) :
        (B i j).value x v = weight w (c r) x * partialD p j (z r) x * v (.inr r) (unitMI i) :=
      firstOrderTerm_value ..
    have bc (i j : Fin n) (x : O) (l : Fin d) : (B i j).value x (spike (.inr l) 0) = 0 :=
      firstOrderTerm_const_zero ..
    have aux (o : Option (Fin a)) :
        ∃ A : Formula (calculus p) (Vars a d), A.bound ≤ 1 ∧
          (∀ x l, A.value x (spike (.inr l) 0) = 0) ∧
          ∀ x v, A.value x v = partialD p i (z r) x * partialD p j (z r) x *
            change (fun u _ => v u 0) o x := by
      cases o with
      | none =>
        exact ⟨.zero,by simp [Formula.bound],fun _ _ => rfl,fun _ _ => by simp [Formula.value,change]⟩
      | some l =>
        let f := fun x => partialD p i (z r) x * partialD p j (z r) x
        have hf : Smooth p f := fun x => ((hz r).partial hO i x).mul ((hz r).partial hO j x)
        refine ⟨.term (.inl l) 0 (lift p f) (lift_regular hf hO),by simp [Formula.bound],?_,?_⟩
        · intro x l'; simp [Formula.value,spike]
        · intro x v; simp [Formula.value,lift_zero hf hO,change,f]
    obtain ⟨A,hA,hAC,hAV⟩ := aux (c r)
    refine ⟨.add (.add A (.add (B i j) (B j i))) P,?_,?_,?_⟩
    · simp only [Formula.bound,max_le_iff]
      exact ⟨⟨hA,firstOrderTerm_bound ..,firstOrderTerm_bound ..⟩,hP⟩
    · intro x l; simp only [Formula.value,hAC,hC,bc,add_zero]
    · intro V hv x
      have der (m : Fin n) : V x (.inr r) (unitMI m) =
          partialD p m (fun y => V y (.inr r) 0) x := by
        have e := (hv.deriv m (.inr r) 0 x).symm
        rw [zero_add] at e
        exact e
      rw [Finset.sum_insert hr]
      simp only [Formula.value,hAV,bv,der,hV V hv]
      cases c r <;> rfl

include hO hw hz in
theorem strict_assignment (hn : 0 < n) (inv : Inverse p c w z) : symDim n 2 < a+d := by
  obtain ⟨R,hR⟩ := inv
  have hd : 0 < d := by
    by_contra! h
    obtain rfl := Nat.eq_zero_of_le_zero h
    have e := hR (fun _ _ => 1) (fun _ _ => contDiffAt_const) p
      (symOfTuple (fun _ => ⟨0,hn⟩))
    simp [linear] at e
  let T := SymSlotP n 2
  let S := Vars a d
  let C := calculus p
  let E := frame hO p
  have : Nonempty O := ⟨p⟩
  choose P hP hC hV using fun t : T => make_row hO c w z hw hz (repT t 0) (repT t 1)
  let D := Formula.system P
  let B := Formula.system (fun s => translateTerms hO (R s))
  have hD : Prolonged C D := Formula.system_prolonged E _
  have hB : Prolonged C B := Formula.system_prolonged E _
  have loss : Loss D 1 := by
    intro x v t m hv
    exact (P t).finite x v m fun s l hl =>
      hv s l fun i => (hl i).trans (Nat.add_le_add_left (hP t) _)
  let s : S := .inr ⟨0,hd⟩
  have kill (x : O) : D x (spike s 0) = 0 := by
    have h : Holonomic C (fun y => D y (spike s 0)) := hD.holonomic (holonomic_const_spike s)
    exact h.zero (fun y t => by
      change (P t).act y (spike s 0) 0 = 0
      rw [Formula.act_value]
      exact hC t y _) x
  have right (x : O) (u : Jet n T ℝ) : D x (B x u) = u := by
    have e := zero_on_tests E (hD.comp hB).complement (by
      intro v hv y t
      let h : T → O → ℝ := fun t x => v x t 0
      have hh : ∀ t, Smooth p (h t) := fun t => hv.regular t 0
      have hb : Holonomic C (fun x => B x (v x)) := hB.holonomic hv
      have read : (fun s x => B x (v x) s 0) = fun s => evalRow p (R s) h := by
        funext s x
        change (translateTerms hO (R s)).act x (v x) 0 = _
        rw [Formula.act_value]
        exact translateTerms_eval hO (R s) hv x
      change h t y - (P t).act y (B y (v y)) 0 = 0
      rw [Formula.act_value,hV t _ hb,read,hR h hh,sub_self])
    exact (sub_eq_zero.mp (e x u)).symm
  let k := (Fintype.card T + 1)*n*1 + 1
  obtain ⟨f,hf⟩ := extra_copy_order hD hB loss right s kill k
  have bound := LinearMap.finrank_le_finrank_of_injective hf
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Box,
    Fintype.card_option, Fintype.card_fun, Fintype.card_fin] at bound
  have gap := box_gap (Fintype.card T) 1 n k (Nat.lt_succ_self _)
  have card : Fintype.card T < Fintype.card S := by
    by_contra! h
    exact gap.not_ge (bound.trans (Nat.mul_le_mul_right _ h))
  simpa only [T,S,Vars,Fintype.card_sum,Fintype.card_fin,symSlotP_two_card] using card

theorem gromov58 : Strict := by
  intro n a b hn O ho p w z hw hz inv
  rw [show 2*a+b = a+(a+b) by omega]
  exact strict_assignment ho (assign a b) w z hw hz hn inv

theorem smooth_count {k : ℕ} (h : IsOpen O) (p x : O) (hk : (2*a+b+1)*n*2 < k)
    (hi : (interior (Set.range (fun u : Pullbacks.Fields p a × Pullbacks.Fields p (a+b) =>
      actual (assign a b) p x k u.1.val u.2.val))).Nonempty) : symDim n 2 ≤ 2*a+b := by
  rw [show 2*a+b = a+(a+b) by omega] at hk ⊢
  exact smooth_bound (assign a b) h p x hk hi

lemma affine (u v : ℝ) : HasDerivAt (fun t : ℝ => u + t*v) v 0 := by
  simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const v).const_add u

include hz in
theorem first_variation (v : Vars a d → O → ℝ) (hv : ∀ s, Smooth p (v s))
    (x : O) (t : SymSlotP n 2) :
    HasDerivAt (fun τ : ℝ => metric c p (fun l y => w l y + τ*v (.inl l) y)
        (fun r y => z r y + τ*v (.inr r) y) x t)
      (linear p c w z v x (repT t 0) (repT t 1)) 0 := by
  have shift (r : Fin d) (i : Fin n) (τ : ℝ) :
      partialD p i (fun y => z r y + τ*v (.inr r) y) x =
      partialD p i (z r) x + τ*partialD p i (v (.inr r)) x := by
    have dh := (hz r).diff x
    have dv := (hv (.inr r)).diff x
    unfold partialD
    exact congrArg (fun L : Space n →L[ℝ] ℝ => L (Pi.single i 1))
      (dh.hasFDerivAt.add (dv.hasFDerivAt.const_smul τ)).fderiv
  unfold metric linear
  simp_rw [shift]
  apply HasDerivAt.fun_sum
  intro r _
  have dw : HasDerivAt (fun τ : ℝ => match c r with
        | none => (1 : ℝ) | some l => w l x + τ * v (.inl l) x) (change v (c r) x) 0 := by
    cases c r with
    | none => exact hasDerivAt_const _ _
    | some l => exact affine _ _
  have e := dw.mul ((affine (partialD p (repT t 0) (z r) x)
    (partialD p (repT t 0) (v (.inr r)) x)).mul
    (affine (partialD p (repT t 1) (z r) x) (partialD p (repT t 1) (v (.inr r)) x)))
  convert e using 1
  · rfl
  cases c r <;> simp [change,weight] <;> ring
end Wave3.Mixed
