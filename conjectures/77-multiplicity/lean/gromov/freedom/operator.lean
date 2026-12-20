module

public import gromov.freedom.tensor

@[expose] public section

/-! A prolonged first-order operator for the full variation of a metric in a variable target chart. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Freedom

open scoped ContDiff Manifold
open Filter Topology Set Targets Jets Jets.RealChart
open Curved Curved.Atlas Bendings.Ambient
variable {n q : ℕ} {O : Set (R n)} {X Y : R n → R q} {m : R q → Mat q} {p : O}

lemma scalar_terms (hO : IsOpen O) (p : O) (a : MI n) {C : Fin q → R n → ℝ}
    (hc : ∀ r, OnPatch O (C r)) (F : Finset (Fin q)) :
    ∃ t : Formula (calculus p) (Fin q), ∀ x z, t.value x z = ∑ r ∈ F, C r x.val * z r a := by
  induction F using Finset.induction_on with
  | empty => exact ⟨.zero,by simp [Formula.value]⟩
  | @insert r F hr ih =>
    obtain ⟨t,ht⟩ := ih
    have hs := restrict_smooth hO p (hc r)
    refine ⟨.add (.term r a (lift p _) (lift_regular hs hO)) t,?_⟩
    intro x z
    rw [Finset.sum_insert hr,Formula.value,Formula.value,ht,lift_zero hs hO]

lemma vary₀ (A : R q →L[ℝ] Mat q) (u v w : R q) :
    (∑ r, contract (A (basisVector r)) u v * w r) = contract (A w) u v := by
  conv_rhs => rw [← basis_sum w]
  simp only [map_sum,map_smul,contract,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma vary₁ (m : Mat q) (v w : R q) :
    (∑ r, contract m (basisVector r) v * w r) = contract m w v := by
  conv_rhs => rw [← basis_sum w]
  simp only [contract,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma vary₂ (m : Mat q) (u w : R q) :
    (∑ r, contract m u (basisVector r) * w r) = contract m u w := by
  conv_rhs => rw [← basis_sum w]
  simp only [contract,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

def column (X : R n → R q) (i : Fin n) (x : R n) :=
  fderiv ℝ X x (basisVector i)

def applyJet (m : R q → Mat q) (X : R n → R q) (x : R n) (z : Jet n (Fin q) ℝ)
    (i j : Fin n) :=
  let u := column X i x
  let v := column X j x
  contract (fderiv ℝ m (X x) (fun r => z r 0)) u v +
  contract (m (X x)) (fun r => z r (unitMI i)) v +
  contract (m (X x)) u (fun r => z r (unitMI j))

lemma row_formula (hO : IsOpen O) (p : O) (hx : OnPatch O X)
    (hm : ∀ x : O, ContDiffAt ℝ ∞ m (X x.val)) (i j : Fin n) :
    ∃ t : Formula (calculus p) (Fin q), ∀ x z, t.value x z = applyJet m X x.val z i j := by
  let u := column X i
  let v := column X j
  have hc (i : Fin n) : OnPatch O (column X i) := fun x =>
    ((hx x).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  have hd (x : O) := (hm x).comp (f := X) x.val (hx x)
  let A := fun r x => contract (fderiv ℝ m (X x) (basisVector r)) (u x) (v x)
  let B := fun r x => contract (m (X x)) (basisVector r) (v x)
  let C := fun r x => contract (m (X x)) (u x) (basisVector r)
  have ha (r) : OnPatch O (A r) := fun x => contract_smooth
    ((((hm x).fderiv_right (m := ∞) (by simp)).comp (f := X) x.val (hx x)).clm_apply
      contDiffAt_const) (hc i x) (hc j x)
  have hb (r) : OnPatch O (B r) :=
    fun x => contract_smooth (hd x) contDiffAt_const (hc j x)
  have he (r) : OnPatch O (C r) :=
    fun x => contract_smooth (hd x) (hc i x) contDiffAt_const
  obtain ⟨a,ha'⟩ := scalar_terms hO p 0 ha Finset.univ
  obtain ⟨b,hb'⟩ := scalar_terms hO p (unitMI i) hb Finset.univ
  obtain ⟨e,he'⟩ := scalar_terms hO p (unitMI j) he Finset.univ
  refine ⟨.add (.add a b) e,?_⟩
  intro x z
  rw [Formula.value,Formula.value,ha',hb',he']
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (vary₀ _ (u x.val) (v x.val) fun r => z r 0)
    (vary₁ _ (v x.val) fun r => z r (unitMI i)))
    (vary₂ _ (u x.val) fun r => z r (unitMI j))

structure Differentiates (p : O) (m : R q → Mat q) (X : R n → R q)
    (L : Op n O (Fin q) (SymSlot n) ℝ) : Prop where
  regular : Prolonged (calculus p) L
  first : Loss L 1
  value : ∀ x z s, L x z s 0 = applyJet m X x.val z s.out.1 s.out.2

theorem differential (hO : IsOpen O) (p : O) (hx : OnPatch O X)
    (hm : ∀ x : O, ContDiffAt ℝ ∞ m (X x.val)) :
    ∃ L, Differentiates p m X L := by
  choose t ht using fun s : SymSlot n => row_formula hO p hx hm s.out.1 s.out.2
  have ha := Formula.system_prolonged (frame hO p) t
  have he (x z s) := (Formula.system_value t x z s).trans (ht s x z)
  refine ⟨_,ha,ha.loss_of_value 1 ?_,he⟩
  intro x z s h
  have h0 : (fun r => z r 0) = 0 := funext fun r => h r _ fun _ => Nat.zero_le _
  have h1 (i) : (fun r => z r (unitMI i)) = 0 :=
    funext fun r => h r _ fun j => by by_cases h : j = i <;> simp [unitMI,h]
  rw [he,applyJet,h0,h1,h1]
  simp [contract]

lemma read_deriv (hO : IsOpen O) (p x : O) (hy : OnPatch O Y) (i : Fin n) :
    (fun r => readField p Y x r (unitMI i)) = fderiv ℝ Y x.val (basisVector i) := by
  funext r
  exact (lift_first hO (read_smooth hO p hy r) i x).trans (partial_eq hO p x hy i r)

theorem Differentiates.act {L} (hl : Differentiates p m X L) (hO : IsOpen O)
    (hy : OnPatch O Y) (g : R n → Mat n) (hg : OnPatch O g)
    (he : ∀ x ∈ O, change m X Y x = g x) :
    L p (readField p Y p) = readTensor p g p := by
  have hz : Holonomic (calculus p) (readTensor p g) :=
    lift_holonomic hO (entries_smooth hO p hg)
  refine local_eq hO (hl.regular.holonomic (read_hol hO p hy)) hz ?_
  intro s
  suffices ∀ x : O, L x (readField p Y x) s 0 = readTensor p g x s 0 from
    Eventually.of_forall fun x => this (retract p x)
  intro x
  have h0 : (fun r => readField p Y x r 0) = Y x.val := funext (read_val hO p hy x)
  rw [hl.value,applyJet,h0,read_deriv hO p x hy,read_deriv hO p x hy]
  exact (congrFun (congrFun (he x.val x.property) s.out.1) s.out.2).trans
    (lift_zero (entries_smooth hO p hg s) hO x).symm

end Gromov.Freedom
end
