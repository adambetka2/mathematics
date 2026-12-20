module

public import gromov.curved.stack
public import gromov.curved.exclusion
public import gromov.universal_component

@[expose] public section

/-! The actual jet module for polynomial zeroth order perturbations of the metric adjoint. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Poly
open Gromov.Universal Gromov.Jets Gromov.Curved.Adjoint MvPolynomial

variable {n q k : ℕ}

def generating (n q k : ℕ) : Set (RingX n q) :=
  {z | ∃ t : Index n q, deg t.2 ≤ k ∧ z = X t}

def layer (n q k : ℕ) := (Algebra.adjoin ℝ (generating n q k)).toSubring

lemma variable_mem (r : Fin q) {a : MI n} (ha : deg a ≤ k) :
    X (r,a) ∈ layer n q k :=
  Algebra.subset_adjoin ⟨(r,a),ha,rfl⟩

lemma monotone (n q : ℕ) : Monotone (layer n q) := by
  intro i j hij
  suffices Algebra.adjoin ℝ (generating n q i) ≤ Algebra.adjoin ℝ (generating n q j) from this
  apply Algebra.adjoin_mono
  rintro _ ⟨t,h,rfl⟩
  exact ⟨t,h.trans hij,rfl⟩

lemma raises (i : Fin n) (f : RingX n q) (h : f ∈ layer n q k) :
    rationalTotal q i f ∈ layer n q (k+1) := by
  change f ∈ Algebra.adjoin ℝ (generating n q k) at h
  change total q i f ∈ Algebra.adjoin ℝ (generating n q (k+1))
  induction h using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨⟨r,a⟩,hd,rfl⟩ := hz
    rw [total_X]
    exact variable_mem r (by rw [deg_step]; exact Nat.succ_le_succ hd)
  | algebraMap r => simp
  | add p r _ _ hp hr => rw [map_add]; exact add_mem hp hr
  | mul p r hp hr hdp hdr =>
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    have h := monotone n q (Nat.le_succ k)
    exact add_mem (mul_mem (h hp) hdr) (mul_mem (h hr) hdp)

def coordX (r : Fin q) (a : MI n) : RingX n q := X (r,a)
def E (q : ℕ) (s : SymSlot n) (a : MI n) : Row n q := Finsupp.single (s,a) 1

lemma shiftE (s : SymSlot n) (b : MI n) (i : Fin n) :
    next q i (E q s b) = E q s (b + unitMI i) := by
  simp [E,next_single,inc]

abbrev Perturbation (n q : ℕ) := Fin q → Fin n → Fin n → RingX n q

def hess (J : Perturbation n q) (r : Fin q) (i j : Fin n) :=
  X (r,unitMI j + unitMI i) + J r i j

def rows (J : Perturbation n q) (r : Fin q) :=
  F n q r + Stack.zeroth J Sym2.mk (weighted q) r

def I (J : Perturbation n q) := multipliers (equations (rows J)) (valueRow q (n := n))

theorem stack (J : Perturbation n q) :
    Stack.Equations (rationalTotal q) (next q) (equations (rows J)) U (hess J) Sym2.mk
      (weighted q) := by
  refine ⟨⟨next_product _,equations_closed _⟩,fun r => ?_⟩
  have he : rows J r ∈ equations (rows J) := word_mem _ r []
  rw [rows,F_div,divergence_expansion _ _ (next_product q)] at he
  simp only [Stack.zeroth,hess,add_smul,Finset.sum_add_distrib]
  rw [add_right_comm]
  simpa only [hessian,U,rationalTotal,Derivation.restrictScalars_apply,total_X,Stack.zeroth] using he

lemma weighted_ideal (J : Perturbation n q) :
    multipliers (equations (rows J)) (weighted q) = I J := by
  ext a
  constructor
  · intro h p
    have e := h p
    unfold weighted at e
    split at e
    · have h' := (equations (rows J)).smul_mem (C (1/2 : ℝ)) e
      rw [smul_add,smul_add,← add_smul,← map_add,show (1/2 : ℝ) + 1/2 = 1 by norm_num,
        map_one,one_smul] at h'
      exact h'
    · exact e
  · intro h p
    unfold weighted
    split
    · rw [smul_add]
      exact (equations _).add_mem (h p) (h p)
    · exact h p

abbrev low (n q : ℕ) := Low (layer n q) (E (n := n) q) 0

def half (n q : ℕ) : RingX n q := C (1/2 : ℝ)

lemma half_mem (n q : ℕ) : half n q ∈ layer n q 1 :=
  (Algebra.adjoin ℝ (generating n q 1)).algebraMap_mem _

lemma low_weighted (p : SymSlot n) (b : RingX n q) (hb : b ∈ layer n q 1) :
    low n q (b • weighted q p) := by
  have h : low n q (b • valueRow q p) :=
    Low.term p 0 b (by simpa [deg] using hb) (fun _ => by simp)
  unfold weighted
  split
  · rw [smul_add]
    exact Low.add h h
  · exact h

lemma tangent (r : Fin q) (s : SymSlot n) (i j : Fin n) :
    low n q (half n q • U r j • next q i (valueRow q s)) := by
  change low n q (half n q • U r j • next q i (E q s 0))
  rw [shiftE,← mul_smul]
  refine Low.term _ _ _ ?_ ?_
  · rw [show deg (0 : MI n) = 0 by simp [deg]]
    exact mul_mem (half_mem n q) (variable_mem r (by simp [deg,unitMI]))
  · intro a
    simp [unitMI]
    split <;> simp

lemma flat (r : Fin q) :
    ∃ v, low n q v ∧ principal coordX (E q) r 0 + v = half n q • F n q r := by
  let u := fun (s : SymSlot n) (i j : Fin n) => half n q • U r j • next q i (valueRow q s)
  refine ⟨∑ s, (u s s.out.1 s.out.2 + u s s.out.2 s.out.1),
    Low.sum _ (fun s => Low.add (tangent _ _ _ _) (tangent _ _ _ _)),?_⟩
  unfold principal F
  rw [Finset.smul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  have aux (i j : Fin n) : summand r s i j =
      (X (r,unitMI j + unitMI i) : RingX n q) • valueRow q s + U r j • next q i (valueRow q s) := by
    have h := next_product q i (U r j) (valueRow q s)
    simpa [summand,valueRow,U,rationalTotal,Finsupp.smul_single] using h
  rw [aux,aux,add_comm (unitMI s.out.2) (unitMI s.out.1)]
  simp only [smul_add,u,coordX,pairIndex,zero_add]
  have h (x : Row n q) : half n q • x + half n q • x = x := by
    rw [← add_smul,half,← map_add,show (1/2 : ℝ)+1/2 = 1 by norm_num,map_one,one_smul]
  change _ • valueRow q s + _ = _
  rw [add_add_add_comm (half n q • _ • valueRow q s) _ (half n q • _ • valueRow q s),h]

theorem data {J : Perturbation n q} (hJ : ∀ r i j, J r i j ∈ layer n q 1) :
    AdjointData (rationalTotal q) (next q) (equations (rows J)) coordX (E q) (layer n q) := by
  refine ⟨⟨next_product _,equations_closed _⟩,monotone _ _,fun i _ => raises i,
    fun r a i => total_X i r a,shiftE,?_,?_⟩
  · intro r s b
    exact variable_mem r (by rw [deg_add,pair_degree])
  intro r
  obtain ⟨v,hv,he⟩ := flat (n := n) r
  refine ⟨_,Low.add hv (show low n q (half n q • Stack.zeroth J Sym2.mk (weighted q) r) from ?_),?_⟩
  · simp only [Stack.zeroth,Finset.smul_sum,← mul_smul]
    exact Low.sum _ fun i => Low.sum _ fun j =>
      low_weighted _ _ (mul_mem (half_mem n q) (hJ _ _ _))
  · rw [← add_assoc,he,← smul_add]
    exact (equations _).smul_mem _ (word_mem (rows J) r [])

end Gromov.Curved.Poly
end
