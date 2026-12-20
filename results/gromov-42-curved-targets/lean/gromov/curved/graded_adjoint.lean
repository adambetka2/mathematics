module

public import gromov.curved.graded_orders

@[expose] public section

/-! The universal connection system satisfies the hypotheses of finite density recovery, after doubling off-diagonal density entries. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal
open MvPolynomial

namespace Ambient
open Gromov.Jets
variable {n q : ℕ}

namespace Graded


open Gromov.Curved.Adjoint

def units (q : ℕ) (s : SymSlot n) (a : MI n) : Row n q :=
  if s.out.1 = s.out.2 then cell q s a else cell q s a + cell q s a

def divide (q : ℕ) (s : SymSlot n) : Pol n q :=
  if s.out.1 = s.out.2 then 1 else C (1/2 : ℝ)

lemma unit_eq (q : ℕ) (s : SymSlot n) (a : MI n) :
    cell q s a = divide q s • units q s a := by
  unfold units divide
  split
  · rw [one_smul]
  rw [smul_add,← add_smul,← map_add,show (1/2 : ℝ)+1/2 = 1 by norm_num,map_one,one_smul]

lemma shift (q : ℕ) (s : SymSlot n) (a : MI n) (i : Fin n) :
    next q i (units q s a) = units q s (a + unitMI i) := by
  unfold units
  split <;> simp [cell,next_single,Universal.inc]

abbrev low (n q : ℕ) := Low (layer n q) (units (n := n) q) 0

lemma low_cell (s : SymSlot n) (a : MI n) (ha : ∀ i, a i ≤ 1) {r : Pol n q}
    (hr : r ∈ layer n q 1) : low n q (r • cell q s a) := by
  have he : divide q s ∈ layer n q 1 := by
    unfold divide
    split
    · exact one_mem _
    exact (Algebra.adjoin ℝ (generators n q 1)).algebraMap_mem _
  rw [unit_eq q s a,← mul_smul]
  exact Low.term _ _ _ (by simpa [deg] using mul_mem hr he) (by simpa using ha)

lemma low_first (r : Fin q) (j : Fin n) :
    low n q (Z r (.inl j) • column q (.inl j)) := by
  rw [Z_left,column,Finset.smul_sum]
  apply Low.sum
  intro i
  have he : next q i (valueRow q (Sym2.mk i j)) = cell q (Sym2.mk i j) (unitMI i) := by
    simp [valueRow,cell,next_single,Universal.inc]
  rw [he]
  exact low_cell _ _ (by intro a; simp [unitMI]; split <;> simp) (u_mem _ _)

lemma low_second (r : Fin q) (s : SymSlot n) :
    ∃ v, low n q v ∧ Z r (.inr s) • column q (.inr s) =
      coord r (pairIndex s) • units q s 0 + v := by
  have he (i j : Fin n) : low n q (Γ r i j • cell q s 0) :=
    low_cell _ _ (by simp) (corr_mem _ _ _)
  rw [Z_right,column,units]
  change ∃ v, _ ∧ _ • cell q s 0 = _
  split
  · exact ⟨_,he s.out.1 s.out.2,by rw [add_zero,H,add_smul]; rfl⟩
  refine ⟨_,Low.add (he s.out.1 s.out.2) (he s.out.2 s.out.1),?_⟩
  rw [H,H,add_comm (unitMI s.out.2) (unitMI s.out.1),pairIndex]
  simp only [add_smul,smul_add]
  abel

theorem data (n q : ℕ) :
    AdjointData (horizontal q) (next q) (equations row) coord (units q) (layer n q) := by
  refine ⟨system.toSystem,monotone _ _,fun i _ => raises i,
    fun r a i => map_coord i r a,shift q,?_,?_⟩
  · intro r s b
    exact coord_mem r (by rw [deg_add,pair_degree])
  intro r
  choose v hv he using fun s : SymSlot n => low_second r s
  refine ⟨_,Low.add (Low.sum Finset.univ hv) (Low.sum Finset.univ (low_first r)),?_⟩
  have hh : row (n := n) r ∈ equations row := word_mem row r []
  rw [← packed,Fintype.sum_sum_type] at hh
  simp only [he,Finset.sum_add_distrib] at hh
  simp only [principal,zero_add]
  rw [← add_assoc,add_comm]
  exact hh

end Graded

end Ambient

end Gromov.Curved.Conormal
end
