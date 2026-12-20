module

public import gromov.curved.background.tests

@[expose] public section

/-! Transpose a multiplier modulo background identities. Every signed derivative of an identically zero coefficient still vanishes. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Background

open Gromov.Jets Ambient Ambient.Graded MvPolynomial
variable {n q : ℕ} {K : Type} [Field K] [CharZero K]
    {p : Pol n q →+* K} {P Q J : Ideal (Pol n q)}

open Ambient.Recipe
variable {S : Type} [CommRing S] [Algebra ℝ S] (M : Model n q S) {b : Pol n q}

lemma adj_zero (s : SymSlot n) (w : Row n q) : M.adj s 0 w = 0 := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => rw [map_add,hv,hw,add_zero]
  | single t x => rw [Model.adj_single,mul_zero,map_zero,ite_self]

lemma vanishes (hJ : J ≤ RingHom.ker M.read.toRingHom)
    (s : SymSlot n) (g : S) (w : Row n q) (hw : w ∈ J • Top n q) :
    M.adj s g w = 0 := by
  refine Submodule.smul_induction_on hw ?_ (fun _ _ h h' => by rw [map_add,h,h',add_zero])
  intro a ha x _
  rw [Model.adj_scale,show M.read a = 0 from hJ ha,zero_mul,adj_zero]

def Solves (J : Ideal (Pol n q)) (b : Pol n q) (Y : Program n q) :=
  ∀ {S : Type} [CommRing S] [Algebra ℝ S] (P : Model n q S),
    J ≤ RingHom.ker P.read.toRingHom → ∀ (g : SymSlot n → S) (c : S),
      P.read b * c = 1 → ∀ i j, P.op i j (execute P g c Y) = g (Sym2.mk i j)

theorem inverses (h : b ∈ ideal J) : ∃ Y, Solves J b Y := by
  let input : SymSlot n → Recipe n q := fun s => divide (scale (MvPolynomial.C ((Model.factor s)⁻¹)) (datum s []))
  choose w hw v hv he using fun s => Submodule.mem_sup.mp (h s)
  choose Y hY using fun s => represents b _ (hw s) (input s)
  refine ⟨combine Y,?_⟩
  intro S _ _ P hJ g c hc i j
  have hh (s t : SymSlot n) (z : S) :
      P.adj t z (w s) = P.adj t z (b • valueRow q s) := by
    conv_rhs => rw [← he s,map_add,vanishes P hJ _ _ _ (hv s),add_zero]
  rw [combine_eq,map_sum,Finset.sum_eq_single_of_mem (Sym2.mk i j) (Finset.mem_univ _)]
  · rw [hY _ _ _ _ hc,hh,Model.adj_value,ite_eq_left rfl]
    simp only [input,run,Recipe.seq,← mul_assoc,hc,one_mul]
    have hn : Model.factor (Sym2.mk i j) ≠ 0 := by unfold Model.factor; split <;> norm_num
    rw [show P.read (MvPolynomial.C ((Model.factor (Sym2.mk i j))⁻¹)) =
      algebraMap ℝ S ((Model.factor (Sym2.mk i j))⁻¹) from P.read.commutes _,
      ← map_mul,mul_inv_cancel₀ hn,map_one,one_mul]
  · intro s _ hs
    rw [hY _ _ _ _ hc,hh,Model.adj_value,ite_eq_right hs,mul_zero]


end Gromov.Curved.Conormal.Background
end
