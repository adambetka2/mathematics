module

public import gromov.curved.minor_improved

@[expose] public section

/-! At a simple dependence a single component of the signed minor detects every direction transverse to its kernel. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Minor

variable {n q : ℕ}

open Gromov.Jets Gromov.Jets.RealChart Gromov.Universal

open Gromov.Curved.FreeMap

open Module
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {O : Set (R n)} {Z : P × R n → Frame n q} {L : P × R n → Rate n q}
    {p : P} {x : R n} {b c : Vec n} {i : Tag n} {r : Fin q}

section
variable {A B : Frame n q}

lemma res_null (j : Tag n) (hz : columns _ _ A b = 0) (hi : b i = 1) : residue A j = 0 := by
  funext l
  have he : dot (columns _ _ A b) (cr A j l i) = 0 := by rw [hz]; simp [dot]
  rw [columns_apply] at he
  have hh (X : Tag n → R q) (w : R q) : dot (∑ t, X t) w = ∑ t, dot (X t) w := by
    simp only [dot,Finset.sum_apply,Finset.sum_mul]
    exact Finset.sum_comm
  have hs (c : ℝ) (v w : R q) : dot (c • v) w = c * dot v w := by
    simp only [dot,Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]
  simp only [hh,hs,cr_eq,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true,hi,one_mul] at he
  exact he

lemma res_same (j : Tag n) (hz : columns _ _ A b = 0) (hi : b i = 1) {C : Frame n q}
    (h : columns _ _ B b = columns _ _ C b) :
    diffRes j A B = diffRes j A C := by
  have he (t : ℝ) : residue (A + t • (B-C)) j = 0 := by
    apply res_null j _ hi
    simp [hz,h]
  have hu := ((smooth_residue j).differentiable (by simp) A).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (line A (B-C)) (by simp)
  simp only [Function.comp_def,he] at hu
  rw [← sub_eq_zero,← map_sub]
  exact hu.unique (hasDerivAt_const _ _)

lemma select_row (hq : Fintype.card (Tag n) ≤ q) (hz : columns _ _ A b = 0)
    (hi : b i = 1) (hs : Single A i) :
    ∃ (r : Fin q) (w : R q), ∀ B : Frame n q, columns _ _ B b = w → diffRes i A B r ≠ 0 := by
  obtain ⟨w,hw⟩ := outside hq hz hi
  let C : Frame n q := Pi.single i w
  have hc : columns _ _ C b = w := by rw [pick,hi,one_smul]
  have hn : diffRes i A C ≠ 0 := by
    intro he
    obtain ⟨a,_,ha⟩ := moves hz hi hs he
    exact hw a (by rwa [hc] at ha)
  obtain ⟨r,hr⟩ := Function.ne_iff.mp hn
  exact ⟨r,w,fun B hb => by rw [res_same i hz hi (hb.trans hc.symm)]; exact hr⟩

end

lemma onto_by_dot (T : P →ₗ[ℝ] R n) (h : ∀ a : R n, a ≠ 0 → ∃ v, dot a (T v) ≠ 0) :
    Function.Surjective T := by
  intro y
  by_contra hn
  obtain ⟨f,hf,hs⟩ := Submodule.exists_dual_map_eq_bot_of_notMem
    (show y ∉ LinearMap.range T from hn) inferInstance
  let a := fun i => f (basisVector i)
  have he (u) : f u = dot a u := by
    conv_lhs => rw [← basis_sum u]
    simp [a,dot,mul_comm]
  have ha : a ≠ 0 := by
    intro hz
    exact hf (by rw [he,hz]; simp [dot])
  obtain ⟨v,hv⟩ := h a ha
  have hu : f (T v) ∈ (LinearMap.range T).map f := ⟨_,⟨v,rfl⟩,rfl⟩
  rw [hs] at hu
  exact hv ((he _).symm.trans hu)

def gradient (Z : P × R n → Frame n q) (L : P × R n → Rate n q)
    (i : Tag n) (r : Fin q) (y : P × R n) : R n :=
  fun j => diffRes i (Z y) (L y (basisVector j)) r

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
lemma gradient_apply (Z : P × R n → Frame n q) (L : P × R n → Rate n q)
    (i : Tag n) (r : Fin q) (y : P × R n) (a : R n) :
    dot a (gradient Z L i r y) = diffRes i (Z y) (L y a) r := by
  conv_rhs => rw [← basis_sum a]
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,dot,gradient]

end Gromov.Curved.Minor
end
