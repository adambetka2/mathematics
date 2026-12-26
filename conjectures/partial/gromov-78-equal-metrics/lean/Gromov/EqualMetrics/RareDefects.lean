module

public import Gromov.EqualMetrics.IncidenceSystem

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Topology

namespace Gromov.EqualMetrics.Folding

variable {n q k : ℕ}
open Set Gromov.Targets
open scoped Manifold ContDiff
variable {T J : Type} [Fintype T] [Fintype J] {d : ℕ}
variable {B : Set (Set (A T))} {Z : Shift T → A T} {W : Set (Shift T)}
  (s : Scheme T J B Z W)
variable {h : R n → Shift T} {τ : R n → R d} {x l : R n} {I : Set J}
  {p : Params T J d}


open Module Gromov.Avoid

abbrev Pattern (T J : Type) (n q : ℕ) :=
  Pick T q × (Fin (q+1) → ℤ) × J × Fin n × Set J

def Scheme.fault (h : R n → Shift T) (τ : R n → R d) (r : Pattern T J n q) :
    Set (Params T J d) :=
  Prod.fst '' regular (s.tests h τ r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2)

lemma Scheme.test_bound (hn : 2*n ≤ q) (I : Set J) :
    finrank ℝ (Probe s n d I) - finrank ℝ (Tests s q I) ≤ finrank ℝ (Params T J d) - 1 := by
  have hs : finrank ℝ (Probe s n d I) = finrank ℝ (Params T J d) + (n + (n +
      (finrank ℝ (s.hull I) + 1))) := by
    unfold Probe
    simp only [finrank_prod,finrank_fin_fun,finrank_self]
  have ht : finrank ℝ (Tests s q I) = (q+1+1) + finrank ℝ (s.hull I) := by
    unfold Tests
    rw [finrank_prod,finrank_prod,finrank_fin_fun,finrank_self]
  rw [hs,ht]
  omega

lemma Scheme.fault_dim (hn : 2*n ≤ q) (h : R n → Shift T) (τ : R n → R d)
    (r : Pattern T J n q) :
    dimH (s.fault h τ r) ≤ ↑(finrank ℝ (Params T J d) - 1) := by
  let I := r.2.2.2.2
  let f := s.tests h τ r.1 r.2.1 r.2.2.1 r.2.2.2.1 I
  have hh : dimH (s.fault h τ r) ≤ dimH (regular f) :=
    (differentiable_fst (𝕜 := ℝ)).differentiableOn.dimH_image_le
  exact hh.trans ((regular_dim f).trans (Nat.cast_le.mpr (s.test_bound hn I)))

lemma normalize {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {L : R n →L[ℝ] F} (h : ¬ Function.Injective L) :
    ∃ (l : R n) (i : Fin n), l i = 1 ∧ L l = 0 := by
  obtain ⟨u,v,he,hne⟩ := Function.not_injective_iff.mp h
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  refine ⟨(u i - v i)⁻¹ • (u-v),i,?_,?_⟩
  · exact inv_mul_cancel₀ (sub_ne_zero.mpr hi)
  · rw [map_smul,map_sub,he,sub_self,smul_zero]

lemma Scheme.fault_cover (hh : ContDiffAt ℝ ∞ h x) (ht : ContDiffAt ℝ ∞ τ x)
    (hit : Function.Injective (fderiv ℝ τ x))
    (hm : h x+p.1 ∈ W) (hw : Incidence q (h x+p.1) (Z (h x+p.1)))
    (hn : ¬ Function.Injective (fderiv ℝ (s.profile h τ p) x)) :
    ∃ r : Pattern T J n q, p ∈ s.fault h τ r := by
  obtain ⟨e,z,δ,hz⟩ := hw
  obtain ⟨l,a,ha,hl⟩ := normalize hn
  obtain ⟨j,I,hI,hy⟩ := s.reaches (h x + p.1) hm
  let y : s.hull I := ⟨_,hy⟩
  let w : Probe s n d I := (p,x,l,y,δ)
  have he : s.u j + y.val = Z (h x+p.1) := add_sub_cancel _ _
  have hn' : l ≠ 0 := by
    intro he
    rw [he,Pi.zero_apply] at ha
    exact zero_ne_one ha
  have hs := s.tests_smooth (w := w) hh ht e z j a
  refine ⟨(e,z,j,a,I),w,⟨?_,_,hs.hasStrictFDerivAt (hs.differentiableAt (by simp)).hasFDerivAt (by simp),?_⟩,rfl⟩
  · change (s.grid_test h e z j a w, (s.hull I).orthogonalProjectionOnto
      (fderiv ℝ (s.profile h τ p) x l)) = _
    rw [hl,map_zero]
    refine Prod.ext ?_ rfl
    refine Prod.ext ?_ (sub_eq_zero.mpr ha)
    funext i
    change h x (e i) + p.1 (e i) -
      ((z i : ℝ) + 1/2 + 2 * δ * ((s.u j + y.val) (e i) - (z i : ℝ) - 1/2)) = 0
    rw [he]
    exact sub_eq_zero.mpr (hz i)
  · exact LinearMap.range_eq_top.mpr (s.tests_onto (w := w) hh ht hit hn' hI e z j a)

lemma Scheme.avoid {N : Type} [Countable N] (hn : 2*n ≤ q) (ht : 0 < Fintype.card T)
    (h : N → R n → Shift T) (τ : N → R n → R d) :
    Dense {p : Params T J d | ∀ m : N, ∀ x : R n, ContDiffAt ℝ ∞ (h m) x →
      ContDiffAt ℝ ∞ (τ m) x → Function.Injective (fderiv ℝ (τ m) x) →
      h m x + p.1 ∈ W → Incidence q (h m x + p.1) (Z (h m x+p.1)) →
      Function.Injective (fderiv ℝ (s.profile (h m) (τ m) p) x)} := by
  classical
  let E := ⋃ m, ⋃ r : Pattern T J n q, s.fault (h m) (τ m) r
  have hp : 0 < finrank ℝ (Params T J d) := by
    rw [finrank_prod,finrank_pi]
    exact Nat.add_pos_left ht _
  have hd : dimH E ≤ ↑(finrank ℝ (Params T J d) - 1) := by
    unfold E
    rw [dimH_iUnion]
    refine iSup_le fun m => ?_
    rw [dimH_iUnion]
    exact iSup_le (s.fault_dim hn (h m) (τ m))
  apply (dense_compl_of_dimH_lt_finrank (hd.trans_lt (Nat.cast_lt.mpr (by omega)))).mono
  intro p hbad m x hh ht hit hm hw
  by_contra hno
  exact hbad (mem_iUnion.mpr ⟨m,mem_iUnion.mpr (s.fault_cover hh ht hit hm hw hno)⟩)

end Gromov.EqualMetrics.Folding
end
