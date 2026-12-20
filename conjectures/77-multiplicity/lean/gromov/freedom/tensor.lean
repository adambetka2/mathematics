module

public import gromov.freedom.rule

@[expose] public section

/-! Extend smooth germs of symmetric tensors, retaining the exact derivative data at the chosen point. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Freedom

open scoped ContDiff Manifold
open Filter Topology Set Targets Jets Jets.RealChart
open Curved Curved.Atlas Bendings.Ambient
variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    {O : Set (R n)} {D : Set M} {c : Chart n M} {χ : M → ℝ} {g : R n → Mat n}

def localTensor (c : Chart n M) (χ : M → ℝ) (g : R n → Mat n) : Tensors n M :=
  fun a x i j =>
    χ (a.val.symm x) * contract (g (changeCoord a c x))
      (fderiv ℝ (changeCoord a c) x (basisVector i)) (fderiv ℝ (changeCoord a c) x (basisVector j))

lemma basis_value (m : Mat n) (i j : Fin n) : contract m (basisVector i) (basisVector j) = m i j := by
  simp [contract,basisVector,Pi.single_apply,mul_ite]

lemma on_chart {x : R n} (hx : x ∈ c.val.target) (h : χ (c.val.symm x) = 1) :
    localTensor c χ g c x = g x := by
  funext i j
  have he (v : R n) : fderiv ℝ (changeCoord c c) x v = v := by
    simpa only [c.val.right_inv hx] using identity_coord (c.val.map_target hx) v
  have hv : changeCoord c c x = x := c.val.right_inv hx
  simp only [localTensor,h,hv,one_mul,he,basis_value]

variable [IsManifold 𝓘(ℝ,R n) ∞ M]

theorem tensor (hc : SmoothScalar n χ) (hd : IsClosed D) (hz : ∀ y ∉ D, χ y = 0)
    (hi : D ⊆ c.val.source ∩ c.val ⁻¹' O) (hg : OnPatch O g) (hs : SymmetricOn O g) :
    SmoothTensor (localTensor c χ g) := by
  refine ⟨?_,?_,?_⟩
  · intro a x hx
    by_cases h : a.val.symm x ∈ D
    · obtain ⟨hu,hv⟩ := hi h
      have ht : x ∈ overlap a c := ⟨hx,hu⟩
      have ht' := change_smooth ht
      have he := (hg ⟨_,hv⟩).comp (f := changeCoord a c) x ht'
      have hy (i : Fin n) : ContDiffAt ℝ ∞
          (fun w => fderiv ℝ (changeCoord a c) w (basisVector i)) x :=
        (ht'.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
      apply ContDiffAt.contDiffWithinAt
      exact contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
        (hc a ⟨x,hx⟩).mul (contract_smooth he (hy i) (hy j))
    apply ContDiffAt.contDiffWithinAt
    apply (contDiffAt_const (c := (0 : Mat n))).congr_of_eventuallyEq
    filter_upwards [(a.val.symm.continuousAt hx).eventually
        (hd.isOpen_compl.eventually_mem h)] with y hy
    funext i j
    simp [localTensor,hz _ hy]
  · intro a x _ i j
    by_cases h : a.val.symm x ∈ D
    · exact congrArg (χ (a.val.symm x) * ·)
        (contract_comm (hs _ (hi h).2) _ _)
    simp [localTensor,hz _ h]
  intro a e x hx he i j
  simp only [localTensor,changeCoord,Function.comp_apply,e.val.left_inv he]
  by_cases h : a.val.symm x ∈ D
  · have eq (v : R n) : fderiv ℝ (changeCoord a c) x v =
        fderiv ℝ (changeCoord e c) (e.val (a.val.symm x)) (fderiv ℝ (changeCoord a e) x v) := by
      simpa only [a.val.right_inv hx] using cocycle (a.val.map_target hx) he (hi h).1 v
    unfold changeCoord at eq
    rw [eq,eq (basisVector j),Curved.Atlas.expand,Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => mul_left_comm _ _ _
  simp [hz _ h]

variable [T2Space M] [SecondCountableTopology M]

theorem prescribe (hO : IsOpen O) (ho : O ⊆ c.val.target) (p : O)
    {z : O → Jet n (SymSlot n) ℝ} (hz : Holonomic (calculus p) z) :
    ∃ G : Tensors n M, SmoothTensor G ∧ readTensor p (G c) p = z p := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (R n) M
  have hp := ho p.property
  have hm : c.val.symm p.val ∈ c.val.source ∩ c.val ⁻¹' O :=
    ⟨c.val.map_target hp,show c.val (c.val.symm p.val) ∈ O by rw [c.val.right_inv hp]; exact p.property⟩
  obtain ⟨L,hL,hpl,hlo⟩ := exists_compact_between isCompact_singleton
    (c.val.isOpen_inter_preimage hO) (singleton_subset_iff.mpr hm)
  obtain ⟨χ,hχ,h₀,_⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    𝓘(ℝ,R n) (n := ⊤) isClosed_singleton hpl
  let B : SymSlot n → O → ℝ := fun s x => z x s 0
  let g := Compare.matrix p B
  have hg : OnPatch O g := Compare.matrix_regular fun s => hz.regular s 0
  have hs : SymmetricOn O g := by
    intro x _ i j
    simp only [g,Compare.matrix,Sym2.eq_swap (a := i) (b := j)]
  let G := localTensor c χ g
  have ht : SmoothTensor G := tensor (scalar_of_smooth χ.contMDiff) hL.isClosed h₀ hlo hg hs
  have he : OnPatch O (G c) := fun x => (reg_tensor ht (ho x.property)).atPt
  refine ⟨G,ht,local_eq hO (lift_holonomic hO (entries_smooth hO p he)) hz ?_⟩
  intro s
  have h1 := singleton_subset_iff.mp (subset_interior_iff_mem_nhdsSet.mpr hχ)
  filter_upwards [hO.eventually_mem p.property,(c.val.symm.continuousAt hp).eventually
    (isOpen_interior.eventually_mem h1)] with x hx hx'
  change lift p (entries p (G c) s) (retract p x) 0 = _
  rw [lift_zero (entries_smooth hO p he s) hO]
  change localTensor c χ g c (retract p x).val s.out.1 s.out.2 = _
  rw [show (retract p x).val = x by simp [retract,hx],on_chart (ho hx) (interior_subset hx')]
  simp only [g,Compare.matrix,Sym2.mk_fst_out_snd_out,B]

end Gromov.Freedom
end
