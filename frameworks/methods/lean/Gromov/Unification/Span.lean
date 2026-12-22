module

public import Gromov.Rigidity.Manifold

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Unification
open Gromov.Jets
open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets Matrix

variable {n q : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]

open Rigidity Rigidity.Paired Universal Jets.RealChart
variable {b : RingX n q}

def Full (X : M → R q) : Prop :=
  ∀ p : M, ∀ (v : Fin q → ℝ) (c : ℝ), (∀ᶠ z in 𝓝 p, v ⬝ᵥ X z = c) → v = 0

lemma span_patch {O : Set (R n)} (hO : IsOpen O) (p : O) {X : R n → R q} (hX : OnPatch O X)
    (ht : Forces b) (hb : denom b (Expr.weight b) (jet (Expr.weight b) X p.val) ≠ 0)
    (v : R q) (c : ℝ) (hv : ∀ z ∈ O, v ⬝ᵥ X z = c) : v = 0 := by
  have hr : denom b (Expr.weight b) (jet (Expr.weight b) X p.val) =
      raw (fields hO p hX) p b :=
    Expr.read_weight (gather_reads hO p p hX _) le_rfl
  obtain ⟨f,⟨a,ha⟩,hn⟩ := ht _ (hr.symm.trans_ne hb)
  let m := both hO p hX hX
  let e := (atPt p p).comp m
  have he : relations n q ≤ RingHom.ker e.toRingHom := by
    intro g hg
    change atPt p p (m g) = 0
    rw [show m g = 0 from respects hO p hX hX (fun _ _ _ _ => rfl) hg,map_zero]
  have hdet : raw (fields hO p hX) p a.det ≠ 0 := by
    rw [← original hO p hX hX]
    exact (ha e he ((original hO p hX hX p f).trans_ne hn)).1
  let x := Paired.jets hO p hX
  let T (u : MI n) : Fn p := ∑ r, v r • x r u
  have h0 : T 0 = algebraMap ℝ (Fn p) c := by
    apply Subtype.ext
    funext z
    change atPt p z (T 0) = c
    simp only [T,x,map_sum,map_smul,value,smul_eq_mul]
    exact hv z z.property
  have hs (u : MI n) (i : Fin n) : differentiate hO p i (T u) = T (u+unitMI i) := by
    simp only [T,x,map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    exact ((differentiate hO p i).map_smul (v r) _).trans
      (congrArg (v r • ·) (follows hO p hX i r u))
  have hz (u : MI n) (hu : u ≠ 0) : T u = 0 := by
    induction u using mi_induction with
    | base => exact (hu rfl).elim
    | step t i ih =>
      rw [← hs]
      by_cases h : t = 0
      · rw [h,h0,Derivation.map_algebraMap]
      · rw [ih h,map_zero]
  let Z := a.matrix (fun r t => raw (fields hO p hX) p (MvPolynomial.X (r,t)))
  have hu : IsUnit Z := (isUnit_iff_isUnit_det Z).mpr
    (isUnit_iff_ne_zero.mpr ((a.det_value _).symm.trans_ne hdet))
  apply mulVec_injective_of_isUnit ((isUnit_transpose _).mpr hu)
  rw [mulVec_zero]
  funext s
  have hv := congrArg (atPt p p) (hz (a.a s) (a.positive s))
  have hd r t : atPt p p (x r t) = raw (fields hO p hX) p (MvPolynomial.X (r,t)) :=
    model_eval hO (fun r y => X y.val r) (fun r => (fields hO p hX r).property) _ p
  simp only [T,map_sum,map_smul,hd,smul_eq_mul,map_zero] at hv
  change (∑ r, Z r s * v r) = 0
  exact (Finset.sum_congr rfl fun r _ => mul_comm _ _).trans hv

theorem full (C : Cover n M) (ht : Forces b) {X : M → R q}
    (hX : X ∈ C.admissible b (Expr.weight b)) : Full X := by
  intro p v d hv
  obtain ⟨i,hi⟩ := C.covers p
  let c := C.chart i
  have hs : p ∈ c.val.source := C.small_inside i (interior_subset hi)
  obtain ⟨V,hV,ho,hp⟩ := mem_nhds_iff.mp hv
  let O := c.val.target ∩ c.val.symm ⁻¹' V
  have hO : IsOpen O := c.val.symm.isOpen_inter_preimage ho
  let x : O := ⟨c.val p,c.val.map_source hs,show c.val.symm (c.val p) ∈ V by rwa [c.val.left_inv hs]⟩
  have hx : OnPatch O (localMap X c) := fun z =>
    (hX.1 c).contDiffAt (c.val.open_target.mem_nhds z.property.1)
  exact span_patch hO x hx ht (hX.2 i _ ⟨p,interior_subset hi,rfl⟩) v d (fun _ hz => hV hz.2)

end Gromov.Unification
end
