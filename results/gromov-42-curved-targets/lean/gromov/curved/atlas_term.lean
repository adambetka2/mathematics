module

public import gromov.curved.atlas_local

@[expose] public section

/-! Transport a local solution and its weighted right hand side to arbitrary coordinates. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Atlas

variable {n q : ℕ}

variable {k b : ℕ} {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (R n) M] [ChartedSpace (R q) N]
    {C : Cover n M} {D : Cover q N} {f g : M → N}
    {c : Chart n M} {d : Chart q N} {x : M}
    {O : ℕ → Set (Tower n k (R q))}

variable {a : Chart n M} {e : Chart q N} {u : R n}
    {ρ : Partition n M} {σ : Partition q N} {i j : ℕ}
    {h : Tensors q N} {t : Tensors n M} {z : Inputs n q k}

variable {B : Book n k D h}

variable [IsManifold 𝓘(ℝ,R n) ∞ M] [IsManifold 𝓘(ℝ,R q) ∞ N]

lemma term_spec (hρ : Inside ρ C) (hσ : Inside σ D) (hh : SmoothTensor h) (hf : f ∈ B.good C)
    (ht : SmoothTensor t) (hu : u ∈ domain f c d)
    (hi : i ∈ ρ.fintsupport (c.val.symm u)) (hj : j ∈ σ.fintsupport (f (c.val.symm u))) :
    let V := sectionTerm C B ρ σ i j f t d ∘ c.val.symm
    ContDiffAt ℝ ∞ V u ∧ change (h d) (inCharts f c d) V u =
      (ρ i (c.val.symm u) * σ j (f (c.val.symm u))) • t c u := by
  let a := C.chart i
  let e := D.chart j
  let X := inCharts f a e
  let Y := localField C B ρ σ i j f t
  let τ := changeCoord c a
  let φ := changeCoord e d
  let w := τ u
  let V := push φ X Y
  let p := c.val.symm u
  have ha : u ∈ overlap c a := hρ.overlap hu.1 hi
  have he : w ∈ domain f a e := at_dom (hρ.source hi) (hσ.source hj)
  have he' : w ∈ domain f a d := at_dom (hρ.source hi) hu.2
  have hd : X w ∈ overlap e d := to_target he he'.2
  have hx : ContDiffAt ℝ ∞ X w := (reg hf.1 he).atPt
  obtain ⟨hy,hs⟩ := local_solution ρ σ hf ht (hρ.mem hi) (hσ.mem hj)
  have hv : ContDiffAt ℝ ∞ V w :=
    (((change_smooth hd).fderiv_right (m := ∞) (by simp)).comp (f := X) w hx).clm_apply hy
  have hτ : ContDiffAt ℝ ∞ τ u := change_smooth ha
  have hm : inCharts f c d =ᶠ[𝓝 u] (φ ∘ X) ∘ τ := by
    have hu' : u ∈ domain f c e := ⟨hu.1,hσ.source hj⟩
    filter_upwards [(overlap_open c a).eventually_mem ha,(dom_open hf.1 c e).eventually_mem hu']
      with z hz hz'
    change d.val (f (c.val.symm z)) =
      d.val (e.val.symm (e.val (f (a.val.symm (a.val (c.val.symm z))))))
    rw [a.val.left_inv hz.2,e.val.left_inv hz'.2]
  have hw : sectionTerm C B ρ σ i j f t d ∘ c.val.symm =ᶠ[𝓝 u] V ∘ τ := by
    filter_upwards [(overlap_open c a).eventually_mem ha] with z hz
    change fderiv ℝ φ (e.val (f (c.val.symm z))) (Y (τ z)) =
      fderiv ℝ φ (e.val (f (a.val.symm (a.val (c.val.symm z))))) (Y (τ z))
    rw [a.val.left_inv hz.2]
  have heq : change (h d) (φ ∘ X) V w = (ρ i p * σ j (f p)) • t a w :=
    (target hh hd (hx.differentiableAt (by simp)) (hy.differentiableAt (by simp))).trans hs
  refine ⟨(hv.comp (f := τ) u hτ).congr_of_eventuallyEq hw,?_⟩
  rw [germ hm hw]
  funext l r
  rw [source (hτ.differentiableAt (by simp))
    (((change_smooth hd).comp (f := X) w hx).differentiableAt (by simp))
    (hv.differentiableAt (by simp))]
  change (∑ s, ∑ m, J c a u l s * J c a u r m * change (h d) (φ ∘ X) V w s m) =
    (ρ i p * σ j (f p)) * t c u l r
  rw [heq,ht.2.2 c a u ha.1 ha.2]
  simp only [Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

omit [IsManifold 𝓘(ℝ,R n) ∞ M] in
lemma term_covariant (C : Cover n M) (B : Book n k D h) (ρ : Partition n M)
    (hσ : Inside σ D) (t : Tensors n M) (i : ℕ) (hj : j ∈ σ.fintsupport (f x))
    (hd : f x ∈ d.val.source) (he : f x ∈ e.val.source) :
    sectionTerm C B ρ σ i j f t e x =
      fderiv ℝ (changeCoord d e) (d.val (f x)) (sectionTerm C B ρ σ i j f t d x) :=
  cocycle (hσ.source hj) hd he _

end Gromov.Curved.Atlas
end
