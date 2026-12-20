module

public import gromov.curved.atlas_change

@[expose] public section

/-! Target covariance includes both Hessian terms coming from the variation of the transition. -/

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

variable {e a : Chart q N} {h : Tensors q N} {z : R q}
    [IsManifold 𝓘(ℝ,R q) ∞ N]

omit [IsManifold 𝓘(ℝ,R q) ∞ N] in
lemma pairing (hh : SmoothTensor h) (hz : z ∈ overlap e d) (u v : R q) :
    contract (h e z) u v = contract (h d (changeCoord e d z))
      (fderiv ℝ (changeCoord e d) z u) (fderiv ℝ (changeCoord e d) z v) := by
  rw [expand]
  unfold contract
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hh.2.2 _ _ _ hz.1 hz.2,mul_comm (u i * v j)]
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [J,changeCoord,Function.comp_apply]
  ring

lemma pairing_diff (hh : SmoothTensor h) (hz : z ∈ overlap e d) (w u v : R q) :
    let φ := changeCoord e d
    let A := fderiv ℝ φ z
    let B := fderiv ℝ (fderiv ℝ φ) z w
    contract (fderiv ℝ (h e) z w) u v =
      contract (fderiv ℝ (h d) (φ z) (A w)) (A u) (A v) +
      contract (h d (φ z)) (B u) (A v) + contract (h d (φ z)) (A u) (B v) := by
  let φ := changeCoord e d
  have he := ((hh.1 e).contDiffAt (e.val.open_target.mem_nhds hz.1)).differentiableAt
    (by simp)
  have hd := ((hh.1 d).contDiffAt (d.val.open_target.mem_nhds (switched hz).1)).differentiableAt
    (by simp)
  have hm := (change_smooth hz).differentiableAt (by simp)
  have hi := ((change_smooth hz).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have ha := he.hasFDerivAt.comp_hasDerivAt_of_eq 0 (line z w) (by simp)
  have hb := hm.hasFDerivAt.comp_hasDerivAt_of_eq 0 (line z w) (by simp)
  have hc := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hb (by simp)
  have hj := hi.hasFDerivAt.comp_hasDerivAt_of_eq 0 (line z w) (by simp)
  have hl := contract_deriv ha (hasDerivAt_const (0:ℝ) u) (hasDerivAt_const (0:ℝ) v)
  have hr := contract_deriv hc (hj.clm_apply (hasDerivAt_const (0:ℝ) u))
    (hj.clm_apply (hasDerivAt_const (0:ℝ) v))
  simp only [Function.comp_apply,zero_smul,add_zero,map_zero] at hl hr
  rw [show contract (h e z) 0 v = 0 by simp [contract],
    show contract (h e z) u 0 = 0 by simp [contract],add_zero,add_zero] at hl
  refine hl.unique (hr.congr_of_eventuallyEq ?_)
  filter_upwards [(line z w).continuousAt.preimage_mem_nhds
    ((overlap_open e d).mem_nhds (by simpa using hz))] with t ht
  exact pairing hh ht u v

def push (φ : R q → R q) (X V : R n → R q) (u : R n) :=
  fderiv ℝ φ (X u) (V u)

variable {X V : R n → R q} {u : R n}

lemma push_deriv {φ : R q → R q} (hp : ContDiffAt ℝ ∞ φ (X u))
    (hx : DifferentiableAt ℝ X u) (hv : DifferentiableAt ℝ V u) (w : R n) :
    fderiv ℝ (push φ X V) u w = fderiv ℝ φ (X u) (fderiv ℝ V u w) +
      fderiv ℝ (fderiv ℝ φ) (X u) (V u) (fderiv ℝ X u w) := by
  have hd := (hp.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  change fderiv ℝ (fun y => (fderiv ℝ φ ∘ X) y (V y)) u w = _
  rw [fderiv_clm_apply (c := fderiv ℝ φ ∘ X) (hd.comp _ hx) hv,fderiv_comp _ hd hx]
  exact congrArg (_ + ·) (hp.isSymmSndFDerivAt (by simp) _ _)

lemma target (hh : SmoothTensor h) (hz : X u ∈ overlap e d)
    (hx : DifferentiableAt ℝ X u) (hv : DifferentiableAt ℝ V u) :
    change (h d) (changeCoord e d ∘ X) (push (changeCoord e d) X V) u =
      change (h e) X V u := by
  have addL (m : Mat q) (w a b : R q) :
      contract m (w+a) b = contract m w b + contract m a b := by
    simp [contract,mul_add,add_mul,Finset.sum_add_distrib]
  have addR (m : Mat q) (w a b : R q) :
      contract m w (a+b) = contract m w a + contract m w b := by
    simp [contract,mul_add,Finset.sum_add_distrib]
  funext i j
  simp only [change,Function.comp_apply,fderiv_comp _ ((change_smooth hz).differentiableAt
    (by simp)) hx,ContinuousLinearMap.comp_apply,push_deriv (change_smooth hz) hx hv,
    addL,addR]
  rw [pairing_diff hh hz,pairing hh hz,pairing hh hz]
  unfold push
  ring

lemma cocycle {p : N} (ha : p ∈ a.val.source) (hd : p ∈ d.val.source)
    (he : p ∈ e.val.source) (v : R q) :
    fderiv ℝ (changeCoord a e) (a.val p) v =
    fderiv ℝ (changeCoord d e) (d.val p) (fderiv ℝ (changeCoord a d) (a.val p) v) := by
  have h1 : a.val p ∈ overlap a d :=
    ⟨a.val.map_source ha,show a.val.symm (a.val p) ∈ _ by rw [a.val.left_inv ha]; exact hd⟩
  have hp : changeCoord a d (a.val p) = d.val p := congrArg d.val (a.val.left_inv ha)
  have h2 : changeCoord a d (a.val p) ∈ overlap d e := by
    rw [hp]
    exact ⟨d.val.map_source hd,show d.val.symm (d.val p) ∈ _ by rw [d.val.left_inv hd]; exact he⟩
  have ht : changeCoord a e =ᶠ[𝓝 (a.val p)] changeCoord d e ∘ changeCoord a d := by
    filter_upwards [(overlap_open a d).eventually_mem h1] with z hz
    exact congrArg e.val (d.val.left_inv hz.2).symm
  rw [ht.fderiv_eq,fderiv_comp _ ((change_smooth h2).differentiableAt (by simp))
    ((change_smooth h1).differentiableAt (by simp)),ContinuousLinearMap.comp_apply,hp]

end Gromov.Curved.Atlas
end
