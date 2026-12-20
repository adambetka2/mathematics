module

public import gromov.read_along

@[expose] public section

/-! Transform finite jets of maps and weighted symmetric tensors from an
arbitrary atlas chart c into the chart d used by a partition term. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Jets Gromov.Jets.RealChart Gromov.Universal

namespace Gromov.Targets

variable {n q k : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {c d : Chart n M} {x : R n}

lemma pullback_eq {O : Set (R n)} (hO : IsOpen O) {g : R n → R n}
    {a : R n → F →L[ℝ] ℝ} {f v : R n → F}
    (hg : OnPatch O g) (ha : OnPatch O a) (hv : OnPatch O v)
    (hf : ∀ y : O, ContDiffAt ℝ ∞ f (g y.val)) (L : F →L[ℝ] ℝ)
    (he : ∀ y : O, L (v y.val) = a y.val (f (g y.val)))
    (k : ℕ) (l : List (Fin n)) (hx : x ∈ O) :
    readAlong g a k l x (jet k f (g x)) = L (probe k l (jet k v x)) := by
  by_cases hl : l.length ≤ k
  · let p : O := ⟨x,hx⟩
    exact (read_eval (p := p) (v := fun y => L (v y.val)) hO hg ha hf he hl p).trans
      (probe_apply hO p hv L l hl p).symm
  · simp [readAlong,probe,hl]

def atMap (c d : Chart n M) (k : ℕ) (w : Inputs n q k) (t : Index n q) : ℝ :=
  readAlong (changeCoord d c) (fun _ => (ContinuousLinearMap.proj t.1 : R q →L[ℝ] ℝ))
    k (word_exists t.2).choose (changeCoord c d w.1) w.2

def cell (a b : Fin n) : Mat n →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj b : R n →L[ℝ] ℝ).comp
    (ContinuousLinearMap.proj a : Mat n →L[ℝ] R n)

def factor (ρ : Partition n M) (i : ℕ) (c d : Chart n M) (t : SymSlot n)
    (y : R n) : Mat n →L[ℝ] ℝ :=
  ρ i (d.val.symm y) •
    ∑ a, ∑ b, (J d c y t.out.1 a * J d c y t.out.2 b) • cell a b

def atTensor (ρ : Partition n M) (i : ℕ) (c d : Chart n M) (k : ℕ) (x : R n) :
    Expr.Data n (Tower n k (Mat n)) :=
  fun t l => readAlong (changeCoord d c) (factor ρ i c d t) k l (changeCoord c d x)

lemma factor_apply (ρ : Partition n M) (i : ℕ) {y : R n} (hy : y ∈ overlap d c)
    {h : Tensors n M} (hh : SmoothTensor h) (t : SymSlot n) :
    slot t (weighted ρ i h d y) = factor ρ i c d t y (h c (changeCoord d c y)) := by
  let L := ContinuousLinearMap.apply ℝ ℝ (h c (changeCoord d c y))
  change ρ i (d.val.symm y) * h d y t.out.1 t.out.2 = L (factor ρ i c d t y)
  rw [hh.2.2 d c y hy.1 hy.2]
  simp only [factor,map_smul,map_sum,smul_eq_mul]
  rfl

lemma factor_off (ρ : Partition n M) (i : ℕ) (c d : Chart n M) {y : R n} (hy : y ∈ d.val.target)
    (hi : i ∉ ρ.fintsupport (d.val.symm y)) (t : SymSlot n) :
    factor ρ i c d t =ᶠ[𝓝 y] 0 := by
  filter_upwards [(absent hi).comp_tendsto (d.val.symm.continuousAt hy)] with z hz
  change ρ i (d.val.symm z) = 0 at hz
  simp [factor,hz]

lemma atTensor_off (ρ : Partition n M) (i : ℕ) (hx : x ∈ overlap c d)
    (hi : i ∉ ρ.fintsupport (c.val.symm x)) (k : ℕ) :
    atTensor ρ i c d k x = 0 := by
  funext t l
  exact read_zero _ (factor_off ρ i c d (switched hx).1
    (by rwa [show d.val.symm (changeCoord c d x) = c.val.symm x from d.val.left_inv hx.2]) t) _ _

variable [IsManifold 𝓘(ℝ,R n) ∞ M]

lemma jac_smooth (hx : x ∈ overlap c d) (i j : Fin n) :
    ContDiffAt ℝ ∞ (fun w => J c d w i j) x := by
  have he : ContDiffAt ℝ ∞ (fun w => fderiv ℝ (changeCoord c d) w (basisVector i)) x :=
    ((change_smooth hx).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  exact contDiffAt_pi.mp he j

lemma factor_smooth (ρ : Partition n M) (i : ℕ) (t : SymSlot n) {y : R n} (hy : y ∈ overlap d c) :
    ContDiffAt ℝ ∞ (factor ρ i c d t) y := by
  unfold factor
  exact (scalar_of_smooth (ρ i).contMDiff d ⟨y,hy.1⟩).fun_smul
    (ContDiffAt.sum fun _ _ => ContDiffAt.sum fun _ _ =>
      ((jac_smooth hy _ _).mul (jac_smooth hy _ _)).fun_smul contDiffAt_const)

theorem atMap_jet (hx : x ∈ overlap c d) {X : M → R q} (hX : SmoothMap n X) (k : ℕ) :
    atMap c d k (x,jet k (localMap X c) x) =
      gather k (jet k (localMap X d) (changeCoord c d x)) := by
  funext t
  let L : R q →L[ℝ] ℝ := ContinuousLinearMap.proj t.1
  have he := pullback_eq (overlap_open d c) (g := changeCoord d c)
    (a := fun _ => L) (f := localMap X c) (v := localMap X d)
    (fun y => change_smooth y.property) (fun _ => contDiffAt_const)
    (fun y => patch_of_map hX d ⟨_,y.property.1⟩)
    (fun y => patch_of_map hX c ⟨_,(switched y.property).1⟩)
    L (fun y => congrArg L (map_change y.property X).eq_of_nhds) k
    (word_exists t.2).choose (switched hx)
  rw [change_left hx] at he
  exact he

theorem atTensor_jet (ρ : Partition n M) (i : ℕ) (hx : x ∈ overlap c d)
    {h : Tensors n M} (hh : SmoothTensor h) (k : ℕ) (t : SymSlot n) (l : List (Fin n)) :
    atTensor ρ i c d k x t l (jet k (h c) x) =
      tensorData k t l (jet k (weighted ρ i h d) (changeCoord c d x)) := by
  have hv : OnPatch (overlap d c) (weighted ρ i h d) := fun y =>
    (scalar_of_smooth (ρ i).contMDiff d ⟨_,y.property.1⟩).fun_smul
      ((hh.1 d).contDiffAt (d.val.open_target.mem_nhds y.property.1))
  have he := pullback_eq (overlap_open d c) (g := changeCoord d c)
    (a := factor ρ i c d t) (f := h c) (v := weighted ρ i h d)
    (fun y => change_smooth y.property) (fun y => factor_smooth ρ i t y.property) hv
    (fun y => (hh.1 c).contDiffAt (c.val.open_target.mem_nhds (switched y.property).1))
    (slot t) (fun y => factor_apply ρ i y.property hh t) k l (switched hx)
  rw [change_left hx] at he
  exact he

end Gromov.Targets
end
