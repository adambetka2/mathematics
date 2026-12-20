module

public import gromov.lifting.statement
public import gromov.lifting.local_result

@[expose] public section

/-! Transport of parametric variations and equality of metrics on open subdomains. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets Gromov.Nash

namespace Gromov.Lifting

variable {n q k j : ℕ} {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q]
  {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
  {C : Cover n M} {S : Machine n q k} {g : Tensors n M}
  {U V K L W : Set M} {c d : Chart n M} {x : R n}
  {X : P → M → R q} {H Y : Time × P → M → R q}

open Gromov.Patching

lemma Maps.reparam {r : Q → P} (h : Maps n U X) (hr : Continuous r) :
    Maps n U (X ∘ r) :=
  fun c x hx hy p => (h c x hx hy (r p)).reparam hr.continuousAt rfl

lemma Maps.add {Z : P → M → R q} (h : Maps n U X) (hz : Maps n U Z) :
    Maps n U (fun a => X a + Z a) :=
  fun c x hx hy p => (h c x hx hy p).add (hz c x hx hy p)

lemma metric_congr {f h : M → R q} (hx : x ∈ c.val.target)
    (he : f =ᶠ[𝓝 (c.val.symm x)] h) : metric f c x = metric h c x := by
  have ht : localMap f c =ᶠ[𝓝 x] localMap h c := local_congr hx he
  funext i j
  simp only [metric,partialMap,ht.fderiv_eq]

lemma support_place {v : R n → R q} (hd : L ⊆ d.val.source) (hv : Off (d.val '' L) v)
    {y : M} (hy : y ∉ L) : place d v y = 0 := by
  unfold place
  split
  · rename_i h
    apply hv
    rintro ⟨z,hz,he⟩
    exact hy (d.val.injOn (hd hz) h he ▸ hz)
  · rfl

variable [IsManifold 𝓘(ℝ,R n) ∞ M]

lemma maps_place {v : P → R n → R q} (hL : IsClosed L) (hd : L ⊆ d.val.source)
    (hv : ∀ a x, Family v a x) (ho : ∀ a, Off (d.val '' L) (v a)) :
    Maps n U (fun a => place d (v a)) := by
  intro c x hx _ a
  by_cases hy : c.val.symm x ∈ L
  · have hw : x ∈ overlap c d := ⟨hx,hd hy⟩
    have hu : Reg (changeCoord c d) x :=
      ((overlap_open _ _).eventually_mem hw).mono fun _ hz => change_smooth hz
    refine ((hv a _).pull hu rfl).congr ?_
    filter_upwards [(overlap_open c d).eventually_mem hw] with y he
    intro b
    simp only [localMap,place,changeCoord,Function.comp_apply,ite_eq_left (show c.val.symm y ∈
      d.val.source from he.2)]
  · refine (Family.const (v := (0 : R n → R q)) (Reg.of_global contDiff_const)).congr ?_
    filter_upwards [(c.val.symm.continuousAt hx).eventually
      (hL.isOpen_compl.eventually_mem hy)] with y he
    exact fun b => (support_place hd (ho b) he).symm

lemma metric_transport {f : M → R q} (hx : x ∈ overlap c d)
    (hf : ContDiffAt ℝ ∞ (localMap f d) (changeCoord c d x)) (i j : Fin n) :
    2 * metric f c x i j =
      ∑ a, ∑ b, J c d x i a * J c d x j b * (2 * metric f d (changeCoord c d x) a b) := by
  have he (l : Fin n) (r : Fin q) : partialMap f c x l r =
      ∑ a, J c d x l a * partialMap f d (changeCoord c d x) a r := by
    unfold partialMap
    rw [(map_change hx f).fderiv_eq,fderiv_comp _ (hf.differentiableAt (by simp))
      ((change_smooth hx).differentiableAt (by simp)),ContinuousLinearMap.comp_apply]
    conv_lhs => rw [← basis_sum (fderiv ℝ (changeCoord c d) x (basisVector l))]
    simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rfl
  simp only [← metric_self,linearized]
  conv_lhs => simp only [he]
  exact polar _ _ _ _

lemma eq_chart {Z : P → M → R q} (hx : Maps n U X) (hz : Maps n U Z)
    (h : x ∈ overlap c d) (hy : c.val.symm x ∈ U) (p : P)
    (he : metric (Z p) d (changeCoord c d x) = metric (X p) d (changeCoord c d x)) :
    metric (Z p) c x = metric (X p) c x := by
  have hs : d.val.symm (changeCoord c d x) ∈ U := by
    rwa [changeCoord,Function.comp_apply,d.val.left_inv h.2]
  funext i j
  apply mul_left_cancel₀ (two_ne_zero (α := ℝ))
  rw [metric_transport h (hz d _ (switched h).1 hs p).atPt,
    metric_transport h (hx d _ (switched h).1 hs p).atPt,he]

def blend (χ : M → ℝ) (Y H : P → M → R q) (a : P) (y : M) :=
  Y a y + χ y • (H a y - Y a y)

lemma maps_blend {Z : P → M → R q} {χ : M → ℝ}
    (hχ : ContMDiff 𝓘(ℝ,R n) 𝓘(ℝ) ∞ χ)
    (hK : IsClosed K) (hKV : K ⊆ V) (ho : ∀ y ∉ K, χ y = 0)
    (hY : Maps n U X) (hH : Maps n V Z) : Maps n U (blend χ X Z) := by
  intro c x hx hy p
  have h := hY c x hx hy p
  by_cases hu : c.val.symm x ∈ K
  · have hr : Reg (χ ∘ c.val.symm) x :=
      (c.val.open_target.eventually_mem hx).mono fun y ht => scalar_of_smooth hχ c ⟨y,ht⟩
    exact h.add ((Family.const hr).bilin ((hH c x hx (hKV hu) p).sub h)
      (ContinuousLinearMap.lsmul ℝ ℝ))
  · apply h.congr
    filter_upwards [(c.val.symm.continuousAt hx).eventually
      (hK.isOpen_compl.eventually_mem hu)] with y he
    intro b
    simp [localMap,blend,ho _ he]

end Gromov.Lifting
end
