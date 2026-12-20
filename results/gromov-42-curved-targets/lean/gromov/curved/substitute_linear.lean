module

public import gromov.curved.substitute

@[expose] public section

/-! Linear dependence on the datum and vanishing of the entire rule off the closed support. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Substitute

variable {n q : ℕ}

variable {k : ℕ} {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {φ : R n → R n} {a : R n × E × F → G} {f : R n → E} {g : R n → F} {x : R n}

def includeF (n k : ℕ) (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] : Tower n k F →L[ℝ] Args n k E F :=
  (ContinuousLinearMap.inr ℝ (R n) _).comp (ContinuousLinearMap.inr ℝ _ _)

def lin (φ : R n → R n) (a : R n × E × F → G) (k : ℕ) (z : R n × Tower n k E) :
    Tower n k F →L[ℝ] Tower n k G :=
  (fderiv ℝ (lift φ a k) (z.1,z.2,0)).comp (includeF n k E F)

variable {z : R n × Tower n k E}

lemma origin (z : R n × Tower n k E) :
    base (z.1,z.2,(0 : Tower n k F)) = (z.1,value n k E z.2,0) := by
  simp [base]

lemma smooth_lin (hp : ContDiffAt ℝ ∞ φ z.1)
    (ha : ContDiffAt ℝ ∞ a (z.1,value n k E z.2,0)) :
    ContDiffAt ℝ ∞ (lin φ a k) z := by
  have hh := smooth (z := (z.1,z.2,(0 : Tower n k F))) (a := a) hp
    (by rw [origin]; exact ha)
  exact ((hh.fderiv_right (m := ∞) (by simp)).comp
    (f := fun w : R n × Tower n k E => (w.1,w.2,(0 : Tower n k F))) z
    (contDiffAt_fst.prodMk (contDiffAt_snd.prodMk contDiffAt_const))).clm_comp contDiffAt_const

lemma zero_lin (φ : R n → R n) (ha : a =ᶠ[𝓝 (z.1,value n k E z.2,0)] 0) :
    lin φ a k z = 0 := by
  have hh : a =ᶠ[𝓝 (base (z.1,z.2,(0 : Tower n k F)))] 0 := by rwa [origin]
  have he : lift φ a k =ᶠ[𝓝 (z.1,z.2,0)] 0 := by
    filter_upwards [base_smooth.continuous.continuousAt.eventually
      (eventually_eventually_nhds.mpr hh)] with y hy
    exact zero φ hy
  rw [lin,he.fderiv_eq]
  simp

lemma read_lin (hp : Nash.Reg φ x) (hf : Nash.Reg f (φ x)) (hg : Nash.Reg g (φ x))
    (ha : ∀ v, Nash.Reg a (x,f (φ x),v))
    (hl : ∀ t : ℝ, ∀ y u v, a (y,u,t • v) = t • a (y,u,v)) (k : ℕ) :
    lin φ a k (x,jet k f (φ x)) (jet k g (φ x)) =
      jet k (fun y => a (y,f (φ y),g (φ y))) x := by
  let z : Args n k E F := (x,jet k f (φ x),0)
  let v := includeF n k E F (jet k g (φ x))
  let p := fun y => (y,f (φ y),g (φ y))
  have hB := smooth (a := a) (z := z) hp.atPt (by
    simp only [base,z,map_zero,value_jet]
    exact (ha _).atPt)
  have hu := (hB.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (line z v) (by simp)
  have hs : Nash.Reg p x := by
    filter_upwards [hp,hp.atPt.continuousAt.eventually hf,hp.atPt.continuousAt.eventually hg]
      with y hy hfy hgy
    exact contDiffAt_id.prodMk ((hfy.comp y hy).prodMk (hgy.comp y hy))
  have hr : Nash.Reg (a ∘ p) x := by
    filter_upwards [hs,hs.atPt.continuousAt.eventually (ha (g (φ x)))] with y hy hya
    exact hya.comp y hy
  have he : lift φ a k ∘ (fun t : ℝ => z + t • v) =
      fun t : ℝ => 0 + t • jet k (a ∘ p) x := by
    funext t
    have H : z + t • v = atMap k φ f (t • g) x := by
      change (x+t • (0:R n),jet k f (φ x)+t • (0:Tower n k E),
        0 + t • jet k g (φ x)) = (x,jet k f (φ x),jet k (t • g) (φ x))
      rw [jet_const_smul hg,zero_add,smul_zero,add_zero,smul_zero,add_zero]
    rw [Function.comp_apply,H,read hp hf (g := t • g) (hg.mono fun _ hy => hy.const_smul t)
      (ha _) k,zero_add,← jet_const_smul hr]
    exact congrArg (fun h => jet k h x) (funext fun y => hl t y _ _)
  rw [he] at hu
  exact hu.unique (line 0 _)

end Gromov.Curved.Substitute
end
