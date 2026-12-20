module

public import gromov.curved.surface_nested

@[expose] public section

/-! Prolong multiplication of the datum by a weight depending on the derivative tower of the map. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Surface.ChartRing

open Gromov.Jets Gromov.Universal Gromov.Curved.FreeMap

variable {n k : ℕ} {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : R n → E} {g : R n → G} {x : R n}
    {a : Tower n k E → ℝ} {z : Tower n (k+k) E}

def down (n k : ℕ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Tower n (k+k) E →L[ℝ] Tower n k E := truncateTower (Nat.le_add_right _ _)

def product (a : Tower n k E → ℝ) (G : Type) [NormedAddCommGroup G] [NormedSpace ℝ G]
    (y : R n × Tower n k E × G) := a y.2.1 • y.2.2

def scale (a : Tower n k E → ℝ) (G : Type) [NormedAddCommGroup G] [NormedSpace ℝ G]
    (z : Tower n (k+k) E) : Tower n (k+k) G →L[ℝ] Tower n k G :=
  (Substitute.lin id (product a G) k (0,nest n k E z)).comp (down n k G)

lemma scale_smooth (ha : ContDiffAt ℝ ∞ a (down n k E z)) :
    ContDiffAt ℝ ∞ (scale a G) z := by
  let L : Tower n (k+k) E → R n × Tower n k (Tower n k E) := fun w => (0,nest n k E w)
  have hc : ContDiff ℝ ∞ L := contDiff_const.prodMk (nest_smooth _ _ _)
  have hh : ContDiffAt ℝ ∞ (product a G) ((L z).1,value n k _ (L z).2,0) := by
    simp only [L,nest_base]
    exact (ha.comp (f := fun w : R n × Tower n k E × G => w.2.1) _
      (contDiffAt_fst.comp _ contDiffAt_snd)).smul (contDiffAt_snd.comp _ contDiffAt_snd)
  exact ((Substitute.smooth_lin (z := L z) contDiffAt_id hh).comp (f := L) z
    hc.contDiffAt).clm_comp contDiffAt_const

lemma scale_zero (ha : a =ᶠ[𝓝 (down n k E z)] 0) : scale a G z = 0 := by
  have hh : product a G =ᶠ[𝓝 (0,value n k _ (nest n k E z),0)] 0 := by
    rw [nest_base]
    have hc : ContinuousAt (fun w : R n × Tower n k E × G => w.2.1)
        (0,down n k E z,0) := by fun_prop
    filter_upwards [hc.eventually ha] with w hw
    exact (congrArg (· • w.2.2) hw).trans (zero_smul _ _)
  rw [scale,Substitute.zero_lin (z := (0,nest n k E z)) id hh]
  rfl

lemma scale_spec (hf : Nash.Reg f x) (hg : Nash.Reg g x) (ha : Nash.Reg a (jet k f x)) :
    scale a G (jet (k+k) f x) (jet (k+k) g x) =
      jet k (fun y => a (jet k f y) • g y) x := by
  have he : Nash.Reg (jet k f) x := hf.mono fun _ hy => jet_smooth hy _
  let F' := fun y => jet k f (x+y)
  let G' := fun y => g (x+y)
  have hm (v : G) : Nash.Reg (product a G) ((0:R n),F' (id 0),v) := by
    simp only [F',id_eq,add_zero]
    have hc : ContinuousAt (fun w : R n × Tower n k E × G => w.2.1) (0,jet k f x,v) := by fun_prop
    filter_upwards [hc.eventually ha] with w hw
    exact (hw.comp (f := fun w : R n × Tower n k E × G => w.2.1) _
      (contDiffAt_fst.comp _ contDiffAt_snd)).smul (contDiffAt_snd.comp _ contDiffAt_snd)
  have hh := Substitute.read_lin (φ := @id (R n)) (x := 0) (f := F') (g := G')
    (Eventually.of_forall fun _ => contDiffAt_id) (translate he) (translate hg) hm
    (by intro t y u v; exact smul_comm _ _ _) k
  simp only [F',G',id_eq,product,jet_translate] at hh
  rw [scale,ContinuousLinearMap.comp_apply,nest_eq hf]
  exact hh.trans (jet_translate k (fun y => a (jet k f y) • g y) x)

end Gromov.Curved.Surface.ChartRing
end
