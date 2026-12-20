module
public import wave3.differential_waring.strata
public import gromov.avoid
public import Mathlib.Analysis.Calculus.FDeriv.Prod
@[expose] public section
noncomputable section
namespace Wave3.Waring.Strata
open HigherOrderPDE HigherOrderPDE.Waring HigherOrderPDE.Waring.Exact Gromov.Targets
open TopologicalSpace Topology Set
open scoped ContDiff
variable {n p m : ℕ}

abbrev Param (n m : ℕ) := Fin m → R n
abbrev Data (n m p : ℕ) := Param n m × R n × Slots n p
abbrev Tag (n m p : ℕ) := SymSlotP n p × (Fin m → ℕ) × (Fin m → ℕ)

def test (u : R n → Param n m) (t : Tag n m p) (z : Data n m p) : ℝ × R m :=
  (z.2.2 t.1 - 1, fun j =>
    step (denseSeq (R n) (t.2.1 j)) (t.2.2 j) (z.2.2,u z.2.1 j + z.1 j))

lemma smooth_test (u : R n → Param n m) (t : Tag n m p) (z : Data n m p)
    (hu : ContDiffAt ℝ ∞ u z.2.1) : ContDiffAt ℝ ∞ (test u t) z := by
  apply ContDiffAt.prodMk
  · fun_prop
  rw [contDiffAt_pi]
  intro j
  apply (regular _ _).contDiffAt.comp z
  have hh := hu.comp z (contDiffAt_fst.comp z contDiffAt_snd)
  fun_prop

lemma aux {u : R n → Param n m} {t : Tag n m p} {z : Data n m p}
    {L : Data n m p →L[ℝ] ℝ × R m} (h : HasFDerivAt (test u t) L z)
    (d : Data n m p) : (L d).1 = d.2.2 t.1 := by
  have hm := (((hasFDerivAt_pi'.mp (hasFDerivAt_id (𝕜 := ℝ) z).snd.snd) t.1).sub_const (1:ℝ))
  exact DFunLike.congr_fun (h.fst.unique hm) d

lemma col {u : R n → Param n m} {t : Tag n m p} {z : Data n m p}
    {L : Data n m p →L[ℝ] ℝ × R m} (h : HasFDerivAt (test u t) L z)
    (d : Param n m) (j : Fin m) :
    (L (d,0,0)).2 j =
      fderiv ℝ (step (denseSeq (R n) (t.2.1 j)) (t.2.2 j))
        (z.2.2,u z.2.1 j + z.1 j) (0,d j) := by
  have ha := ((hasDerivAt_id' (0:ℝ)).smul_const ((d,0,0) : Data n m p)).const_add z
  simp only [one_smul] at ha
  have hh := (hasFDerivAt_pi'.mp h.snd j)
  have he := (show HasFDerivAt _ _ (z+(0:ℝ) • ((d,0,0) : Data n m p)) from
    by rw [zero_smul,add_zero];exact hh).comp_hasDerivAt 0 ha
  let w := denseSeq (R n) (t.2.1 j)
  let k := t.2.2 j
  let pt : Slots n p × R n := (z.2.2,u z.2.1 j + z.1 j)
  have hb := ((hasDerivAt_id' (0:ℝ)).smul_const ((0,d j) : Slots n p × R n)).const_add pt
  simp only [one_smul] at hb
  have hh' := ((regular (p := p) w k).differentiable (by simp) (pt+0 • ((0,d j) : Slots n p × R n))).hasFDerivAt.comp_hasDerivAt 0 hb
  simp only [Function.comp_def,test,Prod.fst_add,Prod.snd_add,
    smul_zero,add_zero,Pi.add_apply,Pi.smul_apply,← add_assoc,zero_smul,pt,Prod.smul_mk,Prod.mk_add_mk] at he hh'
  exact he.unique hh'

theorem covered (hn : 0 < n) (u : R n → Param n m) (z : Data n m p)
    (hu : ContDiffAt ℝ ∞ u z.2.1) (s : SymSlotP n p) (hs : z.2.2 s = 1)
    (hz : ∀ j, eval (z.2.2,u z.2.1 j + z.1 j) = 0) :
    ∃ t, z ∈ Gromov.Avoid.regular (test u (p := p) t) := by
  have hb : z.2.2 ≠ 0 := by intro h; simp [h] at hs
  choose a k h0 h1 using fun j => hit hn z.2.2 hb _ (hz j)
  let t : Tag n m p := (s,a,k)
  let L := fderiv ℝ (test u t) z
  have hc := smooth_test u t z hu
  have hd : HasFDerivAt (test u t) L z := (hc.differentiableAt (by simp)).hasFDerivAt
  refine ⟨t,Prod.ext (sub_eq_zero.mpr hs) (funext h0),L,
    hc.hasStrictFDerivAt hd (by simp),?_⟩
  apply LinearMap.range_eq_top.mpr
  rintro ⟨c,v⟩
  let D : Data n m p := (0,0,c • z.2.2)
  let b (j) := step (denseSeq (R n) (a j)) (k j + 1) (z.2.2,u z.2.1 j + z.1 j)
  let d : Param n m := fun j => ((v j - (L D).2 j) / b j) • denseSeq (R n) (a j)
  refine ⟨D+(d,0,0),?_⟩
  change L (D+(d,0,0)) = _
  rw [map_add]
  apply Prod.ext
  · simp [aux hd,D,t,hs]
  funext j
  simp only [Prod.snd_add,Pi.add_apply,col hd]
  have hw : (0,d j) = ((v j - (L D).2 j) / b j) •
      ((0,denseSeq (R n) (a j)) : Slots n p × R n) := by simp [d,Prod.smul_mk]
  rw [hw,map_smul,smul_eq_mul]
  change (L D).2 j + (v j - (L D).2 j) / b j * b j = v j
  rw [div_mul_cancel₀ _ (h1 j),add_sub_cancel]
end Wave3.Waring.Strata
