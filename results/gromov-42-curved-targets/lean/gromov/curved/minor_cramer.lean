module

public import gromov.curved.minor_gram

@[expose] public section

/-! Replace one column, then use Cramer's rule to realize a signed minor times any desired moment. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Minor

variable {n q : ℕ}

open Gromov.Jets Gromov.Jets.RealChart Gromov.Universal

open Gromov.Curved.FreeMap

open Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {Z : ι → R q}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma smooth_det {A : E → Matrix ι ι ℝ} (h : ∀ i j, ContDiff ℝ ∞ (fun z => A z i j)) :
    ContDiff ℝ ∞ (fun z => (A z).det) := by
  simp only [Matrix.det_apply']
  apply ContDiff.sum
  intro σ _
  apply ContDiff.mul contDiff_const
  suffices ∀ I : Finset ι, ContDiff ℝ ∞ (fun z => ∏ i ∈ I, A z (σ i) i) from this _
  intro I
  induction I using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact contDiff_const
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h _ _).mul ih

lemma smooth_adj {A : E → Matrix ι ι ℝ} (h : ∀ i j, ContDiff ℝ ∞ (fun z => A z i j))
    (i j : ι) : ContDiff ℝ ∞ (fun z => (A z).adjugate i j) := by
  simp only [Matrix.adjugate_apply]
  apply smooth_det
  intro l m
  by_cases hl : l = j
  · simp only [Matrix.updateRow_apply,hl,ite_true]
    exact contDiff_const
  · simp only [Matrix.updateRow_apply,hl,ite_false]
    exact h _ _

omit [DecidableEq ι] in
lemma smooth_pair {A B : E → ι → R q} (ha : ContDiff ℝ ∞ A)
    (hb : ContDiff ℝ ∞ B) (i j : ι) : ContDiff ℝ ∞ (fun z => pair (A z) (B z) i j) :=
  ContDiff.sum (s := Finset.univ) fun l _ =>
    (contDiff_pi.mp (contDiff_pi.mp ha i) l).mul (contDiff_pi.mp (contDiff_pi.mp hb j) l)

lemma smooth_left (i : ι) : ContDiff ℝ ∞ (fun Z : ι → R q => left Z i) :=
  contDiff_pi.mpr fun j => smooth_adj (smooth_pair contDiff_id contDiff_id) i j

lemma smooth_residue (i : ι) : ContDiff ℝ ∞ (fun Z : ι → R q => residue Z i) :=
  (columns ι q).contDiff.clm_apply (smooth_left i)

def swap (Z : ι → R q) (i : ι) (r : Fin q) (j : ι) :=
  if j = i then basisVector r else Z j

def cr (Z : ι → R q) (i : ι) (r : Fin q) (s : ι) : R q :=
  let W := swap Z i r
  columns _ _ W (fun l => (pair Z W).adjugate l s)

lemma swap_det (Z : ι → R q) (i : ι) (r : Fin q) :
    (pair Z (swap Z i r)).det = residue Z i r := by
  have he : pair Z (swap Z i r) = (G Z).updateCol i (fun j => Z j r) := by
    ext a b
    by_cases h : b = i
    · simp [pair,swap,h,Curve.dot_basis]
    · simp [G,pair,swap,h]
  rw [he,← cramer_apply,cramer_eq_adjugate_mulVec]
  simp only [mulVec,dotProduct,residue,columns_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rfl

lemma cr_eq (Z : ι → R q) (i : ι) (r : Fin q) (s t : ι) :
    dot (Z t) (cr Z i r s) = if t = s then residue Z i r else 0 := by
  let W := swap Z i r
  let M := pair Z W
  rw [cr]
  dsimp only
  rw [← pair_mul]
  change (M * M.adjugate) t s = _
  rw [mul_adjugate,Matrix.smul_apply,Matrix.one_apply,show M.det = _ from swap_det Z i r]
  split <;> simp

lemma smooth_cr (i : ι) (r : Fin q) (s : ι) :
    ContDiff ℝ ∞ (fun Z : ι → R q => cr Z i r s) := by
  let W := fun Z : ι → R q => swap Z i r
  have hw : ContDiff ℝ ∞ W := by
    apply contDiff_pi.mpr
    intro j
    by_cases h : j = i
    · simp only [W,swap,h,ite_true]
      exact contDiff_const
    · simp only [W,swap,h,ite_false]
      exact contDiff_apply _ _ _
  exact ((columns ι q).contDiff.comp hw).clm_apply
    (contDiff_pi.mpr fun l => smooth_adj (smooth_pair contDiff_id hw) l s)

end Gromov.Curved.Minor
end
