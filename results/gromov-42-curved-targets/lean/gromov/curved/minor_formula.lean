module

public import gromov.curved.minor_read

@[expose] public section

/-! A smooth linear rule using the fourth map jet and only the value and first derivatives of the tensor. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Minor

variable {n q : ℕ}

open Gromov.Jets Gromov.Jets.RealChart Gromov.Universal

open Gromov.Curved.FreeMap

variable {m : R q → Mat q} {O : Set (R n)} {X w : R n → R q} {x : R n}
    {Z : R n → Frame n q} {c : R n → Coords (Aux n q)} {g : R n → Mat n}

variable {K : Correction q} {z : Tower n 4 (R q)} {u : Tower n 3 (R q)}

abbrev In (n : ℕ) := Tower n 4 (Mat n)
abbrev Response (n q : ℕ) := In n →L[ℝ] R q

def termRule (K : Correction q) (z : Tower n 4 (R q)) (p : Aux n q) : Response n q :=
  let Z := base K (down n q z)
  let A := (ContinuousLinearMap.proj p : Coords (Aux n q) →L[ℝ] ℝ)
  let C := (coeff K (down n q z)).comp (value n 4 (Mat n))
  ((2:ℝ) • (A.comp C)).smulRight (cr Z p.1 p.2.1 (.inl p.2.2)) +
    ∑ s : SymSlot n, (A.comp (first K z (symAxis p.2.2 (.inr s)))).smulRight
      (cr Z p.1 p.2.1 (.inr s))

def rawRule (K : Correction q) (z : Tower n 4 (R q)) : Response n q :=
  (primary K (down n q z)).comp (value n 4 (Mat n)) - ∑ p, termRule K z p

def formula (m : R q → Mat q) (z : Tower n 4 (R q)) : Response n q :=
  (sharp m (value n 4 (R q) z)).comp (rawRule (kappa m) z)

lemma right_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {A : E → F →L[ℝ] ℝ} {a : E → G} {y : E}
    (hA : ContDiffAt ℝ ∞ A y) (ha : ContDiffAt ℝ ∞ a y) :
    ContDiffAt ℝ ∞ (fun w => (A w).smulRight (a w)) y := by
  let L : (F →L[ℝ] ℝ) →L[ℝ] G →L[ℝ] (F →L[ℝ] G) :=
    ContinuousLinearMap.smulRightL ℝ ℝ ℝ (F) (G)
  have hl : ContDiff ℝ ∞ (fun u => L u) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := F →L[ℝ] ℝ) (F := G →L[ℝ] (F →L[ℝ] G)) L
  exact (hl.contDiffAt.comp (f := A) y hA).clm_apply ha

lemma term_smooth (hK : Regular K) (hz : down n q z ∈ good K) (p : Aux n q) :
    ContDiffAt ℝ ∞ (fun w => termRule K w p) z := by
  let A := (ContinuousLinearMap.proj p : Coords (Aux n q) →L[ℝ] ℝ)
  have he (t : Tag n) : ContDiffAt ℝ ∞ (fun w => cr (base K (down n q w)) p.1 p.2.1 t) z :=
    ((smooth_cr _ _ _).comp ((base_smooth hK).comp (down n q).contDiff)).contDiffAt
  have hc := (coeff_smooth hK hz).comp (f := down n q) z (down n q).contDiff.contDiffAt
  have hd := (contDiffAt_const (c := A)).clm_comp
    (hc.clm_comp (contDiffAt_const (c := value n 4 (Mat n))))
  have hb (s : SymSlot n) := (contDiffAt_const (c := A)).clm_comp
    (first_smooth hK hz (symAxis p.2.2 (.inr s)))
  unfold termRule
  dsimp only
  apply ContDiffAt.add
  · exact right_smooth (hd.const_smul (2:ℝ)) (he _)
  · exact ContDiffAt.sum fun s _ => right_smooth (hb s) (he _)

lemma raw_smooth_at (hK : Regular K) (hz : down n q z ∈ good K) :
    ContDiffAt ℝ ∞ (rawRule K) z := by
  have hd := (joint_smooth_at hK hz).comp (f := down n q) z (down n q).contDiff.contDiffAt
  exact ((contDiffAt_const (c := main q (Aux n q))).clm_comp hd).clm_comp
    (contDiffAt_const (c := value n 4 (Mat n))) |>.sub
      (ContDiffAt.sum fun p _ => term_smooth hK hz p)

lemma formula_smooth (hm : Metric m) (hz : down n q z ∈ good (kappa m)) :
    ContDiffAt ℝ ∞ (formula m) z :=
  (hm.raise.comp (value n 4 (R q)).contDiff).contDiffAt.clm_comp
    (raw_smooth_at (kappa_smooth hm) hz)

lemma apply_sum {ι : Type} [Fintype ι] (A : ι → Response n q) (v : In n) :
    (∑ i, A i) v = ∑ i, A i v := map_sum (ContinuousLinearMap.apply ℝ (R q) v) _ _

lemma raw_read (hK : Regular K) (hx : ContDiffAt ℝ ∞ X x) (ht : jet 3 X x ∈ good K)
    (hg : ContDiffAt ℝ ∞ g x) :
    rawRule K (jet 4 X x) (jet 4 g x) =
      lowerField (along K X) (primaryField K X g) (coeffField K X g) x := by
  have hr {A B : Response n q} (v : In n) : (A-B) v = A v - B v := rfl
  have ha {A B : Response n q} (v : In n) : (A+B) v = A v + B v := rfl
  simp only [rawRule,hr,apply_sum,termRule,ha,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply,first_jet hK hx ht hg,value_jet]
  rfl

end Gromov.Curved.Minor
end
