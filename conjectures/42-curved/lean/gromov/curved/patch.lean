module

public import gromov.curved.transpose
public import gromov.immersion
public import gromov.curved.variation

@[expose] public section

/-! A finite-jet right inverse on the nonvanishing locus of a true multiplier. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Poly
open Gromov.Universal Gromov.Jets Gromov.Curved.Adjoint MvPolynomial

variable {n q k : ℕ}

open Gromov.Targets Gromov.Jets.RealChart

variable {O : Set (R n)} {A : Plan.System n q} {b : RingX n q}
    {J : Perturbation n q}

lemma interpreted {p : O} (hO : IsOpen O) (Z : Fields p q)
    (ha : Inverse J A b) (c : Fn p) (hc : (Expr.fieldModel hO Z).ev b * c = 1)
    (h : Input p) (x : O) (i j : Fin n) :
    let V := Plan.solve (Expr.fieldModel hO Z) A c h
    linearMetric p (underlying Z) (underlying V) x i j -
      (∑ r, raw Z x (J r i j + J r j i) * (V r).val x) = (h (Sym2.mk i j)).val x := by
  let s := Sym2.mk i j
  let P := Expr.fieldModel hO Z
  let V := Plan.solve P A c h
  have e := congrArg (fun z : Fn p => z.val x) (right_inverse P ha c hc h s)
  change (P.metric s V).val x - (smoothRing p).val (∑ r, P.ev (sym J r s) * V r) x =
    (h s).val x at e
  have em : (P.metric s V).val x =
      linearMetric p (underlying Z) (underlying V) x s.out.1 s.out.2 :=
    as_metric hO (underlying Z) (fun r => (Z r).property) V s x
  rw [em,map_sum,Finset.sum_apply] at e
  change _ - (∑ r, (P.ev (sym J r s)).val x * (V r).val x) = _ at e
  have ee (r) : (P.ev (sym J r s)).val x * (V r).val x =
      raw Z x (J r i j + J r j i) * (V r).val x := by
    have hs : sym J r s = J r i j + J r j i := by
      unfold sym
      rcases Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out s) with ⟨a,d⟩ | ⟨a,d⟩
      · rw [a,d]
      · rw [a,d,add_comm]
    rw [hs]
    exact congrArg (· * (V r).val x) (Expr.field_eval hO Z _ x)
  simp_rw [ee] at e
  rcases Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out s) with ⟨a,d⟩ | ⟨a,d⟩
  · rw [a,d] at e
    exact e
  · rw [a,d] at e
    refine Eq.trans (congrArg (· - _) ?_) e
    exact Finset.sum_congr rfl fun _ _ => add_comm _ _

/-- The same rule works for every map on every open set satisfying Fits. -/
theorem patch (ha : Inverse J A b) (hO : IsOpen O)
    {X : R n → R q} {h : R n → Mat n} (hX : OnPatch O X)
    (hf : Fits O X b (Expr.budget A b)) (hh : OnPatch O h) (hs : SymmetricOn O h)
    (p : O) (i j : Fin n) :
    let Y := displacement A b (Expr.budget A b) X h
    variation X Y p.val i j -
      (∑ r, raw (fields hO p hX) p (J r i j + J r j i) * Y p.val r) = h p.val i j := by
  let k := Expr.budget A b
  let Z := fields hO p hX
  let Y := displacement A b k X h
  have hb := (fits_iff hO p hX b (k := k) (le_max_left _ _)).mp hf
  obtain ⟨c,hc⟩ := RealChart.reciprocal hO (underlying Z) (fun r => (Z r).property) b hb
  let V := Plan.solve (Expr.fieldModel hO Z) A c (inputs hO p hh)
  have hy : (fun r y => Y (y : O).val r) = underlying V := by
    funext r y
    exact Expr.apply_component hO (gather_reads hO p y hX k) (tensor_reads hO p y hh k)
      A b le_rfl c hc r
  have he (r) : Y p.val r = (V r).val p := congrFun (congrFun hy r) p
  have hY := displacement_smooth A b k hX hf hh
  change variation X Y p.val i j - (∑ r, raw Z p (J r i j + J r j i) * Y p.val r) = _
  rw [Targets.variation_eq hO p p hX hY,hy]
  simp_rw [he]
  refine (interpreted hO Z ha c hc (inputs hO p hh) p i j).trans ?_
  change h p.val (Sym2.mk i j).out.1 (Sym2.mk i j).out.2 = _
  rcases Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out (Sym2.mk i j)) with ⟨a,d⟩ | ⟨a,d⟩
  · rw [a,d]
  · rw [a,d,hs p.val p.property j i]

end Gromov.Curved.Poly
end
