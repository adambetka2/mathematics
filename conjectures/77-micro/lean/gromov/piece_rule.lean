module

public import gromov.rebase

@[expose] public section

/-! Express a single partition contribution in arbitrary coordinates.
This also checks vanishing off the support for nonholonomic tower inputs. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Jets Gromov.Universal

namespace Gromov.Targets

variable {n q k : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ρ : Partition n M} {C : Cover n M} {c d : Chart n M} {x : R n} {i : ℕ}

lemma apply_congr (z : Index n q → ℝ) {H K : Expr.Data n F} {u v : F}
    (h : ∀ t l, H t l u = K t l v) (a : Expr n q) (e : ℝ) :
    Expr.rule z H e a u = Expr.rule z K e a v := by
  induction a with
  | zero => rfl
  | entry t l => exact h t l
  | add a d ha hd => exact congrArg₂ (· + ·) ha hd
  | neg a ha => exact congrArg Neg.neg ha
  | scale f a ha => exact congrArg (MvPolynomial.aeval z f * ·) ha
  | divide a ha => exact congrArg (e * ·) ha

lemma component_congr (z : Index n q → ℝ) {H K : Expr.Data n F} {u v : F}
    (h : ∀ t l, H t l u = K t l v) (A : Plan.System n q) (b : RingX n q) (r : Fin q) :
    Expr.component A b r z H u = Expr.component A b r z K v := by
  let L := ContinuousLinearMap.apply ℝ ℝ u
  let P := ContinuousLinearMap.apply ℝ ℝ v
  change L (Expr.component A b r z H) = P (Expr.component A b r z K)
  rw [Expr.component,Expr.component,map_sum,map_sum]
  exact Finset.sum_congr rfl fun _ _ => apply_congr z h _ _

def partRule (ρ : Partition n M) (i : ℕ) (c d : Chart n M)
    (A : Plan.System n q) (b : RingX n q) (k : ℕ) : Rule n q k k :=
  fun w => ContinuousLinearMap.pi fun r =>
    Expr.component A b r (atMap c d k w) (atTensor ρ i c d k w.1)

lemma partRule_zero (hx : x ∈ overlap c d) (hi : i ∉ ρ.fintsupport (c.val.symm x))
    (A : Plan.System n q) (b : RingX n q) (z : Tower n k (R q)) :
    partRule ρ i c d A b k (x,z) = 0 := by
  apply ContinuousLinearMap.ext
  intro u
  funext r
  let H := atTensor ρ i c d k x
  have he : ∀ t l, H t l u = H t l 0 := by
    intro t l
    simp [H,atTensor_off ρ i hx hi]
  exact (component_congr (atMap c d k (x,z)) he A b r).trans (map_zero _)

variable [IsManifold 𝓘(ℝ,R n) ∞ M]

theorem partRule_eq (hρ : Inside ρ C) (A : Plan.System n q) (b : RingX n q)
    {X : M → R q} {h : Tensors n M} (hX : SmoothMap n X) (hh : SmoothTensor h)
    (hx : x ∈ c.val.target) (hi : i ∈ ρ.fintsupport (c.val.symm x)) :
    partRule ρ i c (C.chart i) A b (Expr.budget A b)
      (x,jet (Expr.budget A b) (localMap X c) x) (jet (Expr.budget A b) (h c) x) =
        piece C ρ A b X h i (c.val.symm x) := by
  let k := Expr.budget A b
  let d := C.chart i
  have ho : x ∈ overlap c d := hρ.overlap hx hi
  funext r
  unfold piece
  rw [ite_eq_left (hρ.source hi)]
  change Expr.component A b r (atMap c d k (x,jet k (localMap X c) x))
      (atTensor ρ i c d k x) (jet k (h c) x) = _
  rw [atMap_jet ho hX]
  exact component_congr _ (atTensor_jet ρ i ho hh k) A b r

variable {w : Inputs n q k}

lemma atMap_smooth (hx : w.1 ∈ overlap c d) (t : Index n q) :
    ContDiffAt ℝ ∞ (fun z : Inputs n q k => atMap c d k z t) w := by
  have hg := (change_smooth hx).comp (f := Prod.fst) w contDiffAt_fst
  have ha := read_smooth (change_smooth (switched hx))
    (contDiffAt_const (c := (ContinuousLinearMap.proj t.1 : R q →L[ℝ] ℝ)))
    k (word_exists t.2).choose
  exact (ha.comp (f := changeCoord c d ∘ Prod.fst) w hg).clm_apply contDiffAt_snd

lemma atTensor_smooth (ρ : Partition n M) (i : ℕ) (hx : w.1 ∈ overlap c d)
    (t : SymSlot n) (l : List (Fin n)) :
    ContDiffAt ℝ ∞ (fun z : Inputs n q k => atTensor ρ i c d k z.1 t l) w := by
  have hg := (change_smooth hx).comp (f := Prod.fst) w contDiffAt_fst
  exact (read_smooth (change_smooth (switched hx)) (factor_smooth ρ i t (switched hx))
    k l).comp (f := changeCoord c d ∘ Prod.fst) w hg

lemma partRule_smooth (ρ : Partition n M) (i : ℕ) (A : Plan.System n q) (b : RingX n q)
    (hx : w.1 ∈ overlap c d) (hb : MvPolynomial.aeval (atMap c d k w) b ≠ 0) :
    ContDiffAt ℝ ∞ (partRule ρ i c d A b k) w := by
  let L : (Fin q → Tower n k (Mat n) →L[ℝ] ℝ) ≃L[ℝ] (Tower n k (Mat n) →L[ℝ] R q) :=
    ContinuousLinearMap.piEquivL ℝ (Tower n k (Mat n)) (fun _ : Fin q => ℝ)
  let a : Inputs n q k → Fin q → (Tower n k (Mat n) →L[ℝ] ℝ) :=
    fun z r => Expr.component A b r (atMap c d k z) (atTensor ρ i c d k z.1)
  have hc : ContDiffAt ℝ ∞ a w :=
    contDiffAt_pi.mpr fun r => Expr.component_smooth (z := atMap c d k)
      (H := fun z => atTensor ρ i c d k z.1) (atMap_smooth hx) (atTensor_smooth ρ i hx) A b hb r
  have hL : ContDiff ℝ ∞ (fun z : Fin q → Tower n k (Mat n) →L[ℝ] ℝ => L z) :=
    ContinuousLinearEquiv.contDiff (𝕜 := ℝ) (E := Fin q → Tower n k (Mat n) →L[ℝ] ℝ)
      (F := Tower n k (Mat n) →L[ℝ] R q) L
  exact hL.contDiffAt.comp (f := a) w hc

end Gromov.Targets
end
