module

public import gromov.local_decomp.conf_algebra
public import gromov.local_decomp.statement
public import gromov.micro

@[expose] public section

/-!
Symbolic compilation of `ConfPlan.System`, chartwise and global smooth conformal
differential right inverses (`ConformalInfinitesimal`), Gram-determinant immersion
characterization (`detPhi`), relative Whitney genericity (`RelativeGeneric`, `n ≥ 2`),
and full Whitney genericity (`GoodSet`, `n ≥ 3`) at the sharp threshold `q = s_n`.
-/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set MvPolynomial
open Gromov Gromov.Jets Gromov.Jets.RealChart Gromov.Universal Gromov.Targets Gromov.Nash
open Gromov.LocalDecomp Gromov.LocalDecomp.Conf Gromov.LocalDecomp.ConfSeed Gromov.LocalDecomp.ConfAlg

namespace Gromov.LocalDecomp.ConfRule

-- ============================================================================
-- Section 1: Symbolic Compilation of `ConfPlan.System`
-- ============================================================================

section Compile

variable {n q : ℕ}

/-- Compile a `ConfPlan` into an `Expr n q` for output channel `out : Option (Fin q)`
(`some r` = `r`-th displacement component `V_r`, `none` = conformal weight `σ`). -/
def confExpand (b : RingX n q) (out : Option (Fin q)) : ConfPlan n q → Expr n q → Expr n q
  | .zero, _ => .zero
  | .add v w, a => .add (confExpand b out v a) (confExpand b out w a)
  | .scale f v, a => confExpand b out v (.scale f a)
  | .word s l, a => if out = some s then .neg (Expr.transfer b a l) else .zero
  | .trace l, a => if out = none then .neg (Expr.transfer b a l) else .zero

def confCompile (A : ConfPlan.System n q) (b : RingX n q)
    (out : Option (Fin q)) (t : SymSlot n) : Expr n q :=
  confExpand b out (A t) (.divide (.entry t []))

def confBudget (A : ConfPlan.System n q) (b : RingX n q) : ℕ :=
  max (Expr.weight b)
    (Finset.univ.sup fun out : Option (Fin q) =>
      Finset.univ.sup fun t : SymSlot n => Expr.depth (confCompile A b out t))

lemma confDepth_le (A : ConfPlan.System n q) (b : RingX n q)
    (out : Option (Fin q)) (t : SymSlot n) :
    Expr.depth (confCompile A b out t) ≤ confBudget A b := by
  refine le_trans ?_ (le_max_right _ _)
  exact (Finset.le_sup (f := fun s => Expr.depth (confCompile A b out s)) (Finset.mem_univ t)).trans
    (Finset.le_sup (f := fun o => Finset.univ.sup fun s => Expr.depth (confCompile A b o s))
      (Finset.mem_univ out))

/-- Extract channel `out : Option (Fin q)` from `(V, σ) : (Fin q → S) × S`. -/
def pickOut {S : Type*} (p : (Fin q → S) × S) : Option (Fin q) → S
  | some r => p.1 r
  | none => p.2

@[simp] lemma pickOut_zero {S : Type*} [Zero S] (out : Option (Fin q)) :
    pickOut (0 : (Fin q → S) × S) out = 0 := by
  cases out <;> rfl

@[simp] lemma pickOut_add {S : Type*} [Add S] (p₁ p₂ : (Fin q → S) × S) (out : Option (Fin q)) :
    pickOut (p₁ + p₂) out = pickOut p₁ out + pickOut p₂ out := by
  cases out <;> rfl

lemma pickOut_sum {S ι : Type*} [AddCommMonoid S] (s : Finset ι)
    (f : ι → (Fin q → S) × S) (out : Option (Fin q)) :
    pickOut (∑ i ∈ s, f i) out = ∑ i ∈ s, pickOut (f i) out := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, pickOut_add, ih]

theorem eval_confExpand {S : Type} [CommRing S] [Algebra ℝ S]
    (P : Realization n q S) (b : RingX n q) (c : S) (hc : P.ev b * c = 1)
    (h : SymSlot n → S) (out : Option (Fin q)) (v : ConfPlan n q) (a : Expr n q) :
    Expr.eval P c h (confExpand b out v a) =
      pickOut (ConfPlan.run P v (Expr.eval P c h a)) out := by
  induction v generalizing a with
  | zero => cases out <;> rfl
  | add v w hv hw =>
    simp only [confExpand, Expr.eval, ConfPlan.run, pickOut_add, hv, hw]
  | scale f v hv =>
    exact hv (.scale f a)
  | word s l =>
    cases out with
    | none => simp [confExpand, Expr.eval, ConfPlan.run, pickOut]
    | some r =>
      by_cases hr : r = s
      · subst hr
        simp [confExpand, Expr.eval, ConfPlan.run, pickOut, Expr.eval_transfer P b c hc]
      · simp [confExpand, Expr.eval, ConfPlan.run, pickOut, hr]
  | trace l =>
    cases out with
    | none =>
      simp [confExpand, Expr.eval, ConfPlan.run, pickOut, Expr.eval_transfer P b c hc]
    | some r =>
      simp [confExpand, Expr.eval, ConfPlan.run, pickOut]

theorem eval_confCompile {S : Type} [CommRing S] [Algebra ℝ S]
    (P : Realization n q S) (b : RingX n q) (c : S) (hc : P.ev b * c = 1)
    (h : SymSlot n → S) (A : ConfPlan.System n q) (out : Option (Fin q)) :
    (∑ t : SymSlot n, Expr.eval P c h (confCompile A b out t)) =
      pickOut (ConfPlan.solve P A c h) out := by
  simp only [confCompile, eval_confExpand P b c hc, Expr.eval, Expr.readInput,
    ConfPlan.solve, pickOut_sum]

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

def confComponent (A : ConfPlan.System n q) (b : RingX n q) (out : Option (Fin q))
    (z : Index n q → ℝ) (H : Expr.Data n F) : F →L[ℝ] ℝ :=
  ∑ t, Expr.rule z H (aeval z b)⁻¹ (confCompile A b out t)

theorem confComponent_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z : E → Index n q → ℝ} {H : E → Expr.Data n F} {x : E}
    (hz : ∀ t, ContDiffAt ℝ ∞ (fun w => z w t) x)
    (hh : ∀ t l, ContDiffAt ℝ ∞ (fun w => H w t l) x)
    (A : ConfPlan.System n q) (b : RingX n q) (hb : aeval (z x) b ≠ 0)
    (out : Option (Fin q)) :
    ContDiffAt ℝ ∞ (fun w => confComponent A b out (z w) (H w)) x := by
  unfold confComponent
  exact ContDiffAt.sum fun t _ =>
    Expr.rule_smooth hz hh ((Expr.polynomial_smooth hz b).inv hb) _

lemma confComponent_congr (z : Index n q → ℝ) {H K : Expr.Data n F} {u v : F}
    (h : ∀ t l, H t l u = K t l v) (A : ConfPlan.System n q) (b : RingX n q)
    (out : Option (Fin q)) :
    confComponent A b out z H u = confComponent A b out z K v := by
  let L := ContinuousLinearMap.apply ℝ ℝ u
  let P := ContinuousLinearMap.apply ℝ ℝ v
  change L (confComponent A b out z H) = P (confComponent A b out z K)
  rw [confComponent, confComponent, map_sum, map_sum]
  exact Finset.sum_congr rfl fun _ _ => apply_congr z h _ _

lemma apply_confComponent {O : Set (Space n)} {p : O} {k : ℕ}
    (hO : IsOpen O) {Z : Fields p q} {x : O} {z : Index n q → ℝ}
    {h : Input p} {H : Expr.Data n F} {v : F}
    (hz : Expr.Reads k Z x z) (hh : Expr.ReadsData k h x H v)
    (A : ConfPlan.System n q) (b : RingX n q) (hk : confBudget A b ≤ k)
    (c : Fn p) (hc : (Expr.fieldModel hO Z).ev b * c = 1) (out : Option (Fin q)) :
    confComponent A b out z H v =
      (pickOut (ConfPlan.solve (Expr.fieldModel hO Z) A c h) out).val x := by
  have he : aeval z b = ((Expr.fieldModel hO Z).ev b).val x :=
    (Expr.read_weight hz ((le_max_left _ _).trans hk)).trans (Expr.field_eval hO Z b x).symm
  have hc' : (aeval z b)⁻¹ = c.val x := by
    rw [he]
    exact inv_eq_of_mul_eq_one_right (congrArg (fun w : Fn p => w.val x) hc)
  let e := fun t => Expr.eval (Expr.fieldModel hO Z) c h (confCompile A b out t)
  rw [← eval_confCompile (Expr.fieldModel hO Z) b c hc, confComponent, hc']
  change ContinuousLinearMap.apply ℝ ℝ v (∑ t, Expr.rule z H (c.val x) (confCompile A b out t)) = _
  rw [map_sum]
  change _ = (smoothRing p).val (∑ t, e t) x
  rw [map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun t _ =>
    Expr.apply_rule hO hz hh c _ ((confDepth_le A b out t).trans hk)

/-- Interpret `ConfPlan.right_inverse` on actual smooth functions on `O`. -/
lemma conf_interpreted {O : Set (Space n)} {p : O} (hO : IsOpen O)
    (X : Fin q → O → ℝ) (hX : ∀ r, Smooth p (X r))
    (A : ConfPlan.System n q) (b : RingX n q) (hA : ConfPlan.Inverts A b)
    (c : Fn p) (hc : (model hO X hX).ev b * c = 1) (h : Input p) :
    let sol := ConfPlan.solve (model hO X hX) A c h
    ∀ x i j, conformalLinearChart p X (fun r => (sol.1 r).val) sol.2.val x i j =
      (h (Sym2.mk i j)).val x := by
  intro sol x i j
  let P := model hO X hX
  have hinv := ConfPlan.right_inverse P A b hA c hc h (Sym2.mk i j)
  have hval := congrArg (fun f : Fn p => f.val x) hinv
  change (P.metric (Sym2.mk i j) sol.1 -
      2 * sol.2 * ∑ r : Fin q, P.ev (U r (Sym2.mk i j).out.1) *
        P.ev (U r (Sym2.mk i j).out.2)).val x = (h (Sym2.mk i j)).val x at hval
  have hU (r : Fin q) (l : Fin n) : (P.ev (U r l)).val x = partialD p l (X r) x := by
    have h1 := model_eval hO X hX (U r l) x
    change (P.ev (U r l)).val x = evaluate p X x (U r l) at h1
    rw [h1]
    change MvPolynomial.aeval (fun t : Index n q => lift p (X t.1) x t.2) (MvPolynomial.X (r, unitMI l)) = _
    rw [MvPolynomial.aeval_X]
    exact lift_first hO (hX r) l x
  have hPmetric : (P.metric (Sym2.mk i j) sol.1).val x =
      linearMetric p X (fun r => (sol.1 r).val) x (Sym2.mk i j).out.1 (Sym2.mk i j).out.2 := by
    change (smoothRing p).val (∑ r : Fin q,
      (P.ev (U r (Sym2.mk i j).out.1) * P.D (Sym2.mk i j).out.2 (sol.1 r) +
       P.ev (U r (Sym2.mk i j).out.2) * P.D (Sym2.mk i j).out.1 (sol.1 r))) x = _
    rw [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    change (P.ev (U r (Sym2.mk i j).out.1)).val x * partialD p (Sym2.mk i j).out.2 (sol.1 r).val x +
      (P.ev (U r (Sym2.mk i j).out.2)).val x * partialD p (Sym2.mk i j).out.1 (sol.1 r).val x = _
    rw [hU, hU]
  have hG : (2 * sol.2 * ∑ r : Fin q, P.ev (U r (Sym2.mk i j).out.1) *
        P.ev (U r (Sym2.mk i j).out.2)).val x =
      2 * sol.2.val x * ∑ r : Fin q,
        partialD p (Sym2.mk i j).out.1 (X r) x * partialD p (Sym2.mk i j).out.2 (X r) x := by
    let S : Fn p := ∑ r : Fin q, P.ev (U r (Sym2.mk i j).out.1) * P.ev (U r (Sym2.mk i j).out.2)
    have hsum : S.val x = ∑ r : Fin q,
        partialD p (Sym2.mk i j).out.1 (X r) x * partialD p (Sym2.mk i j).out.2 (X r) x := by
      change (smoothRing p).val S x = _
      dsimp only [S]
      rw [map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun r _ => ?_
      change (P.ev (U r (Sym2.mk i j).out.1)).val x * (P.ev (U r (Sym2.mk i j).out.2)).val x = _
      rw [hU, hU]
    change (2 : ℝ) * sol.2.val x * S.val x = _
    rw [hsum]
  have hsub : (P.metric (Sym2.mk i j) sol.1 -
      2 * sol.2 * ∑ r : Fin q, P.ev (U r (Sym2.mk i j).out.1) *
        P.ev (U r (Sym2.mk i j).out.2)).val x =
      conformalLinearChart p X (fun r => (sol.1 r).val) sol.2.val x
        (Sym2.mk i j).out.1 (Sym2.mk i j).out.2 := by
    change (P.metric (Sym2.mk i j) sol.1).val x -
      (2 * sol.2 * ∑ r : Fin q, P.ev (U r (Sym2.mk i j).out.1) *
        P.ev (U r (Sym2.mk i j).out.2)).val x = _
    rw [hPmetric, hG]
    rfl
  rw [hsub] at hval
  have hout := Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out (Sym2.mk i j))
  rcases hout with ⟨hi, hj⟩ | ⟨hi, hj⟩
  · rw [hi, hj] at hval; exact hval
  · rw [hi, hj] at hval
    rw [← hval]
    unfold conformalLinearChart linearMetric
    congr 1
    · exact Finset.sum_congr rfl fun _ _ => add_comm _ _
    · congr 1
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- Universal chart-level conformal solver: produces `(V, σ)` solving the conformal linearized
equation and agreeing with `confComponent` for EVERY faithful presentation of the jets. -/
theorem confSolve_all {O : Set (Space n)} {p : O} {k : ℕ}
    (hO : IsOpen O) (Z : Fields p q) (h : Input p)
    (A : ConfPlan.System n q) (b : RingX n q) (hA : ConfPlan.Inverts A b)
    (hk : confBudget A b ≤ k) (hb : Clear b Z) :
    ∃ (V : Fields p q) (σ : Fn p),
      (∀ x i j, conformalLinearChart p (underlying Z) (underlying V) σ.val x i j =
        (h (Sym2.mk i j)).val x) ∧
      (∀ (x : O) (z : Index n q → ℝ) (H : Expr.Data n F) (v : F),
        Expr.Reads k Z x z → Expr.ReadsData k h x H v →
        (∀ r, confComponent A b (some r) z H v = (V r).val x) ∧
        confComponent A b none z H v = σ.val x) := by
  obtain ⟨c, hc⟩ := RealChart.reciprocal hO (underlying Z) (fun r => (Z r).property) b hb
  let sol := ConfPlan.solve (Expr.fieldModel hO Z) A c h
  refine ⟨sol.1, sol.2, ?_, ?_⟩
  · exact conf_interpreted hO (underlying Z) (fun r => (Z r).property) A b hA c hc h
  · intro x z H v hz hh
    exact ⟨fun r => apply_confComponent hO hz hh A b hk c hc (some r),
      apply_confComponent hO hz hh A b hk c hc none⟩

end Compile

-- ============================================================================
-- Section 2: Chartwise & Global Smooth Conformal Right Inverse
-- ============================================================================

section ChartAndGlobal

variable {n q k : ℕ}

def confRecipe (A : ConfPlan.System n q) (b : RingX n q) (k : ℕ) : ConfRule n q k k :=
  fun z =>
    ContinuousLinearMap.prod
      (ContinuousLinearMap.pi fun r => confComponent A b (some r) (gather k z.2) (tensorData k))
      (confComponent A b none (gather k z.2) (tensorData k))

theorem confRecipe_smooth (A : ConfPlan.System n q) (b : RingX n q) (k : ℕ) :
    ContDiffOn ℝ ∞ (confRecipe A b k) (domain b k) := by
  intro z hz
  let L : (Fin q → Tower n k (Mat n) →L[ℝ] ℝ) ≃L[ℝ] (Tower n k (Mat n) →L[ℝ] R q) :=
    ContinuousLinearMap.piEquivL ℝ (Tower n k (Mat n)) (fun _ : Fin q => ℝ)
  let cV : Inputs n q k → Fin q → (Tower n k (Mat n) →L[ℝ] ℝ) :=
    fun w r => confComponent A b (some r) (gather k w.2) (tensorData k)
  have hcV : ContDiffAt ℝ ∞ cV z := by
    refine contDiffAt_pi.mpr fun r => ?_
    exact confComponent_smooth (z := fun w : Inputs n q k => gather k w.2)
      (H := fun _ => tensorData k)
      (fun t => (gather_smooth k t).contDiffAt.comp (f := Prod.snd) z contDiffAt_snd)
      (fun _ _ => contDiffAt_const) A b hz (some r)
  have hL : ContDiff ℝ ∞ (fun w : Fin q → Tower n k (Mat n) →L[ℝ] ℝ => L w) :=
    ContinuousLinearEquiv.contDiff (𝕜 := ℝ) (E := Fin q → Tower n k (Mat n) →L[ℝ] ℝ)
      (F := Tower n k (Mat n) →L[ℝ] R q) L
  have hV : ContDiffAt ℝ ∞ (fun w => L (cV w)) z := hL.contDiffAt.comp (f := cV) z hcV
  have hS : ContDiffAt ℝ ∞
      (fun w : Inputs n q k => confComponent A b none (gather k w.2) (tensorData k)) z :=
    confComponent_smooth (z := fun w : Inputs n q k => gather k w.2)
      (H := fun _ => tensorData k)
      (fun t => (gather_smooth k t).contDiffAt.comp (f := Prod.snd) z contDiffAt_snd)
      (fun _ _ => contDiffAt_const) A b hz none
  have hprod : confRecipe A b k = fun w =>
      (ContinuousLinearMap.inl ℝ (R q) ℝ).comp (L (cV w)) +
      (ContinuousLinearMap.inr ℝ (R q) ℝ).comp
        (confComponent A b none (gather k w.2) (tensorData k)) := by
    funext w; ext u <;> simp [confRecipe, L, cV]
  rw [hprod]
  exact ((contDiffAt_const.clm_comp hV).add (contDiffAt_const.clm_comp hS)).contDiffWithinAt

def confDisp (A : ConfPlan.System n q) (b : RingX n q) (k : ℕ)
    (X : R n → R q) (h : R n → Mat n) (x : R n) : R q :=
  (confRecipe A b k (x, jet k X x) (jet k h x)).1

def confSigma (A : ConfPlan.System n q) (b : RingX n q) (k : ℕ)
    (X : R n → R q) (h : R n → Mat n) (x : R n) : ℝ :=
  (confRecipe A b k (x, jet k X x) (jet k h x)).2

theorem confDisp_smooth {O : Set (R n)} (A : ConfPlan.System n q) (b : RingX n q) (k : ℕ)
    {X : R n → R q} {h : R n → Mat n} (hX : OnPatch O X)
    (hf : Fits O X b k) (hh : OnPatch O h) :
    OnPatch O (confDisp A b k X h) := by
  intro x
  have hu := (confRecipe_smooth A b k).contDiffAt
    ((domain_open b k).mem_nhds (hf x.val x.property))
  have hi : ContDiffAt ℝ ∞ (fun y => (y, jet k X y)) x.val :=
    contDiffAt_id.prodMk (jet_smooth (hX x) k)
  exact ((hu.comp (f := fun y => (y, jet k X y)) x.val hi).clm_apply (jet_smooth (hh x) k)).fst

theorem confSigma_smooth {O : Set (R n)} (A : ConfPlan.System n q) (b : RingX n q) (k : ℕ)
    {X : R n → R q} {h : R n → Mat n} (hX : OnPatch O X)
    (hf : Fits O X b k) (hh : OnPatch O h) :
    OnPatch O (confSigma A b k X h) := by
  intro x
  have hu := (confRecipe_smooth A b k).contDiffAt
    ((domain_open b k).mem_nhds (hf x.val x.property))
  have hi : ContDiffAt ℝ ∞ (fun y => (y, jet k X y)) x.val :=
    contDiffAt_id.prodMk (jet_smooth (hX x) k)
  exact ((hu.comp (f := fun y => (y, jet k X y)) x.val hi).clm_apply (jet_smooth (hh x) k)).snd

theorem confRecipe_inverse {O : Set (R n)} {A : ConfPlan.System n q} {b : RingX n q}
    (hA : ConfPlan.Inverts A b) (hk : confBudget A b ≤ k) (hO : IsOpen O)
    {X : R n → R q} {h : R n → Mat n} (hX : OnPatch O X)
    (hf : Fits O X b k) (hh : OnPatch O h) (hs : SymmetricOn O h)
    (x : R n) (hx : x ∈ O) (i j : Fin n) :
    variation X (confDisp A b k X h) x i j -
      2 * confSigma A b k X h x * phi X x i j = h x i j := by
  let p : O := ⟨x, hx⟩
  let Y := confDisp A b k X h
  let σ := confSigma A b k X h
  have hc := (fits_iff hO p hX b ((le_max_left _ _).trans hk)).mp hf
  obtain ⟨V, σ₀, hV, he⟩ := confSolve_all (F := Tower n k (Mat n)) hO
    (fields hO p hX) (inputs hO p hh) A b hA hk hc
  have hy : (fun r (y : O) => Y y.val r) = underlying V := by
    funext r y
    exact (he y _ _ _ (gather_reads hO p y hX k) (tensor_reads hO p y hh k)).1 r
  have hσ : (fun (y : O) => σ y.val) = σ₀.val := by
    funext y
    exact (he y _ _ _ (gather_reads hO p y hX k) (tensor_reads hO p y hh k)).2
  have hY := confDisp_smooth A b k hX hf hh
  change variation X Y p.val i j - 2 * σ p.val * phi X p.val i j = _
  have hphi : phi X p.val i j =
      ∑ r : Fin q, partialD p i (fun y => X y.val r) p *
        partialD p j (fun y => X y.val r) p := by
    simp only [phi, pair, partial_eq hO p p hX]
    rfl
  rw [variation_eq hO p p hX hY, hphi, hy, show σ p.val = σ₀.val p from congrFun hσ p]
  change conformalLinearChart p (underlying (fields hO p hX)) (underlying V) σ₀.val p i j = _
  refine (hV p i j).trans ?_
  change h x (Sym2.mk i j).out.1 (Sym2.mk i j).out.2 = _
  rcases Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out (Sym2.mk i j)) with ⟨a, d⟩ | ⟨a, d⟩
  · rw [a, d]
  · rw [a, d, hs x hx j i]

-- Manifold pieces, gluing, and global conformal rule

variable {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]

open Classical in
def confPieceV (C : Cover n M) (ρ : Partition n M) (A : ConfPlan.System n q)
    (b : RingX n q) (k : ℕ) (X : M → R q) (h : Tensors n M) (i : ℕ) (p : M) : R q :=
  let d := C.chart i
  if p ∈ d.val.source then
    confDisp A b k (localMap X d) (Targets.weighted ρ i h d) (d.val p)
  else 0

open Classical in
def confPieceSigma (C : Cover n M) (ρ : Partition n M) (A : ConfPlan.System n q)
    (b : RingX n q) (k : ℕ) (X : M → R q) (h : Tensors n M) (i : ℕ) (p : M) : ℝ :=
  let d := C.chart i
  if p ∈ d.val.source then
    confSigma A b k (localMap X d) (Targets.weighted ρ i h d) (d.val p)
  else 0

lemma confPieceV_on (C : Cover n M) (ρ : Partition n M) (A : ConfPlan.System n q)
    (b : RingX n q) (k : ℕ) (X : M → R q) (h : Tensors n M) (i : ℕ) {x : R n}
    (hx : x ∈ (C.chart i).val.target) :
    localMap (confPieceV C ρ A b k X h i) (C.chart i) =ᶠ[𝓝 x]
      confDisp A b k (localMap X (C.chart i)) (Targets.weighted ρ i h (C.chart i)) := by
  filter_upwards [(C.chart i).val.open_target.eventually_mem hx] with y hy
  simp [localMap, confPieceV, (C.chart i).val.map_target hy, (C.chart i).val.right_inv hy]

lemma confPieceSigma_on (C : Cover n M) (ρ : Partition n M) (A : ConfPlan.System n q)
    (b : RingX n q) (k : ℕ) (X : M → R q) (h : Tensors n M) (i : ℕ) {x : R n}
    (hx : x ∈ (C.chart i).val.target) :
    localScalar (confPieceSigma C ρ A b k X h i) (C.chart i) =ᶠ[𝓝 x]
      confSigma A b k (localMap X (C.chart i)) (Targets.weighted ρ i h (C.chart i)) := by
  filter_upwards [(C.chart i).val.open_target.eventually_mem hx] with y hy
  simp [localScalar, confPieceSigma, (C.chart i).val.map_target hy, (C.chart i).val.right_inv hy]

lemma confPieceV_zero {C : Cover n M} {ρ : Partition n M} {A : ConfPlan.System n q}
    {b : RingX n q} {X : M → R q} {h : Tensors n M} {i : ℕ} {p : M}
    (hρ : i ∉ ρ.fintsupport p) :
    confPieceV C ρ A b k X h i p = 0 := by
  unfold confPieceV
  dsimp only
  split
  · rename_i hp
    rw [confDisp, weighted_zero hρ h _ hp, map_zero]; rfl
  · rfl

lemma confPieceSigma_zero {C : Cover n M} {ρ : Partition n M} {A : ConfPlan.System n q}
    {b : RingX n q} {X : M → R q} {h : Tensors n M} {i : ℕ} {p : M}
    (hρ : i ∉ ρ.fintsupport p) :
    confPieceSigma C ρ A b k X h i p = 0 := by
  unfold confPieceSigma
  dsimp only
  split
  · rename_i hp
    rw [confSigma, weighted_zero hρ h _ hp, map_zero]; rfl
  · rfl

lemma confPieceV_off {C : Cover n M} {ρ : Partition n M} {A : ConfPlan.System n q}
    {b : RingX n q} {X : M → R q} {h : Tensors n M} {i : ℕ} {p : M}
    (hρ : i ∉ ρ.fintsupport p) :
    confPieceV C ρ A b k X h i =ᶠ[𝓝 p] 0 := by
  filter_upwards [ρ.eventually_fintsupport_subset p] with y hy
  exact confPieceV_zero (fun e => hρ (hy e))

lemma confPieceSigma_off {C : Cover n M} {ρ : Partition n M} {A : ConfPlan.System n q}
    {b : RingX n q} {X : M → R q} {h : Tensors n M} {i : ℕ} {p : M}
    (hρ : i ∉ ρ.fintsupport p) :
    confPieceSigma C ρ A b k X h i =ᶠ[𝓝 p] 0 := by
  filter_upwards [ρ.eventually_fintsupport_subset p] with y hy
  exact confPieceSigma_zero (fun e => hρ (hy e))

lemma extend_local_scalar [IsManifold 𝓘(ℝ, R n) ∞ M]
    (c : Chart n M) {K : Set M} (hK : IsClosed K) (hi : K ⊆ c.val.source)
    {f : M → ℝ} (hz : ∀ x ∉ K, f x = 0)
    (hy : OnPatch c.val.target (localScalar f c)) : SmoothScalar n f := by
  intro d x
  by_cases hx : d.val.symm x.val ∈ K
  · have ho : x.val ∈ overlap d c := ⟨x.property, hi hx⟩
    have hch : (f ∘ d.val.symm) =ᶠ[𝓝 x.val] (f ∘ c.val.symm) ∘ changeCoord d c := by
      filter_upwards [(overlap_open d c).eventually_mem ho] with y hy'
      exact congrArg f (c.val.left_inv hy'.2).symm
    exact ((hy ⟨_, (switched ho).1⟩).comp (f := changeCoord d c) x.val
      (change_smooth ho)).congr_of_eventuallyEq hch
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [(d.val.symm.continuousAt x.property).preimage_mem_nhds
      (hK.isOpen_compl.mem_nhds hx)] with y h
    exact hz _ h

lemma confPieceV_smooth [T2Space M] [IsManifold 𝓘(ℝ, R n) ∞ M]
    {C : Cover n M} {ρ : Partition n M} {A : ConfPlan.System n q} {b : RingX n q}
    {X : M → R q} {h : Tensors n M}
    (hρ : Inside ρ C) (hX : X ∈ C.admissible b k) (hh : SmoothTensor h) (i : ℕ) :
    SmoothMap n (confPieceV C ρ A b k X h i) := by
  let d := C.chart i
  apply extend_local d (C.compact i).isClosed (C.small_inside i)
  · intro p hp
    exact confPieceV_zero (fun h => hp (interior_subset (hρ.mem h)))
  intro x
  by_cases hi : i ∈ ρ.fintsupport (d.val.symm x.val)
  · have hc : x.val ∈ C.core i := ⟨_, hρ.mem hi, d.val.right_inv x.property⟩
    exact (confDisp_smooth A b k (core_map C i hX.1) (Cover.core_fits hX i)
      (core_weighted C ρ i hh) ⟨_, hc⟩).congr_of_eventuallyEq
      (confPieceV_on C ρ A b k X h i x.property)
  · exact (contDiffAt_const (c := (0 : R q))).congr_of_eventuallyEq
      ((confPieceV_off hi).comp_tendsto (d.val.symm.continuousAt x.property))

lemma confPieceSigma_smooth [T2Space M] [IsManifold 𝓘(ℝ, R n) ∞ M]
    {C : Cover n M} {ρ : Partition n M} {A : ConfPlan.System n q} {b : RingX n q}
    {X : M → R q} {h : Tensors n M}
    (hρ : Inside ρ C) (hX : X ∈ C.admissible b k) (hh : SmoothTensor h) (i : ℕ) :
    SmoothScalar n (confPieceSigma C ρ A b k X h i) := by
  let d := C.chart i
  apply extend_local_scalar d (C.compact i).isClosed (C.small_inside i)
  · intro p hp
    exact confPieceSigma_zero (fun h => hp (interior_subset (hρ.mem h)))
  intro x
  by_cases hi : i ∈ ρ.fintsupport (d.val.symm x.val)
  · have hc : x.val ∈ C.core i := ⟨_, hρ.mem hi, d.val.right_inv x.property⟩
    exact (confSigma_smooth A b k (core_map C i hX.1) (Cover.core_fits hX i)
      (core_weighted C ρ i hh) ⟨_, hc⟩).congr_of_eventuallyEq
      (confPieceSigma_on C ρ A b k X h i x.property)
  · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      ((confPieceSigma_off hi).comp_tendsto (d.val.symm.continuousAt x.property))

/-- Metric change-of-coordinates formula `metric X c x i j = ∑ a b, J_{ia} J_{jb} metric X d y a b`. -/
lemma metric_change [IsManifold 𝓘(ℝ, R n) ∞ M] {c d : Chart n M} {x : R n}
    (hx : x ∈ overlap c d) {X : M → R q} (hX : SmoothMap n X) (i j : Fin n) :
    metric X c x i j =
      ∑ a, ∑ b, J c d x i a * J c d x j b * metric X d (changeCoord c d x) a b := by
  have hlin := linearized_change hx hX hX i j
  have h2m (ch : Chart n M) (y : R n) (a b : Fin n) :
      linearized X X ch y a b = 2 * metric X ch y a b := by
    unfold linearized metric
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => by ring
  rw [h2m] at hlin
  simp only [h2m] at hlin
  have hrhs : (∑ a, ∑ b, J c d x i a * J c d x j b * (2 * metric X d (changeCoord c d x) a b)) =
      2 * ∑ a, ∑ b, J c d x i a * J c d x j b * metric X d (changeCoord c d x) a b := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by ring
  rw [hrhs] at hlin
  linarith

lemma confPiece_inverse [T2Space M] [IsManifold 𝓘(ℝ, R n) ∞ M]
    {C : Cover n M} {ρ : Partition n M} {A : ConfPlan.System n q} {b : RingX n q}
    {X : M → R q} {h : Tensors n M}
    (hρ : Inside ρ C) (hA : ConfPlan.Inverts A b) (hk : confBudget A b ≤ k)
    (hX : X ∈ C.admissible b k) (hh : SmoothTensor h)
    (c : Chart n M) (x : R n) (hx : x ∈ c.val.target)
    (i : ℕ) (hi : i ∈ ρ.fintsupport (c.val.symm x)) (a e : Fin n) :
    linearized X (confPieceV C ρ A b k X h i) c x a e -
      2 * confPieceSigma C ρ A b k X h i (c.val.symm x) * metric X c x a e =
        ρ i (c.val.symm x) * h c x a e := by
  have ho := hρ.overlap hx hi
  let d := C.chart i
  let y := changeCoord c d x
  have hy : y ∈ C.core i := ⟨_, hρ.mem hi, rfl⟩
  have hlocal : ∀ u v : Fin n,
      linearized X (confPieceV C ρ A b k X h i) d y u v -
        2 * confPieceSigma C ρ A b k X h i (c.val.symm x) * metric X d y u v =
          ρ i (c.val.symm x) * h d y u v := by
    intro u v
    have he := confRecipe_inverse hA hk (C.core_open i) (core_map C i hX.1)
      (Cover.core_fits hX i) (core_weighted C ρ i hh) (core_symm C ρ i hh) y hy u v
    have hg := (confPieceV_on C ρ A b k X h i (C.core_in i hy)).fderiv_eq (𝕜 := ℝ)
    have hσ := (confPieceSigma_on C ρ A b k X h i (C.core_in i hy)).eq_of_nhds
    have hsym : d.val.symm y = c.val.symm x := d.val.left_inv ho.2
    have hσ' : confPieceSigma C ρ A b k X h i (c.val.symm x) =
        confSigma A b k (localMap X d) (Targets.weighted ρ i h d) y := by
      rw [← hsym]; exact hσ
    change Targets.variation (localMap X d) (localMap (confPieceV C ρ A b k X h i) d) y u v -
        2 * confPieceSigma C ρ A b k X h i (c.val.symm x) * phi (localMap X d) y u v = _
    unfold Targets.variation
    rw [hg, hσ']
    refine he.trans ?_
    unfold Targets.weighted
    rw [hsym]
    rfl
  rw [linearized_change ho hX.1 (confPieceV_smooth hρ hX hh i) a e,
    metric_change ho hX.1 a e, hh.2.2 c d x ho.1 ho.2,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hl := hlocal u v
  calc
    J c d x a u * J c d x e v * linearized X (confPieceV C ρ A b k X h i) d y u v -
        2 * confPieceSigma C ρ A b k X h i (c.val.symm x) *
          (J c d x a u * J c d x e v * metric X d y u v)
      = J c d x a u * J c d x e v *
          (linearized X (confPieceV C ρ A b k X h i) d y u v -
            2 * confPieceSigma C ρ A b k X h i (c.val.symm x) * metric X d y u v) := by ring
    _ = J c d x a u * J c d x e v * (ρ i (c.val.symm x) * h d y u v) := by rw [hl]
    _ = ρ i (c.val.symm x) * (J c d x a u * J c d x e v * h d y u v) := by ring

def confGlueV (C : Cover n M) (ρ : Partition n M) (A : ConfPlan.System n q)
    (b : RingX n q) (k : ℕ) (X : M → R q) (h : Tensors n M) (p : M) : R q :=
  ∑ i ∈ ρ.fintsupport p, confPieceV C ρ A b k X h i p

def confGlueSigma (C : Cover n M) (ρ : Partition n M) (A : ConfPlan.System n q)
    (b : RingX n q) (k : ℕ) (X : M → R q) (h : Tensors n M) (p : M) : ℝ :=
  ∑ i ∈ ρ.fintsupport p, confPieceSigma C ρ A b k X h i p

lemma confGlueV_germ (C : Cover n M) (ρ : Partition n M) (A : ConfPlan.System n q)
    (b : RingX n q) (k : ℕ) (X : M → R q) (h : Tensors n M) (c : Chart n M) {x : R n}
    (hx : x ∈ c.val.target) :
    localMap (confGlueV C ρ A b k X h) c =ᶠ[𝓝 x]
      localMap (∑ i ∈ ρ.fintsupport (c.val.symm x), confPieceV C ρ A b k X h i) c := by
  have he := sum_near ρ (c.val.symm.continuousAt hx)
    (fun i y => confPieceV C ρ A b k X h i (c.val.symm y))
    (fun _ _ => Eventually.of_forall fun _ h => confPieceV_zero h)
  filter_upwards [he] with y hy
  simp only [localMap, confGlueV, Function.comp_apply, Finset.sum_apply]
  exact hy

lemma confGlueSigma_germ (C : Cover n M) (ρ : Partition n M) (A : ConfPlan.System n q)
    (b : RingX n q) (k : ℕ) (X : M → R q) (h : Tensors n M) (c : Chart n M) {x : R n}
    (hx : x ∈ c.val.target) :
    localScalar (confGlueSigma C ρ A b k X h) c =ᶠ[𝓝 x]
      fun y => ∑ i ∈ ρ.fintsupport (c.val.symm x), confPieceSigma C ρ A b k X h i (c.val.symm y) := by
  have he := sum_near ρ (c.val.symm.continuousAt hx)
    (fun i y => confPieceSigma C ρ A b k X h i (c.val.symm y))
    (fun _ _ => Eventually.of_forall fun _ h => confPieceSigma_zero h)
  filter_upwards [he] with y hy
  exact hy

lemma confGlueV_smooth [T2Space M] [IsManifold 𝓘(ℝ, R n) ∞ M]
    {C : Cover n M} {ρ : Partition n M} {A : ConfPlan.System n q} {b : RingX n q}
    {X : M → R q} {h : Tensors n M}
    (hρ : Inside ρ C) (hX : X ∈ C.admissible b k) (hh : SmoothTensor h) :
    SmoothMap n (confGlueV C ρ A b k X h) := by
  intro c
  apply (onPatch_iff c.val.open_target _).mp
  intro x
  apply ContDiffAt.congr_of_eventuallyEq _ (confGlueV_germ C ρ A b k X h c x.property)
  simp only [localMap, Function.comp_def, Finset.sum_apply]
  exact ContDiffAt.sum fun i _ => patch_of_map (confPieceV_smooth hρ hX hh i) c x

lemma confGlueSigma_smooth [T2Space M] [IsManifold 𝓘(ℝ, R n) ∞ M]
    {C : Cover n M} {ρ : Partition n M} {A : ConfPlan.System n q} {b : RingX n q}
    {X : M → R q} {h : Tensors n M}
    (hρ : Inside ρ C) (hX : X ∈ C.admissible b k) (hh : SmoothTensor h) :
    SmoothScalar n (confGlueSigma C ρ A b k X h) := by
  intro c x
  apply ContDiffAt.congr_of_eventuallyEq _ (confGlueSigma_germ C ρ A b k X h c x.property)
  exact ContDiffAt.sum fun i _ => confPieceSigma_smooth hρ hX hh i c x

lemma confGlue_inverse [T2Space M] [IsManifold 𝓘(ℝ, R n) ∞ M]
    {C : Cover n M} {ρ : Partition n M} {A : ConfPlan.System n q} {b : RingX n q}
    {X : M → R q} {h : Tensors n M}
    (hρ : Inside ρ C) (hA : ConfPlan.Inverts A b) (hk : confBudget A b ≤ k)
    (hX : X ∈ C.admissible b k) (hh : SmoothTensor h) :
    same (conformalLinearized X (confGlueV C ρ A b k X h) (fun _ => 0)
      (confGlueSigma C ρ A b k X h)) h := by
  intro c x hx
  funext a e
  simp only [conformalLinearized, mul_zero, Real.exp_zero, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, one_mul]
  rw [linearized_germ (confGlueV_germ C ρ A b k X h c hx)]
  have he := fun i (_ : i ∈ ρ.fintsupport (c.val.symm x)) =>
    patch_of_map (confPieceV_smooth (A := A) hρ hX hh i) c ⟨x, hx⟩
  rw [linearized_sum X _ _ c x he]
  change (∑ i ∈ ρ.fintsupport (c.val.symm x), linearized X (confPieceV C ρ A b k X h i) c x a e) -
      2 * (∑ i ∈ ρ.fintsupport (c.val.symm x), confPieceSigma C ρ A b k X h i (c.val.symm x)) *
        metric X c x a e = h c x a e
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  calc
    _ = ∑ i ∈ ρ.fintsupport (c.val.symm x), ρ i (c.val.symm x) * h c x a e :=
      Finset.sum_congr rfl fun i hi => confPiece_inverse hρ hA hk hX hh c x hx i hi a e
    _ = h c x a e := by
      rw [← Finset.sum_mul, ρ.sum_finsupport' _ (mem_univ _) (ρ.finsupport_subset_fintsupport _),
        one_mul]

def confPartRule (ρ : Partition n M) (i : ℕ) (c d : Chart n M)
    (A : ConfPlan.System n q) (b : RingX n q) (k : ℕ) : ConfRule n q k k :=
  fun w =>
    ContinuousLinearMap.prod
      (ContinuousLinearMap.pi fun r =>
        confComponent A b (some r) (atMap c d k w) (atTensor ρ i c d k w.1))
      (confComponent A b none (atMap c d k w) (atTensor ρ i c d k w.1))

lemma confPartRule_zero {ρ : Partition n M} {i : ℕ} {c d : Chart n M} {x : R n}
    (hx : x ∈ overlap c d) (hi : i ∉ ρ.fintsupport (c.val.symm x))
    (A : ConfPlan.System n q) (b : RingX n q) (z : Tower n k (R q)) :
    confPartRule ρ i c d A b k (x, z) = 0 := by
  apply ContinuousLinearMap.ext
  intro u
  let H := atTensor ρ i c d k x
  have he : ∀ t l, H t l u = H t l 0 := by
    intro t l
    simp [H, atTensor_off ρ i hx hi]
  apply Prod.ext
  · funext r
    exact (confComponent_congr (atMap c d k (x, z)) he A b (some r)).trans (map_zero _)
  · exact (confComponent_congr (atMap c d k (x, z)) he A b none).trans (map_zero _)

lemma confPartRule_eq [IsManifold 𝓘(ℝ, R n) ∞ M]
    {C : Cover n M} {ρ : Partition n M} {c : Chart n M} {x : R n} {i : ℕ}
    (hρ : Inside ρ C) (A : ConfPlan.System n q) (b : RingX n q) (k : ℕ)
    {X : M → R q} {h : Tensors n M} (hX : SmoothMap n X) (hh : SmoothTensor h)
    (hx : x ∈ c.val.target) (hi : i ∈ ρ.fintsupport (c.val.symm x)) :
    confPartRule ρ i c (C.chart i) A b k
      (x, jet k (localMap X c) x) (jet k (h c) x) =
        (confPieceV C ρ A b k X h i (c.val.symm x),
         confPieceSigma C ρ A b k X h i (c.val.symm x)) := by
  let d := C.chart i
  have ho : x ∈ overlap c d := hρ.overlap hx hi
  apply Prod.ext
  · funext r
    unfold confPieceV
    rw [ite_eq_left (hρ.source hi)]
    change confComponent A b (some r) (atMap c d k (x, jet k (localMap X c) x))
      (atTensor ρ i c d k x) (jet k (h c) x) = _
    rw [atMap_jet ho hX]
    exact confComponent_congr _ (atTensor_jet ρ i ho hh k) A b (some r)
  · unfold confPieceSigma
    rw [ite_eq_left (hρ.source hi)]
    change confComponent A b none (atMap c d k (x, jet k (localMap X c) x))
      (atTensor ρ i c d k x) (jet k (h c) x) = _
    rw [atMap_jet ho hX]
    exact confComponent_congr _ (atTensor_jet ρ i ho hh k) A b none

lemma confPartRule_smooth [IsManifold 𝓘(ℝ, R n) ∞ M]
    {ρ : Partition n M} {c d : Chart n M} {w : Inputs n q k}
    (i : ℕ) (A : ConfPlan.System n q) (b : RingX n q)
    (hx : w.1 ∈ overlap c d) (hb : MvPolynomial.aeval (atMap c d k w) b ≠ 0) :
    ContDiffAt ℝ ∞ (confPartRule ρ i c d A b k) w := by
  let L : (Fin q → Tower n k (Mat n) →L[ℝ] ℝ) ≃L[ℝ] (Tower n k (Mat n) →L[ℝ] R q) :=
    ContinuousLinearMap.piEquivL ℝ (Tower n k (Mat n)) (fun _ : Fin q => ℝ)
  let aV : Inputs n q k → Fin q → (Tower n k (Mat n) →L[ℝ] ℝ) :=
    fun z r => confComponent A b (some r) (atMap c d k z) (atTensor ρ i c d k z.1)
  have hcV : ContDiffAt ℝ ∞ aV w :=
    contDiffAt_pi.mpr fun r =>
      confComponent_smooth (z := atMap c d k) (H := fun z => atTensor ρ i c d k z.1)
        (atMap_smooth hx) (atTensor_smooth ρ i hx) A b hb (some r)
  have hL : ContDiff ℝ ∞ (fun z : Fin q → Tower n k (Mat n) →L[ℝ] ℝ => L z) :=
    ContinuousLinearEquiv.contDiff (𝕜 := ℝ) (E := Fin q → Tower n k (Mat n) →L[ℝ] ℝ)
      (F := Tower n k (Mat n) →L[ℝ] R q) L
  have hV : ContDiffAt ℝ ∞ (fun z => L (aV z)) w := hL.contDiffAt.comp (f := aV) w hcV
  have hS : ContDiffAt ℝ ∞
      (fun z : Inputs n q k => confComponent A b none (atMap c d k z) (atTensor ρ i c d k z.1)) w :=
    confComponent_smooth (z := atMap c d k) (H := fun z => atTensor ρ i c d k z.1)
      (atMap_smooth hx) (atTensor_smooth ρ i hx) A b hb none
  have hprod : confPartRule ρ i c d A b k = fun z =>
      (ContinuousLinearMap.inl ℝ (R q) ℝ).comp (L (aV z)) +
      (ContinuousLinearMap.inr ℝ (R q) ℝ).comp
        (confComponent A b none (atMap c d k z) (atTensor ρ i c d k z.1)) := by
    funext z; ext u <;> simp [confPartRule, L, aV]
  rw [hprod]
  exact (contDiffAt_const.clm_comp hV).add (contDiffAt_const.clm_comp hS)

def confGlobalRule (C : Cover n M) (ρ : Partition n M) (A : ConfPlan.System n q)
    (b : RingX n q) (k : ℕ) (c : Chart n M) : ConfRule n q k k :=
  fun z => ∑ i ∈ ρ.fintsupport (c.val.symm z.1), confPartRule ρ i c (C.chart i) A b k z

lemma confGlobalRule_smooth [IsManifold 𝓘(ℝ, R n) ∞ M]
    {C : Cover n M} {ρ : Partition n M}
    (hρ : Inside ρ C) (A : ConfPlan.System n q) (b : RingX n q) (k : ℕ) (c : Chart n M) :
    ContDiffOn ℝ ∞ (confGlobalRule C ρ A b k c) (region C ρ b k c) := by
  intro z hz
  let p : Inputs n q k → M := c.val.symm ∘ Prod.fst
  have hp : ContinuousAt p z := (c.val.symm.continuousAt hz.1).comp (f := Prod.fst) continuousAt_fst
  let f := fun i => confPartRule ρ i c (C.chart i) A b k
  have hv : ∀ i ∈ ρ.fintsupport (p z), ∀ᶠ w in 𝓝 z, i ∉ ρ.fintsupport (p w) → f i w = 0 := by
    intro i hi
    have ho := hρ.overlap hz.1 hi
    filter_upwards [continuousAt_fst.preimage_mem_nhds
      ((overlap_open _ _).mem_nhds ho)] with w hw
    exact fun hn => confPartRule_zero (x := w.1) hw hn A b w.2
  have hs : ContDiffAt ℝ ∞ (fun w => ∑ i ∈ ρ.fintsupport (p z), f i w) z :=
    ContDiffAt.sum fun i hi => confPartRule_smooth i A b (hρ.overlap hz.1 hi) (hz.2 i hi)
  exact (hs.congr_of_eventuallyEq (sum_near ρ hp f hv)).contDiffWithinAt

lemma confGlobalRule_eq [IsManifold 𝓘(ℝ, R n) ∞ M]
    {C : Cover n M} {ρ : Partition n M}
    (hρ : Inside ρ C) (A : ConfPlan.System n q) (b : RingX n q) (k : ℕ)
    {X : M → R q} {h : Tensors n M} (hX : SmoothMap n X) (hh : SmoothTensor h)
    (c : Chart n M) (x : R n) (hx : x ∈ c.val.target) :
    (localMap (confGlueV C ρ A b k X h) c x,
     localScalar (confGlueSigma C ρ A b k X h) c x) =
      confGlobalRule C ρ A b k c (x, jet k (localMap X c) x) (jet k (h c) x) := by
  let L := ContinuousLinearMap.apply ℝ (R q × ℝ) (jet k (h c) x)
  change (confGlueV C ρ A b k X h (c.val.symm x),
      confGlueSigma C ρ A b k X h (c.val.symm x)) =
    L (confGlobalRule C ρ A b k c (x, jet k (localMap X c) x))
  rw [confGlobalRule, map_sum]
  apply Prod.ext
  · rw [Prod.fst_sum]
    exact Finset.sum_congr rfl fun i hi =>
      congrArg Prod.fst (confPartRule_eq hρ A b k hX hh hx hi).symm
  · rw [Prod.snd_sum]
    exact Finset.sum_congr rfl fun i hi =>
      congrArg Prod.snd (confPartRule_eq hρ A b k hX hh hx hi).symm

/-- Global `ConformalInfinitesimal` on any subset `U ⊆ C.admissible b k` (in particular,
on `C.admissible (b * detPhi n q) k`). -/
theorem confInfinitesimal [T2Space M] [IsManifold 𝓘(ℝ, R n) ∞ M]
    {C : Cover n M} {ρ : Partition n M} {A : ConfPlan.System n q} {b : RingX n q}
    {U : Set (M → R q)} (hρ : Inside ρ C) (hA : ConfPlan.Inverts A b) (hk : confBudget A b ≤ k)
    (hU : U ⊆ C.admissible b k) :
    ConformalInfinitesimal n U := by
  refine ⟨k, k, region C ρ b k, confGlobalRule C ρ A b k,
    fun c => ⟨region_open hρ b k c, confGlobalRule_smooth hρ A b k c⟩,
    fun X hX => region_mem hρ (hU hX), ?_⟩
  intro X hX h hh
  exact ⟨confGlueV C ρ A b k X h, confGlueSigma C ρ A b k X h,
    confGlueV_smooth hρ (hU hX) hh, confGlueSigma_smooth hρ (hU hX) hh,
    confGlue_inverse hρ hA hk (hU hX) hh,
    confGlobalRule_eq hρ A b k (hU hX).1 hh⟩

end ChartAndGlobal

-- ============================================================================
-- Section 3: `detPhi` Immersion Equivalence, Relative & Full Whitney Genericity
-- ============================================================================

section Genericity

variable {n q k : ℕ}

/-- Every polynomial in `coeffs n q m` has `Expr.weight ≤ m`. -/
lemma weight_le_of_mem_coeffs {f : RingX n q} {m : ℕ} (hf : f ∈ coeffs n q m) :
    Expr.weight f ≤ m := by
  unfold Expr.weight
  refine Finset.sup_le fun t ht => ?_
  have hmem : t ∈ level n q m := by
    have hsub : f.vars ⊆ level n q m := by
      refine Algebra.adjoin_induction (p := fun g _ => g.vars ⊆ level n q m) ?_ ?_ ?_ ?_ hf
      · rintro g ⟨s, hs, rfl⟩ a ha
        have : a = s := by simpa [MvPolynomial.vars_X] using ha
        rw [this]
        exact mem_level.mpr hs
      · intro r a ha; simp at ha
      · intro g₁ g₂ _ _ h₁ h₂ a ha
        rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset g₁ g₂ ha) with h | h
        · exact h₁ h
        · exact h₂ h
      · intro g₁ g₂ _ _ h₁ h₂ a ha
        rcases Finset.mem_union.mp (MvPolynomial.vars_mul g₁ g₂ ha) with h | h
        · exact h₁ h
        · exact h₂ h
    exact hsub ht
  have hdeg : deg t.2 ≤ m := (mem_level.mp hmem).2
  have hlen : (word_exists t.2).choose.length = deg t.2 := by
    have hspec := (word_exists t.2).choose_spec
    have hsum : ∀ l : List (Fin n), ∑ i : Fin n, l.count i = l.length := by
      intro l
      induction l with
      | nil => simp
      | cons j l ih =>
        have hstep : ∀ i : Fin n, (j :: l).count i = (if i = j then 1 else 0) + l.count i := by
          intro i
          by_cases hij : i = j
          · subst hij; simp; omega
          · have hji : j ≠ i := Ne.symm hij
            simp [hij, hji]
        simp_rw [hstep]
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp [ih]
        omega
    have heq : deg t.2 = ∑ i : Fin n, (word_exists t.2).choose.count i := by
      unfold deg
      exact Finset.sum_congr rfl fun i _ => (hspec i).symm
    rw [heq, hsum]
  omega

lemma weight_detPhi_le : Expr.weight (detPhi n q) ≤ 1 :=
  weight_le_of_mem_coeffs (detPhi_mem n q)

lemma weight_mul_le (f g : RingX n q) :
    Expr.weight (f * g) ≤ max (Expr.weight f) (Expr.weight g) := by
  unfold Expr.weight
  refine Finset.sup_le fun t ht => ?_
  rcases Finset.mem_union.mp (MvPolynomial.vars_mul f g ht) with h | h
  · exact (Finset.le_sup (f := fun t : Index n q => (word_exists t.2).choose.length) h).trans
      (le_max_left _ _)
  · exact (Finset.le_sup (f := fun t : Index n q => (word_exists t.2).choose.length) h).trans
      (le_max_right _ _)

lemma denom_mul (f g : RingX n q) (k : ℕ) (z : Tower n k (R q)) :
    denom (f * g) k z = denom f k z * denom g k z :=
  map_mul _ f g

lemma admissible_mul_subset_left {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    (C : Cover n M) (f g : RingX n q) (k : ℕ) :
    C.admissible (f * g) k ⊆ C.admissible f k := by
  intro X hX
  refine ⟨hX.1, fun i x hx => ?_⟩
  have h := hX.2 i x hx
  change denom (f * g) k _ ≠ 0 at h
  rw [denom_mul] at h
  exact left_ne_zero_of_mul h

lemma admissible_mul_subset_right {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    (C : Cover n M) (f g : RingX n q) (k : ℕ) :
    C.admissible (f * g) k ⊆ C.admissible g k := by
  intro X hX
  refine ⟨hX.1, fun i x hx => ?_⟩
  have h := hX.2 i x hx
  change denom (f * g) k _ ≠ 0 at h
  rw [denom_mul] at h
  exact right_ne_zero_of_mul h

/-- Exact pointwise equivalence: for `1 ≤ k` and `X` smooth near `x`,
`denom (detPhi n q) k (jet k X x) ≠ 0 ↔ Function.Injective (fderiv ℝ X x)`. -/
theorem denom_detPhi_ne_zero_iff {O : Set (R n)} (hO : IsOpen O)
    {X : R n → R q} (hX : OnPatch O X) (hk : 1 ≤ k) {x : R n} (hx : x ∈ O) :
    denom (detPhi n q) k (jet k X x) ≠ 0 ↔ Function.Injective (fderiv ℝ X x) := by
  let p : O := ⟨x, hx⟩
  let P : Point n q ℝ := MvPolynomial.aeval (gather k (jet k X x))
  have hdet : denom (detPhi n q) k (jet k X x) = P (detPhi n q) := rfl
  rw [hdet]
  change ¬ P (detPhi n q) = 0 ↔ Function.Injective (fderiv ℝ X x)
  rw [(detPhi_real_zero P).not, not_not]
  have hlin : TwoJet.first (twoJet P) = (fderiv ℝ X x).toLinearMap := by
    apply LinearMap.ext
    intro v
    funext r
    simp only [TwoJet.first_apply, twoJet, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply,
      mul_zero, Finset.sum_const_zero, zero_add]
    change ∑ i : Fin n, P (U r i) * v i = fderiv ℝ X x v r
    have hU (i : Fin n) : P (U r i) = fderiv ℝ X x (basisVector i) r := by
      have h1 : P (U r i) = raw (fields hO p hX) p (U r i) :=
        Expr.read_weight (gather_reads hO p p hX k)
          ((weight_le_of_mem_coeffs (first_mem (k := 0) r i)).trans hk)
      rw [h1]
      change MvPolynomial.aeval (fun t : Index n q => lift p (fields hO p hX t.1).val p t.2)
        (MvPolynomial.X (r, unitMI i)) = _
      rw [MvPolynomial.aeval_X, lift_first hO (fields hO p hX r).property i p]
      exact partial_eq hO p p hX i r
    simp_rw [hU]
    conv_rhs => rw [← basis_sum v]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hlin]
  rfl

lemma Cover.immersive_of_detPhi {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    [IsManifold 𝓘(ℝ, R n) ∞ M] (C : Cover n M) (hk : 1 ≤ k)
    {X : M → R q} (hX : X ∈ C.admissible (detPhi n q) k) :
    Immersion n X := by
  refine ⟨hX.1, fun c x hx => ?_⟩
  obtain ⟨i, hi⟩ := C.covers (c.val.symm x)
  let d := C.chart i
  have ho : x ∈ overlap c d := ⟨hx, C.small_inside i (interior_subset hi)⟩
  have hne : denom (detPhi n q) k (jet k (localMap X d) (changeCoord c d x)) ≠ 0 :=
    hX.2 i (changeCoord c d x) ⟨_, interior_subset hi, rfl⟩
  have hd : Function.Injective (fderiv ℝ (localMap X d) (changeCoord c d x)) :=
    (denom_detPhi_ne_zero_iff d.val.open_target (patch_of_map hX.1 d) hk (switched ho).1).mp hne
  rw [deriv_change ho hX.1]
  exact hd.comp (change_injective ho)

/-- Parameter index space for conformal jet avoidance up to order `confLimit n`. -/
abbrev ConfParams (n q : ℕ) := ↥(level n q (confLimit n))

lemma confParams_pos {n q : ℕ} (hn : 2 ≤ n) (hq : 0 < q) :
    0 < Module.finrank ℝ (Params (ConfParams n q)) := by
  rw [Module.finrank_pi]
  apply Fintype.card_pos_iff.mpr
  let i : Fin n := ⟨0, by omega⟩
  let r : Fin q := ⟨0, hq⟩
  have hge := confStart_ge_four hn
  refine ⟨⟨(r, unitMI i), mem_level.mpr ⟨?_, ?_⟩⟩⟩
  · intro h
    have := congrFun h i
    simp [unitMI] at this
  · rw [single_deg]
    unfold confLimit
    omega

/-- Relative avoidance on an open chart: for a polynomial `b` covered outside `{detPhi = 0}`,
dense parameters ensure `raw (Z + vary Y u) x (detPhi n q) ≠ 0 → raw (Z + vary Y u) x b ≠ 0`. -/
theorem avoid_rel {O : Set (Space n)} {p : O} {ι : Type} [Fintype ι]
    {hO : IsOpen O} {b : RingX n q}
    (hG : ∃ G : Finset (RingX n q), ∀ z : Point n q ℝ, z b = 0 → z (detPhi n q) ≠ 0 →
      ∃ (g : Fin (n + 1) → RingX n q) (u : Fin (n + 1) → Index n q),
        (∀ i, g i ∈ G ∧ g i ∈ coeffs n q k ∧ z (g i) = 0 ∧
          u i ∈ level n q k) ∧ (jac z g u).det ≠ 0)
    {Y : ι → Fields p q} (hY : Rich hO k Y) (hp : 0 < Module.finrank ℝ (Params ι))
    (Z : Fields p q) :
    Dense {u : Params ι | ∀ x : O, raw (Z + vary Y u) x (detPhi n q) ≠ 0 →
      raw (Z + vary Y u) x b ≠ 0} := by
  classical
  obtain ⟨G, hG⟩ := hG
  let S : Set (Params ι × Space n) :=
    {w | ∃ x : O, w.2 = x.val ∧ raw (Z + vary Y w.1) x b = 0 ∧
      raw (Z + vary Y w.1) x (detPhi n q) ≠ 0}
  let f : (Fin (n + 1) → ↥G) → Params ι × Space n → Fin (n + 1) → ℝ :=
    fun a w i => scan Z Y (a i).val w
  have he : ∀ w ∈ S, ∃ a, w ∈ Avoid.regular (f a) := by
    rintro ⟨u, y⟩ ⟨x, hy, hxb, hxdet⟩
    change y = x.val at hy
    subst y
    obtain ⟨g, t, hg, hj⟩ := hG _ hxb hxdet
    exact ⟨fun i => ⟨g i, (hg i).1⟩, regular_at hY Z u x g t (fun i => (hg i).2) hj⟩
  apply (Avoid.simultaneous hp S f he).mono
  intro u hu x hxdet hxb
  exact hu x.val ⟨x, rfl, hxb, hxdet⟩

theorem chart_dense_rel {O : Set (R n)} {b : RingX n q}
    (hn : 2 ≤ n) (hq : 0 < q)
    (hG : ∃ G : Finset (RingX n q), ∀ z : Point n q ℝ, z b = 0 → z (detPhi n q) ≠ 0 →
      ∃ (g : Fin (n + 1) → RingX n q) (u : Fin (n + 1) → Index n q),
        (∀ i, g i ∈ G ∧ g i ∈ coeffs n q (confLimit n) ∧ z (g i) = 0 ∧
          u i ∈ level n q (confLimit n)) ∧ (jac z g u).det ≠ 0)
    (hkb : Expr.weight b ≤ k) (hk1 : 1 ≤ k) (hO : IsOpen O) (p : O) :
    ∃ Y : ConfParams n q → R n → R q, (∀ i, OnPatch O (Y i)) ∧
      ∀ X : R n → R q, OnPatch O X →
        Dense {u : Params (ConfParams n q) |
          ∀ x ∈ O, denom (detPhi n q) k (jet k (addFamily X Y u) x) ≠ 0 →
            denom (b * detPhi n q) k (jet k (addFamily X Y u) x) ≠ 0} := by
  obtain ⟨B, hB⟩ := rich_family hO p q (confLimit n)
  let Y : ConfParams n q → R n → R q := fun i x r => (B i r).val (retract p x)
  have hy : ∀ i, OnPatch O (Y i) :=
    fun i x => contDiffAt_pi.mpr fun r => (show Smooth p _ from (B i r).property) x
  refine ⟨Y, hy, fun X hX => ?_⟩
  apply (avoid_rel hG hB (confParams_pos hn hq) (fields hO p hX)).mono
  intro u hu x hx hdet
  have hadd := addFamily_onPatch hX hy u
  have he : fields hO p hadd = fields hO p hX + vary B u := by
    funext r
    apply Subtype.ext
    funext y
    change (X y.val + ∑ i, u i • Y i y.val) r =
      X y.val r + (smoothRing p).val (vary B u r) y
    simp [vary, Fintype.linearCombination_apply, Finset.sum_apply, map_sum, Y]
  have hraw_det : denom (detPhi n q) k (jet k (addFamily X Y u) x) =
      raw (fields hO p hX + vary B u) ⟨x, hx⟩ (detPhi n q) := by
    rw [← he]
    exact Expr.read_weight (gather_reads hO p ⟨x, hx⟩ hadd k) (weight_detPhi_le.trans hk1)
  have hraw_b : denom b k (jet k (addFamily X Y u) x) =
      raw (fields hO p hX + vary B u) ⟨x, hx⟩ b := by
    rw [← he]
    exact Expr.read_weight (gather_reads hO p ⟨x, hx⟩ hadd k) hkb
  rw [denom_mul]
  refine mul_ne_zero ?_ hdet
  rw [hraw_b]
  exact hu ⟨x, hx⟩ (hraw_det ▸ hdet)

section ManifoldRelDense

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (R n) M] [IsManifold 𝓘(ℝ, R n) ∞ M]

lemma Cover.perturb_rel (C : Cover n M) (i : ℕ) {b : RingX n q}
    (hn : 2 ≤ n) (hq : 0 < q)
    (hG : ∃ G : Finset (RingX n q), ∀ z : Point n q ℝ, z b = 0 → z (detPhi n q) ≠ 0 →
      ∃ (g : Fin (n + 1) → RingX n q) (u : Fin (n + 1) → Index n q),
        (∀ j, g j ∈ G ∧ g j ∈ coeffs n q (confLimit n) ∧ z (g j) = 0 ∧
          u j ∈ level n q (confLimit n)) ∧ (jac z g u).det ≠ 0)
    (hkb : Expr.weight b ≤ k) (hk1 : 1 ≤ k) :
    ∃ Y : ConfParams n q → M → R q, (∀ a, SmoothMap n (Y a)) ∧
      (∀ a, ∀ x ∉ C.L i, Y a x = 0) ∧ ∀ X, SmoothMap n X →
      Dense {u : Params (ConfParams n q) |
        C.goodAt (detPhi n q) k (adjust X Y u) i →
          C.goodAt (b * detPhi n q) k (adjust X Y u) i} := by
  let c := C.chart i
  obtain ⟨f, hs, he, hz⟩ := C.cutoff i
  by_cases h : (C.K i).Nonempty
  · obtain ⟨p, hp⟩ := h
    obtain ⟨Z, hZ, hd⟩ := chart_dense_rel hn hq hG hkb hk1 c.val.open_target
      ⟨c.val p, c.val.map_source (C.small_inside i hp)⟩
    let Y : ConfParams n q → M → R q := fun a x => f x • Z a (c.val x)
    have hzero (a : ConfParams n q) (x : M) (hx : x ∉ C.L i) : Y a x = 0 := by
      simp [Y, hz x hx]
    refine ⟨Y, fun a => extend_local c (C.large i).isClosed (C.inside i) (hzero a) ?_,
      hzero, fun X hX => (hd _ (patch_of_map hX c)).mono ?_⟩
    · intro x
      apply ((hs c x).fun_smul (hZ a x)).congr_of_eventuallyEq
      filter_upwards [c.val.eventually_right_inverse x.property] with y hy
      simp [localMap, Y, hy]
    · intro u hu hdet y hy
      rcases hy with ⟨x, hx, rfl⟩
      have hxs := C.small_inside i hx
      have hgerm : localMap (adjust X Y u) c =ᶠ[𝓝 (c.val x)] addFamily (localMap X c) Z u := by
        filter_upwards [c.val.eventually_right_inverse (c.val.map_source hxs),
          (he x hx).filter_mono (c.val.tendsto_symm hxs)] with w hw hw'
        change f (c.val.symm w) = 1 at hw'
        simp [localMap, addFamily, adjust, Y, c, hw, hw']
      have hjet : jet k (localMap (adjust X Y u) c) (c.val x) =
          jet k (addFamily (localMap X c) Z u) (c.val x) :=
        funext fun j => ((hgerm.iteratedFDeriv ℝ j.val).eq_of_nhds)
      have hdet' : denom (detPhi n q) k (jet k (addFamily (localMap X c) Z u) (c.val x)) ≠ 0 := by
        rw [← hjet]
        exact hdet (c.val x) ⟨x, hx, rfl⟩
      have hbd := hu (c.val x) (c.val.map_source hxs) hdet'
      change denom (b * detPhi n q) k (jet k (localMap (adjust X Y u) c) (c.val x)) ≠ 0
      rwa [hjet]
  · refine ⟨fun _ _ => 0, fun _ _ => contDiffOn_const, fun _ _ _ => rfl, fun _ _ => ?_⟩
    apply dense_univ.mono
    rintro u _ _ y ⟨p, hp, _⟩
    exact (h ⟨p, hp⟩).elim

omit [SecondCountableTopology M] in
/-- Any sufficiently small perturbation supported in `C.L i` preserves `Immersion n`
everywhere on `M` and keeps `detPhi ≠ 0` on `C.K i`. -/
lemma Cover.preserve_immersion (C : Cover n M) (i : ℕ) {ι : Type} [Fintype ι]
    (hk1 : 1 ≤ k) {X : M → R q} {Y : ι → M → R q}
    (hX : Immersion n X) (hY : ∀ a, SmoothMap n (Y a))
    (hs : ∀ a, ∀ p ∉ C.L i, Y a p = 0) :
    ∀ᶠ u in 𝓝 (0 : Params ι),
      Immersion n (adjust X Y u) ∧ C.goodAt (detPhi n q) k (adjust X Y u) i := by
  let c := C.chart i
  let L_im : Set (R n) := c.val '' C.L i
  have hL_comp : IsCompact L_im :=
    (C.large i).image_of_continuousOn (c.val.continuousOn.mono (C.inside i))
  have hL_in : L_im ⊆ c.val.target := by
    rintro _ ⟨p, hp, rfl⟩; exact c.val.map_source (C.inside i hp)
  have hL_patch : OnPatch L_im (localMap X c) := by
    rintro ⟨y, hy⟩; exact patch_of_map hX.1 c ⟨y, hL_in hy⟩
  have hL_fits : Fits L_im (localMap X c) (detPhi n q) k := by
    rintro _ ⟨p, hp, rfl⟩
    exact (denom_detPhi_ne_zero_iff c.val.open_target (patch_of_map hX.1 c) hk1
      (c.val.map_source (C.inside i hp))).mpr (hX.2 c _ (c.val.map_source (C.inside i hp)))
  obtain ⟨ε, hε, he⟩ := fits_tolerance hL_comp hL_patch hL_fits
  have hc := compact_control hX.1 hX.1 hY c k (ε := ε) hL_comp hL_in (fun _ _ => by simpa using hε)
  filter_upwards [hc] with u hu
  have hfits_u : Fits L_im (localMap (adjust X Y u) c) (detPhi n q) k := he _ hu
  have hsm_u : SmoothMap n (adjust X Y u) := adjust_smooth hX.1 hY u
  refine ⟨⟨hsm_u, fun d x hx => ?_⟩, ?_⟩
  · by_cases hp : d.val.symm x ∈ C.L i
    · have ho : x ∈ overlap d c := ⟨hx, C.inside i hp⟩
      have hne : denom (detPhi n q) k (jet k (localMap (adjust X Y u) c) (changeCoord d c x)) ≠ 0 :=
        hfits_u (changeCoord d c x) ⟨_, hp, rfl⟩
      have hinj := (denom_detPhi_ne_zero_iff c.val.open_target (patch_of_map hsm_u c) hk1
        (switched ho).1).mp hne
      rw [deriv_change ho hsm_u]
      exact hinj.comp (change_injective ho)
    · have hgerm : localMap (adjust X Y u) d =ᶠ[𝓝 x] localMap X d := by
        filter_upwards [(d.val.symm.continuousAt hx).preimage_mem_nhds
          ((C.large i).isClosed.isOpen_compl.mem_nhds hp)] with y hy
        exact adjust_out hs u hy
      rw [hgerm.fderiv_eq]
      exact hX.2 d x hx
  · intro y hy
    exact hfits_u y (Set.image_mono ((C.nested i).trans interior_subset) hy)

def ConfRelStage (C : Cover n M) (b : RingX n q) (k : ℕ) (Z : M → R q) (w : Window n M)
    (i : ℕ) (X : M → R q) : Prop :=
  Immersion n X ∧ Close w (localMap Z) (localMap X) ∧ ∀ j < i, C.goodAt (b * detPhi n q) k X j

lemma Cover.improve_rel (C : Cover n M) {b : RingX n q}
    (hn : 2 ≤ n) (hq : 0 < q)
    (hG : ∃ G : Finset (RingX n q), ∀ z : Point n q ℝ, z b = 0 → z (detPhi n q) ≠ 0 →
      ∃ (g : Fin (n + 1) → RingX n q) (u : Fin (n + 1) → Index n q),
        (∀ j, g j ∈ G ∧ g j ∈ coeffs n q (confLimit n) ∧ z (g j) = 0 ∧
          u j ∈ level n q (confLimit n)) ∧ (jac z g u).det ≠ 0)
    (hkb : Expr.weight b ≤ k) (hk1 : 1 ≤ k) {Z : M → R q} (hZ : SmoothMap n Z)
    {w : Window n M} {i : ℕ} {X : M → R q}
    (hX : ConfRelStage C b k Z w i X) :
    ∃ V, ConfRelStage C b k Z w (i + 1) V ∧ EqOn V X (C.L i)ᶜ := by
  obtain ⟨Y, hY, hs, hd⟩ := Cover.perturb_rel C i hn hq hG hkb hk1
  have hw := window_control hZ hX.1.1 hY w hX.2.1 (C.large i) (C.large i).isClosed hs
  have hprev : ∀ᶠ u in 𝓝 (0 : Params (ConfParams n q)),
      ∀ j ∈ Finset.range i, C.goodAt (b * detPhi n q) k (adjust X Y u) j :=
    (Finset.eventually_all _).mpr fun j hj =>
      C.preserve hX.1.1 hY j (hX.2.2 _ (Finset.mem_range.mp hj))
  have himm := Cover.preserve_immersion C i hk1 hX.1 hY hs
  obtain ⟨u, hu_imp, ⟨⟨hu_w, hu_prev⟩, hu_imm, hu_det⟩⟩ :=
    (hd X hX.1.1).inter_nhds_nonempty ((hw.and hprev).and himm)
  refine ⟨adjust X Y u, ⟨hu_imm, hu_w, ?_⟩, adjust_out hs u⟩
  intro j hj
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
  · exact hu_prev j (Finset.mem_range.mpr hlt)
  · exact hu_imp hu_det

theorem Cover.strong_dense_rel (C : Cover n M) {b : RingX n q}
    (hn : 2 ≤ n) (hq : 0 < q)
    (hG : ∃ G : Finset (RingX n q), ∀ z : Point n q ℝ, z b = 0 → z (detPhi n q) ≠ 0 →
      ∃ (g : Fin (n + 1) → RingX n q) (u : Fin (n + 1) → Index n q),
        (∀ j, g j ∈ G ∧ g j ∈ coeffs n q (confLimit n) ∧ z (g j) = 0 ∧
          u j ∈ level n q (confLimit n)) ∧ (jac z g u).det ≠ 0)
    (hkb : Expr.weight b ≤ k) (hk1 : 1 ≤ k)
    (Z : M → R q) (hZ : Immersion n Z) (w : Window n M) :
    ∃ Y ∈ C.admissible (b * detPhi n q) k, Close w (localMap Z) (localMap Y) := by
  let S := fun i => {X // ConfRelStage C b k Z w i X}
  let first : S 0 := ⟨Z, hZ, fun j _ _ => by simpa using w.pos j,
    fun _ hj => (Nat.not_lt_zero _ hj).elim⟩
  have step (i : ℕ) (s : S i) : ∃ t : S (i + 1), EqOn t.val s.val (C.L i)ᶜ := by
    obtain ⟨V, hV, e⟩ := Cover.improve_rel C hn hq hG hkb hk1 hZ.1 s.property
    exact ⟨⟨V, hV⟩, e⟩
  choose next he using step
  let a : (i : ℕ) → S i := Nat.rec (motive := S) first next
  let X := fun i => (a i).val
  have hs : ∀ i, ConfRelStage C b k Z w i (X i) := fun i => (a i).property
  obtain ⟨V, hV⟩ := stationary C.localFinite X (fun i => he i (a i))
  exact ⟨V, ⟨smooth_stationary hV (fun i => (hs i).1.1),
    C.good_stationary hV (fun i => (hs i).2.2)⟩,
    close_stationary hV w (fun i => (hs i).2.1)⟩

/-- Relative Whitney genericity (`RelativeGeneric`) of `C.admissible (b * detPhi) k`
for all `n ≥ 2` at `q = slots n`. -/
theorem Cover.relativeGeneric_conf (C : Cover n M) {b : RingX n q}
    (hn : 2 ≤ n) (hq : 0 < q)
    (hG : ∃ G : Finset (RingX n q), ∀ z : Point n q ℝ, z b = 0 → z (detPhi n q) ≠ 0 →
      ∃ (g : Fin (n + 1) → RingX n q) (u : Fin (n + 1) → Index n q),
        (∀ j, g j ∈ G ∧ g j ∈ coeffs n q (confLimit n) ∧ z (g j) = 0 ∧
          u j ∈ level n q (confLimit n)) ∧ (jac z g u).det ≠ 0)
    (hkb : Expr.weight b ≤ k) (hk1 : 1 ≤ k) :
    RelativeGeneric n (C.admissible (b * detPhi n q) k) := by
  refine ⟨fun X hX => Cover.immersive_of_detPhi C hk1 (admissible_mul_subset_right C b _ k hX),
    fun X hX => ?_, Cover.strong_dense_rel C hn hq hG hkb hk1⟩
  obtain ⟨w, hw⟩ := C.strong_open (b * detPhi n q) k X hX
  exact ⟨w, fun Y hY hc => hw Y hY.1 hc⟩

/-- Full Whitney `GoodSet` density in ALL smooth maps when `b * detPhi` is globally `Covered`
at order `confLimit n` (in particular for all `n ≥ 3, q = slots n`). -/
theorem Cover.goodSet_conf (C : Cover n M) {b : RingX n q}
    (hn : 2 ≤ n) (hq : 0 < q)
    (hcov : Covered (confLimit n) (b * detPhi n q))
    (hkb : Expr.weight (b * detPhi n q) ≤ k) (hk1 : 1 ≤ k) :
    GoodSet n (C.admissible (b * detPhi n q) k) := by
  have hchart (O : Set (R n)) (hO : IsOpen O) (p : O) :
      ∃ Y : ConfParams n q → R n → R q, (∀ a, OnPatch O (Y a)) ∧
        ∀ X : R n → R q, OnPatch O X →
          Dense {u : Params (ConfParams n q) | Fits O (addFamily X Y u) (b * detPhi n q) k} := by
    obtain ⟨B, hB⟩ := rich_family hO p q (confLimit n)
    let Y : ConfParams n q → R n → R q := fun a x r => (B a r).val (retract p x)
    have hy : ∀ a, OnPatch O (Y a) :=
      fun a x => contDiffAt_pi.mpr fun r => (show Smooth p _ from (B a r).property) x
    refine ⟨Y, hy, fun X hX => (avoid hcov hB (confParams_pos hn hq) (fields hO p hX)).mono ?_⟩
    intro u hu
    apply (fits_iff hO p (addFamily_onPatch hX hy u) (b * detPhi n q) hkb).mpr
    have he : fields hO p (addFamily_onPatch hX hy u) = fields hO p hX + vary B u := by
      funext r; apply Subtype.ext; funext x
      change (X x.val + ∑ a, u a • Y a x.val) r =
        X x.val r + (smoothRing p).val (vary B u r) x
      simp [vary, Fintype.linearCombination_apply, Finset.sum_apply, map_sum, Y]
    rwa [he]
  have hpert (i : ℕ) :
      ∃ Y : ConfParams n q → M → R q, (∀ a, SmoothMap n (Y a)) ∧
        (∀ a, ∀ x ∉ C.L i, Y a x = 0) ∧ ∀ X, SmoothMap n X →
        Dense {u : Params (ConfParams n q) | C.goodAt (b * detPhi n q) k (adjust X Y u) i} := by
    let c := C.chart i
    obtain ⟨f, hs, he, hz⟩ := C.cutoff i
    by_cases h : (C.K i).Nonempty
    · obtain ⟨p, hp⟩ := h
      obtain ⟨Z, hZ, hd⟩ := hchart c.val.target c.val.open_target
        ⟨c.val p, c.val.map_source (C.small_inside i hp)⟩
      let Y : ConfParams n q → M → R q := fun a x => f x • Z a (c.val x)
      have hzero (a : ConfParams n q) (x : M) (hx : x ∉ C.L i) : Y a x = 0 := by
        simp [Y, hz x hx]
      refine ⟨Y, fun a => extend_local c (C.large i).isClosed (C.inside i) (hzero a) ?_,
        hzero, fun X hX => (hd _ (patch_of_map hX c)).mono ?_⟩
      · intro x
        apply ((hs c x).fun_smul (hZ a x)).congr_of_eventuallyEq
        filter_upwards [c.val.eventually_right_inverse x.property] with y hy
        simp [localMap, Y, hy]
      · intro u hu
        refine fits_congr (X := addFamily (localMap X c) Z u) ?_ ?_
        · rintro _ ⟨x, hx, rfl⟩
          have hxs := C.small_inside i hx
          filter_upwards [c.val.eventually_right_inverse (c.val.map_source hxs),
            (he x hx).filter_mono (c.val.tendsto_symm hxs)] with y hy hy'
          change f (c.val.symm y) = 1 at hy'
          simp [localMap, addFamily, adjust, Y, c, hy, hy']
        · rintro _ ⟨x, hx, rfl⟩
          exact hu _ (c.val.map_source (C.small_inside i hx))
    · refine ⟨fun _ _ => 0, fun _ _ => contDiffOn_const, fun _ _ _ => rfl, fun _ _ => ?_⟩
      apply dense_univ.mono
      rintro u _ y ⟨p, hp, _⟩
      exact (h ⟨p, hp⟩).elim
  refine ⟨fun X hX => Cover.immersive_of_detPhi C hk1 (admissible_mul_subset_right C b _ k hX),
    C.strong_open (b * detPhi n q) k, fun Z hZ w => ?_⟩
  let S := fun i => {X // C.Stage (b * detPhi n q) k Z w i X}
  let first : S 0 := ⟨Z, hZ, fun j _ _ => by simpa using w.pos j,
    fun _ hj => (Nat.not_lt_zero _ hj).elim⟩
  have step (i : ℕ) (s : S i) : ∃ t : S (i + 1), EqOn t.val s.val (C.L i)ᶜ := by
    obtain ⟨Y, hY, hs, hd⟩ := hpert i
    have hw := window_control hZ s.property.1 hY w s.property.2.1 (C.large i) (C.large i).isClosed hs
    have hprev : ∀ᶠ u in 𝓝 (0 : Params (ConfParams n q)),
        ∀ j ∈ Finset.range i, C.goodAt (b * detPhi n q) k (adjust s.val Y u) j :=
      (Finset.eventually_all _).mpr fun j hj =>
        C.preserve s.property.1 hY j (s.property.2.2 _ (Finset.mem_range.mp hj))
    obtain ⟨u, hu, hu', hu''⟩ := (hd s.val s.property.1).inter_nhds_nonempty (hw.and hprev)
    refine ⟨⟨adjust s.val Y u, adjust_smooth s.property.1 hY u, hu', ?_⟩, adjust_out hs u⟩
    intro j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
    · exact hu'' j (Finset.mem_range.mpr hlt)
    · exact hu
  choose next he using step
  let a : (i : ℕ) → S i := Nat.rec (motive := S) first next
  let X := fun i => (a i).val
  have hs : ∀ i, C.Stage (b * detPhi n q) k Z w i (X i) := fun i => (a i).property
  obtain ⟨V, hV⟩ := stationary C.localFinite X (fun i => he i (a i))
  exact ⟨V, ⟨smooth_stationary hV (fun i => (hs i).1),
    C.good_stationary hV (fun i => (hs i).2.2)⟩,
    close_stationary hV w (fun i => (hs i).2.1)⟩

end ManifoldRelDense

end Genericity

end Gromov.LocalDecomp.ConfRule
end
