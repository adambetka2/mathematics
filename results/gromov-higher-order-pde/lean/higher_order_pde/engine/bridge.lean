module

public import higher_order_pde.engine.generalized_nash
public import gromov.jet_rule
public import gromov.curved.source
public import gromov.curved.certificate
public import gromov.multiplier

@[expose] public section

/-! Generic bridge from polynomial multipliers in an arbitrary target-indexed free
differential module `RowT n q T` to:
1. A smooth finite-jet right-inverse `GenMachine Op k` on `{z | denom b k z ≠ 0}`
   for any `NonlinearOp n q r₀ W`.
2. Global strong Whitney open-density `StrongGeneric n q` on `ℝ^n` whenever the
   denominator satisfies `Curved.Poly.Cover S G b`.
3. Local strong Whitney open-density around any point `x₀ ∈ ℝ^n` for any nonzero
   polynomial denominator `b ≠ 0`. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open MvPolynomial Filter Topology Set
open Gromov.Jets Gromov.Jets.RealChart Gromov.Universal Gromov.Targets Gromov.Nash

namespace HigherOrderPDE.Engine

/-! ### 1. Generic Free Differential Module Indexed by Target Slots `T` -/

abbrev SlotT (n : ℕ) (T : Type) := T × MI n
abbrev RowT (n q : ℕ) (T : Type) := SlotT n T →₀ RingX n q

section FreeModule

variable {n q : ℕ} {T : Type}

def incT (i : Fin n) (s : SlotT n T) : SlotT n T := (s.1, s.2 + unitMI i)

def nextT (q : ℕ) (i : Fin n) : RowT n q T →+ RowT n q T :=
  Finsupp.mapRange.addMonoidHom (total q i).toLinearMap.toAddMonoidHom +
    Finsupp.mapDomain.addMonoidHom (incT i)

lemma nextT_apply (i : Fin n) (w : RowT n q T) :
    nextT q i w = Finsupp.mapRange (total q i) (map_zero _) w +
      Finsupp.mapDomain (incT i) w := rfl

lemma nextT_product (q : ℕ) (i : Fin n) (c : RingX n q) (w : RowT n q T) :
    nextT q i (c • w) = rationalTotal q i c • w + c • nextT q i w := by
  rw [nextT_apply, nextT_apply, Finsupp.mapDomain_smul, smul_add, ← add_assoc]
  congr 1
  apply Finsupp.ext
  intro s
  simp only [Finsupp.mapRange_apply, FunLike.coe_smul, Pi.smul_apply, FunLike.coe_add,
    Pi.add_apply, smul_eq_mul, rationalTotal, Derivation.restrictScalars_apply, Derivation.leibniz]
  rw [add_comm, mul_comm (w s)]

lemma nextT_single (i : Fin n) (w : RingX n q) (s : SlotT n T) :
    nextT q i (Finsupp.single s w) =
      Finsupp.single s (total q i w) + Finsupp.single (incT i s) w := by
  rw [nextT_apply, Finsupp.mapRange_single, Finsupp.mapDomain_single]

def wordDT (q : ℕ) : List (Fin n) → RowT n q T →+ RowT n q T
  | [] => AddMonoidHom.id _
  | i :: l => (wordDT q l).comp (nextT q i)

lemma wordDT_append (i : Fin n) (l : List (Fin n)) (w : RowT n q T) :
    nextT q i (wordDT q l w) = wordDT q (l ++ [i]) w := by
  induction l generalizing w with
  | nil => rfl
  | cons j l ih => exact ih (nextT q j w)

def valueRowT (q : ℕ) (t : T) : RowT n q T := Finsupp.single (t, 0) 1

def wordsT (n q : ℕ) (F : Fin q → RowT n q T) : Set (RowT n q T) :=
  {w | ∃ r l, w = wordDT q l (F r)}

def equationsT (F : Fin q → RowT n q T) : Submodule (RingX n q) (RowT n q T) :=
  Submodule.span _ (wordsT n q F)

theorem wordT_mem (F : Fin q → RowT n q T) (r : Fin q) (l : List (Fin n)) :
    wordDT q l (F r) ∈ equationsT F :=
  Submodule.subset_span ⟨r, l, rfl⟩

theorem equationsT_closed (F : Fin q → RowT n q T) (i : Fin n) (w : RowT n q T)
    (hw : w ∈ equationsT F) : nextT q i w ∈ equationsT F := by
  unfold equationsT at hw
  induction hw using Submodule.span_induction with
  | mem w h =>
    obtain ⟨r, l, rfl⟩ := h
    rw [wordDT_append]
    exact wordT_mem F r _
  | zero => simp
  | add v w _ _ hv hw =>
    rw [map_add]
    exact (equationsT F).add_mem hv hw
  | smul a v _ ih =>
    rw [nextT_product]
    exact (equationsT F).add_mem ((equationsT F).smul_mem _ ‹_›) ((equationsT F).smul_mem _ ih)

def idealT (F : Fin q → RowT n q T) : Ideal (RingX n q) :=
  Gromov.multipliers (equationsT F) (valueRowT q)

def testT (q : ℕ) (u : SlotT n T → ℝ) : RowT n q T →ₗ[RingX n q] RingX n q :=
  Finsupp.linearCombination _ (fun s => MvPolynomial.C (u s))

lemma testT_single (u : SlotT n T → ℝ) (s : SlotT n T) (f : RingX n q) :
    testT q u (Finsupp.single s f) = f * C (u s) := by
  rw [testT, Finsupp.linearCombination_single, smul_eq_mul]

lemma rowT_ext {v w : RowT n q T} (h : ∀ Z u, atJet Z (testT q u v) = atJet Z (testT q u w)) :
    v = w := by
  classical
  apply Finsupp.ext
  intro s
  apply MvPolynomial.funext
  intro z
  let Z : Jet n (Fin q) ℝ := fun r a => z (r, a)
  let u : SlotT n T → ℝ := Pi.single s 1
  have hu (v : RowT n q T) : testT q u v = v s := by
    have e : (fun t => (C (u t) : RingX n q)) = Pi.single s 1 := by
      funext t
      by_cases ht : t = s <;> simp [u, ht]
    rw [testT, e, Finsupp.linearCombination_single_index, smul_eq_mul, mul_one]
  have eq := h Z u
  rw [hu, hu] at eq
  exact eq

end FreeModule

/-! ### 2. Generic Formal Transpose & Universal Plan Execution -/

section Transpose

variable {n q : ℕ} {T : Type} [DecidableEq T] {S : Type} [CommRing S] [Algebra ℝ S]

def adjT (P : Realization n q S) (s : T) (h : S) : RowT n q T →+ S :=
  Finsupp.liftAddHom fun t =>
    if t.1 = s then
      (P.signed t.2).comp ((AddMonoidHom.mulRight h).comp P.ev.toRingHom.toAddMonoidHom)
    else 0

lemma adjT_single (P : Realization n q S) (s : T) (h : S) (t : SlotT n T) (f : RingX n q) :
    adjT P s h (Finsupp.single t f) =
      if t.1 = s then P.signed t.2 (P.ev f * h) else 0 := by
  rw [adjT, Finsupp.liftAddHom_apply_single]
  split <;> rfl

lemma adjT_scale (P : Realization n q S) (s : T) (h : S) (w : RowT n q T) (f : RingX n q) :
    adjT P s h (f • w) = adjT P s (P.ev f * h) w := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => rw [smul_add, map_add, map_add, hu, hv]
  | single t x =>
    rw [Finsupp.smul_single, adjT_single, adjT_single, smul_eq_mul, map_mul P.ev f x]
    rw [mul_comm (P.ev f), mul_assoc]

theorem adjT_next (P : Realization n q S) (s : T) (h : S) (w : RowT n q T) (i : Fin n) :
    adjT P s h (nextT q i w) = adjT P s (-P.D i h) w := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | single t f =>
    rw [nextT_single, map_add, adjT_single, adjT_single, adjT_single]
    simp only [incT]
    by_cases he : t.1 = s
    · simp only [he, ↓reduceIte, P.signed_next, Derivation.leibniz, smul_eq_mul,
        P.chain, map_add, mul_neg, map_neg]
      rw [mul_comm h]
      abel
    · simp [he]

lemma adjT_word (P : Realization n q S) (s : T) (h : S) (w : RowT n q T) (l : List (Fin n)) :
    adjT P s h (wordDT q l w) = adjT P s (P.minus l h) w := by
  induction l generalizing w with
  | nil => rfl
  | cons i l ih =>
    change adjT P s h (wordDT q l (nextT q i w)) = _
    rw [ih, adjT_next, P.minus_cons]

lemma adjT_value (P : Realization n q S) (s t : T) (h : S) (f : RingX n q) :
    adjT P s h (f • valueRowT q t) = if t = s then P.ev f * h else 0 := by
  simp [valueRowT, adjT_single]

def formalT (F : Fin q → RowT n q T) : Plan n q → RowT n q T
  | .zero => 0
  | .add a b => formalT F a + formalT F b
  | .scale f a => f • formalT F a
  | .word r l => wordDT q l (F r)

omit [DecidableEq T] in
theorem representsT (F : Fin q → RowT n q T) (w : RowT n q T) (hw : w ∈ equationsT F) :
    ∃ a : Plan n q, formalT F a = w := by
  unfold equationsT at hw
  induction hw using Submodule.span_induction with
  | mem w hw => obtain ⟨r, l, rfl⟩ := hw; exact ⟨.word r l, rfl⟩
  | zero => exact ⟨.zero, rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy
    exact ⟨.add a b, rfl⟩
  | smul f x _ hx =>
    obtain ⟨a, rfl⟩ := hx
    exact ⟨.scale f a, rfl⟩

def InvertsT (F : Fin q → RowT n q T) (A : T → Plan n q) (b : RingX n q) : Prop :=
  ∀ s, formalT F (A s) = b • valueRowT q s

omit [DecidableEq T] in
theorem of_multiplierT {F : Fin q → RowT n q T} {b : RingX n q} (hb : b ∈ idealT F) :
    ∃ A : T → Plan n q, InvertsT F A b := by
  choose A hA using fun s => representsT F (b • valueRowT q s) (hb s)
  exact ⟨A, hA⟩

theorem apply_linT (P : Realization n q S) (F : Fin q → RowT n q T)
    (linOp : T → (Fin q → S) →+ S)
    (hF : ∀ s h r, adjT P s h (F r) = linOp s (Pi.single r (-h)))
    (a : Plan n q) (s : T) (h : S) :
    linOp s (Plan.run P a h) = adjT P s h (formalT F a) := by
  induction a generalizing h with
  | zero => simp [Plan.run, formalT]
  | add a b ha hb => rw [Plan.run, formalT, map_add, map_add, ha, hb]
  | scale f a ha => rw [Plan.run, formalT, ha, adjT_scale]
  | word r l => rw [Plan.run, formalT, adjT_word, hF]

def solveT [Fintype T] (P : Realization n q S) (A : T → Plan n q) (c : S)
    (h : T → S) : Fin q → S :=
  ∑ t, Plan.run P (A t) (c * h t)

theorem right_inverseT [Fintype T] (P : Realization n q S) (F : Fin q → RowT n q T)
    (linOp : T → (Fin q → S) →+ S)
    (hF : ∀ s h r, adjT P s h (F r) = linOp s (Pi.single r (-h)))
    (A : T → Plan n q) (b : RingX n q) (hA : InvertsT F A b)
    (c : S) (hc : P.ev b * c = 1) (h : T → S) (s : T) :
    linOp s (solveT P A c h) = h s := by
  simp only [solveT, map_sum, apply_linT P F linOp hF, hA _, adjT_value, ← mul_assoc, hc, one_mul]
  simp

end Transpose

/-! ### 3. Compilation of Generic `Plan` to Smooth Finite-Jet Continuous Linear Maps -/

inductive ExprT (n q : ℕ) (T : Type) where
  | zero
  | entry (t : T) (l : List (Fin n))
  | add (a b : ExprT n q T)
  | neg (a : ExprT n q T)
  | scale (f : RingX n q) (a : ExprT n q T)
  | divide (a : ExprT n q T)

namespace ExprT

variable {n q : ℕ} {T : Type}

def diffT (b : RingX n q) (i : Fin n) : ExprT n q T → ExprT n q T
  | .zero => .zero
  | .entry t l => .entry t (i :: l)
  | .add a c => .add (diffT b i a) (diffT b i c)
  | .neg a => .neg (diffT b i a)
  | .scale f a => .add (.scale (total q i f) a) (.scale f (diffT b i a))
  | .divide a => .divide (.add (diffT b i a) (.neg (.divide (.scale (total q i b) a))))

def transferT (b : RingX n q) (a : ExprT n q T) : List (Fin n) → ExprT n q T
  | [] => a
  | i :: l => .neg (diffT b i (transferT b a l))

def expandT (b : RingX n q) (r : Fin q) : Plan n q → ExprT n q T → ExprT n q T
  | .zero, _ => .zero
  | .add v w, a => .add (expandT b r v a) (expandT b r w a)
  | .scale f v, a => expandT b r v (.scale f a)
  | .word s l, a => if r = s then .neg (transferT b a l) else .zero

def compileT (A : T → Plan n q) (b : RingX n q) (r : Fin q) (t : T) : ExprT n q T :=
  expandT b r (A t) (.divide (.entry t []))

def depthT : ExprT n q T → ℕ
  | .zero => 0
  | .entry _ l => l.length
  | .add a d => max (depthT a) (depthT d)
  | .neg a => depthT a
  | .scale f a => max (Expr.weight f) (depthT a)
  | .divide a => depthT a

def budgetT [Fintype T] (A : T → Plan n q) (b : RingX n q) : ℕ :=
  max (Expr.weight b) (Finset.univ.sup fun r => Finset.univ.sup fun t => depthT (compileT A b r t))

lemma depthT_le [Fintype T] (A : T → Plan n q) (b : RingX n q) (r : Fin q) (t : T) :
    depthT (compileT A b r t) ≤ budgetT A b := by
  refine le_trans ?_ (le_max_right _ _)
  exact (Finset.le_sup (f := fun s => depthT (compileT A b r s)) (Finset.mem_univ t)).trans
    (Finset.le_sup (f := fun j => Finset.univ.sup fun s => depthT (compileT A b j s))
      (Finset.mem_univ r))

section Eval

variable {S : Type} [CommRing S] [Algebra ℝ S] (P : Realization n q S)

def evalT (c : S) (h : T → S) : ExprT n q T → S
  | .zero => 0
  | .entry t l => Expr.readInput P (h t) l
  | .add a d => evalT c h a + evalT c h d
  | .neg a => -evalT c h a
  | .scale f a => P.ev f * evalT c h a
  | .divide a => c * evalT c h a

variable (b : RingX n q) (c : S) (hc : P.ev b * c = 1) (h : T → S)

include hc

theorem evalT_diff (i : Fin n) (a : ExprT n q T) :
    evalT P c h (diffT b i a) = P.D i (evalT P c h a) := by
  induction a with
  | zero => simp [diffT, evalT]
  | entry => rfl
  | add a d ha hd => simp [diffT, evalT, ha, hd]
  | neg a ha => simp [diffT, evalT, ha]
  | scale f a ha =>
    simp only [diffT, evalT, ha, Derivation.leibniz, smul_eq_mul, P.chain]
    ring
  | divide a ha =>
    simp only [diffT, evalT, ha, Derivation.leibniz, smul_eq_mul, Expr.reciprocal P b c hc]
    ring

lemma evalT_transfer (a : ExprT n q T) (l : List (Fin n)) :
    evalT P c h (transferT b a l) = P.minus l (evalT P c h a) := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [transferT, evalT, evalT_diff P b c hc, ih, Realization.minus_cons]

theorem evalT_expand (r : Fin q) (v : Plan n q) (a : ExprT n q T) :
    evalT P c h (expandT b r v a) = Plan.run P v (evalT P c h a) r := by
  induction v generalizing a with
  | zero => rfl
  | add v w hv hw => simp [expandT, evalT, Plan.run, hv, hw]
  | scale f v hv => exact hv (.scale f a)
  | word s l =>
    by_cases hr : r = s
    · subst r
      simp [expandT, evalT, Plan.run, evalT_transfer P b c hc]
    · simp [expandT, evalT, Plan.run, hr]

theorem evalT_compile [Fintype T] (A : T → Plan n q) (r : Fin q) :
    (∑ t, evalT P c h (compileT A b r t)) = solveT P A c h r := by
  simp only [compileT, evalT_expand P b c hc, evalT, Expr.readInput, solveT, Finset.sum_apply]

end Eval

section Rule

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

abbrev DataT (n : ℕ) (T : Type) (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] :=
  T → List (Fin n) → F →L[ℝ] ℝ

def ruleT (z : Index n q → ℝ) (H : DataT n T F) (c : ℝ) : ExprT n q T → F →L[ℝ] ℝ
  | .zero => 0
  | .entry t l => H t l
  | .add a d => ruleT z H c a + ruleT z H c d
  | .neg a => -ruleT z H c a
  | .scale f a => aeval z f • ruleT z H c a
  | .divide a => c • ruleT z H c a

def componentT [Fintype T] (A : T → Plan n q) (b : RingX n q) (r : Fin q)
    (z : Index n q → ℝ) (H : DataT n T F) : F →L[ℝ] ℝ :=
  ∑ t, ruleT z H (aeval z b)⁻¹ (compileT A b r t)

theorem ruleT_smooth {z : E → Index n q → ℝ} {H : E → DataT n T F} {c : E → ℝ} {x : E}
    (hz : ∀ t, ContDiffAt ℝ ∞ (fun w => z w t) x)
    (hh : ∀ t l, ContDiffAt ℝ ∞ (fun w => H w t l) x)
    (hc : ContDiffAt ℝ ∞ c x) (a : ExprT n q T) :
    ContDiffAt ℝ ∞ (fun w => ruleT (z w) (H w) (c w) a) x := by
  induction a with
  | zero => exact contDiffAt_const
  | entry t l => exact hh t l
  | add a d ha hd => exact ha.add hd
  | neg a ha => exact ha.neg
  | scale f a ha => exact (Expr.polynomial_smooth hz f).smul ha
  | divide a ha => exact hc.smul ha

theorem componentT_smooth [Fintype T] {z : E → Index n q → ℝ} {H : E → DataT n T F} {x : E}
    (hz : ∀ t, ContDiffAt ℝ ∞ (fun w => z w t) x)
    (hh : ∀ t l, ContDiffAt ℝ ∞ (fun w => H w t l) x)
    (A : T → Plan n q) (b : RingX n q) (hb : aeval (z x) b ≠ 0) (r : Fin q) :
    ContDiffAt ℝ ∞ (fun w => componentT A b r (z w) (H w)) x := by
  unfold componentT
  exact ContDiffAt.sum fun t _ => ruleT_smooth hz hh ((Expr.polynomial_smooth hz b).inv hb) _

def ReadsDataT {O : Set (Space n)} {p : O} (k : ℕ) (h : T → Fn p) (x : O)
    (H : DataT n T F) (v : F) : Prop :=
  ∀ t l, l.length ≤ k → H t l v = iterD p l (h t).val x

theorem apply_ruleT {O : Set (Space n)} {p : O} {k : ℕ} (hO : IsOpen O)
    {Z : Fields p q} {x : O} {z : Index n q → ℝ}
    {h : T → Fn p} {H : DataT n T F} {v : F}
    (hz : Expr.Reads k Z x z) (hh : ReadsDataT k h x H v) (c : Fn p)
    (a : ExprT n q T) (ha : depthT a ≤ k) :
    ruleT z H (c.val x) a v = (evalT (Expr.fieldModel hO Z) c h a).val x := by
  induction a with
  | zero => rfl
  | entry t l =>
    rw [ruleT, evalT, Expr.read_input]
    exact hh t l ha
  | add a d h₁ h₂ =>
    exact congrArg₂ (· + ·) (h₁ (max_le_iff.mp ha).1) (h₂ (max_le_iff.mp ha).2)
  | neg a h₁ => exact congrArg Neg.neg (h₁ ha)
  | scale f a h₁ =>
    have e := (Expr.read_weight hz (max_le_iff.mp ha).1).trans (Expr.field_eval hO Z f x).symm
    exact congrArg₂ (· * ·) e (h₁ (max_le_iff.mp ha).2)
  | divide a h₁ => exact congrArg (c.val x * ·) (h₁ ha)

lemma apply_componentT [Fintype T] {O : Set (Space n)} {p : O} {k : ℕ} (hO : IsOpen O)
    {Z : Fields p q} {x : O} {z : Index n q → ℝ}
    {h : T → Fn p} {H : DataT n T F} {v : F}
    (hz : Expr.Reads k Z x z) (hh : ReadsDataT k h x H v)
    (A : T → Plan n q) (b : RingX n q) (hk : budgetT A b ≤ k)
    (c : Fn p) (hc : (Expr.fieldModel hO Z).ev b * c = 1) (r : Fin q) :
    componentT A b r z H v = (solveT (Expr.fieldModel hO Z) A c h r).val x := by
  have he : aeval z b = ((Expr.fieldModel hO Z).ev b).val x :=
    (Expr.read_weight hz ((le_max_left _ _).trans hk)).trans (Expr.field_eval hO Z b x).symm
  have hc' : (aeval z b)⁻¹ = c.val x := by
    rw [he]
    exact inv_eq_of_mul_eq_one_right (congrArg (fun w : Fn p => w.val x) hc)
  let e := fun t => evalT (Expr.fieldModel hO Z) c h (compileT A b r t)
  rw [← evalT_compile (Expr.fieldModel hO Z) b c hc, componentT, hc']
  change ContinuousLinearMap.apply ℝ ℝ v (∑ t, ruleT z H (c.val x) (compileT A b r t)) = _
  rw [map_sum]
  change _ = (smoothRing p).val (∑ t, e t) x
  rw [map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun t _ => apply_ruleT hO hz hh c _ ((depthT_le A b r t).trans hk)

end Rule
end ExprT

/-! ### 4. Constructing a `GenMachine` Directly from `(A : T → Plan n q, b : RingX n q)` -/

section MachineBuilder

variable {n q r₀ : ℕ} {T W : Type}
  [NormedAddCommGroup W] [NormedSpace ℝ W]

def targetDataT (k : ℕ) (slotW : T → (W →L[ℝ] ℝ)) : ExprT.DataT n T (Tower n k W) :=
  fun t l => (slotW t).comp (probe k l)

def inputsT {O : Set (R n)} (hO : IsOpen O) (p : O) (slotW : T → (W →L[ℝ] ℝ))
    {h : R n → W} (hh : OnPatch O h) : T → Fn p :=
  fun t => ⟨fun y => slotW t (h y.val), restrict_smooth hO p
    (fun x => (slotW t).contDiff.contDiffAt.comp _ (hh x))⟩

lemma target_readsT {O : Set (R n)} (hO : IsOpen O) (p x : O) (slotW : T → (W →L[ℝ] ℝ))
    {h : R n → W} (hh : OnPatch O h) (k : ℕ) :
    ExprT.ReadsDataT k (inputsT hO p slotW hh) x (targetDataT k slotW) (jet k h x.val) :=
  fun t l hl => probe_apply hO p hh (slotW t) l hl x

def recipeT [Fintype T] (A : T → Plan n q) (b : RingX n q) (k : ℕ) (slotW : T → (W →L[ℝ] ℝ))
    (z : Tower n k (R q)) : Lin (Tower n k W) (R q) :=
  ContinuousLinearMap.pi fun r =>
    ExprT.componentT A b r (gather k z) (targetDataT k slotW)

lemma recipeT_smooth [Fintype T] (A : T → Plan n q) (b : RingX n q) (k : ℕ)
    (slotW : T → (W →L[ℝ] ℝ)) :
    ContDiffOn ℝ ∞ (recipeT A b k slotW) {z : Tower n k (R q) | denom b k z ≠ 0} := by
  intro z hz
  let L : (Fin q → Tower n k W →L[ℝ] ℝ) ≃L[ℝ] (Tower n k W →L[ℝ] R q) :=
    ContinuousLinearMap.piEquivL ℝ (Tower n k W) (fun _ : Fin q => ℝ)
  let c : Tower n k (R q) → Fin q → (Tower n k W →L[ℝ] ℝ) :=
    fun w r => ExprT.componentT A b r (gather k w) (targetDataT k slotW)
  have hc : ContDiffAt ℝ ∞ c z := by
    refine contDiffAt_pi.mpr fun r => ?_
    exact ExprT.componentT_smooth (z := gather k) (H := fun _ => targetDataT k slotW)
      (fun t => (gather_smooth k t).contDiffAt) (fun _ _ => contDiffAt_const) A b hz r
  have hL : ContDiff ℝ ∞ (fun w : Fin q → Tower n k W →L[ℝ] ℝ => L w) :=
    ContinuousLinearEquiv.contDiff (𝕜 := ℝ) (E := Fin q → Tower n k W →L[ℝ] ℝ)
      (F := Tower n k W →L[ℝ] R q) L
  exact (hL.contDiffAt.comp (f := c) z hc).contDiffWithinAt

/-- Build a `GenMachine Op k` on `{z | denom b k z ≠ 0}` from any universal multiplier
inversion plan `InvertsT F A b` and a local bridge relating `Op.lin` to `adjT` on `Fn p`. -/
def machineOfPlanT [Fintype T] [DecidableEq T] [FiniteDimensional ℝ W]
    (Op : NonlinearOp n q r₀ W) (slotW : T → (W →L[ℝ] ℝ))
    (F : Fin q → RowT n q T) (A : T → Plan n q) (b : RingX n q)
    (k : ℕ) (hk : ExprT.budgetT A b ≤ k)
    (hA : InvertsT F A b)
    (hvalid : ∀ u v : W, Op.Valid u → Op.Valid v → (∀ t, slotW t u = slotW t v) → u = v)
    (hvar_valid : ∀ {X V : R n → R q} {x : R n}, Reg X x → Reg V x → Op.Valid (Op.variation X V x))
    (hlin : ∀ {O : Set (R n)} (hO : IsOpen O) (p : O)
      (X V : R n → R q) (hX : OnPatch O X) (hV : OnPatch O V),
      ∃ linOp : T → (Fin q → Fn p) →+ Fn p,
        (∀ s h r, adjT (Expr.fieldModel hO (fields hO p hX)) s h (F r) =
          linOp s (Pi.single r (-h))) ∧
        (∀ s, (linOp s (fields hO p hV)).val p = slotW s (Op.variation X V p.val))) :
    GenMachine Op k where
  domain := {z : Tower n k (R q) | denom b k z ≠ 0}
  coeff := recipeT A b k slotW
  isOpen := isOpen_ne_fun (denom_smooth b k).continuous continuous_const
  regular := recipeT_smooth A b k slotW
  solves := by
    intro X h x hX hdom hh hval
    have hdom_open : IsOpen {z : Tower n k (R q) | denom b k z ≠ 0} :=
      isOpen_ne_fun (denom_smooth b k).continuous continuous_const
    have hdom_ev : ∀ᶠ y in 𝓝 x, denom b k (jet k X y) ≠ 0 :=
      (jet_smooth hX.atPt k).continuousAt (hdom_open.mem_nhds hdom)
    obtain ⟨O, hOsub, hO, hxO⟩ := _root_.mem_nhds_iff.mp (((hX.and hh).and hval).and hdom_ev)
    let p : O := ⟨x, hxO⟩
    have hXO : OnPatch O X := fun y => (hOsub y.property).1.1.1
    have hHO : OnPatch O h := fun y => (hOsub y.property).1.1.2
    have hdomO : ∀ y : O, denom b k (jet k X y.val) ≠ 0 := fun y => (hOsub y.property).2
    have hclear : Clear b (fields hO p hXO) :=
      (fits_iff hO p hXO b ((le_max_left _ _).trans hk)).mp (fun y hy => hdomO ⟨y, hy⟩)
    let V : R n → R q := fun y => recipeT A b k slotW (jet k X y) (jet k h y)
    have hVO : OnPatch O V := fun y => by
      have hrec := (recipeT_smooth A b k slotW).contDiffAt (hdom_open.mem_nhds (hdomO y))
      exact (hrec.comp y.val (jet_smooth (hXO y) k)).clm_apply (jet_smooth (hHO y) k)
    obtain ⟨c, hc⟩ := RealChart.reciprocal hO (underlying (fields hO p hXO))
      (fun r => (fields hO p hXO r).property) b hclear
    have hVeq : fields hO p hVO = solveT (Expr.fieldModel hO (fields hO p hXO)) A c
        (inputsT hO p slotW hHO) := by
      funext r
      apply Subtype.ext
      funext y
      change V y.val r = _
      change ExprT.componentT A b r (gather k (jet k X y.val)) (targetDataT k slotW)
        (jet k h y.val) = _
      exact ExprT.apply_componentT hO (gather_reads hO p y hXO k)
        (target_readsT hO p y slotW hHO k) A b hk c hc r
    obtain ⟨linOp, hFop, hmatch⟩ := hlin hO p X V hXO hVO
    have hVreg : Reg V x := by
      filter_upwards [hO.eventually_mem hxO] with y hy
      exact hVO ⟨y, hy⟩
    apply hvalid _ _ (hvar_valid hX hVreg) (hOsub hxO).1.2
    intro s
    rw [← hmatch s, hVeq]
    have hrinv := right_inverseT (Expr.fieldModel hO (fields hO p hXO)) F linOp hFop A b hA c hc
      (inputsT hO p slotW hHO) s
    exact congrArg (fun f : Fn p => f.val p) hrinv

end MachineBuilder

/-! ### 5. Global Strong Whitney Open-Density on `ℝ^n` from `Curved.Poly.Cover` -/

section GlobalWhitney

variable {n q k : ℕ}

lemma chart_eq_refl (c : Chart n (R n)) : c.val = OpenPartialHomeomorph.refl (R n) := by
  have hc : c.val ∈ ({OpenPartialHomeomorph.refl (R n)} : Set (OpenPartialHomeomorph (R n) (R n))) :=
    c.property
  exact Set.mem_singleton_iff.mp hc

lemma smoothMap_iff_contDiff (X : R n → R q) : SmoothMap n X ↔ ContDiff ℝ ∞ X := by
  constructor
  · intro h
    have hc : OpenPartialHomeomorph.refl (R n) ∈ atlas (R n) (R n) := by simp [atlas]
    have h1 := h ⟨OpenPartialHomeomorph.refl (R n), hc⟩
    simpa [localMap, contDiffOn_univ] using h1
  · intro h c
    have hceq := chart_eq_refl c
    have hloc : localMap X c = X := by
      funext x
      simp [localMap, hceq]
    rw [hloc, hceq]
    exact h.contDiffOn

lemma admissible_eq_clear (C : Cover n (R n)) (b : RingX n q) (k : ℕ) :
    C.admissible b k = {X : R n → R q | ContDiff ℝ ∞ X ∧ ∀ x, denom b k (jet k X x) ≠ 0} := by
  ext X
  constructor
  · rintro ⟨hsm, hgood⟩
    refine ⟨(smoothMap_iff_contDiff X).mp hsm, fun x => ?_⟩
    obtain ⟨i, hi⟩ := C.covers x
    have hceq := chart_eq_refl (C.chart i)
    have hmem : x ∈ (C.chart i).val '' C.K i := by
      rw [hceq]
      exact ⟨x, interior_subset hi, rfl⟩
    have hg := hgood i x hmem
    have hloc : localMap X (C.chart i) = X := by
      funext y; simp [localMap, hceq]
    simpa [Gromov.Targets.domain, hloc] using hg
  · rintro ⟨hsm, hne⟩
    refine ⟨(smoothMap_iff_contDiff X).mpr hsm, fun i y _ => ?_⟩
    have hceq := chart_eq_refl (C.chart i)
    have hloc : localMap X (C.chart i) = X := by
      funext z; simp [localMap, hceq]
    simpa [Gromov.Targets.domain, hloc] using hne y

/-- Any polynomial `b : RingX n q` with a finite regular codimension-(n+1) cover
`Curved.Poly.Cover S G b` defines a strong Whitney open and dense set of smooth maps `ℝ^n → ℝ^q`. -/
theorem strongGeneric_of_cover {S : Finset (Index n q)} {G : Finset (RingX n q)}
    {b : RingX n q} (hne : S.Nonempty) (hb : Gromov.Curved.Poly.Cover S G b)
    (hk : Expr.weight b ≤ k) :
    StrongGeneric n q {X : R n → R q | ContDiff ℝ ∞ X ∧ ∀ x, denom b k (jet k X x) ≠ 0} := by
  obtain ⟨C⟩ := Cover.exists_cover n (R n)
  rw [← admissible_eq_clear C b k]
  refine ⟨fun X hX => (smoothMap_iff_contDiff X).mp hX.1, ?_, ?_⟩
  · intro X hX
    obtain ⟨w, hw⟩ := C.strong_open b k X hX
    exact ⟨w, fun Y hY hcl => hw Y ((smoothMap_iff_contDiff Y).mpr hY) hcl⟩
  · intro X hX w
    exact Gromov.Curved.Poly.strong_dense C hne hb hk X ((smoothMap_iff_contDiff X).mpr hX) w

end GlobalWhitney

/-! ### 6. Local Open-Density Around Any Point `x₀ ∈ ℝ^n` for Any Nonzero Polynomial `b ≠ 0` -/

section PointDensity

variable {n q k : ℕ}

lemma polynomial_nonzero_near_zero (P : Polynomial ℝ) (hP : P ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : ℝ, 0 < t ∧ t < δ ∧ P.eval t ≠ 0 := by
  by_contra h
  push Not at h
  have hinf : (Set.Ioo (0 : ℝ) δ).Infinite := Set.Ioo_infinite hδ
  have hsub : Set.Ioo (0 : ℝ) δ ⊆ (P.roots.toFinset : Set ℝ) := by
    intro t ht
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP]
    exact h t ht.1 ht.2
  exact hinf ((P.roots.toFinset.finite_toSet).subset hsub)

/-- For any nonzero polynomial `b : RingX n q`, any `k ≥ Expr.weight b`, and any base point
`x₀ : R n`, the set of smooth maps `X : ℝ^n → ℝ^q` with `denom b k (jet k X x₀) ≠ 0` is
open and dense in the strong Whitney topology on `ℝ^n`. -/
theorem strongGeneric_nonzero_at {b : RingX n q} (hb : b ≠ 0) (hk : Expr.weight b ≤ k)
    (x₀ : R n) :
    StrongGeneric n q {X : R n → R q | ContDiff ℝ ∞ X ∧ denom b k (jet k X x₀) ≠ 0} := by
  classical
  refine ⟨fun _ hX => hX.1, ?_, ?_⟩
  · -- Openness in the strong Whitney topology using a singleton-support window at `x₀`.
    intro X ⟨hX, hne⟩
    have hopen : IsOpen {z : Tower n k (R q) | denom b k z ≠ 0} :=
      isOpen_ne_fun (denom_smooth b k).continuous continuous_const
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen (jet k X x₀) hne
    let c₀ : Chart n (R n) := ⟨OpenPartialHomeomorph.refl (R n), by simp [atlas]⟩
    let K : ℕ → Set (R n) := fun i => if i = 0 then {x₀} else ∅
    have hKcomp : ∀ i, IsCompact (K i) := fun i => by
      by_cases hi : i = 0 <;> simp [K, hi]
    have hKin : ∀ i, K i ⊆ c₀.val.source := fun i _ _ => Set.mem_univ _
    have hKlf : LocallyFinite K := fun y =>
      ⟨Set.univ, Filter.univ_mem, (Set.finite_singleton 0).subset fun i hi => by
        obtain ⟨z, hz, _⟩ := hi
        by_cases h0 : i = 0
        · exact h0
        · simp [K, h0] at hz⟩
    let w : Window n (R n) := ⟨k, fun _ => c₀, K, hKcomp, hKin, hKlf, fun _ => ε, fun _ => hε⟩
    refine ⟨w, fun Y hY hcl => ⟨hY, ?_⟩⟩
    have h0 := hcl 0 x₀ (by simp [w, K])
    have hlocX : localMap X c₀ = X := funext fun _ => rfl
    have hlocY : localMap Y c₀ = Y := funext fun _ => rfl
    rw [hlocX, hlocY] at h0
    change denom b k (jet k Y x₀) ≠ 0
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
    exact h0
  · -- Density in the strong Whitney topology via monomial jet matching + compact cutoff.
    intro X hX w
    have hO : IsOpen (Set.univ : Set (R n)) := isOpen_univ
    let p : (Set.univ : Set (R n)) := ⟨x₀, Set.mem_univ _⟩
    have hz_ex : ∃ z : Index n q → ℝ, MvPolynomial.aeval z b ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hb
      exact MvPolynomial.funext fun z => by simpa [MvPolynomial.aeval_def] using hall z
    obtain ⟨z, hz⟩ := hz_ex
    let S : Finset (Index n q) := b.vars
    choose Ym hYm using fun t : ↥S => monomial hO p t.val
    let Dlin : Params ↥S →ₗ[ℝ] Params ↥S :=
      LinearMap.pi fun t => (sample hO p p t.val).comp (vary Ym)
    have hDeq (v : Params ↥S) (t : ↥S) :
        Dlin v t = ∑ r : ↥S, v r * sample hO p p t.val (Ym r) := by
      change sample hO p p t.val (vary Ym v) = _
      simp [vary, Fintype.linearCombination_apply, map_sum]
    have hDinj : Function.Injective Dlin := by
      apply (injective_iff_map_eq_zero _).mpr
      intro v hv
      by_contra hn
      let B := Finset.univ.filter (fun r => v r ≠ 0)
      obtain ⟨t, ht, hmax⟩ := B.exists_max_image (fun r => deg r.val.2) (by
        obtain ⟨r, hr⟩ := Function.ne_iff.mp hn
        exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩⟩)
      have h := congrFun hv t
      rw [hDeq, Finset.sum_eq_single_of_mem t (Finset.mem_univ _)] at h
      · rw [hYm t p t.val le_rfl, ite_eq_left rfl, mul_one] at h
        exact (Finset.mem_filter.mp ht).2 h
      · intro r _ hr
        by_cases hvr : v r = 0
        · rw [hvr, zero_mul]
        · rw [hYm r p t.val (hmax r (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvr⟩)),
            ite_eq_right (fun e => hr (Subtype.ext e.symm)), mul_zero]
    have hXO : OnPatch Set.univ X := fun _ => hX.contDiffAt
    let Z : Fields p q := fields hO p hXO
    obtain ⟨v, hv⟩ := LinearMap.injective_iff_surjective.mp hDinj
      (fun t : ↥S => z t.val - sample hO p p t.val Z)
    let V0 : R n → R q := fun y r => (vary Ym v r).val ⟨y, Set.mem_univ _⟩
    have hV0 : ContDiff ℝ ∞ V0 := by
      refine contDiff_iff_contDiffAt.mpr fun y => contDiffAt_pi.mpr fun r => ?_
      have hsm := (vary Ym v r).property ⟨y, Set.mem_univ _⟩
      exact hsm.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => by simp [V0, retract])
    obtain ⟨C⟩ := Cover.exists_cover n (R n)
    obtain ⟨i₀, hi₀⟩ := C.covers x₀
    obtain ⟨χ, hχs, hχ1, hχ0⟩ := C.cutoff i₀
    have hχsmooth : ContDiff ℝ ∞ χ := by
      have hc : OpenPartialHomeomorph.refl (R n) ∈ atlas (R n) (R n) := by simp [atlas]
      have h1 := hχs ⟨OpenPartialHomeomorph.refl (R n), hc⟩
      exact contDiff_iff_contDiffAt.mpr fun y => h1 ⟨y, Set.mem_univ _⟩
    let V : R n → R q := fun y => χ y • V0 y
    have hVsmooth : ContDiff ℝ ∞ V := hχsmooth.smul hV0
    have hVoff : ∀ y ∉ C.L i₀, V y = 0 := fun y hy => by simp [V, hχ0 y hy]
    let fam : Fin 1 → R n → R q := fun _ => V
    have hwc := window_control (ι := Fin 1) ((smoothMap_iff_contDiff X).mpr hX)
      ((smoothMap_iff_contDiff X).mpr hX) (Y := fam)
      (fun _ => (smoothMap_iff_contDiff V).mpr hVsmooth)
      w (fun i _ _ => by simpa using w.pos i) (C.large i₀) (C.large i₀).isClosed (fun _ => hVoff)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hwc
    let xj : Index n q → ℝ := gather k (jet k X x₀)
    let vj : Index n q → ℝ := gather k (jet k V x₀)
    let P : Polynomial ℝ :=
      MvPolynomial.aeval (fun t : Index n q => Polynomial.C (xj t) + Polynomial.C (vj t) * Polynomial.X) b
    have hPeval (s : ℝ) : P.eval s = denom b k (jet k (X + s • V) x₀) := by
      have hgather (t : Index n q) : gather k (jet k (X + s • V) x₀) t = xj t + vj t * s := by
        have hadd : jet k (X + s • V) x₀ = jet k X x₀ + s • jet k V x₀ := by
          funext m
          change iteratedFDeriv ℝ m.val (X + fun y => s • V y) x₀ =
            iteratedFDeriv ℝ m.val X x₀ + s • iteratedFDeriv ℝ m.val V x₀
          rw [iteratedFDeriv_add_apply (hX.contDiffAt.of_le (by simp))
            ((hVsmooth.const_smul s).contDiffAt.of_le (by simp))]
          congr 1
          exact iteratedFDeriv_const_smul_apply (R := ℝ) (a := s) (f := V) (hVsmooth.contDiffAt.of_le (by simp))
        simp only [gather, xj, vj, hadd, map_add, map_smul, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, mul_comm]
      have hcomp : (Polynomial.evalRingHom s).comp
          (MvPolynomial.aeval (R := ℝ) (fun t : Index n q => Polynomial.C (xj t) + Polynomial.C (vj t) * Polynomial.X)).toRingHom =
          (MvPolynomial.aeval (R := ℝ) (fun t : Index n q => xj t + vj t * s)).toRingHom := by
        apply MvPolynomial.ringHom_ext
        · intro r; simp
        · intro t; simp
      have h1 : P.eval s = MvPolynomial.aeval (fun t => xj t + vj t * s) b := by
        have := RingHom.congr_fun hcomp b
        simpa [P] using this
      rw [h1]
      unfold denom
      congr 2
      funext t
      exact (hgather t).symm
    have hP1 : P.eval 1 = MvPolynomial.aeval z b := by
      rw [hPeval 1, one_smul]
      have hV_eq_V0 : V =ᶠ[𝓝 x₀] V0 := by
        filter_upwards [hχ1 x₀ (interior_subset hi₀)] with y hy
        simp [V, hy]
      have hjetV : jet k V x₀ = jet k V0 x₀ := by
        funext m
        exact (hV_eq_V0.iteratedFDeriv ℝ m.val).eq_of_nhds
      have hVO0 : OnPatch Set.univ V0 := fun _ => hV0.contDiffAt
      have hX_reads := gather_reads hO p p hXO k
      have hV0_reads := gather_reads hO p p hVO0 k
      unfold denom
      apply MvPolynomial.eval₂Hom_congr' rfl _ rfl
      intro t ht _
      have htk : (word_exists t.2).choose.length ≤ k :=
        (Finset.le_sup (s := b.vars) (f := fun u : Index n q => (word_exists u.2).choose.length) ht).trans hk
      have hadd1 : jet k (X + V) x₀ = jet k X x₀ + jet k V0 x₀ := by
        rw [← hjetV]
        exact jet_add hX.contDiffAt hVsmooth.contDiffAt k
      have hgt : gather k (jet k (X + V) x₀) t =
          gather k (jet k X x₀) t + gather k (jet k V0 x₀) t := by
        simp [gather, hadd1]
      rw [hgt, hX_reads t htk, hV0_reads t htk]
      have hZ : lift p (Z t.1).val p t.2 = sample hO p p t Z := (sample_apply hO p t Z).symm
      have hV0_eq : fields hO p hVO0 = vary Ym v := by
        funext r
        apply Subtype.ext
        funext y
        rfl
      have hV0s : lift p (fields hO p hVO0 t.1).val p t.2 = sample hO p p t (vary Ym v) := by
        rw [hV0_eq, sample_apply]
      rw [hZ, hV0s]
      have hmatch := congrFun hv ⟨t, ht⟩
      change sample hO p p t (vary Ym v) = z t - sample hO p p t Z at hmatch
      linarith
    have hPne : P ≠ 0 := fun h0 => hz (by rw [← hP1, h0, Polynomial.eval_zero])
    obtain ⟨t, ht0, htd, hPt⟩ := polynomial_nonzero_near_zero P hPne hδ
    let u : Params (Fin 1) := fun _ => t
    have hu_mem : u ∈ Metric.ball (0 : Params (Fin 1)) δ := by
      rw [Metric.mem_ball, dist_zero_right]
      refine (pi_norm_lt_iff hδ).mpr fun _ => ?_
      simpa [u, Real.norm_eq_abs, abs_of_pos ht0] using htd
    have hcl : Close w (localMap X) (localMap (adjust X fam u)) := hball hu_mem
    have hadj : adjust X fam u = X + t • V := by
      funext y
      simp [adjust, fam, u]
    rw [hadj] at hcl
    exact ⟨X + t • V, ⟨hX.add (hVsmooth.const_smul t), by rwa [← hPeval t]⟩, hcl⟩

end PointDensity

end HigherOrderPDE.Engine
end
