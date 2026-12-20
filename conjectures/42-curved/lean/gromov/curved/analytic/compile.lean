module

public import gromov.curved.analytic.recipe

@[expose] public section

/-! Assembly of the finite expression. Compilation is independent of
the source patch and of the map and tensor being differentiated. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Conormal.Analytic
open Gromov.Jets Gromov.Jets.RealChart Gromov.Curved.FreeMap

variable {n q k : ℕ} {x : R q} {m : R q → Mat q} {O : Set (R n)} {F : R n → R q}

open Gromov.Curved.Conormal.Extension MvPolynomial
open Ambient (Stream Same stream same_jet)

open Ambient (Model instanceModel)
variable {S : Type} [CommRing S] [Algebra ℝ S] (P : Model n q S) (χ : Poly n x →+* S)
  (g : SymSlot n → S) {b : Poly n x} {c : S} {G : Coefficients q (Smooth x)}
  (hD : ∀ i f, P.base.D i (χ f) = χ (source G i f))
open Expr

abbrev Program (n : ℕ) {q : ℕ} (x : R q) := Fin q → Expr n x

def execute (c : S) (Y : Program n x) : Fin q → S := fun r => applyExpr P χ g c (Y r)

def oneRow (G : Coefficients q (Smooth x)) (b : Poly n x) (h : Expr n x) :
    Extension.Formula n q (Poly n x) → Program n x
  | [] => fun _ => zero
  | (r,l,a)::L => fun i =>
    plus (if i = r then negative (signed G b l (scale a h)) else zero)
      (oneRow G b h L i)

include hD in
lemma oneRow_eq (hc : χ b * c = 1) (h : Expr n x) (F : Extension.Formula n q (Poly n x)) :
    execute P χ g c (oneRow G b h F) = Extension.run P χ (applyExpr P χ g c h) F := by
  induction F with
  | nil => rfl
  | cons a F ih =>
    obtain ⟨r,l,a⟩ := a
    rw [Extension.run,← ih]
    funext i
    rw [execute,oneRow,applyExpr,Pi.add_apply,Pi.single_apply]
    by_cases hi : i = r
    · subst i; rw [ite_eq_left rfl,ite_eq_left rfl,minusExpr,read_signed P χ g hD hc]
      rfl
    · simp [hi,applyExpr,execute]

def given (x : R q) (s : SymSlot n) : Expr n x :=
  scale (C (algebraMap ℝ (Smooth x) (Model.factor s)⁻¹)) (divide (datum s []))

def compile (G : Coefficients q (Smooth x)) (b : Poly n x)
    (Y : Extension.Inverse n q (Poly n x)) : Program n x :=
  fun i => (Finset.univ.toList.map fun s => oneRow G b (given x s) (Y s) i).foldr plus zero

include hD in
theorem compile_eq (hR : ∀ a : ℝ, χ (C (algebraMap ℝ (Smooth x) a)) = algebraMap ℝ S a)
    (hc : χ b * c = 1) (Y : Extension.Inverse n q (Poly n x)) :
    execute P χ g c (compile G b Y) = Extension.solve P χ Y c g := by
  funext r
  let V (s : SymSlot n) := oneRow G b (given x s) (Y s)
  have he (l : List (SymSlot n)) : applyExpr P χ g c ((l.map fun s => V s r).foldr plus zero) =
      (l.map fun s => execute P χ g c (V s) r).sum := by
    induction l with
    | nil => rfl
    | cons i l ih => simp only [List.map_cons,List.foldr_cons,List.sum_cons,applyExpr,ih]; rfl
  change applyExpr P χ g c ((Finset.univ.toList.map fun s => V s r).foldr plus zero) = _
  rw [he,Finset.sum_map_toList,Extension.solve,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro s _
  unfold V
  rw [oneRow_eq P χ g hD hc,given,applyExpr,applyExpr,applyExpr,hR]
  rfl

structure Plan (n : ℕ) {q : ℕ} (x : R q) where
  den : Poly n x
  Y : Program n x
  G : Finset (Check n x)

def Plan.WorksOn (A : Plan n x) (hm : Metric m) (W : Set (R q)) : Prop :=
  ∀ {U : Set (R n)} {X : R n → R q} (ho : IsOpen U) (o : U) (hx : OnPatch U X)
      (_ : MapsTo X U W) (g : SymSlot n → Fn o) (c : Fn o),
    let P := instanceModel hm ho o hx
    let B := interpret x hm ho o hx
    B A.den * c = 1 → ∀ i j, P.op i j (execute P B g c A.Y) = g (Sym2.mk i j)

theorem plan_near (hn : 0 < n) (hq : slots n < q) (hm : Metric m) (ha : AnalyticAt ℝ m x) :
    ∃ (L : Set (R q)) (A : Plan n x), IsOpen L ∧ x ∈ L ∧
      (∀ y ∈ L, Covered A.den A.G y) ∧ A.WorksOn hm L := by
  obtain ⟨L,b,G,Y,hO,hx,hg,hY⟩ := local_inverse hn hq hm ha
  refine ⟨L,⟨b,compile (ambient hm ha) b Y,G⟩,hO,hx,hg,?_⟩
  intro U X ho o hX hl g c P B hc i j
  have hr (a : ℝ) : B (C (algebraMap ℝ (Smooth x) a)) = algebraMap ℝ (Fn o) a := by
    rw [show B = interpret x hm ho o hX from rfl,interpret_C]; rfl
  change P.op _ _ (execute P B g c (compile _ b Y)) = _
  rw [compile_eq P B g (interpret_source hm ha ho o hX) hr hc]
  exact hY P B (compatible hm ha ho o hX) (interpret_zero hm ho o hX hl) c hc g i j

end Gromov.Curved.Conormal.Analytic
