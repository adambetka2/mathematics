module

public import gromov.targets

@[expose] public section

/-! Gromov, item 42. A simultaneous smooth finite-jet formula in source and target charts. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved

variable {n q : ℕ}

def contract (h : Mat q) (u v : R q) : ℝ := ∑ a, ∑ b, h a b * u a * v b

/-- The two arguments besides the position are the two columns of the derivative. -/
def induced (h : R q → Mat q) (X : R n → R q) (x : R n) (i j : Fin n) :=
  contract (h (X x)) (fderiv ℝ X x (basisVector i)) (fderiv ℝ X x (basisVector j))

def change (h : R q → Mat q) (X V : R n → R q) (x : R n) (i j : Fin n) : ℝ :=
  let u := fderiv ℝ X x (basisVector i)
  let v := fderiv ℝ X x (basisVector j)
  contract (fderiv ℝ h (X x) (V x)) u v +
    contract (h (X x)) (fderiv ℝ V x (basisVector i)) v +
    contract (h (X x)) u (fderiv ℝ V x (basisVector j))

variable {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (R n) M] [ChartedSpace (R q) N]

def PseudoMetric (h : Tensors q N) : Prop :=
  SmoothTensor h ∧ ∀ d, ∀ z ∈ d.val.target, ∀ u, (∀ v, contract (h d z) u v = 0) → u = 0

def inCharts (f : M → N) (c : Chart n M) (d : Chart q N) : R n → R q :=
  d.val ∘ f ∘ c.val.symm

def domain (f : M → N) (c : Chart n M) (d : Chart q N) :=
  c.val.target ∩ c.val.symm ⁻¹' (f ⁻¹' d.val.source)

def Smooth (n q : ℕ) {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (R n) M] [ChartedSpace (R q) N] (f : M → N) : Prop :=
  Continuous f ∧ ∀ c : Chart n M, ∀ d : Chart q N,
    ContDiffOn ℝ ∞ (inCharts f c d) (domain f c d)

/-- Sections of the pullback of TN, with the tangent-vector transition law. -/
def Along (f : M → N) (V : Chart q N → M → R q) (n : ℕ)
    [ChartedSpace (R n) M] : Prop :=
  (∀ c : Chart n M, ∀ d, ContDiffOn ℝ ∞ (V d ∘ c.val.symm) (domain f c d)) ∧
  ∀ d e, ∀ y, f y ∈ d.val.source → f y ∈ e.val.source →
    V e y = fderiv ℝ (e.val ∘ d.val.symm) (d.val (f y)) (V d y)

structure Window (n q : ℕ) {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (R n) M] [ChartedSpace (R q) N] (f : M → N) where
  order : ℕ
  src : ℕ → Chart n M
  dst : ℕ → Chart q N
  K : ℕ → Set M
  compact : ∀ i, IsCompact (K i)
  localFinite : LocallyFinite K
  source : ∀ i, K i ⊆ (src i).val.source
  target : ∀ i, MapsTo f (K i) (dst i).val.source
  eps : ℕ → ℝ
  pos : ∀ i, 0 < eps i

def Close {f : M → N} (w : Window n q f) (g : M → N) : Prop :=
  ∀ i, ∀ y ∈ w.K i, g y ∈ (w.dst i).val.source ∧
    ‖jet w.order (inCharts f (w.src i) (w.dst i)) ((w.src i).val y) -
      jet w.order (inCharts g (w.src i) (w.dst i)) ((w.src i).val y)‖ < w.eps i

def Generic (n q : ℕ) {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (R n) M] [ChartedSpace (R q) N] (U : Set (M → N)) : Prop :=
  (∀ f ∈ U, Smooth n q f) ∧
  (∀ f ∈ U, ∃ w : Window n q f, ∀ g, Smooth n q g → Close w g → g ∈ U) ∧
  (∀ f, Smooth n q f → ∀ w : Window n q f, ∃ g ∈ U, Close w g)

/-- Genuine simultaneous differential inversion. The formula may depend on the
chosen ambient metric. The two jet orders are independent of f and of the input. -/
def Inverts (n : ℕ) {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    (h : Tensors q N) (U : Set (M → N)) : Prop :=
  ∃ (a b : ℕ) (Ω : Chart n M → Chart q N → Set (Inputs n q a))
    (r : Chart n M → Chart q N → Rule n q a b),
    (∀ c d, IsOpen (Ω c d) ∧ ContDiffOn ℝ ∞ (r c d) (Ω c d)) ∧
    (∀ f ∈ U, ∀ c d, ∀ x ∈ domain f c d, (x,jet a (inCharts f c d) x) ∈ Ω c d) ∧
    ∀ f ∈ U, ∀ g : Tensors n M, SmoothTensor g →
      ∃ V : Chart q N → M → R q, Along f V n ∧
        ∀ c d, ∀ x ∈ domain f c d,
          change (h d) (inCharts f c d) (V d ∘ c.val.symm) x = g c x ∧
          V d (c.val.symm x) = r c d (x,jet a (inCharts f c d) x) (jet b (g c) x)

def Conjecture42 : Prop :=
  ∀ (n q : ℕ), 0 < n → slots n < q →
  ∀ (M N : Type) [Nonempty M] [Nonempty N] [TopologicalSpace M] [TopologicalSpace N]
    [T2Space M] [T2Space N] [SecondCountableTopology M] [SecondCountableTopology N]
    [ChartedSpace (R n) M] [ChartedSpace (R q) N]
    [IsManifold 𝓘(ℝ,R n) ∞ M] [IsManifold 𝓘(ℝ,R q) ∞ N],
    ∀ h : Tensors q N, PseudoMetric h → ∃ U : Set (M → N), Generic n q U ∧ Inverts n h U

end Gromov.Curved
end
