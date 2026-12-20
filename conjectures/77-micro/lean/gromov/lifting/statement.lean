module

public import gromov.lifting.time
public import gromov.joint

@[expose] public section

/-! Short homotopy lifting for the regular isometric equation, in common representatives of germs. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets Gromov.Nash

namespace Gromov.Lifting

variable {n q k j : ℕ} {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q]
  {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
  {C : Cover n M} {S : Machine n q k} {g : Tensors n M}
  {U V K L W : Set M} {c d : Chart n M} {x : R n}
  {X : P → M → R q} {H Y : Time × P → M → R q}

/-- Joint continuity of every spatial derivative, in every chart over the given open set. -/
def Maps (n : ℕ) {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    (U : Set M) (X : P → M → R q) : Prop :=
  ∀ c : Chart n M, ∀ x ∈ c.val.target, c.val.symm x ∈ U →
    ∀ p, Family (fun a => localMap (X a) c) p x

def Solves (U : Set M) (g : Tensors n M) (f : M → R q) : Prop :=
  ∀ c, ∀ x ∈ c.val.target, c.val.symm x ∈ U → metric f c x = g c x

/-- Each locally finite closed chart test applies at every point it contains. -/
def Regular (C : Cover n M) (S : Machine n q k) (U : Set M) (f : M → R q) : Prop :=
  ∀ i, ∀ y ∈ C.K i, y ∈ U →
    jet k (localMap f (C.chart i)) ((C.chart i).val y) ∈ S.domain

def ClassOf (C : Cover n M) (S : Machine n q k) :=
  {f : M → R q | SmoothMap n f ∧ Regular C S univ f}

def Sections (C : Cover n M) (S : Machine n q k) (g : Tensors n M)
    (U : Set M) (X : P → M → R q) : Prop :=
  Maps n U X ∧ ∀ p, Solves U g (X p) ∧ Regular C S U (X p)

/-- The large compact set can be any compact subset of U containing K.
The lift works on all of U. Only its agreement with H is limited to short times.
Parameters for which the input stays fixed on V stay fixed throughout U. -/
def Lifts (C : Cover n M) (S : Machine n q k) : Prop :=
  ∀ (P : Type) [TopologicalSpace P] [CompactSpace P],
    ∀ (U V K : Set M), IsOpen U → IsOpen V → IsCompact K → K ⊆ V → V ⊆ U →
    ∀ (g : Tensors n M) (X : P → M → R q) (H : Time × P → M → R q),
    Sections C S g U X → Maps n V H → (∀ a, Solves V g (H a)) →
    (∀ p, EqOn (H (0,p)) (X p) V) →
    ∃ (Y : Time × P → M → R q) (W D : Set M) (ε : Time),
      IsOpen W ∧ K ⊆ W ∧ W ⊆ V ∧ IsCompact D ∧ D ⊆ V ∧ 0 < ε ∧
      Sections C S g U Y ∧ (∀ p, Y (0,p) = X p) ∧
      (∀ a, EqOn (Y a) (X a.2) Dᶜ) ∧ (∀ t ≤ ε, ∀ p, EqOn (Y (t,p)) (H (t,p)) W) ∧
      (∀ p, (∀ t, EqOn (H (t,p)) (X p) V) → ∀ t, Y (t,p) = X p)

/-- The same regular relation supplies genericity, a differential right inverse,
metric openness and parametric short homotopy lifting. -/
def Parametric : Prop :=
  ∀ (n q : ℕ), 0 < n → slots n < q →
  ∀ (M : Type) [Nonempty M] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (R n) M] [IsManifold 𝓘(ℝ, R n) ∞ M],
    ∃ (k : ℕ) (C : Cover n M) (S : Machine n q k),
      GoodSet n (ClassOf C S) ∧ Infinitesimal n (ClassOf C S) ∧
      LocallyOpen n (ClassOf C S) ∧ Lifts C S

end Gromov.Lifting
end
