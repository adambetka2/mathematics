module

public import Gromov.EqualMetrics.LocalParameters

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Topology

namespace Gromov.EqualMetrics.Folding

variable {n q k : ℕ}
open Set Gromov.Targets
open scoped ContDiff
variable {T J : Type} [Fintype T] {B : Set (Set (A T))} {hT : q < Fintype.card T}


namespace Fine

open Module

variable {d : ℕ}

lemma rare_fault {I : Type} [Fintype I] {Z : Shift T → A T} {W : Set (Shift T)}
    (s : Scheme T I B Z W) (hn : 2*n ≤ q) (ht : 0 < Fintype.card T)
    {X : Type} [TopologicalSpace X] {p : X → Params T I d}
    (hp : Continuous p) (ho : IsOpenMap p) (h : R n → Shift T) (τ : R n → R d)
    (r : Pattern T I n q) : ∀ᶠ z in residual X, p z ∉ s.fault h τ r := by
  let L := r.2.2.2.2
  have hd : 0 < finrank ℝ (Params T I d) := by
    rw [finrank_prod,finrank_pi]
    exact Nat.add_pos_left ht _
  exact avoid_regular hp ho (s.tests h τ r.1 r.2.1 r.2.2.1 r.2.2.2.1 L)
    ((s.test_bound hn L).trans_lt (Nat.sub_lt hd Nat.one_pos))

namespace Weights

variable (s : Weights hT B J)

def Regular (h : R n → Shift T) (τ : R n → R d) (p : Options T J d) : Prop :=
  ∀ (S : Finset J) (N : ℕ) (x : R n), ContDiffAt ℝ ∞ h x → ContDiffAt ℝ ∞ τ x →
    Function.Injective (fderiv ℝ τ x) → h x + p.1 ∈ s.window S N →
      Function.Injective (fderiv ℝ ((s.scheme S N).profile h τ (restrict S p)) x)

lemma regular_generic [Countable J] (hn : 2*n ≤ q) (h : R n → Shift T) (τ : R n → R d) :
    ∀ᶠ p in residual (Options T J d), s.Regular h τ p := by
  classical
  unfold Regular
  refine eventually_countable_forall.mpr fun S => eventually_countable_forall.mpr fun N => ?_
  have he : ∀ᶠ p in residual (Options T J d), ∀ r : Pattern T S n q,
      restrict S p ∉ (s.scheme S N).fault h τ r :=
    eventually_countable_forall.mpr (rare_fault _ hn (Nat.zero_lt_of_lt hT)
      (restrict_continuous S) (restrict_open S) h τ)
  filter_upwards [he] with p hp
  intro x hh ht hi hw
  by_contra hb
  obtain ⟨r,hr⟩ := (s.scheme S N).fault_cover (p := restrict S p) hh ht hi hw
    (travel_incidence hw.2.1) hb
  exact hp r hr

end Weights

end Fine

end Gromov.EqualMetrics.Folding
end
