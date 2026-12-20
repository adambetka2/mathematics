module

public import gromov.quantum.gtg
public import ym_mass_gap.quantum_rigidity.gtg_stress_packing
public import ym_mass_gap.quantum_rigidity.stress_limit

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Topology
open Filter Real Gromov.Quantum.GTG
namespace YMMassGap.QuantumRigidity.GTGDynamics

/-- At one cutoff, S bounds the scores of the whole admissible probe span.
The dimension and Gram budget may change at every successful cutoff. -/
def Packed (A S ε : ℝ) : Prop :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
    (r : ℕ) (w : Fin r → E) (x : E) (L : ℝ),
    0 < L ∧ Overlap w L ∧ ε*A ≤ 2 * power (response w x) / L ∧
    ∀ W ∈ Submodule.span ℝ (Set.range w), 2 * ⟪W,x⟫^2 / ‖W‖^2 ≤ S

theorem Packed.lower {A S ε : ℝ} (h : Packed A S ε) : ε*A ≤ S := by
  obtain ⟨E,instE,instH,_,w,x,L,hL,hw,hl,hu⟩ := h
  obtain ⟨W,hm,he⟩ := GTGPacking.translate_test w x hL hw
  exact hl.trans (he.trans (hu W hm))

variable {I : Type*} {l : Filter I} {ε : ℝ}

/-- The order of refinement is encoded by l. All limits at a hit share it. -/
def Hit (l : Filter I) (ε a b : ℝ) : Prop :=
  ∃ (A B S : I → ℝ) (C : ℕ → I → ℝ) (c : ℕ → ℝ),
    Tendsto A l (𝓝 a) ∧ Tendsto B l (𝓝 b) ∧ (∀ k, Tendsto (C k) l (𝓝 (c k))) ∧
    (∀ k, c k ≤ a) ∧ StressLimit.Estimate l A B C S ∧
    ∃ᶠ i in l, Packed (A i) (S i) ε

theorem Hit.drop {a b : ℝ} (h : Hit l ε a b) (ha : 0 ≤ a) (hb : b ≤ a) :
    b ≤ (1-ε)*a := by
  obtain ⟨A,B,S,C,c,hA,hB,hC,hc,box,win⟩ := h
  exact StressLimit.drop hA hB hC hb ha hc box (win.mono fun _ hi => hi.lower)

theorem decay {D : ℕ → ℝ} (he : 0 < ε) (hlt : ε < 1)
    (pos : ∀ n, 0 ≤ D n) (mono : Antitone D)
    (convex : ∀ n, D (n+1)^2 ≤ D n * D (n+2))
    (hits : ∀ m, ∃ n ≥ m, Hit l ε (D n) (D (n+2))) :
    0 < StressLimit.rate ε ∧ ∀ n, D n ≤ exp (-StressLimit.rate ε)^n * D 0 := by
  refine ⟨StressLimit.rate_pos he hlt, recurrent (exp_pos _).le pos convex ?_⟩
  intro m
  obtain ⟨n,hn,h⟩ := hits m
  refine ⟨n,hn,?_⟩
  rw [exp_neg, le_inv_mul_iff₀ (exp_pos _)]
  exact StressLimit.one_step hlt (pos n) (convex n)
    (h.drop (pos n) (mono (by omega)))

end YMMassGap.QuantumRigidity.GTGDynamics
