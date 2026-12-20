module

public import ym_mass_gap.shift.phases

/-!
# The two limits of the translation test

First the cutoff N becomes arbitrarily fine at a fixed physical period p.
Then one takes arbitrarily large physical periods. Good periods can be
specified before the continuum construction selects a subsequence.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Real Filter

namespace YMMassGap.Shift

/-- Only this condition involves the proposed mass scale γ.
No choice of observable or of vacuum phase enters it. -/
def Pass (R : ℕ → ℝ) (D : ℕ → ℕ → ℝ) (γ : ℝ) : Prop :=
  ∃ A : ℝ, ∃ᶠ p in atTop, ∃ᶠ N in atTop, exp (γ*R p) * D p N ≤ A

/-- Ordinary local moment and matching conditions, independent of γ.
The same lattice ensemble supplies the contrast and the endpoint
moments. A finite spectral truncation may depend on every parameter. -/
def Readings (R : ℕ → ℝ) (D : ℕ → ℕ → ℝ) (k : ℕ) (u : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ p in atTop, ∀ᶠ N in atTop,
    ∃ (m : ℕ) (W : Table (Fin m)) (s : ℝ), (n:ℝ) ≤ s ∧ 2*s ≤ W.T ∧ W.T ≤ R p ∧
      W.contrast ≤ D p N ∧ W.Bounds k C ∧ |u n - W.reading s| ≤ ε

variable {R : ℕ → ℝ} {D : ℕ → ℕ → ℝ} {γ : ℝ} {k : ℕ} {u : ℕ → ℝ}

theorem Pass.select (p : Pass R D γ) :
    ∃ q : ℕ → ℕ, StrictMono q ∧ ∀ r : ℕ → ℕ, Pass (R ∘ q ∘ r) (D ∘ q ∘ r) γ := by
  obtain ⟨A,h⟩ := p
  obtain ⟨q,hq,a⟩ := extraction_of_frequently_atTop h
  exact ⟨q,hq,fun r => ⟨A,(Eventually.of_forall fun i => a (r i)).frequently⟩⟩

theorem Table.contrast_nonneg {ι : Type*} [Fintype ι] (W : Table ι) : 0 ≤ W.contrast :=
  Finset.sum_nonneg fun i _ => mul_nonneg (W.p_nn i) (cost_nonneg _)

theorem Pass.approx (p : Pass R D γ) (hp : 0 ≤ γ) (h : Readings R D k u) :
    Approx γ k u := by
  obtain ⟨A,b⟩ := p
  obtain ⟨C,c⟩ := h
  refine ⟨A,C,fun n ε he => ?_⟩
  obtain ⟨i,hi,hC⟩ := (b.and_eventually (c n ε he)).exists
  obtain ⟨N,hN,m,W,s,hs,ht,hr,hd,hm,hu⟩ := (hi.and_eventually hC).exists
  exact ⟨m,W,s,hs,ht,(mul_le_mul (exp_monotone
    (mul_le_mul_of_nonneg_left hr hp)) hd W.contrast_nonneg (exp_pos _).le).trans hN,hm,hu⟩

theorem Pass.mono {D' : ℕ → ℕ → ℝ} {a : ℝ} (p : Pass R D γ)
    (ha : 0 ≤ a) (h : ∀ᶠ i in atTop, ∀ᶠ N in atTop, D' i N ≤ a * D i N) :
    Pass R D' γ := by
  obtain ⟨A,b⟩ := p
  refine ⟨a*A, (b.and_eventually h).mono fun i hi => ?_⟩
  refine (hi.1.and_eventually hi.2).mono fun N hN => ?_
  refine (mul_le_mul_of_nonneg_left hN.2 (exp_pos _).le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hN.1 ha

end YMMassGap.Shift
