module

public import ym_mass_gap.quantum_rigidity.stress_extension
public import ym_mass_gap.quantum_rigidity.stress_packing_edge

/-!
Single time-odd trial in stress-divergence.md §§2–3. The packing consists
of one point. Projection onto the pins and conditional orthogonality
supply the cost identity for all scalar multiples. The witness for the
translated odd vector is required only when that vector is nonzero.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Filter Real
open scoped ComplexInnerProductSpace Topology
namespace YMMassGap.StressSingle
open StressPacking

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem rescale (A W : E) (c : ℂ) (h : c • W ≠ 0) :
    2*‖⟪A,c • W⟫‖^2/‖c • W‖^2 = 2*‖⟪A,W⟫‖^2/‖W‖^2 := by
  have hc : c ≠ 0 := fun e => h (by rw [e,zero_smul])
  rw [inner_smul_right,norm_mul,norm_smul,mul_pow,mul_pow,← mul_assoc,mul_comm 2,
    mul_assoc, mul_div_mul_left _ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hc))]

theorem scaled_cost (F W Z C : E) (pair : ⟪F,C⟫ = ⟪F,Z⟫)
    (split : ‖W‖^2 = ‖Z‖^2 - ‖C‖^2) (c : ℂ) :
    ∃ B : E, ⟪F,B⟫ = ⟪F,c • Z⟫ ∧ ‖c • W‖^2 + ‖B‖^2 = ‖c • Z‖^2 := by
  refine ⟨c • C, by rw [inner_smul_right,inner_smul_right,pair], ?_⟩
  simp only [norm_smul,mul_pow,split]
  ring

def Trial (a : ℝ) (K : ℕ) (b₀ b₂ bq : ℝ) : Prop :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (P : Submodule ℂ H) (_ : P.HasOrthogonalProjection) (A F U V g : H),
    b₂ = ‖F‖^2 ∧ F ∈ P ∧ P.starProjection U = g ∧ P.starProjection V = g ∧
    ⟪U-g,V-g⟫ = 0 ∧ ⟪A,U-V⟫ = ⟪F,U+V⟫ ∧
    a ≤ ‖⟪F,U+V⟫‖^2 / (b₂ * ‖U+V‖^2) ∧
    (U-V ≠ 0 → StressBox.Witness K (K^2) b₀ b₂ bq (2*‖⟪A,U-V⟫‖^2/‖U-V‖^2))

theorem singleton {a b₀ b₂ bq : ℝ} {K : ℕ} (h : Trial a K b₀ b₂ bq) :
    Success a K b₀ b₂ bq := by
  obtain ⟨H,_,_,P,_,A,F,U,V,g,rfl,hF,hu,hv,orth,resp,hit,wit⟩ := h
  have var := StressExtension.variance P U V g hu hv orth
  have pin : ⟪F,P.starProjection (U+V)⟫ = ⟪F,U+V⟫ := by
    rw [← P.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr hF]
  refine ⟨Fin 1, inferInstance, inferInstance, H, inferInstance, inferInstance, {0},
    A,F,(fun _ => U-V),(fun _ => U+V),‖U+V‖^2,rfl,fun _ => rfl,fun _ => resp,?_,?_,?_,?_⟩
  · intro s x _ y _ ne
    exact (ne (Subsingleton.elim _ _)).elim
  · intro s c
    simpa [combine] using scaled_cost F (U-V) (U+V) _ pin var (c s)
  · simpa using hit
  · intro s
    simp only [combine, Finset.sum_singleton, zero_add]
    intro hn
    rw [rescale _ _ _ hn]
    exact wit (fun e => hn (by rw [e,smul_zero]))

def CofinalTrial (a : ℝ) (B : ℕ → ℕ × ℕ → ℝ) :=
  ∃ᶠ n in atTop, ∀ K : ℕ, 0 < K → ∃ᶠ j in atTop, ∃ᶠ N in atTop,
    Trial a K (B n (j,N)) (B (n+2) (j,N)) (B (n+2*K^2) (j,N))

theorem cofinal {a : ℝ} {B : ℕ → ℕ × ℕ → ℝ} (h : CofinalTrial a B) :
    StressPacking.Cofinal a B :=
  h.mono fun _ hn K hK => (hn K hK).mono fun _ hj => hj.mono fun _ he => singleton he

end YMMassGap.StressSingle
