module

public import ym_mass_gap.quantum_rigidity.stress_packing
public import ym_mass_gap.quantum_rigidity.stress_box

/-!
# From a packed finite response to cofinal single-step drops

Equation (2) of ym/notes/wightman/stress-packing.md uses the earlier index
n for the translated odd trial and n+2 for the packed stress mark. The
finite Gram realization need only hold for each fixed test length K.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Real
open scoped InnerProductSpace Topology
namespace YMMassGap.StressPacking

/-- All data for one successful packed test, including the Gram identities
after translating the selected combination back one unit. The last premise
only concerns nonzero combinations with the prescribed projection weights. -/
def Success (a : ℝ) (K : ℕ) (b₀ b₂ bq : ℝ) : Prop :=
  ∃ (G : Type) (_ : AddGroup G) (_ : Fintype G)
    (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E)
    (P : Finset G) (A F : E) (W Z : G → E) (d : ℝ),
    b₂ = ‖F‖^2 ∧
    (∀ x, ‖Z x‖^2 = d) ∧
    (∀ x, ⟪A,W x⟫_ℂ = ⟪F,Z x⟫_ℂ) ∧
    (∀ s, ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ⟪Z (x+s),Z (y+s)⟫_ℂ = 0) ∧
    (∀ s c, ∃ C : E, ⟪F,C⟫_ℂ = ⟪F,combine P s c Z⟫_ℂ ∧
      ‖combine P s c W‖^2 + ‖C‖^2 = ‖combine P s c Z‖^2) ∧
    a ≤ ((P.card : ℝ) / Fintype.card G * ∑ x, ‖⟪F,Z x⟫_ℂ‖^2) / (b₂*d) ∧
    ∀ s, let U := combine P s (coeff F Z d) W
         U ≠ 0 → StressBox.Witness K (K^2) b₀ b₂ bq (2*‖⟪A,U⟫_ℂ‖^2/‖U‖^2)

theorem score {a b₀ b₂ bq : ℝ} {K : ℕ} (ha : 0 < a) (hlt : a < 1)
    (hK : 0 < K) (win : Success a K b₀ b₂ bq) :
    2*a/(1-a)*b₂ ≤ (StressLimit.rhs K ((K:ℝ)^2) b₀ b₂ bq)^2 := by
  obtain ⟨G,_,_,E,_,_,P,A,F,W,Z,d,rfl,cost,pair,orth,split,hit,witness⟩ := win
  obtain ⟨s,hu,h⟩ := packed P A F W Z ha hlt cost pair orth split hit
  apply h.trans
  simpa only [Nat.cast_pow] using StressBox.score hK (by positivity) (Or.inr (witness s hu))

def Cofinal (a : ℝ) (B : ℕ → ℕ × ℕ → ℝ) :=
  ∃ᶠ n in atTop, ∀ K : ℕ, 0 < K → ∃ᶠ j in atTop, ∃ᶠ N in atTop,
    Success a K (B n (j,N)) (B (n+2) (j,N)) (B (n+2*K^2) (j,N))

theorem drops {a : ℝ} (ha : 0 < a) (hlt : a < 1)
    {B : ℕ → ℕ × ℕ → ℝ} {D : ℕ → ℝ} (nn : ∀ n, 0 ≤ D n) (anti : Antitone D)
    (lim : ∀ n, Tendsto (B n) (atTop.curry atTop) (𝓝 (D n))) (hit : Cofinal a B) :
    ∃ᶠ n in atTop, exp (log ((1+a)/(1-a))/2) * D (n+1) ≤ D n := by
  let r := log ((1+a)/(1-a))/2
  by_contra fail
  change ¬ ∃ᶠ n in atTop, exp r * D (n+1) ≤ D n at fail
  rw [not_frequently] at fail
  obtain ⟨n,win,h₀,h₁⟩ := (hit.and_eventually
    (fail.and ((tendsto_add_atTop_nat 1).eventually fail))).exists
  have e : exp r ^ 2 = (1+a)/(1-a) := by
    rw [sq, ← exp_add, show r+r = log ((1+a)/(1-a)) by unfold r; ring,
      exp_log (div_pos (by linarith) (by linarith))]
  have l := (lt_of_not_ge h₀).trans (mul_lt_mul_of_pos_left (lt_of_not_ge h₁) (exp_pos _))
  rw [← mul_assoc, ← sq, e] at l
  have small : D n - D (n+2) < 2*a/(1-a)*D (n+2) := by
    have eq : (1+a)/(1-a) = 1 + 2*a/(1-a) := by field_simp [sub_pos.mpr hlt]; ring
    rw [eq] at l
    linarith
  obtain ⟨K,hK,strict⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((StressLimit.large (anti (by omega : n ≤ n+2)) (nn n)).eventually_lt_const small)).exists
  have strict' : (StressLimit.rhs K ((K:ℝ)^2) (D n) (D (n+2)) (D (n+2*K^2)))^2 <
      2*a/(1-a)*D (n+2) := by
    apply lt_of_le_of_lt _ strict
    have le := anti (by omega : n ≤ n+2*K^2)
    unfold StressLimit.rhs
    gcongr
  have t := ((((((lim n).sub (lim (n+2))).add
    ((lim (n+2*K^2)).div_const ((K:ℝ)^2))).const_mul (1+(K:ℝ)/((K:ℝ)^2))).sqrt.add
    ((lim n).div_const (K:ℝ)).sqrt).add
    (((lim (n+2*K^2)).const_mul (K:ℝ)).sqrt.div_const ((K:ℝ)^2))).pow 2
  have h := t.eventually_lt ((lim (n+2)).const_mul (2*a/(1-a))) strict'
  rw [eventually_curry_iff] at h
  obtain ⟨j,hj,hj'⟩ := ((win K hK).and_eventually h).exists
  obtain ⟨N,hN,hN'⟩ := (hj.and_eventually hj').exists
  exact hN'.not_ge (score ha hlt hK hN)

end YMMassGap.StressPacking
