import MassGap.Turning

noncomputable section
set_option autoImplicit false
open Real YMMassGap.Turning
open scoped RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {B g A d e z : ℝ}

example (hb : 0 < B) (hg : 0 < g) :
    0 < min (2*B) (3*B+g-√((3*B-g)^2+4*B*g)) := positive hb hg

example (hb : 0 < B) (hg : 0 < g) :
    3*B+g-√((3*B-g)^2+4*B*g) ≤ 2*B ↔ g ≤ 2*B := crossover hb hg

example (hb : 0 < B) (hg : 0 < g) :
    ∃ x y : ℝ, 0 < x^2+y^2 ∧
      4*B*x-2*√2*B*y = pair B g*x ∧
      -2*√2*B*x+(2*B+2*g)*y = pair B g*y := witness hb hg

example {a b k : ℝ} (ha : 0 < a) (hb : 0 < b) (h₁ : k ≤ a) (h₂ : k ≤ b)
    (sep : a*b ≤ 3*(a-k)*(b-k)) (x p q : H)
    (hp : ⟪x,p⟫ = ‖p‖^2) (hq : ⟪x,q⟫ = ‖q‖^2)
    (angle : 3*⟪p,q⟫^2 ≤ ‖p‖^2*‖q‖^2) :
    k*‖x‖^2 ≤ a*‖x-p‖^2+b*‖x-q‖^2 :=
  projection ha hb h₁ h₂ sep x p q hp hq angle

example (hb : 0 < B) (hg : 0 < g) (x p q y : H)
    (hp : ⟪x,p⟫ = ‖p‖^2) (hq : ⟪x,q⟫ = ‖q‖^2)
    (angle : 3*⟪p,q⟫^2 ≤ ‖p‖^2*‖q‖^2)
    {energy : ℝ} (cost : 6*B*‖x-p‖^2+2*g*‖x-q‖^2+2*B*‖y‖^2 ≤ energy) :
    gap B g*(‖x‖^2+‖y‖^2) ≤ energy := all_sectors hb hg x p q y hp hq angle cost

example (J : H →ₗ[ℝ] H) (skew : ∀ a b, ⟪J a,b⟫ = -⟪a,J b⟫) (v y p q : H) :
    ⟪J v,J y⟫ + (⟪J v,p-q-J y⟫+⟪J p,v-y⟫) = ⟪J y,p⟫-⟪J v,q⟫ :=
  link_identity J skew v y p q

example (h : LinkBudget A d e z) : 1/4 < e ∨ 1/(100*(1+A)) < d := dichotomy h

example (h : LinkBudget A d e z) {κ τ : ℝ} (hk : 0 < κ) (ht : 0 < τ) :
    0 < 6*min (κ/4) (τ/(100*(1+A))) ∧
    6*min (κ/4) (τ/(100*(1+A))) ≤ 6*(κ*e+τ*d) := probe h hk ht

example (h : LinkBudget A d e z) {κ V P N : ℝ}
    (hk : 0 < κ) (hn : 0 < N) (bochner : P = 6*κ*N*e+V)
    (parallel : d ≤ 1/(100*(1+A))) :
    V < P-(3/2)*κ*N := pure_price h hk hn bochner parallel

example (h : LinkBudget A d e z) (hz : d = 0) : 1/2 ≤ e := exact_parallel h hz
