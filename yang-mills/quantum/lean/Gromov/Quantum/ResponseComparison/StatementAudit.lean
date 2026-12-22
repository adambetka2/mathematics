import Gromov.Quantum.ResponseComparison

noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace ComplexOrder
open Gromov.Quantum.ResponseComparison Finset

variable {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]

example [CompleteSpace Q] (b : Q →L[ℝ] ℝ) :
    ∃! g : Q, ∀ v, ⟪g,v⟫ = b v :=
  representative b

example {d k h x y : ℝ} (order : x ≤ y)
    (poly : ∀ z : ℝ, (d-z)*(k-z)-h^2 = (x-z)*(y-z)) :
    |h| ≤ (y-x)/2 ∧ (|h| = (y-x)/2 ↔ d = k) :=
  half_splitting order poly

example (x y z : ℝ) :
    (x-z)*(y-z)-(0:ℝ)^2 = (x-z)*(y-z) ∧
    ((x+y)/2-z)^2-((y-x)/2)^2 = (x-z)*(y-z) :=
  indistinguishable x y z

example {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (D : Matrix ι ι ℂ) (V : Matrix κ ι ℂ) (K : Matrix κ κ ℂ)
    [Invertible K] (hK : K.PosDef) :
    (Matrix.fromBlocks D V.conjTranspose V K).PosSemidef ↔
      (D - V.conjTranspose * K⁻¹ * V).PosSemidef :=
  complex_matrix D V K hK

example (B : ℝ) : cost 0 0 B = |B| :=
  neutral_cost B

example {w c : ℝ} (hw : 0 ≤ w) (hc : 0 < c) (B : ℝ) :
    cost w c B ≤ w + B^2/c :=
  rising_cost hw hc B

example [CompleteSpace Q] {P : Type*} (d : P → ℝ)
    (b : P → Q →L[ℝ] ℝ) :
    (∀ u v, 0 ≤ d u + 2 * b u v + ‖v‖^2) ↔
      (∀ u, ‖b u‖^2 ≤ d u) :=
  form_criterion d b

example [CompleteSpace Q] {P : Type*} [NormedAddCommGroup P]
    (D : P → ℝ) (V : P → Q) (K : Q →L[ℝ] Q) {z k : ℝ} (hz : z < k)
    (sym : ∀ x y, ⟪K x,y⟫ = ⟪x,K y⟫) (floorK : ∀ y, k * ‖y‖^2 ≤ ⟪K y,y⟫) :
    ∃ G : Q ≃L[ℝ] Q, (∀ b, K (G b) - z • G b = b) ∧
      ((∀ u v, z*(‖u‖^2 + ‖v‖^2) ≤ D u + 2*⟪V u,v⟫ + ⟪K v,v⟫) ↔
       (∀ u, z*‖u‖^2 + ⟪V u,G (V u)⟫ ≤ D u)) :=
  reduction D V K hz sym floorK

example {P : Type*} [NormedAddCommGroup P] (D : P → ℝ)
    (E : Q → ℝ) (V : P → Q) {a k α β : ℝ} (ha : 0 < a) (hk : 0 < k)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (small : α*a+β < a*k)
    (hd : ∀ u, a*‖u‖^2 ≤ D u) (he : ∀ v, k*‖v‖^2 ≤ E v)
    (hv : ∀ u, ‖V u‖^2 ≤ α*D u+β*‖u‖^2) :
    let m := (a+k - Real.sqrt ((a-k)^2 + 4*(α*a+β)))/2
    0 < m ∧ ∀ u v, m*(‖u‖^2+‖v‖^2) ≤ D u + 2*⟪V u,v⟫ + E v :=
  relative_bound D E V ha hk hα hβ small hd he hv

example (A₀ A₁ : Q →L[ℝ] Q) (b₀ b₁ g₀ g₁ : Q)
    (sym : ∀ x y, ⟪A₀ x,y⟫ = ⟪x,A₀ y⟫)
    (sol₀ : A₀ g₀ = b₀) (sol₁ : A₁ g₁ = b₁) :
    ⟪b₁,g₁⟫ - ⟪b₀,g₀⟫ =
      2 * ⟪b₁-b₀,g₁⟫ - ⟪(A₁-A₀) g₁,g₁⟫ - ⟪A₀ (g₁-g₀),g₁-g₀⟫ :=
  finite_change A₀ A₁ b₀ b₁ g₀ g₁ sym sol₀ sol₁

example (A₀ A₁ : Q →L[ℝ] Q) (b₀ b₁ g₀ g₁ : Q)
    (sym : ∀ x y, ⟪A₀ x,y⟫ = ⟪x,A₀ y⟫)
    (sol₀ : A₀ g₀ = b₀) (sol₁ : A₁ g₁ = b₁)
    (pos : ∀ y, 0 ≤ ⟪A₀ y,y⟫)
    {c : ℝ} (hc : 0 < c) (rise : c*‖g₁‖^2 ≤ ⟪(A₁-A₀) g₁,g₁⟫) :
    ⟪b₁,g₁⟫ - ⟪b₀,g₀⟫ ≤ ‖b₁-b₀‖^2/c :=
  finite_bound A₀ A₁ b₀ b₁ g₀ g₁ sym sol₀ sol₁ pos hc rise

example (A : ℝ → Q →L[ℝ] Q) (b g : ℝ → Q)
    {t : ℝ} {a : Q →L[ℝ] Q} {u w : Q}
    (hA : HasDerivAt A a t) (hb : HasDerivAt b u t) (hg : HasDerivAt g w t)
    (sym : ∀ x y, ⟪A t x,y⟫ = ⟪x,A t y⟫)
    (sol : ∀ᶠ s in nhds t, A s (g s) = b s) :
    HasDerivAt (fun s => ⟪b s,g s⟫) (2*⟪u,g t⟫ - ⟪a (g t),g t⟫) t :=
  response_deriv A b g hA hb hg sym sol

example (A : ℝ → Q →L[ℝ] Q) (b : Q) (g : ℝ → Q)
    {z : ℝ} {w : Q} (hA : HasDerivAt A (-(ContinuousLinearMap.id ℝ Q)) z)
    (hg : HasDerivAt g w z) (sym : ∀ x y, ⟪A z x,y⟫ = ⟪x,A z y⟫)
    (sol : ∀ᶠ s in nhds z, A s (g s) = b) :
    HasDerivAt (fun s => ⟪b,g s⟫) (‖g z‖^2) z :=
  spectral_deriv A b g hA hg sym sol

example (b₀ b₁ g : Q) {k₀ k₁ d₀ d₁ m₀ m₁ c u : ℝ}
    (hc : 0 < c) (hu : 0 ≤ u) (direct : d₀-d₁ ≤ u)
    (rise : c*‖g‖^2 ≤ k₁-k₀)
    (old : m₀*(1+‖g‖^2) ≤ d₀ - 2*⟪b₀,g⟫ + k₀)
    (active : m₁*(1+‖g‖^2) = d₁ - 2*⟪b₁,g⟫ + k₁) :
    max (m₀-m₁) 0 ≤ (u+‖b₁-b₀‖^2/c)/(1+‖g‖^2) :=
  step_bound b₀ b₁ g hc hu direct rise old active

example (d m : ℝ → ℝ) (b : ℝ → Q) (K : ℝ → Q →L[ℝ] Q) (g : Q)
    {t r s : ℝ} {a : Q →L[ℝ] Q} {u : Q}
    (hd : HasDerivAt d r t) (hm : HasDerivAt m s t)
    (hb : HasDerivAt b u t) (hK : HasDerivAt K a t)
    (test : ∀ᶠ l in nhds t, m l*(1+‖g‖^2) ≤ d l - 2*⟪b l,g⟫ + ⟪K l g,g⟫)
    (active : m t*(1+‖g‖^2) = d t - 2*⟪b t,g⟫ + ⟪K t g,g⟫) :
    s*(1+‖g‖^2) = r - 2*⟪u,g⟫ + ⟪a g,g⟫ :=
  level_deriv d m b K g hd hm hb hK test active

example (g u : Q) {c w k L m T r s : ℝ}
    (hL : 0 < L) (hm : 0 < m) (hc : 0 < c) (hw : 0 ≤ w)
    (direct : -w ≤ r) (rise : c*‖g‖^2 ≤ k)
    (level : s*(1+‖g‖^2) = r - 2*⟪u,g⟫ + k) (ward : T = m + L*s) :
    max (1-T/m) 0 / L ≤ (w+‖u‖^2/c)/(m*(1+‖g‖^2)) :=
  trace_deficit_bound g u hL hm hc hw direct rise level ward

example (t z : ℝ) :
    let d := 1 + 2*t^2/(1+t^2)
    let k := 1 + 2/(1+t^2)
    let b := 2*t/(1+t^2)
    (d-z)*(k-z)-b^2 = (1-z)*(3-z) ∧
      0 < k-1 ∧ b^2/(k-1) = 2*t^2/(1+t^2) ∧ d-1-b^2/(k-1) = 0 :=
  moving_split t z

example (b₀ b₁ g : Q) {k₀ k₁ d₀ d₁ m₀ m₁ c w B : ℝ}
    (direct : d₀-d₁ ≤ w) (change : ‖b₁-b₀‖ ≤ B)
    (high : c*‖g‖^2 ≤ k₁-k₀)
    (old : m₀*(1+‖g‖^2) ≤ d₀ - 2*⟪b₀,g⟫ + k₀)
    (active : m₁*(1+‖g‖^2) = d₁ - 2*⟪b₁,g⟫ + k₁) :
    m₀ - m₁ ≤ cost w c B :=
  signed_step b₀ b₁ g direct change high old active

example {H : ℕ → Type*} [∀ i, NormedAddCommGroup (H i)]
    [∀ i, InnerProductSpace ℝ (H i)] (b₀ b₁ g : ∀ i, H i)
    (d₀ d₁ k₀ k₁ m w c B : ℕ → ℝ) {E D : ℝ} (init : E ≤ m 0)
    (direct : ∀ i, d₀ i - d₁ i ≤ w i) (change : ∀ i, ‖b₁ i - b₀ i‖ ≤ B i)
    (high : ∀ i, c i * ‖g i‖^2 ≤ k₁ i - k₀ i)
    (old : ∀ i, m i*(1+‖g i‖^2) ≤ d₀ i - 2*⟪b₀ i,g i⟫ + k₀ i)
    (active : ∀ i, m (i+1)*(1+‖g i‖^2) = d₁ i - 2*⟪b₁ i,g i⟫ + k₁ i)
    (budget : ∀ n, ∑ i ∈ range n, max (cost (w i) (c i) (B i)) 0 ≤ D)
    (margin : D < E) (n : ℕ) :
    E-D ≤ m n ∧ ∑ i ∈ range n, max (Real.log (m i) - Real.log (m (i+1))) 0 ≤
      Real.log (E/(E-D)) :=
  box_budget b₀ b₁ g d₀ d₁ k₀ k₁ m w c B init direct change high old active budget margin n
