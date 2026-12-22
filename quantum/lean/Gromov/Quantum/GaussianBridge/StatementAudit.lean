import Gromov.Quantum.GaussianBridge

set_option autoImplicit false
noncomputable section
open scoped RealInnerProductSpace
open Gromov.Quantum.GaussianBridge Gromov.Quantum.Transfer Real

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  {K : Type*} [AddCommGroup K] [Module ℝ K]
  {T : H →L[ℝ] H} {Ω : H} {β A : ℝ} (E : EdgeSpace H K G)

example (f : H) (p : E.Path T β f) :
    ∃ g, E.J g = T f ∧ ⟪f,T f⟫ ≤ ⟪f,E.R g⟫ ∧
      2 * (‖E.left g‖^2 + ‖E.right g‖^2) ≤ β * (‖f‖^2 - ‖T f‖^2) :=
  E.lift p

example (n : ℕ) {f : H} (p : ∀ j : ℕ, E.Path T β (T^[j] f))
    (ha : 0 ≤ A)
    (hs : ∀ g : ℕ → K, ‖∑ j ∈ Finset.range n, T^[n-1-j] (E.J (g j))‖^2 ≤
      2 * A * ∑ j ∈ Finset.range n, (‖E.left (g j)‖^2 + ‖E.right (g j)‖^2)) :
    (n:ℝ)^2 * ‖T^[n] f‖^2 ≤ A * β * (‖f‖^2 - ‖T^[n] f‖^2) :=
  E.slab_bound ha hs p

example (ha : 0 ≤ A) (hb : 0 ≤ β) (B : Block T Ω) (p : ∀ f, E.Path T β f) {h : H}
    (hstat : ∀ g, ⟪h, E.J g⟫^2 ≤ 2 * A * E.energy g) (f : H) :
    ⟪h,f⟫^2 ≤ (‖h‖^2 + A * β) * (‖f‖^2 - ‖T f‖^2) :=
  static_current ha hb B E p hstat f

example (ha : 0 ≤ A) (hb : 0 ≤ β) (B : Block T Ω) (f : H) (hf : ‖f‖ = 1)
    (hp : E.Path T β f)
    (hs : ∀ g, ⟪f, E.J g + E.R g⟫^2 ≤ 2 * A * E.energy g * (‖f‖^2 - ‖T f‖^2)) :
    1 / (1 + √(A*β)) ≤ 1 - ⟪f,T f⟫ :=
  deficit (sqrt_nonneg _) (E.quotient ha hb B hp hs hf rfl)

example {q B : ℝ} {v e : ℝ → ℝ} (hb : 0 ≤ B) (hq : 0 < q)
    (hc : ContinuousOn v (Set.Icc 0 1)) (h : ∀ s ∈ Set.Icc (0:ℝ) 1, 0 ≤ v s)
    (hd : ∀ s ∈ Set.Ioo 0 1, HasDerivAt v (e s) s)
    (he : ∀ s ∈ Set.Ioo (0:ℝ) 1, (q+v s)^2 ≤ B * (1-v 0) * e s)
    (h₁ : v 1 = 1) (hl : q^2 ≤ v 0) (hu : v 0 ≤ 1) :
    q ≤ B * (1-q)^2 :=
  sharp hb hq hc h hd he h₁ hl hu

example {r B : ℝ} {M : ℕ → ℝ} {n : ℕ} (g : ℕ → H) (hr : 1 ≤ r)
    (hc : B * (r-1)^2 ≤ 1) (hn : 0 ≤ M n) (hm : ∀ j < n, M (j+1) ≤ M j)
    (h : ∀ j < n, ∀ i ≤ j, M (j+1) ≤ ⟪g i,g j⟫)
    (hs : ∀ c : ℕ → ℝ, ‖∑ j ∈ Finset.range n, c j • g j‖^2 ≤
      B * ∑ j ∈ Finset.range n, (c j)^2 * (M j - M (j+1))) :
    (r^n)^2 * M n ≤ 4 * M 0 :=
  Exterior.from_static g hr hc hn hm h hs
