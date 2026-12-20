module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# The electric and magnetic parts of an excitation

A family of symmetric operators `A t` on a real Hilbert space and a
differentiable branch of unit eigenvectors. The level moves by the mean of the
derivative of the operator. This is the Hellmann–Feynman theorem. Applied to
`E + lam • B` it splits the gap between two branches into an electric and a
magnetic part and identifies the magnetic part with the slope of the gap. In
the units of a lattice Hamiltonian `(s/2) E + (1/s) B` with `s` the squared
coupling the two parts add to the mass and their difference is the slope of
the mass in `log s`.

The operators are bounded. The electric operator of a lattice gauge theory is
not, so these statements cover its finite truncations and models. When the
family is the Dirichlet operator of a moving metric with a fixed measure, the
first theorem is the algebraic content of the strain identity of
`docs/ym/compensation.md`, which is proved there on paper.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace YMMassGap.Compensation

open scoped RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A unit eigenvector of every member of a family of operators. -/
structure Branch (A : ℝ → H →L[ℝ] H) where
  vec : ℝ → H
  level : ℝ → ℝ
  unit : ∀ t, ‖vec t‖ = 1
  eigen : ∀ t, A t (vec t) = level t • vec t

variable {A : ℝ → H →L[ℝ] H}

/-- The level is the mean of the operator. -/
theorem Branch.level_eq (S : Branch A) (t : ℝ) :
    S.level t = ⟪S.vec t, A t (S.vec t)⟫ := by
  rw [S.eigen t, real_inner_smul_right, real_inner_self_eq_norm_sq, S.unit]; ring

/-- The level moves by the mean of the derivative of the operator. -/
theorem Branch.hellmann_feynman (S : Branch A) {t : ℝ} {A' : H →L[ℝ] H} {v' : H}
    (sym : ∀ x y, ⟪A t x, y⟫ = ⟪x, A t y⟫)
    (hA : HasDerivAt A A' t) (hv : HasDerivAt S.vec v' t) :
    HasDerivAt S.level ⟪S.vec t, A' (S.vec t)⟫ t := by
  have hAv : HasDerivAt (fun u => A u (S.vec u)) (A' (S.vec t) + A t v') t :=
    hA.clm_apply hv
  have h1 : HasDerivAt (fun u => ⟪S.vec u, A u (S.vec u)⟫)
      (⟪S.vec t, A' (S.vec t) + A t v'⟫ + ⟪v', A t (S.vec t)⟫) t :=
    HasDerivAt.inner ℝ hv hAv
  have h0 : HasDerivAt (fun u => ⟪S.vec u, S.vec u⟫)
      (⟪S.vec t, v'⟫ + ⟪v', S.vec t⟫) t := HasDerivAt.inner ℝ hv hv
  have hconst : (fun u => ⟪S.vec u, S.vec u⟫) = fun _ => (1:ℝ) := by
    funext u; rw [real_inner_self_eq_norm_sq, S.unit]; norm_num
  rw [hconst] at h0
  have hz : ⟪S.vec t, v'⟫ + ⟪v', S.vec t⟫ = 0 := h0.unique (hasDerivAt_const t 1)
  have hlevel : S.level = fun u => ⟪S.vec u, A u (S.vec u)⟫ := funext S.level_eq
  rw [hlevel]
  refine h1.congr_deriv ?_
  have e1 : ⟪S.vec t, A t v'⟫ = ⟪v', A t (S.vec t)⟫ :=
    calc ⟪S.vec t, A t v'⟫ = ⟪A t (S.vec t), v'⟫ := (sym _ _).symm
      _ = ⟪v', A t (S.vec t)⟫ := real_inner_comm _ _
  have e2 : ⟪v', A t (S.vec t)⟫ = S.level t * ⟪v', S.vec t⟫ := by
    rw [S.eigen t, real_inner_smul_right]
  have e3 : ⟪S.vec t, v'⟫ = ⟪v', S.vec t⟫ := real_inner_comm _ _
  have e4 : ⟪v', S.vec t⟫ = 0 := by linarith
  rw [inner_add_right, e1, e2, e4]; ring

/-! ## The family `E + lam • B` -/

/-- The family `E + lam • B`. -/
def family (E B : H →L[ℝ] H) (lam : ℝ) : H →L[ℝ] H := E + lam • B

theorem family_deriv (E B : H →L[ℝ] H) (lam : ℝ) : HasDerivAt (family E B) B lam := by
  have h : HasDerivAt (fun l : ℝ => l • B) ((1:ℝ) • B) lam :=
    (hasDerivAt_id' lam).smul_const B
  have h2 : HasDerivAt (fun l : ℝ => E + l • B) ((1:ℝ) • B) lam := h.const_add E
  rw [one_smul] at h2
  exact h2

/-- The mean of an operator in a state. -/
def mean (T : H →L[ℝ] H) (x : H) : ℝ := ⟪x, T x⟫

variable {E B : H →L[ℝ] H}

/-- A level is its electric mean plus `lam` times its magnetic mean. -/
theorem Branch.level_split (S : Branch (family E B)) (lam : ℝ) :
    S.level lam = mean E (S.vec lam) + lam * mean B (S.vec lam) := by
  have h : family E B lam (S.vec lam) = E (S.vec lam) + lam • B (S.vec lam) := rfl
  unfold mean
  rw [S.level_eq, h, inner_add_right, real_inner_smul_right]

/-- A level moves by its magnetic mean. -/
theorem Branch.level_deriv (S : Branch (family E B)) {lam : ℝ} {v' : H}
    (symE : ∀ x y, ⟪E x, y⟫ = ⟪x, E y⟫) (symB : ∀ x y, ⟪B x, y⟫ = ⟪x, B y⟫)
    (hv : HasDerivAt S.vec v' lam) : HasDerivAt S.level (mean B (S.vec lam)) lam := by
  refine S.hellmann_feynman ?_ (family_deriv E B lam) hv
  intro x y
  have hx : family E B lam x = E x + lam • B x := rfl
  have hy : family E B lam y = E y + lam • B y := rfl
  rw [hx, hy, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    symE x y, symB x y]

/-- The gap between two branches. -/
def gap (S₀ S₁ : Branch (family E B)) (lam : ℝ) : ℝ := S₁.level lam - S₀.level lam

/-- The electric part of the upper branch, measured against the lower. -/
def electric (S₀ S₁ : Branch (family E B)) (lam : ℝ) : ℝ :=
  mean E (S₁.vec lam) - mean E (S₀.vec lam)

/-- The magnetic part of the upper branch, measured against the lower. -/
def magnetic (S₀ S₁ : Branch (family E B)) (lam : ℝ) : ℝ :=
  lam * (mean B (S₁.vec lam) - mean B (S₀.vec lam))

/-- The gap is the sum of the two parts. -/
theorem split (S₀ S₁ : Branch (family E B)) (lam : ℝ) :
    gap S₀ S₁ lam = electric S₀ S₁ lam + magnetic S₀ S₁ lam := by
  simp only [gap, electric, magnetic, Branch.level_split]; ring

/-- The gap moves by the difference of the magnetic means. -/
theorem gap_deriv (S₀ S₁ : Branch (family E B)) {lam : ℝ} {v₀ v₁ : H}
    (symE : ∀ x y, ⟪E x, y⟫ = ⟪x, E y⟫) (symB : ∀ x y, ⟪B x, y⟫ = ⟪x, B y⟫)
    (h₀ : HasDerivAt S₀.vec v₀ lam) (h₁ : HasDerivAt S₁.vec v₁ lam) :
    HasDerivAt (gap S₀ S₁) (mean B (S₁.vec lam) - mean B (S₀.vec lam)) lam :=
  HasDerivAt.sub (S₁.level_deriv symE symB h₁) (S₀.level_deriv symE symB h₀)

/-- The magnetic part is the slope of the gap in `log lam`. -/
theorem magnetic_eq (S₀ S₁ : Branch (family E B)) {lam : ℝ} {v₀ v₁ : H}
    (symE : ∀ x y, ⟪E x, y⟫ = ⟪x, E y⟫) (symB : ∀ x y, ⟪B x, y⟫ = ⟪x, B y⟫)
    (h₀ : HasDerivAt S₀.vec v₀ lam) (h₁ : HasDerivAt S₁.vec v₁ lam) :
    magnetic S₀ S₁ lam = lam * deriv (gap S₀ S₁) lam := by
  rw [(gap_deriv S₀ S₁ symE symB h₀ h₁).deriv, magnetic]

/-- The electric part is the gap minus that slope. -/
theorem electric_eq (S₀ S₁ : Branch (family E B)) {lam : ℝ} {v₀ v₁ : H}
    (symE : ∀ x y, ⟪E x, y⟫ = ⟪x, E y⟫) (symB : ∀ x y, ⟪B x, y⟫ = ⟪x, B y⟫)
    (h₀ : HasDerivAt S₀.vec v₀ lam) (h₁ : HasDerivAt S₁.vec v₁ lam) :
    electric S₀ S₁ lam = gap S₀ S₁ lam - lam * deriv (gap S₀ S₁) lam := by
  rw [← magnetic_eq S₀ S₁ symE symB h₀ h₁, split]; ring

/-! ## Units of the lattice Hamiltonian

`(s/2) E + (1/s) B = (s/2) (E + lam • B)` with `lam = 2/s^2` and `s` the squared
coupling. -/

/-- The mass in units of the cutoff at squared coupling `s`. -/
def mass (S₀ S₁ : Branch (family E B)) (s : ℝ) : ℝ := s/2 * gap S₀ S₁ (2/s^2)

/-- The electric part of the mass. -/
def kinetic (S₀ S₁ : Branch (family E B)) (s : ℝ) : ℝ := s/2 * electric S₀ S₁ (2/s^2)

/-- The magnetic part of the mass. -/
def potential (S₀ S₁ : Branch (family E B)) (s : ℝ) : ℝ := s/2 * magnetic S₀ S₁ (2/s^2)

/-- The mass is the sum of its two parts. -/
theorem mass_split (S₀ S₁ : Branch (family E B)) (s : ℝ) :
    mass S₀ S₁ s = kinetic S₀ S₁ s + potential S₀ S₁ s := by
  simp only [mass, kinetic, potential, split]; ring

/-- The slope of the mass in the squared coupling is the difference of its
parts divided by the squared coupling. -/
theorem mass_deriv (S₀ S₁ : Branch (family E B)) {s : ℝ} {v₀ v₁ : H} (hs : s ≠ 0)
    (symE : ∀ x y, ⟪E x, y⟫ = ⟪x, E y⟫) (symB : ∀ x y, ⟪B x, y⟫ = ⟪x, B y⟫)
    (h₀ : HasDerivAt S₀.vec v₀ (2/s^2)) (h₁ : HasDerivAt S₁.vec v₁ (2/s^2)) :
    HasDerivAt (mass S₀ S₁) ((kinetic S₀ S₁ s - potential S₀ S₁ s)/s) s := by
  have hin : HasDerivAt (fun u : ℝ => 2/u^2) (-4/s^3) s := by
    have h := ((hasDerivAt_pow 2 s).inv (pow_ne_zero 2 hs)).const_mul (2:ℝ)
    have hf : (fun u : ℝ => 2/u^2) = fun u : ℝ => 2 * (u^2)⁻¹ := by
      funext u; rw [div_eq_mul_inv]
    rw [hf]
    refine h.congr_deriv ?_
    field_simp
    ring
  have hg := gap_deriv S₀ S₁ symE symB h₀ h₁
  have hc : HasDerivAt (gap S₀ S₁ ∘ fun u : ℝ => 2/u^2)
      ((mean B (S₁.vec (2/s^2)) - mean B (S₀.vec (2/s^2))) * (-4/s^3)) s :=
    HasDerivAt.comp s hg hin
  have hm : HasDerivAt (fun u : ℝ => u/2 * (gap S₀ S₁ ∘ fun u : ℝ => 2/u^2) u)
      (1/2 * gap S₀ S₁ (2/s^2) + s/2 *
        ((mean B (S₁.vec (2/s^2)) - mean B (S₀.vec (2/s^2))) * (-4/s^3))) s :=
    ((hasDerivAt_id' s).div_const 2).mul hc
  refine hm.congr_deriv ?_
  rw [split S₀ S₁]
  simp only [kinetic, potential, magnetic]
  field_simp
  ring

end YMMassGap.Compensation
