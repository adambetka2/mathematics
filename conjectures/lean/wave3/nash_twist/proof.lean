module
public import wave3.nash_twist.statement
public import wave3.differential_powers.polarization

@[expose] public section
noncomputable section
namespace Wave3.Twist
open Polynomial
abbrev Point := ℂ × ℂ × ℂ

def jet (f : ℂ[X]) (w : Point) :=
  w.2.1 * f.eval w.1 + w.2.2 * (derivative f).eval w.1

def jets : Submodule ℂ (Point → ℂ) where
  carrier := Set.range jet
  zero_mem' := ⟨0, by funext; simp [jet]⟩
  add_mem' := by
    rintro _ _ ⟨f,rfl⟩ ⟨g,rfl⟩
    exact ⟨f+g, by funext; simp [jet]; ring⟩
  smul_mem' := by
    rintro c _ ⟨f,rfl⟩
    exact ⟨C c * f, by funext; simp [jet]; ring⟩

def U (w : Point) := w.2.1
def V (w : Point) := w.2.2

theorem basic (f : ℂ[X]) : jet f ∈ jets := ⟨f,rfl⟩

theorem quadratic : V ^ 2 ∈ powers jets 2 := by
  have h : V ^ 2 = jet X ^ 2 - jet 1 * jet (X^2) := by
    funext w
    simp [V, jet]
    ring
  rw [h]
  have h₂ := combine (linear (basic 1)) (linear (basic (X^2)))
  norm_num at h₂
  exact Submodule.sub_mem _ (atom (basic X) 2) h₂

theorem cubic : V ^ 3 ∈ powers jets 3 := by
  have h : V ^ 3 = jet X ^ 3 - (3/2 : ℂ) • (jet 1 * jet X * jet (X^2))
        + (1/2 : ℂ) • (jet 1 ^ 2 * jet (X^3)) := by
    funext w
    simp [V, jet]
    ring
  rw [h]
  have h₁ := linear (basic 1)
  have h₂ := combine (combine h₁ (linear (basic X))) (linear (basic (X^2)))
  have h₃ := combine (atom (basic 1) 2) (linear (basic (X^3)))
  norm_num at h₂ h₃
  exact Submodule.add_mem _ (Submodule.sub_mem _ (atom (basic X) 3)
    (Submodule.smul_mem _ _ h₂)) (Submodule.smul_mem _ _ h₃)

theorem velocity (p : ℕ) (hp : 2 ≤ p) : V ^ p ∈ powers jets p := by
  match p with
  | 0 | 1 => omega
  | 2 => exact quadratic
  | 3 => exact cubic
  | n+4 =>
    rw [show n+4 = (n+2)+2 from rfl, pow_add]
    exact combine (velocity (n+2) (by omega)) quadratic

theorem polynomial_twist (p : ℕ) (hp : 2 ≤ p) :
    ∃ (m : ℕ) (e : Fin m → ℂ[X]), ∀ x u v : ℂ,
      ∑ i, (u * (e i).eval x + v * (derivative (e i)).eval x) ^ p = u ^ p + v ^ p := by
  have hu : U ∈ jets := ⟨1,by funext; simp [jet,U]⟩
  have h := Submodule.add_mem _ (atom hu p) (velocity p hp)
  obtain ⟨m,l,hl⟩ := unpack (fun c => IsAlgClosed.exists_pow_nat_eq c (by omega)) h
  have hr (i : Fin m) : ∃ f : ℂ[X], jet f = (l i).val := (l i).property
  choose e he using hr
  refine ⟨m,e,fun x u v => ?_⟩
  simpa only [← he, jet, Pi.add_apply, Pi.pow_apply, U, V] using hl (x,u,v)

end Wave3.Twist

theorem Wave3.gromov60 : Wave3.EntireTwist := by
  intro p hp
  obtain ⟨m,e,h⟩ := Wave3.Twist.polynomial_twist p hp
  refine ⟨m,fun i x => (e i).eval x,fun i x => ((e i).hasDerivAt x).differentiableAt,?_⟩
  intro x u v
  simpa only [fun i => ((e i).hasDerivAt x).deriv] using h x u v
