module

public import gromov.quantum.gtg.evolution.transfer

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Topology
open Finset Set Real
namespace Gromov.Quantum.GTG.Evolution

namespace Slab

/-- Finite spatial three-torus. One application of push adds one Euclidean time layer. -/
abbrev Site (L : ℕ) := Fin 3 → Fin (L+1)
abbrev Slice (L : ℕ) (S : Type) := Site L → S

variable {L : ℕ} {S : Type} [Fintype S] [Nonempty S]

def nextSite (x : Site L) (i : Fin 3) : Site L :=
  fun j => if i = j then x j + 1 else x j

omit [Fintype S] [Nonempty S] in
def potential (v : S → ℝ) (m g : ℝ) (φ : Slice L S) :=
  ∑ x, ((∑ i, (v (φ (nextSite x i)) - v (φ x))^2)/2 +
    m^2 * v (φ x)^2/2 + g * v (φ x)^4)

omit [Fintype S] [Nonempty S] in
def action (v : S → ℝ) (m g : ℝ) (φ ψ : Slice L S) :=
  (potential v m g φ + potential v m g ψ + ∑ x, (v (φ x) - v (ψ x))^2)/2

def kernel (v : S → ℝ) (m g : ℝ) (φ ψ : Slice L S) :=
  exp (-action v m g φ ψ)

omit [Fintype S] [Nonempty S] in
theorem symmetric (v : S → ℝ) (m g : ℝ) (φ ψ : Slice L S) :
    kernel v m g φ ψ = kernel v m g ψ φ := by
  unfold kernel action
  rw [add_comm (potential v m g φ)]
  have he (x : Site L) : (v (φ x) - v (ψ x))^2 = (v (ψ x) - v (φ x))^2 := by ring
  simp_rw [he]

def reading {X : Type*} [Fintype X] (K : X → X → ℝ) (n : ℕ) (h f : X → ℝ) (x : X) :=
  (push K)^[n] (fun y => f y * h y) x / (push K)^[n] h x

/-- The rate depends on the temporal action only. Arbitrary on-site and
spatial weights cancel from this bound at fixed spatial volume. -/
theorem quartic_mixing (v : S → ℝ) (L : ℕ) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ (m g : ℝ) (h f : Slice L S → ℝ), (∀ y, 0 < h y) →
      ∀ a b : ℝ, (∀ y, a ≤ f y ∧ f y ≤ b) → ∀ (n : ℕ) (x y : Slice L S),
        |reading (kernel v m g) n h f x - reading (kernel v m g) n h f y| ≤
          q^n * (b-a) := by
  classical
  let T := fun φ ψ : Slice L S => (∑ x, (v (φ x) - v (ψ x))^2)/2
  let B := fun φ ψ => exp (-T φ ψ)
  obtain ⟨p,_,hm⟩ := exists_max_image (univ : Finset (Slice L S × Slice L S))
    (fun z => T z.1 z.2) univ_nonempty
  let α := B p.1 p.2
  have low (x y : Slice L S) : α ≤ B x y :=
    exp_le_exp.mpr (neg_le_neg (hm (x,y) (mem_univ _)))
  have high (x y : Slice L S) : B x y ≤ 1 := by
    apply exp_le_one_iff.mpr
    apply neg_nonpos.mpr
    unfold T
    positivity
  refine ⟨1-α,sub_nonneg.mpr (high p.1 p.2),sub_lt_self _ (exp_pos _),?_⟩
  intro m g h f hp a b hf n x y
  let d := fun φ : Slice L S => exp (-potential v m g φ/2)
  have factor (φ ψ : Slice L S) : kernel v m g φ ψ = d φ * (B φ ψ * d ψ) := by
    unfold kernel action d B T
    rw [← exp_add, ← exp_add]
    congr 1
    ring
  obtain ⟨ph,l,r,he,hr⟩ := weighted_squeeze d (fun _ => exp_pos _) factor low high
    (exp_pos _) h (fun z => f z*h z) hp
    (a := a) (b := b) (fun z => ⟨mul_le_mul_of_nonneg_right (hf z).1 (hp z).le,
      mul_le_mul_of_nonneg_right (hf z).2 (hp z).le⟩) n
  have interval (z : Slice L S) :
      l ≤ reading (kernel v m g) n h f z ∧ reading (kernel v m g) n h f z ≤ r :=
    ⟨(le_div_iff₀ (ph z)).mpr (hr z).1, (div_le_iff₀ (ph z)).mpr (hr z).2⟩
  rw [← he]
  exact abs_le.mpr ⟨by linarith [(interval x).1,(interval y).2],
    by linarith [(interval x).2,(interval y).1]⟩

end Slab

end Gromov.Quantum.GTG.Evolution
