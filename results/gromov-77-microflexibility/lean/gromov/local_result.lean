module

public import gromov.submersion

@[expose] public section

/-! A sharp theorem for entire Euclidean domains. The density assertion
here is for perturbation parameters in a fixed finite-dimensional family.
It holds without compactness of the domain. -/

set_option autoImplicit false
noncomputable section

open Gromov.Universal Module

namespace Gromov.Jets.RealChart

variable {n q k : ℕ} {O : Set (Space n)} {p : O} {ι : Type} [Fintype ι]

def Covered (k : ℕ) (b : RingX n q) : Prop :=
  ∃ G : Finset (RingX n q), ∀ z : Point n q ℝ, z b = 0 →
    ∃ (g : Fin (n+1) → RingX n q) (u : Fin (n+1) → Index n q),
      (∀ i, g i ∈ G ∧ g i ∈ coeffs n q k ∧ z (g i) = 0 ∧
        u i ∈ level n q k) ∧ (jac z g u).det ≠ 0

def Clear (b : RingX n q) (Z : Fields p q) : Prop :=
  ∀ x : O, raw Z x b ≠ 0

theorem avoid {hO : IsOpen O} {b : RingX n q} (hb : Covered k b)
    {Y : ι → Fields p q} (hY : Rich hO k Y) (hp : 0 < finrank ℝ (Params ι))
    (Z : Fields p q) : Dense {u : Params ι | Clear b (Z + vary Y u)} := by
  classical
  obtain ⟨G,hG⟩ := hb
  let S : Set (Params ι × Space n) :=
    {w | ∃ x : O, w.2 = x.val ∧ raw (Z + vary Y w.1) x b = 0}
  let f : (Fin (n+1) → ↥G) → Params ι × Space n → Fin (n+1) → ℝ :=
    fun a w i => scan Z Y (a i).val w
  have he : ∀ w ∈ S, ∃ a, w ∈ Avoid.regular (f a) := by
    rintro ⟨u,y⟩ ⟨x,hy,hx⟩
    change y = x.val at hy
    subst y
    obtain ⟨g,t,hg,hj⟩ := hG _ hx
    exact ⟨fun i => ⟨g i,(hg i).1⟩,regular_at hY Z u x g t (fun i => (hg i).2) hj⟩
  apply (Avoid.simultaneous hp S f he).mono
  intro u hu x hx
  exact hu x.val ⟨x,rfl,hx⟩

abbrev Parameters (n q : ℕ) := ↥(level n q (limit n))

lemma parameters_pos (hn : 0 < n) (hq : slots n < q) :
    0 < finrank ℝ (Params (Parameters n q)) := by
  rw [finrank_pi]
  apply Fintype.card_pos_iff.mpr
  let i : Fin n := ⟨0,hn⟩
  let r : Fin q := ⟨0,lt_of_le_of_lt (Nat.zero_le _) hq⟩
  refine ⟨⟨(r,unitMI i),mem_level.mpr ⟨?_,?_⟩⟩⟩
  · intro h
    have := congrFun h i
    simp [unitMI] at this
  · change deg (unitMI i) ≤ start n + n
    rw [single_deg]
    omega

def underlying (Z : Fields p q) : Fin q → O → ℝ := fun r => (Z r).val

/-- A common denominator and finite differential prescription work on
every chart. One fixed perturbation family per chart suffices for every
starting field. The dense parameters avoid all bad points at once. -/
theorem local_certificate (hn : 0 < n) (hq : slots n < q) :
    ∃ b ∈ coeffs n q (limit n), ∃ A : Plan.System n q,
      Plan.Inverts A b ∧ Covered (limit n) b ∧
      ∀ (O : Set (Space n)), IsOpen O → ∀ p : O,
        (∀ Z : Fields p q, Clear b Z → HasInverse p (underlying Z)) ∧
        ∃ Y : Parameters n q → Fields p q, ∀ Z : Fields p q,
          Dense {u : Params (Parameters n q) | Clear b (Z + vary Y u)} := by
  obtain ⟨b,hb,A,hA,hcov⟩ := Plan.uniform hn hq
  refine ⟨b,hb,A,hA,hcov,?_⟩
  intro O hO p
  obtain ⟨Y,hY⟩ := rich_family hO p q (limit n)
  exact ⟨fun Z hZ => actual_inverse hO _ (fun r => (Z r).property) A b hA hZ,
    Y,avoid hcov hY (parameters_pos hn hq)⟩

theorem dense_inverse (hn : 0 < n) (hq : slots n < q) (hO : IsOpen O) (p : O) :
    ∃ Y : Parameters n q → Fields p q, ∀ Z : Fields p q,
      Dense {u : Params (Parameters n q) | HasInverse p (underlying (Z + vary Y u))} := by
  obtain ⟨b,_,_,_,_,h⟩ := local_certificate hn hq
  obtain ⟨hi,Y,hY⟩ := h O hO p
  exact ⟨Y,fun Z => (hY Z).mono (fun _ hu => hi _ hu)⟩

/-- Exact threshold for existence on each nonempty real open domain.
In the positive range the stronger dense-parameter conclusion holds. -/
theorem sharp_domain (hn : 0 < n) (hO : IsOpen O) (p : O) (q : ℕ) :
    (∃ X : Fin q → O → ℝ, (∀ r, Smooth p (X r)) ∧ HasInverse p X) ↔
      n * (n+1) / 2 < q := by
  constructor
  · rintro ⟨X,hX,R,hR⟩
    exact necessary_dimension hO p hn X hX R hR
  · intro hq
    obtain ⟨Y,hY⟩ := dense_inverse hn hq hO p
    obtain ⟨u,hu⟩ := (hY 0).nonempty
    let Z := (0 : Fields p q) + vary Y u
    exact ⟨underlying Z,fun r => (Z r).property,hu⟩

theorem sharp_four {O : Set (Space 4)} (hO : IsOpen O) (p : O) (q : ℕ) :
    (∃ X : Fin q → O → ℝ, (∀ r, Smooth p (X r)) ∧ HasInverse p X) ↔ 11 ≤ q :=
  sharp_domain (by decide) hO p q

end Gromov.Jets.RealChart
end
