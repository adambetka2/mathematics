module

public import gromov.curved.curve_reader
public import gromov.curved.real_jets
public import gromov.curved.self

@[expose] public section

/-! A fixed family spans the value, velocity, acceleration and third derivative at every point. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Curve

variable {n q : ℕ}

variable {G : R q × R q → R q} {h : R q → Mat q}

open Gromov.Universal Gromov.Jets Gromov.Jets.RealChart Gromov.Compare

abbrev whole : Set (R 1) := Set.univ
def mi (j : ℕ) : MI 1 := fun _ => j
def pack (z : J q) (t : Index 1 q) :=
  match t.2 0 with
  | 0 => z.1.1 t.1
  | 1 => z.1.2 t.1
  | 2 => z.2.1 t.1
  | _ => z.2.2 t.1

def indices (q : ℕ) : Finset (Index 1 q) :=
  Finset.univ ×ˢ {mi 0,mi 1,mi 2,mi 3}

lemma sample_step (Z : Fields (center 1) q) (X : R 1 → R q) (hx : ContDiff ℝ ∞ X)
    (j : ℕ) (he : ∀ (x : whole) r, sample isOpen_univ (center 1) x (r,mi j) Z = X x.val r)
    (x : whole) (r : Fin q) :
    sample isOpen_univ (center 1) x (r,mi (j+1)) Z = prime X x.val r := by
  have hm : mi (j+1) = mi j + unitMI (0 : Fin 1) := by
    funext a
    rw [Subsingleton.elim a 0]
    simp [mi,unitMI]
  rw [sample_apply]
  change lift _ (Z r).val x (mi (j+1)) = _
  rw [hm,← (lift_regular (Z r).property isOpen_univ).deriv]
  have hs : (fun y : whole => lift (center 1) (Z r).val y (mi j)) = fun y => X y.val r :=
    funext fun y => (sample_apply isOpen_univ y (r,mi j) Z).symm.trans (he y r)
  rw [hs]
  exact partial_eq isOpen_univ (center 1) x (fun y => hx.contDiffAt) 0 r

lemma present {X : R 1 → R q} (hx : ContDiff ℝ ∞ X)
    (Z : Fields (center 1) q) (hz : ∀ (x : whole) r, (Z r).val x = X x.val r)
    (x : whole) (z : J q)
    (he : ∀ t ∈ indices q, sample isOpen_univ (center 1) x t Z = pack z t) :
    state X x.val = z := by
  have h₀ (y : whole) r : sample isOpen_univ (center 1) y (r,mi 0) Z = X y.val r := by
    rw [sample_apply]
    exact (lift_zero (Z r).property isOpen_univ _).trans (hz y r)
  have h₁ := sample_step Z X hx 0 h₀
  have h₂ := sample_step Z _ (prime_smooth hx) 1 h₁
  have h₃ := sample_step Z _ (prime_smooth (prime_smooth hx)) 2 h₂
  exact Prod.ext (Prod.ext
    (funext fun r => (h₀ x r).symm.trans (he (r,mi 0) (by simp [indices])))
    (funext fun r => (h₁ x r).symm.trans (he (r,mi 1) (by simp [indices]))))
    (Prod.ext
    (funext fun r => (h₂ x r).symm.trans (he (r,mi 2) (by simp [indices])))
    (funext fun r => (h₃ x r).symm.trans (he (r,mi 3) (by simp [indices]))))

lemma smooth_self {X : R n → R q} : SmoothMap n X ↔ ContDiff ℝ ∞ X := by
  constructor
  · intro hx
    exact contDiffOn_univ.mp (hx (std n))
  · intro hx c
    rw [only c]
    exact hx.contDiffOn

theorem directions (q : ℕ) :
    ∃ Y : ↥(indices q) → R 1 → R q, (∀ a, ContDiff ℝ ∞ (Y a)) ∧
      ∀ (x : R 1) (z : J q), ∃ u : Params ↥(indices q), state (adjust 0 Y u) x = z := by
  obtain ⟨B,hB⟩ := Poly.prescribe_family isOpen_univ (center 1) (indices q)
  let Y : ↥(indices q) → R 1 → R q := fun i x r => (B i r).val (retract (center 1) x)
  have hY (a) : ContDiff ℝ ∞ (Y a) := contDiff_iff_contDiffAt.mpr fun x =>
    contDiffAt_pi.mpr fun r => (show RealChart.Smooth (center 1) _ from (B a r).property)
      ⟨x,Set.mem_univ _⟩
  refine ⟨Y,hY,fun x z => ?_⟩
  let p : whole := ⟨x,Set.mem_univ _⟩
  obtain ⟨u,hu⟩ := hB p (pack z)
  have hs := smooth_self.mp (adjust_smooth (X := (0 : R 1 → R q)) (fun _ => contDiffOn_const)
    (fun i => smooth_self.mpr (hY i)) u)
  refine ⟨u,present hs (vary B u) ?_ p z hu⟩
  intro y r
  change (smoothRing (center 1)).val (vary B u r) y = _
  simp [adjust,vary,Fintype.linearCombination_apply,Finset.sum_apply,map_sum,Y]

end Gromov.Curved.Curve
end
