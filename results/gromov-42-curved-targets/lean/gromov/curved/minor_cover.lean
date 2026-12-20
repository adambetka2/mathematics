module

public import gromov.curved.minor_plane
public import gromov.curved.minor_transverse

@[expose] public section

/-! A finite cover of all failures of the stacked test at an immersed jet by regular incidences of codimension 2q + 3. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Minor

variable {n q : ℕ}

open Gromov.Jets Gromov.Jets.RealChart Gromov.Universal

open Gromov.Curved.FreeMap

open Module
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {O : Set (R n)} {Z : P × R n → Frame n q} {L : P × R n → Rate n q}
    {p : P} {x : R n} {b c : Vec n} {i : Tag n}

abbrev Label (n q : ℕ) := Tag n × (Tag n ⊕ Fin n × Option (Fin n × Option (Fin q)))

def plus (Z : P × R n → Frame n q) (L : P × R n → Rate n q)
    (l : Label n q) (z : Source P n) : Output q × ℝ :=
  match l with
  | (i,.inl t) => (joint Z L i none z,secondNorm t z)
  | (i,.inr (j,none)) => (joint Z L i (some j) z,diagonal j z.2.2.1)
  | (i,.inr (j,some (k,none))) => (joint Z L i (some j) z,plane j k z.2.2.1)
  | (i,.inr (j,some (k,some r))) => (joint Z L i (some j) z,side Z L i k z r)

lemma covered (hn : 2 ≤ n) (hq : Fintype.card (Tag n) ≤ q)
    (hZ : ContDiffAt ℝ ∞ Z (p,x)) (hL : ContDiffAt ℝ ∞ L (p,x))
    (h : Function.Surjective (fderiv ℝ Z (p,x))) (hl : High Z L (p,x))
    (ht : Separate Z L (p,x))
    (hi : b i = 1) (hb : columns _ _ (Z (p,x)) b = 0)
    (hnz : ∃ s, b (.inr s) ≠ 0)
    (hh : ∀ j, diffRes i (Z (p,x)) (L (p,x) (axis j b)) = 0) :
    ∃ c l, (p,x,b,c) ∈ Avoid.regular (plus Z L l) := by
  by_cases hs : Single (Z (p,x)) i
  · obtain ⟨s,hs'⟩ := hnz
    obtain ⟨j,hj⟩ := axis_ne hs'
    obtain ⟨c,hc,he⟩ := moves hb hi hs (hh j)
    by_cases hz : axis j b j = 0
    · exact ⟨c,(i,.inr (j,none)),coeff_regular hZ hL h hl hi hc hb hj he
        (diagonal j).contDiff hz (by rw [(diagonal j).fderiv]; exact hz) (diagonal_ne j b)⟩
    obtain ⟨k,hk⟩ : ∃ k : Fin n, k ≠ j := by
      by_cases hj0 : j.val = 0
      · exact ⟨⟨1,by omega⟩,fun e => by have he' := congrArg Fin.val e; simp [hj0] at he'⟩
      exact ⟨⟨0,by omega⟩,fun e => hj0 (congrArg Fin.val e.symm)⟩
    by_cases ha : plane j k b = 0
    · exact ⟨c,(i,.inr (j,some (k,none))),coeff_regular hZ hL h hl hi hc hb hj he
        (smooth_plane j k) ha (plane_zero ha) (plane_ne hz hk)⟩
    obtain ⟨r,hr⟩ := side_regular hZ hL h hl hi hc hb hj he hq hs ht (plane_indep ha) (hh k)
    exact ⟨c,(i,.inr (j,some (k,some r))),hr⟩
  unfold Single at hs
  push Not at hs
  obtain ⟨c,hc,he,hn'⟩ := hs
  obtain ⟨l,hl'⟩ := Function.ne_iff.mp hn'
  change c l ≠ 0 at hl'
  let a := (c l)⁻¹ • c
  have ha : a l = 1 := inv_mul_cancel₀ hl'
  exact ⟨a,(i,.inl l),double_regular hZ hL h hi (by simp [a,hc]) hb (by simp [a,he]) ha⟩

end Gromov.Curved.Minor
end
