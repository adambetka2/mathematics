module

public import gromov.curved.mixed.quartic
public import gromov.curved.mixed.member

@[expose] public section

/-! The fourth-derivative response of a nested bracket is the product of two momentum evaluations with a quadratic form in the same direction. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Mixed

open Quadratic Ambient Ambient.Adapter Matrix LinearMap Module Gromov.Jets
variable {n q : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {M : Matrix ν (SymSlot n) K} {b c : Sym n K} {t : SymSlot n}

open MvPolynomial
variable {d : ℕ} {A : Adapter p ν} (B : Board A ξ d)
open Gromov.Curved.Conormal.Pencil (raw reads brackets atSymbol_field samples)

variable (k : Bool) (r : K)

def nest (a b c : Quadratic.I) :=
  poisson (horizontal q) (B.six a) (brackets B b c)

def momentum (w : Vec n K) (a : Quadratic.I) := w ⬝ᵥ B.v a

def responseAt (w : Vec n K) (a : Quadratic.I) :=
  p A.scale * B.amp 2 w a

lemma nested (u : Fin n → Pol n q) (hu : Integral u) (a b c : Quadratic.I) :
    eval₂Hom p ξ (dx (B.V 2 u 2) (nest B a b c)) =
      momentum B (p ∘ u) a * (momentum B (p ∘ u) b * responseAt B (p ∘ u) c -
        momentum B (p ∘ u) c * responseAt B (p ∘ u) b) := by
  have he : Shift (horizontal q) (B.V 2 u) u := shifts _ hu
  rw [nest,leading (k := 1) he (still_six₂ B 2 u a) (still_bracket B 2 u hu b c),
    B.still_six,mul_zero,sub_zero,brackets,leading (k := 0) he (B.still_six 2 u b)
      (B.still_six 2 u c)]
  simp only [map_mul,map_sub,B.speed_eq,B.shift_six,momentum,responseAt]
  ring

lemma response_col (w : Vec n K) (j : H) :
    responseAt B w (index k j) = p A.scale * quad (B.vec k) w * (unit 2 : H → K) j := by
  cases k <;> fin_cases j <;> simp [responseAt,Board.amp,index,unit,fstCol,sndCol]

lemma delta_response (w : Vec n K) (j : H) :
    responseAt B w (index k j) - r * responseAt B w (index (!k) j) =
      p A.scale * quad (member B k r) w * (unit 2 : H → K) j := by
  rw [response_col,response_col,quad_member]
  ring

def ChangesNest (w : Vec n K) (δ : Derivation ℚ K K) :=
  ∀ a b c, δ (eval₂Hom p ξ (nest B a b c)) =
    momentum B w a * (momentum B w b * responseAt B w c - momentum B w c * responseAt B w b)

theorem realize_fourth (hn : 8 ≤ n) (hq : 0 < q)
    (h : Gap A.mat ξ b c t) (hf : Slice.Freedom p ξ)
    (hz : ∀ j, quadLine (info B k) r j = 0)
    (u : Fin n → Pol n q) (hu : Integral u) :
    ∃ δ : Derivation ℚ K K, δ r = 0 ∧ (∀ i j, δ (blockB B k r i j) = 0) ∧
      ChangesNest B (p ∘ u) δ := by
  classical
  let S := Finset.univ.biUnion (fun a => samples (nest B a))
  have he : readData B k (p ∘ B.V 2 u 2) = 0 := by
    change extract k (reads B (p ∘ B.V 2 u 2)) = 0
    rw [fourth_zero B 2 u hu]; rfl
  have hr : p ∘ B.V 2 u 2 ∈ raw A := raw_fourth _ _ hn
  obtain ⟨δ,hi,hδ,hd,hs⟩ := full B k hn hq h hf hz hr (by rw [he]; simp [quadLine,axial]) S
  rw [he] at hd
  refine ⟨δ,hδ,cross_change anti hd hδ (fun _ => rfl),?_⟩
  intro a b c
  rw [atSymbol_field (F := nest B a) (v := p ∘ B.V 2 u 2) δ hi
    (fun f hm => hs f (Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,hm⟩)),
      Pencil.atSymbol_push,nested B u hu]

end Gromov.Curved.Conormal.Mixed
end
