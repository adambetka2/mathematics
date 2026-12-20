module

public import gromov.curved.mixed.saturation

@[expose] public section

/-! A compensating first block keeps the quadratic fixed while the mixed bracket moves to its prescribed value. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Mixed

variable {K : Type} [Field K] [CharZero K]
variable {U : Data K}

def adjust (r : K) (N : Block K) : Data K :=
  (fun i => -(r * axial N i),N,0)

omit [CharZero K] in
lemma adjust_zero (r : K) (N : Block K) (i : H) :
    quadLine (adjust r N) r i = 0 := by simp [adjust,quadLine]

variable {R : Type} [CommRing R] {p : R →+* K} {P : R → R → R} {f g : H → R}

lemma outer_skew (hP : ∀ x y, P x y = -P y x)
    (i j : H) : p (P (g i) (g j)) = skewOf (encode P p f g).2.2 i j := by
  have hh (i : H) : p (P (g i) (g i)) = 0 := by
    have hu := congrArg p (hP (g i) (g i))
    rw [map_neg] at hu
    linear_combination hu / 2
  fin_cases i <;> fin_cases j <;> simp [encode,skewOf,nxt,prv,hh] <;> rw [hP,map_neg]

lemma cross_change (hP : ∀ x y, P x y = -P y x) {r : K} {δ : Derivation ℚ K K}
    {V : Data K} (h : Evolves (encode P p f g) δ V) (hr : δ r = 0)
    (hc : ∀ i, V.2.2 i = 0) (i j : H) :
    δ (atBlock p r (crossBlock P f g) i j) = V.2.1 i j := by
  rw [read_cross,outer_skew (f := f) hP,map_sub,h.2.1,Derivation.leibniz,hr,smul_zero,add_zero]
  have hh : δ (skewOf (encode P p f g).2.2 i j) = 0 := by
    fin_cases i <;> fin_cases j <;> simp [skewOf,h.2.2,hc]
  rw [hh,smul_zero,sub_zero]

section
open Quadratic Ambient Ambient.Adapter Matrix LinearMap Module Gromov.Jets
variable {n q : ℕ} {ν : Type} [Fintype ν]
    {p' : Pol n q →+* K} {ξ : Fin n → K}
    {M : Matrix ν (SymSlot n) K} {b c : Sym n K} {t : SymSlot n}

open MvPolynomial
variable {d : ℕ} {A : Adapter p' ν} (B : Board A ξ d)
open Gromov.Curved.Conormal.Pencil (raw reads brackets atSymbol_field samples)

variable (k : Bool) (r : K)

def blockB := atBlock (eval₂Hom p' ξ) r
    (crossBlock (poisson (horizontal q)) (column B k) (column B (!k)))

def blockT := atBlock (eval₂Hom p' ξ) r
    (triple (poisson (horizontal q)) (column B k) (column B (!k)))

theorem first_steer (hn : 8 ≤ n) (hq : 0 < q)
    (h : Gap A.mat ξ b c t) (hf : Slice.Freedom p' ξ)
    (hz : ∀ j, quadLine (info B k) r j = 0) :
    ∃ δ : Derivation ℚ K K, ∀ i j, δ (blockB B k r i j) = sampleB K i j - blockB B k r i j := by
  let N := sampleB K - blockB B k r
  obtain ⟨v,hv,he⟩ := raw_data B k hn h (adjust r N)
  obtain ⟨δ,_,hr,hd,_⟩ := full B k hn hq h hf hz hv (by rw [he]; exact adjust_zero _ _) ∅
  rw [he] at hd
  exact ⟨δ,cross_change anti hd hr (fun _ => rfl)⟩
end

end Gromov.Curved.Conormal.Mixed
end
