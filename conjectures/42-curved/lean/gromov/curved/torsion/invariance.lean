module

public import gromov.curved.coupled.boundary

@[expose] public section

/-! A minimal prime over the graded annihilator is preserved by each residual minor after clearing the pivot. This only uses the bracket on the annihilator. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Torsion

open Quadratic Ambient Ambient.Adapter Matrix LinearMap Module Gromov.Jets
variable {n q : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {M : Matrix ν (SymSlot n) K} {b c : Sym n K} {t : SymSlot n}

open MvPolynomial
variable {d : ℕ} {A : Adapter p ν} (B : Board A ξ d)

open Many (Room)
open Mixed Ambient.Graded SymbolPair
open Gromov.Curved.Conormal.Pencil (raw reads brackets atSymbol_field samples)

variable (k : Bool) (r : K)

variable {J : Ideal (RingS n q)}

lemma clears_minor (i : Cut) : B.Z.det * Quadratic.minor B.six i ∈ ann n q := by
  obtain ⟨_,_,hh⟩ := layers_of i (frozen_gen B) (relations B)
  exact clears (SymbolPair.span B) (fun j => ⟨_,hh j⟩)

def wedge (i : Cut) :=
  Mixed.column B k (nxt i) * Mixed.column B (!k) (prv i) -
    Mixed.column B k (prv i) * Mixed.column B (!k) (nxt i)

lemma wedge_mem (i : Cut) : B.Z.det * wedge B k i ∈ ann n q := by
  let L := ann n q
  have hh (j : Cut) := clears_minor B j
  have ha := hh 0
  have hb := hh 1
  have hc := hh 2
  change B.Z.det * (B.out 0 false * B.out 1 true - B.out 0 true * B.out 1 false) ∈ L at ha
  change B.Z.det * (B.out 0 false * B.out 2 true - B.out 0 true * B.out 2 false) ∈ L at hb
  change B.Z.det * (B.out 1 false * B.out 2 true - B.out 1 true * B.out 2 false) ∈ L at hc
  cases k <;> fin_cases i <;> simp [wedge,Mixed.column,nxt,prv]
  · rwa [mul_comm (B.out 2 false)]
  · convert L.neg_mem hb using 1; ring
  · rwa [mul_comm (B.out 1 false)]
  · convert L.neg_mem hc using 1; ring
  · rwa [mul_comm (B.out 2 true)]
  convert L.neg_mem ha using 1; ring

lemma preserves (hj : J ∈ (ann n q).minimalPrimes)
    (hl : J ≤ RingHom.ker (eval₂Hom p ξ)) (i : Cut) (x : RingS n q) (hx : x ∈ J) :
    poisson (horizontal q) (wedge B k i) x ∈ J := by
  have hu : B.Z.det ∉ J := fun h => B.determinant (hl h)
  have he := wedge_mem B k i
  have hm := (hj.1.1.mem_or_mem (hj.1.2 he)).resolve_left hu
  have hh := minimal_stable hj (hamiltonian (horizontal q) (B.Z.det * wedge B k i))
    (fun y hy => by rw [hamiltonian_apply]; exact Graded.involutive he hy) x hx
  rw [hamiltonian_apply,p_left] at hh
  have ht := (J.add_mem_iff_right (J.mul_mem_left _ hm)).mp hh
  exact (hj.1.1.mem_or_mem ht).resolve_right hu

end Gromov.Curved.Conormal.Torsion
end
