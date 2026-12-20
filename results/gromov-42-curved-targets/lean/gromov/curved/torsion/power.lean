module

public import gromov.curved.torsion.support
public import Mathlib.RingTheory.Finiteness.Ideal

@[expose] public section

/-! Finite generation is used only for the ideal of six entries. A common power is contained in the local annihilator. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Torsion

open Descent

lemma local_radical {R : Type} [CommRing R] {I P : Ideal R} (pp : P.IsPrime) {f : R}
    (hf : ∀ J ∈ I.minimalPrimes, J ≤ P → f ∈ J) :
    f ∈ Ideal.radical (sat I pp) := by
  let S : Submonoid R := {
    carrier := {u | ∃ d ∉ P, ∃ a : ℕ, u = d * f^a}
    one_mem' := ⟨1, pp.one_notMem, 0, by simp⟩
    mul_mem' := by
      rintro u v ⟨d,hd,a,rfl⟩ ⟨e,he,b,rfl⟩
      exact ⟨d*e, pp.mul_notMem hd he, a+b, by rw [pow_add]; ring⟩ }
  have nd : ¬Disjoint (I : Set R) S := by
    intro dis
    obtain ⟨Q,hq,hl,hdis⟩ := Ideal.exists_le_prime_disjoint I S dis
    have le : Q ≤ P := by
      intro r hr
      by_contra hn
      exact Set.disjoint_left.mp hdis hr ⟨r, hn, 0, by simp⟩
    obtain ⟨J,hj,hJ⟩ := Ideal.exists_minimalPrimes_le hl
    exact Set.disjoint_left.mp hdis (hJ (hf J hj (hJ.trans le))) ⟨1, pp.one_notMem, 1, by simp⟩
  obtain ⟨u,hu,d,hd,a,eq⟩ := Set.not_disjoint_iff.mp nd
  exact ⟨a,d,hd,by rw [smul_eq_mul,← eq]; exact hu⟩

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

def entries := Ideal.span (Set.range B.six)

def localAnn (ψ : RingS n q →+* K) : Ideal (RingS n q) :=
  sat (ann n q) (RingHom.ker_isPrime ψ)

theorem power [IsAlgClosed K] (hn : 9 ≤ n) (hq : 0 < q)
    (h : Room A.mat ξ b c t 3) (hf : Slice.Freedom p ξ)
    (hs : ∀ s, (A.bundle.submatrix s _root_.id).det ∈ ann n q) :
    ∃ m : ℕ, (entries B)^m ≤ localAnn (eval₂Hom p ξ) := by
  apply Ideal.exists_pow_le_of_le_radical_of_fg
  · apply Ideal.span_le.mpr
    rintro _ ⟨a,rfl⟩
    exact local_radical (RingHom.ker_isPrime _) (fun _ hj ht => supported B hn hq h hf hj ht hs a)
  exact Submodule.fg_span (Set.finite_range B.six)

omit [CharZero K] in
lemma local_bracket {ψ : RingS n q →+* K} (hl : ann n q ≤ RingHom.ker ψ)
    {f g : RingS n q} (hf : f ∈ localAnn ψ) (hg : g ∈ localAnn ψ) :
    ψ (poisson (horizontal q) f g) = 0 := by
  obtain ⟨a,ha,ha'⟩ := hf
  obtain ⟨b,hb,hb'⟩ := hg
  rw [smul_eq_mul] at ha' hb'
  have hu : ψ f = 0 := (mul_eq_zero.mp ((map_mul ψ a f).symm.trans (hl ha'))).resolve_left ha
  have hv : ψ g = 0 := (mul_eq_zero.mp ((map_mul ψ b g).symm.trans (hl hb'))).resolve_left hb
  have he : ψ (poisson (horizontal q) (a*f) (b*g)) = 0 := hl (Graded.involutive ha' hb')
  simp only [p_left,p_right,map_add,map_mul,hu,hv,mul_zero,zero_add] at he
  exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hb)).resolve_right ha

theorem nonzero (hn : 9 ≤ n) (hq : 0 < q)
    (h : Room A.mat ξ b c t 3) (hf : Slice.Freedom p ξ)
    (hl : ann n q ≤ RingHom.ker (eval₂Hom p ξ)) :
    ¬entries B ≤ localAnn (eval₂Hom p ξ) := by
  intro ht
  have hh (j l) : Mixed.column B l j ∈ localAnn (eval₂Hom p ξ) := by
    rw [← view]
    exact ht (Ideal.subset_span (Set.mem_range_self _))
  have he : (info B false).2.1 = 0 := by
    funext i j
    exact local_bracket hl (hh i false) (hh j true)
  apply (Coupled.lift B false 0 hn hq h hf).plain.impossible
  intro y
  rw [he]
  simp [Mixed.test,pairing]

end Gromov.Curved.Conormal.Torsion
end
