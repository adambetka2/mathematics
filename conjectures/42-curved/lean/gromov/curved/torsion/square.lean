module

public import gromov.curved.torsion.wedge
public import gromov.curved.torsion.commutator
public import gromov.curved.torsion.control

@[expose] public section

/-! A square-zero ideal of six entries would force a bracket matrix of rank at most four. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Torsion

open Gromov.Jets Ambient Ambient.Graded MvPolynomial Quadratic SymbolPair
variable {n q : ℕ} {K : Type} [Field K]
variable {D : Symb n q} {e : Bool → Vec n q} {f : Quadratic.I → Symb n q}
    {ψ : Symb n q →+* K} {z : Value K}

lemma get_pair {j : Coord}
    (h : ∀ i, f i * f j.1 ∈ localAnn ψ) (i : Quadratic.I) :
    ∃ (s : Symb n q) (w : Vec n q), ψ s ≠ 0 ∧
      Graded.Pair ((s * f i) • (f j.1 • e j.2)) w := by
  obtain ⟨s,hs,hh⟩ := h i
  rw [smul_eq_mul,← mul_assoc] at hh
  have ht : Lead ((s * f i * f j.1) • e j.2) := hh (e j.2)
  rw [mul_smul] at ht
  obtain ⟨w,hw⟩ := ht
  exact ⟨s,w,hs,hw⟩

theorem rank_obstruction (h : generates D e) (hD : ψ D ≠ 0) (hf : ∀ i, ψ (f i) = 0)
    (hx : Readout ψ f e z) (j : Coord) (hz : z j ≠ 0)
    (ht : ∀ i, f i * f j.1 ∈ localAnn ψ) :
    Degenerate (form (horizontal q) ψ f) := by
  choose s w hs hw using get_pair (e := e) ht
  let u := f j.1 • e j.2
  let v (i) := cross (s i * f i) u - w i
  choose a b hab using fun i => h (v i)
  apply wedge_rank (mul_ne_zero hD hz) (fun i => z (i,false)) (fun i => z (i,true))
    (fun i => ψ (a i) / ψ (s i)) (fun i => ψ (b i) / ψ (s i))
  intro i l
  have he : poisson (horizontal q) (s i * f i) (s l * f l) • traceV f e j =
      (s i * f i) • proj (v l) - (s l * f l) • proj (v i) := by
    have hu := obstruction_pair (hw i) (hw l)
    rw [map_smul (proj (n := n) (q := q)) (f j.1)] at hu
    exact hu
  have hr : Has ψ f e z (D • (poisson (horizontal q) (s i * f i) (s l * f l) • traceV f e j))
      (ψ D * (ψ (poisson (horizontal q) (s i * f i) (s l * f l)) * z j)) :=
    Rep.smul _ (Rep.smul _ (Rep.base j))
  rw [he,smul_sub] at hr
  have hh := hr.eq (read_sub (read_mult (hab l) i (s i)) (read_mult (hab i) l (s l))) hx
  rw [scaled_bracket hf] at hh
  have hi := hs i
  have hl := hs l
  field_simp
  linear_combination hh

section
open Quadratic Ambient Ambient.Adapter Matrix LinearMap Module Gromov.Jets
variable {ν : Type} [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {M : Matrix ν (SymSlot n) K} {b c : Sym n K} {t : SymSlot n}

open MvPolynomial
variable {d : ℕ} {A : Adapter p ν} (B : Board A ξ d)

open Many (Room)
open Mixed Ambient.Graded SymbolPair
open Gromov.Curved.Conormal.Pencil (raw reads brackets atSymbol_field samples)

variable (k : Bool) (r : K)

variable {J : Ideal (RingS n q)}

theorem survives (hn : 9 ≤ n) (hq : 0 < q) (h : ResidualPoint B) :
    ¬ (entries B)^2 ≤ localAnn (eval₂Hom p ξ) := by
  intro ht
  have hd := motion B hn hq h
  obtain ⟨z,hz,hx⟩ := read_exists (SymbolPair.span B) B.determinant B.zero_six
    (fun _ x => h.test x) (nonzero_form B hd)
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hz
  apply invertible B hd h
  apply rank_obstruction (SymbolPair.span B) B.determinant B.zero_six hx j hj
  intro i
  apply ht
  rw [pow_two]
  exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_range_self _))
    (Ideal.subset_span (Set.mem_range_self _))
end

end Gromov.Curved.Conormal.Torsion
end
