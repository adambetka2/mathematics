module

public import gromov.curved.layer.control

@[expose] public section

/-! Use the center to prescribe simultaneous changes of all eighteen coefficients while the center itself is fixed. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Layer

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

open Coupled (traceless prescribe readT rateT)
open Gromov.Curved.Conormal.Torsion (ResidualPoint)

omit [CharZero K] in
lemma transverse {U : Data K} (hd : Orbit.den U ≠ 0) : ∃ i, Mixed.slope U r i ≠ 0 := by
  by_contra! hh
  apply hd
  simp only [Orbit.den]
  unfold Mixed.slope at hh
  linear_combination U.2.2 1 * hh 0 - U.2.2 0 * hh 1

theorem direction (hn : 9 ≤ n) (hq : 0 < q) (h : ResidualPoint B)
    (hr : r * Orbit.den (info B false) = Orbit.num (info B false)) :
    Driven (Orbit.center (info B false) r).2.1 (info B false).2.2 (blockT B false r) := by
  have hh := Orbit.isotropic B hn hq h
  obtain ⟨i,hi⟩ := transverse r hh.1
  let N := fun i j => sampleB K i j + r * skewOf (sampleC K) i j
  let W : Data K := (fun j => -(r * axial N j + r^2 * sampleC K j), N, sampleC K)
  have hw (j) : quadLine W r j = 0 := by simp only [quadLine,W]; ring
  have ht : traceless (sampleT K) := by simp [traceless,sampleT]
  obtain ⟨δ,hr',hd,hT⟩ := matched B false r hn hq h (hh.2 _ hr) hi hw ht
  refine ⟨δ,fun i j => ?_,hd.2.2,hT⟩
  have he : δ (skewOf (info B false).2.2 i j) = skewOf (sampleC K) i j := by
    fin_cases i <;> fin_cases j <;> simp [skewOf,hd.2.2,W]
  simp only [Orbit.center,map_sub,Derivation.leibniz,hr',mul_zero,add_zero,he,hd.2.1,
    W,N,smul_eq_mul,add_sub_cancel_right]

end Gromov.Curved.Conormal.Layer
end
