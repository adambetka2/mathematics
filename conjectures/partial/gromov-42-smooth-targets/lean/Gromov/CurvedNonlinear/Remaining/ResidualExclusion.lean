module

public import Gromov.CurvedNonlinear.Remaining.PrimeSymbol
public import Gromov.CurvedNonlinear.Remaining.BracketFreedom
public import Gromov.CurvedNonlinear.Remaining.NilpotentSymbol

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Frontier

open MvPolynomial Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Quadratic Mixed SymbolPair Torsion
open Gromov.CurvedNonlinear.Eleven
open Gromov.CurvedNonlinear.SymbolPairClass

variable {n q d : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K} {A : Adapter p ν} (B : Board A ξ d)

def symbolTriad : Gram.Triad K :=
  (triad (poisson (horizontal q)) (column B false) (column B true)).map (eval₂Hom p ξ)

lemma symbol_axes : (symbolTriad B).axes = Qmat B.omegaForm := by
  ext i j
  fin_cases j <;> simp only [Qmat, extract_info, info] <;> rfl

lemma symbol_symm : (symbolTriad B).symm = (2:K) • Smat B.omegaForm := by
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul, Smat, extract_info]
  rw [mul_div_cancel₀ _ (two_ne_zero (α := K))]
  rfl

lemma symbol_rows (i : Gram.Idx) :
    column B false i • proj (gen B false) + column B true i • proj (gen B true) = 0 := by
  have hh := proj_zero.mpr (relations B i)
  rw [rowRel, Board.six, join_fst, join_snd, map_add, map_smul, map_smul] at hh
  exact hh

lemma symbol_span (v : Residual n q) : ∃ a b : Symb n q,
    B.Z.det • v = a • proj (gen B false) + b • proj (gen B true) := by
  induction v using Submodule.Quotient.induction_on with | _ u =>
  exact SymbolPair.span B u

theorem symbol_scalar [IsAlgClosed K] (hn : 11 ≤ n) (hq : 0 < q) (h : ResidualPoint5 B) :
    ∃ c : K, (symbolTriad B).product = c • (1 : Gram.Mat K) := by
  let ψ := eval₂Hom p ξ
  have : (RingHom.ker ψ).IsPrime := RingHom.ker_isPrime ψ
  obtain ⟨J, hj, hl⟩ := Ideal.exists_minimalPrimes_le h.test
  obtain ⟨m, hm⟩ := symbol_nilpotent B hn hq h
  have he (k : Bool) (i : Gram.Idx) : column B k i ∈ J := by
    have hu : B.six (index k i) ∈ Torsion.entries B :=
      Ideal.subset_span (Set.mem_range_self _)
    rw [view] at hu
    obtain ⟨s, hs, hs'⟩ := hm (Ideal.pow_mem_pow hu m)
    have hn' : s ∉ J := fun h' => hs (hl h')
    exact hj.1.1.mem_of_pow_mem m
      ((hj.1.1.mem_or_mem (hj.1.2 hs')).resolve_left hn')
  have hd : B.Z.det ∉ J := fun hz => B.determinant (hl hz)
  have hj' : J ∈ (Module.annihilator (Symb n q) (Residual n q)).minimalPrimes := by
    unfold Residual
    rw [symbol_annihilator]
    exact hj
  have eq := PrimeSymbol.scalar (symbolDeformation n q) hj' hl hd (symbol_span B)
    _ _ (he false) (he true) (symbol_rows B)
  have hbr : (starDataS (horizontal q (n := n))).bracket = poisson (horizontal q) :=
    funext fun _ => funext fun _ => starDataS_bracket _ _ _
  rw [hbr] at eq
  exact eq

theorem no_residual5 [IsAlgClosed K] (hn : 11 ≤ n) (hq : 0 < q) (h : ResidualPoint5 B) :
    False := by
  obtain ⟨c, hc⟩ := symbol_scalar B hn hq h
  rw [Gram.Triad.product, symbol_axes, symbol_symm, Matrix.smul_mul] at hc
  apply (bracket_wide B hn hq h).not_scalar (Smat_symm B.omegaForm) ((2:K)⁻¹*c)
  rw [← smul_smul, ← hc, inv_smul_smul₀ two_ne_zero]

end Gromov.CurvedNonlinear.Frontier
end
