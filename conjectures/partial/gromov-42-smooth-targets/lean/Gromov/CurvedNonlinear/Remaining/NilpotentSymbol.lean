module

public import Gromov.CurvedNonlinear.Remaining.ElevenAmbient
public import Gromov.CurvedNonlinear.Eleven.PersistBlock
public import Gromov.CurvedNonlinear.Remaining.SquareBracket

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Frontier

open MvPolynomial Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Quadratic Mixed SymbolPair Torsion
open Gromov.CurvedNonlinear.Eleven

section AmbientModule

variable {n q : ℕ} {K : Type} [Field K] [CharZero K] {ψ : Symb n q →+* K}

lemma horizontal_words (l : List (Fin n)) :
    wordDS (horizontal q) l = wordD q l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [wordDS, wordD, ih]
    rfl

lemma horizontal_rows (n q : ℕ) :
    equationsS (horizontal q (n := n)) row = equations (row (n := n) (q := q)) := by
  unfold equationsS equations words
  simp only [horizontal_words]

lemma horizontal_leading (n q : ℕ) :
    leadingS (horizontal q (n := n)) row = Graded.leading n q := by
  ext u
  change LeadS (horizontal q) row u ↔ Lead u
  unfold LeadS Lead PairS Graded.Pair
  simp only [horizontal_rows]
  rfl

def symbolDeformation (n q : ℕ) :
    FirstOrderDeform (starDataS (horizontal q (n := n))) (Graded.Vec n q ⧸ Graded.leading n q) := by
  rw [← horizontal_leading]
  exact firstOrderDeformS (horizontal q) row

theorem symbol_annihilator (n q : ℕ) :
    Module.annihilator (Symb n q) (Graded.Vec n q ⧸ Graded.leading n q) = ann n q := by
  ext a
  rw [Module.mem_annihilator]
  constructor
  · intro h x
    exact (Submodule.Quotient.mk_eq_zero _).mp (h (Submodule.Quotient.mk x))
  intro h x
  induction x using Submodule.Quotient.induction_on with
  | _ y => exact (Submodule.Quotient.mk_eq_zero _).mpr (h y)

omit [CharZero K] in
lemma clear_finite {R : Type} [CommRing R] {I J P : Ideal R} (hp : P.IsPrime)
    (hfin : I.FG) (hs : I ≤ Descent.sat J hp) :
    ∃ a ∉ P, ∀ b ∈ I, a * b ∈ J := by
  classical
  obtain ⟨s, rfl⟩ := hfin
  have hex (b : ↥s) : ∃ a ∉ P, a * b.val ∈ J := by
    obtain ⟨a, ha, hab⟩ := hs (Submodule.subset_span b.property)
    exact ⟨a, ha, hab⟩
  choose f hf h using hex
  refine ⟨∏ b, f b, fun hprod => ?_, fun b hb => ?_⟩
  · obtain ⟨i, _, hi⟩ := hp.prod_mem_iff.mp hprod
    exact hf i hi
  · induction hb using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨v, hv⟩ := Finset.dvd_prod_of_mem f (Finset.mem_univ (⟨u, hu⟩ : ↥s))
      rw [hv, mul_comm _ v, mul_assoc]
      exact J.mul_mem_left v (h ⟨u, hu⟩)
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact J.add_mem hx hy
    | smul a x _ hx => rw [smul_eq_mul, mul_left_comm]; exact J.mul_mem_left a hx

theorem bracket_square_local (ht : ann n q ≤ RingHom.ker ψ) {I : Ideal (Symb n q)}
    (hfin : I.FG) (h : I ^ 2 ≤ localAnn ψ) {x y : Symb n q}
    (hx : x ∈ I) (hy : y ∈ I) :
    ψ (poisson (horizontal q) x y) = 0 := by
  have hp := RingHom.ker_isPrime ψ
  obtain ⟨s, hs, hc⟩ := clear_finite hp (Ideal.FG.pow (n := 2) hfin) h
  let J := Ideal.span {s} * I
  have hJ : J.FG := Ideal.FG.mul (Submodule.fg_span_singleton _) hfin
  have hj : J ^ 2 ≤ ann n q := by
    unfold J
    rw [mul_pow, pow_two (Ideal.span {s}), Ideal.span_singleton_mul_span_singleton,
      Ideal.span_singleton_mul_le_iff]
    intro b hb
    rw [mul_assoc]
    exact (ann n q).mul_mem_left _ (hc b hb)
  have he (z) (hz : z ∈ I) : ψ z = 0 := by
    have hh := ht (hc (z ^ 2) (Ideal.pow_mem_pow hz 2))
    rw [RingHom.mem_ker, map_mul, map_pow] at hh
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hh).resolve_left hs)
  have hu (z) (hz : z ∈ I) : s * z ∈ J := Ideal.mem_span_singleton_mul.mpr ⟨z, hz, rfl⟩
  have hsq := (symbolDeformation n q).square_bracket J hJ
    (by rw [symbol_annihilator]; exact hj) ψ (by rw [symbol_annihilator]; exact ht)
    _ (hu _ hx) _ (hu _ hy)
  rw [starDataS_bracket] at hsq
  simp only [p_left, p_right, map_add, map_mul, he x hx, he y hy, mul_zero, zero_add] at hsq
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hsq).resolve_right hs)).resolve_right hs

end AmbientModule

section Residual

variable {n q d : ℕ} {K ν : Type} [Field K] [CharZero K] [IsAlgClosed K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K} {A : Adapter p ν} (B : Board A ξ d)

theorem symbol_nilpotent (hn : 11 ≤ n) (hq : 0 < q) (h : ResidualPoint5 B) :
    ∃ m : ℕ, (entries B) ^ m ≤ localAnn (eval₂Hom p ξ) := by
  apply Ideal.exists_pow_le_of_le_radical_of_fg
  · apply Ideal.span_le.mpr
    rintro _ ⟨a, rfl⟩
    apply local_radical (RingHom.ker_isPrime _)
    intro J hj hl
    have hf : Slice.Freedom p ξ := freedom_relax_budget (Nat.sub_le n 1) h.budget
    have hs : ∀ s, (A.bundle.submatrix s _root_.id).det ∈ J := fun s => by
      rw [A.sub]
      exact hj.1.2 (minor_mem _ _ (A.normal_c s))
    have hh := columns_vanish_loss5 B hn hq h.room hf hj.1.1 hl
      (fun k i _ => Torsion.preserves B k hj hl i) hs
    obtain ⟨i, rfl | rfl⟩ := Mixed.cover false a
    · rw [view]; exact hh _ _
    · rw [view]; exact hh _ _
  exact Submodule.fg_span (Set.finite_range B.six)

theorem symbol_square_nonzero (hn : 11 ≤ n) (hq : 0 < q) (h : ResidualPoint5 B) :
    ¬ (entries B) ^ 2 ≤ localAnn (eval₂Hom p ξ) := by
  intro hsq
  have he (i j) : B.omegaForm i j = 0 :=
    bracket_square_local h.test (Submodule.fg_span (Set.finite_range B.six)) hsq
      (Ideal.subset_span (Set.mem_range_self i)) (Ideal.subset_span (Set.mem_range_self j))
  apply no_rankLe2_residual5 B hn hq h
  intro i j k l
  simp [he]

end Residual

end Gromov.CurvedNonlinear.Frontier
end
