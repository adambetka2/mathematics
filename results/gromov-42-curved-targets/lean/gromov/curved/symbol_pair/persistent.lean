module

public import gromov.curved.symbol_pair.action_law

@[expose] public section

/-! Exclude a stable prime through the odd-dimensional boundary without assuming radicality of the graded annihilator. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.SymbolPair

open Gromov.Jets Ambient Ambient.Graded MvPolynomial Quadratic
variable {n q : ℕ} {K : Type} [Field K] [CharZero K]
variable {ν : Type} [Fintype ν] {d : ℕ}
    {p : Pol n q →+* K} {ξ : Fin n → K} {A : Adapter p ν} (B : Board A ξ d)

lemma frozen_gen : still (gen B) := by
  intro g k
  funext j
  have h (i : Fin n) : dx (horizontal q i) (1 : Symb n q) = 0 := by
    rw [← C_1,dx_C,Derivation.map_one_eq_zero,map_zero]
  have h0 (i : Fin n) : dx (horizontal q i) (0 : Symb n q) = 0 := by
    rw [← C_0,dx_C,map_zero,map_zero]
  by_cases hj : j = B.tag k <;>
    simp [cross,Graded.rate,gen,basic,hj,h,h0]

include B in
theorem impossible (hn : 7 ≤ n) {b c : Adapter.Sym n K} {t : SymSlot n}
    (h : Tight A.mat ξ b c t (n-1)) (hf : Slice.Freedom p ξ (n-1))
    (hj : ∀ F ∈ ann n q, eval₂Hom p ξ F = 0) : False := by
  obtain ⟨δ,hδ⟩ := steer B.F (B.tight h) (by omega) form_skew (B.movable (h.cubic hf))
  have hz : ∃ i j, B.omegaForm i j ≠ 0 := by
    by_contra! hh
    have hu := hδ 0 2
    change δ (B.omegaForm 0 2) = sparse K 0 2 - B.omegaForm 0 2 at hu
    rw [hh,map_zero,sub_zero] at hu
    norm_num [sparse] at hu
  obtain ⟨z,hz',ht⟩ := SymbolPair.obstruction (span B) B.determinant (frozen_gen B)
    (relations B) B.zero_six hj hz
  exact hz' (SymbolPair.separate δ hδ ht)

variable {P : Ideal (Pol n q)}

theorem no_mobile (hn : 7 ≤ n) (hq : slots n < q)
    (h2 : n + 2 * slots n ≤ 2 * (q+2) + 1)
    (hp : P.IsPrime) (h : Ambient.I n q ≤ P) (hs : Stable (horizontal q) P) (hm : mobile P) :
    False := by
  obtain ⟨L,hL,r,z,rfl,hz,hJ⟩ := at_infinity hq hp h hs hm
  have : CharZero L := (RingHom.charZero_iff
    (r.comp (algebraMap ℚ (Pol n q))).injective).mp inferInstance
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hz
  let η := (z j)⁻¹ • z
  have hη : η j = 1 := inv_mul_cancel₀ hj
  have hl := scale_ann hJ (z j)⁻¹
  have hu : 2*n ≤ q := by
    have := Nat.mul_le_mul_left n (show 4 ≤ n+1 from by omega)
    rw [mul_comm n 4] at this
    unfold slots at hq
    omega
  obtain ⟨μ,hμ,⟨M⟩⟩ := adapt r (Adapter.rank (no_tests hm) hu)
  obtain ⟨b,c,t,ht⟩ := tight hn hq h2 hm hη hl M
  obtain ⟨j,⟨C⟩⟩ := ht.board (by omega)
  exact impossible C hn ht (free hm hη) hl

theorem no_persistence (hn : 7 ≤ n) (hq : slots n < q)
    (h2 : n + 2 * slots n ≤ 2 * (q+2) + 1)
    (hp : P.IsPrime) (hb : Bounded P) : ¬Invariant P := by
  intro h
  obtain ⟨Q,hQ,hI,_,hs,hm⟩ := free_prime (by omega) hp hb h
  exact SymbolPair.no_mobile hn hq h2 hQ hI hs hm

end Gromov.Curved.Conormal.SymbolPair
end
