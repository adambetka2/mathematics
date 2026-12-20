module

public import gromov.curved.torsion.invariance

@[expose] public section

/-! The projective ratio argument requires just the three minor flows. All six entries must therefore belong to each local minimal support prime. -/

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

theorem no_direction (hn : 9 ≤ n) (hq : 0 < q) (h : Room A.mat ξ b c t 3)
    (hf : Slice.Freedom p ξ)
    {E : Type} [Field E] [CharZero E] {w : RingS n q →+* E} {u : E}
    (hj : (RingHom.ker w) ∈ (ann n q).minimalPrimes)
    (hl : RingHom.ker w ≤ RingHom.ker (eval₂Hom p ξ))
    (hd : Mixed.Direction (eval₂Hom p ξ) w (column B k) (column B (!k)) u r) : False := by
  have he (k : Bool) : ∀ i, eval₂Hom p ξ (column B k i) = 0 := fun i => B.zero_out i k
  have hh (i : H) : ∃ δ : Derivation ℚ E E,
      ∀ x, δ (w x) = w (poisson (horizontal q) (wedge B k i) x) := by
    simp_rw [← hamiltonian_apply]
    apply extend
    intro x hx
    rw [hamiltonian_apply]
    exact preserves B k hj hl i x hx
  choose D hD using hh
  have H := evolve hd (anti (d := horizontal q)) (D := D) (by
    intro i x
    refine ⟨_,hD i x,?_⟩
    simp only [wedge,p_sub,p_left,map_sub,map_add,map_mul,he,mul_zero,add_zero,sub_zero]) (by
    intro i x
    simp only [hD,wedge,p_sub,p_left,map_sub,map_add,map_mul,hd.proportional,Mixed.pulse,
      send_C,send_X]
    ring)
  by_cases hh : ∃ i, atAxis (eval₂Hom p ξ) r (axis (poisson (horizontal q))
      (column B k) (column B (!k))) i ≠ 0
  · apply (Coupled.lift B k r hn hq h hf).plain.impossible
    intro y
    simpa only [info,read_axis anti,test_axis anti] using continuum hd H (he (!k)) hh y
  push Not at hh
  exact Coupled.no_stationary B k r hn hq h hf hd H hh


theorem supported [IsAlgClosed K] (hn : 9 ≤ n) (hq : 0 < q)
    (h : Room A.mat ξ b c t 3) (hf : Slice.Freedom p ξ)
    (hj : J ∈ (ann n q).minimalPrimes) (hl : J ≤ RingHom.ker (eval₂Hom p ξ))
    (hs : ∀ s, (A.bundle.submatrix s _root_.id).det ∈ ann n q)
    (a : Quadratic.I) : B.six a ∈ J := by
  obtain ⟨E,hE,w,hw,_⟩ := fraction_at J hj.1.1
  have : CharZero E := (RingHom.charZero_iff
    (w.comp (algebraMap ℚ (RingS n q))).injective).mp inferInstance
  have ht : SingularTests A.bundle w := fun s => by rw [← RingHom.mem_ker,hw]; exact hj.1.2 (hs s)
  have hn' : w B.Z.det ≠ 0 := fun he => B.determinant (hl (by rw [← hw]; exact he))
  obtain ⟨x,y,hu,he⟩ := B.reduce w hn' ht
  have hm (i j) : w (column B false i) * w (column B true j) =
      w (column B false j) * w (column B true i) := by
    unfold Mixed.column
    rcases hu with ha|hb
    · apply mul_left_cancel₀ ha
      linear_combination w (B.out j true) * he i - w (B.out i true) * he j
    apply mul_left_cancel₀ hb
    linear_combination w (B.out i false) * he j - w (B.out j false) * he i
  by_contra ht'
  have hv : ∃ i, w (column B false i) ≠ 0 ∨ w (column B true i) ≠ 0 := by
    by_contra! hh
    apply ht'
    rw [← hw,RingHom.mem_ker]
    obtain ⟨j,rfl|rfl⟩ := Mixed.cover false a
    · rw [view]; exact (hh j).1
    rw [view]; exact (hh j).2
  rw [← hw] at hj hl
  rcases orient hl hm hv with ⟨u,r,hd⟩|⟨u,r,hd⟩
  · exact no_direction B false r hn hq h hf hj hl hd
  exact no_direction B true r hn hq h hf hj hl hd

end Gromov.Curved.Conormal.Torsion
end
