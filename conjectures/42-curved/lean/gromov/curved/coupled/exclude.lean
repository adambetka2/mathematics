module

public import gromov.curved.coupled.stationary
public import gromov.curved.coupled.cubic

@[expose] public section

/-! Exclusion of a Poisson-closed prime through the characteristic point in the three-loss case. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Coupled

open Quadratic Ambient Ambient.Adapter Matrix LinearMap Module Gromov.Jets
variable {n q : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {M : Matrix ν (SymSlot n) K} {b c : Sym n K} {t : SymSlot n}

open MvPolynomial
variable {d : ℕ} {A : Adapter p ν} (B : Board A ξ d)

open Many (Room)
open Mixed
open Gromov.Curved.Conormal.Pencil (raw reads brackets atSymbol_field samples)

variable (k : Bool) (r : K)

theorem no_direction (hn : 9 ≤ n) (hq : 0 < q) (h : Room A.mat ξ b c t 3)
    (hf : Slice.Freedom p ξ)
    {E : Type} [Field E] [CharZero E] {w : RingS n q →+* E} {u : E}
    (hj : Quadratic.Closed (horizontal q) (RingHom.ker w))
    (hd : Mixed.Direction (eval₂Hom p ξ) w (column B k) (column B (!k)) u r) : False := by
  have he (k : Bool) : ∀ i, eval₂Hom p ξ (column B k i) = 0 := fun i => B.zero_out i k
  obtain ⟨D,H⟩ := hamilton hd hj (he k) (he (!k))
  by_cases hh : ∃ i, atAxis (eval₂Hom p ξ) r (axis (poisson (horizontal q))
      (column B k) (column B (!k))) i ≠ 0
  · apply (lift B k r hn hq h hf).plain.impossible
    intro y
    simpa only [info,read_axis anti,test_axis anti] using continuum hd H (he (!k)) hh y
  push Not at hh
  exact no_stationary B k r hn hq h hf hd H hh

variable {J : Ideal (RingS n q)}

include B in
theorem exclude [IsAlgClosed K] (hn : 9 ≤ n) (hq : 0 < q)
    (h : Room A.mat ξ b c t 3) (hf : Slice.Freedom p ξ)
    (hp : J.IsPrime) (hl : J ≤ RingHom.ker (eval₂Hom p ξ))
    (hj : Quadratic.Closed (horizontal q) J)
    (hs : ∀ s, (A.bundle.submatrix s _root_.id).det ∈ J) : False := by
  obtain ⟨E,hE,w,hw,_⟩ := fraction_at J hp
  have : CharZero E := (RingHom.charZero_iff
    (w.comp (algebraMap ℚ (RingS n q))).injective).mp inferInstance
  have ht : SingularTests A.bundle w := fun s => by rw [← RingHom.mem_ker,hw]; exact hs s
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
  have hv : ∃ i, w (column B false i) ≠ 0 ∨ w (column B true i) ≠ 0 := by
    by_contra! hh
    have hz (j) : column B false j ∈ J := by rw [← hw]; exact (hh j).1
    have hu (j) : column B true j ∈ J := by rw [← hw]; exact (hh j).2
    have he : (info B false).2.1 = 0 := by
      funext i j
      exact hl (hj _ (hz i) _ (hu j))
    apply (lift B false 0 hn hq h hf).plain.impossible
    intro y
    rw [he]
    simp [Mixed.test,pairing]
  rw [← hw] at hj hl
  rcases orient hl hm hv with ⟨u,r,hd⟩|⟨u,r,hd⟩
  · exact no_direction B false r hn hq h hf hj hd
  exact no_direction B true r hn hq h hf hj hd

end Gromov.Curved.Conormal.Coupled
end
