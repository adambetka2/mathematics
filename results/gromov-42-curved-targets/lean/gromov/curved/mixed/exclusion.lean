module

public import gromov.curved.mixed.interpolate

@[expose] public section

/-! A projective kernel combination gives the second steering direction. Together the two directions exclude a moving prime on the boundary. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Mixed

open Quadratic Ambient Ambient.Adapter Matrix LinearMap Module Gromov.Jets
variable {n q : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {M : Matrix ν (SymSlot n) K} {b c : Sym n K} {t : SymSlot n}

open MvPolynomial
variable {d : ℕ} {A : Adapter p ν} (B : Board A ξ d)
open Gromov.Curved.Conormal.Pencil (raw reads brackets atSymbol_field samples)

variable (k : Bool) (r : K)

theorem steering (hn : 8 ≤ n) (hq : 0 < q)
    (h : Gap A.mat ξ b c t) (hf : Slice.Freedom p ξ)
    (hz : ∀ j, quadLine (info B k) r j = 0) :
    Steering (blockB B k r) (blockT B k r) := by
  refine ⟨first_steer B k r hn hq h hf hz,?_⟩
  obtain ⟨w,hw⟩ := project B.F (member_gap B k r h) hn (unit 1)
  have he := cancel_quad B.F h.ne (b := member B k r)
    (fun h => pivot B k r (congrFun h _)) _
    (integral_response B k r hn hq h hf hz) w
  rw [hw,elementary_unit] at he
  exact he

theorem no_direction (hn : 8 ≤ n) (hq : 0 < q)
    (h : Gap A.mat ξ b c t) (hf : Slice.Freedom p ξ)
    (ha : Alternative (poisson (horizontal q)) (eval₂Hom p ξ) (column B k) (column B (!k))) :
    False := by
  obtain ⟨r,hz,hh⟩ := fixed_only B k hn hq h hf ha
  exact hh (steering B k r hn hq h hf hz)

variable {J : Ideal (RingS n q)}

include B in
theorem exclude [IsAlgClosed K] (hn : 8 ≤ n) (hq : 0 < q)
    (h : Gap A.mat ξ b c t) (hf : Slice.Freedom p ξ)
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
    unfold column
    rcases hu with ha|hb
    · apply mul_left_cancel₀ ha
      linear_combination w (B.out j true) * he i - w (B.out i true) * he j
    apply mul_left_cancel₀ hb
    linear_combination w (B.out i false) * he j - w (B.out j false) * he i
  have hv : ∃ i, w (column B false i) ≠ 0 ∨ w (column B true i) ≠ 0 := by
    by_contra! hh
    obtain ⟨i,hi⟩ := (rich B false hn hq h hf).live
    have hz (j) : column B false j ∈ J := by rw [← hw]; exact (hh j).1
    exact hi (hl (hj _ (hz (nxt i)) _ (hz (prv i))))
  rw [← hw] at hj hl
  rcases alternative hl hj (fun i => B.zero_out i false) (fun i => B.zero_out i true) hm hv
    with h0|h1
  · exact no_direction B false hn hq h hf h0
  exact no_direction B true hn hq h hf h1

end Gromov.Curved.Conormal.Mixed
end
