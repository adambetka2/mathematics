module

public import gromov.curved_nonlinear.moving_m2
public import gromov.curved.mixed.range

@[expose] public section

/-! # Unconditional Moving-Prime Exclusion at `loss = 4` (`10 → 56` and `n ≤ 2(q - s) + 8`)

Combines the moving-ratio exclusion (`MovingM1.no_moving_ten_fifty_six`) and the stationary-ratio
exclusion (`MovingM2.no_stationary_ten_fifty_six`) to eliminate every non-invariant (moving)
Poisson-closed prime at `loss = 4` (`10 ≤ n`, `n ≤ 2(q - slots n) + 8`), proving
`no_displacement_loss4`, `persistent_only_loss4`, and `ten_fifty_six_persistent_only`. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.MovingTenFiftySix

open Gromov.Curved.Conormal
open Quadratic Ambient Ambient.Adapter Matrix LinearMap Module Gromov.Jets MvPolynomial Slice
open Many Mixed Coupled
open Gromov.CurvedNonlinear.TenFiftySix (Five Free5)
open Gromov.CurvedNonlinear.MovingM1 (no_moving_ten_fifty_six)
open Gromov.CurvedNonlinear.MovingM2 (no_stationary_ten_fifty_six)

section Exclude4

variable {n q : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {M : Matrix ν (SymSlot n) K} {b c : Sym n K} {t : SymSlot n}
variable {d : ℕ} {A : Adapter p ν} (B : Board A ξ d)

/-- Neither a varying ratio nor a stationary ratio can occur at a loss-4 Poisson-closed prime. -/
theorem no_direction4 [IsAlgClosed K] (k : Bool) (r : K)
    (hn : 10 ≤ n) (hq : 0 < q) (h : Room A.mat ξ b c t 4) (hf : Slice.Freedom p ξ)
    {E : Type} [Field E] [CharZero E] {w : RingS n q →+* E} {u : E}
    (hj : Quadratic.Closed (horizontal q) (RingHom.ker w))
    (hd : Mixed.Direction (eval₂Hom p ξ) w (column B k) (column B (!k)) u r) : False := by
  by_cases hh : ∃ i, atAxis (eval₂Hom p ξ) r (axis (poisson (horizontal q))
      (column B k) (column B (!k))) i ≠ 0
  · exact no_moving_ten_fifty_six B k r hn hq h hf hj hd hh
  · push Not at hh
    exact no_stationary_ten_fifty_six B k r hn hq h hf hj hd hh

include B in
/-- Exclusion of any Poisson-closed prime through the characteristic point at `loss = 4` (`10 ≤ n`). -/
theorem exclude4 [IsAlgClosed K] {J : Ideal (RingS n q)}
    (hn : 10 ≤ n) (hq : 0 < q) (h : Room A.mat ξ b c t 4) (hf : Slice.Freedom p ξ)
    (hp : J.IsPrime) (hl : J ≤ RingHom.ker (eval₂Hom p ξ))
    (hj : Quadratic.Closed (horizontal q) J)
    (hs : ∀ s, (A.bundle.submatrix s _root_.id).det ∈ J) : False := by
  obtain ⟨E, hE, w, hw, _⟩ := fraction_at J hp
  have : CharZero E := (RingHom.charZero_iff
    (w.comp (algebraMap ℚ (RingS n q))).injective).mp inferInstance
  have ht : SingularTests A.bundle w := fun s => by rw [← RingHom.mem_ker, hw]; exact hs s
  have hn' : w B.Z.det ≠ 0 := fun he => B.determinant (hl (by rw [← hw]; exact he))
  obtain ⟨x, y, hu, he⟩ := B.reduce w hn' ht
  have hm (i j) : w (column B false i) * w (column B true j) =
      w (column B false j) * w (column B true i) := by
    unfold Mixed.column
    rcases hu with ha | hb
    · apply mul_left_cancel₀ ha
      linear_combination w (B.out j true) * he i - w (B.out i true) * he j
    · apply mul_left_cancel₀ hb
      linear_combination w (B.out i false) * he j - w (B.out j false) * he i
  have hv : ∃ i, w (column B false i) ≠ 0 ∨ w (column B true i) ≠ 0 := by
    by_contra! hh
    have hz (j) : column B false j ∈ J := by rw [← hw]; exact (hh j).1
    have hu (j) : column B true j ∈ J := by rw [← hw]; exact (hh j).2
    have h1 : (info B false).1 = 0 := by
      funext i; exact hl (hj _ (hz (nxt i)) _ (hz (prv i)))
    have h2 : (info B false).2.1 = 0 := by
      funext i j; exact hl (hj _ (hz i) _ (hu j))
    have h3 : (info B false).2.2 = 0 := by
      funext i; exact hl (hj _ (hu (nxt i)) _ (hu (prv i)))
    have hq0 : ∀ i, quadLine (info B false) 0 i = 0 := by
      intro i; simp [quadLine, h1]
    obtain ⟨i, hi⟩ := (Five.lift B false 0 hn hq h hf).plain.simple hq0
    exact hi (by simp [Mixed.slope, h2, axial])
  rw [← hw] at hj hl
  rcases orient hl hm hv with ⟨u, r, hd⟩ | ⟨u, r, hd⟩
  · exact no_direction4 B false r hn hq h hf hj hd
  · exact no_direction4 B true r hn hq h hf hj hd

end Exclude4

section Boundary4

variable {n q : ℕ} {P : Ideal (Pol n q)}

/-- No non-invariant (moving) prime obstructing item 42 exists in the `loss = 4` regime
(`10 ≤ n`, `n + 2 * slots n ≤ 2 * (q + 2) + 4`). -/
theorem no_displacement_loss4 (hn : 10 ≤ n) (hq : slots n < q)
    (h2 : n + 2 * slots n ≤ 2 * (q + 2) + 4) (hu : 2 * n ≤ q)
    (hp : P.IsPrime) (hb : I n q ≤ P) (ht : ¬Ambient.Tests P) (hi : ¬Invariant P) :
    False := by
  obtain ⟨K, hK, _, _, w, z, ν, hν, A, b, c, t, hf, hz', hbc, hc, Q, hQ, hl⟩ :=
    Mixed.displace_closed (by omega) hq hu hp hb ht hi
  have hg := Many.room (loss := 4) hq h2 (by omega) hbc hc hz' (hf.fixed A)
  obtain ⟨d, _, ⟨B⟩⟩ := hg.board (by omega)
  apply exclude4 B hn (by omega) hg hf (Slice.prime _ hQ.1.1) hl
  · exact fun _ hF _ hG => Vanishes.bracket hF hG hQ.1.1 commute
  intro s
  rw [A.sub]
  exact minor_vanishes system hQ _ _ (A.normal_c s)

/-- Specialization of `no_displacement_loss4` to `10 → 56`. -/
theorem no_displacement_ten_fifty_six {P : Ideal (Pol 10 56)}
    (hp : P.IsPrime) (hb : I 10 56 ≤ P) (ht : ¬Ambient.Tests P) (hi : ¬Invariant P) :
    False :=
  no_displacement_loss4 (by decide) (by decide) (by decide) (by decide) hp hb ht hi

/-- Any obstruction to `Case42 n q` in the `loss = 4` regime (`10 ≤ n`, `n ≤ 2(q - slots n) + 8`)
must be persistent. -/
theorem persistent_only_loss4 (hn : 10 ≤ n) (hq : slots n < q)
    (h2 : n ≤ 2 * (q - slots n) + 8) (h : ¬Gromov.Curved.Case42 n q) :
    Coisotropic.Persistent n q := by
  have hu : 2 * n ≤ q := by
    have := Nat.mul_le_mul_left n (show 4 ≤ n + 1 from by omega)
    rw [mul_comm n 4] at this
    unfold slots at hq
    omega
  by_contra hh
  apply h
  apply of_tests (by omega)
  apply finite_of
  intro P hp hI
  by_contra ht
  have hb : Bounded P := by by_contra he; exact ht (Conditions.tests (many he _))
  exact no_displacement_loss4 hn hq (by omega) hu hp hI ht (fun hi =>
    hh (Coisotropic.persistent (by omega) hq hu hp hb hi))

/-- At `10 → 56`, only a persistent component could obstruct `Case42 10 56`. -/
theorem ten_fifty_six_persistent_only (h : ¬Gromov.Curved.Case42 10 56) :
    Coisotropic.Persistent 10 56 :=
  persistent_only_loss4 (by decide) (by decide) (by decide) h

end Boundary4

end Gromov.CurvedNonlinear.MovingTenFiftySix
end
