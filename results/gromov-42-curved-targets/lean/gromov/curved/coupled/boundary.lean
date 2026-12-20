module

public import gromov.curved.coupled.exclude
public import gromov.curved.mixed.range

@[expose] public section

/-! Only the persistent component can still obstruct item 42 at n = 2r + 7, in particular at nine into forty-six. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Coupled

open Gromov.Jets Ambient Slice
variable {n q : ℕ} {P : Ideal (Pol n q)}

theorem no_displacement (hn : 9 ≤ n) (hq : slots n < q)
    (h2 : n + 2 * slots n ≤ 2 * (q+2) + 3) (hu : 2*n ≤ q)
    (hp : P.IsPrime) (hb : I n q ≤ P) (ht : ¬Ambient.Tests P) (hi : ¬Invariant P) :
    False := by
  obtain ⟨K,hK,_,_,w,z,ν,hν,A,b,c,t,hf,hz',hbc,hc,Q,hQ,hl⟩ :=
    Mixed.displace_closed (by omega) hq hu hp hb ht hi
  have hg := Many.room (loss := 3) hq h2 (by omega) hbc hc hz' (hf.fixed A)
  obtain ⟨d,_,⟨B⟩⟩ := hg.board (by omega)
  apply exclude B hn (by omega) hg hf (Slice.prime _ hQ.1.1) hl
  · exact fun _ hF _ hG => Vanishes.bracket hF hG hQ.1.1 commute
  intro s
  rw [A.sub]
  exact minor_vanishes system hQ _ _ (A.normal_c s)

theorem persistent_only (hn : 9 ≤ n) (hq : slots n < q)
    (h2 : n ≤ 2 * (q - slots n) + 7) (h : ¬Case42 n q) :
    Coisotropic.Persistent n q := by
  have hu : 2*n ≤ q := by
    have := Nat.mul_le_mul_left n (show 4 ≤ n+1 from by omega)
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
  exact no_displacement hn hq (by omega) hu hp hI ht (fun hi =>
    hh (Coisotropic.persistent (by omega) hq hu hp hb hi))

theorem nine (h : ¬Case42 9 46) : Coisotropic.Persistent 9 46 :=
  persistent_only (by decide) (by decide) (by decide) h

end Gromov.Curved.Conormal.Coupled
end
