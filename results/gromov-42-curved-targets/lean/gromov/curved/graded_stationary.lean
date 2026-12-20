module

public import gromov.curved.graded_recovery
public import gromov.curved.conormal_codimension

@[expose] public section

/-! Free positive jets have a zero-dimensional variation budget. Projectivizing the characteristic direction saves one more coordinate. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal
open MvPolynomial

namespace Ambient
open Gromov.Jets
variable {n q : ℕ}

namespace Graded

variable {K : Type} [Field K] {p : Pol n q →+* K} {ξ : Fin n → K}
    {P : Ideal (Pol n q)}

theorem slow (hm : mobile (RingHom.ker p))
    (h : ∀ F ∈ ann n q, eval₂Hom p ξ F = 0) : Slow p ξ := by
  have hb : Bounded (RingHom.ker p) := by
    refine ⟨1,fun t ht => hm _ _ ?_⟩
    intro he
    simp [he,deg] at ht
  intro c d a b l k hc hd ha hb' hn hn' h0 h1 hk i j he
  exact stationary_iter (fun r => h _ (iterates (minor_mem c d hn) (minor_mem a b hn') r))
    (fun _ _ => Sym2.eq_swap) (partners (hb.probe l) hc hd ha hb' h0 h1 hk) he

lemma mobile_budget (hm : mobile (RingHom.ker p)) : Control p ∅ 0 :=
  ⟨0,fun _ hv _ _ hg => hv.2.2 _ (fun t ht => hm t.1 t.2 ht _ hg.1)⟩

lemma no_tests (hm : mobile (RingHom.ker p)) : ¬Tests (RingHom.ker p) := by
  rintro ⟨f,t,h,_⟩
  exact (h 0).2.2.1 (hm _ _ (h 0).1 _ (h 0).2.1)

theorem no_mobile (hn : 2 ≤ n) (hq : slots n < q) (h2 : n + 2 * slots n ≤ 2 * (q+2))
    (hp : P.IsPrime) (h : I n q ≤ P) (hs : Stable (horizontal q) P) (hm : mobile P) : False := by
  obtain ⟨K,hK,p,ξ,rfl,hξ,ht⟩ := at_infinity hq hp h hs hm
  have : CharZero K := (RingHom.charZero_iff
    (p.comp (algebraMap ℚ (Pol n q))).injective).mp inferInstance
  have hd : 2 * n ≤ slots n + 1 := by
    have := Nat.mul_le_mul_right (n-1) (show 2 ≤ n from hn)
    have h3 : 3 * n ≤ n * (n + 1) := by
      rw [mul_comm 3]; exact Nat.mul_le_mul_left n (by omega)
    have hh : n * (n-1) + 2 * n = n * (n+1) := by
      rw [mul_comm 2,← Nat.mul_add]; congr 1; omega
    unfold slots
    omega
  obtain ⟨ν,hν,⟨A⟩⟩ := adapt p (Adapter.rank (no_tests hm) (by omega))
  have hz : SingularTests A.bundle (eval₂Hom p ξ) := by
    intro s
    rw [A.sub]
    exact ht _ (minor_mem _ _ (A.normal_c s))
  obtain ⟨b,c,t,hb⟩ := A.pairs_of hq hξ (slow hm ht) hz
  have ha := A.with_control (mobile_budget hm)
  have := A.count
  rcases hb.either with h'|h'
  · have := hb.double_bounds hξ ha h'
    omega
  · have := hb.simple_bounds hξ ha h'
    omega

theorem no_persistence (hn : 2 ≤ n) (hq : slots n < q) (h2 : n + 2 * slots n ≤ 2 * (q+2))
    (hp : P.IsPrime) (hb : Bounded P) : ¬Invariant P := by
  intro h
  obtain ⟨Q,hQ,hI,_,hs,hm⟩ := free_prime (by omega) hp hb h
  exact no_mobile hn hq h2 hQ hI hs hm

end Graded

end Ambient

end Gromov.Curved.Conormal
end
