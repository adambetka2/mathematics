module

public import HigherOrderPDE.HigherIsometric.AllPoints.Dndescent

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped BigOperators
open MvPolynomial Gromov Gromov.Jets Gromov.Universal Gromov.TwoJet Gromov.Targets Gromov.Curved.Poly
open HigherOrderPDE HigherOrderPDE.Engine

namespace HigherOrderPDE.HigherIsometric.AllPoints

variable {n q : ℕ}

theorem retarget_and_move_fixing_others {L : Type} [Field L] [Algebra ℝ L] [CharZero L]
    (hn : 0 < n) (hq : qThreshold n < q)
    (p : Point n q L) (hP : RingHom.ker p.toRingHom ∈ (idealPsi2 n q).minimalPrimes)
    {B : Finset (Index n q)} (hB : B.card ≤ n) (homit : Omit p B)
    (rStar : Fin q) :
    ∃ (a : ℕ) (f' : RingX n q),
      3 ≤ a ∧
      f' ∈ subringOf (indices n q a) ∧
      p f' = 0 ∧
      ∀ x : Vec L n, ∃ δ : Derivation ℝ L L,
        Fixed p 3 δ ∧
        (∀ t ∈ indices n q 4, t.1 ≠ rStar → δ (p (X t)) = 0) ∧
        ∀ i : Fin n, δ (gradient p f' i) = x i := by
  obtain ⟨a, ha3, hact, hfree⟩ := last_active_ge_three hn hq p hP hB homit
  obtain ⟨f, hf, hf0, u, hu_deg, hu_ne⟩ := hact
  obtain ⟨f', hf', hf'0, hpd_ne⟩ := shear_retarget p hP hf hf0 u.1 rStar u.2 hu_ne
  refine ⟨a, f', ha3, hf', hf'0, fun x => ?_⟩
  have hu_lvl : (rStar, u.2) ∈ level n q a := mem_level.mpr ⟨fun h0 => by
    rw [h0, show deg (0 : MI n) = 0 by simp [deg]] at hu_deg; omega, hu_deg.le⟩
  obtain ⟨δ, hfix_a, hfix_other, hgrad⟩ := movement_on_component (by omega : 1 ≤ a) p
    (hfree (a + 1) (Nat.lt_succ_self a)) hf' (rStar, u.2) hu_lvl hu_deg hpd_ne x
  refine ⟨δ, ?_, ?_, hgrad⟩
  · intro t ht
    exact hfix_a t (included.mpr ((included.mp ht).trans ha3))
  · intro t ht hne
    exact hfix_other t (included.mpr ((included.mp ht).trans (by omega))) hne

def DNSymbolIsolationStep (n q : ℕ) : Prop :=
  ∀ (L : Type) [Field L] [Algebra ℝ L] [CharZero L]
    (p : Point n q L)
    (_hP : RingHom.ker p.toRingHom ∈ (idealPsi2 n q).minimalPrimes)
    (B : Finset (Index n q)) (_hB : B.card ≤ n) (_homit : Omit p B),
    Independent p (indices n q 2) →
    (∃ a : ℕ, 3 ≤ a ∧ ActiveAt p a ∧ ∀ j > a, FreeAt p j) →
    ∃ f : RingX n q, p f = 0 ∧
      ∀ s : Slot2 n, ∃ W ∈ equationsT (F_Psi2 n q), IsDNWeightLeTwo W ∧
        ∃ Δ ∉ RingHom.ker p.toRingHom, ∀ s' : Slot2 n,
          dnSymbol2 W (fun i => rationalTotal q i f) s' = if s' = s then Δ else 0

theorem psi2_exclusion_of_dn_symbol_step (hn : 0 < n) (hq : qThreshold n < q)
    (hstep : DNSymbolIsolationStep n q)
    {L : Type} [Field L] [Algebra ℝ L] [CharZero L]
    (p : Point n q L) (hP : RingHom.ker p.toRingHom ∈ (idealPsi2 n q).minimalPrimes)
    {B : Finset (Index n q)} (hB : B.card ≤ n) (homit : Omit p B) :
    False := by
  have hind2 := independent_twoJet_of_omit hn hq p hP hB homit
  have hlast := last_active_ge_three hn hq p hP hB homit
  obtain ⟨f, hf0, hiso⟩ := hstep L p hP B hB homit hind2 hlast
  exact clearsDN_contradiction_of_symbol hn hq p hP hind2 hf0 hiso

theorem psi2_avoids_of_dn_symbol_step (hn : 0 < n) (hq : qThreshold n < q)
    (hstep : DNSymbolIsolationStep n q) :
    AvoidsSmallSetsPsi2 n q :=
  avoids_of_exclusion fun _ _ _ _ p hP _ hB homit =>
    psi2_exclusion_of_dn_symbol_step hn hq hstep p hP hB homit

theorem psi2_cover_of_dn_symbol_step (hn : 0 < n) (hq : qThreshold n < q)
    (hstep : DNSymbolIsolationStep n q) :
    HasRegularCoverPsi2 n q :=
  hasRegularCoverPsi2_of_avoids (Nat.zero_lt_of_lt hq)
    (psi2_avoids_of_dn_symbol_step hn hq hstep)

theorem allPointsOpenness2_of_dn_symbol_step (hn : 0 < n) (hq : qThreshold n < q)
    (hstep : DNSymbolIsolationStep n q) :
    AllPointsOpenness2 n q :=
  allPointsOpenness2_of_cover (psi2_cover_of_dn_symbol_step hn hq hstep)

end HigherOrderPDE.HigherIsometric.AllPoints
end
