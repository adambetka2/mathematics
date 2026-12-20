module

public import higher_order_pde.higher_isometric.all_points.dndescent

@[expose] public section

/-!
# General-`n` Architecture for All-Points Gromov 73–74 Openness

This module collects the parts of the all-points proof that ALREADY scale unconditionally to
arbitrary dimension `n ≥ 1` and codimension `q > qThreshold n = symDim n 2 + symDim n 4`, and
isolates the exact remaining finite-dimensional step needed to extend `n = 1, 2` to `n ≥ 3`.

## What already scales unconditionally to ALL `n ≥ 1, q > qThreshold n`

1. **Ambient `GL(q)` shear & translation invariance of minimal primes** (`symmetry.lean`):
   `shear_minimal_psi2`, `pderiv_zero_minimal_psi2`, `shear_retarget`.
2. **Universal 2-jet algebraic independence** (`symmetry.lean`):
   `independent_twoJet_of_omit` — for ANY minimal prime `P = ker p` of `idealPsi2 n q` omitting
   at most `n` jet coordinates (`B.card ≤ n`, `Omit p B`), the entire 2-jet `indices n q 2` is
   algebraically independent (`Independent p (indices n q 2)`).
3. **Last active order `a ≥ 3`** (`symmetry.lean`):
   `last_active_ge_three` — every such minimal prime has a last active order `a ≥ 3` with
   `FreeAt p j` for all `j > a`.
4. **Component-localized covariant motion** (`symmetry.lean` & `retarget_and_move_fixing_others`
   below): for ANY chosen ambient component `r_* : Fin q` and ANY prescribed target covector
   `x : Vec L n`, shearing the active polynomial `f` to `r_*` produces `f' ∈ ker p ∩ subringOf (indices n q a)`
   and a derivation `δ : Derivation ℝ L L` such that:
   - `δ` fixes ALL `a`-jets (hence all `3`-jets on ALL `q` components),
   - `δ` fixes ALL `(a + 1)`-jets (hence ALL `4`-jets!) on EVERY component `r ≠ r_*`,
   - `δ (gradient p f' i) = x i` for every `i : Fin n`.
   Notice that `q - 1 ≥ symDim n 2 + symDim n 4` components remain completely frozen through
   order `4` while `gradient p f'` varies linearly in any constant direction `x ∈ L^n`.
5. **Universal Douglis–Nirenberg weighted power descent & base-case contradiction** (`dndescent.lean`):
   `clearsDN_exists_of_mem`, `dn_weight_le_two_reduce`, `clearsDN_step_of_symbol`,
   `clearsDN_zero_false`, `clearsDN_contradiction_of_symbol`, and `avoids_of_exclusion`.
6. **Compilation to finite regular covers and global strong Whitney openness** (`statement.lean`):
   `hasRegularCoverPsi2_of_avoids`, `allPointsOpenness2_of_cover`.

## The single remaining step for `n ≥ 3`

`DNSymbolIsolationStep n q` isolates the exact finite-dimensional step proved in `dndescent.lean`
for `n = 1` (`q ≥ 3`) and in `dnmatrix2.lean` + `exclusion2.lean` for `n = 2` (`q ≥ 9`):
constructing, for a minimal prime `ker p` omitting at most `n` jet coordinates (already equipped
with `Independent p (indices n q 2)` and `a ≥ 3`), an element `f ∈ ker p` and DN-weight-`≤ 2`
prolonged equations `W_s ∈ equationsT (F_Psi2 n q)` whose DN-weight-2 symbol along
`gradient p f` isolates each slot `s : Slot2 n` with a multiplier outside `ker p`.

For `n = 2`, prolonging `F_Psi2 2 q` to order `D = 2` on `q - 1 ≥ 8` components yields a
`54 × 39` linear system (31 DN-weight-`≥ 3` pivot columns + 8 DN-weight-2 symbol columns)
whose rank-39 nonvanishing in direction `e₀` or `e₁` is proved via exact syzygies and
homogeneous derivation lifting (`exclusion2.lean`). Scaling to `n ≥ 3` reduces to establishing
the analogous finite-rank prolonged DN-weight-2 symbol isolation step for `n ≥ 3`.
-/

set_option autoImplicit false
noncomputable section

open scoped BigOperators
open MvPolynomial Gromov Gromov.Jets Gromov.Universal Gromov.TwoJet Gromov.Targets Gromov.Curved.Poly
open HigherOrderPDE HigherOrderPDE.Engine

namespace HigherOrderPDE.HigherIsometric.AllPoints

variable {n q : ℕ}

/-- **Component-localized retargeting + 4-jet-freezing motion** (ALL `n ≥ 1`, `q > qThreshold n`):
given any minimal prime `ker p` of `idealPsi2 n q` omitting at most `n` jet coordinates, ANY
chosen ambient component `r_* : Fin q` admits an active `a`-jet polynomial `f' ∈ ker p` (`a ≥ 3`)
whose gradient can be differentiated to ANY target covector `x : Vec L n` by a derivation `δ`
that fixes all `3`-jets everywhere and all `4`-jets on every component `r ≠ r_*`. -/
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

/-- The exact remaining finite-dimensional step needed to scale the all-points proof from
`n = 1, 2` to arbitrary `n ≥ 1, q > qThreshold n`: given a minimal prime `ker p` of
`idealPsi2 n q` omitting at most `n` jet coordinates — together with the already-proved
`Independent p (indices n q 2)` and last active order `a ≥ 3` — produce `f ∈ ker p` and
DN-weight-`≤ 2` prolonged equations isolating each slot `s : Slot2 n` outside `ker p`. -/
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

/-- **General-`n` Prime Exclusion from `DNSymbolIsolationStep`**. -/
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

/-- **General-`n` Small-Set Avoidance from `DNSymbolIsolationStep`**. -/
theorem psi2_avoids_of_dn_symbol_step (hn : 0 < n) (hq : qThreshold n < q)
    (hstep : DNSymbolIsolationStep n q) :
    AvoidsSmallSetsPsi2 n q :=
  avoids_of_exclusion fun _ _ _ _ p hP _ hB homit =>
    psi2_exclusion_of_dn_symbol_step hn hq hstep p hP hB homit

/-- **General-`n` Regular Codimension-`(n + 1)` Cover from `DNSymbolIsolationStep`**. -/
theorem psi2_cover_of_dn_symbol_step (hn : 0 < n) (hq : qThreshold n < q)
    (hstep : DNSymbolIsolationStep n q) :
    HasRegularCoverPsi2 n q :=
  hasRegularCoverPsi2_of_avoids (Nat.zero_lt_of_lt hq)
    (psi2_avoids_of_dn_symbol_step hn hq hstep)

/-- **General-`n` All-Points Global Openness from `DNSymbolIsolationStep`**. -/
theorem allPointsOpenness2_of_dn_symbol_step (hn : 0 < n) (hq : qThreshold n < q)
    (hstep : DNSymbolIsolationStep n q) :
    AllPointsOpenness2 n q :=
  allPointsOpenness2_of_cover (psi2_cover_of_dn_symbol_step hn hq hstep)

end HigherOrderPDE.HigherIsometric.AllPoints
end
