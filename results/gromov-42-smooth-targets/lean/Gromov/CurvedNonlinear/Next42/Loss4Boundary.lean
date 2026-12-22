module

public import Gromov.CurvedNonlinear.Next42.Statement
public import Gromov.CurvedNonlinear.Case1056

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Gromov.Targets Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
  Gromov.CurvedNonlinear

namespace Gromov.CurvedNonlinear.Next42

theorem cost_forces_nullity_le_two : CostKernelDimBound := by
  intro n q K ν _ _ _ p ξ A hq h3 hf hξ
  by_contra! hgt
  have h3le : 3 ≤ Coisotropic.nullity (A.B ξ) := hgt
  have hcost := Coisotropic.cost hq.le hf hξ
  have hmul : 3 * (q - slots n + 3) ≤
      Coisotropic.nullity (A.B ξ) * (q - slots n + Coisotropic.nullity (A.B ξ)) :=
    Nat.mul_le_mul h3le (Nat.add_le_add_left h3le _)
  omega

theorem loss4_nullity_eq_two {n q : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Ambient.Pol n q →+* K} {ξ : Fin n → K} {A : Ambient.Adapter p ν}
    {b c : Ambient.Adapter.Sym n K} {t : SymSlot n}
    (hreg : InLoss4Region n q)
    (hp : Ambient.Adapter.Pairing A.mat ξ b c t) (hc : Ambient.Adapter.contract ξ c = 0)
    (hf : Ambient.Adapter.FixedBudget n A.mat ξ) (hξ : ξ ≠ 0) :
    Coisotropic.nullity (A.B ξ) = 2 := by
  have hle : Coisotropic.nullity (A.B ξ) ≤ 2 :=
    cost_forces_nullity_le_two hreg.2.1 (by have := hreg.2.1; have := hreg.2.2; omega) hf hξ
  have hge : 2 ≤ Coisotropic.nullity (A.B ξ) := Coisotropic.multiple hp hc
  omega

theorem loss4_persistent_only {n q : ℕ} (hreg : InLoss4Region n q)
    (h : ¬Curved.Case42 n q) : Coisotropic.Persistent n q :=
  MovingTenFiftySix.persistent_only_loss4 hreg.1 hreg.2.1 hreg.2.2 h

theorem twelve_eighty_persistent_only (h : ¬Curved.Case42 12 80) :
    Coisotropic.Persistent 12 80 :=
  MovingTenFiftySix.persistent_only_loss4 (by decide) (by decide) (by decide) h

theorem loss4_boundary_persistent_only (r : ℕ) (hr : 1 ≤ r)
    (h : ¬Curved.Case42 (loss4BoundaryN r) (loss4BoundaryQ r)) :
    Coisotropic.Persistent (loss4BoundaryN r) (loss4BoundaryQ r) :=
  loss4_persistent_only (by simp only [InLoss4Region, loss4BoundaryQ, loss4BoundaryN]; omega) h

private lemma two_mul_le_of_loss4 {n q : ℕ} (hn : 10 ≤ n) (hq : slots n < q) :
    2 * n ≤ q := by
  have := Nat.mul_le_mul_left n (show 4 ≤ n + 1 from by omega)
  rw [mul_comm n 4] at this
  unfold slots at hq
  omega

lemma room4_of_loss4 {n q : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Ambient.Pol n q →+* K} {ξ : Fin n → K} {A : Ambient.Adapter p ν}
    {b c : Ambient.Adapter.Sym n K} {t : SymSlot n}
    (hreg : InLoss4Region n q)
    (h : Ambient.Adapter.Pairing A.mat ξ b c t) (hc : Ambient.Adapter.contract ξ c = 0)
    (hz : ξ ≠ 0) (hf : Ambient.Adapter.FixedBudget n A.mat ξ) :
    Many.Room A.mat ξ b c t 4 :=
  Many.room (loss := 4) hreg.2.1
    (by have := hreg.2.1; have := hreg.2.2; omega)
    (by have := hreg.2.1; have := hreg.2.2; omega)
    h hc hz hf

theorem no_persistent_loss4 : TargetNoPersistentLoss4 := by
  intro n q hreg
  have hn : 10 ≤ n := hreg.1
  have hq : slots n < q := hreg.2.1
  have hu : 2 * n ≤ q := two_mul_le_of_loss4 hn hq
  rintro ⟨E, hE, _, r, z, μ, hμ, N, hs, hm, hI, ⟨j, hj⟩, hz, _, _, _, _, hl, _⟩
  let L := AlgebraicClosure E
  let a := algebraMap E L
  let w := a.comp r
  let y := a ∘ z
  have he : RingHom.ker w = RingHom.ker r := RingHom.ker_comp_of_injective r a.injective
  have hy : y j = 1 := by rw [show y j = a (z j) from rfl, hj, map_one]
  have hne : y ≠ 0 := fun h => one_ne_zero (α := L) (hy.symm.trans (congrFun h j))
  have ha : Ambient.mobile (RingHom.ker w) := he.symm ▸ hm
  have hb : ∀ F ∈ Ambient.Graded.ann n q, MvPolynomial.eval₂Hom w y F = 0 := by
    intro F hF
    have hu' := congrArg a (show MvPolynomial.eval₂Hom r z F = 0 from hl hF)
    rw [MvPolynomial.map_eval₂Hom, map_zero] at hu'
    exact hu'
  have hf : Slice.Freedom w y (n - 1) := SymbolPair.free ha hy
  have hg : Slice.Freedom w y := Many.expand hf (by omega)
  obtain ⟨ν, hν, ⟨A⟩⟩ := Ambient.adapt w (Ambient.Adapter.rank hg.no_tests hu)
  obtain ⟨u, v, t, hp⟩ := A.pairs_of hq hne (Ambient.Graded.slow ha hb) (fun s => by
    apply hb
    rw [A.sub]
    exact Ambient.Graded.minor_mem _ _ (A.normal_c s))
  have hc := hp.either.resolve_right (fun ht =>
    hp.fixed_simple hne ht (hg.fixed A) (hq.trans_le A.count))
  have hr : Many.Room A.mat y u v t 4 :=
    room4_of_loss4 hreg hp hc hne (hg.fixed A)
  obtain ⟨d, _, ⟨B⟩⟩ := hr.board (by omega)
  have ht : TenFiftySix.ResidualPoint4 B :=
    ⟨he.symm ▸ hs, ha, ⟨j, hy⟩, fun _ => hb _, hf, Many.change_basis B hr⟩
  exact PersistentTenFiftySix.no_residualPoint4 B hn (by omega) ht

theorem dilation_lift_loss4 : TargetDilationLiftLoss4 := by
  intro n q hreg
  have hu : 2 * n ≤ q := two_mul_le_of_loss4 hreg.1 hreg.2.1
  by_contra h
  exact no_persistent_loss4 n q hreg
    ((Dilation.persistent_iff (by have := hreg.1; omega) hreg.2.1 hu).mpr h)

theorem case42_loss4 : TargetLoss4Region := by
  intro n q hreg
  by_contra h
  exact no_persistent_loss4 n q hreg (loss4_persistent_only hreg h)

theorem nonlinear_case42_loss4 : TargetNonlinearLoss4Region :=
  fun n q hreg => case42_nonlinear (case42_loss4 n q hreg)

theorem nonlinear_case42_loss4_compact {n q : ℕ} (hreg : InLoss4Region n q)
    (M N : Type) [TopologicalSpace M] [TopologicalSpace N]
    [Nonempty M] [CompactSpace M] [Nonempty N]
    [T2Space M] [T2Space N]
    [SecondCountableTopology M] [SecondCountableTopology N]
    [ChartedSpace (R n) M] [ChartedSpace (R q) N]
    [IsManifold 𝓘(ℝ, R n) ∞ M] [IsManifold 𝓘(ℝ, R q) ∞ N]
    {h : Tensors q N} (hh : Curved.PseudoMetric h) :
    ∃ U₀ : Set (M → N),
      Curved.Generic n q U₀ ∧ Curved.Inverts n h U₀ ∧
      CurvedLocallyOpen n q h U₀ ∧ CurvedLifts n q h U₀ :=
  case42_nonlinear_compact (case42_loss4 n q hreg) M N hh

theorem no_persistent_12_80 : ¬Coisotropic.Persistent 12 80 :=
  no_persistent_loss4 12 80 ⟨by decide, by decide, by decide⟩

theorem dilation_lift_12_80 : Dilation.Lift 12 80 :=
  dilation_lift_loss4 12 80 ⟨by decide, by decide, by decide⟩

theorem case42_12_80 : TargetCase42_12_80 :=
  case42_loss4 12 80 ⟨by decide, by decide, by decide⟩

theorem nonlinear_case42_12_80 : TargetNonlinearCase42_12_80 :=
  case42_nonlinear case42_12_80

theorem nonlinear_case42_12_80_compact
    (M N : Type) [TopologicalSpace M] [TopologicalSpace N]
    [Nonempty M] [CompactSpace M] [Nonempty N]
    [T2Space M] [T2Space N]
    [SecondCountableTopology M] [SecondCountableTopology N]
    [ChartedSpace (R 12) M] [ChartedSpace (R 80) N]
    [IsManifold 𝓘(ℝ, R 12) ∞ M] [IsManifold 𝓘(ℝ, R 80) ∞ N]
    {h : Tensors 80 N} (hh : Curved.PseudoMetric h) :
    ∃ U₀ : Set (M → N),
      Curved.Generic 12 80 U₀ ∧ Curved.Inverts 12 h U₀ ∧
      CurvedLocallyOpen 12 80 h U₀ ∧ CurvedLifts 12 80 h U₀ :=
  case42_nonlinear_compact case42_12_80 M N hh

theorem no_persistent_loss4_boundary (r : ℕ) (hr : 1 ≤ r) :
    ¬Coisotropic.Persistent (loss4BoundaryN r) (loss4BoundaryQ r) :=
  no_persistent_loss4 _ _ (by simp only [InLoss4Region, loss4BoundaryQ, loss4BoundaryN]; omega)

theorem dilation_lift_loss4_boundary (r : ℕ) (hr : 1 ≤ r) :
    Dilation.Lift (loss4BoundaryN r) (loss4BoundaryQ r) :=
  dilation_lift_loss4 _ _ (by simp only [InLoss4Region, loss4BoundaryQ, loss4BoundaryN]; omega)

theorem case42_loss4_boundary : TargetLoss4Boundary :=
  fun r hr => case42_loss4 _ _ (by simp only [InLoss4Region, loss4BoundaryQ, loss4BoundaryN]; omega)

theorem nonlinear_case42_loss4_boundary : TargetNonlinearLoss4Boundary :=
  fun r hr => case42_nonlinear (case42_loss4_boundary r hr)

end Gromov.CurvedNonlinear.Next42
end
