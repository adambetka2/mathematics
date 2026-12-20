module

public import gromov.curved_nonlinear.curved_lifting
public import gromov.curved.reorder.range
public import gromov.curved.layer.range
public import gromov.curved.background.periodic
public import gromov.curved.background.compact
public import gromov.curved.region.manifold
public import gromov.curved.free_manifold

@[expose] public section

/-! Nonlinear curved-target local openness (`CurvedLocallyOpen`) and parametric short
homotopy lifting (`CurvedLifts`) across all proved Item 42 cases:
- `n ≤ 9` (including the threshold case `9 → 46`)
- all `Reorder.range42` ranges (`n ≤ 9 ∨ n ≤ 3(q-s)+5 ∨ (n ≤ 4(q-s)+3 ∧ n < 3(q-s+3))`)
- classical generic free range `q ≥ s + 2n`
- all `FiniteAlgebra`, `Generated`, and `FiniteMetric` metrics in every dimension `q > s(n)`
- explicit periodic conformal metrics in every dimension `q > s(n)`, including `10 → 56`
- compact-source specialization preserving the original `Generic ∧ Inverts` class `U₀`. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Gromov.Targets Gromov.Jets

namespace Gromov.CurvedNonlinear

variable {n q : ℕ}

/-- Nonlinear upgrade of any `Curved.Case42 n q`: yields a generic smooth open class `U`
satisfying simultaneous linearized inversion, nonlinear smooth local openness
(`CurvedLocallyOpen`), and parametric short homotopy lifting (`CurvedLifts`) for every
arbitrary-signature smooth pseudo-metric `h` on `(N^q, h)`. -/
def NonlinearCase42 (n q : ℕ) : Prop :=
  ∀ (M N : Type) [Nonempty M] [Nonempty N] [TopologicalSpace M] [TopologicalSpace N]
    [T2Space M] [T2Space N] [SecondCountableTopology M] [SecondCountableTopology N]
    [ChartedSpace (R n) M] [ChartedSpace (R q) N]
    [IsManifold 𝓘(ℝ, R n) ∞ M] [IsManifold 𝓘(ℝ, R q) ∞ N],
    ∀ h : Tensors q N, Curved.PseudoMetric h →
      ∃ U : Set (M → N),
        Curved.Generic n q U ∧ Curved.Inverts n h U ∧
        CurvedLocallyOpen n q h U ∧ CurvedLifts n q h U

/-- Any `Curved.Case42 n q` upgrades immediately to `NonlinearCase42 n q`. -/
theorem case42_nonlinear (h42 : Curved.Case42 n q) : NonlinearCase42 n q := by
  intro M N _ _ _ _ _ _ _ _ _ _ _ _ h hh
  obtain ⟨U₀, hG, hI⟩ := h42 M N h hh
  obtain ⟨U, _, hG', hI', hOpen, hLift⟩ :=
    curved_open_and_lifts_of_generic_inverts hh.1 hG hI
  exact ⟨U, hG', hI', hOpen, hLift⟩

/-- Compact-source upgrade of `Curved.Case42 n q`: on a compact source manifold `M`,
`CurvedLocallyOpen` and `CurvedLifts` hold on the original `Generic ∧ Inverts` class `U₀`. -/
theorem case42_nonlinear_compact (h42 : Curved.Case42 n q)
    (M N : Type) [TopologicalSpace M] [TopologicalSpace N]
    [Nonempty M] [CompactSpace M] [Nonempty N]
    [T2Space M] [T2Space N]
    [SecondCountableTopology M] [SecondCountableTopology N]
    [ChartedSpace (R n) M] [ChartedSpace (R q) N]
    [IsManifold 𝓘(ℝ, R n) ∞ M] [IsManifold 𝓘(ℝ, R q) ∞ N]
    {h : Tensors q N} (hh : Curved.PseudoMetric h) :
    ∃ U₀ : Set (M → N),
      Curved.Generic n q U₀ ∧ Curved.Inverts n h U₀ ∧
      CurvedLocallyOpen n q h U₀ ∧ CurvedLifts n q h U₀ := by
  obtain ⟨U₀, hG, hI⟩ := h42 M N h hh
  exact ⟨U₀, hG, hI, curved_locally_open hh.1 hG hI, curved_lifts_compact hh.1 hG hI⟩

/-! ### 1. All proved dimension ranges (`n ≤ 9`, `Layer`, `Reorder`, `FreeMap`) -/

/-- Nonlinear curved local openness and parametric lifting for all `n ≤ 9` and `q > slots n`. -/
theorem curved_nonlinear_n_le_9 (hn : 0 < n) (hn9 : n ≤ 9) (hq : slots n < q) :
    NonlinearCase42 n q :=
  case42_nonlinear (Curved.Conormal.Layer.range42 hn hq (Or.inl hn9))

/-- Nonlinear curved local openness and parametric lifting at the threshold `9 → 46`. -/
theorem curved_nonlinear_nine_forty_six : NonlinearCase42 9 46 :=
  case42_nonlinear Curved.Conormal.Layer.nine_forty_six

/-- Nonlinear curved local openness and parametric lifting across the entire `Reorder.range42`
region: `n ≤ 9 ∨ n ≤ 3(q - s) + 5 ∨ (n ≤ 4(q - s) + 3 ∧ n < 3(q - s + 3))`. -/
theorem curved_nonlinear_reorder (hn : 0 < n) (hq : slots n < q)
    (h : n ≤ 9 ∨ n ≤ 3 * (q - slots n) + 5 ∨
      n ≤ 4 * (q - slots n) + 3 ∧ n < 3 * (q - slots n + 3)) :
    NonlinearCase42 n q :=
  case42_nonlinear (Curved.Conormal.Reorder.range42 hn hq h)

/-- Explicit `Reorder` benchmark cases `15 → 123`, `19 → 194`, `23 → 281`. -/
theorem curved_nonlinear_fifteen_123 : NonlinearCase42 15 123 :=
  case42_nonlinear Curved.Conormal.Reorder.fifteen_123

theorem curved_nonlinear_nineteen_194 : NonlinearCase42 19 194 :=
  case42_nonlinear Curved.Conormal.Reorder.nineteen_194

theorem curved_nonlinear_twenty_three_281 : NonlinearCase42 23 281 :=
  case42_nonlinear Curved.Conormal.Reorder.twenty_three_281

/-- Nonlinear curved local openness and parametric lifting in the `Reorder.through_two` range
(`q ≥ slots n + 5` and `n < 3(q - slots n + 3)`). -/
theorem curved_nonlinear_through_two (hn : 0 < n) (hq : slots n + 5 ≤ q)
    (hu : n < 3 * (q - slots n + 3)) : NonlinearCase42 n q :=
  case42_nonlinear (Curved.Conormal.Reorder.through_two hn hq hu)

/-- Nonlinear curved local openness and parametric lifting in the classical free range
`q ≥ slots n + 2n`. -/
theorem curved_nonlinear_free (hn : 0 < n) (hq : slots n + 2 * n ≤ q) :
    NonlinearCase42 n q :=
  case42_nonlinear fun M N _ _ _ _ _ _ _ _ _ _ _ _ _h hh =>
    Curved.FreeMap.manifold hn hq M N hh

/-! ### 2. All `FiniteAlgebra` and `FiniteMetric` ambient metrics in every dimension `q > slots n` -/

/-- Nonlinear curved local openness and parametric lifting for ANY `FiniteAlgebra` ambient
pseudo-metric `(N^q, h)` in ANY dimension `q > slots n` (including `10 → 56` and all higher `n`). -/
theorem curved_nonlinear_finiteAlgebra
    (M N : Type) [Nonempty M] [Nonempty N] [TopologicalSpace M] [TopologicalSpace N]
    [T2Space M] [T2Space N] [SecondCountableTopology M] [SecondCountableTopology N]
    [ChartedSpace (R n) M] [ChartedSpace (R q) N]
    [IsManifold 𝓘(ℝ, R n) ∞ M] [IsManifold 𝓘(ℝ, R q) ∞ N]
    (hn : 0 < n) (hq : slots n < q)
    {C₀ : Curved.Conormal.Background.Metrics q} {h : Tensors q N}
    (hh : Curved.PseudoMetric h)
    (hc : Curved.Conormal.Background.Covered C₀ h)
    (ha : Curved.Conormal.Background.FiniteAlgebra C₀) :
    ∃ U : Set (M → N),
      Curved.Generic n q U ∧ Curved.Inverts n h U ∧
      CurvedLocallyOpen n q h U ∧ CurvedLifts n q h U := by
  obtain ⟨U₀, hG, hI⟩ := Curved.Conormal.Background.manifold M hn hq hh hc ha
  obtain ⟨U, _, hG', hI', hOpen, hLift⟩ :=
    curved_open_and_lifts_of_generic_inverts hh.1 hG hI
  exact ⟨U, hG', hI', hOpen, hLift⟩

/-- Nonlinear curved local openness and parametric lifting for ANY `FiniteMetric` ambient
pseudo-metric on `R^q` in ANY dimension `q > slots n`. -/
theorem curved_nonlinear_finiteMetric
    (M : Type) [Nonempty M] [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (R n) M] [IsManifold 𝓘(ℝ, R n) ∞ M]
    (hn : 0 < n) (hq : slots n < q)
    {g : Tensors q (R q)} (hh : Curved.PseudoMetric g)
    (ha : Curved.Conormal.Background.FiniteMetric (g (Compare.std q))) :
    ∃ U : Set (M → R q),
      Curved.Generic n q U ∧ Curved.Inverts n g U ∧
      CurvedLocallyOpen n q g U ∧ CurvedLifts n q g U := by
  obtain ⟨U₀, hG, hI⟩ := Curved.Conormal.Background.finite_metric M hn hq hh ha
  obtain ⟨U, _, hG', hI', hOpen, hLift⟩ :=
    curved_open_and_lifts_of_generic_inverts hh.1 hG hI
  exact ⟨U, hG', hI', hOpen, hLift⟩

/-- Nonlinear curved local openness and parametric lifting for the explicit periodic conformal
metric `(2 + sin y_j) δ` in every dimension `q > slots n`. -/
theorem curved_nonlinear_periodic
    (M : Type) [Nonempty M] [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (R n) M] [IsManifold 𝓘(ℝ, R n) ∞ M]
    (hn : 0 < n) (hq : slots n < q) (j : Fin q) :
    ∃ U : Set (M → R q),
      Curved.Generic n q U ∧
      Curved.Inverts n (Curved.Conormal.Background.Periodic.tensor j) U ∧
      CurvedLocallyOpen n q (Curved.Conormal.Background.Periodic.tensor j) U ∧
      CurvedLifts n q (Curved.Conormal.Background.Periodic.tensor j) U := by
  obtain ⟨U₀, hG, hI⟩ := Curved.Conormal.Background.Periodic.generic M hn hq j
  obtain ⟨U, _, hG', hI', hOpen, hLift⟩ :=
    curved_open_and_lifts_of_generic_inverts
      (Curved.Conormal.Background.Periodic.metric j).1 hG hI
  exact ⟨U, hG', hI', hOpen, hLift⟩

/-- Nonlinear curved local openness and parametric lifting for the periodic conformal metric
at the first open Gromov 42 dimension pair `10 → 56`. -/
theorem curved_nonlinear_ten_fifty_six_periodic
    (M : Type) [Nonempty M] [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (R 10) M] [IsManifold 𝓘(ℝ, R 10) ∞ M] :
    ∃ U : Set (M → R 56),
      Curved.Generic 10 56 U ∧
      Curved.Inverts 10 (Curved.Conormal.Background.Periodic.tensor (0 : Fin 56)) U ∧
      CurvedLocallyOpen 10 56 (Curved.Conormal.Background.Periodic.tensor (0 : Fin 56)) U ∧
      CurvedLifts 10 56 (Curved.Conormal.Background.Periodic.tensor (0 : Fin 56)) U :=
  curved_nonlinear_periodic M (by decide) (by decide) 0

/-! ### 3. Compact targets with chartwise `FiniteAlgebra` and unconditional open-dense regional Item 42 -/

/-- Nonlinear curved local openness and parametric lifting on ANY compact smooth target manifold
`N^q` whose metric is locally `FiniteAlgebra` near every point (NO shared algebra across charts),
in EVERY dimension `0 < n, slots n < q`. -/
theorem curved_nonlinear_compact_local_finiteAlgebra
    (M N : Type) [Nonempty M] [Nonempty N]
    [TopologicalSpace M] [TopologicalSpace N]
    [T2Space M] [T2Space N] [CompactSpace N]
    [SecondCountableTopology M] [SecondCountableTopology N]
    [ChartedSpace (R n) M] [ChartedSpace (R q) N]
    [IsManifold 𝓘(ℝ, R n) ∞ M] [IsManifold 𝓘(ℝ, R q) ∞ N]
    (hn : 0 < n) (hq : slots n < q)
    {h : Tensors q N} (hh : Curved.PseudoMetric h)
    (hloc : ∀ y : N, ∃ (d : Chart q N) (g : R q → Mat q),
      y ∈ d.val.source ∧ Curved.Metric g ∧ Curved.Conormal.Background.FiniteAlgebra {g} ∧
        Filter.EventuallyEq (nhds (d.val y)) g (h d)) :
    ∃ U : Set (M → N),
      Curved.Generic n q U ∧ Curved.Inverts n h U ∧
      CurvedLocallyOpen n q h U ∧ CurvedLifts n q h U := by
  obtain ⟨U₀, hG, hI⟩ :=
    Curved.Conormal.Background.compact_manifold_of_local_finiteAlgebra M N hn hq hh hloc
  obtain ⟨U, _, hG', hI', hOpen, hLift⟩ :=
    curved_open_and_lifts_of_generic_inverts hh.1 hG hI
  exact ⟨U, hG', hI', hOpen, hLift⟩

/-- Nonlinear curved local openness and parametric lifting on ANY compact smooth target manifold
`N^q` whose metric is locally `FiniteMetric` near every point (unrelated transcendental generators
in different charts), in EVERY dimension `0 < n, slots n < q`. -/
theorem curved_nonlinear_compact_local_finiteMetric
    (M N : Type) [Nonempty M] [Nonempty N]
    [TopologicalSpace M] [TopologicalSpace N]
    [T2Space M] [T2Space N] [CompactSpace N]
    [SecondCountableTopology M] [SecondCountableTopology N]
    [ChartedSpace (R n) M] [ChartedSpace (R q) N]
    [IsManifold 𝓘(ℝ, R n) ∞ M] [IsManifold 𝓘(ℝ, R q) ∞ N]
    (hn : 0 < n) (hq : slots n < q)
    {h : Tensors q N} (hh : Curved.PseudoMetric h)
    (hloc : ∀ y : N, ∃ (d : Chart q N) (g : R q → Mat q),
      y ∈ d.val.source ∧ Curved.Metric g ∧ Curved.Conormal.Background.FiniteMetric g ∧
        Filter.EventuallyEq (nhds (d.val y)) g (h d)) :
    ∃ U : Set (M → N),
      Curved.Generic n q U ∧ Curved.Inverts n h U ∧
      CurvedLocallyOpen n q h U ∧ CurvedLifts n q h U := by
  obtain ⟨U₀, hG, hI⟩ :=
    Curved.Conormal.Background.compact_manifold_of_local_finiteMetric M N hn hq hh hloc
  obtain ⟨U, _, hG', hI', hOpen, hLift⟩ :=
    curved_open_and_lifts_of_generic_inverts hh.1 hG hI
  exact ⟨U, hG', hI', hOpen, hLift⟩

/-- **Unconditional regional nonlinear Item 42 on ANY smooth pseudo-Riemannian manifold `(N^q, h)`**:
for EVERY `0 < n, slots n < q` (with NO algebraic, analytic, or low-dimension assumption),
EVERY chart `d : Chart q N`, and EVERY nonempty open `W ⊆ d.val.target`, there exists a nonempty
open `V : Opens (R q)` with `V ⊆ W` on which `Generic ∧ Inverts ∧ CurvedLocallyOpen ∧ CurvedLifts`
holds for EVERY smooth `n`-manifold `M`. -/
theorem curved_nonlinear_manifold_chart_open
    (hn : 0 < n) (hq : slots n < q)
    {N : Type} [TopologicalSpace N] [ChartedSpace (R q) N]
    {h : Tensors q N} (hh : Curved.PseudoMetric h) (d : Chart q N)
    {W : Set (R q)} (hW : IsOpen W) (hWne : W.Nonempty) (hWd : W ⊆ d.val.target) :
    ∃ (V : TopologicalSpace.Opens (R q)) (_ : Nonempty V),
      (V : Set (R q)) ⊆ W ∧
      ∀ (M : Type) [Nonempty M] [TopologicalSpace M] [T2Space M]
        [SecondCountableTopology M] [ChartedSpace (R n) M] [IsManifold 𝓘(ℝ, R n) ∞ M],
        ∃ U : Set (M → V),
          Curved.Generic n q U ∧
          Curved.Inverts n (Curved.Conormal.Region.openTensor V (h d)) U ∧
          CurvedLocallyOpen n q (Curved.Conormal.Region.openTensor V (h d)) U ∧
          CurvedLifts n q (Curved.Conormal.Region.openTensor V (h d)) U := by
  obtain ⟨V, hVne, hVW, hInv⟩ :=
    Curved.Conormal.Region.manifold_chart_open_inverts hn hq hh d hW hWne hWd
  have hVt : (V : Set (R q)) ⊆ d.val.target := hVW.trans hWd
  have hpm : Curved.PseudoMetric (Curved.Conormal.Region.openTensor V (h d)) :=
    Curved.Conormal.Region.openTensor_pseudoMetric ((hh.1.1 d).mono hVt)
      (fun z hz => hh.1.2.1 d z (hVt hz)) (fun z hz => hh.2 d z (hVt hz))
  refine ⟨V, hVne, hVW, fun M _ _ _ _ _ _ => ?_⟩
  obtain ⟨U₀, hG, hI⟩ := hInv M
  obtain ⟨U, _, hG', hI', hOpen, hLift⟩ :=
    curved_open_and_lifts_of_generic_inverts hpm.1 hG hI
  exact ⟨U, hG', hI', hOpen, hLift⟩

/-- **Unconditional open-dense nonlinear Item 42 on ANY smooth pseudo-Riemannian manifold `(N^q, h)`**:
for EVERY `0 < n, slots n < q` and EVERY smooth `PseudoMetric h` of arbitrary signature, the set
of points `y ∈ N` possessing a chart neighborhood `V ⊆ d.val.target` on which full nonlinear
Item 42 (`Generic ∧ Inverts ∧ CurvedLocallyOpen ∧ CurvedLifts`) holds for ALL smooth `n`-manifolds
`M` is **open and dense** in `N`. -/
theorem curved_nonlinear_manifold_regular_region_dense
    (hn : 0 < n) (hq : slots n < q)
    {N : Type} [TopologicalSpace N] [ChartedSpace (R q) N]
    {h : Tensors q N} (hh : Curved.PseudoMetric h) :
    let Ω : Set N :=
      {y : N | ∃ (d : Chart q N) (V : TopologicalSpace.Opens (R q)) (_ : Nonempty V),
        y ∈ d.val.source ∧ d.val y ∈ (V : Set (R q)) ∧ (V : Set (R q)) ⊆ d.val.target ∧
        ∀ (M : Type) [Nonempty M] [TopologicalSpace M] [T2Space M]
          [SecondCountableTopology M] [ChartedSpace (R n) M] [IsManifold 𝓘(ℝ, R n) ∞ M],
          ∃ U : Set (M → V),
            Curved.Generic n q U ∧
            Curved.Inverts n (Curved.Conormal.Region.openTensor V (h d)) U ∧
            CurvedLocallyOpen n q (Curved.Conormal.Region.openTensor V (h d)) U ∧
            CurvedLifts n q (Curved.Conormal.Region.openTensor V (h d)) U}
    IsOpen Ω ∧ Dense Ω := by
  intro Ω
  constructor
  · rw [isOpen_iff_mem_nhds]
    rintro y ⟨d, V, hVne, hysrc, hyv, hVt, hNL⟩
    have hopen : IsOpen (d.val.source ∩ d.val ⁻¹' (V : Set (R q))) :=
      d.val.continuousOn.isOpen_inter_preimage d.val.open_source V.isOpen
    refine Filter.mem_of_superset (hopen.mem_nhds ⟨hysrc, hyv⟩) ?_
    rintro p ⟨hpsrc, hpv⟩
    exact ⟨d, V, hVne, hpsrc, hpv, hVt, hNL⟩
  · rw [dense_iff_inter_open]
    intro O hO ⟨y₀, hy₀⟩
    let d : Chart q N := ⟨chartAt (R q) y₀, chart_mem_atlas _ _⟩
    let W : Set (R q) := d.val '' (O ∩ d.val.source)
    have hWopen : IsOpen W :=
      d.val.isOpen_image_of_subset_source (hO.inter d.val.open_source) Set.inter_subset_right
    have hWne : W.Nonempty := ⟨d.val y₀, y₀, ⟨hy₀, mem_chart_source (R q) y₀⟩, rfl⟩
    have hWd : W ⊆ d.val.target := by
      rintro _ ⟨p, hp, rfl⟩; exact d.val.map_source hp.2
    obtain ⟨V, hVne, hVW, hNL⟩ := curved_nonlinear_manifold_chart_open hn hq hh d hWopen hWne hWd
    have ⟨⟨z, hzV⟩⟩ := hVne
    obtain ⟨p, ⟨hpO, hpsrc⟩, hpz⟩ := hVW hzV
    refine ⟨p, hpO, d, V, hVne, hpsrc, hpz.symm ▸ hzV, hVW.trans hWd, hNL⟩

end Gromov.CurvedNonlinear
end
