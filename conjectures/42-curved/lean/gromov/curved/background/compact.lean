module

public import gromov.curved.background.metric

@[expose] public section

/-! Closure of `FiniteAlgebra` under finite unions, removing the common-algebra hypothesis
across charts on any compact smooth target manifold `N^q` in every dimension `q > slots n`. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Background

open Gromov.Jets Ambient Ambient.Graded MvPolynomial
open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets Gromov.Jets.RealChart Gromov.Curved.FreeMap

variable {n q : ℕ}

/-- The empty metric family vacuously has `FiniteAlgebra`. -/
theorem FiniteAlgebra.empty : FiniteAlgebra (∅ : Metrics q) := by
  intro f ha
  have h0 : aeval (fun i => aeval (values (∅ : Metrics q)) (f i)) (MvPolynomial.X (R := ℝ) (0 : ℕ)) = 0 :=
    funext fun x => False.elim x.1.property
  exact MvPolynomial.X_ne_zero (R := ℝ) (0 : ℕ)
    (algebraicIndependent_iff.mp ha (MvPolynomial.X (R := ℝ) (0 : ℕ)) h0)

/-- `FiniteAlgebra` is closed under binary union: if `P₁ ≠ 0` kills `f` on `C₁` and `P₂ ≠ 0`
kills `f` on `C₂`, then `P₁ * P₂ ≠ 0` kills `f` on `C₁ ∪ C₂`. -/
theorem FiniteAlgebra.union {C₁ C₂ : Metrics q}
    (h₁ : FiniteAlgebra C₁) (h₂ : FiniteAlgebra C₂) : FiniteAlgebra (C₁ ∪ C₂) := by
  intro f ha
  let r₁ : ((C₁ ∪ C₂ : Metrics q) × R q → ℝ) →ₐ[ℝ] (C₁ × R q → ℝ) :=
    { toFun := fun φ x => φ (⟨x.1.val, Or.inl x.1.property⟩, x.2)
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  let r₂ : ((C₁ ∪ C₂ : Metrics q) × R q → ℝ) →ₐ[ℝ] (C₂ × R q → ℝ) :=
    { toFun := fun φ x => φ (⟨x.1.val, Or.inr x.1.property⟩, x.2)
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  have hr₁ (i : ℕ) : r₁ (aeval (values (C₁ ∪ C₂)) (f i)) = aeval (values C₁) (f i) := by
    rw [comp_aeval_apply]; rfl
  have hr₂ (i : ℕ) : r₂ (aeval (values (C₁ ∪ C₂)) (f i)) = aeval (values C₂) (f i) := by
    rw [comp_aeval_apply]; rfl
  have h₁' := h₁ f
  rw [algebraicIndependent_iff] at h₁'
  push Not at h₁'
  obtain ⟨P₁, hP₁_eq, hP₁_ne⟩ := h₁'
  have h₂' := h₂ f
  rw [algebraicIndependent_iff] at h₂'
  push Not at h₂'
  obtain ⟨P₂, hP₂_eq, hP₂_ne⟩ := h₂'
  have hprod_eq : aeval (fun i => aeval (values (C₁ ∪ C₂)) (f i)) (P₁ * P₂) = 0 := by
    rw [map_mul]
    funext x
    rw [Pi.mul_apply, Pi.zero_apply]
    rcases x.1.property with h | h
    · have he : aeval (fun i => aeval (values (C₁ ∪ C₂)) (f i)) P₁ x =
          r₁ (aeval (fun i => aeval (values (C₁ ∪ C₂)) (f i)) P₁) (⟨x.1.val, h⟩, x.2) := rfl
      rw [he, comp_aeval_apply]
      have hfun : (fun i => r₁ (aeval (values (C₁ ∪ C₂)) (f i))) =
          fun i => aeval (values C₁) (f i) := funext hr₁
      rw [hfun, hP₁_eq, Pi.zero_apply, zero_mul]
    · have he : aeval (fun i => aeval (values (C₁ ∪ C₂)) (f i)) P₂ x =
          r₂ (aeval (fun i => aeval (values (C₁ ∪ C₂)) (f i)) P₂) (⟨x.1.val, h⟩, x.2) := rfl
      rw [he, comp_aeval_apply]
      have hfun : (fun i => r₂ (aeval (values (C₁ ∪ C₂)) (f i))) =
          fun i => aeval (values C₂) (f i) := funext hr₂
      rw [hfun, hP₂_eq, Pi.zero_apply, mul_zero]
  exact mul_ne_zero hP₁_ne hP₂_ne (algebraicIndependent_iff.mp ha (P₁ * P₂) hprod_eq)

/-- `FiniteAlgebra` is closed under finite `Finset` indexed unions. -/
theorem FiniteAlgebra.biUnion {ι : Type*} (s : Finset ι) (F : ι → Metrics q)
    (h : ∀ i ∈ s, FiniteAlgebra (F i)) : FiniteAlgebra (⋃ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (FiniteAlgebra.empty (q := q))
  | insert a s ha ih =>
    have heq : (⋃ i ∈ insert a s, F i) = F a ∪ ⋃ i ∈ s, F i := by
      ext m; simp
    rw [heq]
    exact FiniteAlgebra.union (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Any finite collection of individually `FiniteAlgebra` metrics has `FiniteAlgebra` jointly,
with NO shared generating algebra required across different metrics. -/
theorem FiniteAlgebra.of_finite {C₀ : Metrics q} (hfin : C₀.Finite)
    (h : ∀ m ∈ C₀, FiniteAlgebra {m}) : FiniteAlgebra C₀ := by
  have heq : C₀ = ⋃ m ∈ hfin.toFinset, ({m} : Metrics q) := by
    ext x; simp
  rw [heq]
  exact FiniteAlgebra.biUnion hfin.toFinset (fun m => {m}) fun m hm =>
    h m (hfin.mem_toFinset.mp hm)

/-- On ANY compact smooth `q`-manifold `N`, if every point `y ∈ N` has a chart `d` and a local
smooth metric `g` agreeing with `h d` near `d(y)` whose singleton `{g}` has `FiniteAlgebra`
(with NO common algebra across charts), then `h` admits a finite `Covered C₀ h` with
`FiniteAlgebra C₀`. -/
theorem covered_compact_of_local_finiteAlgebra
    {N : Type} [Nonempty N] [TopologicalSpace N] [T2Space N] [CompactSpace N]
    [ChartedSpace (R q) N] {h : Tensors q N}
    (hloc : ∀ y : N, ∃ (d : Chart q N) (g : R q → Mat q),
      y ∈ d.val.source ∧ Metric g ∧ FiniteAlgebra {g} ∧ g =ᶠ[𝓝 (d.val y)] h d) :
    ∃ C₀ : Metrics q, C₀.Finite ∧ Covered C₀ h ∧ FiniteAlgebra C₀ := by
  classical
  let : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace (R q) N
  choose d_of g_of hsrc hmet hfa heq using hloc
  have hopen_nbhd (y : N) :
      ∃ W : Set N, IsOpen W ∧ y ∈ W ∧ W ⊆ (d_of y).val.source ∧
        ∀ p ∈ W, g_of y =ᶠ[𝓝 ((d_of y).val p)] h (d_of y) := by
    obtain ⟨V, hV_nhds, hV_eq⟩ := eventually_iff_exists_mem.mp (heq y)
    obtain ⟨U', hU'_sub, hU'_open, hU'_mem⟩ := mem_nhds_iff.mp hV_nhds
    refine ⟨(d_of y).val.source ∩ (d_of y).val ⁻¹' U',
      (d_of y).val.continuousOn.isOpen_inter_preimage (d_of y).val.open_source hU'_open,
      ⟨hsrc y, hU'_mem⟩, inter_subset_left, fun p hp => ?_⟩
    filter_upwards [hU'_open.mem_nhds hp.2] with z hz
    exact hV_eq z (hU'_sub hz)
  choose W hW_open hyW hW_sub hW_eq using hopen_nbhd
  choose L_of hL_comp hyL hL_sub using fun y : N => exists_compact_subset (hW_open y) (hyW y)
  choose K_of hK_comp hyK hK_sub using fun y : N => exists_compact_subset isOpen_interior (hyL y)
  obtain ⟨S, hS_cov⟩ := isCompact_univ.elim_finite_subcover
    (fun y : N => interior (K_of y)) (fun _ => isOpen_interior)
    (fun p _ => mem_iUnion.mpr ⟨p, hyK p⟩)
  have hS_ne : S.Nonempty := by
    obtain ⟨p₀⟩ := ‹Nonempty N›
    obtain ⟨y, hyS, _⟩ := mem_iUnion₂.mp (hS_cov (mem_univ p₀))
    exact ⟨y, hyS⟩
  let y₀ : N := hS_ne.choose
  have hy₀S : y₀ ∈ S := hS_ne.choose_spec
  let Llist : List N := S.toList
  let m : ℕ := Llist.length
  let pt : ℕ → N := fun j => if hj : j < m then Llist[j] else y₀
  have hpt_mem (j : ℕ) : pt j ∈ S := by
    dsimp only [pt]
    split_ifs with hj
    · exact Finset.mem_toList.mp (List.getElem_mem hj)
    · exact hy₀S
  let D : Cover q N :=
    { chart := fun j => d_of (pt j)
      K := fun j => if j < m then K_of (pt j) else ∅
      L := fun j => if j < m then L_of (pt j) else ∅
      compact := fun j => by split_ifs; exact hK_comp _; exact isCompact_empty
      large := fun j => by split_ifs; exact hL_comp _; exact isCompact_empty
      nested := fun j => by split_ifs; exact hK_sub _; simp
      inside := fun j => by
        split_ifs
        · exact (hL_sub _).trans (hW_sub _)
        · exact empty_subset _
      localFinite := fun x => ⟨univ, univ_mem,
        (Finset.finite_toSet (Finset.range m)).subset fun j hj => by
          change ((if j < m then L_of (pt j) else ∅) ∩ univ).Nonempty at hj
          rw [inter_univ] at hj
          by_contra hlt
          simp only [Finset.mem_coe, Finset.mem_range, not_lt] at hlt
          have hEmpty : (if j < m then L_of (pt j) else ∅) = ∅ := ite_eq_right (not_lt.mpr hlt)
          rw [hEmpty] at hj
          exact hj.ne_empty rfl⟩
      covers := fun p => by
        obtain ⟨y, hyS, hp⟩ := mem_iUnion₂.mp (hS_cov (mem_univ p))
        obtain ⟨j, hj, hget⟩ := List.getElem_of_mem (Finset.mem_toList.mpr hyS)
        refine ⟨j, ?_⟩
        have hjm : j < m := hj
        have hptj : pt j = y := by dsimp only [pt]; rw [dite_eq_left hjm]; exact hget
        simpa [hjm, hptj] using hp }
  let C₀ : Metrics q := ↑(S.image g_of)
  have hC₀_fin : C₀.Finite := Finset.finite_toSet _
  have hC₀_fa : FiniteAlgebra C₀ :=
    FiniteAlgebra.of_finite hC₀_fin fun met hmet => by
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hmet)
      exact hfa y
  refine ⟨C₀, hC₀_fin, ⟨D, fun j => g_of (pt j), ?_, fun j => hmet (pt j), ?_⟩, hC₀_fa⟩
  · intro j
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem g_of (hpt_mem j))
  · intro j p hp
    dsimp only [D] at hp ⊢
    by_cases hjm : j < m
    · rw [ite_eq_left hjm] at hp
      exact hW_eq (pt j) p (hL_sub (pt j) (interior_subset (hK_sub (pt j) hp)))
    · rw [ite_eq_right hjm] at hp; exact False.elim hp

/-- **Local-to-global Gromov 42 on compact target manifolds (`FiniteAlgebra`)**:
on ANY compact smooth `q`-manifold `N`, local chartwise `FiniteAlgebra` (with NO shared
generating algebra across charts) implies `∃ U, Generic n q U ∧ Curved.Inverts n h U` for
every smooth `n`-manifold `M` and every `0 < n, slots n < q`. -/
theorem compact_manifold_of_local_finiteAlgebra
    (M N : Type) [Nonempty M] [Nonempty N]
    [TopologicalSpace M] [TopologicalSpace N]
    [T2Space M] [T2Space N] [CompactSpace N]
    [SecondCountableTopology M] [SecondCountableTopology N]
    [ChartedSpace (R n) M] [ChartedSpace (R q) N]
    [IsManifold 𝓘(ℝ, R n) ∞ M] [IsManifold 𝓘(ℝ, R q) ∞ N]
    (hn : 0 < n) (hq : slots n < q)
    {h : Tensors q N} (hh : PseudoMetric h)
    (hloc : ∀ y : N, ∃ (d : Chart q N) (g : R q → Mat q),
      y ∈ d.val.source ∧ Metric g ∧ FiniteAlgebra {g} ∧ g =ᶠ[𝓝 (d.val y)] h d) :
    ∃ U : Set (M → N), Generic n q U ∧ Curved.Inverts n h U := by
  obtain ⟨C₀, _, hcov, hfa⟩ := covered_compact_of_local_finiteAlgebra hloc
  exact manifold M hn hq hh hcov hfa

/-- **Local-to-global Gromov 42 on compact target manifolds (`FiniteMetric`)**:
if every point of a compact smooth `q`-manifold `N` has a local chart in which `h` agrees near
that point with a `FiniteMetric` metric on `R q` (each chart may use completely unrelated
transcendental generators), then `Generic ∧ Inverts` holds in every dimension `0 < n, slots n < q`. -/
theorem compact_manifold_of_local_finiteMetric
    (M N : Type) [Nonempty M] [Nonempty N]
    [TopologicalSpace M] [TopologicalSpace N]
    [T2Space M] [T2Space N] [CompactSpace N]
    [SecondCountableTopology M] [SecondCountableTopology N]
    [ChartedSpace (R n) M] [ChartedSpace (R q) N]
    [IsManifold 𝓘(ℝ, R n) ∞ M] [IsManifold 𝓘(ℝ, R q) ∞ N]
    (hn : 0 < n) (hq : slots n < q)
    {h : Tensors q N} (hh : PseudoMetric h)
    (hloc : ∀ y : N, ∃ (d : Chart q N) (g : R q → Mat q),
      y ∈ d.val.source ∧ Metric g ∧ FiniteMetric g ∧ g =ᶠ[𝓝 (d.val y)] h d) :
    ∃ U : Set (M → N), Generic n q U ∧ Curved.Inverts n h U :=
  compact_manifold_of_local_finiteAlgebra M N hn hq hh fun y => by
    obtain ⟨d, g, hsrc, hmet, hfm, heq⟩ := hloc y
    exact ⟨d, g, hsrc, hmet, (hfm.generated hmet).finite_algebra, heq⟩

end Gromov.Curved.Conormal.Background
end
