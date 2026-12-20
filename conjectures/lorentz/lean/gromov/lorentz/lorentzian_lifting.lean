module

public import gromov.lorentz.signature

@[expose] public section

/-!
Objective 2, Part 1: Stable parametric short lifting for compact families of regular evolving
metrics of fixed signature `(p, m)` (including Lorentzian metrics `(n - 1, 1)` and 4D spacetimes
in 11D Minkowski space ℝ^{10, 1}, cf. arXiv:1311.6203).

We prove:
- `evolving_signature_lifts`: `EvolvingSignatureLifts p m hpm C S` for every cover `C` and
  signature-`η` machine `S`, via finite-step compact induction using `repairSigEvolving` +
  `stableSig` + `signature_stable_family`.
- `lorentzian_lifting`: `LorentzianLifting` for all `n > 0`, `qp + qm > s_n`, and `p + m = n`.
- `lorentzian_lifting_11d`: Explicit 11-dimensional spacetime specialization (`n = 4, ℝ^{10, 1}`,
  `IsSpacetime4`).
-/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets Gromov.Nash Gromov.Lifting Gromov.Patching

namespace Gromov.Lorentz

section EvolvingLifting

variable {n q k : ℕ} {P M : Type} [TopologicalSpace P] [TopologicalSpace M]
  [ChartedSpace (R n) M] {η : Sig q} {C : Cover n M} {S : MachineSig (n := n) η k}
  {U V K : Set M} {X : P → M → R q} {g : Time × P → Tensors n M}

/-- Smooth blending of two `TensorFamily`s along a smooth scalar function `χ : M → ℝ`. -/
def blendTensor (χ : M → ℝ) (g₁ g₂ : Time × P → Tensors n M) : Time × P → Tensors n M :=
  fun a c x => g₁ a c x + χ (c.val.symm x) • (g₂ a c x - g₁ a c x)

lemma tensorFamily_reparam [IsManifold 𝓘(ℝ, R n) ∞ M] {g : Time × P → Tensors n M}
    (hg : TensorFamily n U g) (r : Clip) :
    TensorFamily n U (fun a => g (r.re a)) := by
  refine ⟨fun c x hx hU' a => ?_, fun a => hg.2.1 (r.re a), fun a => hg.2.2 (r.re a)⟩
  exact (hg.1 c x hx hU' (r.re a)).reparam r.continuous.continuousAt rfl

lemma tensorFamily_blend [IsManifold 𝓘(ℝ, R n) ∞ M] {χ : M → ℝ}
    (hχ : ContMDiff 𝓘(ℝ, R n) 𝓘(ℝ) ∞ χ)
    {g₁ g₂ : Time × P → Tensors n M}
    (hg₁ : TensorFamily n U g₁) (hg₂ : TensorFamily n U g₂) :
    TensorFamily n U (blendTensor χ g₁ g₂) := by
  refine ⟨fun c x hx hU' a => ?_, fun a c x hx hU' i j => ?_,
    fun a c d x hx hU' hd i j => ?_⟩
  · have h1 := hg₁.1 c x hx hU' a
    have h2 := hg₂.1 c x hx hU' a
    have hr : Reg (χ ∘ c.val.symm) x :=
      (c.val.open_target.eventually_mem hx).mono fun y ht => scalar_of_smooth hχ c ⟨y, ht⟩
    exact h1.add ((Family.const hr).bilin (h2.sub h1) (ContinuousLinearMap.lsmul ℝ ℝ))
  · simp only [blendTensor, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      hg₁.2.1 a c x hx hU' i j, hg₂.2.1 a c x hx hU' i j]
  · have hχ_eq : χ (d.val.symm (d.val (c.val.symm x))) = χ (c.val.symm x) := by
      rw [d.val.left_inv hd]
    simp only [blendTensor, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hχ_eq,
      hg₁.2.2 a c d x hx hU' hd i j, hg₂.2.2 a c d x hx hU' hd i j]
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    congr 1 <;>
      (refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring)

/-- Bundled problem data for evolving-metric short lifting on `(U, V, K)`. -/
structure EvolvingData (C : Cover n M) (S : MachineSig (n := n) η k) (U V K : Set M)
    (X : P → M → R q) (g : Time × P → Tensors n M) : Prop where
  large : IsOpen U
  small : IsOpen V
  inside : V ⊆ U
  maps_X : Maps n U X
  reg_X : ∀ a, RegularSig C S U (X a)
  fam_g : TensorFamily n U g
  zero_g : ∀ a, ∀ c, ∀ x ∈ c.val.target, c.val.symm x ∈ U →
    g (0, a) c x = metricSig η (X a) c x
  off_g : ∀ a, ∀ c, ∀ x ∈ c.val.target, c.val.symm x ∈ U \ K →
    g a c x = metricSig η (X a.2) c x

/-- Inductive state carried across compact subsets `A ⊆ K` during finite-step evolving lifting. -/
def CarriedEvolving (η : Sig q) (U V K : Set M) (X : P → M → R q)
    (g : Time × P → Tensors n M) (A : Set M) : Prop :=
  ∃ (Y : Time × P → M → R q) (gcur : Time × P → Tensors n M) (W D : Set M) (s : Clip),
    IsOpen W ∧ A ⊆ W ∧ W ⊆ V ∧ IsCompact D ∧ D ⊆ V ∧
    Maps n U Y ∧ TensorFamily n U gcur ∧
    (∀ a, SolvesSig η U (gcur (0, a)) (X a)) ∧
    (∀ a, SolvesSig η U (gcur a) (Y a)) ∧
    (∀ a, ∀ c, ∀ x ∈ c.val.target, c.val.symm x ∈ W → gcur a c x = g (s.re a) c x) ∧
    (∀ a, ∀ c, ∀ x ∈ c.val.target, c.val.symm x ∈ U \ K → gcur a c x = metricSig η (X a.2) c x) ∧
    (∀ a, Y (0, a) = X a) ∧
    (∀ a, EqOn (Y a) (X a.2) Dᶜ) ∧
    (∀ a, (∀ t, ∀ c, ∀ x ∈ c.val.target, c.val.symm x ∈ U →
        g (t, a) c x = metricSig η (X a) c x) →
      (∀ t, Y (t, a) = X a) ∧
      (∀ t, ∀ c, ∀ x ∈ c.val.target, c.val.symm x ∈ U →
        gcur (t, a) c x = metricSig η (X a) c x))

variable [T2Space M] [SecondCountableTopology M] [IsManifold 𝓘(ℝ, R n) ∞ M] [CompactSpace P]

theorem EvolvingData.step (T : EvolvingData C S U V K X g) {A B : Set M}
    (prev : CarriedEvolving η U V K X g A) (hB : IsCompact B) {i : ℕ}
    (hi : B ⊆ V ∩ interior (C.K i)) : CarriedEvolving η U V K X g (A ∪ B) := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (R n) M
  obtain ⟨Y, gcur, W, D, s, hW, hAW, hWV, hD, hDV, hY, hgcur, hgcur0, hsol, hagW, hgoff,
    hY0, hYoff, hfix⟩ := prev
  have hv : IsOpen (V ∩ interior (C.K i)) := T.small.inter isOpen_interior
  obtain ⟨F, hF, hBF, hFv⟩ := exists_compact_between hB hv hi
  obtain ⟨L, hL, hFL, hLv⟩ := exists_compact_between hF hv hFv
  obtain ⟨χ, hχ, hχ0, _⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    𝓘(ℝ, R n) (n := ⊤) hB.isClosed hBF
  let O : Set M := V ∩ interior {y | χ y = 1}
  have hO : IsOpen O := T.small.inter isOpen_interior
  have hBO : B ⊆ O := subset_inter (hi.trans inter_subset_left)
    (subset_interior_iff_mem_nhdsSet.mpr hχ)
  let gnext : Time × P → Tensors n M := blendTensor χ gcur (fun a => g (s.re a))
  have hgnext_fam : TensorFamily n U gnext :=
    tensorFamily_blend χ.contMDiff hgcur (tensorFamily_reparam T.fam_g s)
  have hgnext0 : ∀ a, SolvesSig η U (gnext (0, a)) (X a) := by
    intro a c x hx hU'
    have h1 : gcur (0, a) c x = metricSig η (X a) c x := (hgcur0 a c x hx hU').symm
    have h2 : g (s.re (0, a)) c x = metricSig η (X a) c x := by
      rw [s.start]
      exact T.zero_g a c x hx hU'
    simp only [gnext, blendTensor, h1, h2, sub_self, smul_zero, add_zero]
  have hY_offF : ∀ a, SolvesSig η (U \ F) (gnext a) (Y a) := by
    intro a c x hx ⟨hU', hnotF⟩
    have h0 : χ (c.val.symm x) = 0 := hχ0 _ hnotF
    simp only [gnext, blendTensor, h0, zero_smul, add_zero]
    exact hsol a c x hx hU'
  have hLV : L ⊆ V := hLv.trans inter_subset_left
  have hLC : L ⊆ C.K i := fun y hy => interior_subset (hLv hy).2
  have hfit_X : ∀ a, ∀ y ∈ L,
      jet k (localMap (X a) (C.chart i)) ((C.chart i).val y) ∈ S.domain :=
    fun a y hy => T.reg_X a i y (hLC hy) (T.inside (hLV hy))
  obtain ⟨r, Z, hZ, hZsol, hZoff, hZfix⟩ := repairSigEvolving T.large hF hL hFL
    (hLV.trans T.inside) (C.chart i) (hLC.trans (C.small_inside i)) hfit_X hgnext_fam
    hY hY0 hgnext0 hY_offF
  refine ⟨Z, fun a => gnext (r.re a), W ∪ O, D ∪ L, s.thenDo r,
    hW.union hO, union_subset_union hAW hBO, union_subset hWV inter_subset_left,
    hD.union hL, union_subset hDV hLV, hZ, tensorFamily_reparam hgnext_fam r, ?_, hZsol, ?_, ?_,
    ?_, ?_, ?_⟩
  · intro a c x hx hU'
    dsimp only
    rw [r.start]
    exact hgnext0 a c x hx hU'
  · intro a c x hx hWO
    rcases hWO with hmemW | hmemO
    · have h1 : gcur (r.re a) c x = g (s.re (r.re a)) c x := hagW (r.re a) c x hx hmemW
      simp only [gnext, blendTensor, h1, sub_self, smul_zero, add_zero]
      rfl
    · have h1 : χ (c.val.symm x) = 1 := interior_subset hmemO.2
      simp only [gnext, blendTensor, h1, one_smul, add_sub_cancel]
      rfl
  · intro a c x hx hUK
    have h1 : gcur (r.re a) c x = metricSig η (X a.2) c x := hgoff (r.re a) c x hx hUK
    have h2 : g (s.re (r.re a)) c x = metricSig η (X a.2) c x := T.off_g (s.re (r.re a)) c x hx hUK
    simp only [gnext, blendTensor, h1, h2, sub_self, smul_zero, add_zero]
  · intro a
    have hsol0 : SolvesSig η U (gnext (r.re (0, a))) (Y (r.re (0, a))) := by
      rw [r.start, hY0]
      exact hgnext0 a
    rw [hZfix (0, a) hsol0, r.start, hY0]
  · intro a y hy
    have hnotD : y ∉ D := fun h => hy (Or.inl h)
    have hnotL : y ∉ L := fun h => hy (Or.inr h)
    exact (hZoff a hnotL).trans (hYoff (r.re a) hnotD)
  · intro a hstat
    obtain ⟨hYstat, hgcstat⟩ := hfix a hstat
    have hgn_stat : ∀ t, ∀ c, ∀ x ∈ c.val.target, c.val.symm x ∈ U →
        gnext (t, a) c x = metricSig η (X a) c x := by
      intro t c x hx hU'
      have h1 := hgcstat t c x hx hU'
      have h2 := hstat (s.time t) c x hx hU'
      simp only [gnext, blendTensor, Clip.re, h1, h2, sub_self, smul_zero, add_zero]
    refine ⟨fun t => ?_, fun t => hgn_stat (r.time t)⟩
    have hsolt : SolvesSig η U (gnext (r.re (t, a))) (Y (r.re (t, a))) := by
      intro c x hx hU'
      change metricSig η (Y (r.time t, a)) c x = gnext (r.time t, a) c x
      rw [hYstat (r.time t), hgn_stat (r.time t) c x hx hU']
    rw [hZfix (t, a) hsolt]
    exact hYstat (r.time t)

theorem EvolvingData.finite (T : EvolvingData C S U V K X g)
    (hK : IsCompact K) (hKV : K ⊆ V) : CarriedEvolving η U V K X g K := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (R n) M
  let R := CarriedEvolving η U V K X g
  have hbase_fam : TensorFamily n U (fun a : Time × P => metricSig (n := n) η (X a.2)) := by
    refine ⟨fun c x hx hU' a => ?_, fun a c x _ _ i l => metricSig_symm η (X a.2) c x i l,
      fun a c d x hx hU' hd i l => ?_⟩
    · exact Family.metricSig (η := η)
        ((T.maps_X.reparam (r := Prod.snd (α := Time)) continuous_snd) c x hx hU' a)
    · have ho : x ∈ overlap c d := ⟨hx, hd⟩
      have hU'' : d.val.symm (changeCoord c d x) ∈ U := by
        rwa [changeCoord, Function.comp_apply, d.val.left_inv hd]
      exact metricSig_transport ho (T.maps_X d _ (switched ho).1 hU'' a.2).atPt i l
  have empty : R ∅ :=
    ⟨X ∘ Prod.snd, fun a => metricSig (n := n) η (X a.2), ∅, ∅,
      ⟨id, continuous_id, Eventually.of_forall fun _ => rfl⟩,
      isOpen_empty, Subset.rfl, empty_subset _, isCompact_empty, empty_subset _,
      T.maps_X.reparam continuous_snd, hbase_fam,
      fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl,
      fun _ _ _ _ h => False.elim h, fun _ _ _ _ _ => rfl,
      fun _ => rfl, fun _ _ _ => rfl, fun _ _ => ⟨fun _ => rfl, fun _ _ _ _ _ => rfl⟩⟩
  let extend := fun B : Set M => ∀ A, IsCompact A → R A →
    ∃ D, IsCompact D ∧ A ∪ B ⊆ D ∧ R D
  have e : extend K := by
    refine hK.induction_on (p := extend) ?_ ?_ ?_ ?_
    · exact fun A hA h => ⟨A, hA, union_subset Subset.rfl (empty_subset _), h⟩
    · exact fun _ _ h e A hA ha => by
        obtain ⟨D, hD, hs, hr⟩ := e A hA ha
        exact ⟨D, hD, (union_subset_union Subset.rfl h).trans hs, hr⟩
    · intro B E eb ee A hA ha
      obtain ⟨D, hD, h1, hd⟩ := eb A hA ha
      obtain ⟨F, hF, h2, hf⟩ := ee D hD hd
      exact ⟨F, hF, by rw [← union_assoc]; exact (union_subset_union h1 Subset.rfl).trans h2, hf⟩
    · intro y hy
      obtain ⟨i, hi⟩ := C.covers y
      obtain ⟨B, hB, hb, hv⟩ := exists_compact_subset (T.small.inter isOpen_interior)
        (show y ∈ V ∩ interior (C.K i) from ⟨hKV hy, hi⟩)
      exact ⟨B, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hb),
        fun A hA ha => ⟨A ∪ B, hA.union hB, Subset.rfl, T.step ha hB hv⟩⟩
  obtain ⟨D, _, hs, Y, gcur, W, F, s, hW, hd, rest⟩ := e ∅ isCompact_empty empty
  exact ⟨Y, gcur, W, F, s, hW, subset_union_right.trans (hs.trans hd), rest⟩

/-- Stable parametric short lifting for compact families of evolving metrics of signature `(p, m)`. -/
theorem evolving_signature_lifts {p m : ℕ} (hpm : p + m = n)
    (C : Cover n M) (S : MachineSig (n := n) η k) :
    EvolvingSignatureLifts p m hpm C S := by
  intro P _ _ U V K hU hV hK hKV hVU X g hX hreg hsig hg hg0 hgoff
  have T : EvolvingData C S U V K X g := ⟨hU, hV, hVU, hX, hreg, hg, hg0, hgoff⟩
  obtain ⟨Y, gcur, W, D, s, hW, hKW, hWV, hD, hDV, hY, _, _, hsol, hagW, hgoff_cur,
    hY0, hYoff, hfix⟩ := T.finite hK hKV
  have hsol_g : ∀ a, SolvesSig η U (g (s.re a)) (Y a) := by
    intro a c x hx hU'
    have h1 := hsol a c x hx hU'
    by_cases hyK : c.val.symm x ∈ K
    · exact h1.trans (hagW a c x hx (hKW hyK))
    · exact h1.trans ((hgoff_cur a c x hx ⟨hU', hyK⟩).trans
        (hgoff (s.re a) c x hx ⟨hU', hyK⟩).symm)
  have hstab_reg := stableSig hreg hY hY0 hD (hDV.trans hVU) hYoff
  have hstab_sig := signature_stable_family hU hD (hDV.trans hVU) hY hY0 hYoff hsig
  obtain ⟨rc, hrc⟩ := clip (hstab_reg.and hstab_sig)
  obtain ⟨ε, hε, ht⟩ := interval (rc.fixed.and s.fixed)
  refine ⟨Y ∘ rc.re, D, ε, hD, hDV, hε, hY.reparam rc.continuous,
    fun a => (hrc a.1).1 a.2, fun a => (hrc a.1).2 a.2, ?_, fun a => hYoff _, ?_, ?_⟩
  · intro a
    rw [Function.comp_apply, rc.start, hY0]
  · intro t htle a
    have hsr : s.re (rc.re (t, a)) = (t, a) := by
      simp [Clip.re, (ht t htle).1, (ht t htle).2]
    have h1 := hsol_g (rc.re (t, a))
    rwa [hsr] at h1
  · intro a hstat t
    exact (hfix a hstat).1 (rc.time t)

end EvolvingLifting

/-- Objective 2, Part 1: Lorentzian lifting in arbitrary signature ℝ^{qp, qm} (`qp + qm > s_n`)
and arbitrary metric signature `(p, m)` (`p + m = n`), including 4D spacetimes in 11D. -/
theorem lorentzian_lifting : LorentzianLifting := by
  intro n qp qm p m hpm hn hq M _ _ _ _ _ _
  obtain ⟨C, ρ, A, b, _, hA, hU, _⟩ := global_linear hn hq M
  let η := stdSig qp qm
  have hη : IsUnitSig η := stdSig_isUnit qp qm
  refine ⟨_, C, fromPlanSig η hη hA, ?_, liftingSig C _, evolving_signature_lifts hpm C _⟩
  rw [classOfSig_fromPlanSig]
  exact hU

/-- Explicit 11-dimensional Lorentzian spacetime specialization (`n = 4, ℝ^{10, 1}, IsSpacetime4`,
cf. arXiv:1311.6203): `10 + 1 = 11 > s_4 = 10`. -/
theorem lorentzian_lifting_11d
    (M : Type) [Nonempty M] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (R 4) M] [IsManifold 𝓘(ℝ, R 4) ∞ M] :
    ∃ (k : ℕ) (C : Cover 4 M) (S : MachineSig (n := 4) (minkowskiSig 10) k),
      GoodSet 4 (ClassOfSig C S) ∧
      LiftsSig C S ∧
      EvolvingSignatureLifts 3 1 (by decide : 3 + 1 = 4) C S :=
  lorentzian_lifting 4 10 1 3 1 (by decide) (by decide) (by decide) M

end Gromov.Lorentz
end
