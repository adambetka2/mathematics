module

public import gromov.lorentz.nash_sig
public import gromov.lorentz.pseudo77
public import gromov.rounds

@[expose] public section

/-!
Signature-generic De Leo smooth local openness (`LocallyOpenSig`) for arbitrary constant
diagonal signatures η (in particular ℝ^{qp, qm} with qp + qm > s_n).

Reuses the cover refinement, coloring, partition weights, gauge transfer, and cutoff lemmas
from `de-leo-openness` (`Gromov.Patching`), upgrading only the metric-dependent patching steps
(`one_patchSig`, `batch_deltaSig`, `roundsSig`, `nonlinearSig`, `locally_openSig`) to `metricSig η`.
-/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets Gromov.Nash Gromov.Patching Gromov.Universal

namespace Gromov.Lorentz

variable {n q k m a b : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
  {η : Sig q} {C D : Cover n M} {ρ : Partition n M} {S : MachineSig (n := n) η k}
  {X Y U : M → R q} {g h : Tensors n M} {c d : Chart n M} {x : R n} {i j : ℕ} {p : M}

/-! ### 1. Indefinite metric tensor smoothness and coordinate transport -/

lemma metricSig_symm (η : Sig q) (X : M → R q) (c : Chart n M) (x : R n) (i l : Fin n) :
    metricSig η X c x i l = metricSig η X c x l i := by
  simp only [metricSig]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma metricSig_transport [IsManifold 𝓘(ℝ, R n) ∞ M] {f : M → R q} (hx : x ∈ overlap c d)
    (hf : ContDiffAt ℝ ∞ (localMap f d) (changeCoord c d x)) (i l : Fin n) :
    metricSig η f c x i l =
      ∑ a, ∑ b, J c d x i a * J c d x l b * metricSig η f d (changeCoord c d x) a b := by
  have he (u : Fin n) (r : Fin q) : partialMap f c x u r =
      ∑ a, J c d x u a * partialMap f d (changeCoord c d x) a r := by
    unfold partialMap
    rw [(map_change hx f).fderiv_eq, fderiv_comp _ (hf.differentiableAt (by simp))
      ((change_smooth hx).differentiableAt (by simp)), ContinuousLinearMap.comp_apply]
    conv_lhs => rw [← basis_sum (fderiv ℝ (changeCoord c d) x (basisVector u))]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rfl
  simp only [metricSig, he]
  have hterm (r : Fin q) :
      η r * (∑ a, J c d x i a * partialMap f d (changeCoord c d x) a r) *
        (∑ b, J c d x l b * partialMap f d (changeCoord c d x) b r) =
      ∑ a, ∑ b, J c d x i a * J c d x l b *
        (η r * partialMap f d (changeCoord c d x) a r *
          partialMap f d (changeCoord c d x) b r) := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  simp_rw [hterm]
  calc ∑ r : Fin q, ∑ a : Fin n, ∑ b : Fin n,
        J c d x i a * J c d x l b *
          (η r * partialMap f d (changeCoord c d x) a r *
            partialMap f d (changeCoord c d x) b r)
      = ∑ a : Fin n, ∑ r : Fin q, ∑ b : Fin n,
        J c d x i a * J c d x l b *
          (η r * partialMap f d (changeCoord c d x) a r *
            partialMap f d (changeCoord c d x) b r) := Finset.sum_comm
    _ = ∑ a : Fin n, ∑ b : Fin n, ∑ r : Fin q,
        J c d x i a * J c d x l b *
          (η r * partialMap f d (changeCoord c d x) a r *
            partialMap f d (changeCoord c d x) b r) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a : Fin n, ∑ b : Fin n,
        J c d x i a * J c d x l b *
          ∑ r : Fin q, η r * partialMap f d (changeCoord c d x) a r *
            partialMap f d (changeCoord c d x) b r :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => (Finset.mul_sum _ _ _).symm

lemma metricSig_tensor [IsManifold 𝓘(ℝ, R n) ∞ M] {f : M → R q} (hf : SmoothMap n f) :
    SmoothTensor (metricSig (n := n) η f) := by
  refine ⟨fun c => ?_, fun c x _ i l => metricSig_symm η f c x i l,
    fun c d x hx hd i l => ?_⟩
  · refine contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun l => ?_
    have hpart (u : Fin n) (r : Fin q) :
        ContDiffOn ℝ ∞ (fun x => partialMap f c x u r) c.val.target := by
      have hfd : ContDiffOn ℝ ∞ (fderiv ℝ (localMap f c)) c.val.target :=
        fun x hx => ((patch_of_map hf c ⟨x, hx⟩).fderiv_right (by simp)).contDiffWithinAt
      have hev : ContDiffOn ℝ ∞ (fun x => fderiv ℝ (localMap f c) x (basisVector u)) c.val.target :=
        hfd.clm_apply contDiffOn_const
      exact (ContinuousLinearMap.proj r : R q →L[ℝ] ℝ).contDiff.comp_contDiffOn hev
    exact ContDiffOn.sum fun r _ => (contDiffOn_const.mul (hpart i r)).mul (hpart l r)
  · have ho : x ∈ overlap c d := ⟨hx, hd⟩
    exact metricSig_transport ho (patch_of_map hf d ⟨changeCoord c d x, (switched ho).1⟩) i l

/-! ### 2. Single-patch placement and round-by-round nonlinear openness for signature η -/

lemma metricSig_place (D : Cover n M) (ρ : Partition n M) (i : ℕ) (X : M → R q)
    (h : Tensors n M) {v : R n → R q}
    (he : phiSig η (localMap X (D.chart i) + v) =
      phiSig η (localMap X (D.chart i)) + cut ρ i h (D.chart i)) {x : R n}
    (hx : x ∈ (D.chart i).val.target) :
    (metricSig (n := n) η (X + place (D.chart i) v) - metricSig (n := n) η X) (D.chart i) x =
      ρ i ((D.chart i).val.symm x) • h (D.chart i) x := by
  have hh : localMap (X + place (D.chart i) v) (D.chart i) =ᶠ[𝓝 x]
      localMap X (D.chart i) + v :=
    (EventuallyEq.refl _ (localMap X (D.chart i))).add (place_germ hx v)
  have he' := congrFun he x
  rw [Pi.add_apply, (cut_in ρ i h hx).eq_of_nhds] at he'
  change phiSig η (localMap (X + place (D.chart i) v) (D.chart i)) x -
    phiSig η (localMap X (D.chart i)) x = _
  have E : phiSig η (localMap (X + place (D.chart i) v) (D.chart i)) x =
      phiSig η (localMap X (D.chart i) + v) x := by
    simp only [phiSig_eq_pairSig, pairSig, hh.fderiv_eq]
  rw [E, he', add_sub_cancel_left]
  rfl

structure PreparedSig (D : Cover n M) (S : MachineSig (n := n) η k) (X : M → R q) : Prop where
  smooth : SmoothMap n X
  fits : ∀ i, ∀ x ∈ outer D i, jet k (localMap X (D.chart i)) x ∈ S.domain

structure ChangeSig (η : Sig q) (D : Cover n M) (ρ : Partition n M) (Y : M → R q)
    (g : Tensors n M) (i m : ℕ) (r : Pos) (U : M → R q) : Prop where
  smooth : SmoothMap n U
  off : ∀ p ∉ D.L i, U p = 0
  small : ∀ p ∈ D.L i, Control m (localMap U (D.chart i)) ((D.chart i).val p) r.val
  delta : ∀ c : Chart n M, ∀ x ∈ c.val.target, c.val.symm x ∈ D.L i →
    (metricSig (n := n) η (Y + U) - metricSig (n := n) η Y) c x = ρ i (c.val.symm x) • g c x

variable [T2Space M] [IsManifold 𝓘(ℝ, R n) ∞ M]

theorem one_patchSig (hρ : Inside ρ D) (P : PreparedSig D S X) (hm : k + 1 ≤ m)
    (i : ℕ) (r : Pos) :
    ∃ ε : Pos, ∀ {Y : M → R q} {g : Tensors n M}, SmoothMap n Y → SmoothTensor g →
      (∀ p ∈ D.L i, Control (loss m) (localMap (Y - X) (D.chart i)) ((D.chart i).val p) ε.val) →
      (∀ p ∈ D.L i, Control (loss m) (g (D.chart i)) ((D.chart i).val p) ε.val) →
      ∃ U, ChangeSig η D ρ Y g i m r U := by
  obtain ⟨b, hb, H⟩ := localizedSig S hm (D.compact_image i) (outer_compact D i)
    (inner_nested D i) (fun _ hx => reg_map P.smooth (outer_in D i hx)) (P.fits i) r.property
  obtain ⟨a, ha⟩ := cut_small hρ i (loss m) hb
  refine ⟨⟨min b a.val, lt_min hb a.property⟩, ?_⟩
  intro Y g hY hg h₁ h₂
  have he := cut_smooth hρ i hg
  have hb' := ha hg (fun p hp => (h₂ p hp).mono le_rfl (min_le_right _ _))
  have hu : ∀ x ∈ outer D i,
      Control (loss m) (localMap Y (D.chart i) - localMap X (D.chart i)) x b := by
    rintro _ ⟨p, hp, rfl⟩
    exact (h₁ p hp).mono le_rfl (min_le_left _ _)
  obtain ⟨v, hv, ho, hs, eq⟩ := H (fun x hx => reg_map hY (outer_in D i hx)) hu he
    (cut_symm ρ i hg _) (cut_off hρ i g) hb'
  have hU : SmoothMap n (place (D.chart i) v) :=
    extend_local (D.chart i) (D.large i).isClosed (D.inside i) (fun _ => place_off ho)
      (fun x => hv.contDiffAt.congr_of_eventuallyEq (place_germ x.property v))
  refine ⟨_, hU, fun _ => place_off ho, fun p hp => (hs _).congr
    (place_germ ((D.chart i).val.map_source (D.inside i hp)) v).symm, ?_⟩
  intro c x hx hp
  have hu : x ∈ overlap c (D.chart i) := ⟨hx, D.inside i hp⟩
  apply tensor_scale ((metricSig_tensor (η := η) (hY.add hU)).sub (metricSig_tensor (η := η) hY)) hg hu
  rw [metricSig_place D ρ i Y g eq (switched hu).1]
  simp only [changeCoord, Function.comp_apply, (D.chart i).val.left_inv (D.inside i hp)]

omit [IsManifold 𝓘(ℝ, R n) ∞ M] in
lemma batch_deltaSig (H : Refinement C D) (hρ : Inside ρ D)
    {r : Gauge} {U₀ : ℕ → M → R q} (hu : ∀ i, ChangeSig η D ρ Y g i b (r i) (U₀ i)) (a : ℕ)
    (hx : x ∈ c.val.target) :
    metricSig η (Y + batch D a U₀) c x =
      metricSig η Y c x + Weight ρ a (c.val.symm x) • g c x := by
  by_cases hh : ∃ i, Active D a (c.val.symm x) i
  · obtain ⟨i, hi⟩ := hh
    rw [weight_active H hρ hi]
    have he := (hu i).delta c x hx hi.2
    have hg := local_congr hx ((EventuallyEq.refl _ Y).add
      (batch_germ H hi (fun j => (hu j).off)))
    have eq : metricSig η (Y + batch D a U₀) c x = metricSig η (Y + U₀ i) c x := by
      funext u v
      simp only [metricSig, partialMap, localMap, hg.fderiv_eq]
    rw [eq, ← he, Pi.sub_apply, Pi.sub_apply, add_sub_cancel]
  · have hg := local_congr hx ((EventuallyEq.refl _ Y).add (batch_empty D U₀ hh))
    rw [add_zero] at hg
    rw [weight_empty hρ hh, zero_smul, add_zero]
    funext u v
    simp only [metricSig, partialMap, localMap, hg.fderiv_eq]

lemma batch_smallSig (H : Refinement C D) (r : Gauge) (m : ℕ) :
    ∃ t : Gauge, ∀ {Y : M → R q} {g : Tensors n M} {U₀ : ℕ → M → R q},
      (∀ i, ChangeSig η D ρ Y g i m (t i) (U₀ i)) → ∀ a : ℕ,
      Box D m (half r) (localMap (batch D a U₀)) := by
  obtain ⟨t, ht⟩ := transfer D (tests D m r) q
  refine ⟨t, ?_⟩
  intro Y g U₀ hu a j p hp
  have hc := D.inside j hp
  by_cases hh : ∃ i, Active D a p i
  · obtain ⟨i, hi⟩ := hh
    have he := batch_germ H hi (fun l => (hu l).off)
    exact (ht i j p hi.2 hp _ (hu i).smooth ((hu i).small p hi.2)).congr
      (he.symm.comp_tendsto ((D.chart j).val.tendsto_symm hc))
  · have he := (batch_empty D U₀ hh).comp_tendsto ((D.chart j).val.tendsto_symm hc)
    rw [control_iff, localMap, jet_zero he, norm_zero]
    exact ((half r j).property).le

theorem roundsSig (H : Refinement C D) (hρ : Inside ρ D) (P : PreparedSig D S X) (b : ℕ)
    (hm : k + 1 ≤ m) (r : Gauge) :
    ∃ (l : ℕ) (s : Gauge), ∀ g : Tensors n M, SmoothTensor g → Box D l s g →
      ∃ Y : M → R q, SmoothMap n Y ∧ Box D m r (localMap (Y - X)) ∧
        ∀ c : Chart n M, ∀ x ∈ c.val.target,
          metricSig η Y c x = metricSig η X c x + partialWeight ρ b (c.val.symm x) • g c x := by
  induction b generalizing m r with
  | zero =>
    refine ⟨m, r, fun g _ _ => ⟨X, P.smooth, ?_, ?_⟩⟩
    · intro i p _ l _
      rw [sub_self]
      change ‖iteratedFDeriv ℝ l (0 : R n → R q) _‖ ≤ _
      simpa using (r i).property.le
    · intro c x _
      simp [partialWeight]
  | succ a ih =>
    obtain ⟨t, ht⟩ := batch_smallSig (η := η) (ρ := ρ) H r m
    choose ε he using fun i => one_patchSig hρ P hm i (t i)
    obtain ⟨l, s, hs⟩ := ih (m := max m (loss m)) (hm.trans (le_max_left _ _)) (meet (half r) ε)
    refine ⟨max l (loss m), meet s ε, ?_⟩
    intro g hg hb
    obtain ⟨Y, hY, hy, hstep⟩ := hs g hg hb.left
    choose U₀ hu using fun i => he i hY hg (hy.right i) (hb.right i)
    have hU := batch_smooth H (fun i => (hu i).smooth) (fun i => (hu i).off) a
    refine ⟨Y + batch D a U₀, hY.add hU, add_small P.smooth hY hU hy.left (ht hu a), ?_⟩
    intro c x hx
    rw [batch_deltaSig H hρ hu a hx, hstep c x hx, partialWeight, partialWeight,
      Finset.sum_range_succ, add_smul, add_assoc]

theorem nonlinearSig (H : Refinement C D) (hρ : Inside ρ D) (P : PreparedSig D S X)
    (v w : Window n M) :
    ∃ u : Window n M, ∀ h : Tensors n M, SmoothTensor h → Close u (metricSig η X) h →
      ∃ Y : M → R q, SmoothMap n Y ∧ Close v (localMap X) (localMap Y) ∧
        Close w (localMap X) (localMap Y) ∧ same (metricSig η Y) h := by
  obtain ⟨r, hr⟩ := to_window D v q
  obtain ⟨s, hs⟩ := to_window D w q
  obtain ⟨l, t, Ht⟩ := roundsSig H hρ P (n + 2) (le_max_left (k + 1) (max v.order w.order)) (meet r s)
  refine ⟨tests D l t, fun h hh hc => ?_⟩
  have hX := metricSig_tensor (η := η) P.smooth
  obtain ⟨Y, hY, hy, hg⟩ := Ht _ (hh.sub hX) (from_close hX hh hc)
  have he := hy.mono (le_max_right _ (max v.order w.order)) (s := meet r s) (fun _ => le_rfl)
  refine ⟨Y, hY, hr X Y P.smooth hY he.left, hs X Y P.smooth hY he.right, ?_⟩
  intro c x hx
  rw [hg c x hx, full H hρ, one_smul, Pi.sub_apply, Pi.sub_apply, add_sub_cancel]

/-- De Leo smooth local openness for arbitrary unit signature η on `C.admissible b (Expr.budget A b)`. -/
theorem locally_openSig [SecondCountableTopology M]
    (η : Sig q) (hη : IsUnitSig η) {A : Plan.System n q} {b : RingX n q}
    (hA : Plan.Inverts A b) (hU : GoodSet n (C.admissible b (Expr.budget A b))) :
    LocallyOpenSig η n (C.admissible b (Expr.budget A b)) := by
  obtain ⟨D, H⟩ := refine_cover C
  obtain ⟨ρ, hρ⟩ := D.split
  intro X hX v
  obtain ⟨w, hw⟩ := hU.2.1 X hX
  have P : PreparedSig D (fromPlanSig η hη hA) X := by
    refine ⟨hX.1, ?_⟩
    rintro i _ ⟨p, hp, rfl⟩
    rw [H.chart i]
    exact hX.2 (parent i) _ ⟨p, H.inside i hp, rfl⟩
  obtain ⟨u, hu⟩ := nonlinearSig H hρ P v w
  refine ⟨u, fun h hh hc => ?_⟩
  obtain ⟨Y, hY, hv, hy, he⟩ := hu h hh hc
  exact ⟨Y, hw Y hY hy, hv, he⟩

end Gromov.Lorentz
end
