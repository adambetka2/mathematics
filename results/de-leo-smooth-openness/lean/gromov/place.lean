module

public import gromov.cut

@[expose] public section

/-! Move a supported displacement from a chart to the manifold and transport its metric change. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Patching

variable {n q k : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
  {C : Cover n M} {ρ : Partition n M} {p : M}

open Gromov.Nash

variable {a b : ℕ} {D : Cover n M} {X Y U : M → R q} {g h : Tensors n M}
  {c d : Chart n M} {x : R n} {i j : ℕ}

variable {v : R n → R q} {t : ℝ} {S : Machine n q k} {m : ℕ}

open Classical in
def place (d : Chart n M) (v : R n → R q) (p : M) := if p ∈ d.val.source then v (d.val p) else 0

lemma place_germ (hx : x ∈ d.val.target) (v : R n → R q) :
    localMap (place d v) d =ᶠ[𝓝 x] v := by
  filter_upwards [d.val.open_target.eventually_mem hx] with y hy
  simp [localMap,place,d.val.map_target hy,d.val.right_inv hy]

lemma place_off (hv : Off (outer D i) v) (hp : p ∉ D.L i) :
    place (D.chart i) v p = 0 := by
  unfold place
  split
  · rename_i h
    apply hv
    rintro ⟨z,hz,he⟩
    exact hp (((D.chart i).val.injOn (D.inside i hz) h he) ▸ hz)
  · rfl

lemma tensor_scale (hg : SmoothTensor g) (hh : SmoothTensor h) (hx : x ∈ overlap c d)
    (ht : g d (changeCoord c d x) = t • h d (changeCoord c d x)) : g c x = t • h c x := by
  funext a b
  simp only [Pi.smul_apply,smul_eq_mul,hg.2.2 c d x hx.1 hx.2,hh.2.2 c d x hx.1 hx.2,
    Finset.mul_sum]
  change g d (d.val (c.val.symm x)) = _ at ht
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
    rw [ht,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,changeCoord,Function.comp_apply]
    ring

lemma metric_place (D : Cover n M) (ρ : Partition n M) (i : ℕ) (X : M → R q)
    (h : Tensors n M)
    (he : phi (localMap X (D.chart i) + v) =
      phi (localMap X (D.chart i)) + cut ρ i h (D.chart i)) {x : R n}
    (hx : x ∈ (D.chart i).val.target) :
    (metric (n := n) (X + place (D.chart i) v) - metric (n := n) X) (D.chart i) x =
      ρ i ((D.chart i).val.symm x) • h (D.chart i) x := by
  have hh : localMap (X + place (D.chart i) v) (D.chart i) =ᶠ[𝓝 x]
      localMap X (D.chart i) + v :=
    (EventuallyEq.refl _ (localMap X (D.chart i))).add (place_germ hx v)
  have he' := congrFun he x
  rw [Pi.add_apply,(cut_in ρ i h hx).eq_of_nhds] at he'
  change phi (localMap (X + place (D.chart i) v) (D.chart i)) x -
    phi (localMap X (D.chart i)) x = _
  have E : phi (localMap (X + place (D.chart i) v) (D.chart i)) x =
      phi (localMap X (D.chart i) + v) x := by simp only [phi,pair,hh.fderiv_eq]
  rw [E,he',add_sub_cancel_left]
  rfl

structure Prepared (D : Cover n M) (S : Machine n q k) (X : M → R q) : Prop where
  smooth : SmoothMap n X
  fits : ∀ i, ∀ x ∈ outer D i, jet k (localMap X (D.chart i)) x ∈ S.domain

structure Change (D : Cover n M) (ρ : Partition n M) (Y : M → R q)
    (g : Tensors n M) (i m : ℕ) (r : Pos) (U : M → R q) : Prop where
  smooth : SmoothMap n U
  off : ∀ p ∉ D.L i, U p = 0
  small : ∀ p ∈ D.L i, Control m (localMap U (D.chart i)) ((D.chart i).val p) r.val
  delta : ∀ c : Chart n M, ∀ x ∈ c.val.target, c.val.symm x ∈ D.L i →
    (metric (n := n) (Y+U) - metric (n := n) Y) c x = ρ i (c.val.symm x) • g c x

variable [T2Space M] [IsManifold 𝓘(ℝ,R n) ∞ M]

theorem one_patch (hρ : Inside ρ D) (P : Prepared D S X) (hm : k+1 ≤ m)
    (i : ℕ) (r : Pos) :
    ∃ ε : Pos, ∀ {Y : M → R q} {g : Tensors n M}, SmoothMap n Y → SmoothTensor g →
      (∀ p ∈ D.L i, Control (loss m) (localMap (Y-X) (D.chart i)) ((D.chart i).val p) ε.val) →
      (∀ p ∈ D.L i, Control (loss m) (g (D.chart i)) ((D.chart i).val p) ε.val) →
      ∃ U, Change D ρ Y g i m r U := by
  obtain ⟨b,hb,H⟩ := localized S hm (D.compact_image i) (outer_compact D i)
    (inner_nested D i) (fun _ hx => reg_map P.smooth (outer_in D i hx)) (P.fits i) r.property
  obtain ⟨a,ha⟩ := cut_small hρ i (loss m) hb
  refine ⟨⟨min b a.val,lt_min hb a.property⟩,?_⟩
  intro Y g hY hg h₁ h₂
  have he := cut_smooth hρ i hg
  have hb' := ha hg (fun p hp => (h₂ p hp).mono le_rfl (min_le_right _ _))
  have hu : ∀ x ∈ outer D i,
      Control (loss m) (localMap Y (D.chart i) - localMap X (D.chart i)) x b := by
    rintro _ ⟨p,hp,rfl⟩
    exact (h₁ p hp).mono le_rfl (min_le_left _ _)
  obtain ⟨v,hv,ho,hs,eq⟩ := H (fun x hx => reg_map hY (outer_in D i hx)) hu he
    (cut_symm ρ i hg _) (cut_off hρ i g) hb'
  have hU : SmoothMap n (place (D.chart i) v) :=
    extend_local (D.chart i) (D.large i).isClosed (D.inside i) (fun _ => place_off ho)
      (fun x => hv.contDiffAt.congr_of_eventuallyEq (place_germ x.property v))
  refine ⟨_,hU,fun _ => place_off ho,fun p hp => (hs _).congr
    (place_germ ((D.chart i).val.map_source (D.inside i hp)) v).symm,?_⟩
  intro c x hx hp
  have hu : x ∈ overlap c (D.chart i) := ⟨hx,D.inside i hp⟩
  apply tensor_scale ((metric_tensor (hY.add hU)).sub (metric_tensor hY)) hg hu
  rw [metric_place D ρ i Y g eq (switched hu).1]
  simp only [changeCoord,Function.comp_apply,(D.chart i).val.left_inv (D.inside i hp)]

end Gromov.Patching
end
