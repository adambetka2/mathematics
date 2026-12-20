module

public import gromov.curved.generic
public import gromov.micro

@[expose] public section

/-! From a finite polynomial certificate to Whitney density on every source manifold. The cutoff and exhaustion argument follows Spread and Density. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Poly
open Gromov.Universal Gromov.Jets

variable {n q k : ℕ}

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets Gromov.Compare

variable {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    [T2Space M] [SecondCountableTopology M] [IsManifold 𝓘(ℝ, R n) ∞ M]
    {b : RingX n q}

open Gromov.Jets.RealChart

variable {X Z : M → R q} {S : Finset (Index n q)} {G : Finset (RingX n q)}
    (C : Targets.Cover n M)

theorem perturb (i : ℕ)
    (hne : S.Nonempty) (hb : Cover S G b) (hk : Expr.weight b ≤ k) :
    ∃ Y : ↥S → M → R q, (∀ a, SmoothMap n (Y a)) ∧
      (∀ a, ∀ x ∉ C.L i, Y a x = 0) ∧ ∀ X, SmoothMap n X →
      Dense {u : Params (↥S) | C.goodAt b k (adjust X Y u) i} := by
  let c := C.chart i
  obtain ⟨f,hs,he,hz⟩ := C.cutoff i
  by_cases h : (C.K i).Nonempty
  · obtain ⟨p,hp⟩ := h
    obtain ⟨Z,hZ,hd⟩ := dense_patch hne hb hk c.val.open_target
      ⟨c.val p,c.val.map_source (C.small_inside i hp)⟩
    let Y : ↥S → M → R q := fun a x => f x • Z a (c.val x)
    have hzero (a : ↥S) (x : M) (hx : x ∉ C.L i) : Y a x = 0 := by
      simp [Y,hz x hx]
    refine ⟨Y,fun a => extend_local c (C.large i).isClosed (C.inside i) (hzero a) ?_,
      hzero,fun X hX => (hd _ (patch_of_map hX c)).mono ?_⟩
    · intro x
      apply ((hs c x).fun_smul (hZ a x)).congr_of_eventuallyEq
      filter_upwards [c.val.eventually_right_inverse x.property] with y hy
      simp [localMap,Y,hy]
    · intro u hu
      refine fits_congr (X := addFamily (localMap X c) Z u) ?_ ?_
      · rintro _ ⟨x,hx,rfl⟩
        have hxs := C.small_inside i hx
        filter_upwards [c.val.eventually_right_inverse (c.val.map_source hxs),
          (he x hx).filter_mono (c.val.tendsto_symm hxs)] with y hy hy'
        change f (c.val.symm y) = 1 at hy'
        simp [localMap,addFamily,adjust,Y,c,hy,hy']
      · rintro _ ⟨x,hx,rfl⟩
        exact hu _ (c.val.map_source (C.small_inside i hx))
  · refine ⟨fun _ _ => 0,fun _ _ => contDiffOn_const,fun _ _ _ => rfl,fun _ _ => ?_⟩
    apply dense_univ.mono
    rintro u _ y ⟨p,hp,_⟩
    exact (h ⟨p,hp⟩).elim

theorem improve (hne : S.Nonempty) (hb : Cover S G b)
    (hk : Expr.weight b ≤ k) (hZ : SmoothMap n Z) {w : Targets.Window n M} {i : ℕ}
    (hX : C.Stage b k Z w i X) :
    ∃ V, C.Stage b k Z w (i+1) V ∧ EqOn V X (C.L i)ᶜ := by
  obtain ⟨Y,hY,hs,hd⟩ := perturb C i hne hb hk
  have hw := window_control hZ hX.1 hY w hX.2.1 (C.large i) (C.large i).isClosed hs
  have hprev : ∀ᶠ u in 𝓝 (0 : Params (↥S)),
      ∀ j ∈ Finset.range i, C.goodAt b k (adjust X Y u) j :=
    (Finset.eventually_all _).mpr fun j hj =>
      C.preserve hX.1 hY j (hX.2.2 _ (Finset.mem_range.mp hj))
  obtain ⟨u,hu,hu',hu''⟩ := (hd X hX.1).inter_nhds_nonempty (hw.and hprev)
  refine ⟨adjust X Y u,⟨adjust_smooth hX.1 hY u,hu',?_⟩,adjust_out hs u⟩
  intro j hj
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
  · exact hu'' j (Finset.mem_range.mpr hlt)
  · exact hu

theorem strong_dense (hne : S.Nonempty) (hb : Cover S G b)
    (hk : Expr.weight b ≤ k) (Z : M → R q) (hZ : SmoothMap n Z) (w : Targets.Window n M) :
    ∃ Y ∈ C.admissible b k, Targets.Close w (localMap Z) (localMap Y) := by
  let S := fun i => {X // C.Stage b k Z w i X}
  let first : S 0 := ⟨Z,hZ,fun j _ _ => by simpa using w.pos j,fun _ hj => (Nat.not_lt_zero _ hj).elim⟩
  have step (i : ℕ) (s : S i) : ∃ t : S (i+1), EqOn t.val s.val (C.L i)ᶜ := by
    obtain ⟨V,hV,e⟩ := improve C hne hb hk hZ s.property
    exact ⟨⟨V,hV⟩,e⟩
  choose next he using step
  let a : (i : ℕ) → S i := Nat.rec (motive := S) first next
  let X := fun i => (a i).val
  have hs : ∀ i, C.Stage b k Z w i (X i) := fun i => (a i).property
  obtain ⟨V,hV⟩ := stationary C.localFinite X (fun i => he i (a i))
  exact ⟨V,⟨smooth_stationary hV (fun i => (hs i).1),
    C.good_stationary hV (fun i => (hs i).2.2)⟩,
    close_stationary hV w (fun i => (hs i).2.1)⟩

theorem manifold_generic (hne : S.Nonempty) (hb : Cover S G b)
    (hk : Expr.weight b ≤ k) : Generic n q (C.admissible b k) := by
  refine ⟨fun _ hf => smooth_std.mpr hf.1,?_,?_⟩
  · intro f hf
    obtain ⟨w,hw⟩ := C.strong_open b k f hf
    exact ⟨expand w f,fun z hz hc =>
      hw _ (smooth_std.mp hz) (fun i y hy => (hc i y hy).2)⟩
  · intro f hf w
    obtain ⟨z,hz,hc⟩ := strong_dense C hne hb hk _ (smooth_std.mp hf) (shrink w)
    refine ⟨z,hz,fun i y hy => ⟨?_,?_⟩⟩
    · rw [only (w.dst i)]
      exact mem_univ _
    · rw [in_std,in_std]
      exact hc i y hy


end Gromov.Curved.Poly
end
