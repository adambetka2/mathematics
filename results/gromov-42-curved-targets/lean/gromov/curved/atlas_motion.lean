module

public import gromov.curved.atlas_open

@[expose] public section

/-! Compactly supported perturbations remain inside simultaneous Whitney windows on both manifolds. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Atlas

variable {n q : ℕ}

variable {k b : ℕ} {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (R n) M] [ChartedSpace (R q) N]
    {C : Cover n M} {D : Cover q N} {f g : M → N}
    {c : Chart n M} {d : Chart q N} {x : M}
    {O : ℕ → Set (Tower n k (R q))}

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {F : P → M → N} {L : Set M}

lemma partial_smooth {u : P} {y : R n} {Y : P → R n → R q}
    (hy : ContDiffAt ℝ ∞ (Function.uncurry Y) (u,y)) (a : ℕ) :
    ContDiffAt ℝ ∞ (fun z : P × R n => iteratedFDeriv ℝ a (Y z.1) z.2) (u,y) := by
  induction a with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp,Function.comp_apply]
    exact (continuousMultilinearCurryFin0 ℝ (R n) (R q)).symm.contDiff.contDiffAt.comp
      (f := Function.uncurry Y) _ hy
  | succ a ih =>
    let B (z : P × R n) := iteratedFDeriv ℝ a (Y z.1)
    have hh : ContDiffAt ℝ ∞ (Function.uncurry B) ((u,y),y) :=
      ih.comp (f := fun z : (P × R n) × R n => (z.1.1,z.2)) ((u,y),y) (by fun_prop : ContDiffAt ℝ ∞ _ _)
    have hd := hh.fderiv (g := Prod.snd) (m := ∞) contDiffAt_snd (by simp)
    simp only [iteratedFDeriv_succ_eq_comp_left,Function.comp_apply]
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (a+1) => R n)
      (R q)).symm.contDiff.contDiffAt.comp (f := fun z => fderiv ℝ (B z) z.2) _ hd

structure Motion (n q : ℕ) {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (R n) M] [ChartedSpace (R q) N] (g : M → N) (F : P → M → N) (L : Set M) : Prop where
  start : F 0 = g
  fixed : ∀ u, EqOn (F u) g Lᶜ
  continuous : ∀ x, ContinuousAt (Function.uncurry F) (0,x)
  regular : ∀ (c : Chart n M) (d : Chart q N) (x), x ∈ domain g c d →
    ContDiffAt ℝ ∞ (fun z : P × R n => inCharts (F z.1) c d z.2) (0,x)

namespace Motion

variable (H : Motion (n := n) (q := q) g F L)
include H

lemma jet_cont (hc : x ∈ c.val.source) (hd : g x ∈ d.val.source) :
    ContinuousAt (fun z : P × M => atPoint k (F z.1) c d z.2) (0,x) := by
  have hh : ContDiffAt ℝ ∞ (fun z : P × R n => jet k (inCharts (F z.1) c d) z.2) (0,c.val x) :=
    contDiffAt_pi.mpr fun i => partial_smooth (Y := fun u => inCharts (F u) c d)
      (H.regular c d _ (at_dom hc hd)) i.val
  exact hh.continuousAt.comp (f := fun z : P × M => (z.1,c.val z.2)) (x := (0,x))
    (continuousAt_fst.prodMk ((c.val.continuousAt hc).comp (f := Prod.snd) continuousAt_snd))

lemma compact {K : Set M} (hK : IsCompact K) {V : Set N} (ho : IsOpen V) (hg : MapsTo g K V) :
    ∀ᶠ u in 𝓝 0, MapsTo (F u) K V := by
  have he : ∀ᶠ u in 𝓝 0, ∀ y ∈ K, F u y ∈ V := by
    refine hK.eventually_forall_of_forall_eventually fun y hy => ?_
    exact (H.continuous y).eventually (ho.eventually_mem (by
      change F 0 y ∈ V
      rw [H.start]; exact hg hy))
  exact he.mono fun _ h _ hy => h _ hy

lemma locally {K : ℕ → Set M} (hK : LocallyFinite K) (hL : IsCompact L)
    (Q : ℕ → (M → N) → M → Prop)
    (hg : ∀ i, ∀ y ∈ K i, Q i g y)
    (hQ : ∀ i, ∀ y ∈ K i, ∀ z, z =ᶠ[𝓝 y] g → Q i g y → Q i z y)
    (hp : ∀ i, ∀ᶠ u in 𝓝 0, ∀ y ∈ K i, Q i (F u) y) [T2Space M] :
    ∀ᶠ u in 𝓝 0, ∀ i, ∀ y ∈ K i, Q i (F u) y := by
  have he := (hK.finite_nonempty_inter_compact hL).eventually_all.mpr fun i _ => hp i
  filter_upwards [he] with u hu
  intro i y hy
  by_cases h : (K i ∩ L).Nonempty
  · exact hu i h _ hy
  have hn : y ∉ L := fun ht => h ⟨y,hy,ht⟩
  exact hQ i y hy _ ((H.fixed u).eventuallyEq_of_mem (hL.isClosed.isOpen_compl.mem_nhds hn))
    (hg i y hy)

variable (A : Plan C D f)

lemma safe [T2Space M] (hL : IsCompact L) (hg : A.safe g) :
    ∀ᶠ u in 𝓝 0, A.safe (F u) := by
  have hh := H.locally A.localFinite hL (fun i z y => z y ∈ A.V i)
    (fun i _ hy => hg i hy) (fun _ _ _ _ h hv => h.eq_of_nhds.symm ▸ hv)
    (fun i => (H.compact (A.large i) (A.opened i) (hg i)).mono fun _ hu _ hy => hu hy)
  exact hh.mono fun _ h i _ hy => h i _ hy

lemma ready (ho : ∀ j, IsOpen (O j)) (hg : A.safe g) {i : ℕ} (hr : A.ready O g i) :
    ∀ᶠ u in 𝓝 0, A.ready O (F u) i := by
  unfold Plan.ready
  refine (A.compact i).eventually_forall_of_forall_eventually fun y hy => ?_
  have hi := A.small i hy
  have hh := H.jet_cont (k := k) (A.source i hi) (A.maps hg i hi)
  exact hh.eventually ((ho _).eventually_mem (by
    simp only [H.start]; exact hr y hy))

lemma close [T2Space M] (hL : IsCompact L) (hf : Smooth n q f)
    (w : Curved.Window n q f) (hw : Curved.Close w g) :
    ∀ᶠ u in 𝓝 0, Curved.Close w (F u) := by
  apply H.locally w.localFinite hL (fun i z y => z y ∈ (w.dst i).val.source ∧
    ‖atPoint w.order f (w.src i) (w.dst i) y - atPoint w.order z (w.src i) (w.dst i) y‖ < w.eps i) hw
  · intro i y hy z he h
    rw [at_germ (w.source i hy) he,he.eq_of_nhds]
    exact h
  intro i
  refine (w.compact i).eventually_forall_of_forall_eventually fun y hy => ?_
  have h₁ := (H.continuous y).eventually ((w.dst i).val.open_source.eventually_mem (by
    change F 0 y ∈ _
    rw [H.start]; exact (hw i y hy).1))
  have h₂ := (at_cont (k := w.order) hf (w.source i hy) (w.target i hy)).comp
    (f := Prod.snd) (x := ((0:P),y)) continuousAt_snd
  refine h₁.and ((h₂.sub (H.jet_cont (w.source i hy) (hw i y hy).1)).norm.eventually
    (gt_mem_nhds ?_))
  simp only [Pi.sub_apply,Function.comp_apply,H.start]
  exact (hw i y hy).2

end Motion

end Gromov.Curved.Atlas
end
