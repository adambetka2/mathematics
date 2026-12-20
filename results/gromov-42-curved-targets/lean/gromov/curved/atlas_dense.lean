module

public import gromov.curved.atlas_install

@[expose] public section

/-! A graphwise Whitney transversality theorem with distinct open relations in different target charts. -/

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

lemma limit_smooth {X : ℕ → M → N} (he : ∀ p : M, ∀ᶠ i in atTop, X i =ᶠ[𝓝 p] g)
    (hx : ∀ i, Smooth n q (X i)) : Smooth n q g := by
  constructor
  · apply continuous_iff_continuousAt.mpr
    intro p
    obtain ⟨i,hi⟩ := (he p).exists
    exact (hx i).1.continuousAt.congr_of_eventuallyEq hi.symm
  · intro c d y hy
    obtain ⟨i,hi⟩ := (he (c.val.symm y)).exists
    have hm : y ∈ domain (X i) c d :=
      ⟨hy.1,show X i (c.val.symm y) ∈ d.val.source by rw [hi.eq_of_nhds]; exact hy.2⟩
    have hh := ((hx i).2 c d).contDiffAt ((dom_open (hx i) c d).mem_nhds hm)
    apply ContDiffAt.contDiffWithinAt
    apply hh.congr_of_eventuallyEq
    filter_upwards [hi.comp_tendsto (c.val.symm.continuousAt hy.1)] with z hz
    exact congrArg d.val hz.symm

variable [Nonempty M] [T2Space M] [SecondCountableTopology M] [IsManifold 𝓘(ℝ,R n) ∞ M]
    [T2Space N] [IsManifold 𝓘(ℝ,R q) ∞ N]

theorem strong_dense (C : Cover n M) (D : Cover q N) (ho : ∀ j, IsOpen (O j))
    (hr : ∀ j, DenseOnPatches (O j)) (hf : Smooth n q f) (w : Curved.Window n q f) :
    ∃ g ∈ classOf C D O, Curved.Close w g := by
  obtain ⟨A,_⟩ := plan C D ho hf
  let S := fun i => {g // Stage A O w i g}
  let first : S 0 := ⟨f,hf,A.fits,fun i _ hx => ⟨w.target i hx,by simpa using w.pos i⟩,
    fun _ hj => (Nat.not_lt_zero _ hj).elim⟩
  have step (i : ℕ) (s : S i) : ∃ t : S (i+1), EqOn t.val s.val (A.L i)ᶜ := by
    obtain ⟨z,hz,he⟩ := improve hf ho hr i s.property
    exact ⟨⟨z,hz⟩,he⟩
  choose next he using step
  let a : (i : ℕ) → S i := Nat.rec (motive := S) first next
  let X := fun i => (a i).val
  have hs : ∀ i, Stage A O w i (X i) := fun i => (a i).property
  obtain ⟨g,hg⟩ := stationary A.localFinite X (fun i => he i (a i))
  refine ⟨g,A.suffices_all (limit_smooth hg fun i => (hs i).1) ?_ ?_,?_⟩
  · intro i y hy
    obtain ⟨r,h⟩ := (hg y).exists
    rw [← h.eq_of_nhds]
    exact (hs r).2.1 i hy
  · intro i y hy
    obtain ⟨r,hr,h⟩ := ((eventually_gt_atTop i).and (hg y)).exists
    rw [← at_germ (k := k) (A.source i (A.small i hy)) h]
    exact (hs r).2.2.2 i hr y hy
  · intro i y hy
    obtain ⟨r,h⟩ := (hg y).exists
    change g y ∈ (w.dst i).val.source ∧
      ‖atPoint w.order f (w.src i) (w.dst i) y - atPoint w.order g (w.src i) (w.dst i) y‖ < w.eps i
    rw [← at_germ (w.source i hy) h,← h.eq_of_nhds]
    exact (hs r).2.2.1 i y hy

theorem generic (C : Cover n M) (D : Cover q N) (ho : ∀ j, IsOpen (O j))
    (hr : ∀ j, DenseOnPatches (O j)) : Generic n q (classOf C D O) :=
  ⟨fun _ h => h.1,fun _ => strong_open ho,fun _ => strong_dense C D ho hr⟩

end Gromov.Curved.Atlas
end
