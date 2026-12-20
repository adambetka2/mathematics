module

public import gromov.tolerances

@[expose] public section

/-! Locally finite corrections stabilize as germs. Thus a strict
inequality maintained at every finite stage stays strict in the limit. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff
open Filter Topology Set Gromov.Universal

namespace Gromov.Targets

theorem stationary {M F : Type} [TopologicalSpace M] {L : ℕ → Set M}
    (hl : LocallyFinite L) (X : ℕ → M → F)
    (hx : ∀ i, EqOn (X (i+1)) (X i) (L i)ᶜ) :
    ∃ Y : M → F, ∀ p : M, ∀ᶠ i in atTop, X i =ᶠ[𝓝 p] Y := by
  have stable (p : M) : ∃ U ∈ 𝓝 p, ∃ m : ℕ, ∀ i ≥ m, EqOn (X i) (X m) U := by
    obtain ⟨U,hu,h⟩ := hl p
    obtain ⟨m,hm⟩ := h.bddAbove
    refine ⟨U,hu,m+1,?_⟩
    intro i hi
    induction i,hi using Nat.le_induction with
    | base => intro y hy; rfl
    | succ i hi ih =>
      intro y hy
      have hn : y ∉ L i := fun e => (Nat.not_le_of_lt hi) (hm (show i ∈ {i | (L i ∩ U).Nonempty}
        from ⟨y,e,hy⟩))
      exact (hx i hn).trans (ih hy)
  choose U hu m hm using stable
  let Y : M → F := fun p => X (m p) p
  refine ⟨Y,fun p => ?_⟩
  filter_upwards [eventually_ge_atTop (m p)] with i hi
  filter_upwards [hu p] with y hy
  exact (hm p i hi hy).trans (((hm p _ (le_max_left (m p) (m y)) hy).symm).trans
    (hm y _ (le_max_right (m p) (m y)) (mem_of_mem_nhds (hu y))))

variable {n q k : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]

lemma jet_stationary {X : ℕ → M → R q} {Y : M → R q}
    (he : ∀ p, ∀ᶠ i in atTop, X i =ᶠ[𝓝 p] Y) (k : ℕ) {c : Chart n M} {p : M}
    (hp : p ∈ c.val.source) :
    ∀ᶠ i in atTop, jet k (localMap (X i) c) (c.val p) = jet k (localMap Y c) (c.val p) :=
  (he p).mono fun _ e => jet_germ hp e k

lemma smooth_stationary {X : ℕ → M → R q} {Y : M → R q}
    (he : ∀ p, ∀ᶠ i in atTop, X i =ᶠ[𝓝 p] Y) (hx : ∀ i, SmoothMap n (X i)) :
    SmoothMap n Y := by
  intro c
  apply (onPatch_iff c.val.open_target _).mp
  intro x
  obtain ⟨i,hi⟩ := (he (c.val.symm x.val)).exists
  exact (patch_of_map (hx i) c x).congr_of_eventuallyEq
    (local_congr (c := c) x.property hi.symm)

lemma close_stationary {X : ℕ → M → R q} {Y Z : M → R q}
    (he : ∀ p, ∀ᶠ i in atTop, X i =ᶠ[𝓝 p] Y) (w : Window n M)
    (hx : ∀ i, Close w (localMap Z) (localMap (X i))) :
    Close w (localMap Z) (localMap Y) := by
  intro j p hp
  obtain ⟨i,hi⟩ := (jet_stationary he w.order (w.inside j hp)).exists
  rw [← hi]
  exact hx i j p hp

lemma Cover.good_stationary (C : Cover n M) {X : ℕ → M → R q} {Y : M → R q}
    (he : ∀ p, ∀ᶠ i in atTop, X i =ᶠ[𝓝 p] Y) {b : RingX n q}
    (hx : ∀ i, ∀ j < i, C.goodAt b k (X i) j) : ∀ j, C.goodAt b k Y j := by
  rintro j _ ⟨p,hp,rfl⟩
  obtain ⟨i,hi,e⟩ := ((eventually_gt_atTop j).and
    (jet_stationary he k (C.small_inside j hp))).exists
  rw [← e]
  exact hx i j hi _ ⟨p,hp,rfl⟩

end Gromov.Targets
end
