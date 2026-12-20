module

public import gromov.stationary

@[expose] public section

/-! Density in strong Whitney windows on arbitrary second-countable
manifolds. Preserve each earlier compact condition and the whole given
window, then take the locally stationary limit. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Universal Gromov.Jets.RealChart

namespace Gromov.Targets.Cover

variable {n q k : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    {ι : Type} [Fintype ι] {X Z : M → R q} {Y : ι → M → R q}
    {b : RingX n q} (C : Cover n M)

lemma preserve (hX : SmoothMap n X) (hY : ∀ i, SmoothMap n (Y i)) (j : ℕ)
    (hj : C.goodAt b k X j) :
    ∀ᶠ u in 𝓝 (0 : Params ι), C.goodAt b k (adjust X Y u) j := by
  obtain ⟨ε,hε,he⟩ := fits_tolerance (C.compact_image j) (C.patch_image hX j) hj
  have hi : (C.chart j).val '' C.K j ⊆ (C.chart j).val.target := by
    rintro _ ⟨p,hp,rfl⟩
    exact (C.chart j).val.map_source (C.small_inside j hp)
  have hc := compact_control hX hX hY (C.chart j) k (ε := ε)
    (C.compact_image j) hi (fun _ _ => by simpa using hε)
  exact hc.mono fun _ hu => he _ hu

def Stage (b : RingX n q) (k : ℕ) (Z : M → R q) (w : Window n M) (i : ℕ)
    (X : M → R q) : Prop :=
  SmoothMap n X ∧ Close w (localMap Z) (localMap X) ∧ ∀ j < i, C.goodAt b k X j

variable [T2Space M] [SecondCountableTopology M] [IsManifold 𝓘(ℝ, R n) ∞ M]

theorem improve (hn : 0 < n) (hq : slots n < q) (hb : Covered (limit n) b)
    (hk : Expr.weight b ≤ k) (hZ : SmoothMap n Z) {w : Window n M} {i : ℕ}
    (hX : C.Stage b k Z w i X) :
    ∃ V, C.Stage b k Z w (i+1) V ∧ EqOn V X (C.L i)ᶜ := by
  obtain ⟨Y,hY,hs,hd⟩ := C.perturb i hn hq hb hk
  have hw := window_control hZ hX.1 hY w hX.2.1 (C.large i) (C.large i).isClosed hs
  have hprev : ∀ᶠ u in 𝓝 (0 : Params (Parameters n q)),
      ∀ j ∈ Finset.range i, C.goodAt b k (adjust X Y u) j :=
    (Finset.eventually_all _).mpr fun j hj =>
      C.preserve hX.1 hY j (hX.2.2 _ (Finset.mem_range.mp hj))
  obtain ⟨u,hu,hu',hu''⟩ := (hd X hX.1).inter_nhds_nonempty (hw.and hprev)
  refine ⟨adjust X Y u,⟨adjust_smooth hX.1 hY u,hu',?_⟩,adjust_out hs u⟩
  intro j hj
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
  · exact hu'' j (Finset.mem_range.mpr hlt)
  · exact hu

theorem strong_dense (hn : 0 < n) (hq : slots n < q) (hb : Covered (limit n) b)
    (hk : Expr.weight b ≤ k) (Z : M → R q) (hZ : SmoothMap n Z) (w : Window n M) :
    ∃ Y ∈ C.admissible b k, Close w (localMap Z) (localMap Y) := by
  let S := fun i => {X // C.Stage b k Z w i X}
  let first : S 0 := ⟨Z,hZ,fun j _ _ => by simpa using w.pos j,fun _ hj => (Nat.not_lt_zero _ hj).elim⟩
  have step (i : ℕ) (s : S i) : ∃ t : S (i+1), EqOn t.val s.val (C.L i)ᶜ := by
    obtain ⟨V,hV,e⟩ := C.improve hn hq hb hk hZ s.property
    exact ⟨⟨V,hV⟩,e⟩
  choose next he using step
  let a : (i : ℕ) → S i := Nat.rec (motive := S) first next
  let X := fun i => (a i).val
  have hs : ∀ i, C.Stage b k Z w i (X i) := fun i => (a i).property
  obtain ⟨V,hV⟩ := stationary C.localFinite X (fun i => he i (a i))
  exact ⟨V,⟨smooth_stationary hV (fun i => (hs i).1),
    C.good_stationary hV (fun i => (hs i).2.2)⟩,
    close_stationary hV w (fun i => (hs i).2.1)⟩

theorem goodSet (hn : 0 < n) (hq : slots n < q) (hb : Covered (limit n) b)
    {A : Plan.System n q} (hA : Plan.Inverts A b) :
    GoodSet n (C.admissible b (Expr.budget A b)) :=
  ⟨fun _ h => C.immersive hA h,C.strong_open _ _,
    C.strong_dense hn hq hb (le_max_left _ _)⟩

end Gromov.Targets.Cover
end
