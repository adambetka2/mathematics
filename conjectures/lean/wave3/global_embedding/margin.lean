module
public import wave3.global_embedding.statement
public import wave3.ambient_diffeomorphisms.window
@[expose] public section
noncomputable section
namespace Wave3.GlobalEmbedding
open Gromov.Targets Set Filter Topology Wave3.Ambient
open scoped ContDiff Manifold NNReal
variable {n q : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
variable {X Y : M → R q}

/-- A finite collection of compact chart pieces. -/
structure Test (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (R n) M] where
  I : Type
  fin : Fintype I
  c : I → Chart n M
  K : I → Set M
  compact : ∀ i, IsCompact (K i)
  inside : ∀ i, K i ⊆ (c i).val.source

attribute [instance] Test.fin

def Bound {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : Test n M) (d : ℕ) (ε : ℝ) (f g : Chart n M → R n → F) : Prop :=
  ∀ i, ∀ x ∈ T.K i, ‖jet d (f (T.c i)) ((T.c i).val x) -
    jet d (g (T.c i)) ((T.c i).val x)‖ < ε

def Margin (X Y : M → R q) (b : ℝ) : Prop :=
  ∀ x y, ‖(Y x - X x) - (Y y - X y)‖ ≤ b * ‖X x - X y‖

omit [TopologicalSpace M] in
lemma Margin.lower {b : ℝ} (h : Margin X Y b) (x y : M) :
    (1 - b) * ‖X x - X y‖ ≤ ‖Y x - Y y‖ := by
  have t := norm_sub_le (Y x - Y y) ((Y x - X x) - (Y y - X y))
  rw [show (Y x - Y y) - ((Y x - X x) - (Y y - X y)) = X x - X y by abel] at t
  linarith [h x y]

omit [TopologicalSpace M] in
lemma Margin.injective {b : ℝ} (h : Margin X Y b) (hb : b < 1)
    (hx : Function.Injective X) : Function.Injective Y := by
  intro x y he
  by_contra hn
  have hc := h.lower x y
  rw [he,sub_self,norm_zero] at hc
  exact (mul_pos (sub_pos.mpr hb) (norm_pos_iff.mpr (sub_ne_zero.mpr (hx.ne hn)))).not_ge hc

lemma radius {ι : Type} [Fintype ι] (ε : ι → ℝ) (h : ∀ i, 0 < ε i) :
    ∃ r : ℝ, 0 < r ∧ ∀ i, r < ε i := by
  have he : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ i, r < ε i :=
    eventually_all.mpr fun i => (gt_mem_nhds (h i)).filter_mono nhdsWithin_le_nhds
  exact ((show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from self_mem_nhdsWithin).and he).exists

variable [CompactSpace M]

/-- Compactness makes a locally finite Whitney test finite with a single tolerance. -/
lemma finite_test (w : Window n M) :
    ∃ (T : Test n M) (r : ℝ), 0 < r ∧ ∀ f g : Tensors n M,
      Bound T w.order r f g → Close w f g := by
  have h := w.localFinite.finite_nonempty_inter_compact (isCompact_univ (X := M))
  let I := {i : ℕ // (w.K i ∩ univ).Nonempty}
  let : Fintype I := h.fintype
  obtain ⟨r,hr,he⟩ := radius (fun i : I => w.eps i.val) (fun i => w.pos i.val)
  refine ⟨⟨I,inferInstance,fun i => w.chart i.val,fun i => w.K i.val,
    fun i => w.compact i.val,fun i => w.inside i.val⟩,r,hr,fun f g hfg i x hx => ?_⟩
  let j : I := ⟨i,x,hx,mem_univ _⟩
  exact (hfg j x hx).trans (he j)

omit [CompactSpace M] in
lemma realize_test [Nonempty M] (T : Test n M) {r : ℝ} (hr : 0 < r) :
    ∃ w : Window n M, ∀ X Y : M → R q,
      Close w (localMap X) (localMap Y) → Bound T 1 r (localMap X) (localMap Y) :=
  windows T.c T.K (fun _ => r) T.compact T.inside (fun _ => hr)

lemma margin
    (hx : Immersion n X) (he : Topology.IsEmbedding X) {b a : ℝ} (hb : 0 < b) (ha : 0 < a) :
    ∃ (T : Test n M) (r : ℝ), 0 < r ∧ r ≤ a ∧ (∀ x, ∃ i, x ∈ T.K i) ∧
      ∀ Y : M → R q, SmoothMap n Y → Bound T 1 r (localMap X) (localMap Y) →
        Margin X Y b ∧ ∀ x, ‖Y x - X x‖ ≤ a := by
  classical
  choose P hP using patches hx he
  have hc := isCompact_range he.continuous
  obtain ⟨s,hs⟩ := hc.elim_finite_subcover (fun x => (P x).V) (fun x => (P x).opened)
    (by rintro _ ⟨x,rfl⟩; exact mem_iUnion.mpr ⟨x,hP x⟩)
  have cover : range X ⊆ ⋃ i : ↥s, (P i.val).V := by
    intro y hy
    obtain ⟨x,hx',h⟩ := mem_iUnion₂.mp (hs hy)
    exact mem_iUnion.mpr ⟨⟨x,hx'⟩,h⟩
  obtain ⟨φ,hφ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ,R q) hc.isClosed
    (fun i : ↥s => (P i.val).V) (fun i => (P i.val).opened) cover
  have ht (x) : ∑ i, φ i (X x) = 1 := by
    simpa only [finsum_eq_sum_of_fintype] using φ.sum_eq_one (mem_range_self x)
  let δ : ℝ := b / ((Fintype.card ↥s : ℝ)+1)
  have hd : 0 < δ := by unfold δ; positivity
  choose K ε hk hi hp h using fun i : ↥s =>
    estimate (P i.val) (φ i).contMDiff.contDiff (hφ i) hx.1 hd
  obtain ⟨r,hr,hr'⟩ := radius ε hp
  let T : Test n M := {
    I := ↥s
    fin := inferInstance
    c := fun i => (P i.val).c
    K := fun i => K i ∪ X ⁻¹' tsupport (φ i)
    compact := fun i => (hk i).union ((isClosed_tsupport _).preimage he.continuous).isCompact
    inside := by
      intro i x h
      rcases h with h | h
      · exact hi i h
      · have hv := hφ i h
        rw [← (P i.val).retract x hv]
        exact (P i.val).c.val.map_target ((P i.val).inside hv) }
  have cov (x : M) : ∃ i, x ∈ T.K i := by
    obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((ht x).trans_ne one_ne_zero)
    exact ⟨i,Or.inr (subset_closure (Function.mem_support.mpr hi))⟩
  refine ⟨T,min r a,lt_min hr ha,min_le_right _ _,cov,fun Y hy hxy => ⟨?_,?_⟩⟩
  · let g := fun i : ↥s => part (P i.val) (φ i) Y
    let u := fun y => ∑ i, g i y
    have H (i : ↥s) := h i Y hy (fun x hx' =>
      (hxy i x (Or.inl hx')).trans ((min_le_left r a).trans_lt (hr' i)))
    have hu : ContDiff ℝ ∞ u := ContDiff.sum fun i _ => (H i).1
    have hd' (y) : ‖fderiv ℝ u y‖ ≤ b := by
      unfold u
      rw [fderiv_fun_sum (fun i _ => (H i).1.differentiable (by simp) y)]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i _ => (H i).2.2 y)).trans ?_)
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      have e : ((Fintype.card ↥s : ℝ)+1) * δ = b := mul_div_cancel₀ _ (by positivity)
      linarith
    have hu' (x) : u (X x) = Y x - X x := by
      have eg (i : ↥s) : g i (X x) = φ i (X x) • (Y x - X x) := by
        by_cases hz : φ i (X x) = 0
        · simp [g,part,hz]
        have hv := hφ i (subset_closure (Function.mem_support.mpr hz))
        simp [g,part,localMap,(P i.val).retract x hv]
      simp only [u,eg,← Finset.sum_smul,ht,one_smul]
    intro x y
    rw [← hu',← hu']
    exact (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hu.differentiable (by simp) z) (fun z _ => hd' z)
      (mem_univ _) (mem_univ _)
  · intro x
    obtain ⟨i,hi⟩ := cov x
    have hs' := T.inside i hi
    have hm := (T.c i).val.open_target.mem_nhds ((T.c i).val.map_source hs')
    have hh := (first_jet ((hx.1 _).contDiffAt hm) ((hy _).contDiffAt hm)
      (hxy i x hi)).1.trans (min_le_right r a)
    simpa only [Pi.sub_apply,localMap,Function.comp_apply,(T.c i).val.left_inv hs'] using hh
end Wave3.GlobalEmbedding
