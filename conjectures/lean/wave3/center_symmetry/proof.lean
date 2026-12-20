module
public import wave3.center_symmetry.dlr
public import wave3.center_symmetry.wilson
public import wave3.center_symmetry.chain
public import wave3.center_symmetry.rate
@[expose] public section
noncomputable section
namespace Wave3.Center
open YMMassGap YMMassGap.Strings MeasureTheory Filter Topology

theorem chatterjee : Chatterjee := by
  intro N hn S hs
  obtain ⟨b,hb,hlim,small⟩ := uniform S hn hs
  obtain ⟨V,hV,bound⟩ := rate hb hlim hn
  refine ⟨V,hV,fun μ hm R T hR hT => ?_⟩
  apply bound R T hR hT
  · apply mean_le
    intro U
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_of_le_one_right (by norm_num) (SU2.abs_normTrace_le_one _)
  · simp only [rectangle]
    apply inner_bound (rest_cont R T) (line_cont 0 T)
    intro i
    have hc := (continuous_su2_coord i).comp (rest_cont R T)
    have he : ∀ s, 0 ≤ s → s+N ≤ 0+T → Exterior s N R (fun U => (rest R T U).val i) := by
      intro s _ h U V e
      exact congrArg (fun q : SU2 => q.val i) (rest_out (T := T) (by omega) U V e)
    simpa only [one_mul,Function.comp_apply] using chain hn hm (hb R) (small R) T 0 hc
      (fun U => coord_le (rest R T U) i) he i
open Set in
theorem slab_exists {N : ℕ} (S : Spec N) (δ : ConfigZ4) : ∃ μ, SlabGibbs S δ μ := by
  let T (n) := closure (batch S n) ∩ {p | p.1 = δ}
  have cl (n) : IsClosed (T n) :=
    isClosed_closure.inter (isClosed_eq continuous_fst continuous_const)
  have sub (n) : T (n+1) ⊆ T n := by
    refine inter_subset_inter_left _ ?_
    exact closure_mono fun p ⟨R,h,e⟩ => ⟨R,by omega,e⟩
  have ne (n) : (T n).Nonempty :=
    ⟨(δ,S.K n δ,0),subset_closure ⟨n,le_rfl,rfl⟩,rfl⟩
  obtain ⟨p,hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    T sub ne (cl 0).isCompact cl
  have eq : p.1 = δ := (mem_iInter.mp hp 0).2
  rw [← eq]
  exact ⟨_,batch_gibbs S (p := p) fun n => (mem_iInter.mp hp n).1⟩

theorem fundamental (β : ℝ) {N : ℕ} (hn : 1 ≤ N) (hs : Unbroken (wilson β N)) :
    Confinement (wilson β N) := chatterjee N hn _ hs

end Wave3.Center
