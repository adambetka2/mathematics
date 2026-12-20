module
public import wave3.partial_freeness.statement

@[expose] public section
noncomputable section
namespace Wave3.Partial
open Filter Topology
variable {E V W I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {f : E → V} {F : V → W} {x : E} {y : V}

theorem restrict_normal (h : Free F y) {v : I → V} (hv : LinearIndependent ℝ v) :
    LinearIndependent ℝ (normal F y ∘ Hess F y v) := by
  let s := hv.linearIndepOn_id
  let b := Module.Basis.extend s
  let e : I → s.extend (Set.subset_univ _) :=
    fun i => ⟨v i,s.subset_extend _ (Set.mem_range_self i)⟩
  have he : Function.Injective e := fun _ _ heq => hv.injective (congrArg Subtype.val heq)
  have eq : Hess F y v = Hess F y b ∘ Sym2.map e := by
    funext p
    induction p using Sym2.inductionOn with
    | _ i j => simp [Hess,b,Module.Basis.extend_apply_self,e]
  rw [eq]
  exact (h.2 _ b).comp _ (Sym2.map.injective he)

theorem kill (F : V → W) (y v : V) : normal F y (fderiv ℝ F y v) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr ⟨v,rfl⟩

theorem chain (hf : ContDiffAt ℝ 2 f x) (hF : ContDiffAt ℝ 2 F (f x))
    (X Y : E → E) (hY : DifferentiableAt ℝ Y x) :
    normal F (f x) (D (D (F ∘ f) Y) X x) =
    normal F (f x) (fderiv ℝ (fderiv ℝ F) (f x) (D f X x) (D f Y x)) := by
  have df := hf.differentiableAt (by decide)
  have df' := (hf.fderiv_right (m := 1) (by decide)).differentiableAt_one
  have dF' := (hF.fderiv_right (m := 1) (by decide)).differentiableAt_one
  have eq : D (F ∘ f) Y =ᶠ[𝓝 x] fun z => fderiv ℝ F (f z) (D f Y z) := by
    filter_upwards [hf.eventually (by simp),df.continuousAt.eventually (hF.eventually (by simp))]
      with z hz hZ
    unfold D
    rw [fderiv_comp z (hZ.differentiableAt (by decide)) (hz.differentiableAt (by decide))]
    rfl
  have dY : DifferentiableAt ℝ (D f Y) x := df'.clm_apply hY
  have deriv := ((dF'.hasFDerivAt.comp x df.hasFDerivAt).clm_apply dY.hasFDerivAt)
  simp only [Function.comp_apply] at deriv
  rw [D,eq.fderiv_eq,deriv.fderiv]
  change normal F (f x) (fderiv ℝ F (f x) (fderiv ℝ (D f Y) x (X x)) +
    fderiv ℝ (fderiv ℝ F) (f x) (D f X x) (D f Y x)) = _
  rw [map_add,kill,zero_add]

theorem deLeo (f : E → V) (F : V → W) (X : I → E → E) (x : E) :
    Composition f F X x := by
  intro hf hF hX hi h
  let L := (fderiv ℝ F (f x)).toLinearMap
  let v := fun i => D f (X i) x
  have first : (fun i => D (F ∘ f) (X i) x) = L ∘ v := by
    funext i
    unfold D
    rw [fderiv_comp x (hF.differentiableAt (by decide)) (hf.differentiableAt (by decide))]
    rfl
  have projected : normal F (f x) ∘ second (F ∘ f) X x =
      normal F (f x) ∘ Hess F (f x) v := by
    funext p
    induction p using Sym2.inductionOn with
    | _ i j =>
      simp only [Function.comp_apply,second,Hess,Sym2.lift_mk,map_add,
        chain hf hF _ _ (hX j),chain hf hF _ _ (hX i)]
      rfl
  have hi₂ : LinearIndependent ℝ (normal F (f x) ∘ second (F ∘ f) X x) :=
    projected.symm ▸ restrict_normal h hi
  unfold HFree
  rw [first]
  refine linearIndependent_sum.mpr ⟨hi.map' L (LinearMap.ker_eq_bot.mpr h.1),
    LinearIndependent.of_comp _ hi₂, ?_⟩
  apply (Submodule.range_ker_disjoint hi₂).symm.mono_left
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact kill F (f x) (v i)

theorem free_of_rows (hF : ContDiffAt ℝ 2 F y)
    (rows : ∀ (J : Type) (b : Module.Basis J ℝ V), HFree F (fun i _ => b i) y) :
    Free F y := by
  let L := (fderiv ℝ F y).toLinearMap
  have data (J : Type) (b : Module.Basis J ℝ V) :
      LinearIndependent ℝ (L ∘ b) ∧ LinearIndependent ℝ (Hess F y b) ∧
      Disjoint (Submodule.span ℝ (Set.range (L ∘ b))) (Submodule.span ℝ (Set.range (Hess F y b))) := by
    have d := (hF.fderiv_right (m := 1) (by decide)).differentiableAt_one
    have e (i j : J) : D (D F (fun _ => b j)) (fun _ => b i) y =
        fderiv ℝ (fderiv ℝ F) y (b i) (b j) := by
      unfold D
      rw [(d.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) (b j) y)).fderiv]
      simp
    have eq : second F (fun i _ => b i) y = Hess F y b := by
      funext p
      induction p using Sym2.inductionOn with
      | _ i j => simp only [second,Hess,Sym2.lift_mk,e]
    have r := rows J b
    unfold HFree at r
    rw [eq] at r
    exact linearIndependent_sum.mp r
  constructor
  · let b := Module.Free.chooseBasis ℝ V
    have hk := Submodule.range_ker_disjoint (f := L) (v := ⇑b) (data _ b).1
    rw [b.span_eq,disjoint_iff_inf_le,top_inf_eq] at hk
    exact LinearMap.ker_eq_bot.mp (le_bot_iff.mp hk)
  · intro J b
    have hd := (data J b).2.2.symm
    rw [Set.range_comp, ← LinearMap.map_span,b.span_eq,Submodule.map_top] at hd
    apply (data J b).2.1.map
    rw [normal,Submodule.ker_mkQ]
    exact hd

theorem composition_rows {E V W I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : E → V} {F : V → W} {x : E} (X : I → E → E)
    (hf : ContDiffAt ℝ 2 f x) (hF : ContDiffAt ℝ 2 F (f x))
    (hX : ∀ i, DifferentiableAt ℝ (X i) x)
    (hi : LinearIndependent ℝ (fun i => fderiv ℝ f x (X i x)))
    (rows : ∀ (J : Type) (b : Module.Basis J ℝ V), HFree F (fun i _ => b i) (f x)) :
    LinearIndependent ℝ (Sum.elim (fun i => D (F ∘ f) (X i) x) (second (F ∘ f) X x)) :=
  deLeo f F X x hf hF hX hi (free_of_rows hF rows)
end Wave3.Partial
