module
public import wave3.multiplicity.patch
@[expose] public section
noncomputable section
namespace Wave3.Multiplicity
open scoped ContDiff Manifold
open Set Filter Topology Gromov Gromov.Targets Gromov.Lifting Gromov.Freedom
open Gromov.Nash Gromov.Patching
variable {n q k : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
  {C : Cover n M} {S : Machine n q k} {X : M → R q} {d : Chart n M}

theorem metric_eq (hx : SmoothMap n X) {x : R n} (h : x ∈ d.val.target)
    {f g : R n → R q} (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x)
    (he : iteratedFDeriv ℝ 1 f x = iteratedFDeriv ℝ 1 g x) :
    metric (X + place d f) d x = metric (X + place d g) d x := by
  have hh : fderiv ℝ f x = fderiv ℝ g x := by
    ext1 v
    simpa only [iteratedFDeriv_one_apply] using
      congrArg (fun L : (R n) [×1]→L[ℝ] R q => L (fun _ => v)) he
  have e (w : R n → R q) (hw : ContDiffAt ℝ ∞ w x) :
      fderiv ℝ (localMap (X + place d w) d) x =
        fderiv ℝ (localMap X d) x + fderiv ℝ w x := by
    have hc : localMap (X + place d w) d =ᶠ[𝓝 x] localMap X d + w :=
      (EventuallyEq.refl _ _).add (place_germ h w)
    rw [hc.fderiv_eq,fderiv_add (reg_map hx h |>.atPt.differentiableAt (by simp))
      (hw.differentiableAt (by simp))]
  funext i j
  simp only [metric,partialMap,e f hf,e g hg,hh]

theorem assemble [T2Space M] [IsManifold 𝓘(ℝ,R n) ∞ M] (hq : 0 < q)
    (hx : SmoothMap n X) {K D : Set M} (hK : IsCompact K) (hD : K ⊆ D)
    (hd : K ⊆ d.val.source) {a : M} (ha : a ∉ D)
    {U : ℕ → Set M} (hU : ∀ i, U i ⊆ K) (hdis : Pairwise (Function.onFun Disjoint U))
    (P : ∀ i, Patch d X a (U i)) :
    ∃ (Y : Box → M → R q) (L : Set M), IsCompact L ∧ L ⊆ D ∧ Maps n univ Y ∧
      Y 0 = X ∧ (∀ u, Rigidity.Realizes n X (Y u) univ) ∧ (∀ u, EqOn (Y u) X Lᶜ) ∧
      ∀ u v, Motion (Y u) (Y v) → u = v := by
  classical
  have hs (i) := (P i).sub.trans ((hU i).trans hd)
  have hc (i) := (P i).cp.image_of_continuousOn (d.val.continuousOn.mono (hs i))
  choose δ b hδ hb hbound using fun i =>
    shrink (P i).f (P i).family (P i).start (hc i) (P i).off i
  let f := fun (i : ℕ) (t : Time) => (P i).f (δ i * t)
  have hf (i t x) : Family (f i) t x :=
    ((P i).family _ x).reparam (u := fun t => δ i * t) (b := t)
      (continuous_const.mul continuous_id).continuousAt rfl
  have hb' (j) : Summable (fun i => b i j) :=
    weights.congr_atTop ((eventually_ge_atTop j).mono fun i hi => (hb i j hi).symm)
  obtain ⟨hfam,hder⟩ := series f hf (fun j i => b i j) hb' (fun j i => hbound i j)
  have off (u : Box) : Off (d.val '' K) (total f u) := by
    intro x h
    have e (i : ℕ) : f i (u i) x = 0 :=
      (P i).off _ (fun hmem => h (image_mono ((P i).sub.trans (hU i)) hmem))
    simp [total,e]
  let Y := fun u => X + place d (total f u)
  have hX : Maps n univ (fun _ : Box => X) := fun _ _ h _ _ => Family.const (reg_map hx h)
  have hY : Maps n univ Y := hX.add (maps_place hK.isClosed hd hfam off)
  have ho (u) : EqOn (Y u) X Kᶜ := by
    intro y hy
    simp [Y,support_place hd (off u) hy]
  have excl (i j : ℕ) (hne : j ≠ i) {y : M} (hy : y ∈ U i) :
      d.val y ∉ d.val '' (P j).E := by
    rintro ⟨z,hz,he⟩
    have eq := d.val.injOn (hs j hz) (hd (hU i hy)) he
    exact Set.disjoint_left.mp (hdis hne) ((P j).sub hz) (eq.symm ▸ hy)
  refine ⟨Y,K,hK,hD,hY,?_,?_,ho,?_⟩
  · have hh : total f 0 = 0 := by
      funext x
      simp [total,f,Patch.start]
    funext y
    simp [Y,hh,place]
  · intro u c x h _
    refine ⟨(hY c x h trivial u).atPt,?_⟩
    by_cases hmem : c.val.symm x ∈ K
    · have hcd : x ∈ overlap c d := ⟨h,hd hmem⟩
      apply eq_chart hX hY hcd trivial u
      let z := changeCoord c d x
      have hz : z ∈ d.val.target := (switched hcd).1
      have hi : ∃ i : ℕ, ∀ j, j ≠ i → z ∉ d.val '' (P j).E := by
        by_cases h' : ∃ i, c.val.symm x ∈ U i
        · obtain ⟨i,hi⟩ := h'
          exact ⟨i,fun j hj => excl i j hj hi⟩
        · refine ⟨0,fun j _ => ?_⟩
          rintro ⟨y,hy,he⟩
          have eq := d.val.injOn (hs j hy) (hd hmem) he
          exact h' ⟨j,eq ▸ (P j).sub hy⟩
      obtain ⟨i,hi⟩ := hi
      have ee : iteratedFDeriv ℝ 1 (total f u) z = iteratedFDeriv ℝ 1 (f i (u i)) z := by
        rw [hder]
        apply tsum_eq_single i
        intro j hj
        have he : f j (u j) =ᶠ[𝓝 z] 0 :=
          ((hc j).isClosed.isOpen_compl.eventually_mem (hi j hj)).mono fun _ hy =>
            (P j).off _ hy
        simpa using (he.iteratedFDeriv ℝ 1).eq_of_nhds
      exact (metric_eq hx hz (hfam u z).atPt (hf i _ z).atPt ee).trans ((P i).solves _ z hz)
    · apply metric_congr h
      exact (hK.isClosed.isOpen_compl.eventually_mem hmem).mono fun _ h' => ho u h'
  · intro u v hm
    funext i
    let p := (P i).p
    have hp : p ∈ U i := (P i).inside
    have eval (w : Box) : Y w p = X p + ((P i).ε.val * (δ i * w i).val) •
        radial (X p - X a) := by
      have he : total f w (d.val p) = f i (w i) (d.val p) :=
        tsum_eq_single i fun j hj => (P j).off _ (excl i j hj hp)
      simp [Y,place,hd (hU i hp),he,f,p,Patch.at_p]
    have eq (w : Box) : Y w a = X a := ho w (fun h => ha (hD h))
    have ch := hm.chord p a
    rw [eq,eq,eval,eval,add_sub_right_comm,add_sub_right_comm (X p)] at ch
    have hh := recover (u := δ i * v i) (v := δ i * u i) hq (P i).pos (X p - X a) ch
    exact Subtype.ext (mul_left_cancel₀ (unitInterval.coe_pos.mpr (hδ i)).ne'
      (congrArg Subtype.val hh.symm))
end Wave3.Multiplicity
