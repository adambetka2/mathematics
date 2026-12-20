import gromov

/-!
Independent checks of the statements. Run `lake env lean statement_audit.lean`.
The audited library does not import this file.
-/
set_option autoImplicit false
noncomputable section
open scoped ContDiff Manifold
open Filter Topology Set Gromov Gromov.Targets

namespace StatementAudit

variable {n q : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
  {X Y : M → R q} {c : Chart n M} {x : R n}

section
variable [IsManifold 𝓘(ℝ, R n) ∞ M]

/-- The project quantifies over exactly the smooth maps of mathlib. -/
theorem smooth_iff : SmoothMap n X ↔ ContMDiff 𝓘(ℝ, R n) 𝓘(ℝ, R q) ∞ X := by
  constructor
  · intro h p
    let d : Chart n M := ⟨chartAt (R n) p,chart_mem_atlas _ _⟩
    have hp : p ∈ d.val.source := mem_chart_source _ _
    have hd : ContMDiffAt 𝓘(ℝ,R n) 𝓘(ℝ,R n) ∞ d.val p :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas d.property) hp
    have hf := contMDiffAt_iff_contDiffAt.mpr
      (show ContDiffAt ℝ ∞ (localMap X d) (d.val p) from
        patch_of_map h d ⟨_,d.val.map_source hp⟩)
    apply (hf.comp p hd).congr_of_eventuallyEq
    filter_upwards [d.val.open_source.mem_nhds hp] with u hu
    exact congrArg X (d.val.left_inv hu).symm
  · intro h d u hu
    exact (contMDiffAt_iff_contDiffAt.mp
      ((h (d.val.symm u)).comp u (inv_chart (c := d) hu))).contDiffWithinAt

/-- Injectivity also holds for the actual tangent-space map. -/
theorem tangent_injective (h : Immersion n X) (p : M) :
    Function.Injective (mfderiv 𝓘(ℝ,R n) 𝓘(ℝ,R q) X p) := by
  have hd := (smooth_iff.mp h.1 p).mdifferentiableAt (by simp)
  let d : Chart n M := ⟨chartAt (R n) p,chart_mem_atlas _ _⟩
  have hp : p ∈ d.val.source := mem_chart_source _ _
  rw [mfderiv, ite_eq_left hd, modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  have hj : Function.Injective (fderiv ℝ (writtenInExtChartAt 𝓘(ℝ,R n) 𝓘(ℝ,R q) p X)
      (extChartAt 𝓘(ℝ,R n) p p)) := by
    simpa [writtenInExtChartAt, localMap, d, extChartAt] using h.2 d _ (d.val.map_source hp)
  exact (tangentSpaceCastModel 𝓘(ℝ,R q) (X p)).symm.injective.comp
    (hj.comp (tangentSpaceCastModel 𝓘(ℝ,R n) p).injective)

/-- The converse uses the reference chart at a point and invertibility of chart changes. -/
theorem immersion_iff : Immersion n X ↔
    ContMDiff 𝓘(ℝ,R n) 𝓘(ℝ,R q) ∞ X ∧
    ∀ p : M, Function.Injective (mfderiv 𝓘(ℝ,R n) 𝓘(ℝ,R q) X p) := by
  refine ⟨fun h => ⟨smooth_iff.mp h.1,tangent_injective h⟩,?_⟩
  rintro ⟨hX,H⟩
  have hs := smooth_iff.mpr hX
  refine ⟨hs,?_⟩
  intro c x hx
  let p := c.val.symm x
  let d : Chart n M := ⟨chartAt (R n) p,chart_mem_atlas _ _⟩
  have hp : p ∈ d.val.source := mem_chart_source _ _
  have ho : x ∈ overlap c d := ⟨hx,hp⟩
  have hinj := H p
  rw [mfderiv,ite_eq_left ((hX p).mdifferentiableAt (by simp)),
    modelWithCornersSelf_coe,range_id,fderivWithin_univ] at hinj
  have hj : Function.Injective (fderiv ℝ (writtenInExtChartAt 𝓘(ℝ,R n) 𝓘(ℝ,R q) p X)
      (extChartAt 𝓘(ℝ,R n) p p)) := by
    intro v w he
    let T := tangentSpaceCastModel 𝓘(ℝ,R n) p
    have e : T.symm v = T.symm w := by
      apply hinj
      simp only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
        T,ContinuousLinearEquiv.apply_symm_apply,he]
    exact T.symm.injective e
  have hd : Function.Injective (fderiv ℝ (localMap X d) (d.val p)) := by
    simpa [writtenInExtChartAt, localMap, d, extChartAt] using hj
  rw [deriv_change ho hs]
  exact hd.comp (change_injective ho)
end

/-- Check the pullback on arbitrary tangent vectors, including mixed terms. -/
theorem pullback (X : M → R q) (c : Chart n M) (x v w : R n) :
    (∑ i, ∑ j, v i * w j * metric X c x i j) =
    ∑ r, fderiv ℝ (localMap X c) x v r * fderiv ℝ (localMap X c) x w r := by
  let D := fderiv ℝ (localMap X c) x
  have hv (z : R n) (r : Fin q) : D z r = ∑ i, z i * D (basisVector i) r := by
    conv_lhs => rw [← basis_sum z]
    simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  change (∑ i, ∑ j, v i * w j * ∑ r, D (basisVector i) r * D (basisVector j) r) =
    ∑ r, D v r * D w r
  simp only [Finset.mul_sum]
  conv_lhs =>
    arg 2
    ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm (f := fun i r => ∑ j, v i * w j *
    (D (basisVector i) r * D (basisVector j) r))]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [hv v,hv w,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

def Positive (g : Tensors n M) : Prop :=
  ∀ c, ∀ x ∈ c.val.target, ∀ v : R n, v ≠ 0 →
    0 < ∑ i, ∑ j, v i * v j * g c x i j

theorem positive (hX : Immersion n X) : Positive (metric (n := n) X) := by
  intro d u hu v hv
  rw [pullback]
  have h : fderiv ℝ (localMap X d) u v ≠ 0 :=
    (injective_iff_map_eq_zero _).mp (hX.2 d u hu) v |>.mt hv
  obtain ⟨r,hr⟩ := Function.ne_iff.mp h
  exact Finset.sum_pos' (fun i _ => mul_self_nonneg _)
    ⟨r,Finset.mem_univ _,mul_self_pos.mpr hr⟩

/-- Verify a genuine scalar derivative at t = 0 without assuming the variation formula. -/
theorem first_variation (hX : SmoothMap n X) (hY : SmoothMap n Y)
    (hx : x ∈ c.val.target) (i j : Fin n) :
    HasDerivAt (fun t : ℝ => metric (X + t • Y) c x i j) (linearized X Y c x i j) 0 := by
  let a := metric X c x i j
  let b := linearized X Y c x i j
  let e := metric Y c x i j
  have ht := hasDerivAt_id' (0 : ℝ)
  have he : HasDerivAt (fun t : ℝ => a + t*b + t*t*e) b 0 := by
    simpa using ((hasDerivAt_const (0:ℝ) a).fun_add (ht.mul_const b)).fun_add
      ((ht.fun_mul ht).mul_const e)
  apply he.congr_of_eventuallyEq
  filter_upwards with t
  have hS : SmoothMap n (t • Y) := fun d => (hY d).const_smul t
  have hD (k : Fin n) : partialMap (t • Y) c x k = t • partialMap Y c x k := by
    unfold partialMap
    rw [show localMap (t • Y) c = t • localMap Y c from rfl,
      fderiv_const_smul ((patch_of_map hY c ⟨_,hx⟩).differentiableAt (by simp))]
    rfl
  rw [metric_sum hX hS hx]
  simp only [a,b,e,metric,linearized,hD,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring


section Topology
variable {F A : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f g : Chart n M → R n → F}

theorem close_self (w : Window n M) (f : Chart n M → R n → F) : Close w f f := by
  intro i p _
  simpa only [sub_self,norm_zero] using w.pos i

/-- A single window can impose the requirements of two. -/
theorem refine_pair (u v : Window n M) :
    ∃ w : Window n M, ∀ f g : Chart n M → R n → F,
      Close w f g → Close u f g ∧ Close v f g := by
  let e := Equiv.natSumNatEquivNat.symm
  let C := Sum.elim u.chart v.chart
  let K := Sum.elim u.K v.K
  let δ := Sum.elim u.eps v.eps
  have hc : ∀ i, IsCompact (K i) := by rintro (i|i); exact u.compact i; exact v.compact i
  have hi : ∀ i, K i ⊆ (C i).val.source := by rintro (i|i); exact u.inside i; exact v.inside i
  have hp : ∀ i, 0 < δ i := by rintro (i|i); exact u.pos i; exact v.pos i
  let k := max u.order v.order
  let w : Window n M := ⟨k,C ∘ e,K ∘ e,fun i => hc _,fun i => hi _,
    (u.localFinite.sumElim v.localFinite).comp_injective e.injective,δ ∘ e,fun i => hp _⟩
  refine ⟨w,?_⟩
  intro f g h
  have h' (i : ℕ ⊕ ℕ) (p : M) (hpi : p ∈ K i) (a : ℕ) (ha : a ≤ k) :
      ‖jet a (f (C i)) ((C i).val p) - jet a (g (C i)) ((C i).val p)‖ < δ i := by
    have H := h (e.symm i) p
    simp only [w,Function.comp_apply,Equiv.apply_symm_apply] at H
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg
      (jet k (f (C i)) ((C i).val p) - jet k (g (C i)) ((C i).val p)))).mpr ?_ |>.trans_lt (H hpi)
    intro j
    exact norm_le_pi_norm (jet k (f (C i)) ((C i).val p) -
      jet k (g (C i)) ((C i).val p)) ⟨j.val, by omega⟩
  exact ⟨fun i p hp => h' (.inl i) p hp _ (le_max_left _ _),
    fun i p hp => h' (.inr i) p hp _ (le_max_right _ _)⟩

/-- Each compact test has a strictly positive margin, with no global lower bound required. -/
theorem recenter (w : Window n M) (h : Close w f g)
    (hf : ∀ d, ContDiffOn ℝ ∞ (f d) d.val.target)
    (hg : ∀ d, ContDiffOn ℝ ∞ (g d) d.val.target) :
    ∃ v : Window n M, ∀ u, Close v g u → Close w f u := by
  let D (i : ℕ) (p : M) := ‖jet w.order (f (w.chart i)) ((w.chart i).val p) -
    jet w.order (g (w.chart i)) ((w.chart i).val p)‖
  have margin (i : ℕ) : ∃ t : ℝ, 0 < t ∧ ∀ p ∈ w.K i, D i p + t ≤ w.eps i := by
    by_cases hK : (w.K i).Nonempty
    · have hd : ContinuousOn (D i) (w.K i) := by
        intro p hp
        have hcp := w.inside i hp
        have hu := (w.chart i).val.open_target.mem_nhds ((w.chart i).val.map_source hcp)
        exact (((jet_smooth ((hf _).contDiffAt hu) w.order).continuousAt.sub
          (jet_smooth ((hg _).contDiffAt hu) w.order).continuousAt).norm.comp
            ((w.chart i).val.continuousAt hcp)).continuousWithinAt
      obtain ⟨p,hp,hm⟩ := (w.compact i).exists_isMaxOn hK hd
      refine ⟨_,sub_pos.mpr (h i p hp),fun y hy => ?_⟩
      change D i y + (w.eps i - D i p) ≤ w.eps i
      linarith [show D i y ≤ D i p from hm hy]
    exact ⟨1,one_pos,fun p hp => (hK ⟨p,hp⟩).elim⟩
  choose δ hδ hm using margin
  refine ⟨{ w with eps := δ, pos := hδ },?_⟩
  intro u hu i p hp
  rw [← dist_eq_norm]
  apply lt_of_le_of_lt (dist_triangle _ (jet w.order (g (w.chart i)) ((w.chart i).val p)) _)
  rw [dist_eq_norm,dist_eq_norm]
  exact (add_lt_add_right (hu i p hp) _).trans_le (hm i p hp)


variable [Nonempty M] [T2Space M] [SecondCountableTopology M]

/-- Turn the comparison windows into a topology and test actual mathlib
openness and density. The window order may change with the neighborhood. -/
@[instance_reducible] def strong (eval : A → Chart n M → R n → F) : TopologicalSpace A where
  IsOpen S := ∀ X ∈ S, ∃ w : Window n M, ∀ Y, Close w (eval X) (eval Y) → Y ∈ S
  isOpen_univ := by
    obtain ⟨C⟩ := Cover.exists_cover n M
    exact fun _ _ => ⟨C.window 0 (fun _ => 1) (fun _ => one_pos),fun _ _ => mem_univ _⟩
  isOpen_inter := by
    intro S T hS hT a ha
    obtain ⟨u,hu⟩ := hS a ha.1
    obtain ⟨v,hv⟩ := hT a ha.2
    obtain ⟨w,hw⟩ := refine_pair (F := F) u v
    exact ⟨w,fun b hb => ⟨hu b (hw _ _ hb).1,hv b (hw _ _ hb).2⟩⟩
  isOpen_sUnion := by
    rintro S hS a ⟨T,hT,ha⟩
    obtain ⟨w,hw⟩ := hS T hT a ha
    exact ⟨w,fun b hb => mem_sUnion_of_mem (hw b hb) hT⟩

theorem window_open (eval : A → Chart n M → R n → F)
    (hs : ∀ a d, ContDiffOn ℝ ∞ (eval a d) d.val.target) (a : A) (w : Window n M) :
    @IsOpen A (strong eval) {b | Close w (eval a) (eval b)} := by
  intro b hb
  obtain ⟨v,hv⟩ := recenter w hb (hs a) (hs b)
  exact ⟨v,fun _ h => hv _ h⟩
end Topology

/-- Smooth maps with mathlib's own smoothness predicate. -/
structure Source (n q : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (R n) M] where
  val : M → R q
  reg : ContMDiff 𝓘(ℝ, R n) 𝓘(ℝ, R q) ∞ val

/-- Unique representatives of sections. Extraneous values off each chart
are fixed to zero so equality is honest equality of smooth tensors. -/
structure Tensor (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (R n) M] where
  val : Tensors n M
  reg : SmoothTensor val
  off : ∀ d, ∀ u ∉ d.val.target, val d u = 0

def clean (h : Tensors n M) : Tensors n M := fun d => d.val.target.indicator (h d)

theorem clean_on (h : Tensors n M) : same (clean h) h :=
  fun _ _ hx => Set.indicator_of_mem hx _

theorem same_jet {g h : Tensors n M} (e : same g h)
    (k : ℕ) (hx : x ∈ c.val.target) : jet k (g c) x = jet k (h c) x := by
  have he : g c =ᶠ[𝓝 x] h c := (e c).eventuallyEq_of_mem (c.val.open_target.mem_nhds hx)
  exact funext fun i => (he.iteratedFDeriv ℝ i.val).eq_of_nhds

theorem close_transport {g g' h h' : Tensors n M} (a : same g g') (b : same h h')
    (w : Window n M) : Close w g h ↔ Close w g' h' := by
  unfold Close
  refine forall_congr' fun i => forall_congr' fun p => forall_congr' fun hp => ?_
  have hx := (w.chart i).val.map_source (w.inside i hp)
  rw [same_jet a w.order hx,same_jet b w.order hx]

def canon (h : Tensors n M) (H : SmoothTensor h) : Tensor n M := by
  have eq := clean_on h
  refine ⟨clean h,⟨fun d => (H.1 d).congr (eq d),?_,?_⟩,fun d u hu =>
    Set.indicator_of_notMem hu _⟩
  · intro d u hu i j
    rw [eq d hu]
    exact H.2.1 d u hu i j
  · intro d e u hu he i j
    rw [eq d hu,eq e (e.val.map_source he)]
    exact H.2.2 d e u hu he i j

theorem tensor_eq {g h : Tensor n M} (e : same g.val h.val) : g = h := by
  have a : g.val = h.val := by
    funext d u
    by_cases hu : u ∈ d.val.target
    · exact e d hu
    · rw [g.off _ _ hu,h.off _ _ hu]
  cases g
  cases h
  congr

variable [Nonempty M] [T2Space M] [SecondCountableTopology M]
  [IsManifold 𝓘(ℝ, R n) ∞ M]

local instance sourceTopology : TopologicalSpace (Source n q M) :=
  strong (n := n) (fun f : Source n q M => localMap f.val)
local instance tensorTopology : TopologicalSpace (Tensor n M) := strong Tensor.val

def mapsIn (U : Set (M → R q)) : Set (Source n q M) := {f | f.val ∈ U}

def Φ (f : Source n q M) : Tensor n M :=
  canon (metric f.val) (metric_tensor (smooth_iff.mpr f.reg))

variable {U : Set (M → R q)}

/-- In particular, density is in the space of *all* smooth maps. -/
theorem generic (hU : GoodSet n U) : IsOpen (mapsIn (n := n) U) ∧ Dense (mapsIn (n := n) U) := by
  constructor
  · intro f hf
    obtain ⟨w,hw⟩ := hU.2.1 f.val hf
    exact ⟨w,fun g hg => hw _ (smooth_iff.mpr g.reg) hg⟩
  · apply dense_iff_inter_open.mpr
    rintro V hV ⟨f,hf⟩
    obtain ⟨w,hw⟩ := hV f hf
    obtain ⟨Y,hY,hy⟩ := hU.2.2 _ (smooth_iff.mpr f.reg) w
    let g : Source n q M := ⟨Y,smooth_iff.mp (hU.1 _ hY).1⟩
    exact ⟨g,hw g hy,hY⟩

/-- The window statement is equivalent to an ordinary open map on the
subspace. The target consists of all smooth symmetric covariant tensors. -/
theorem open_iff (hU : GoodSet n U) :
    LocallyOpen n U ↔ IsOpenMap (fun f : mapsIn (n := n) U => Φ f.val) := by
  constructor
  · intro loc S hs
    obtain ⟨V,hV,rfl⟩ := isOpen_induced_iff.mp hs
    rintro _ ⟨f,hf,rfl⟩
    obtain ⟨v,hv⟩ := hV f.val hf
    obtain ⟨w,hw⟩ := loc _ f.property v
    refine ⟨w,?_⟩
    intro h hh
    have hc := (close_transport (clean_on (metric f.val.val))
      (show same h.val h.val from fun _ _ _ => rfl) w).mp hh
    obtain ⟨Y,hY,hy,e⟩ := hw h.val h.reg hc
    let g : Source n q M := ⟨Y,smooth_iff.mp (hU.1 _ hY).1⟩
    refine ⟨⟨g,hY⟩,hv g hy,tensor_eq ?_⟩
    exact fun d _ hu => (clean_on (metric Y) d hu).trans (e d hu)
  · intro ho X hX v
    let f : Source n q M := ⟨X,smooth_iff.mp (hU.1 _ hX).1⟩
    let V : Set (Source n q M) := {g | Close v (localMap X) (localMap g.val)}
    have hv : IsOpen V := window_open (fun g : Source n q M => localMap g.val)
      (fun g => smooth_iff.mpr g.reg) f v
    let S := (Subtype.val : mapsIn (n := n) U → Source n q M) ⁻¹' V
    have hs : IsOpen S := hv.preimage continuous_subtypeVal
    obtain ⟨w,hw⟩ := ho S hs (Φ f) ⟨⟨f,hX⟩,close_self v (localMap X),rfl⟩
    refine ⟨w,?_⟩
    intro h hh hc
    obtain ⟨g,hg,e⟩ := hw (canon h hh)
      ((close_transport (clean_on (metric X)) (clean_on h) w).mpr hc)
    refine ⟨g.val.val,g.property,hg,?_⟩
    intro d u hu
    have he := congrArg (fun z : Tensor n M => z.val d u) e
    exact (clean_on (metric g.val.val) d hu).symm.trans (he.trans (clean_on h d hu))


/-- Local openness also holds with the codomain restricted to Riemannian metrics. -/
def Riemannian (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (R n) M] :
    Set (Tensor n M) := {g | Positive g.val}

omit [Nonempty M] [T2Space M] [SecondCountableTopology M] in
theorem maps_to_metrics (hU : GoodSet n U) (f : mapsIn (n := n) U) :
    Φ f.val ∈ Riemannian n M := by
  intro d u hu v hv
  change 0 < ∑ i, ∑ j, v i * v j * clean (metric f.val.val) d u i j
  rw [clean_on _ d hu]
  exact positive (hU.1 _ f.property) d u hu v hv

def inducedMetric (hU : GoodSet n U) : mapsIn (n := n) U → Riemannian n M :=
  fun f => ⟨Φ f.val,maps_to_metrics hU f⟩

theorem open_on_metrics (hU : GoodSet n U) (h : LocallyOpen n U) :
    IsOpenMap (inducedMetric hU) :=
  ((open_iff hU).mp h).codRestrict (s := Riemannian n M) (maps_to_metrics hU)

/-- Smooth symmetric input fields. Values off the chart are immaterial.
The pointwise jet identity below fixes all evaluations on actual domains. -/
def fields (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (R n) M] :
    Submodule ℝ (Tensors n M) where
  carrier := {h | SmoothTensor h}
  zero_mem' := by
    refine ⟨fun _ => contDiffOn_const,fun _ _ _ _ _ => rfl,?_⟩
    intro c d x hx hd i j
    simp
  add_mem' := by
    intro h k hh hk
    change SmoothTensor h at hh
    change SmoothTensor k at hk
    refine ⟨fun d => (hh.1 d).add (hk.1 d),?_,?_⟩
    · intro d u hu i j
      simp only [Pi.add_apply,hh.2.1 d u hu i j,hk.2.1 d u hu i j]
    · intro d e u hu he i j
      simp only [Pi.add_apply,hh.2.2 d e u hu he i j,hk.2.2 d e u hu he i j,mul_add,
        Finset.sum_add_distrib]
  smul_mem' := by
    intro a h hh
    change SmoothTensor h at hh
    refine ⟨fun d => (hh.1 d).const_smul a,?_,?_⟩
    · intro d u hu i j
      simp only [Pi.smul_apply,hh.2.1 d u hu i j]
    · intro d e u hu he i j
      simp only [Pi.smul_apply,smul_eq_mul,hh.2.2 d e u hu he i j,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- An explicit family of genuine linear operators. Its output solves the
directional derivative equation and is fixed by the same finite jet rules
for all base maps. -/
def DifferentialInverse (n : ℕ) {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    (U : Set (M → R q)) : Prop :=
  ∃ (a b : ℕ) (Ω : Chart n M → Set (Inputs n q a))
    (r : Chart n M → Rule n q a b) (P : U → (fields n M →ₗ[ℝ] (M → R q))),
    (∀ d, IsOpen (Ω d) ∧ ContDiffOn ℝ ∞ (r d) (Ω d)) ∧
    (∀ f : U, ∀ d, ∀ u ∈ d.val.target, (u, jet a (localMap f.val d) u) ∈ Ω d) ∧
    ∀ (f : U) (h : fields n M),
      ContMDiff 𝓘(ℝ,R n) 𝓘(ℝ,R q) ∞ (P f h) ∧
      ∀ d : Chart n M, ∀ u ∈ d.val.target,
        localMap (P f h) d u = r d (u,jet a (localMap f.val d) u) (jet b (h.val d) u) ∧
        ∀ i j, HasDerivAt (fun t : ℝ => metric (f.val + t • P f h) d u i j)
          (h.val d u i j) 0

def readAt {a b : ℕ} (r : Chart n M → Rule n q a b) (X : M → R q)
    (p : M) (h : fields n M) : R q :=
  let d : Chart n M := ⟨chartAt (R n) p,chart_mem_atlas _ _⟩
  r d (d.val p,jet a (localMap X d) (d.val p)) (jet b (h.val d) (d.val p))

def operator {a b : ℕ} (r : Chart n M → Rule n q a b) (X : M → R q) :
    fields n M →ₗ[ℝ] (M → R q) where
  toFun h p := readAt r X p h
  map_add' h k := by
    funext p
    let d : Chart n M := ⟨chartAt (R n) p,chart_mem_atlas _ _⟩
    have hu := d.val.open_target.mem_nhds (d.val.map_source (mem_chart_source _ _))
    let L := r d (d.val p,jet a (localMap X d) (d.val p))
    change L (jet b (h.val d + k.val d) (d.val p)) =
      L (jet b (h.val d) (d.val p)) + L (jet b (k.val d) (d.val p))
    rw [Nash.jet_add (((show SmoothTensor h.val from h.property).1 d).contDiffAt hu)
      (((show SmoothTensor k.val from k.property).1 d).contDiffAt hu),map_add]
  map_smul' t h := by
    funext p
    let d : Chart n M := ⟨chartAt (R n) p,chart_mem_atlas _ _⟩
    have hu := d.val.open_target.mem_nhds (d.val.map_source (mem_chart_source _ _))
    have hc := ((show SmoothTensor h.val from h.property).1 d).contDiffAt hu
    let L := r d (d.val p,jet a (localMap X d) (d.val p))
    change L (jet b (t • h.val d) (d.val p)) = t • L (jet b (h.val d) (d.val p))
    rw [← map_smul]
    exact congrArg L (funext fun _ => iteratedFDeriv_const_smul_apply (hc.of_le (by simp)))

omit [Nonempty M] [T2Space M] [SecondCountableTopology M] in
/-- Replacing the apparent per-input existential by a single linear
operator and the component expression by the actual derivative is equivalent. -/
theorem inverse_iff (hU : GoodSet n U) :
    Infinitesimal n U ↔ DifferentialInverse n U := by
  constructor
  · rintro ⟨a,b,Ω,r,hr,hΩ,H⟩
    refine ⟨a,b,Ω,r,fun f => operator r f.val,hr,fun f => hΩ _ f.property,?_⟩
    intro f h
    obtain ⟨Y,hY,e,hy⟩ := H f.val f.property h.val h.property
    have eq : operator r f.val h = Y := by
      funext p
      let d : Chart n M := ⟨chartAt (R n) p,chart_mem_atlas _ _⟩
      have hp : p ∈ d.val.source := mem_chart_source _ _
      exact (hy d _ (d.val.map_source hp)).symm.trans (congrArg Y (d.val.left_inv hp))
    rw [eq]
    refine ⟨smooth_iff.mp hY,fun d u hu => ⟨hy d u hu,?_⟩⟩
    intro i j
    rw [← e d hu]
    exact first_variation (hU.1 _ f.property).1 hY hu i j
  · rintro ⟨a,b,Ω,r,P,hr,hΩ,H⟩
    refine ⟨a,b,Ω,r,hr,fun X hX => hΩ ⟨X,hX⟩,?_⟩
    intro X hX h hh
    let Y := P ⟨X,hX⟩ ⟨h,hh⟩
    obtain ⟨hs,he⟩ := H ⟨X,hX⟩ ⟨h,hh⟩
    have hY : SmoothMap n Y := smooth_iff.mpr hs
    refine ⟨Y,hY,?_,fun d u hu => (he d u hu).1⟩
    intro d u hu
    funext i j
    exact (first_variation (hU.1 X hX).1 hY hu i j).unique ((he d u hu).2 i j)


/-- A formulation with mathlib smoothness and tangent maps. -/
def GenericFamily (n : ℕ) {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    [Nonempty M] [T2Space M] [SecondCountableTopology M] (U : Set (M → R q)) : Prop :=
  (∀ X ∈ U, ContMDiff 𝓘(ℝ,R n) 𝓘(ℝ,R q) ∞ X ∧
    ∀ p : M, Function.Injective (mfderiv 𝓘(ℝ,R n) 𝓘(ℝ,R q) X p)) ∧
    IsOpen (mapsIn (n := n) U) ∧ Dense (mapsIn (n := n) U)

theorem generic_iff : GoodSet n U ↔ GenericFamily n U := by
  refine ⟨fun h => ⟨fun X hX => immersion_iff.mp (h.1 _ hX),generic h⟩,?_⟩
  rintro ⟨hi,ho,hd⟩
  refine ⟨fun _ h => immersion_iff.mpr (hi _ h),?_,?_⟩
  · intro X hX
    obtain ⟨w,hw⟩ := ho ⟨X,(hi X hX).1⟩ hX
    exact ⟨w,fun Y hY hy => hw ⟨Y,smooth_iff.mp hY⟩ hy⟩
  · intro X hX w
    let f : Source n q M := ⟨X,smooth_iff.mp hX⟩
    have hv := window_open (n := n) (fun g : Source n q M => localMap g.val)
      (fun g => smooth_iff.mpr g.reg) f w
    obtain ⟨g,hg,hgu⟩ := dense_iff_inter_open.mp hd _ hv ⟨f,close_self w _⟩
    exact ⟨g.val,hgu,hg⟩

/-- The same family satisfies the two independent conditions. In the last
clause the codomain is restricted to positive definite smooth metrics. -/
theorem audited_joint (hn : 0 < n) (hq : n * (n+1) / 2 < q) (M : Type)
    [Nonempty M] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (R n) M] [IsManifold 𝓘(ℝ,R n) ∞ M] :
    ∃ U : Set (M → R q), GenericFamily n U ∧ DifferentialInverse n U ∧
      IsOpenMap (fun f : mapsIn (n := n) U => Φ f.val) ∧
      ∃ I : mapsIn (n := n) U → Riemannian n M,
        (∀ f, (I f).val = Φ f.val) ∧ IsOpenMap I := by
  obtain ⟨U,hU,hi,ho⟩ := joint n q hn hq M
  exact ⟨U,generic_iff.mp hU,(inverse_iff hU).mp hi,(open_iff hU).mp ho,
    inducedMetric hU,fun _ => rfl,open_on_metrics hU ho⟩

/-- Separate sharpness check. The left side makes no mention of openness
of the nonlinear operator. It asks for generic differential inversion alone. -/
def UniversalInverse (n q : ℕ) : Prop :=
  ∀ (M : Type) [Nonempty M] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (R n) M] [IsManifold 𝓘(ℝ,R n) ∞ M],
    ∃ U : Set (M → R q), GenericFamily n U ∧ DifferentialInverse n U

theorem audited_threshold (hn : 0 < n) :
    UniversalInverse n q ↔ n * (n+1) / 2 < q := by
  constructor
  · intro h
    obtain ⟨_,hg,hd⟩ := h (R n)
    have hU := generic_iff.mpr hg
    exact Compare.necessary hn hU ((inverse_iff hU).mpr hd)
  · intro hq B _ _ _ _ _ _
    obtain ⟨U,hU,hi⟩ := microflexibility n q hn hq B
    exact ⟨U,generic_iff.mp hU,(inverse_iff hU).mp hi⟩

theorem four (q : ℕ) : UniversalInverse 4 q ↔ 11 ≤ q := audited_threshold (by decide)

theorem excludes_ten : ¬ UniversalInverse 4 10 := mt (four 10).mp (by decide)
theorem includes_eleven : UniversalInverse 4 11 := (four 11).mpr (by decide)

open Gromov.Jets Gromov.Jets.RealChart in
/-- Write out the chart test without the HasInverse abbreviation or the slots formula. -/
theorem chart_threshold (hn : 0 < n) {O : Set (R n)} (hO : IsOpen O) (p : O) (q : ℕ) :
    (∃ X : Fin q → O → ℝ, (∀ r, Smooth p (X r)) ∧
      ∃ L : Fin q → List (Term p), ∀ h : Sym2 (Fin n) → O → ℝ, (∀ t, Smooth p (h t)) →
        ∀ x i j, linearMetric p X (fun r => row p (L r) h) x i j = h (Sym2.mk i j) x) ↔
      Fintype.card (Sym2 (Fin n)) < q := by
  rw [show Fintype.card (Sym2 (Fin n)) = n * (n+1) / 2 from symSlot_card n]
  exact sharp_domain hn hO p q

/-- Bilinear interpretation of each coordinate matrix, without assuming
symmetry or positivity in the change-of-coordinates check. -/
def form (g : Mat n) : R n →ₗ[ℝ] R n →ₗ[ℝ] ℝ := by
  refine LinearMap.mk₂ ℝ (fun v w => ∑ i, ∑ j, v i * w j * g i j) ?_ ?_ ?_ ?_
  · intro u v w
    simp [add_mul,Finset.sum_add_distrib]
  · intro a v w
    simp [mul_assoc,Finset.mul_sum]
  · intro u v w
    simp [mul_add,add_mul,Finset.sum_add_distrib]
  · intro a v w
    simp [mul_assoc,Finset.mul_sum,mul_left_comm]

theorem basis_pair (g : Mat n) (i j : Fin n) :
    form g (basisVector i) (basisVector j) = g i j := by
  change (∑ a, ∑ b, basisVector i a * basisVector j b * g a b) = _
  simp [basisVector,Pi.single_apply,ite_mul,mul_ite]

omit [Nonempty M] [T2Space M] [SecondCountableTopology M] [IsManifold 𝓘(ℝ,R n) ∞ M] in
/-- Does the overlap condition transport both arguments in the right direction? -/
theorem tensor_change_iff (c d : Chart n M) (x : R n) (g h : Mat n) :
    (∀ i j, g i j = ∑ a, ∑ b, J c d x i a * J c d x j b * h a b) ↔
      ∀ v w, form g v w = form h (fderiv ℝ (d.val ∘ c.val.symm) x v)
        (fderiv ℝ (d.val ∘ c.val.symm) x w) := by
  let L := fderiv ℝ (d.val ∘ c.val.symm) x
  constructor
  · intro e v w
    have H (i j : Fin n) : form g (basisVector i) (basisVector j) =
        form h (L (basisVector i)) (L (basisVector j)) := (basis_pair g i j).trans (e i j)
    change form g v w = form h (L v) (L w)
    rw [← basis_sum v,← basis_sum w]
    simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,H]
  · intro e i j
    exact (basis_pair g i j).symm.trans (e _ _)

open Gromov.Jets.RealChart in
/-- The nonemptiness witness used to extend a chart function outside O
has no effect on any derivative inside O. -/
theorem extension_independent {O : Set (R n)} (hO : IsOpen O)
    (p p' x : O) (f : O → ℝ) (k : ℕ) :
    iteratedFDeriv ℝ k (f ∘ retract p) x.val =
      iteratedFDeriv ℝ k (f ∘ retract p') x.val := by
  have he : f ∘ retract p =ᶠ[𝓝 x.val] f ∘ retract p' := by
    filter_upwards [hO.eventually_mem x.property] with y hy
    simp [Function.comp_apply,retract,hy]
  exact (he.iteratedFDeriv ℝ k).eq_of_nhds

end StatementAudit
end

#print axioms StatementAudit.smooth_iff
#print axioms StatementAudit.immersion_iff
#print axioms StatementAudit.pullback
#print axioms StatementAudit.positive
#print axioms StatementAudit.first_variation
#print axioms StatementAudit.tensor_change_iff
#print axioms StatementAudit.generic_iff
#print axioms StatementAudit.inverse_iff
#print axioms StatementAudit.open_iff
#print axioms StatementAudit.open_on_metrics
#print axioms StatementAudit.audited_joint
#print axioms StatementAudit.audited_threshold
#print axioms StatementAudit.four
#print axioms StatementAudit.excludes_ten
#print axioms StatementAudit.includes_eleven
#print axioms StatementAudit.chart_threshold
#print axioms StatementAudit.extension_independent
