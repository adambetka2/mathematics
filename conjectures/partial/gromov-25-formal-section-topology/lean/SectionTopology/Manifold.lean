module
public import SectionTopology.Proof
public import DifferentialWaring.Frame
public import Gromov.Atlas
@[expose] public section
noncomputable section
namespace Wave3.Sections
open HigherOrderPDE HigherOrderPDE.Waring HigherOrderPDE.Waring.Exact
open Gromov.Targets Wave3.Representations Wave3.Formal
open scoped Manifold ContDiff Topology
open Filter

variable {n p : ℕ}

def push (T : R n →ₗ[ℝ] R n) : Slots n p →ₗ[ℝ] Slots n p where
  toFun b s := ∑ I : Fin p → Fin n, (∏ k, T (basisVector (I k)) (repT s k)) * b (symOfTuple I)
  map_add' a b := by
    funext s
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c a := by
    funext s
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun I _ => by ring

def Covariant {X : Type} (G : Gluing X n) (σ : X → Slots n p) : Prop :=
  ∀ x y T, G x y T → σ y = push T (σ x)

def Reversible {X : Type} (G : Gluing X n) : Prop :=
  ∀ x y T, G x y T → ∃ S, G y x S ∧ ∀ v, S (T v) = v

def Stable {X : Type} [TopologicalSpace X] (G : Gluing X n) (σ : X → Slots n p)
    (K : Type) [Fintype K] (reg : Bool) : Prop :=
  ∃ B : Solutions G σ K reg, ∀ (I : Type) [Fintype I], Contracts I B

lemma expand_basis (v : R n) : ∑ i, v i • basisVector i = v := by
  funext l
  simp [Finset.sum_apply, basisVector, Pi.single_apply]

theorem push_veronese (T : R n →ₗ[ℝ] R n) (v : R n) :
    push T (veronese p v) = veronese p (T v) := by
  funext s
  have e (a : Fin n) : T v a = ∑ b, T (basisVector b) a * v b := by
    conv_lhs => rw [← expand_basis v]
    simp [map_sum, Finset.sum_apply, mul_comm]
  change ∑ I : Fin p → Fin n, _ * veronese p v (symOfTuple I) = ∏ k, T v (repT s k)
  simp_rw [e, tensor_product, ← Finset.prod_mul_distrib]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

theorem push_tensor {I : Type} [Fintype I] (T : R n →ₗ[ℝ] R n) (A : I → R n) :
    push T (tensor p A) = tensor p (fun i => T (A i)) := by
  have h (A : I → R n) : tensor p A = ∑ i, veronese p (A i) := by
    funext s
    simp [tensor, Finset.sum_apply]
  simp_rw [h, map_sum, push_veronese]

theorem push_inverse {S T : R n →ₗ[ℝ] R n} (h : ∀ v, S (T v) = v) (b : Slots n p) :
    push S (push T b) = b := by
  have e : (push S).comp (push T) = (LinearMap.id : Slots n p →ₗ[ℝ] Slots n p) := by
    apply LinearMap.ext_on (veronese_span_top (n := n) p)
    rintro _ ⟨v, rfl⟩
    simp [push_veronese, h]
  exact LinearMap.congr_fun e b

variable {K : Type} [Fintype K]

lemma powers_eq (V : K → R n) (r : K → ℝ) :
    tensor p (fun i => r i • V i) = (Formal.powers p V).mulVec (fun i => r i ^ p) := by
  funext s
  simp [tensor, scale_row, Formal.powers, Matrix.mulVec, dotProduct, mul_comm]

theorem compatible_of_covariant {X : Type} (hp : Odd p) {G : Gluing X n}
    (hG : Reversible G) {σ : X → Slots n p} (hσ : Covariant G σ) {V : X → K → R n}
    (hV : ∀ x y T, G x y T → ∀ i, T (V x i) = V y i) : Compatible G σ V := by
  have one (x y T) (h : G x y T) (c : K → ℝ) (hc : (Formal.powers p (V x)).mulVec c = σ x) :
      (Formal.powers p (V y)).mulVec c = σ y := by
    have hr : (fun i => root p (c i) ^ p) = c := funext fun i => root_pow hp (c i)
    rw [hσ x y T h, ← hc, ← hr, ← powers_eq, ← powers_eq, push_tensor]
    simp [hV x y T h]
  intro x y T h
  refine ⟨hV x y T h, fun c => ⟨one x y T h c, fun hc => ?_⟩⟩
  obtain ⟨S, hS, _⟩ := hG x y T h
  exact one y x S hS c hc

theorem regular_of_span {V : K → R n} (hp : 0 < p)
    (h : Function.Surjective (Formal.powers p V).mulVec) : Regular p V := by
  intro b
  obtain ⟨u, hu⟩ := h b
  refine ⟨fun i => (u i / p) • V i, fun s => ?_⟩
  have hn : (p : ℝ) ≠ 0 := by positivity
  have hi (i : K) : HasDerivAt (fun t : ℝ => veronese p (V i + t • (u i / p) • V i) s)
      (u i * veronese p (V i) s) 0 := by
    have e (t : ℝ) : V i + t • (u i / p) • V i = (1 + t * (u i / p)) • V i := by
      rw [add_smul, one_smul, mul_smul]
    simp_rw [e, scale_row]
    simpa [hn, mul_div_cancel₀, mul_div_assoc] using
      ((((hasDerivAt_id' (0 : ℝ)).mul_const (u i / p)).const_add 1).pow p).mul_const
        (veronese p (V i) s)
  have hs := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hi i)
  have e : ∑ i, u i * veronese p (V i) s = b s := by
    rw [← congrFun hu s]
    simp [Formal.powers, Matrix.mulVec, dotProduct, mul_comm]
  rw [e] at hs
  exact hs

theorem stable_of_frame {X : Type} [TopologicalSpace X] [LocallyCompactSpace X]
    (hp : Odd p) {G : Gluing X n} (hG : Reversible G) {σ : X → Slots n p}
    (hc : Continuous σ) (hσ : Covariant G σ) {V : X → K → R n} (hv : Continuous V)
    (hV : ∀ x y T, G x y T → ∀ i, T (V x i) = V y i)
    (hs : ∀ x, Function.Surjective (Formal.powers p (V x)).mulVec) :
    Stable G σ K false ∧ Stable G σ (K ⊕ K) true := by
  have h0 : 0 < p := hp.pos
  constructor
  · obtain ⟨B⟩ := gromov24 hp G hc K V hv (compatible_of_covariant hp hG hσ hV) hs
    exact ⟨B, fun I _ => contract h0 B⟩
  let τ : X → Slots n p := fun x => σ x - tensor p (V x)
  have ht : Continuous (fun x => tensor p (V x)) := by
    apply continuous_pi
    intro s
    unfold tensor veronese
    fun_prop
  have hτ : Covariant G τ := by
    intro x y T h
    simp only [τ, map_sub, push_tensor, hσ x y T h, hV x y T h]
  obtain ⟨C⟩ := gromov24 hp G (hc.sub ht) K V hv (compatible_of_covariant hp hG hτ hV) hs
  let B : Solutions G σ (K ⊕ K) true := ⟨⟨fun x => Sum.elim (V x) (C.val x), by
      apply continuous_pi
      rintro (i | i)
      · exact (continuous_apply i).comp hv
      · exact (continuous_apply i).comp C.val.continuous⟩,
    fun x => ⟨by
      change tensor p (Sum.elim (V x) (C.val x)) = σ x
      rw [blocks, (C.property.1 x).1]
      exact add_sub_cancel _ _, fun _ => (regular_of_span h0 (hs x)).left _⟩,
    fun x y T h i => by
      cases i with
      | inl i => exact hV x y T h i
      | inr i => exact C.property.2 x y T h i⟩
  exact ⟨B, fun I _ => contract h0 B⟩

section Charts
variable {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]

abbrev Local (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (R n) M] :=
  Σ c : Chart n M, c.val.source

def transition (c d : Chart n M) (y : M) : R n →ₗ[ℝ] R n where
  toFun w a := ∑ b, J d c (d.val y) a b * w b
  map_add' u v := by
    funext a
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' r u := by
    funext a
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring

def Overlap (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (R n) M] :
    Gluing (Local n M) n :=
  fun x y T => x.2.val = y.2.val ∧ T = transition x.1 y.1 x.2.val

variable [IsManifold 𝓘(ℝ, R n) ∞ M]

omit [IsManifold 𝓘(ℝ, R n) ∞ M] in
lemma mem_overlap {c d : Chart n M} {y : M} (hc : y ∈ c.val.source) (hd : y ∈ d.val.source) :
    d.val y ∈ overlap d c :=
  ⟨d.val.map_source hd, by simpa [d.val.left_inv hd] using hc⟩

omit [IsManifold 𝓘(ℝ, R n) ∞ M] in
lemma change_at {c d : Chart n M} {y : M} (hd : y ∈ d.val.source) :
    changeCoord d c (d.val y) = c.val y := by
  simp [changeCoord, d.val.left_inv hd]

lemma transition_partial {q : ℕ} {Z : M → R q} (hZ : SmoothMap n Z) {c d : Chart n M} {y : M}
    (hc : y ∈ c.val.source) (hd : y ∈ d.val.source) (i : Fin q) :
    transition c d y (fun k => partialMap Z c (c.val y) k i) =
      fun k => partialMap Z d (d.val y) k i := by
  funext a
  have h := deriv_change (mem_overlap hc hd) hZ
  rw [change_at hd] at h
  have e := congrArg (fun L : R n →L[ℝ] R q => L (basisVector a) i) h
  change _ = fderiv ℝ (localMap Z d) (d.val y) (basisVector a) i
  refine Eq.trans ?_ e.symm
  change ∑ b, J d c (d.val y) a b * partialMap Z c (c.val y) b i =
    fderiv ℝ (localMap Z c) (c.val y) (fderiv ℝ (changeCoord d c) (d.val y) (basisVector a)) i
  conv_rhs => rw [← expand_basis (fderiv ℝ (changeCoord d c) (d.val y) (basisVector a))]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rfl

lemma transition_inverse {c d : Chart n M} {y : M} (hc : y ∈ c.val.source)
    (hd : y ∈ d.val.source) (v : R n) : transition d c y (transition c d y v) = v := by
  have ho := mem_overlap hd hc
  have he : changeCoord d c ∘ changeCoord c d =ᶠ[𝓝 (c.val y)] id := by
    filter_upwards [(overlap_open c d).eventually_mem ho] with u hu
    exact change_left hu
  have e := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ ((change_smooth (switched ho)).differentiableAt (by simp))
    ((change_smooth ho).differentiableAt (by simp)), fderiv_id, change_at hc] at e
  funext a
  change ∑ b, J c d (c.val y) a b * ∑ l, J d c (d.val y) b l * v l = v a
  have h (l : Fin n) : ∑ b, J c d (c.val y) a b * J d c (d.val y) b l = basisVector a l := by
    have hh := congrArg (fun L : R n →L[ℝ] R n => L (basisVector a) l) e
    refine Eq.trans ?_ hh
    change _ = fderiv ℝ (changeCoord d c) (d.val y)
      (fderiv ℝ (changeCoord c d) (c.val y) (basisVector a)) l
    conv_rhs => rw [← expand_basis (fderiv ℝ (changeCoord c d) (c.val y) (basisVector a))]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rfl
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, h]
  simp [basisVector, Pi.single_apply]

lemma overlap_reversible : Reversible (Overlap n M) := by
  rintro ⟨c, x, hx⟩ ⟨d, y, hy⟩ T ⟨h, rfl⟩
  change x = y at h
  subst h
  exact ⟨transition d c x, ⟨rfl, rfl⟩, fun v => transition_inverse hx hy v⟩

def frame {q : ℕ} (Z : M → R q) (x : Local n M) (i : Fin q) : R n :=
  fun k => partialMap Z x.1 (x.1.val x.2.val) k i

omit [IsManifold 𝓘(ℝ, R n) ∞ M] in
lemma frame_continuous {q : ℕ} {Z : M → R q} (hZ : SmoothMap n Z) :
    Continuous (frame (n := n) Z) := by
  apply continuous_sigma
  intro c
  apply continuous_pi
  intro i
  apply continuous_pi
  intro k
  have h : ContinuousOn (fun u => fderiv ℝ (localMap Z c) u) c.val.target :=
    (hZ c).continuousOn_fderiv_of_isOpen c.val.open_target (by simp)
  have hc : Continuous (fun y : c.val.source => c.val y.val) :=
    c.val.continuousOn.domRestrict
  have hh := h.comp_continuous hc (fun y => c.val.map_source y.property)
  exact (continuous_apply i).comp (hh.clm_apply continuous_const)

lemma frame_glues {q : ℕ} {Z : M → R q} (hZ : SmoothMap n Z) :
    ∀ x y T, Overlap n M x y T → ∀ i, T (frame Z x i) = frame Z y i := by
  rintro ⟨c, x, hx⟩ ⟨d, y, hy⟩ T ⟨h, rfl⟩ i
  change x = y at h
  subst h
  exact transition_partial hZ hx hy i

theorem frame_spans {q : ℕ} (hn : 0 < n) (hp : Odd p) {Z : M → R q} (hZ : SmoothMap n Z)
    (hs : Waring.Spans (n := n) p (fun i y => Z y i)) (x : Local n M) :
    Function.Surjective (Formal.powers p (frame Z x)).mulVec := by
  obtain ⟨c, y, hy⟩ := x
  obtain ⟨a, ha, hsur⟩ := hs y
  let e : Chart n M := ⟨chartAt (R n) a, chart_mem_atlas _ a⟩
  have eq (i : Fin q) : Waring.gradient (n := n) (fun y => Z y i) a (e.val y) =
      frame Z ⟨e, y, ha⟩ i := by
    funext k
    have hd : DifferentiableAt ℝ (localMap Z e) (e.val y) :=
      ((hZ e).contDiffAt (e.val.open_target.mem_nhds (e.val.map_source ha))).differentiableAt
        (by simp)
    exact congrArg (fun L : R n →L[ℝ] ℝ => L (basisVector k))
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℝ) i).hasFDerivAt.comp _
        hd.hasFDerivAt).fderiv
  intro b
  let T := transition e c y
  let S := transition c e y
  obtain ⟨F⟩ := frame_exists hn p
  obtain ⟨u, hu⟩ := hsur (push S b)
  refine ⟨u, ?_⟩
  have hr : (fun i => root p (u i) ^ p) = u := funext fun i => root_pow hp (u i)
  have hg (i : Fin q) : T (frame Z ⟨e, y, ha⟩ i) = frame Z ⟨c, y, hy⟩ i :=
    transition_partial hZ ha hy i
  have h1 : tensor p (fun i => root p (u i) • frame Z ⟨e, y, ha⟩ i) = push S b := by
    rw [powers_eq, hr, ← hu]
    congr 2
    funext i
    exact (eq i).symm
  rw [← hr, ← powers_eq]
  simp_rw [← hg, ← map_smul]
  rw [← push_tensor, h1]
  exact push_inverse (fun v => transition_inverse hy ha v) b

omit [IsManifold 𝓘(ℝ, R n) ∞ M] in
lemma local_compact : LocallyCompactSpace (Local n M) := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (R n) M
  have (c : Chart n M) : LocallyCompactSpace c.val.source :=
    c.val.open_source.locallyCompactSpace
  refine ⟨?_⟩
  rintro ⟨c, y⟩ U hU
  let j : c.val.source → Local n M := fun u => ⟨c, u⟩
  have ho : Topology.IsOpenEmbedding j :=
    Topology.IsOpenEmbedding.sigmaMk (σ := fun c : Chart n M => c.val.source) (i := c)
  obtain ⟨S, hS, hs, hk⟩ := local_compact_nhds (ho.continuous.continuousAt.preimage_mem_nhds hU)
  exact ⟨j '' S, ho.isOpenMap.image_mem_nhds hS, Set.image_subset_iff.mpr hs,
    hk.image ho.continuous⟩

variable [T2Space M] [SecondCountableTopology M]

theorem manifold_stable (hn : 0 < n) (hp : Odd p) {σ : Local n M → Slots n p}
    (hc : Continuous σ) (hσ : Covariant (Overlap n M) σ) :
    Stable (Overlap n M) σ (Fin (symDim n p + n)) false ∧
      Stable (Overlap n M) σ (Fin (symDim n p + n) ⊕ Fin (symDim n p + n)) true := by
  have : LocallyCompactSpace (Local n M) := local_compact
  obtain ⟨z, hz, hs⟩ := Waring.spanning (M := M) hn p
  let Z : M → R (symDim n p + n) := fun y i => z i y
  have hZ : SmoothMap n Z := by
    intro c
    apply contDiffOn_pi.mpr
    intro i
    exact contMDiffOn_iff_contDiffOn.mp ((hz i).comp_contMDiffOn
      (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas c.property)))
  exact stable_of_frame hp overlap_reversible hc hσ (frame_continuous hZ) (frame_glues hZ)
    (frame_spans hn hp hZ hs)

end Charts
end Wave3.Sections
