module
public import GlobalEmbedding.Extensions
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Analysis.SpecialFunctions.Sqrt
@[expose] public section
noncomputable section
namespace Wave3.GlobalEmbedding
open Gromov Gromov.Targets Set Filter Topology
open scoped ContDiff Manifold
variable {n q N : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]

def weighted {K : Type} [Fintype K] (a : K → M → ℝ) (ψ : K → M → ℝ) : Tensors n M :=
  fun c x i j => ∑ k, a k (c.val.symm x) ^ 2 *
    (fderiv ℝ (ψ k ∘ c.val.symm) x (basisVector i) * fderiv ℝ (ψ k ∘ c.val.symm) x (basisVector j))

lemma square_split (hn : 0 < n) {S : Fin n → Fin n → ℝ} (hS : ∀ i j, S i j = S j i)
    (u v : Fin n → ℝ) :
    ∑ l, ∑ m, ((1 / (4 * n) + (S l m - if l = m then 1 else 0) / 4) *
        ((u l + u m) * (v l + v m)) +
      (1 / (4 * n) - (S l m - if l = m then 1 else 0) / 4) * ((u l - u m) * (v l - v m))) =
      ∑ l, ∑ m, S l m * (u l * v m) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have e (l m : Fin n) : (1 / (4 * n) + (S l m - if l = m then 1 else 0) / 4) *
        ((u l + u m) * (v l + v m)) +
      (1 / (4 * n) - (S l m - if l = m then 1 else 0) / 4) * ((u l - u m) * (v l - v m)) =
      1 / (2 * n) * (u l * v l) + 1 / (2 * n) * (u m * v m) +
        (1 / 2) * (S l m * (u l * v m)) + (1 / 2) * (S l m * (u m * v l)) -
        (1 / 2) * (if l = m then u l * v m else 0) - (1 / 2) * (if l = m then u m * v l else 0) := by
    split_ifs <;> field_simp <;> ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 : ∑ l : Fin n, ∑ _m : Fin n, 1 / (2 * (n : ℝ)) * (u l * v l) = 1 / 2 * ∑ l, u l * v l := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by field_simp
  have h2 : ∑ _l : Fin n, ∑ m : Fin n, 1 / (2 * (n : ℝ)) * (u m * v m) = 1 / 2 * ∑ l, u l * v l := by
    rw [Finset.sum_comm]
    exact h1
  have h3 : ∑ l, ∑ m, 1 / 2 * (S l m * (u m * v l)) = ∑ l, ∑ m, 1 / 2 * (S l m * (u l * v m)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => by rw [hS]
  have h4 : ∑ l, ∑ m, (1 / 2 : ℝ) * (if l = m then u l * v m else 0) = 1 / 2 * ∑ l, u l * v l := by
    simp [Finset.mul_sum]
  have h5 : ∑ l, ∑ m, (1 / 2 : ℝ) * (if l = m then u m * v l else 0) = 1 / 2 * ∑ l, u l * v l := by
    simp [Finset.mul_sum]
  rw [h1, h2, h3, h4, h5]
  simp only [← Finset.mul_sum]
  ring

section
open scoped MatrixOrder Matrix.Norms.L2Operator
lemma factor {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    ∃ B : Matrix (Fin n) (Fin n) ℝ, IsUnit B ∧ A = B.conjTranspose * B :=
  CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp hA.isStrictlyPositive
end

abbrev Term (n : ℕ) := Fin n × Fin n × Bool

def sign (b : Bool) : ℝ := if b then 1 else -1

structure Piece (h : Tensors n M) (W : Set M) (w ψ : Term n → M → ℝ) : Prop where
  opened : IsOpen W
  smooth : ∀ k, ContMDiff 𝓘(ℝ, R n) 𝓘(ℝ) ∞ (ψ k)
  weight : ∀ k, ContMDiffOn 𝓘(ℝ, R n) 𝓘(ℝ) ∞ (w k) W
  pos : ∀ k, ∀ p ∈ W, 0 < w k p
  law : ∀ (c : Chart n M), ∀ x ∈ c.val.target, c.val.symm x ∈ W → ∀ i j,
    h c x i j = ∑ k, w k (c.val.symm x) *
      (fderiv ℝ (ψ k ∘ c.val.symm) x (basisVector i) * fderiv ℝ (ψ k ∘ c.val.symm) x (basisVector j))

variable [IsManifold 𝓘(ℝ, R n) ∞ M] [T2Space M]

theorem piece (hn : 0 < n) {h : Tensors n M} (hh : Riemannian h) (p : M) :
    ∃ W w ψ, p ∈ W ∧ Piece h W w ψ := by
  classical
  let d : Chart n M := ⟨chartAt (R n) p, chart_mem_atlas _ _⟩
  have hp : p ∈ d.val.source := mem_chart_source _ _
  let H : R n → Matrix (Fin n) (Fin n) ℝ := fun y => Matrix.of (h d y)
  have hsym : ∀ y ∈ d.val.target, (H y).IsHermitian := by
    intro y hy
    ext i j
    simpa [H] using hh.1.2.1 d y hy j i
  have hpd : (H (d.val p)).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (hsym _ (d.val.map_source hp)) fun v hv => ?_
    have := hh.2 d _ (d.val.map_source hp) v hv
    refine this.trans_eq ?_
    simp only [dotProduct, Matrix.mulVec, H, Matrix.of_apply, Finset.mul_sum, star_trivial]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  obtain ⟨B, hB, hBH⟩ := factor hpd
  let S : R n → Matrix (Fin n) (Fin n) ℝ := fun y => (B⁻¹).transpose * H y * B⁻¹
  have hdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB
  have hBB : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B hdet
  have hBB' : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B hdet
  have hS0 : S (d.val p) = 1 := by
    change (B⁻¹).transpose * H (d.val p) * B⁻¹ = 1
    rw [hBH, Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.mul_assoc,
      ← Matrix.transpose_mul, hBB, Matrix.transpose_one, Matrix.one_mul, hBB]
  have hHS (y : R n) : H y = B.transpose * S y * B := by
    change H y = B.transpose * ((B⁻¹).transpose * H y * B⁻¹) * B
    calc H y = (B⁻¹ * B).transpose * H y * (B⁻¹ * B) := by
          rw [hBB', Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
      _ = _ := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  have hSs : ∀ y ∈ d.val.target, ∀ l m, S y l m = S y m l := by
    intro y hy l m
    have hs : (S y).transpose = S y := by
      change ((B⁻¹).transpose * H y * B⁻¹).transpose = (B⁻¹).transpose * H y * B⁻¹
      have ht : (H y).transpose = H y :=
        (Matrix.conjTranspose_eq_transpose_of_trivial (H y)).symm.trans (hsym y hy)
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, ht, Matrix.mul_assoc]
    exact congrFun (congrFun hs m) l
  have hSc (l m : Fin n) : ContDiffOn ℝ ∞ (fun y => S y l m) d.val.target := by
    have hc (a b : Fin n) : ContDiffOn ℝ ∞ (fun y => H y a b) d.val.target :=
      contDiffOn_pi.mp (contDiffOn_pi.mp (hh.1.1 d) a) b
    simp only [S, Matrix.mul_apply]
    exact ContDiffOn.sum fun b _ => (ContDiffOn.sum fun a _ =>
      contDiffOn_const.mul (hc a b)).mul contDiffOn_const
  let w : Term n → M → ℝ := fun k q =>
    1 / (4 * n) + sign k.2.2 * ((S (d.val q) k.1 k.2.1 - if k.1 = k.2.1 then 1 else 0) / 4)
  have hw (k : Term n) : ContMDiffOn 𝓘(ℝ, R n) 𝓘(ℝ) ∞ (w k) d.val.source := by
    have h1 : ContDiffOn ℝ ∞ (fun y => 1 / (4 * (n : ℝ)) + sign k.2.2 *
        ((S y k.1 k.2.1 - if k.1 = k.2.1 then 1 else 0) / 4)) d.val.target :=
      contDiffOn_const.add (contDiffOn_const.mul
        (((hSc k.1 k.2.1).sub contDiffOn_const).div_const 4))
    exact (contMDiffOn_iff_contDiffOn.mpr h1).comp
      (contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas d.property))
      fun q hq => d.val.map_source hq
  have hw0 (k : Term n) : 0 < w k p := by
    change 0 < 1 / (4 * (n : ℝ)) + sign k.2.2 *
      ((S (d.val p) k.1 k.2.1 - if k.1 = k.2.1 then 1 else 0) / 4)
    rw [hS0, Matrix.one_apply, sub_self, zero_div, mul_zero, add_zero]
    positivity
  let f : SmoothBumpFunction 𝓘(ℝ, R n) p := Classical.choice inferInstance
  let η : Term n → R n → ℝ := fun k y =>
    ∑ a, B k.1 a * y a + sign k.2.2 * ∑ a, B k.2.1 a * y a
  have hη (k : Term n) : ContDiff ℝ ∞ (η k) := by fun_prop
  let ψ : Term n → M → ℝ := fun k q => f q • η k (d.val q)
  have hψ (k : Term n) : ContMDiff 𝓘(ℝ, R n) 𝓘(ℝ) ∞ (ψ k) :=
    f.contMDiff_smul ((hη k).contMDiff.comp_contMDiffOn
      (contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas d.property)))
  have hev : ∀ᶠ q in 𝓝 p, q ∈ d.val.source ∧ f q = 1 ∧ ∀ k, 0 < w k q := by
    refine Filter.Eventually.and (d.val.open_source.mem_nhds hp) (f.eventuallyEq_one.and ?_)
    exact eventually_all.mpr fun k =>
      ((hw k).continuousOn.continuousAt (d.val.open_source.mem_nhds hp)).eventually_const_lt (hw0 k)
  obtain ⟨W, hW, ho, hpW⟩ := mem_nhds_iff.mp hev
  refine ⟨W, w, ψ, hpW, ho, hψ, fun k => (hw k).mono fun q hq => (hW hq).1,
    fun k q hq => (hW hq).2.2 k, fun c x hx hq i j => ?_⟩
  have hs : c.val.symm x ∈ d.val.source := (hW hq).1
  have hdiff : DifferentiableAt ℝ (d.val ∘ c.val.symm) x := by
    have h1 := (contMDiffAt_of_mem_maximalAtlas (n := ∞) (I := 𝓘(ℝ, R n))
      (IsManifold.subset_maximalAtlas d.property) hs).comp x
      (contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas c.property) hx)
    exact (contMDiffAt_iff_contDiffAt.mp h1).differentiableAt (by simp)
  let D : R n →L[ℝ] R n := fderiv ℝ (d.val ∘ c.val.symm) x
  have hd (k : Term n) (v : R n) : fderiv ℝ (ψ k ∘ c.val.symm) x v = η k (D v) := by
    have he : ψ k ∘ c.val.symm =ᶠ[𝓝 x] η k ∘ (d.val ∘ c.val.symm) := by
      filter_upwards [(c.val.continuousAt_symm hx).preimage_mem_nhds (ho.mem_nhds hq)] with y hy
      change f (c.val.symm y) • η k (d.val (c.val.symm y)) = _
      rw [(hW hy).2.1, one_smul]
      rfl
    let L : R n →ₗ[ℝ] ℝ :=
      { toFun := η k
        map_add' := fun u v => by
          simp only [η, Pi.add_apply, mul_add, Finset.sum_add_distrib]
          ring
        map_smul' := fun r u => by
          simp only [η, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add, Finset.mul_sum]
          congr 1 <;> exact Finset.sum_congr rfl fun a _ => by ring }
    rw [he.fderiv_eq, fderiv_comp x ((hη k).differentiable (by simp) _) hdiff]
    have hL : HasFDerivAt (η k) L.toContinuousLinearMap ((d.val ∘ c.val.symm) x) :=
      L.toContinuousLinearMap.hasFDerivAt
    rw [hL.fderiv]
    rfl
  let u : R n := fun l => ∑ a, B l a * D (basisVector i) a
  let v : R n := fun l => ∑ a, B l a * D (basisVector j) a
  have hy : d.val (c.val.symm x) ∈ d.val.target := d.val.map_source hs
  have hsplit := square_split hn (hSs _ hy) u v
  have hform : h c x i j = ∑ l, ∑ m, S (d.val (c.val.symm x)) l m * (u l * v m) := by
    rw [hh.1.2.2 c d x hx hs i j]
    have e (a b : Fin n) : h d (d.val (c.val.symm x)) a b =
        ∑ m, (∑ l, B l a * S (d.val (c.val.symm x)) l m) * B m b := by
      have := congrFun (congrFun (hHS (d.val (c.val.symm x))) a) b
      simpa [H, Matrix.mul_apply, Matrix.transpose_apply] using this
    simp only [e, u, v, J, Finset.mul_sum, Finset.sum_mul]
    change ∑ a, ∑ b, ∑ m, ∑ l, D (basisVector i) a * D (basisVector j) b *
      (B l a * S (d.val (c.val.symm x)) l m * B m b) = _
    calc _ = ∑ a, ∑ b, ∑ l, ∑ m, D (basisVector i) a * D (basisVector j) b *
          (B l a * S (d.val (c.val.symm x)) l m * B m b) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
      _ = ∑ a, ∑ l, ∑ b, ∑ m, D (basisVector i) a * D (basisVector j) b *
          (B l a * S (d.val (c.val.symm x)) l m * B m b) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ l, ∑ a, ∑ b, ∑ m, D (basisVector i) a * D (basisVector j) b *
          (B l a * S (d.val (c.val.symm x)) l m * B m b) := Finset.sum_comm
      _ = ∑ l, ∑ a, ∑ m, ∑ b, D (basisVector i) a * D (basisVector j) b *
          (B l a * S (d.val (c.val.symm x)) l m * B m b) :=
        Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ l, ∑ m, ∑ a, ∑ b, D (basisVector i) a * D (basisVector j) b *
          (B l a * S (d.val (c.val.symm x)) l m * B m b) :=
        Finset.sum_congr rfl fun l _ => Finset.sum_comm
      _ = _ := by
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
        ring
  rw [hform, ← hsplit, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Fintype.sum_bool]
  simp only [hd]
  change _ = (1 / (4 * (n : ℝ)) + sign true * ((S (d.val (c.val.symm x)) l m -
    if l = m then 1 else 0) / 4)) * ((u l + sign true * u m) * (v l + sign true * v m)) +
    (1 / (4 * (n : ℝ)) + sign false * ((S (d.val (c.val.symm x)) l m -
    if l = m then 1 else 0) / 4)) * ((u l + sign false * u m) * (v l + sign false * v m))
  simp only [sign, ite_true, Bool.false_eq_true, ite_false]
  ring

variable [CompactSpace M]

theorem primitive (hn : 0 < n) {h : Tensors n M} (hh : Riemannian h) :
    ∃ (K : Type) (_ : Fintype K) (a ψ : K → M → ℝ),
      (∀ k, ContMDiff 𝓘(ℝ, R n) 𝓘(ℝ) ∞ (a k)) ∧ (∀ k, ContMDiff 𝓘(ℝ, R n) 𝓘(ℝ) ∞ (ψ k)) ∧
        same (weighted a ψ) h := by
  classical
  choose W w ψ hp hP using piece hn hh
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover W (fun p => (hP p).opened)
    fun p _ => mem_iUnion.mpr ⟨p, hp p⟩
  obtain ⟨φ, hφ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, R n) isClosed_univ
    (fun p : s => W p) (fun p => (hP p).opened) fun p hp' => by
      obtain ⟨y, hy, h⟩ := mem_iUnion₂.mp (hs hp')
      exact mem_iUnion.mpr ⟨⟨y, hy⟩, h⟩
  let θ : M → ℝ := fun p => ∑ y : s, φ y p ^ 2
  have hθ (p : M) : 0 < θ p := by
    have h1 : ∑ y : s, φ y p = 1 := by
      simpa only [finsum_eq_sum_of_fintype] using φ.sum_eq_one (mem_univ p)
    obtain ⟨y, _, hy⟩ : ∃ y ∈ Finset.univ, φ y p ≠ 0 := by
      by_contra hc
      push Not at hc
      rw [Finset.sum_eq_zero hc] at h1
      exact zero_ne_one h1
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨y, Finset.mem_univ _, by positivity⟩
  have hθs : ContMDiff 𝓘(ℝ, R n) 𝓘(ℝ) ∞ θ :=
    contMDiff_finsetSum fun y _ => (φ y).contMDiff.pow 2
  have hr : ContMDiff 𝓘(ℝ, R n) 𝓘(ℝ) ∞ fun p => (√(θ p))⁻¹ := fun p =>
    ((((Real.contDiffAt_sqrt (hθ p).ne').inv (Real.sqrt_pos.mpr (hθ p)).ne')).contMDiffAt).comp p
      (hθs p)
  let a : s × Term n → M → ℝ := fun k p => φ k.1 p * √(w k.1 k.2 p) * (√(θ p))⁻¹
  have ha (k : s × Term n) : ContMDiff 𝓘(ℝ, R n) 𝓘(ℝ) ∞ (a k) := by
    refine ContMDiff.mul (fun p => ?_) hr
    by_cases h1 : p ∈ tsupport (φ k.1)
    · have hW := hφ k.1 h1
      have h2 : ContMDiffAt 𝓘(ℝ, R n) 𝓘(ℝ) ∞ (w k.1 k.2) p :=
        ((hP k.1).weight k.2).contMDiffAt ((hP k.1).opened.mem_nhds hW)
      exact (φ k.1).contMDiff.contMDiffAt.mul
        (((Real.contDiffAt_sqrt ((hP k.1).pos k.2 p hW).ne').contMDiffAt).comp p h2)
    · have h2 : (fun p => φ k.1 p * √(w k.1 k.2 p)) =ᶠ[𝓝 p] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport (φ k.1)).isOpen_compl.mem_nhds h1] with y hy
        rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
      exact contMDiffAt_const.congr_of_eventuallyEq h2
  refine ⟨s × Term n, inferInstance, a, fun k => ψ k.1 k.2, ha,
    fun k => (hP k.1).smooth k.2, fun c x hx => ?_⟩
  funext i j
  let p := c.val.symm x
  have hk (y : s) : ∑ k : Term n, a (y, k) p ^ 2 *
      (fderiv ℝ (ψ y k ∘ c.val.symm) x (basisVector i) *
        fderiv ℝ (ψ y k ∘ c.val.symm) x (basisVector j)) = φ y p ^ 2 * (θ p)⁻¹ * h c x i j := by
    by_cases h1 : φ y p = 0
    · simp [a, h1]
    · have hW : p ∈ W y := hφ y (subset_tsupport _ h1)
      rw [(hP y).law c x hx hW i j, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have h2 : a (y, k) p ^ 2 = φ y p ^ 2 * (θ p)⁻¹ * w y k p := by
        simp only [a, mul_pow, inv_pow, Real.sq_sqrt ((hP y).pos k p hW).le, Real.sq_sqrt (hθ p).le]
        ring
      rw [h2]
      ring
  change ∑ k : s × Term n, a k p ^ 2 * _ = h c x i j
  rw [Fintype.sum_prod_type, Finset.sum_congr rfl fun y _ => hk y, ← Finset.sum_mul,
    ← Finset.sum_mul]
  change θ p * (θ p)⁻¹ * h c x i j = _
  rw [mul_inv_cancel₀ (hθ p).ne', one_mul]

end Wave3.GlobalEmbedding
