module
public import wave3.formal_realizations.statement

@[expose] public section
noncomputable section
namespace Wave3.Formal
open HigherOrderPDE HigherOrderPDE.Waring HigherOrderPDE.Waring.Exact
open Gromov.Targets Wave3.Representations Wave3.Sections Matrix
variable {X I J : Type} [TopologicalSpace X] {n p : ℕ} [Fintype I] [Fintype J] [DecidableEq J]

def coeff (A : Matrix J I ℝ) (b : J → ℝ) := Aᵀ *ᵥ ((A * Aᵀ)⁻¹ *ᵥ b)

theorem gram {A : Matrix J I ℝ} (h : Function.Surjective A.mulVec) :
    IsUnit (A * Aᵀ).det := by
  rw [← isUnit_iff_isUnit_det,← mulVec_surjective_iff_isUnit,
    mulVec_surjective_iff_rank_eq_card]
  simpa using (rank_transpose_mul_self Aᵀ).trans
    ((rank_transpose A).trans (mulVec_surjective_iff_rank_eq_card.mp h))

theorem solve {A : Matrix J I ℝ} (h : Function.Surjective A.mulVec) (b : J → ℝ) :
    A *ᵥ coeff A b = b := by
  rw [coeff,mulVec_mulVec,mulVec_mulVec,mul_nonsing_inv _ (gram h),one_mulVec]

theorem orth (A : Matrix J I ℝ) (b : J → ℝ) (u : I → ℝ) (h : A *ᵥ u = 0) :
    u ⬝ᵥ coeff A b = 0 := by
  rw [coeff,dotProduct_mulVec,vecMul_transpose,h,zero_dotProduct]

theorem invariant {A B : Matrix J I ℝ} {a b : J → ℝ}
    (hA : Function.Surjective A.mulVec) (hB : Function.Surjective B.mulVec)
    (e : ∀ c, A *ᵥ c = a ↔ B *ᵥ c = b) : coeff A a = coeff B b := by
  apply sub_eq_zero.mp
  apply dotProduct_self_eq_zero.mp
  have ha := solve hA a
  have hb := solve hB b
  rw [dotProduct_sub,orth A a _ (by rw [mulVec_sub,ha,(e _).mpr hb,sub_self]),
    orth B b _ (by rw [mulVec_sub,(e _).mp ha,hb,sub_self]),sub_self]

theorem contCoeff {A : X → Matrix J I ℝ} {b : X → J → ℝ}
    (hA : Continuous A) (hb : Continuous b) (h : ∀ x, Function.Surjective (A x).mulVec) :
    Continuous (fun x => coeff (A x) (b x)) := by
  apply hA.matrix_transpose.matrix_mulVec
  refine Continuous.matrix_mulVec ?_ hb
  apply continuous_iff_continuousAt.mpr
  intro x
  apply (continuousAt_matrix_inv _ ?_).comp (hA.matrix_mul hA.matrix_transpose).continuousAt
  rw [Ring.inverse_eq_inv']
  exact continuousAt_inv₀ (gram (h x)).ne_zero

def root (p : ℕ) (x : ℝ) :=
  (max x 0) ^ ((p:ℝ)⁻¹) - (max (-x) 0) ^ ((p:ℝ)⁻¹)

theorem contRoot (p : ℕ) : Continuous (root p) := by
  have h : Continuous (fun x : ℝ => x ^ ((p:ℝ)⁻¹)) := Real.continuous_rpow_const
  exact (h.comp (continuous_id.max continuous_const)).sub
    (h.comp (continuous_id.neg.max continuous_const))

theorem root_pow (hp : Odd p) (x : ℝ) : root p x ^ p = x := by
  have hn : p ≠ 0 := by obtain ⟨k,hk⟩ := hp; omega
  have zero : (0 : ℝ) ^ ((p:ℝ)⁻¹) = 0 := Real.zero_rpow (by positivity)
  unfold root
  rcases le_total 0 x with hx|hx
  · rw [max_eq_left hx,max_eq_right (neg_nonpos.mpr hx),zero,sub_zero,
      Real.rpow_inv_natCast_pow hx hn]
  · rw [max_eq_right hx,max_eq_left (neg_nonneg.mpr hx),zero,zero_sub,hp.neg_pow,
      Real.rpow_inv_natCast_pow (neg_nonneg.mpr hx) hn,neg_neg]

theorem gromov24 (hp : Odd p) (G : Gluing X n) {σ : X → Slots n p}
    (hσ : Continuous σ) (I : Type) [Fintype I] : SpanningRealization G σ I := by
  classical
  intro V hV hg hs
  let A := fun x => powers p (V x)
  have hc : Continuous A := by
    apply continuous_matrix
    intro s i
    change Continuous (fun x => ∏ j, V x i (repT s j))
    fun_prop
  let c := fun x => coeff (A x) (σ x)
  have h : Continuous c := contCoeff hc hσ hs
  let B := fun x i => root p (c x i) • V x i
  have hB : Continuous B := continuous_pi fun i =>
    ((contRoot p).comp ((continuous_apply i).comp h)).smul ((continuous_apply i).comp hV)
  refine ⟨⟨⟨B,hB⟩,fun x => ⟨?_,by simp⟩,?_⟩⟩
  · change tensor p (B x) = σ x
    funext s
    simp only [tensor,B,scale_row,root_pow hp]
    simpa only [mulVec,dotProduct,powers,Matrix.of_apply,mul_comm,c,A] using
      congrFun (solve (hs x) (σ x)) s
  · intro x y T hxy i
    obtain ⟨hv,he⟩ := hg x y T hxy
    have e : c x = c y := invariant (hs x) (hs y) he
    change T (root p (c x i) • V x i) = root p (c y i) • V y i
    rw [map_smul,e,hv]

theorem trivial (hn : 0 < n) (hp : Odd p) {σ : X → Slots n p}
    (hσ : Continuous σ) : TrivialRealization σ := by
  obtain ⟨F⟩ := frame_exists hn p
  apply gromov24 hp _ hσ _ (fun _ => F.vector) continuous_const
  · intro _ _ _ h
    contradiction
  · intro x b
    refine ⟨F.read b,?_⟩
    funext s
    simpa only [powers,Matrix.of_apply,mulVec,dotProduct,mul_comm] using F.expand b s
end Wave3.Formal
