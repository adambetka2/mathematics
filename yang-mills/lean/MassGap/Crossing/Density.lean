module

public import MassGap.Crossing.Flow

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Real Filter Topology YMMassGap.Response
open scoped RealInnerProductSpace
namespace YMMassGap.Crossing

variable {E H : Type*} [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {N V : LinearMap.BilinForm ℝ E} {i : E →ₗ[ℝ] H}

structure Rich (i : E →ₗ[ℝ] H) (N V : LinearMap.BilinForm ℝ E) : Prop where
  gram : ∀ x, N x x = ‖i x‖^2
  sym : V.IsSymm
  plus : ∀ K : ℝ, 0 < K → Blocks (V-K • N) 2
  minus : ∀ K : ℝ, 0 < K → Blocks (-V-K • N) 2

def zeros (i : E →ₗ[ℝ] H) (V : LinearMap.BilinForm ℝ E) : Set H :=
  {z | ∃ x, V x x = 0 ∧ i x = z}

theorem close_negative (gram : ∀ x, N x x = ‖i x‖^2) (sym : V.IsSymm)
    (plus : ∀ K : ℝ, 0 < K → Blocks (V-K • N) 2)
    {x : E} (hx : V x x < 0) {ε : ℝ} (he : 0 < ε) :
    ∃ z, V z z = 0 ∧ dist (i x) (i z) < ε := by
  let K := -V x x/ε^2
  have hk : 0 < K := div_pos (neg_pos.mpr hx) (pow_pos he 2)
  let C : E →ₗ[ℝ] (Fin 1 → ℝ) := LinearMap.pi ![V x]
  obtain ⟨y,hc,hy⟩ := escape C (plus K hk)
  have hc' : V x y = 0 := congrFun hc 0
  have ht : K*‖i y‖^2 < V y y := by simpa [sub_pos,gram] using hy
  have hv := (mul_nonneg hk.le (sq_nonneg _)).trans_lt ht
  let u := √(-V x x/V y y)
  have hu : 0 < -V x x / V y y := div_pos (neg_pos.mpr hx) hv
  have hs : u^2*V y y = -V x x := by
    rw [show u^2 = -V x x/V y y from sq_sqrt hu.le]
    exact div_mul_cancel₀ _ hv.ne'
  refine ⟨x+u • y,?_,?_⟩
  · rw [expand V sym,hc']
    linarith only [hs]
  · rw [dist_eq_norm,map_add,map_smul,sub_add_cancel_left,norm_neg,norm_smul,Real.norm_eq_abs]
    have heq : K*ε^2 = -V x x := div_mul_cancel₀ _ (pow_pos he 2).ne'
    have h₀ : 0 < u^2 := pow_pos (sqrt_pos.mpr hu) 2
    have hlt : (|u| * ‖i y‖)^2 < ε^2 := by
      rw [mul_pow,sq_abs]
      apply lt_of_mul_lt_mul_left _ hk.le
      linarith only [hs,heq,mul_lt_mul_of_pos_left ht h₀]
    exact lt_of_pow_lt_pow_left₀ 2 he.le hlt

theorem same_closure (P : Rich i N V) : closure (zeros i V) = closure (range i) := by
  apply Set.Subset.antisymm
  · apply closure_mono
    rintro z ⟨x,_,hx⟩
    exact ⟨x,hx⟩
  · apply closure_minimal _ isClosed_closure
    rintro _ ⟨x,rfl⟩
    rw [Metric.mem_closure_iff]
    intro ε he
    rcases lt_trichotomy (V x x) 0 with hn | hz | hp
    · obtain ⟨z,ha,hb⟩ := close_negative P.gram P.sym P.plus hn he
      exact ⟨i z,⟨z,ha,rfl⟩,hb⟩
    · exact ⟨i x,⟨x,hz,rfl⟩,by simpa⟩
    · have hsym : (-V).IsSymm := by
        constructor
        intro a b
        simp only [LinearMap.neg_apply,P.sym.eq a b]
      obtain ⟨z,ha,hb⟩ := close_negative P.gram hsym P.minus (x:=x) (by simpa using hp) he
      exact ⟨i z,⟨z,by simpa using ha,rfl⟩,hb⟩

theorem prediction_test (P : Rich i N V) {Ω : H}
    (dense : closure (range i) = {x | ⟪x,Ω⟫ = 0}) (T : H →L[ℝ] H) (η : ℝ) :
    (∀ x u, V x x = 0 → ⟪u,Ω⟫ = 0 → η * ‖i x‖^2 ≤ loss T (i x) u) ↔
      Response.Floor T Ω η := by
  constructor
  · intro test x u hx hu
    have hcl : IsClosed {z : H | η * ‖z‖^2 ≤ loss T z u} := by
      apply isClosed_le
      · fun_prop
      · unfold loss
        fun_prop
    have hh : zeros i V ⊆ {z : H | η * ‖z‖^2 ≤ loss T z u} := by
      rintro _ ⟨z,hz,rfl⟩
      exact test z u hz hu
    have hem := closure_minimal hh hcl
    rw [same_closure P,dense] at hem
    exact hem hx
  · intro f x u _ hu
    apply f _ _ _ hu
    change i x ∈ {x | ⟪x,Ω⟫ = 0}
    rw [← dense]
    exact subset_closure (mem_range_self x)

theorem gap_test (S : ContinuousOSSystem) {j : E →ₗ[ℝ] OSContHilbert S}
    (P : Rich j N V) (dense : closure (range j) = {x | ⟪x,osContVac S⟫ = 0})
    {m h : ℝ} (hm : 0 < m) (hh : 0 < h) :
    (∀ x u, V x x = 0 → ⟪u,osContVac S⟫ = 0 →
      fraction (exp (-m*h)) * ‖j x‖^2 ≤ loss (osContSemigroup S h) (j x) u) ↔
      HasContinuousGap (osContSemigroup S) (osContVac S) m :=
  (prediction_test P dense _ _).trans (physical_iff S hm hh)

end YMMassGap.Crossing
