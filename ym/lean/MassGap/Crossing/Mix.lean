module

public import MassGap.Crossing.Packets
public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Real Filter Topology
namespace YMMassGap.Crossing

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
  {N J V B : LinearMap.BilinForm ℝ E}

def Blocks (B : LinearMap.BilinForm ℝ E) (n : ℕ) : Prop :=
  ∃ x : Fin n → E, (∀ i, 0 < B (x i) (x i)) ∧ ∀ i j, i ≠ j → B (x i) (x j) = 0

theorem escape {n : ℕ} (C : E →ₗ[ℝ] (Fin n → ℝ)) (h : Blocks B (n+1)) :
    ∃ x, C x = 0 ∧ 0 < B x x := by
  obtain ⟨x,hp,ho⟩ := h
  have hd : ¬ LinearIndependent ℝ (fun i => C (x i)) := by
    intro hl
    have hc := hl.fintype_card_le_finrank
    simp at hc
  rw [Fintype.linearIndependent_iff] at hd
  push Not at hd
  obtain ⟨v,hv,i,hi⟩ := hd
  refine ⟨∑ j, v j • x j,by simpa only [map_sum,map_smul] using hv,?_⟩
  have he : B (∑ j, v j • x j) (∑ j, v j • x j) =
      ∑ j, (v j)^2*B (x j) (x j) := by
    rw [map_sum B,LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_sum, Finset.sum_eq_single j]
    · simp [LinearMap.smul_apply,pow_two,mul_assoc]
    · intro k _ hkj
      simp [ho j k hkj.symm]
    · simp
  rw [he]
  exact Finset.sum_pos' (fun j _ => mul_nonneg (sq_nonneg _) (hp j).le)
    ⟨i,Finset.mem_univ _,mul_pos (sq_pos_of_ne_zero hi) (hp i)⟩

theorem expand (B : LinearMap.BilinForm ℝ E) (sym : B.IsSymm)
    (x y : E) (r : ℝ) :
    B (x+r • y) (x+r • y) = B x x+2*r*B x y+r^2*B y y := by
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,sym.eq y x]
  ring

theorem crossing {x y : E} (sym : V.IsSymm) (hx : V x x < 0) (hy : 0 < V y y) :
    ∃ u v : ℝ, u < 0 ∧ 0 < v ∧
      V (x+u • y) (x+u • y) = 0 ∧ V (x+v • y) (x+v • y) = 0 ∧
      V (x+u • y) y < 0 ∧ 0 < V (x+v • y) y := by
  let d := V x y^2 - V x x * V y y
  have hd : V x y^2 < d := by
    unfold d
    linarith only [mul_neg_of_neg_of_pos hx hy]
  have hd₀ := lt_of_le_of_lt (sq_nonneg _) hd
  have ha := Real.sqrt_lt_sqrt (sq_nonneg _) hd
  rw [sqrt_sq_eq_abs] at ha
  obtain ⟨h₁,h₂⟩ := abs_lt.mp ha
  refine ⟨(-V x y-√d)/V y y,(-V x y+√d)/V y y,
    div_neg_of_neg_of_pos (by linarith) hy, div_pos (by linarith) hy,?_⟩
  have hk := Real.sq_sqrt hd₀.le
  rw [expand V sym,expand V sym]
  simp only [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,
    div_mul_cancel₀ _ hy.ne']
  refine ⟨?_,?_,by linarith,by linarith⟩ <;> field_simp <;>
    linarith only [show (√d)^2 = V x y^2-V x x*V y y from hk]

theorem constrained {n : ℕ} (C : E →ₗ[ℝ] (Fin n → ℝ)) (sym : V.IsSymm)
    (hp : Blocks V (n+1)) (hn : Blocks (-V) (n+1)) :
    ∃ x y, C x = 0 ∧ C y = 0 ∧ V x x = 0 ∧ 0 < V x y ∧ x ≠ 0 := by
  obtain ⟨y,hcy,hy⟩ := escape C hp
  obtain ⟨z,hcz,hz⟩ := escape C hn
  have hz' : V z z < 0 := by simpa using hz
  obtain ⟨_,v,_,_,_,hv,_,hx⟩ := crossing sym hz' hy
  refine ⟨z+v • y,y,by simp [hcz,hcy],hcy,hv,hx,?_⟩
  intro he
  rw [he] at hx
  simp at hx

theorem repair (hn : N.IsSymm) (hj : J.IsSymm) (hv : V.IsSymm)
    (pos : ∀ z, 0 ≤ N z z) (cost : ∀ z, 0 ≤ J z z) {r : ℝ} (hr : 0 < r)
    (blocks : Blocks (V-r • J) 4) {x : E} (hx : V x x < 0) :
    ∃ z, V z z = 0 ∧ N x x ≤ N z z ∧ J z z ≤ J x x - V x x/r := by
  let C : E →ₗ[ℝ] (Fin 3 → ℝ) := LinearMap.pi ![N x,J x,V x]
  obtain ⟨y,hc,hy⟩ := escape C blocks
  have hy₀ : N x y = 0 := congrFun hc 0
  have hy₁ : J x y = 0 := congrFun hc 1
  have hy₂ : V x y = 0 := congrFun hc 2
  have hq : r * J y y < V y y := by
    simpa [sub_pos] using hy
  have hyy := lt_of_le_of_lt (mul_nonneg hr.le (cost y)) hq
  let u := √(-V x x/V y y)
  have he : u^2*V y y = -V x x := by
    rw [show u^2 = -V x x/V y y from sq_sqrt (div_pos (neg_pos.mpr hx) hyy).le]
    exact div_mul_cancel₀ _ hyy.ne'
  refine ⟨x+u • y,?_,?_,?_⟩
  · rw [expand V hv,hy₂]
    linarith only [he]
  · rw [expand N hn,hy₀]
    linarith only [mul_nonneg (sq_nonneg u) (pos y)]
  · rw [expand J hj,hy₁,le_sub_comm,div_le_iff₀ hr]
    linarith only [he,mul_le_mul_of_nonneg_left hq.le (sq_nonneg u)]

end YMMassGap.Crossing
