module

public import gromov.rigidity.geometry

@[expose] public section

/-! The intersection of the symmetric product spaces along three normalized distinct directions is zero. Recurrence removes all auxiliary terms. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Rigidity
open Gromov.Jets

open Gromov.Theory Matrix
variable {n q : ℕ} {K : Type} [Field K] [CharZero K]
    {F : Frame n K} {x y : Theory.Stream n q K}
    {ξ : Fin n → K}

lemma two_lines {η u v : Space n K} {a : Fin n} (ha : ξ a = 1) (ha' : η a = 1) (hne : ξ ≠ η)
    (h : sym ξ u = sym η v) : u = u a • η := by
  have he (i j) := congrFun h (.inr (Sym2.mk i j))
  simp only [sym_pair] at he
  have hh : u a = v a := by
    have := he a a
    rw [ha,ha'] at this
    linear_combination this / 2
  have hz (j) : v j = u j + (ξ j - η j) * u a := by
    have := he a j
    rw [ha,ha',← hh] at this
    linear_combination -this
  apply sub_eq_zero.mp
  apply sym_zero (sub_ne_zero.mpr hne)
  intro i j
  have := he i j
  rw [hz i,hz j] at this
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  linear_combination this

lemma three_lines {η θ u v w : Space n K} {a : Fin n} (ha : ξ a = 1) (ha' : η a = 1)
    (ha'' : θ a = 1) (hne : ξ ≠ η) (hne' : ξ ≠ θ) (hne'' : η ≠ θ)
    (h : sym ξ u = sym η v) (h' : sym ξ u = sym θ w) : sym ξ u = 0 := by
  have hu := two_lines ha ha' hne h
  have hv := two_lines ha ha'' hne' h'
  have hz : u a = 0 := by
    by_contra ht
    exact hne'' (smul_right_injective _ ht (hu.symm.trans hv))
  rw [hu,hz,zero_smul,map_zero]

def ray (K : Type) [Field K] (a b : Fin n) (t : ℕ) : Space n K :=
  fun i => if i = a then 1 else if i = b then (t:K) else 0

lemma ray_fixed (a b : Fin n) (t : ℕ) : Fixed (ray K a b t) := by
  intro δ i
  simp only [ray]
  split_ifs <;> simp

lemma ray_ne (a b : Fin n) (t : ℕ) : ray K a b t ≠ 0 := by
  intro he
  simpa [ray] using congrFun he a

lemma ray_inj {a b : Fin n} (hab : a ≠ b) : Function.Injective (ray K a b) := by
  intro u v h
  simpa [ray,Ne.symm hab] using congrFun h b

lemma intersect (hn : 2 ≤ n) (hq : q < slots n) (hm : Mobile x)
    {Y : Index n → K}
    (h : ∀ ξ : Space n K, Fixed ξ → ξ ≠ 0 → ∃ z w, Y = block x *ᵥ z + sym ξ w) :
    ∃ z, Y = block x *ᵥ z := by
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  let e := ray K a b
  have he : Function.Injective e := ray_inj (by simp [a,b])
  have ha (t) : e t a = 1 := by simp [e,ray]
  obtain ⟨z,hz⟩ := repeated (gap hq) (hm.movable (order_inj _)) (fun t => sym (e t))
    (fun t => sym_constant (ray_fixed a b t)) (fun t => h _ (ray_fixed a b t) (ray_ne a b t))
  obtain ⟨i,⟨u,hu⟩⟩ := hz.nonempty
  obtain ⟨j,⟨v,hv⟩,hij⟩ := hz.exists_gt i
  obtain ⟨k,⟨w,hw⟩,hjk⟩ := hz.exists_gt j
  have heq := three_lines (ha i) (ha j) (ha k) (he.ne hij.ne)
    (he.ne (hij.trans hjk).ne) (he.ne hjk.ne) (add_left_cancel (hu.symm.trans hv))
      (add_left_cancel (hu.symm.trans hw))
  exact ⟨z,by rw [hu,heq,add_zero]; rfl⟩

end Gromov.Rigidity
end
