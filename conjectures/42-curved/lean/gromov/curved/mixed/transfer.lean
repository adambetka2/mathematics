module

public import gromov.curved.mixed.tree

@[expose] public section

/-! A single fourth-order direction suffices. Normalize the moving entry before applying the differential shift lemma. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Mixed

variable {K : Type} [Field K] [CharZero K] {B T B' T' : Block K} {v : State K}

def velocity (δ : Derivation ℚ K K) (x : Tree K) : Tree K := fun i j => δ (x i j)

lemma derivative (δ : Derivation ℚ K K)
    (hb : ∀ i j, δ (B i j) = B' i j - B i j)
    (ht : ∀ i j, δ (T i j) = T' i j - T i j) (x : Tree K) :
    δ ∘ (pencil B T x) = pencil B T (velocity δ x) + (pencil B' T' x - pencil B T x) := by
  funext k
  rcases k with ⟨i,j⟩|u|⟨h,p,m,a,b⟩
  · simp [pencil,lhs,velocity]
  · simp [pencil,lhs,velocity,see]
  cases m <;>
    simp only [Function.comp_apply,Pi.add_apply,Pi.sub_apply,pencil,LinearMap.coe_mk,
      AddHom.coe_mk,lhs,step,transport,change,axial,velocity,map_sub,map_add,Derivation.leibniz,
      smul_eq_mul,hb,ht] <;> ring

def weight (c : K) (x : Tree K) : Tree K := fun i j =>
  if j.1 then x i j else c * x i j

omit [CharZero K] in
lemma scale {x : Tree K} (h : pencil B T x = 0) (c : K) :
    pencil B (c • T) (weight c x) = 0 := by
  funext k
  have he := congrFun h k
  rcases k with ⟨i,j⟩|u|⟨h,p,m,a,b⟩
  · exact he
  · change c * _ + c * _ + c * _ = 0
    rw [← mul_add,← mul_add]
    exact mul_eq_zero_of_right _ he
  cases m
  · simp only [pencil,LinearMap.coe_mk,AddHom.coe_mk,lhs,step,transport,change,weight,
      Pi.smul_apply,smul_eq_mul,Pi.zero_apply,ite_false,Bool.false_eq_true,ite_true] at he ⊢
    linear_combination c * he
  exact he

def Separates (B T : Block K) := ∀ x : Tree K, pencil B T x = 0 → x = 0

lemma shift (δ : Derivation ℚ K K)
    (hb : ∀ i j, δ (B i j) = B' i j - B i j)
    (ht : ∀ i j, δ (T i j) = T' i j - T i j)
    (hb' : ∀ i j, δ (B' i j) = 0) (ht' : ∀ i j, δ (T' i j) = 0)
    (h : Separates B' T') : Separates B T := by
  have he (k : ℕ) (g : Key → K) :
      δ ∘ (-((k:K)+1) • g) = -((k:K)+1) • (δ ∘ g) := by
    funext j
    simp [Derivation.leibniz]
  have hm (x : Tree K) : δ ∘ (pencil B' T' x) = pencil B' T' (velocity δ x) := by
    rw [derivative (B' := B') (T' := T') δ (fun i j => by rw [hb',sub_self])
      (fun i j => by rw [ht',sub_self]),sub_self,add_zero]
  exact Quadratic.shift (pencil B T) (pencil B' T') (velocity δ) (fun u => δ ∘ u)
    (by ext; simp) he (derivative δ hb ht) hm h

def Steering (B T : Block K) :=
  (∃ δ : Derivation ℚ K K, ∀ i j, δ (B i j) = sampleB K i j - B i j) ∧
  ∃ d : Derivation ℚ K K, (∀ i j, d (B i j) = 0) ∧ ∀ i j, d (T i j) = sampleT K i j

theorem separate (h : Steering B T) (hv : Hidden B T v) : v = 0 := by
  obtain ⟨⟨δ,hδ⟩,d,hb,ht⟩ := h
  have hs : Separates B (sampleT K) := shift δ hδ
    (fun i j => by simp [sampleT]; split <;> simp)
    (fun i j => by unfold sampleB; split <;> simp)
    (fun i j => by unfold sampleT; split <;> simp) example_injective
  let c := T 0 1
  have hc : d c = 1 := by simp [c,ht,sampleT]
  have hn : c ≠ 0 := fun he => zero_ne_one (α := K) (by rwa [he,map_zero] at hc)
  let D := c • d
  have hr (i j) : D ((c⁻¹ • T) i j) = sampleT K i j - (c⁻¹ • T) i j := by
    change c * d (c⁻¹ * T i j) = _
    have hi := d.leibniz c c⁻¹
    rw [mul_inv_cancel₀ hn,Derivation.map_one_eq_zero,hc,smul_eq_mul,smul_eq_mul,mul_one] at hi
    simp only [Derivation.leibniz,smul_eq_mul,ht,Pi.smul_apply]
    rw [mul_add,mul_inv_cancel_left₀ hn,mul_left_comm c (T i j),eq_neg_of_add_eq_zero_left hi.symm]
    ring
  have hB (i j) : D (B i j) = 0 := by simp [D,hb]
  have hl : Separates B (c⁻¹ • T) := shift D (fun i j => by rw [hB,sub_self]) hr hB
    (fun i j => by unfold sampleT; split <;> simp) hs
  have hu := hl _ (scale (lift_tree hv) c⁻¹)
  funext j
  have ha := congrFun (congrFun hu Quadratic.root) j
  rcases j with ⟨_|_,i,j⟩ <;> simpa [weight,tree,Quadratic.root,hn] using ha

end Gromov.Curved.Conormal.Mixed
end
