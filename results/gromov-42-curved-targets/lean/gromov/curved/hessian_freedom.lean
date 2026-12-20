module

public import gromov.curved.null_test
public import gromov.orbit

@[expose] public section

/-! A rank-one perturbation of a single ambient Hessian at a first-order constraint. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Poly
open Gromov.Universal Gromov.Jets Gromov.Curved.Adjoint MvPolynomial

variable {n q k : ℕ}

open Gromov.TwoJet
variable {L : Type} [Field L] [Algebra ℝ L] {a : ℕ} {J : Perturbation n q}

lemma prescribed_layer (p : Point n q L) (free : FreeAt p (a+1))
    (w : Index n q → L) :
    ∃ δ : Derivation ℝ L L, Fixed p a δ ∧
      ∀ t, deg t.2 = a+1 → δ (p (X t)) = w t := by
  let S := (indices n q (a+1)).filter (fun t => deg t.2 = a+1)
  choose D hD using fun j : ↥S => free j.val (Finset.mem_filter.mp j.property).2
  let δ := ∑ j : ↥S, w j.val • D j
  have eval (t : Index n q) (ht : t ∈ indices n q (a+1)) :
      δ (p (X t)) = ∑ j : ↥S, w j.val * (if t = j.val then 1 else 0) := by
    change dEval (p (X t)) δ = _
    rw [show δ = ∑ j : ↥S, w j.val • D j from rfl, map_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [map_smul,smul_eq_mul,← hD j _ ht]; rfl
  refine ⟨δ,?_,?_⟩
  · intro t ht
    have hh := included.mp ht
    rw [eval t (included.mpr (hh.trans (Nat.le_succ _)))]
    refine Finset.sum_eq_zero fun j _ => ?_
    have ne : t ≠ j.val := by
      intro he
      rw [he,(Finset.mem_filter.mp j.property).2] at hh
      omega
    simp [ne]
  · intro t ht
    have hm : t ∈ indices n q (a+1) := included.mpr ht.le
    let j : ↥S := ⟨t,Finset.mem_filter.mpr ⟨hm,ht⟩⟩
    rw [eval t hm, Finset.sum_eq_single j]
    · simp [j]
    · intro b _ hb
      have ne : t ≠ b.val := fun e => hb (Subtype.ext e.symm)
      simp [ne]
    · simp

lemma hessian_freedom (p : Point n q L) (free : FreeAt p 2)
    (r : Fin q) (u : Vec L n) :
    ∃ δ : Derivation ℝ L L, Fixed p 1 δ ∧
      ∀ b i j, δ (p (X (b,unitMI j + unitMI i))) = if b = r then u i * u j else 0 := by
  classical
  let w (t : Index n q) :=
    if h : ∃ s : SymSlot n, t.2 = pairIndex s then
      if t.1 = r then (square L u).1 h.choose else 0
    else 0
  obtain ⟨δ,hd,hδ⟩ := prescribed_layer (a := 1) p free w
  refine ⟨δ,hd,fun b i j => ?_⟩
  have he : ∃ s : SymSlot n, unitMI j + unitMI i = pairIndex s :=
    ⟨Sym2.mk i j,(double_slot i j _).mpr rfl⟩
  have eq := (double_slot i j _).mp he.choose_spec
  rw [hδ _ (by simp [deg_step,single_deg])]
  unfold w
  rw [dite_eq_left he,← eq]
  simp [square,embed]

def column (p : Point n q L) (f : RingX n q) (r : Fin q) : Vec L n :=
  fun i => p (pderiv (r,unitMI i) f)

lemma hessian_gradient (p : Point n q L) {f : RingX n q}
    (hf : f ∈ subringOf (indices n q 1)) (δ : Derivation ℝ L L) (hd : Fixed p 1 δ)
    (r : Fin q) (u : Vec L n)
    (he : ∀ b i j, δ (p (X (b,unitMI j + unitMI i))) = if b = r then u i * u j else 0)
    (i : Fin n) : δ (gradient p f i) = u i * line (column p f r) u := by
  unfold gradient column
  rw [subringOf,supported_eq_adjoin_X] at hf
  induction hf using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨⟨b,t⟩,ht,rfl⟩ := hz
    rw [total_X]
    have hh : deg t ≤ 1 := included.mp ht
    by_cases h : t = 0
    · subst t
      rw [hd _ (included.mpr (by simp [single_deg]))]
      have ne (j : Fin n) : (0 : MI n) ≠ unitMI j := fun e => by
        have h₀ := single_deg j
        rw [← e] at h₀
        simp [deg] at h₀
      simp [line,pderiv_X,ne]
    obtain ⟨j,rfl⟩ := first_index t ⟨h,hh⟩
    rw [he]
    by_cases hb : b = r <;> simp [line,pderiv_X,Pi.single_apply,hb,Universal.unit_inj]
  | algebraMap a => simp [line]
  | add x y _ _ hx hy => simp [line,map_add, hx,hy,mul_add,Finset.sum_add_distrib]
  | mul x y hx hy dx dy =>
    have ex := fixed p δ hd hx
    have ey := fixed p δ hd hy
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, ex, ey, dx, dy,
      mul_zero, add_zero, line, LinearMap.coe_mk, AddHom.coe_mk, mul_add,
      Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring

lemma hessian_rank (h : Lower J) (p : Point n q L)
    (δ : Derivation ℝ L L) (hd : Fixed p 1 δ) (r : Fin q) (u : Vec L n)
    (he : ∀ b i j, δ (p (X (b,unitMI j + unitMI i))) = if b = r then u i * u j else 0)
    (v : Pair L n) :
    vary (twoJet (tilt J p)) δ v = line (symbol L L n v u) u • Pi.single r 1 := by
  ext b
  have low (j : Fin n) : δ (p (X (b,unitMI j))) = 0 := hd _ (included.mpr (single_deg j).le)
  rw [vary_at]
  simp only [fixed_hess h p le_rfl hd,he,low,zero_mul,Finset.sum_const_zero,add_zero]
  by_cases hb : b = r <;>
    simp [hb,line,symbol,Finset.mul_sum,mul_assoc]

end Gromov.Curved.Poly
end
