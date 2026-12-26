module

public import Gromov.CurvedNonlinear.Remaining.GramFreedom
public import Gromov.CurvedNonlinear.Remaining.BinaryForms

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Frontier

variable {K L : Type} [Field K] [Field L]

namespace Binary

variable [CharZero K] {R T : Binary K}

omit [CharZero K] in
lemma root_value {r : K} (h : r^2 = R.disc) : R.eval (-R.b+r) (2*R.a) = 0 := by
  unfold disc at h
  unfold eval
  linear_combination R.a * h

omit [CharZero K] in
lemma double_root (he : T.disc = 0) {x y : K} (h : T.eval x y = 0) :
    2*T.a*x + T.b*y = 0 := by
  apply eq_zero_of_pow_eq_zero (n := 2)
  unfold disc at he
  unfold eval at h
  linear_combination 4*T.a*h + y^2*he

lemma endpoints {r : K} (h : r^2 = R.disc) (ht : R.disc = 0 → T.disc = 0)
    (hz : ∀ x y, R.eval x y = 0 → T.eval x y = 0) : R.a*T.c = R.c*T.a := by
  by_cases ha : R.a = 0
  · have et : T.a = 0 := by simpa [eval] using hz 1 0 (by simp [eval,ha])
    simp [ha, et]
  have h₁ := hz _ _ (root_value h)
  have h₂ := hz _ _ (root_value (r := -r) (by rwa [neg_sq]))
  have hb : R.a*T.b = R.b*T.a := by
    by_cases hr : r = 0
    · have h₃ := double_root (ht (by rw [← h, hr]; norm_num)) h₁
      rw [hr] at h₃
      apply mul_left_cancel₀ (two_ne_zero (α := K))
      linear_combination h₃
    unfold eval at h₁ h₂
    apply mul_left_cancel₀ (mul_ne_zero (show (4 : K) ≠ 0 by norm_num) hr)
    linear_combination h₁ - h₂
  unfold eval at h₁
  unfold disc at h
  apply mul_left_cancel₀ (mul_ne_zero (show (4 : K) ≠ 0 by norm_num) ha)
  linear_combination h₁ - T.a*h - 2*(-R.b+r)*hb

end Binary

namespace Gram

open Matrix

variable {R S : Mat K}

def bilinear (R : Mat K) (x y : Idx → K) := ∑ i, ∑ j, x i * R i j * y j

def quad (R : Mat K) (x : Idx → K) := bilinear R x x

def pencil (R : Mat K) (x y : Idx → K) : Binary K :=
  ⟨quad R x, bilinear R x y + bilinear R y x, quad R y⟩

lemma pencil_eval (R : Mat K) (x y : Idx → K) (s t : K) :
    (pencil R x y).eval s t = quad R (fun i => s*x i+t*y i) := by
  simp only [pencil, Binary.eval, quad, bilinear, Finset.sum_mul, add_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma pencil_map (σ : K →+* L) (R : Mat K) (x y : Idx → K) :
    (pencil R x y).map σ = pencil (R.map σ) (σ ∘ x) (σ ∘ y) := by
  simp [pencil, Binary.map, quad, bilinear, map_sum]

def Common (R S : Mat K) : Prop :=
  ∀ d : K, ∃ (L : Type) (_ : Field L) (_ : CharZero L) (σ : K →+* L) (r : L),
    r^2 = σ d ∧ ∀ z, quad (R.map σ) z = 0 ↔ quad (S.map σ) z = 0

lemma Common.flip (h : Common R S) : Common S R := by
  intro d
  obtain ⟨L,_,_,σ,r,he,hz⟩ := h d
  exact ⟨L, inferInstance, inferInstance, σ,r,he,fun z => (hz z).symm⟩

lemma Common.oriented (h : Common R S) (x y : Idx → K)
    (hd : (pencil R x y).disc = 0 → (pencil S x y).disc = 0) :
    quad R x * quad S y = quad R y * quad S x := by
  obtain ⟨L,_,_,σ,r,he,hz⟩ := h (pencil R x y).disc
  have hr : r^2 = ((pencil R x y).map σ).disc := by rw [Binary.disc_map,he]
  have ht : ((pencil R x y).map σ).disc = 0 → ((pencil S x y).map σ).disc = 0 := by
    rw [Binary.disc_map, Binary.disc_map, map_eq_zero, map_eq_zero]
    exact hd
  have hw := Binary.endpoints hr ht (by
    intro s t
    rw [pencil_map, pencil_map, pencil_eval, pencil_eval]
    exact (hz _).mp)
  apply σ.injective
  rw [map_mul,map_mul]
  exact hw

lemma Common.products (h : Common R S) (x y : Idx → K) :
    quad R x * quad S y = quad R y * quad S x := by
  by_cases ht : (pencil S x y).disc = 0
  · exact h.oriented x y (fun _ => ht)
  simpa only [mul_comm] using (h.flip.oriented x y (fun he => (ht he).elim)).symm


lemma quad_map (σ : K →+* L) (R : Mat K) (x : Idx → K) :
    quad (R.map σ) (σ ∘ x) = σ (quad R x) := by
  simp [quad, bilinear, map_sum]

lemma Common.vanish (h : Common R S) (x : Idx → K) (he : quad R x = 0) : quad S x = 0 := by
  obtain ⟨L,_,_,σ,r,_,hz⟩ := h 0
  have hh := hz (σ ∘ x)
  rw [quad_map, quad_map, map_eq_zero, map_eq_zero] at hh
  exact hh.mp he

lemma cross_terms (R : Mat K) (i j : Idx) :
    quad R (Pi.single i 1 + Pi.single j 1) =
    R i i + (R i j + R j i) + R j j := by
  have he := pencil_eval R (Pi.single i 1) (Pi.single j 1) 1 1
  simp only [pencil, Binary.eval, one_mul, one_pow, mul_one, quad, bilinear, Pi.single_apply,
    ite_mul, mul_ite, mul_zero, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte] at he
  simpa only [quad, bilinear, Pi.add_apply, Pi.single_apply] using he.symm

lemma quad_single (R : Mat K) (i : Idx) : quad R (Pi.single i 1) = R i i := by
  simp [quad, bilinear, Pi.single_apply, ite_mul, mul_ite]

lemma Common.scale (h : Common R S) : ∃ t, ∀ x, quad S x = t * quad R x := by
  by_cases h₀ : ∃ x, quad R x ≠ 0
  · obtain ⟨x,hx⟩ := h₀
    refine ⟨quad S x / quad R x,fun y => ?_⟩
    rw [div_mul_eq_mul_div, eq_div_iff hx, mul_comm, h.products, mul_comm]
  push Not at h₀
  exact ⟨0,fun x => by rw [zero_mul]; exact h.vanish _ (h₀ x)⟩

lemma Common.proportional [CharZero K] (h : Common R S) (hr : R.IsSymm) (hs : S.IsSymm) :
    ∃ t : K, S = t • R := by
  obtain ⟨t, ht⟩ := h.scale
  have hd (i : Idx) : S i i = t * R i i := by
    simpa only [quad_single] using ht (Pi.single i 1)
  refine ⟨t, ?_⟩
  ext i j
  have he := ht (Pi.single i 1 + Pi.single j 1)
  rw [cross_terms, cross_terms, show R j i = R i j from hr.apply i j,
    show S j i = S i j from hs.apply i j, hd,hd] at he
  rw [Matrix.smul_apply, smul_eq_mul]
  apply mul_left_cancel₀ (two_ne_zero (α := K))
  linear_combination he

theorem Common.scalar [CharZero K] {Q : Mat K} (h : Common S.adjugate (gram Q))
    (hs : S.IsSymm) : ∃ c : K, S * gram Q = c • (1 : Mat K) := by
  have hg : (gram Q).IsSymm := Matrix.ext (fun i j => symmetric _ j i)
  obtain ⟨t, ht⟩ := h.proportional hs.adjugate hg
  exact ⟨t*S.det, by rw [ht, Matrix.mul_smul, Matrix.mul_adjugate, smul_smul]⟩

end Gromov.CurvedNonlinear.Frontier.Gram
end
