module

public import gromov.shift
public import gromov.universal_component

@[expose] public section

/-! Producing the required direction in the actual differential field.
A free layer means the independent coordinate variations of that layer
are induced by field derivations. The base is the real coefficient field. -/

set_option autoImplicit false
noncomputable section

open Gromov.Jets Gromov.TwoJet MvPolynomial

namespace Gromov.Universal

variable {K : Type*} [Field K] [Algebra ℝ K] {n q a : ℕ}

abbrev Point (n q : ℕ) (K : Type*) [Field K] [Algebra ℝ K] := RingX n q →ₐ[ℝ] K

def fixes (p : Point n q K) (a : ℕ) (δ : Derivation ℝ K K) :=
  ∀ t ∈ level n q a, δ (p (X t)) = 0

def freeLayer (p : Point n q K) (a : ℕ) :=
  ∀ j ∈ level n q (a+1), deg j.2 = a+1 → ∃ δ : Derivation ℝ K K,
    ∀ t ∈ level n q (a+1), δ (p (X t)) = if t = j then 1 else 0

def gradient (p : Point n q K) (f : RingX n q) : Vec K n :=
  fun i => p (total q i f)

lemma fixed_coeff (p : Point n q K) (δ : Derivation ℝ K K) (hd : fixes p a δ)
    {f : RingX n q} (hf : f ∈ coeffs n q a) : δ (p f) = 0 := by
  unfold coeffs at hf
  induction hf using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨t,h,rfl⟩ := hz
    exact hd t (mem_level.mpr h)
  | algebraMap r => simp
  | add x y _ _ hx hy => simp [hx,hy]
  | mul x y _ _ hx hy => simp [Derivation.leibniz,hx,hy]

lemma gradient_chain (p : Point n q K) (δ : Derivation ℝ K K) (hd : fixes p a δ)
    {f : RingX n q} (hf : f ∈ coeffs n q a) (i : Fin n) :
    δ (gradient p f i) = ∑ t ∈ level n q a, p (pderiv t f) * δ (p (X (shift i t))) := by
  unfold gradient
  unfold coeffs at hf
  induction hf using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨⟨r,b⟩,h,rfl⟩ := hz
    rw [total_X, Finset.sum_eq_single_of_mem (r,b) (mem_level.mpr h)]
    · simp [shift]
    · intro t _ ht
      rw [pderiv_X_of_ne (Ne.symm ht),map_zero,zero_mul]
  | algebraMap r => simp
  | add x y _ _ hx hy => simp [hx,hy,add_mul,Finset.sum_add_distrib]
  | mul x y hx hy dx dy =>
    have ex := fixed_coeff p δ hd hx
    have ey := fixed_coeff p δ hd hy
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, ex, ey, dx, dy,
      mul_zero, add_zero, add_mul, Finset.sum_add_distrib, Finset.mul_sum,mul_assoc]

def dEval (z : K) : Derivation ℝ K K →ₗ[K] K where
  toFun := fun δ => δ z
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem motion (p : Point n q K) (free : freeLayer p a)
    {f : RingX n q} (hf : f ∈ coeffs n q a) (u : Index n q)
    (hu : u ∈ level n q a) (ha : deg u.2 = a) (hw : p (pderiv u f) ≠ 0)
    (x : Vec K n) : ∃ δ : Derivation ℝ K K, fixes p a δ ∧
        ∀ i, δ (gradient p f i) = x i := by
  let w (t : Index n q) := p (pderiv t f)
  obtain ⟨b,hb,hba,_,hs⟩ := shift_onto w u hu ha hw
  obtain ⟨c,hc⟩ := hs x
  have hc' (i : Fin n) :
      ∑ j, c j * effect a w (shift j b) i = x i := by
    simpa [Fintype.linearCombination_apply,Finset.sum_apply] using congrFun hc i
  have hd (j : Fin n) : deg (shift j b).2 = a+1 := by simp [shift,deg_step,hba]
  choose D hD using fun j => free (shift j b) (shift_mem hb j) (hd j)
  have old (j : Fin n) : fixes p a (D j) := by
    intro t ht
    obtain ⟨hn,hb'⟩ := mem_level.mp ht
    have ne : t ≠ shift j b := by
      intro he
      rw [he,hd] at hb'
      omega
    rw [hD j t (mem_level.mpr ⟨hn,hb'.trans (Nat.le_succ _)⟩)]
    simp [ne]
  have hg (j i : Fin n) : D j (gradient p f i) = effect a w (shift j b) i := by
    rw [gradient_chain p (D j) (old j) hf i]
    exact Finset.sum_congr rfl fun t ht => by rw [hD j _ (shift_mem ht i)]
  let δ := ∑ j, c j • D j
  have ev (z : K) : δ z = ∑ j, c j * D j z := by
    change dEval z δ = _
    rw [show δ = ∑ j, c j • D j from rfl, map_sum]
    exact Finset.sum_congr rfl fun j _ => map_smul (dEval z) _ _
  refine ⟨δ,?_,?_⟩
  · intro t ht
    rw [ev]
    exact Finset.sum_eq_zero fun j _ => by rw [old j t ht,mul_zero]
  · intro i
    rw [ev,← hc' i]
    exact Finset.sum_congr rfl fun j _ => by rw [hg]

def twoJet (p : Point n q K) : Pair K n →ₗ[K] Vec K q where
  toFun := fun u r => (∑ i, ∑ j, p (total q i (U r j)) * u.1 (Sym2.mk i j)) +
    ∑ j, p (U r j) * u.2 j
  map_add' := by
    intro u v
    ext r
    simp [mul_add, Finset.sum_add_distrib]
    ring
  map_smul' := by
    intro b u
    ext r
    simp [mul_add, Finset.mul_sum, mul_left_comm]

theorem fixed_twoJet (p : Point n q K) (ha : 2 ≤ a) (δ : Derivation ℝ K K)
    (hd : fixes p a δ) : vary (twoJet p) δ = 0 := by
  have hU (r : Fin q) (i : Fin n) : δ (p (U r i)) = 0 :=
    fixed_coeff p δ hd (coeff_mono (Nat.le_trans (by decide : 1 ≤ 2) ha)
      (first_mem (k := 0) r i))
  have hH (r : Fin q) (i j : Fin n) : δ (p (total q i (U r j))) = 0 :=
    fixed_coeff p δ hd (coeff_mono ha (deriv_raises i (first_mem (k := 0) r j)))
  apply LinearMap.ext
  intro u
  ext r
  simp only [vary, twoJet, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_sum, Derivation.leibniz,
    hU,hH, smul_eq_mul, mul_zero, add_zero, dPair, sub_self, LinearMap.zero_apply, Pi.zero_apply]

/-- At a point with small differential defect, every active equation in a
layer of order ≥ 2 followed by a free layer has an injective gradient stack. -/
theorem gradient_injective [CharZero K] (hn : 0 < n) (hq : slots n < q)
    (p : Point n q K) (low : Module.finrank K (relations ℝ (twoJet p)) ≤ n)
    (ha : 2 ≤ a) (free : freeLayer p a)
    {f : RingX n q} (hf : f ∈ coeffs n q a) (u : Index n q)
    (hu : u ∈ level n q a) (he : deg u.2 = a) (hw : p (pderiv u f) ≠ 0)
    (v : Pair K n) (hz : twoJet p v = 0) (hg : symbol K K n v (gradient p f) = 0) :
    v = 0 := by
  obtain ⟨_,x,_,good⟩ := good_direction hn hq (twoJet p) low
  obtain ⟨δ,hd,hδ⟩ := motion p free hf u hu he hw (embed K x)
  exact along_derivation (twoJet p) δ (fixed_twoJet p ha δ hd)
    (gradient p f) x hδ good v hz hg

end Gromov.Universal
end
