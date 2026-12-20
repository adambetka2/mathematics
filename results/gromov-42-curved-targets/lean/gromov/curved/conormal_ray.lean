module

public import gromov.curved.conormal_block

@[expose] public section

/-! When the only pointwise relation is the identity matrix, the divergence determines the first differentiated relation uniquely. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal
open MvPolynomial

namespace Ambient
open Gromov.Jets
variable {n q : ℕ}

variable {K : Type} [Field K] {p p' : Pol n q →+* K} {x y : Space n → K}

def eye (n : ℕ) (K : Type) [Field K] : Vector n K
  | .inl _ => 0
  | .inr t => if t.IsDiag then 1 else 0

@[simp] lemma eye_pair (i j : Fin n) : eye n K (pair i j) = if i = j then 1 else 0 := by
  simp [eye,pair]

def Ray (p : Pol n q →+* K) :=
  ∀ z, (∀ r, read p (Z r) z = 0) → ∃ a : K, z = a • eye n K

lemma read_add (c : Vector n (Pol n q)) (a b : Vector n K) :
    read p c (a+b) = read p c a + read p c b := by simp [read,mul_add,Finset.sum_add_distrib]

lemma read_sub (c : Vector n (Pol n q)) (a b : Vector n K) :
    read p c (a-b) = read p c a - read p c b := by simp [read,mul_sub,Finset.sum_sub_distrib]

lemma read_smul (c : Vector n (Pol n q)) (a : K) (z : Vector n K) :
    read p c (a • z) = a * read p c z := by simp only [read,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_left_comm a]

@[simp] lemma read_zero (c : Vector n (Pol n q)) : read p c 0 = 0 := by simp [read]

lemma Ray.joint (h : Ray p) (z : Fin n → Vector n K)
    (hz : ∀ i r, read p (Z r) (z i) = 0) (hd : ∀ j, (∑ i, z i (pair i j)) = 0) :
    ∀ i, z i = 0 := by
  choose a ha using fun i => h (z i) (hz i)
  intro i
  have he : a i = 0 := by simpa [ha,mul_ite] using hd i
  rw [ha,he,zero_smul]

lemma Solution.nonzero (h : Solution p x) (hr : Ray p) : head x ≠ 0 := by
  intro hh
  have hf : ∀ i, first x i = 0 := hr.joint _
    (fun i r => by simpa [hh] using h.one r i)
    (fun j => by rw [h.div,hh]; rfl)
  have hs : ∀ j i, second x j i = 0 := fun j => hr.joint _
    (fun i r => by simpa [hh,hf] using h.two r j i)
    (fun k => by rw [h.grad_div,hf]; rfl)
  apply h.live
  funext t
  rcases t with ⟨(_|i|⟨j,k⟩),t⟩
  · exact congrFun hh t
  · exact congrFun (hf i) t
  · exact congrFun (hs j k) t

lemma Solution.scale (h : Solution p x) {a : K} (ha : a ≠ 0) : Solution p (a • x) := by
  have he : head (a • x) = a • head x := rfl
  have hf (i) : first (a • x) i = a • first x i := rfl
  have hs (i j) : second (a • x) i j = a • second x i j := rfl
  refine ⟨smul_ne_zero ha h.live,?_,?_,?_,?_,?_,?_⟩
  · intro i j
    rw [hs,hs,h.sym]
  · intro j
    simp [hf,he,← Finset.mul_sum,h.div]
  · intro k j
    simp [hf,hs,← Finset.mul_sum,h.grad_div]
  · intro r
    simp [he,read_smul,h.base]
  · intro r i
    simp only [he,hf,read_smul,← mul_add,h.one,mul_zero]
  · intro r i j
    simp only [he,hf,hs,read_smul,← mul_add,h.two,mul_zero]

theorem normalized (h : I n q ≤ RingHom.ker p) (hr : Ray p) :
    ∃ x, Solution p x ∧ head x = eye n K := by
  obtain ⟨x,hx⟩ := solution h
  obtain ⟨a,ha⟩ := hr _ hx.base
  have hn : a ≠ 0 := fun he => hx.nonzero hr (ha.trans (by rw [he,zero_smul]))
  refine ⟨_,hx.scale (inv_ne_zero hn),?_⟩
  change a⁻¹ • head x = _
  rw [ha,inv_smul_smul₀ hn]

end Ambient

end Gromov.Curved.Conormal
end
