module

public import gromov.curved.free_manifold

@[expose] public section

/-! At a simple loss of rank a row of the Gram adjugate spans the kernel. All formulas are division-free. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Minor

variable {n q : ℕ}

open Gromov.Jets Gromov.Jets.RealChart Gromov.Universal

open Gromov.Curved.FreeMap

open Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {Z : ι → R q} {b : Coords ι} {i : ι}

def pair (Z W : ι → R q) : Matrix ι ι ℝ := Matrix.of fun i j => dot (Z i) (W j)

def G (Z : ι → R q) : Matrix ι ι ℝ := pair Z Z

def left (Z : ι → R q) (i : ι) : Coords ι := (G Z).adjugate i

def residue (Z : ι → R q) (i : ι) := columns ι q Z (left Z i)

omit [DecidableEq ι] in
lemma pair_mul (Z W : ι → R q) (c : Coords ι) (i : ι) :
    (pair Z W *ᵥ c) i = dot (Z i) (columns ι q W c) := by
  simp only [mulVec,dotProduct,pair,of_apply,columns_apply,dot,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit [DecidableEq ι] in
lemma gram_kill (hb : columns ι q Z b = 0) : G Z *ᵥ b = 0 := by
  ext i
  simp [G,pair_mul,hb,dot]

omit [DecidableEq ι] in
lemma gram_back (hb : G Z *ᵥ b = 0) : columns ι q Z b = 0 := by
  let w := columns ι q Z b
  have he (i) : dot (Z i) w = 0 := (pair_mul Z Z b i).symm.trans (congrFun hb i)
  have ht : dot w w = 0 := by
    conv_lhs => lhs; rw [show w = ∑ i, b i • Z i from columns_apply Z b]
    simp only [dot,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun i _ => by rw [← Finset.mul_sum]; exact mul_eq_zero_of_right _ (he i)
  ext i
  exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun j (_ : j ∈ Finset.univ) => mul_self_nonneg (w j))).mp ht i (Finset.mem_univ _))

omit [DecidableEq ι] [Fintype ι] in
lemma sym (Z : ι → R q) : (G Z)ᵀ = G Z := by
  ext i j
  simp [G,pair,dot,mul_comm]

lemma simple (hb : columns ι q Z b = 0) (hi : b i = 1)
    (hu : ∀ c : Coords ι, c i = 0 → columns ι q Z c = 0 → c = 0) :
    left Z i ≠ 0 ∧ columns ι q Z (left Z i) = 0 := by
  have hk := gram_kill hb
  have hz : (G Z).det = 0 := by
    by_contra hn
    have H := Matrix.mulVec_injective_iff_isUnit.mpr
      ((G Z).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hn))
    have h := H (hk.trans (mulVec_zero _).symm)
    rw [h] at hi
    exact zero_ne_one hi
  constructor
  · let e : Coords ι := Pi.single i 1
    let B := (G Z).updateCol i e
    have eq (c : Coords ι) : B *ᵥ c = G Z *ᵥ c + c i • (e - (G Z).col i) := by
      ext l
      change ∑ j, B l j * c j = ∑ j, (G Z) l j * c j + c i * (e l - G Z l i)
      have hd (j) : B l j * c j =
          G Z l j * c j + if j = i then c i * (e l - G Z l i) else 0 := by
        by_cases he : j = i
        · subst j
          simp [B]
          ring
        · simp [B,he]
      simp only [hd,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    have hm (c : Coords ι) : b ⬝ᵥ (G Z *ᵥ c) = 0 := by
      rw [dotProduct_mulVec,← mulVec_transpose,sym,hk,zero_dotProduct]
    have hn : Function.Injective B.mulVec := by
      change Function.Injective B.mulVecLin
      apply (injective_iff_map_eq_zero _).mpr
      intro c hc
      change B *ᵥ c = 0 at hc
      rw [eq] at hc
      have ht := congrArg (b ⬝ᵥ ·) hc
      have he : b ⬝ᵥ e = 1 := by simp [e,hi]
      have h0 : b ⬝ᵥ (G Z).col i = 0 := by simpa [e] using hm e
      simp only [dotProduct_add,hm,dotProduct_smul,dotProduct_sub,he,h0,dotProduct_zero,
        sub_zero,smul_eq_mul,mul_one,zero_add] at ht
      rw [ht,zero_smul,add_zero] at hc
      exact hu c ht (gram_back hc)
    have hd := isUnit_iff_ne_zero.mp (B.isUnit_iff_isUnit_det.mp
      (Matrix.mulVec_injective_iff_isUnit.mp hn))
    intro hl
    apply hd
    change ((G Z).updateCol i e).det = 0
    rw [← cramer_apply,cramer_eq_adjugate_mulVec]
    change left Z i ⬝ᵥ e = 0
    rw [hl,zero_dotProduct]
  · apply gram_back
    have he : left Z i = (G Z).adjugate *ᵥ Pi.single i 1 := by
      rw [mulVec_single_one]
      ext j
      exact congrArg (fun A : Matrix ι ι ℝ => A j i)
        ((adjugate_transpose (G Z)).trans (congrArg Matrix.adjugate (sym Z)))
    rw [he,mulVec_mulVec,mul_adjugate,hz,zero_smul,zero_mulVec]

end Gromov.Curved.Minor
end
