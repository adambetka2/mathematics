module

public import gromov.curved.pencil.steer
public import gromov.curved.pencil.net
public import Mathlib.LinearAlgebra.Dimension.Free

@[expose] public section

/-! The projective line is optimal for the entire three-by-two minor representation, including words of arbitrary length. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Pencil

open Quadratic
namespace Barrier
variable {K : Type} [Field K] {Ω : Form K} {x y : K} {v w : I → K}
open Module

def Separates {d : ℕ} (F : (Fin d → K) →ₗ[K] Form K) : Prop :=
  (∀ a, skew (F a)) ∧ ∀ a, a ≠ 0 → ∀ z, Silent (F a) z → z = 0

def pencil (K : Type) [Field K] : (Fin 2 → K) →ₗ[K] Form K where
  toFun a := plane (a 0) (a 1)
  map_add' a b := by
    rw [← linear_plane ((a+b) 0) ((a+b) 1),← linear_plane (a 0) (a 1),
      ← linear_plane (b 0) (b 1)]
    simp only [Pi.add_apply,add_smul]
    abel
  map_smul' t a := by
    rw [← linear_plane ((t • a) 0) ((t • a) 1),← linear_plane (a 0) (a 1)]
    simp only [Pi.smul_apply,smul_eq_mul,smul_add,mul_smul,RingHom.id_apply]

lemma coordinates (F : (Cut → K) →ₗ[K] Form K) (a : Cut → K) :
    combine (fun i => F (Pi.single i 1)) a = F a := by
  have he : ∑ i, a i • (Pi.single i (1 : K) : Cut → K) = a := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply,mul_ite]
  conv_rhs => rw [← he,map_sum]
  funext i j
  simp only [combine,Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul]

variable [CharZero K]

lemma two : Separates (pencil K) := by
  refine ⟨fun _ => skew_plane _ _,fun a ha z hz => line (x := a 0) (y := a 1) ?_ hz⟩
  by_contra! h
  exact ha (funext fun i => by fin_cases i <;> simp [h])

variable [IsAlgClosed K]

theorem limit_dimension {d : ℕ} {F : (Fin d → K) →ₗ[K] Form K}
    (h : Separates F) : d ≤ 2 := by
  by_contra! ht
  have hd : finrank K (Cut → K) ≤ finrank K (Fin d → K) := by
    simpa [Cut,finrank_fintype_fun_eq_card] using (show 3 ≤ d from ht)
  obtain ⟨u,hu⟩ := finrank_le_iff_exists_linearMap.mp hd
  let G := F.comp u
  obtain ⟨a,ha,v,hv,hs⟩ := obstruction (fun i => G (Pi.single i 1)) (fun _ => h.1 _)
  rw [coordinates] at hs
  exact hv (h.2 (u a) (fun he => ha (hu (he.trans (map_zero u).symm))) _ hs)

/-- A three-dimensional linear family can never replace the pencil, even
if the test uses all word lengths. The upper bound is attained. -/
theorem maximum (K : Type) [Field K] [CharZero K] [IsAlgClosed K] :
    IsGreatest {d : ℕ | ∃ F : (Fin d → K) →ₗ[K] Form K, Separates F} 2 :=
  ⟨⟨pencil K,two⟩,fun _ ⟨_,h⟩ => limit_dimension h⟩

end Barrier

end Gromov.Curved.Conormal.Pencil
end
