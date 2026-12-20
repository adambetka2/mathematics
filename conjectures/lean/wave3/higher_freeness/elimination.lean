module
public import wave3.higher_freeness.moments

@[expose] public section
noncomputable section
namespace Wave3.HigherFreeness.Seven
open Certifier Matrix

def C {m n : ℕ} (a : Fin m → Fin n → ℤ) := Matrix.of fun i j => (a i j : ℂ)
def mixed (u : ℂ) := Matrix.of fun i j => ev u (raw i j)

theorem inverseE : C leftE * C even = (41762649600 : ℂ) • (1 : Matrix (Fin 15) (Fin 15) ℂ) := by
  ext i j
  have e := congrArg (fun z : ℤ => (z : ℂ)) (even_witness i j)
  rw [isum_eq] at e
  simpa [C,Matrix.mul_apply,Matrix.one_apply] using e

theorem inverseO : C leftO * C odd + C N * C select =
    (43835555635200 : ℂ) • (1 : Matrix (Fin 20) (Fin 20) ℂ) := by
  ext i j
  have e := congrArg (fun z : ℤ => (z : ℂ)) (odd_witness i j)
  rw [isum_eq,isum_eq] at e
  simpa [C,Matrix.mul_apply,Matrix.one_apply] using e

theorem projected (u : ℂ) : mixed u * C N = matrix u seven := by
  ext i j
  rw [Matrix.mul_apply]
  change _ = ev u (seven i j)
  rw [← projection,ev_total]
  apply Finset.sum_congr rfl
  intro l _
  simp [C,mixed,ev_scale,val,mul_comm]

theorem even_injective (v : Fin 15 → ℂ) (h : C even *ᵥ v = 0) : v = 0 := by
  have e := congrArg (fun x => C leftE *ᵥ x) h
  change C leftE *ᵥ C even *ᵥ v = C leftE *ᵥ 0 at e
  rw [mulVec_mulVec,inverseE,smul_mulVec,one_mulVec,mulVec_zero] at e
  exact (smul_eq_zero.mp e).resolve_left (by norm_num)

theorem odd_injective (u : ℂ) (hu : ‖u‖ = 1) (v : Fin 20 → ℂ)
    (h : C odd *ᵥ v = 0) (hm : mixed u *ᵥ v = 0) : v = 0 := by
  have e := congrArg (fun M => M *ᵥ v) inverseO
  simp only [add_mulVec,← mulVec_mulVec,h,mulVec_zero,zero_add,smul_mulVec,one_mulVec] at e
  have hi := mulVec_injective_of_isUnit ((matrix u seven).isUnit_iff_isUnit_det.mpr
    (isUnit_iff_ne_zero.mpr (seven_nonsingular u hu)))
  have hz : C select *ᵥ v = 0 := by
    apply hi
    rw [← projected,← mulVec_mulVec,e,mulVec_smul,hm,smul_zero,mulVec_zero]
  rw [hz,mulVec_zero] at e
  exact (smul_eq_zero.mp e.symm).resolve_left (by norm_num)
end Wave3.HigherFreeness.Seven
