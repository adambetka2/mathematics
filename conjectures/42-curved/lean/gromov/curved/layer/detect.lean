module

public import gromov.curved.layer.signal

@[expose] public section

/-! The alignment relation recovers the eliminated first moment. If every signal vanishes then the square of the column ideal kills the localized module. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Layer

open Mixed (H Block nxt prv axial)
variable {R M K : Type} [CommRing R] [AddCommGroup M] [Module R M] [Field K]

namespace Frame
variable {F : Frame R M K} {l : H} (D : F.Motion l)

variable {w : Reading K}

theorem Test.detect (hw : F.Test w) (hz : signal F w = 0) : w = 0 := by
  have hu (j) : valU w j = 0 := congrFun hz (.inr j)
  have he (i j) : valA w i j + Motion.slope F i * valV w j = 0 := by
    have hh := congrFun hz (.inl (false,i,j))
    change valA w i j + Motion.slope F i * valV w j + Motion.side F i * valU w j = 0 at hh
    rwa [hu,mul_zero,add_zero] at hh
  have hv (j) : valV w j = 0 := by
    have ha := ((repA (F := F) (w := w) 0 j).smul (F.c 1))
    have hb := ((repA (F := F) (w := w) 1 j).smul (F.c 0))
    have hc : F.c 1 • F.A 0 j = F.c 0 • F.A 1 j := by
      rw [A,A,← mul_smul,← mul_smul,mul_comm (F.c 1),mul_comm (F.c 0),F.tie]
    rw [hc] at ha
    have hd := ha.eq hb hw
    apply mul_left_cancel₀ F.sep
    have h₀ := he 0 j
    have h₁ := he 1 j
    simp only [Motion.slope,Function.comp_apply,d,map_sub,map_mul] at h₀ h₁ ⊢
    linear_combination F.p (F.c 1) * h₀ - F.p (F.c 0) * h₁ - hd
  funext k
  rcases k with ⟨i|(_|_),j⟩|⟨i,j⟩
  · have hh := he i j
    rw [hv,mul_zero,add_zero] at hh
    exact hh
  · exact hv j
  · exact hu j
  exact congrFun hz (.inl (true,i,j))

def Broken (F : Frame R M K) :=
  ∃ (i j : H) (z : M), F.f i • F.f j • z ≠ 0 ∨ F.f i • F.g j • z ≠ 0 ∨ F.g i • F.g j • z ≠ 0

lemma intact (h : ∀ i, F.gen i = 0) : ¬ F.Broken := by
  have hx (j) : F.f j • F.x = 0 := (F.middle j).trans (h (.inl (.inr false,j)))
  have hy (j) : F.f j • F.y = 0 := neg_eq_zero.mp (h (.inl (.inr true,j)))
  have hv (j) : F.g j • F.y = 0 := neg_eq_zero.mp (h (.inl (.inr false,j)))
  have hf (i) (z : M) : F.f i • z = 0 := by
    obtain ⟨s,t,rfl⟩ := F.spans z
    rw [smul_add,smul_comm (F.f i) s,smul_comm (F.f i) t,hx,hy,smul_zero,smul_zero,add_zero]
  have hg (i j) (z : M) : F.g i • F.g j • z = 0 := by
    obtain ⟨s,t,rfl⟩ := F.spans z
    have hh : F.g i • F.g j • F.x = 0 := h (.inr (i,j))
    rw [smul_add,smul_comm (F.g j) s,smul_comm (F.g j) t,hv,smul_zero,add_zero,
      smul_comm (F.g i) s,hh,smul_zero]
  rintro ⟨i,j,z,ht⟩
  simp [hf,hg] at ht

theorem signal_exists (h : F.Broken) (L : ∀ l, F.Motion l) :
    ∃ v, v ≠ 0 ∧ Blind (image F.p F.b) (Motion.side F) (image F.p F.t) v := by
  have hh : multipliers ⊥ F.gen ≤ RingHom.ker F.p := by
    intro a ha
    by_contra ht
    apply intact _ h
    intro i
    exact (F.live a ht).smul_left_cancel.mp ((show a • F.gen i = 0 from ha i).trans (smul_zero _).symm)
  obtain ⟨w,hn,hw⟩ := witness hh
  have ht : F.Test w := hw
  exact ⟨_,fun he => hn (ht.detect he),ht.blind L⟩

end Frame

end Gromov.Curved.Conormal.Layer
end
