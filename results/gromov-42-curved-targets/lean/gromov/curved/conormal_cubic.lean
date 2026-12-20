module

public import gromov.curved.conormal_saturation
public import gromov.curved.conormal_affordable
public import gromov.curved.conormal_spare

@[expose] public section

/-! When the pencil saturates the count, every pure third-order jet motion lifts with fixed covector. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal
open MvPolynomial

namespace Ambient
open Gromov.Jets
variable {n q : ℕ}

open Matrix
variable {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} (A : Adapter p ν) {ξ : Fin n → K}

def Cubic (p : Pol n q →+* K) (ξ : Fin n → K) :=
  ∀ (l : Fin q) (u : Fin n → Pol n q), ∃ δ : Derivation ℚ K K,
    ∀ F, δ (eval₂Hom p ξ F) = eval₂Hom p ξ (dx (vertical l u 1) F)

omit [CharZero K] in
lemma vertical_valid (l : Fin q) (u : Fin n → Pol n q) :
    Valid p (fun g => p (vertical l u 1 g)) := by
  refine ⟨fun _ _ => by simp [Derivation.leibniz],fun _ _ => by simp,?_⟩
  intro g hg
  change p (motion l u 1 g) = 0
  rw [decompose,map_sum]
  apply Finset.sum_eq_zero
  rintro (⟨r,a⟩|⟨d,a⟩) _
  · change p (motion l u 1 (coord r a) * diff (r,a) g) = 0
    rw [map_mul,move_coord]
    split
    · rename_i h
      rw [hg _ (show a ≠ 0 from fun e => by simp [e,deg] at h),mul_zero]
    · rw [map_zero,zero_mul]
  · rw [show motion l u 1 (X (.inr (d,a))) = 0 from move_gamma _ _ _ _ _,zero_mul,map_zero]

namespace Adapter

lemma fixed_entry (l : Fin q) (u : Fin n → Pol n q) (i : ν) (s : SymSlot n) :
    vertical l u 1 (A.normalEntry i s) = 0 := by
  let V := vertical l u 1
  have hh (r j k) : V (H r j k) = 0 := by
    change Ambient.motion l u 1 (H r j k) = 0
    simp [move_H]
  have hn (r) := (A.fn i r).1 V (move_U l u 1)
  change V (A.normalEntry i s) = 0
  simp [normalEntry,Derivation.leibniz,hh,hn,unit_constant]

theorem cubic {c : Sym n K} {t : SymSlot n} (h : Pencil A.mat ξ c t)
    (ht : ¬Tests (RingHom.ker p)) (hξ : ξ ≠ 0) (hu : ∃ i, ξ i = 1)
    (hs : 2 * n + slots n ≤ 2 * Fintype.card ν + 4) : Cubic p ξ := by
  have hm := A.affordable ht
  intro l u
  obtain ⟨δ,hδ⟩ := A.prescribe_mat.free ((control_or_test p n ∅).resolve_left ht)
    (h.tight hξ hm hs).1 (vertical_valid l u) (fun i j => by rw [A.fixed_entry,map_zero])
  have he (i j) : δ (A.mat i j) = 0 := by rw [mat,Matrix.of_apply,hδ,A.fixed_entry,map_zero]
  have hf := h.fixed hξ hm hs hu δ he
  refine ⟨δ,fun F => ?_⟩
  rw [at_field hδ]
  simp [hf]

end Adapter

end Ambient

end Gromov.Curved.Conormal
end
