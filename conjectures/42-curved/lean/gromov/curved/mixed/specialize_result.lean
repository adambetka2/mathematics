module

public import gromov.curved.mixed.action
public import Mathlib.FieldTheory.IsAlgClosed.Basic

@[expose] public section

/-! Specializing a single algebraic or transcendental ratio into a chosen algebraically closed field with the same base kernel. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Mixed

open Polynomial
variable {R K L : Type} [CommRing R] [Field K] [Field L] [IsAlgClosed K]
    {p : R →+* K} {q : R →+* L}

omit [IsAlgClosed K] in
lemma drops {P Q : K[X]} (hp : P ≠ 0) (hq : Q ≠ 0)
    (hd : P.natDegree ≤ Q.natDegree)
    (hn : C P.leadingCoeff * Q - C Q.leadingCoeff * P * X^(Q.natDegree - P.natDegree) ≠ 0) :
    (C P.leadingCoeff * Q - C Q.leadingCoeff * P * X^(Q.natDegree - P.natDegree)).natDegree <
      Q.natDegree := by
  have ha := leadingCoeff_ne_zero.mpr hp
  have hb := leadingCoeff_ne_zero.mpr hq
  have hx := mul_ne_zero (C_ne_zero.mpr ha) hq
  have hy := mul_ne_zero (C_ne_zero.mpr hb) hp
  have he := mul_ne_zero hy (pow_ne_zero (Q.natDegree-P.natDegree) X_ne_zero)
  have hl : (C P.leadingCoeff * Q).degree =
      (C Q.leadingCoeff * P * X^(Q.natDegree-P.natDegree)).degree := by
    rw [degree_eq_natDegree hx,degree_eq_natDegree he,natDegree_mul_X_pow _ hy,
      natDegree_C_mul ha,natDegree_C_mul hb,Nat.add_sub_of_le hd]
  have hm := degree_sub_lt_left hl hx (by
    rw [leadingCoeff_mul_X_pow,leadingCoeff_mul,leadingCoeff_mul (C Q.leadingCoeff),
      leadingCoeff_C,leadingCoeff_C,mul_comm])
  rw [degree_eq_natDegree hn,degree_eq_natDegree hx,natDegree_C_mul ha] at hm
  exact WithBot.coe_lt_coe.mp hm

theorem specialize (he : RingHom.ker p = RingHom.ker q) (u : L) :
    ∃ t : K, RingHom.ker (eval₂RingHom q u) ≤ RingHom.ker (eval₂RingHom p t) := by
  classical
  have hk (x) : p x = 0 ↔ q x = 0 := by rw [← RingHom.mem_ker,he,RingHom.mem_ker]
  let J := RingHom.ker (eval₂RingHom q u)
  have hz (F : R[X]) : map p F = 0 ↔ map q F = 0 := by
    constructor <;> intro ha <;> ext i <;> have hb := congrArg (fun P : Polynomial _ => P.coeff i) ha <;>
      simp only [coeff_map,coeff_zero,hk] at hb ⊢ <;> exact hb
  by_cases h : ∃ n, ∃ F ∈ J, map p F ≠ 0 ∧ (map p F).natDegree = n
  · obtain ⟨F,hF,hp,hf⟩ := Nat.find_spec h
    have H (G) (hg : G ∈ J) (hn : map p G ≠ 0) : (map p F).natDegree ≤ (map p G).natDegree :=
      hf ▸ Nat.find_min' h ⟨G,hg,hn,rfl⟩
    have hn : (map p F).natDegree ≠ 0 := by
      intro hx
      have ht := eq_C_of_natDegree_eq_zero hx
      rw [coeff_map] at ht
      have hu := (hz (F - C (F.coeff 0))).mp (by simp [ht])
      rw [Polynomial.map_sub,map_C,sub_eq_zero] at hu
      have hh : eval u (map q F) = 0 := by rw [eval_map]; exact hF
      rw [hu,eval_C] at hh
      exact hp (ht.trans (by rw [(hk _).mpr hh,map_zero]))
    obtain ⟨t,ht⟩ := IsAlgClosed.exists_root (map p F) (by
      rw [degree_eq_natDegree hp]
      exact fun ha => hn (WithBot.coe_injective (a₂ := (0 : ℕ)) ha))
    refine ⟨t,?_⟩
    intro G hg
    change eval₂ p t G = 0
    rw [← eval_map]
    change G ∈ J at hg
    induction G using WellFounded.induction (measure (fun G : R[X] => (map p G).natDegree)).wf with
    | h G ih =>
      by_cases hg' : map p G = 0
      · simp [hg']
      let a := F.coeff (map p F).natDegree
      let b := G.coeff (map p G).natDegree
      have ha : p a = (map p F).leadingCoeff := (coeff_map p _).symm
      have hb : p b = (map p G).leadingCoeff := (coeff_map p _).symm
      let d := (map p G).natDegree - (map p F).natDegree
      let Z := C a * G - C b * F * X^d
      have hZ : Z ∈ J := J.sub_mem (J.mul_mem_left _ hg) (J.mul_mem_right _ (J.mul_mem_left _ hF))
      have heZ : map p Z = C (map p F).leadingCoeff * map p G -
          C (map p G).leadingCoeff * map p F * X^d := by simp [Z,ha,hb]
      have hv : eval t (map p Z) = 0 := by
        by_cases h0 : map p Z = 0
        · simp [h0]
        apply ih _ _ hZ
        change (map p Z).natDegree < _
        rw [heZ] at h0 ⊢
        exact drops hp hg' (H _ hg hg') h0
      have hu : eval t (map p F) = 0 := ht
      rw [heZ,eval_sub,eval_mul,eval_mul,eval_mul,hu,mul_zero,zero_mul,sub_zero,eval_C] at hv
      exact (mul_eq_zero.mp hv).resolve_left (leadingCoeff_ne_zero.mpr hp)
  refine ⟨0,fun G hg => ?_⟩
  have hu : map p G = 0 := by by_contra hb; exact h ⟨_,G,hg,hb,rfl⟩
  change eval₂ p 0 G = 0
  rw [← eval_map,hu,eval_zero]

end Gromov.Curved.Conormal.Mixed
end
