module

public import higher_order_pde.higher_isometric.axis.reduce
public import higher_order_pde.higher_isometric.axis.moving
public import higher_order_pde.higher_isometric.axis.group

@[expose] public section

/-! Descent of the common clearing exponent of all four blocks to zero. -/

set_option autoImplicit false
noncomputable section

open scoped BigOperators
open MvPolynomial Gromov Gromov.Jets Gromov.Universal Gromov.TwoJet
open Gromov.Curved.Poly Gromov.Curved.Descent
open HigherOrderPDE HigherOrderPDE.Engine HigherOrderPDE.Waring
open HigherOrderPDE.HigherIsometric

namespace HigherOrderPDE.HigherIsometric.Axis

variable {n q d k : ℕ} {f : RingX n q} {S : Submodule (RingX n q) (W n q)}
variable {P : Ideal (RingX n q)} {L : Type} [Field L] [Algebra ℝ L] [CharZero L]

open AllPoints

lemma together_start (hp : P ∈ (idealPsi2 n q).minimalPrimes) (hf : f ∈ P) :
    ∃ k, Together (satPsi2 hp.1.1) f k := by
  obtain ⟨c,hc,m,hm⟩ := separate_component hp hf
  have hh (t : Slot2 n) : f^m • valueRowT q t ∈ satPsi2 hp.1.1 := by
    have e := hm t
    rw [mul_pow,mul_smul,smul_comm] at e
    have : P.IsPrime := hp.1.1
    exact ⟨c^m,P.primeCompl.pow_mem hc m,e⟩
  exact ⟨m+2,together_init ((psi2System n q).saturate hp.1.1)
    (fun t => hh (.inl t)) (fun t => hh (.inr t))⟩

lemma together_end (hp : P ∈ (idealPsi2 n q).minimalPrimes)
    (h : Together (satPsi2 hp.1.1) f 0) : False := by
  obtain ⟨_,h₂,_,h₄⟩ := together_iff.mp h
  have hh : Kills (satPsi2 hp.1.1) f 0 (highSlots n q) := by
    intro t
    have he := h₄ t
    simp only [A4,Pi.neg_apply,Pi.smul_apply,pow_zero,one_smul,Submodule.neg_mem_iff] at he
    rw [pow_zero,one_smul]
    apply cancel_nat (by decide : 0 < 12)
    rwa [Nat.cast_smul_eq_nsmul]
  have hs : differential (satPsi2 hp.1.1) := (psi2System n q).saturate hp.1.1
  have hd := (hh.closed hs).closed hs
  have hu : Kills (satPsi2 hp.1.1) f 0 (metricSlots n q) := by
    intro t
    have he := (satPsi2 hp.1.1).add_mem (h₂ t) (hd t)
    simp only [A2,Pi.sub_apply,Pi.smul_apply,pow_zero,one_smul,sub_add_cancel] at he
    rw [pow_zero,one_smul]
    apply cancel_nat (by decide : 0 < 12)
    rwa [Nat.cast_smul_eq_nsmul]
  apply annihilator_le (S := equationsT (F_Psi2 n q)) (e := valueRowT q) hp.1.1 _ hp.1.2
  rintro (t|t)
  · simpa only [pow_zero,one_smul,metricSlots] using hu t
  · simpa only [pow_zero,one_smul,highSlots] using hh t

omit [CharZero L] in
lemma together_step (p : Point n q L) (hp : (RingHom.ker p.toRingHom).IsPrime)
    (r : Fin q) (hr : ∃ s : Col n → Others r ⊕ Eqn n,
      (((constrain r f).map p.toRingHom).submatrix s id).det ≠ 0)
    (h : Together (satPsi2 hp) f (k+1)) :
    Together (satPsi2 hp) f k := by
  have hs : differential (satPsi2 hp) := (psi2System n q).saturate hp
  apply eliminate hp (A := constrain r f) _ hr
  rintro (u|(t|t))
  · change ∑ j : Col n, (X (u.val,letter j) : RingX n q) • (f^k • unknown n q j) ∈ satPsi2 hp
    simp_rw [smul_comm _ (f^k)]
    rw [← Finset.smul_sum,row_identity]
    have he : F_Psi2 n q u.val ∈ equationsT (F_Psi2 n q) :=
      Submodule.subset_span ⟨u.val,[],rfl⟩
    exact (satPsi2 hp).smul_mem _ ((satPsi2 hp).toAddSubmonoid.nsmul_mem (le_sat _ hp he) _)
  · exact reduce3 hs h t
  · exact reduce4 hs h t

theorem exclusion (hn : 0 < n) (hq : qThreshold n < q)
    (p : Point n q L) (hp : RingHom.ker p.toRingHom ∈ (idealPsi2 n q).minimalPrimes)
    {B : Finset (Index n q)} (hb : B.card ≤ n) (ho : Omit p B) : False := by
  obtain ⟨r,f,hf,hr⟩ := moving_minor hn hq p hp hb ho
  obtain ⟨m,hm⟩ := together_start (f := f) hp hf
  induction m with
  | zero => exact together_end hp hm
  | succ k ih => exact ih (together_step p hp.1.1 r hr hm)

end HigherOrderPDE.HigherIsometric.Axis
