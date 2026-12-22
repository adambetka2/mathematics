module

public import MassGap.Lattice.Slab.TwoCouplings
public import MassGap.Lattice.Slab.Projection
public import MassGap.Lattice.Slab.Chain
public import MassGap.Lattice.Slab.Limit

@[expose] public section

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set Topology
open scoped RealInnerProductSpace
namespace YMMassGap.Slab

open Excitation

variable {b c : ℝ} {n : ℕ}

theorem certificate (hc : 0 < c) (hs : c < betaStar) (hb : 0 < b)
    (hbc : b ≤ start c) (hn : 0 < n) :
    ∃ d, ∃ hd : Window d, b < d ∧ d ≤ c ∧
      0 < signal b n ∧ retained d hd n = signal b n ∧
      (∀ v : OSHilbert (blockedOS d hd), ⟪v,osVac (blockedOS d hd)⟫ = 0 →
        ‖(osTransfer (blockedOS d hd))^[n] v‖ ≤ (18*c)^(2*n) * ‖v‖) ∧
      (∀ k : ℕ, |signal d (2*((k+1)*n)) - signal b ((k+1)*n)| ≤
        (ceiling b d n ^ k - signal b n ^ k) * signal b n) ∧
      d/16 ≤ Fit.error d (fun F => mean F b) ∧
      ∀ K : ℕ, 1 ≤ K →
        |blocked spatialPlaqObs d - Fit.trial K d (d^2/4) spatialPlaqObs| ≤ 512*d^2 ∧
        |blocked temporal d - Fit.trial K d (d^2/4) temporal| ≤ 60001*d^3 ∧
        Fit.error d (Fit.trial K d (d^2/4)) < Fit.error d (fun F => mean F b) := by
  obtain ⟨d,hd,hbd,hdc,hp,he,hv,hm⟩ := controlled_step hc hs hb hbc hn
  have hw : Window b := ⟨hb,hbd.trans hd.2⟩
  have ht : d ≤ 1/16384 := (hdc.trans hs.le).trans (by
    unfold betaStar
    exact (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (by norm_num))))
  refine ⟨d,hd,hbd,hdc,hp,he,hv,later_error hw hd hp ((retained_eq hd n).symm.trans he),hm,?_⟩
  intro K hK
  have hh := Fit.two_couplings hd (by linarith) hK
  exact ⟨hh.1,hh.2,Fit.strict_improvement hd ht hK hw (by linarith)⟩

theorem witness_ceiling : (1:ℝ)/10^34 < betaStar := by
  have hn : (cubePlaqSet 6).card ≤ 456976 := by
    refine (Finset.card_le_univ _).trans ?_
    simp [Fintype.card_prod,CubeSite]
  have h : ((cubePlaqSet 6).card : ℝ) ≤ 456976 := by exact_mod_cast hn
  have e := pow_le_pow_left₀ (by positivity) h 5
  unfold betaStar cubeErrConst
  refine lt_min (by norm_num) (lt_min ?_ (lt_min ?_ (by norm_num)))
  · apply (lt_div_iff₀ (by positivity)).mpr
    linarith only [h]
  · apply (lt_div_iff₀ (by positivity)).mpr
    linarith only [e]

theorem numerical_step (hb : 0 < b) (hsmall : b ≤ 1/10^281) (hn : 0 < n) :
    ∃ d, b < d ∧ d ≤ 1/10^34 ∧ 0 < signal b n ∧ signal d (2*n) = signal b n := by
  have hbc : b ≤ start (1/10^34) := hsmall.trans (by
    rw [show (281:ℕ) = 140 + 141 by decide,pow_add]
    unfold start
    apply le_min <;> norm_num)
  obtain ⟨d,_,hl,hu,hp,he,_⟩ := one_step (by norm_num) witness_ceiling hb hbc hn
  exact ⟨d,hl,hu,hp,he⟩

end YMMassGap.Slab
end
