module

public import gromov.curved.surface_probes

@[expose] public section

/-! Three independent scalar conditions on each prime over the full multiplier ideal of the normalized surface system. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Surface

variable {R W : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup W] [Module R W]

variable {D : Fin 2 → Der R} {A : Data R} {P Q : Ideal R} {V : Variation R}

def Bad (D : Fin 2 → Der R) (A : Data R) (P : Ideal R) :=
  Core (D 0) P (obstacle D A) ∨
    A.Δ ∈ P ∧ T D A.b A.Δ ∈ P ∧ T D A.b (T D A.b A.Δ) ∈ P ∧
    U D A.b A.Δ ∈ P ∧ U D A.b (U D A.b A.Δ) ∈ P ∧
    (A.u 2 ∉ P → resultant A.u (cubic D A.b) ∈ P ∨ char D A.u (A.b 1) ∈ P)

theorem System.bad {L : Fin 2 → W →+ W} {e : Triple W} (H : System D L A e)
    (hp : P.IsPrime) (hk : kill R e ≤ P) : Bad D A P := by
  obtain ⟨Q,hq,hQP⟩ := Ideal.exists_minimalPrimes_le hk
  by_cases hd : A.Δ ∈ Q
  · have ht := (H.constraints hq hd).1
    have hu := (H.constraints hq hd).2.1
    refine .inr ⟨hQP hd,hQP ht,hQP (H.constraints hq ht).1,hQP hu,
      hQP (H.constraints hq hu).2.1,fun h => ?_⟩
    by_cases hn : ∃ i, A.b i ∉ Q
    · exact .inl (hQP (H.residual hq hd (fun H => h (hQP H)) hn))
    push Not at hn
    exact .inr (hQP (H.constraints hq (hn 1)).2.2.1)
  · left
    intro n
    apply hQP
    induction n with
    | zero => exact H.compatible hq hd
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact H.invariant hq hd ih 0

theorem Bad.detect (h : Bad D A P) (J : Jet D V) (F : Frame V A)
    (hp : P.IsPrime) : Detect V P := by
  rcases h with hc|⟨hd,hx,hxx,hy,hyy,hr⟩
  · exact invariant_detect hp F J hc
  by_cases ha : A.b 0 ∈ P
  case neg => exact F.detectX J hp ha hd hx hxx
  by_cases hb : A.b 2 ∈ P
  case neg => exact F.detectY J hp hb hd hy hyy
  have he : A.b 1 ∈ P := by
    have hh := P.sub_mem (P.mul_mem_right (A.b 2) ha) hd
    rw [Data.Δ,disc,sub_sub_cancel,← sq] at hh
    exact hp.mem_of_pow_mem _ hh
  have h0 (i) : A.b i ∈ P := by
    fin_cases i <;> first | exact ha | exact he | exact hb
  by_cases hu : A.u 2 ∈ P
  · exact F.special hp h0 hu
  by_cases hδ : discr A.u ∈ P
  · exact F.collision hp h0 hu hδ
  rcases hr hu with h|h
  · exact F.resultant_case J hp h0 hu hδ h
  · exact F.char_case J hp h0 hu h

theorem detect {L : Fin 2 → W →+ W} {e : Triple W} (H : System D L A e)
    (J : Jet D V) (F : Frame V A) (hp : P.IsPrime) (hk : kill R e ≤ P) :
    Detect V P :=
  (H.bad hp hk).detect J F hp

end Gromov.Curved.Surface
end
