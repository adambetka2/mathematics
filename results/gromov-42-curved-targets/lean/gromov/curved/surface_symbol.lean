module

public import gromov.curved.surface_compat

@[expose] public section

/-! At each minimal prime, any equation f gives a weighted density killed by both contractions with df. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Surface

variable {R W : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup W] [Module R W]

variable {D : Fin 2 → Derivation ℚ R R} {L : Fin 2 → W →+ W}
    {A : Data R} {e : Triple W} {P : Ideal R}

omit [Algebra ℚ R] in
lemma scales (r : R) (u : Triple R) (e : Triple W) :
    eval u (r • e) = r • eval u e := by
  simp only [eval,Pi.smul_apply]
  module

omit [Algebra ℚ R] in
lemma least_power (hp : P ∈ (kill R e).minimalPrimes) {f : R} (hf : f ∈ P) :
    ∃ (m : ℕ) (b : R), b ∉ P ∧ b * f^(m+1) ∈ kill R e ∧
      ∀ a : R, a * f^m ∈ kill R e → a ∈ P := by
  have H : ∃ m : ℕ, ∃ b ∉ P, b * f^m ∈ kill R e := by
    obtain ⟨b,hb,m,hm⟩ := separate_component hp hf
    exact ⟨m,b^m,mt (hp.1.1.mem_of_pow_mem _) hb,by rwa [mul_comm,← mul_pow]⟩
  classical
  obtain ⟨b,hb,hm⟩ := Nat.find_spec H
  generalize he : Nat.find H = m at hm
  cases m with
  | zero =>
    simp only [pow_zero,mul_one] at hm
    exact (hb (hp.1.2 hm)).elim
  | succ m =>
    refine ⟨m,b,hb,hm,fun a ha => ?_⟩
    by_contra hn
    exact Nat.find_min H (show m < Nat.find H by omega) ⟨a,hn,ha⟩

lemma System.symbol (H : System D L A e) {r : R} (hr : r ∈ kill R e)
    (i j : Fin 3) (a : Triple R) (h : L 0 (e i) + L 1 (e j) + eval a e = 0) :
    D 0 r • e i + D 1 r • e j = 0 := by
  have hz : r • eval a e = 0 := by
    rw [← scales,show r • e = 0 from funext hr]
    simp [eval]
  have h0 := congrArg (L 0) (hr i)
  have h1 := congrArg (L 1) (hr j)
  rw [H.product,map_zero] at h0 h1
  have he := congrArg (r • ·) h
  rw [smul_add,smul_add,hz,add_zero,smul_zero] at he
  rw [eq_neg_of_add_eq_zero_left h0,eq_neg_of_add_eq_zero_left h1,← neg_add,he,neg_zero]

lemma System.lower (H : System D L A e) {f b : R} {m : ℕ} (hm : b * f^(m+1) ∈ kill R e)
    (i j : Fin 3) (a : Triple R) (h : L 0 (e i) + L 1 (e j) + eval a e = 0) :
    (b^2 * f^m) • (D 0 f • e i + D 1 f • e j) = 0 := by
  have he : symb D ![e i,e j] (b^1 * f^(m+1)) ∈ (⊥ : Submodule R W) := by
    simpa [symb,Fin.sum_univ_two] using H.symbol hm i j a h
  have hc : Clears (⊥ : Submodule R W) ![e i,e j] (b^1 * f^(m+1)) := by
    intro k
    fin_cases k <;> simp [hm i,hm j]
  simpa [symb,Fin.sum_univ_two] using symb_power_step ⊥ D ![e i,e j] b f 1 m hc he

lemma System.horizontal (H : System D L A e) (hp : P ∈ (kill R e).minimalPrimes)
    {f : R} (hf : f ∈ P) :
    ∃ w : Triple W, kill R w ≤ P ∧ eval A.u w = 0 ∧ eval A.v w = 0 ∧
      D 0 f • w 0 + D 1 f • w 1 = 0 ∧ D 0 f • w 1 + D 1 f • w 2 = 0 := by
  obtain ⟨m,b,hb,hm,he⟩ := least_power hp hf
  let c := b^2 * f^m
  let w := c • e
  have hc : kill R w ≤ P := by
    intro a ha
    have h : a * b^2 * f^m ∈ kill R e := by
      intro i
      rw [mul_assoc,mul_smul]
      exact ha i
    exact (hp.1.1.mem_or_mem (he _ h)).resolve_right (mt (hp.1.1.mem_of_pow_mem _) hb)
  refine ⟨w,hc,by rw [scales,H.up,smul_zero],by rw [scales,H.down,smul_zero],?_,?_⟩
  · simp only [w,Pi.smul_apply,smul_comm (D _ f) c,← smul_add]
    exact H.lower hm _ _ _ H.left
  · simp only [w,Pi.smul_apply,smul_comm (D _ f) c,← smul_add]
    exact H.lower hm _ _ _ H.right

end Gromov.Curved.Surface
end
