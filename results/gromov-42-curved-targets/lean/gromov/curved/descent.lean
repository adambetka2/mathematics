module

public import gromov.curved.weights

@[expose] public section

/-! Differential descent at an invariant minimal prime, with no Noetherian hypothesis. -/

set_option autoImplicit false
noncomputable section

open Set

namespace Gromov.Curved.Descent

variable {R : Type*} [CommRing R] [Algebra ℚ R]
    {W : Type*} [AddCommGroup W] [Module R W] {ι σ : Type*}
    {D : ι → Derivation ℚ R R} {delta : ι → W →+ W}
    {P : Ideal R} {S : Submodule R W} {e : σ → W}

def word (delta : ι → W →+ W) : List ι → W → W
  | [], w => w
  | i::l, w => delta i (word delta l w)

def errors (delta : ι → W →+ W) (e : σ → W) (F : Set R) (b : ℕ) : Submodule R W :=
  Submodule.span R {w | ∃ a ∈ F, ∃ l : List ι, l.length ≤ b ∧ ∃ j, w = a • word delta l (e j)}

structure System (D : ι → Derivation ℚ R R) (delta : ι → W →+ W) (S : Submodule R W) : Prop where
  product : ∀ i c x, delta i (c • x) = D i c • x + c • delta i x
  closed : ∀ i x, x ∈ S → delta i x ∈ S

/-- Inverting all coefficients outside the prime, expressed without forming the localized module. -/
def sat (S : Submodule R W) (h : P.IsPrime) : Submodule R W where
  carrier := {x | ∃ a ∉ P, a • x ∈ S}
  zero_mem' := ⟨1,h.one_notMem,by simp⟩
  add_mem' := by
    rintro x y ⟨a,ha,hx⟩ ⟨b,hb,hy⟩
    refine ⟨a*b,h.mul_notMem ha hb,?_⟩
    rw [smul_add,mul_smul,mul_smul,smul_comm a b x]
    exact S.add_mem (S.smul_mem b hx) (S.smul_mem a hy)
  smul_mem' := by
    rintro c x ⟨a,ha,hx⟩
    exact ⟨a,ha,by rw [smul_comm]; exact S.smul_mem _ hx⟩

omit [Algebra ℚ R] in
lemma le_sat (S : Submodule R W) (h : P.IsPrime) : S ≤ sat S h :=
  fun _ hw => ⟨1,h.one_notMem,by simpa⟩

omit [Algebra ℚ R] in
lemma cancel_sat (h : P.IsPrime) {u : W} {t : R} (ht : t ∉ P)
    (hu : t • u ∈ sat S h) : u ∈ sat S h := by
  obtain ⟨a,ha,hr⟩ := hu
  exact ⟨a*t,h.mul_notMem ha ht,by rwa [mul_smul]⟩

lemma System.saturate (H : System D delta S) (h : P.IsPrime) : System D delta (sat S h) := by
  refine ⟨H.product,?_⟩
  rintro i x ⟨a,ha,hx⟩
  have he := H.closed i _ hx
  rw [H.product] at he
  refine cancel_sat h ha ?_
  have hu : x ∈ sat S h := ⟨a,ha,hx⟩
  exact ((sat S h).add_mem_iff_right ((sat S h).smul_mem (D i a) hu)).mp (le_sat S h he)

lemma System.words (H : System D delta S) {A : ℕ → Set R}
    (ha : ∀ i j y, y ∈ A (j+1) → D i y ∈ A j)
    {t : ℕ} (ht : ∀ x, Heavy A t x → Clears S e x) (l : List ι) (j : σ)
    (x : R) (hx : Heavy A (t+l.length) x) : x • word delta l (e j) ∈ S := by
  induction l generalizing x with
  | nil => exact ht x hx j
  | cons i l ih =>
    rw [List.length_cons] at hx
    have hu := H.closed i _ (ih x (hx.lower (by omega)))
    rw [H.product] at hu
    exact (S.add_mem_iff_right (ih _ (hx.deriv ha i (by omega)))).mp hu

/-- Each new coefficient has weight b+1. Moving at most b derivatives through a product
therefore reduces the necessary weight threshold by one. -/
theorem descend [Finite ι] (H : System D delta S) (h : P.IsPrime) {F : Set R}
    (hF : F.Finite) (b : ℕ)
    (hgen : ∀ j ≤ b, generations D F j ⊆ (multipliers (sat S h) e).radical)
    (rep : ∀ j, ∃ a ∉ P, a • e j ∈ S ⊔ errors delta e F b) :
    ∀ j, e j ∈ sat S h := by
  let A := levels D F b
  let clears := fun t => ∀ x, Heavy A t x → Clears (sat S h) e x
  obtain ⟨t,ht⟩ := high_clears hF b hgen
  suffices clears 0 by
    intro j
    simpa using this 1 (.base 1) j
  change clears t at ht
  induction t with
  | zero => exact ht
  | succ t ih =>
    apply ih
    intro x hx j
    obtain ⟨a,ha,he⟩ := rep j
    apply cancel_sat h ha
    rw [smul_comm a x]
    obtain ⟨u,hu,v,hv,eq⟩ := Submodule.mem_sup.mp he
    rw [← eq,smul_add]
    refine (sat S h).add_mem (le_sat S h (S.smul_mem x hu)) ?_
    clear eq
    unfold errors at hv
    induction hv using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨f,hf,l,hl,i,rfl⟩ := hw
      rw [← mul_smul,mul_comm]
      have hf' : f ∈ A b := ⟨le_rfl,by rw [Nat.sub_self]; exact hf⟩
      exact (H.saturate h).words (levels_deriv D F b) ht l i _ (.step hf' hx (by omega))
    | zero => simp
    | add y z _ _ hy hz =>
      rw [smul_add]
      exact (sat S h).add_mem hy hz
    | smul c y _ hy =>
      rw [smul_comm x c]
      exact (sat S h).smul_mem c hy

omit [Algebra ℚ R] in
lemma annihilator_le [Fintype σ] (hp : P.IsPrime)
    (he : ∀ j, e j ∈ sat S hp) : ¬ multipliers S e ≤ P := by
  classical
  choose a ha h using (show ∀ j, ∃ t ∉ P, t • e j ∈ S from he)
  intro hle
  have : P.IsPrime := hp
  have hprod : ∏ j, a j ∉ P := P.primeCompl.prod_mem fun j _ => ha j
  refine hprod (hle (show Clears S e _ from ?_))
  intro j
  rw [← Finset.mul_prod_erase _ a (Finset.mem_univ j),mul_smul,smul_comm]
  exact S.smul_mem _ (h j)

theorem invariant_obstruction [Finite ι] [Fintype σ] (H : System D delta S)
    (hp : P ∈ (multipliers S e).minimalPrimes) (stable : ∀ i f, f ∈ P → D i f ∈ P)
    {F : Set R} (hF : F.Finite) (hf : F ⊆ P) (b : ℕ) :
    ¬ ∀ j, ∃ a ∉ P, a • e j ∈ S ⊔ errors delta e F b := by
  intro rep
  apply absurd hp.1.2
  apply annihilator_le hp.1.1
  apply descend H hp.1.1 hF b _ rep
  intro j hj
  clear hj
  have sub : generations D F j ⊆ P := by
    induction j with
    | zero => exact hf
    | succ j ih =>
      rw [generations]
      exact iUnion_subset fun i => image_subset_iff.mpr fun x hx => stable i x (ih hx)
  intro x hx
  obtain ⟨d,hd,m,hm⟩ := separate_component hp (sub hx)
  refine ⟨m,show Clears (sat S hp.1.1) e (x^m) from fun i => ?_⟩
  have h := hm i
  rw [mul_pow,mul_smul,smul_comm] at h
  have : P.IsPrime := hp.1.1
  exact ⟨d^m,P.primeCompl.pow_mem hd m,h⟩

end Gromov.Curved.Descent
end
