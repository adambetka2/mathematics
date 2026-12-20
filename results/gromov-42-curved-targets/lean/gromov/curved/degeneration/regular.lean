module

public import gromov.curved.degeneration.maximal

@[expose] public section

/-! A minimal dependence has a simple derivative. Varying the extra letter moves the relation while the earlier letters stay fixed. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Degeneration

open Gromov.Jets Ambient Ambient.Graded MvPolynomial Coisotropic
variable {n q : ℕ} {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {P Q : Ideal (Pol n q)} {J : Ideal (Symb n q)}

variable (E : Finset (Address n q))

variable {S : Set (Address n q)} {t : Address n q}

lemma drop_total {σ : Type} {t : σ} {f : MvPolynomial σ ℝ} (ht : t ∈ f.vars) :
    (pderiv t f).totalDegree < f.totalDegree := by
  have hn := support_nonempty.mpr (used ht)
  obtain ⟨b,hb,he⟩ := (pderiv t f).support.exists_mem_eq_sup hn (fun m => m.sum fun _ e => e)
  have he' : b + Finsupp.single t 1 ∈ f.support := by
    rw [mem_support_iff,coeff_pderiv] at hb
    exact mem_support_iff.mpr (left_ne_zero_of_mul hb)
  have hd := le_totalDegree he'
  rw [Finsupp.sum_add_index' (by simp) (by simp), Finsupp.sum_single_index (by simp)] at hd
  rw [totalDegree,he]
  exact hd

lemma derivative_support {f : Pol n q} {a : Address n q} (ha : a ∈ (pderiv t f).vars) :
    a ∈ f.vars := by
  by_contra hn
  apply used ha
  rw [pderiv_comm,pderiv_eq_zero_of_notMem_vars hn,map_zero]

theorem regular (hi : Independent P S) (hx : ¬Independent P (insert t S)) :
    ∃ f ∈ P, (∀ a ∈ f.vars, a ∈ insert t S) ∧ pderiv t f ∉ P := by
  unfold Independent at hx
  push Not at hx
  obtain ⟨f,hv,hp,hn⟩ := hx
  suffices hh : ∀ k (g : Pol n q), g.totalDegree < k → (∀ a ∈ g.vars, a ∈ insert t S) →
      g ∈ P → g ≠ 0 → ∃ f ∈ P, (∀ a ∈ f.vars, a ∈ insert t S) ∧ pderiv t f ∉ P from
    hh _ f (Nat.lt_succ_self _) hv hp hn
  intro k
  induction k with
  | zero => intro g hg; omega
  | succ k ih =>
    intro g hg hs hm hz
    have ht : t ∈ g.vars := by
      by_contra hh
      apply hz
      refine hi _ (fun a ha => ?_) hm
      rcases Set.mem_insert_iff.mp (hs _ ha) with rfl|h
      · contradiction
      exact h
    by_cases h : pderiv t g ∈ P
    · have hlt := drop_total ht
      exact ih _ (by omega) (fun _ ha => hs _ (derivative_support ha)) h (used ht)
    exact ⟨g,hm,hs,h⟩

lemma singleton_rate {σ : Type} {p : MvPolynomial σ ℝ →+* K} {δ : Derivation ℚ K K}
    {t : σ} {S : Set σ} (h : ∀ a ∈ S, δ (p (X a)) = 0)
    (hc : ∀ r, δ (p (C r)) = 0) (ht : t ∉ S)
    {f : MvPolynomial σ ℝ} (hf : ∀ a ∈ f.vars, a ∈ insert t S) :
    δ (p f) = p (pderiv t f) * δ (p (X t)) := by
  classical
  have hu : f ∈ Algebra.adjoin ℝ (X '' (insert t S)) :=
    (Algebra.adjoin_mono (Set.image_mono (show (f.vars : Set _) ⊆ insert t S from
      fun a ha => hf a ha))) f.mem_supported_vars
  clear hf
  induction hu using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨i,hi,rfl⟩ := hz
    rcases Set.mem_insert_iff.mp hi with rfl|hi
    · simp
    have hn : i ≠ t := fun e => ht (e ▸ hi)
    have hx : δ (p (X i)) = 0 := h _ hi
    rw [hx,pderiv_X,Pi.single_eq_of_ne hn,map_zero,zero_mul]
  | algebraMap r =>
    change δ (p (C r)) = _
    rw [hc]
    simp
  | add x y _ _ hx hy => rw [map_add,map_add,hx,hy,map_add,map_add,add_mul]
  | mul x y _ _ hx hy =>
    rw [map_mul,Derivation.leibniz,hx,hy,pderiv_mul,map_add,map_mul,map_mul,smul_eq_mul,smul_eq_mul]
    ring

lemma one_rate {δ : Derivation ℚ K K} (h : Holds S p δ) (ht : t ∉ S)
    {f : Pol n q} (hf : ∀ a ∈ f.vars, a ∈ insert t S) :
    δ (p f) = p (pderiv t f) * δ (p (X t)) :=
  singleton_rate (fun _ hi => h _ (by simpa using hi)) (fun _ => h _ (by simp)) ht hf

end Gromov.Curved.Conormal.Degeneration
end
