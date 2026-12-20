module

public import gromov.orbit

@[expose] public section

/-! A least-order, least-degree equation at a component has a surviving
top partial. Full first rank forces its order to be at least two. -/

set_option autoImplicit false
noncomputable section

open Gromov.Jets Gromov.TwoJet MvPolynomial

namespace Gromov.Universal

variable {K : Type*} [Field K] [Algebra ℝ K] {n q k a : ℕ}

lemma coeffs_iff {f : RingX n q} :
    f ∈ coeffs n q a ↔ ∀ t ∈ f.vars, allowed a t.2 := by
  have he : generators n q a = X '' {t : Index n q | allowed a t.2} := by
    ext z
    constructor
    · rintro ⟨t,h,rfl⟩
      exact ⟨t,h,rfl⟩
    · rintro ⟨t,h,rfl⟩
      exact ⟨t,h,rfl⟩
  rw [coeffs, he, ← supported_eq_adjoin_X, mem_supported]
  rfl

lemma partial_degree {f : RingX n q} {t : Index n q} (ht : t ∈ f.vars) :
    pderiv t f ≠ 0 ∧ (pderiv t f).totalDegree < f.totalDegree := by
  obtain ⟨m,hm,hm'⟩ := (mem_vars_iff_mem_support t).mp ht
  have hs : Finsupp.single t 1 ≤ m :=
    Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hm'))
  have hn : (pderiv t f).support.Nonempty := by
    refine ⟨m - Finsupp.single t 1, mem_support_iff.mpr ?_⟩
    rw [coeff_pderiv,tsub_add_cancel_of_le hs]
    exact mul_ne_zero (mem_support_iff.mp hm) (by positivity)
  refine ⟨support_nonempty.mp hn,?_⟩
  obtain ⟨b,hb,he⟩ := (pderiv t f).support.exists_mem_eq_sup hn (fun m => m.sum fun _ e => e)
  have he' : b + Finsupp.single t 1 ∈ f.support := by
    rw [mem_support_iff,coeff_pderiv] at hb
    exact mem_support_iff.mpr (left_ne_zero_of_mul hb)
  have hd := le_totalDegree he'
  rw [Finsupp.sum_add_index' (by simp) (by simp), Finsupp.sum_single_index (by simp)] at hd
  rw [totalDegree,he]
  exact hd

lemma partial_mem {f : RingX n q} (hf : f ∈ coeffs n q a) (t : Index n q) :
    pderiv t f ∈ coeffs n q a := by
  unfold coeffs at hf
  induction hf using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨v,h,rfl⟩ := hz
    rw [pderiv_X, Pi.single_apply]
    split <;> simp
  | algebraMap r => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y hx hy dx dy =>
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    exact add_mem (mul_mem hx dy) (mul_mem hy dx)

/-- Active means a polynomial relation has nonzero partial derivative with
respect to a variable of the indicated highest order at the specialization. -/
def Active (p : Point n q K) (a : ℕ) :=
  ∃ f ∈ coeffs n q a, p f = 0 ∧
    ∃ t ∈ level n q a, deg t.2 = a ∧ p (pderiv t f) ≠ 0

def Dependent (p : Point n q K) (a : ℕ) :=
  ∃ f ∈ coeffs n q a, p f = 0 ∧ f ≠ 0

lemma active_exists (p : Point n q K) (h : Dependent p k) :
    ∃ a, 1 ≤ a ∧ a ≤ k ∧ Active p a := by
  classical
  have h₀ : ∃ a, Dependent p a := ⟨k,h⟩
  let a := Nat.find h₀
  have hak : a ≤ k := Nat.find_min' h₀ h
  have hd : Dependent p a := Nat.find_spec h₀
  have hs : ∃ d, ∃ f ∈ coeffs n q a, p f = 0 ∧ f ≠ 0 ∧ f.totalDegree = d := by
    obtain ⟨f,hf,hz,hn⟩ := hd
    exact ⟨_,f,hf,hz,hn,rfl⟩
  obtain ⟨f,hf,hz,hn,he⟩ := Nat.find_spec hs
  have ne : f.vars.Nonempty := by
    by_contra hne
    have hc := vars_eq_empty_iff_eq_C.mp (Finset.not_nonempty_iff_eq_empty.mp hne)
    have hm : algebraMap ℝ K (f.coeff 0) = 0 := by
      rw [hc] at hz
      exact (p.commutes _).symm.trans hz
    have hz' : f.coeff 0 = 0 := (map_eq_zero_iff _ (algebraMap ℝ K).injective).mp hm
    exact hn (hc.trans (by rw [hz',map_zero]))
  have hpos : 1 ≤ a := by
    obtain ⟨t,ht⟩ := ne
    obtain ⟨h1,h2⟩ := coeffs_iff.mp hf t ht
    have := mt (degree_zero t.2) h1
    omega
  have hu : ∃ t ∈ f.vars, deg t.2 = a := by
    by_contra! hno
    have hf' : f ∈ coeffs n q (a-1) := by
      apply coeffs_iff.mpr
      intro t ht
      obtain ⟨hn',hb⟩ := coeffs_iff.mp hf t ht
      exact ⟨hn',by have := hno t ht; omega⟩
    exact Nat.find_min h₀ (show a-1 < a by omega) ⟨f,hf',hz,hn⟩
  obtain ⟨t,ht,ht'⟩ := hu
  refine ⟨a,hpos,hak,f,hf,hz,t,mem_level.mpr (coeffs_iff.mp hf t ht),ht',?_⟩
  intro hp
  obtain ⟨hn',hb⟩ := partial_degree ht
  rw [he] at hb
  exact Nat.find_min hs hb ⟨_,partial_mem hf t,hp,hn',rfl⟩

/-- A bad generic component over the starting ideal has an active
equation of order ≥ 2. At every such order the following layer is constrained. -/
theorem component_layers [CharZero K] (hn : 0 < n) (hq : slots n < q)
    (p : Point n q K) (hk : start n ≤ k)
    (generic : component k p.toRingHom ∈ (contracted n q k).minimalPrimes)
    (bad : contracted n q (k+1) ≤ component (k+1) p.toRingHom)
    (low : Module.finrank K (relations ℝ (twoJet p)) ≤ n) :
    (∃ a, 2 ≤ a ∧ a ≤ k ∧ Active p a) ∧
    (∀ a, 2 ≤ a → a ≤ k → Active p a → ¬ freeLayer p a) := by
  obtain ⟨g,hg,hi,hne⟩ := first_multiplier hq
  have dep : Dependent p k := by
    have hg' := coeff_mono (q := q) hk hg
    have hi' : (⟨g,hg'⟩ : coeffs n q k) ∈ contracted n q k := hi
    exact ⟨g,hg',generic.1.2 hi',hne⟩
  obtain ⟨a,hp,ha,hA⟩ := active_exists p dep
  have full := (good_direction hn hq (twoJet p) low).1
  constructor
  · refine ⟨a,?_,ha,hA⟩
    by_contra! he
    have : a = 1 := by omega
    subst a
    obtain ⟨f,hf,hz,t,ht,_,hw⟩ := hA
    exact hw (first_inactive p generic full ha hf hz t ht)
  · rintro b hb hbk ⟨f,hf,hz,t,ht,he,hw⟩
    exact no_free_extension hn hq p generic bad low hb hbk hf hz t ht he hw

end Gromov.Universal
end
