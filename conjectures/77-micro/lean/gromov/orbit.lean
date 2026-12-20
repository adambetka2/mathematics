module

public import gromov.bridge

@[expose] public section

/-! Infinitesimal changes of target coordinates preserve the multiplier
ideal, hence also the ideal of each component after finite contraction.
At full first rank these changes span every variation of the first jet. -/

set_option autoImplicit false
noncomputable section

open Gromov.Jets Gromov.TwoJet MvPolynomial

namespace Gromov.Universal

variable {K : Type*} [Field K] [Algebra ℝ K] {n q k a : ℕ}

def shear (n : ℕ) (r s : Fin q) : Derivation ℝ (RingX n q) (RingX n q) :=
  MvPolynomial.mkDerivation ℝ (fun t => if t.1 = r then X (s,t.2) else 0)

lemma shear_X (r s v : Fin q) (b : MI n) :
    shear n r s (X (v,b)) = if v = r then X (s,b) else 0 :=
  MvPolynomial.mkDerivation_X _ _ _

lemma shear_closed (r s : Fin q) {f : RingX n q} (hf : f ∈ coeffs n q k) :
    shear n r s f ∈ coeffs n q k := by
  unfold coeffs at hf
  induction hf using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨⟨v,b⟩,h,rfl⟩ := hz
    rw [shear_X]
    split
    · exact coeff_X s h
    · exact zero_mem _
  | algebraMap r => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y hx hy dx dy =>
    rw [Derivation.leibniz, smul_eq_mul,smul_eq_mul]
    exact add_mem (mul_mem hx dy) (mul_mem hy dx)

lemma shear_total (r s : Fin q) (i : Fin n) (f : RingX n q) :
    shear n r s (total q i f) = total q i (shear n r s f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | mul_X f t hf =>
    obtain ⟨v,b⟩ := t
    have hg : shear n r s (total q i (X (v,b))) = total q i (shear n r s (X (v,b))) := by
      by_cases h : v = r <;> simp [shear_X,h]
    simp only [Derivation.leibniz, smul_eq_mul,map_add,hf,hg]
    ring

def action (n : ℕ) (r s : Fin q) : Row n q →+ Row n q :=
  Finsupp.mapRange.addMonoidHom (shear n r s).toLinearMap.toAddMonoidHom

lemma action_single (r s : Fin q) (d : Slot n) (f : RingX n q) :
    action n r s (Finsupp.single d f) = Finsupp.single d (shear n r s f) :=
  by
    change Finsupp.mapRange (shear n r s) (map_zero _) _ = _
    rw [Finsupp.mapRange_single]

lemma action_product (r s : Fin q) (f : RingX n q) (w : Row n q) :
    action n r s (f • w) = shear n r s f • w + f • action n r s w := by
  apply Finsupp.ext
  intro t
  change shear n r s (f • w t) = shear n r s f • w t + f • shear n r s (w t)
  rw [smul_eq_mul, Derivation.leibniz, add_comm, smul_eq_mul, mul_comm (w t)]
  rfl

lemma action_next (r s : Fin q) (i : Fin n) (w : Row n q) :
    action n r s (next q i w) = next q i (action n r s w) := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp only [map_add,hu,hv]
  | single t f => rw [next_single, map_add, action_single, action_single,
      action_single, next_single,shear_total]

lemma action_word (r s : Fin q) (w : Row n q) (l : List (Fin n)) :
    action n r s (wordD q l w) = wordD q l (action n r s w) := by
  induction l generalizing w with
  | nil => rfl
  | cons i l ih =>
    change action n r s (wordD q l (next q i w)) = wordD q l (next q i (action n r s w))
    rw [ih,action_next]

lemma action_F (r s v : Fin q) :
    action n r s (F n q v) = if v = r then F n q s else 0 := by
  by_cases h : v = r <;> simp [F, summand, action_next, action_single, shear_X,h]

lemma action_equations (r s : Fin q) (w : Row n q) (hw : w ∈ equations (F n q)) :
    action n r s w ∈ equations (F n q) := by
  unfold equations at hw
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨v,l,rfl⟩ := hw
    rw [action_word,action_F]
    split
    · exact word_mem _ _ _
    · simp
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x hx ih =>
    rw [action_product]
    exact (equations _).add_mem ((equations _).smul_mem _ hx) ((equations _).smul_mem _ ih)

theorem shear_ideal (r s : Fin q) (f : RingX n q) (hf : f ∈ ideal n q) :
    shear n r s f ∈ ideal n q := by
  intro d
  have he := action_equations r s _ (hf d)
  simpa [action_product,valueRow,action_single] using he

/-- Derivative stability of a minimal prime. The coefficient by which
a power was cleared may vanish on other components. -/
theorem shear_minimal [CharZero K] (p : Point n q K)
    (generic : component k p.toRingHom ∈ (contracted n q k).minimalPrimes)
    (f : RingX n q) (hf : f ∈ coeffs n q k) (hz : p f = 0)
    (r s : Fin q) : p (shear n r s f) = 0 := by
  by_contra hn
  let D := shear n r s
  have induction_step (m : ℕ) (g : RingX n q) (hg : g ∈ coeffs n q k)
      (hm : f^m * g ∈ ideal n q) : p g = 0 := by
    induction m generalizing g with
    | zero =>
      have h : (⟨g,hg⟩ : coeffs n q k) ∈ contracted n q k := by
        change g ∈ ideal n q
        simpa using hm
      exact generic.1.2 h
    | succ m ih =>
      let y := f * D g + (m+1 : RingX n q) * g * D f
      have hy : y ∈ coeffs n q k := by
        exact add_mem (mul_mem hf (shear_closed r s hg))
          (mul_mem (mul_mem (add_mem (natCast_mem _ _) (one_mem _)) hg) (shear_closed r s hf))
      have he : f^m * y = D (f^(m+1)*g) := by
        unfold y
        rw [Derivation.leibniz, Derivation.leibniz_pow, Nat.add_sub_cancel, nsmul_eq_mul,
          Nat.cast_add, Nat.cast_one, pow_succ]
        simp only [smul_eq_mul]
        ring
      have h := ih y hy (he.symm ▸ shear_ideal r s _ hm)
      simp only [y,map_add,map_mul,hz,zero_mul,zero_add,map_natCast,map_one] at h
      have hm' : (m:K)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
      exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hn)).resolve_left hm'
  have hfp : (⟨f,hf⟩ : coeffs n q k) ∈ component k p.toRingHom := hz
  obtain ⟨d,hd,m,hm⟩ := separate_component generic hfp
  have he : (f*d.val)^m ∈ ideal n q := hm
  rw [mul_pow] at he
  have hd0 : p d.val ≠ 0 := hd
  exact (pow_ne_zero m hd0) ((map_pow p d.val m).symm.trans
    (induction_step m _ (pow_mem d.property m) he))


lemma degree_zero (b : MI n) (hb : deg b = 0) : b = 0 := by
  ext i
  exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f := b)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hb.le)

lemma first_index (b : MI n) (hb : allowed 1 b) : ∃ i, b = unitMI i := by
  induction b using mi_induction with
  | base => exact (hb.1 rfl).elim
  | step a i _ =>
    have h := hb.2
    rw [deg_step] at h
    exact ⟨i, by rw [degree_zero a (by omega),zero_add]⟩

lemma unit_inj {i j : Fin n} : unitMI i = unitMI j ↔ i = j := by
  refine ⟨?_, congrArg unitMI⟩
  intro h
  by_contra e
  have he := congrFun h i
  simp [unitMI,e] at he

lemma shear_first (r s : Fin q) {f : RingX n q} (hf : f ∈ coeffs n q 1) :
    shear n r s f = ∑ i, U s i * pderiv (r,unitMI i) f := by
  unfold coeffs at hf
  induction hf using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨⟨v,b⟩,h,rfl⟩ := hz
    obtain ⟨i,rfl⟩ := first_index b h
    by_cases e : v = r <;>
      simp [shear_X,pderiv_X,Pi.single_apply,unit_inj,e,U]
  | algebraMap r => simp
  | add x y _ _ hx hy => simp [hx,hy,mul_add,Finset.sum_add_distrib]
  | mul x y _ _ hx hy =>
    simp only [Derivation.leibniz,smul_eq_mul,hx,hy,Finset.mul_sum,mul_add,
      Finset.sum_add_distrib]
    apply congrArg₂ (· + ·)
    · exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
    · exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- A minimal component at a full-rank jet has no active equation of
order one. This includes components cut out with multiplicity. -/
theorem first_inactive [CharZero K] (p : Point n q K)
    (generic : component k p.toRingHom ∈ (contracted n q k).minimalPrimes)
    (full : Function.Injective (first (twoJet p))) (hk : 1 ≤ k)
    {f : RingX n q} (hf : f ∈ coeffs n q 1) (hz : p f = 0)
    (u : Index n q) (hu : u ∈ level n q 1) : p (pderiv u f) = 0 := by
  obtain ⟨r,b⟩ := u
  obtain ⟨i,rfl⟩ := first_index b (mem_level.mp hu)
  let v : Vec K n := fun i => p (pderiv (r,unitMI i) f)
  have he : v = 0 := by
    apply full
    rw [map_zero]
    ext s
    rw [first_eval]
    have h := shear_minimal p generic f (coeff_mono hk hf) hz r s
    rw [shear_first r s hf,map_sum] at h
    simp only [map_mul] at h
    exact h
  exact congrFun he i

end Gromov.Universal
end
