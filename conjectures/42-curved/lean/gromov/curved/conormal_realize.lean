module

public import gromov.curved.conormal_twist
public import gromov.curved.two_frame

@[expose] public section

/-! Every prescribed first and covariant second frame is realizable over an arbitrary frozen connection jet. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal
open MvPolynomial

namespace Ambient
open Gromov.Jets
variable {n q : ℕ}

variable {K : Type} [Field K] (p : Pol n q →+* K)

abbrev Input (n q : ℕ) (K : Type) := Fin q → MI n → K

def setJet (v : Input n q K) : Pol n q →+* K :=
  (eval fun t => v t.1 t.2).comp (freeze p)

lemma at_coord (v : Input n q K) (r : Fin q) {t : MI n} (ht : t ≠ 0) :
    setJet p v (coord r t) = v r t := by simp [setJet,freeze,coord,letters,ht]

@[simp] lemma at_gamma (v : Input n q K) (g : Component q) (b : MI q) :
    setJet p v (gamma n g b) = p (gamma n g b) := by simp [setJet,freeze,letters,gamma]

@[simp] lemma at_U (v : Input n q K) (r : Fin q) (i : Fin n) :
    setJet p v (U r i) = v r (unitMI i) :=
  at_coord p v r (by simpa using inc_ne 0 i)

lemma Z_left (r : Fin q) (j : Fin n) : Z r (.inl j) = U r j := by
  simp [Z,pair,unitRows,Finset.sum_apply,Pi.single_apply]

lemma Z_pair (r : Fin q) (a b : Fin n) :
    Z r (pair a b) = H r a b + if a = b then 0 else H r b a := by
  simp only [Z,pair,unitRows,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,Pi.single_apply,
    smul_eq_mul,Sum.inr.injEq,reduceCtorEq,ite_false,mul_zero,Finset.sum_const_zero,add_zero]
  have h (i j : Fin n) :
      H r i j * (if Sym2.mk a b = Sym2.mk i j then 1 else 0) =
        (if i = a ∧ j = b then H r i j else 0) +
        (if a = b then 0 else if i = b ∧ j = a then H r i j else 0) := by
    simp only [Sym2.eq_iff]
    split_ifs <;> simp only [mul_zero,mul_one,add_zero,zero_add] <;> grind
  simp_rw [h]
  by_cases hab : a = b <;> simp [hab,ite_and,Finset.sum_add_distrib]

lemma Z_right (r : Fin q) (s : SymSlot n) :
    Z r (.inr s) = H r s.out.1 s.out.2 +
      if s.out.1 = s.out.2 then 0 else H r s.out.2 s.out.1 := by
  simpa only [pair,Sym2.mk_fst_out_snd_out] using Z_pair r s.out.1 s.out.2

lemma input (T : Fin q → Vector n K) :
    ∃ v : Input n q K, ∀ r t, setJet p v (Z r t) = T r t := by
  have : CharZero K := (RingHom.charZero_iff
    (p.comp (algebraMap ℚ (Pol n q))).injective).mp inferInstance
  let G := fun r i j => ∑ a, ∑ b, p (gamma n (r,a,b) 0) * T a (.inl i) * T b (.inl j)
  let A := fun r (s : SymSlot n) =>
    if s.out.1 = s.out.2 then T r (.inr s) - G r s.out.1 s.out.2
    else (T r (.inr s) - G r s.out.1 s.out.2 - G r s.out.2 s.out.1) / 2
  let W : Fin q → Option (Tag n) → K := fun r z => match z with
    | none => 0
    | some (.inl j) => T r (.inl j)
    | some (.inr s) => A r s
  let v : Input n q K := fun r => Function.extend FreeMap.code (W r) 0
  have hu (r : Fin q) (i : Fin n) : setJet p v (U r i) = T r (.inl i) := by
    rw [at_U]
    exact FreeMap.code_inj.extend_apply (W r) 0 (some (.inl i))
  have hg (r : Fin q) (i j : Fin n) : setJet p v (Γ r i j) = G r i j := by
    simp only [Γ,map_sum,map_mul,hu,at_gamma,G]
  have hs (r : Fin q) (s : SymSlot n) : setJet p v (coord r (pairIndex s)) = A r s := by
    rw [pairIndex,at_coord p v r (inc_ne _ _)]
    exact FreeMap.code_inj.extend_apply (W r) 0 (some (.inr s))
  refine ⟨v,fun r t => ?_⟩
  rcases t with j|s
  · rw [Z_left,hu]
  rw [Z_right]
  have hv := hs r s
  unfold pairIndex at hv
  by_cases h : s.out.1 = s.out.2
  · rw [ite_eq_left h,add_zero,H,map_add,hv,hg]
    simp [A,h]
  rw [ite_eq_right h,H,H,map_add,map_add,map_add,hv,hg,hg,
    add_comm (unitMI s.out.2) (unitMI s.out.1),hv]
  simp only [A,ite_eq_right h]
  ring

lemma read_single {β : Pol n q →+* K} (r : Fin q) (t : Tag n) :
    read β (Z r) (Pi.single t 1) = β (Z r t) := by
  simp only [read,Pi.single_apply,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true]

lemma make_ray (a : Fin n) (hq : n + slots n ≤ q+1) :
    ∃ v, Ray (setJet p v) := by
  let d := pair a a
  let T := {t : Tag n // t ≠ d}
  have ht : Fintype.card T ≤ Fintype.card (Fin q) := by
    have hh := Fintype.card_subtype_lt (p := fun t => t ≠ d) (x := d) (by simp)
    rw [Fintype.card_fin]
    rw [Fintype.card_sum,Fintype.card_fin,symSlot_card] at hh
    unfold T
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le ht
  let M := fun (t : T) (s : Tag n) =>
    (if s = t.val then (1:K) else 0) - (if s = d then eye n K t.val else 0)
  obtain ⟨v,hv⟩ := input p (Function.extend e M 0)
  refine ⟨v,fun z hz => ⟨z d,?_⟩⟩
  funext t
  by_cases h : t = d
  · simp [h,d]
  let i : T := ⟨t,h⟩
  have hh := hz (e i)
  simp only [read,hv,e.injective.extend_apply,M,sub_mul,ite_mul,one_mul,zero_mul,
    Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true,sub_eq_zero] at hh
  exact hh.trans (mul_comm _ _)

end Ambient

end Gromov.Curved.Conormal
end
