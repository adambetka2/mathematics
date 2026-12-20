module

public import gromov.curved.seed
public import gromov.plan

@[expose] public section

/-! Transposition of the perturbed adjoint on any commuting differential algebra. The signs match the lowered metric differential. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Poly
open Gromov.Universal Gromov.Jets Gromov.Curved.Adjoint MvPolynomial

variable {n q k : ℕ}

variable {S : Type*} [CommRing S] [Algebra ℝ S]

def sym (J : Perturbation n q) (r : Fin q) (s : SymSlot n) : RingX n q :=
  J r s.out.1 s.out.2 + J r s.out.2 s.out.1

lemma zeroth_eq (J : Perturbation n q) (r : Fin q) :
    Stack.zeroth J Sym2.mk (weighted q) r = ∑ s, sym J r s • valueRow q s := by
  let w (i j : Fin n) := J r i j • valueRow q (Sym2.mk i j)
  have he (s : SymSlot n) : sym J r s • valueRow q s =
      w s.out.1 s.out.2 + w s.out.2 s.out.1 := by
    unfold w sym
    rw [add_smul,Sym2.mk_fst_out_snd_out,Sym2.eq_swap (a := s.out.2),Sym2.mk_fst_out_snd_out]
  simp_rw [he]
  rw [double_count]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i = j <;> simp [weighted_mk,h,w,smul_add]

def formal (J : Perturbation n q) : Plan n q → Row n q
  | .zero => 0
  | .add a b => formal J a + formal J b
  | .scale f a => f • formal J a
  | .word r l => wordD q l (rows J r)

def Inverse (J : Perturbation n q) (A : Plan.System n q) (b : RingX n q) : Prop :=
  ∀ s, formal J (A s) = b • valueRow q s

lemma represents {J : Perturbation n q} (w : Row n q) (hw : w ∈ equations (rows J)) :
    ∃ a : Plan n q, formal J a = w := by
  unfold equations at hw
  induction hw using Submodule.span_induction with
  | mem w hw => obtain ⟨r,l,rfl⟩ := hw; exact ⟨.word r l,rfl⟩
  | zero => exact ⟨.zero,rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := hy
    exact ⟨.add a b,rfl⟩
  | smul f x _ hx =>
    obtain ⟨a,rfl⟩ := hx
    exact ⟨.scale f a,rfl⟩

lemma of_multiplier {J : Perturbation n q} {b : RingX n q} (hb : b ∈ I J) :
    ∃ A : Plan.System n q, Inverse J A b := by
  choose A hA using fun s => represents (b • valueRow q s) (hb s)
  exact ⟨A,hA⟩

theorem instructions (hq : slots n < q) {J : Perturbation n q}
    (hJ : ∀ r i j, J r i j ∈ layer n q 1) :
    ∃ (b : RingX n q) (A : Plan.System n q), b ≠ 0 ∧ Inverse J A b := by
  obtain ⟨b,hb,hne⟩ := seed hq hJ
  obtain ⟨A,ha⟩ := of_multiplier hb
  exact ⟨b,A,hne,ha⟩

variable (P : Realization n q S) (J : Perturbation n q)

def operator (s : SymSlot n) : (Fin q → S) →+ S where
  toFun := fun Y => P.metric s Y - ∑ r, P.ev (sym J r s) * Y r
  map_zero' := by simp
  map_add' := by
    intro x y
    simp only [map_add,Pi.add_apply,mul_add,Finset.sum_add_distrib]
    abel

lemma word (s : SymSlot n) (r : Fin q) (h : S) :
    P.adj s h (rows J r) = operator P J s (Pi.single r (-h)) := by
  rw [rows,zeroth_eq,map_add,P.adj_F,map_sum]
  simp only [P.adj_value,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  change _ = P.metric _ _ - ∑ t, P.ev (sym J t s) * ((Pi.single r (-h) : Fin q → S) t)
  simp [Pi.single_apply]

theorem transpose (a : Plan n q) (s : SymSlot n) (h : S) :
    operator P J s (Plan.run P a h) = P.adj s h (formal J a) := by
  induction a generalizing h with
  | zero => simp [Plan.run,formal]
  | add a b ha hb => rw [Plan.run,formal,map_add,map_add,ha,hb]
  | scale f a ha => rw [Plan.run,formal,ha,P.adj_scale]
  | word r l => rw [Plan.run,formal,P.adj_word,word]

variable {J}

theorem right_inverse {A : Plan.System n q} {b : RingX n q} (ha : Inverse J A b)
    (c : S) (hc : P.ev b * c = 1) (h : SymSlot n → S) (s : SymSlot n) :
    operator P J s (Plan.solve P A c h) = h s := by
  simp only [Plan.solve,map_sum,transpose,ha _,P.adj_value,← mul_assoc,hc,one_mul]
  simp

/-- Without division, a single output slot can realize the denominator. -/
theorem witness {b : RingX n q} (hb : b ∈ I J) (s : SymSlot n) :
    ∃ V : Fin q → S, operator P J s V = P.ev b := by
  obtain ⟨A,hA⟩ := of_multiplier hb
  exact ⟨Plan.run P (A s) 1,by rw [transpose,hA _,P.adj_value]; simp⟩

end Gromov.Curved.Poly
end
