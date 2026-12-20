module

public import gromov.curved.omission

@[expose] public section

/-! The corrected Hessian is a triangular change of coordinates, even when the map value enters the correction. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Poly
open Gromov.Universal Gromov.Jets Gromov.Curved.Adjoint MvPolynomial

variable {n q k : ℕ}

open Gromov.TwoJet
variable {L : Type} [Field L] [Algebra ℝ L] {a : ℕ} {J : Perturbation n q}

structure Lower (J : Perturbation n q) : Prop where
  mem : ∀ r i j, J r i j ∈ layer n q 1
  symmetric : ∀ r i j, J r i j = J r j i

open Classical in
def incH (J : Perturbation n q) (t : Index n q) : RingX n q :=
  if h : ∃ s : SymSlot n, t.2 = pairIndex s then
    J t.1 h.choose.out.1 h.choose.out.2
  else 0

def tilt (J : Perturbation n q) (p : Point n q L) : Point n q L :=
  aeval fun t => p (X t) + p (incH J t)

lemma inc_low (J : Perturbation n q) (t : Index n q) (ht : deg t.2 ≤ 1) :
    incH J t = 0 := by
  unfold incH
  apply dite_eq_right
  rintro ⟨s,h⟩
  rw [h,pair_degree] at ht
  omega

lemma inc_pair (h : Lower J) (r : Fin q) (i j : Fin n) :
    incH J (r,unitMI j + unitMI i) = J r i j := by
  have he : ∃ s : SymSlot n, unitMI j + unitMI i = pairIndex s :=
    ⟨Sym2.mk i j,(double_slot i j _).mpr rfl⟩
  unfold incH
  rw [dite_eq_left he]
  have hs := (double_slot i j _).mp he.choose_spec
  rcases Sym2.eq_iff.mp ((Sym2.mk_fst_out_snd_out he.choose).trans hs.symm) with
    ⟨a,b⟩ | ⟨a,b⟩
  · rw [a,b]
  · rw [a,b,h.symmetric]

lemma inc_mem (h : Lower J) (t : Index n q) : incH J t ∈ subringOf (indices n q 1) := by
  change incH J t ∈ (subringOf (indices n q 1)).toSubring
  rw [level_ident,incH]
  split
  · exact h.mem _ _ _
  · exact zero_mem _

lemma tilt_first (J : Perturbation n q) (p : Point n q L) (r : Fin q) (i : Fin n) :
    tilt J p (U r i) = p (U r i) := by
  rw [U,tilt,aeval_X,inc_low J _ (single_deg i).le,map_zero,add_zero]

lemma tilt_second (h : Lower J) (p : Point n q L) (r : Fin q) (i j : Fin n) :
    tilt J p (total q i (U r j)) = p (hess J r i j) := by
  rw [U,total_X,tilt,aeval_X,inc_pair h,hess,map_add]

def infinitesimal (p : Point n q L) (f : RingX n q) (a : ℕ) :
    (Index n q → L) →ₗ[L] L :=
  ∑ t ∈ indices n q a, p (pderiv t f) • LinearMap.proj t

lemma infinitesimal_apply (p : Point n q L) (f : RingX n q) (a : ℕ) (u : Index n q → L) :
    infinitesimal p f a u = ∑ t ∈ indices n q a, p (pderiv t f) * u t := by
  simp [infinitesimal,LinearMap.sum_apply]

lemma field_change (p : Point n q L) {f : RingX n q} (hf : f ∈ subringOf (indices n q a))
    (δ : Derivation ℝ L L) :
    infinitesimal p f a (fun t => δ (p (X t))) = δ (p f) := by
  rw [infinitesimal_apply]
  rw [subringOf,supported_eq_adjoin_X] at hf
  induction hf using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨t,ht,rfl⟩ := hz
    rw [Finset.sum_eq_single_of_mem t ht]
    · simp
    · intro u _ hu
      rw [pderiv_X_of_ne (Ne.symm hu),map_zero,zero_mul]
  | algebraMap r => simp
  | add f g _ _ ha hb => simp only [map_add,add_mul,Finset.sum_add_distrib,ha,hb]
  | mul f g _ _ ha hb =>
    simp only [Derivation.leibniz,smul_eq_mul,map_add,map_mul,add_mul,mul_assoc,
      Finset.sum_add_distrib,← Finset.mul_sum,ha,hb]

def transform (p : Point n q L) (J : Perturbation n q) :
    (Index n q → L) →ₗ[L] (Index n q → L) :=
  LinearMap.id + LinearMap.pi fun t => infinitesimal p (incH J t) 1

lemma transform_apply (p : Point n q L) (J : Perturbation n q) (u : Index n q → L) (t) :
    transform p J u t = u t + ∑ v ∈ indices n q 1, p (pderiv v (incH J t)) * u v :=
  congrArg (u t + ·) (infinitesimal_apply _ _ _ _)

lemma transform_onto (p : Point n q L) (J : Perturbation n q) :
    Function.Surjective (transform p J) := by
  intro u
  let v : Index n q → L := fun t => u t - infinitesimal p (incH J t) 1 u
  have he (t) (ht : t ∈ indices n q 1) : v t = u t := by
    simp [v,inc_low J t (included.mp ht),infinitesimal_apply]
  refine ⟨v,funext fun t => ?_⟩
  rw [transform_apply,Finset.sum_congr rfl (fun b hb => congrArg
    (p (pderiv b (incH J t)) * ·) (he b hb)),← infinitesimal_apply]
  exact sub_add_cancel _ _

lemma transform_actual (h : Lower J) (p : Point n q L) (δ : Derivation ℝ L L) :
    transform p J (fun t => δ (p (X t))) = fun t => δ (tilt J p (X t)) := by
  funext t
  change δ (p (X t)) + infinitesimal p (incH J t) 1 _ = _
  rw [field_change p (inc_mem h t),tilt,aeval_X,map_add]

lemma transform_agree (p : Point n q L) {u v : Index n q → L}
    (huv : ∀ j ∈ indices n q 2, u j = v j) (t : Index n q) (ht : t ∈ level n q 2) :
    transform p J u t = transform p J v t := by
  rw [transform_apply,transform_apply,huv t (included.mpr (mem_level.mp ht).2)]
  exact congrArg (v t + ·) (Finset.sum_congr rfl fun j hj => congrArg (p (pderiv j (incH J t)) * ·)
    (huv j (included.mpr ((included.mp hj).trans (by decide)))))

open LinearMap Module in
theorem corrected_defect [CharZero L] (h : Lower J) (p : Point n q L)
    {B : Finset (Index n q)} (hb : Omit p B) :
    finrank L (relations ℝ (twoJet (tilt J p))) ≤ B.card := by
  let T := relations ℝ (twoJet (tilt J p))
  let M : T →ₗ[L] Dual L (B → L) := {
    toFun := fun t => (form t.val).comp ((transform p J).comp (extendZero B))
    map_add' := by intros; apply LinearMap.ext; intro z; simp
    map_smul' := by intros; apply LinearMap.ext; intro z; simp }
  have inj : Function.Injective M := by
    apply (injective_iff_map_eq_zero _).mpr
    intro t ht
    apply Subtype.ext
    apply trace_separates
    intro z
    obtain ⟨u,rfl⟩ := transform_onto p J z
    obtain ⟨δ,hδ⟩ := prescribe p (hb (indices n q 2 \ B) Finset.sdiff_disjoint) u
    let w (i : Index n q) := δ (p (X i))
    have hw : form t.val (transform p J w) = 0 := by
      rw [show w = (fun i => δ (p (X i))) from rfl,transform_actual h,← trace_vary]
      have ht' : t.val ∈ relations ℝ (twoJet (tilt J p)) := t.property
      simp only [relations, Submodule.mem_iInf, LinearMap.mem_ker] at ht'
      exact ht' δ
    let y : B → L := fun i => u i - w i
    have e : form t.val (transform p J (extendZero B y)) = 0 := LinearMap.congr_fun ht y
    have hz : form t.val (transform p J u) = form t.val (transform p J (extendZero B y + w)) := by
      apply form_congr
      apply transform_agree
      intro i hi
      by_cases his : i ∈ B
      · simp [extendZero,his,y]
      · simp [extendZero,his,w,hδ i (Finset.mem_sdiff.mpr ⟨hi,his⟩)]
    rw [hz,map_add,map_add,e,hw,add_zero]
  have bd := LinearMap.finrank_le_finrank_of_injective inj
  rw [Subspace.dual_finrank_eq,Module.finrank_pi,Fintype.card_coe] at bd
  exact bd

end Gromov.Curved.Poly
end
