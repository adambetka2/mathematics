module

public import gromov.curved.quadratic.tight
public import gromov.curved.conormal_cubic

@[expose] public section

/-! At equality every pure cubic motion extends to a field derivative fixing the covector. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Quadratic


open Ambient Ambient.Adapter Matrix LinearMap Module Gromov.Jets
variable {n q budget : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {M : Matrix ν (SymSlot n) K} {b c : Sym n K} {t : SymSlot n}

open MvPolynomial
variable {ι : Type} [Fintype ι] {A : Adapter p ν}

omit [CharZero K] in
lemma finite_cubic (f : ι → Pol n q) (l : Fin q) (u : Fin n → Pol n q) (i : Fin n) :
    ∃ (s : Finset (Address n q)) (v : ↥s → Universal.Index n q) (a : ↥s → K),
      (∀ j, (v j).2 ≠ 0) ∧ ∀ j, p (vertical l u 1 (f j)) =
        ∑ k, a k * p (Ambient.diff (v k) (f j)) := by
  classical
  let s := Finset.univ.biUnion (fun j => (f j).vars)
  let d := Ambient.motion l u 1
  let v : Address n q → Universal.Index n q
    | .inl (r,a) => if a = 0 then (l,unitMI i) else (r,a)
    | .inr _ => (l,unitMI i)
  have hi : unitMI i ≠ 0 := by
    intro he
    simpa [unitMI] using congrFun he i
  refine ⟨s,fun k => v k.val,fun k => p (d (X k.val)),?_,fun j => ?_⟩
  · intro j
    rcases j with ⟨⟨r,a⟩|⟨r,a⟩,_⟩
    · simp only [v]; split <;> first | exact hi | assumption
    · exact hi
  change p (d (f j)) = _
  rw [decompose,map_sum]
  have hs : (f j).vars ⊆ s := Finset.subset_biUnion_of_mem (fun j => (f j).vars)
    (Finset.mem_univ j)
  rw [Finset.sum_subset hs (by
    intro x _ hx
    rw [pderiv_eq_zero_of_notMem_vars hx,mul_zero,map_zero])]
  rw [← Finset.sum_attach]
  apply Finset.sum_congr rfl
  rintro ⟨⟨r,a⟩|⟨g,a⟩,_⟩ _
  · by_cases ha : a = 0
    · subst a
      have hh : d (X (.inl (r,0))) = 0 := by
        change Ambient.motion l u 1 (Ambient.coord r 0) = 0
        simp [move_coord,deg]
      simp only [hh,map_zero,zero_mul]
    · simp only [map_mul,v,ite_eq_right ha,Ambient.diff]
  · have hh : d (X (.inr (g,a))) = 0 := move_gamma _ _ _ _ _
    simp only [hh,map_zero,zero_mul]

abbrev Mix (n : ℕ) (ν K : Type) := Matrix ν (SymSlot n) K × K

def buttons (A : Adapter p ν) (z : ν × SymSlot n) : Dual K (Mix n ν K) where
  toFun := fun e => e.1 z.1 z.2 / (p A.scale * weight z.2 K)
  map_add' := by intros; simp [add_div]
  map_smul' := by intros; simp [mul_div_assoc]

def key (A : Adapter p ν) (z : ν × SymSlot n) := (A.index z.1,pairIndex z.2)

lemma press (A : Adapter p ν) (e : Mix n ν K) (l : ν) (s : SymSlot n) :
    (∑ z, buttons A z e * p (Ambient.diff (key A z) (A.normalEntry l s))) = e.1 l s := by
  classical
  have hu : p A.scale * weight s K ≠ 0 := by
    apply mul_ne_zero A.unit
    unfold weight
    split <;> norm_num
  rw [Finset.sum_eq_single_of_mem (l,s) (Finset.mem_univ _)]
  · simp [buttons,key,A.entry_change,div_mul_cancel₀ _ hu]
  · rintro ⟨k,r⟩ _ hn
    simp [key,A.entry_change,hn]

theorem Tight.finite (h : Tight A.mat ξ b c t budget) (hf : Slice.Freedom p ξ budget)
    (l : Fin q) (u : Fin n → Pol n q) (f : ι → Pol n q) :
    ∃ δ : Derivation ℚ K K, (∀ i, δ (ξ i) = 0) ∧
      ∀ j, δ (p (f j)) = p (vertical l u 1 (f j)) := by
  classical
  obtain ⟨i,hi⟩ : ∃ i, ξ i ≠ 0 := by by_contra! hz; exact h.ne (funext hz)
  let g : (ν × SymSlot n) ⊕ ι → Pol n q :=
    Sum.elim (fun z => A.normalEntry z.1 z.2) f
  obtain ⟨s,v,a,hv,ha⟩ := finite_cubic (p := p) g l u i
  let G : (ν × SymSlot n) ⊕ ι ⊕ ↥s → Pol n q :=
    Sum.elim (fun z => A.normalEntry z.1 z.2) (Sum.elim f (fun _ => 0))
  let V : (ν × SymSlot n) ⊕ ι ⊕ ↥s → Universal.Index n q :=
    Sum.elim (key A) (Sum.elim (fun _ => (l,unitMI i)) v)
  let W : (ν × SymSlot n) ⊕ ι ⊕ ↥s → Dual K (Mix n ν K) :=
    Sum.elim (buttons A) (Sum.elim (fun _ => 0) (fun k => a k • LinearMap.snd _ _ _))
  have hV : ∀ j, (V j).2 ≠ 0 := by
    rintro (z|j|k)
    · exact inc_ne _ _
    · change unitMI i ≠ 0
      intro he; simpa [unitMI] using congrFun he i
    · exact hv k
  obtain ⟨obs,ho⟩ := hf G V hV W
  have he (e) (j) :
      (∑ k, W k e * p (Ambient.diff (V k) (g j))) =
        (∑ z, buttons A z e * p (Ambient.diff (key A z) (g j))) +
        p (vertical l u 1 (g j)) * e.2 := by
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type,ha,Finset.sum_mul]
    simp only [W,V,Sum.elim_inl,Sum.elim_inr,LinearMap.zero_apply,zero_mul,
      Finset.sum_const_zero,zero_add,LinearMap.smul_apply,LinearMap.snd_apply,smul_eq_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    ring
  let L : Mix n ν K →ₗ[K] Matrix ν (SymSlot n) K := LinearMap.fst _ _ _
  have hs : Function.Surjective L := fun B => ⟨(B,0),rfl⟩
  have hm (e) (hc : obs e = 0) : ∃ δ : Derivation ℚ K K,
      (∀ i j, δ (A.mat i j) = L e i j) ∧ (∀ i, δ (ξ i) = 0) := by
    obtain ⟨δ,hd,hδ⟩ := ho e hc
    refine ⟨δ,fun r j => ?_,hd⟩
    exact (hδ (.inl (r,j))).trans ((he e (.inl (r,j))).trans (by
      simp only [g,Sum.elim_inl,press,A.fixed_entry,map_zero,zero_mul,add_zero]; rfl))
  have hz : obs (0,1) = 0 :=
    h.saturate obs L hs hm (0,1) (map_zero (Compatible A.mat ξ b c))
  obtain ⟨δ,hd,hδ⟩ := ho _ hz
  refine ⟨δ,hd,fun j => ?_⟩
  exact (hδ (.inr (.inl j))).trans ((he (0,1) (.inr j)).trans (by
    simp [g,buttons]))

lemma finite_eval (d : Derivation ℚ (Pol n q) (Pol n q))
    (F : MvPolynomial (Fin n) (Pol n q)) :
    ∃ S : Finset (Pol n q), ∀ δ : Derivation ℚ K K,
      (∀ i, δ (ξ i) = 0) → (∀ f ∈ S, δ (p f) = p (d f)) →
      δ (eval₂Hom p ξ F) = eval₂Hom p ξ (dx d F) := by
  classical
  induction F using MvPolynomial.induction_on with
  | C f =>
    refine ⟨{f},fun δ _ hd => ?_⟩
    rw [dx_C,eval₂Hom_C,eval₂Hom_C,hd _ (Finset.mem_singleton_self _)]
  | add F G h k =>
    obtain ⟨s,hs⟩ := h
    obtain ⟨t,ht⟩ := k
    refine ⟨s ∪ t,fun δ hδ hd => ?_⟩
    rw [map_add,map_add,dx_add,map_add,
      hs δ hδ (fun f hf => hd _ (Finset.mem_union_left _ hf)),
      ht δ hδ (fun f hf => hd _ (Finset.mem_union_right _ hf))]
  | mul_X F i h =>
    obtain ⟨s,hs⟩ := h
    refine ⟨s,fun δ hδ hd => ?_⟩
    rw [map_mul,eval₂Hom_X',Derivation.leibniz,hδ,smul_zero,zero_add,hs δ hδ hd,
      smul_eq_mul,dx_mul,dx_X,mul_zero,add_zero,map_mul,eval₂Hom_X',mul_comm]

theorem Tight.cubic (h : Tight A.mat ξ b c t budget) (hf : Slice.Freedom p ξ budget) : Cubic p ξ := by
  intro l u
  apply extend (p := eval₂Hom p ξ) (Slice.lift (vertical l u 1))
  intro F hF
  obtain ⟨s,hs⟩ := finite_eval (p := p) (ξ := ξ) (vertical l u 1) F
  obtain ⟨δ,hδ,hd⟩ := h.finite hf l u (fun j : ↥s => j.val)
  have he := hs δ hδ (fun f h => hd ⟨f,h⟩)
  rw [hF,map_zero] at he
  exact he.symm

end Gromov.Curved.Conormal.Quadratic
end
