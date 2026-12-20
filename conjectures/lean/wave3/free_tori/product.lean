module
public import wave3.free_tori.pull
@[expose] public section
noncomputable section
namespace Wave3.FreeTori
variable {I J A B C : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  [Fintype A] [Fintype B] [Fintype C]
  {F : A → Space I → ℝ} {G : B → Space J → ℝ} {W : C → Space (I ⊕ J) → ℝ}

theorem Free.relabel (hf : Free F) (ρ : I ≃ J) :
    Free (fun a => F a ∘ proj ρ) := by
  refine ⟨fun a => (hf.regular a).pull _ ρ.injective,?_⟩
  intro x g h hh
  obtain ⟨c,hc,hd⟩ := hf.onto (proj ρ x) (g ∘ ρ) (fun i j => h (ρ i) (ρ j))
    (fun i j => hh _ _)
  refine ⟨c,?_,?_⟩
  · intro j
    obtain ⟨i,rfl⟩ := ρ.surjective j
    simp only [D_pull (hf.regular _).smooth ρ ρ.injective,Function.comp_apply]
    exact hc i
  · intro i j
    obtain ⟨i,rfl⟩ := ρ.surjective i
    obtain ⟨j,rfl⟩ := ρ.surjective j
    simp only [H_pull (hf.regular _).smooth ρ ρ.injective,Function.comp_apply]
    exact hd i j

def productRows (F : A → Space I → ℝ) (G : B → Space J → ℝ)
    (W : C → Space (I ⊕ J) → ℝ) : A ⊕ B ⊕ C → Space (I ⊕ J) → ℝ :=
  Sum.elim (fun a => F a ∘ proj Sum.inl) (Sum.elim (fun b => G b ∘ proj Sum.inr) W)

theorem product_free (hf : Free F) (hg : Free G) (hw : Cross W) :
    Free (productRows F G W) := by
  constructor
  · rintro (a|b|c)
    · exact (hf.regular a).pull _ Sum.inl_injective
    · exact (hg.regular b).pull _ Sum.inr_injective
    · exact hw.regular c
  intro x g h hh
  obtain ⟨w,hwc⟩ := hw.onto x (fun i j => h (.inl i) (.inr j))
  let p := fun i => g i - ∑ l, w l * D (W l) i x
  let r := fun i j => h i j - ∑ l, w l * H (W l) i j x
  have hr (i j) : r i j = r j i := by
    unfold r
    rw [hh i j]
    congr 1
    exact Finset.sum_congr rfl fun l _ => by rw [H_sym (hw.regular l).smooth i j]
  obtain ⟨u,hu,hu'⟩ := hf.onto (proj Sum.inl x) (p ∘ Sum.inl)
    (fun i j => r (.inl i) (.inl j)) (fun _ _ => hr _ _)
  obtain ⟨v,hv,hv'⟩ := hg.onto (proj Sum.inr x) (p ∘ Sum.inr)
    (fun i j => r (.inr i) (.inr j)) (fun _ _ => hr _ _)
  let c := Sum.elim u (Sum.elim v w)
  have f (i) := (hf.regular i).smooth
  have g' (i) := (hg.regular i).smooth
  have il : Function.Injective (Sum.inl : I → I ⊕ J) := Sum.inl_injective
  have ir : Function.Injective (Sum.inr : J → I ⊕ J) := Sum.inr_injective
  have lr (j : J) : ∀ i : I, (Sum.inl i : I ⊕ J) ≠ .inr j := by simp
  have rl (i : I) : ∀ j : J, (Sum.inr j : I ⊕ J) ≠ .inl i := by simp
  refine ⟨c,?_,?_⟩
  · rintro (i|j)
    · simp [c,productRows,Fintype.sum_sum_type,D_pull (f _) _ il,D_off (g' _) _ _ (rl i),
        hu,p]
    · simp [c,productRows,Fintype.sum_sum_type,D_pull (g' _) _ ir,D_off (f _) _ _ (lr j),
        hv,p]
  · rintro (i|i) (j|j)
    · simp [c,productRows,Fintype.sum_sum_type,H_pull (f _) _ il,H_off (g' _) _ _ _ (rl j),
        hu',r]
    · simp [c,productRows,Fintype.sum_sum_type,H_off (f _) _ _ _ (lr j),
        H_off_left (g' _) _ _ _ (rl i),hwc]
    · simp only [c,productRows,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
        H_off_left (f _) _ _ _ (lr i),H_off (g' _) _ _ _ (rl j),Pi.zero_apply,mul_zero,
        Finset.sum_const_zero,zero_add]
      rw [hh]
      exact (Finset.sum_congr rfl fun l _ => by rw [H_sym (hw.regular l).smooth
        (.inr i) (.inl j)]).trans (hwc j i)
    · simp [c,productRows,Fintype.sum_sum_type,H_pull (g' _) _ ir,H_off (f _) _ _ _ (lr j),
        hv',r]

theorem combine {m n : ℕ} (hm : ExistsFree m) (hn : ExistsFree n) (hw : ExistsCross m n) :
    ExistsFree (m+n) := by
  obtain ⟨I,A,_,_,_,hi,ha,F,hf⟩ := hm
  obtain ⟨J,B,_,_,_,hj,hb,G,hg⟩ := hn
  obtain ⟨I',J',C,_,_,_,_,_,hi',hj',hc,W,hW⟩ := hw
  let l := Fintype.equivOfCardEq (hi.trans hi'.symm)
  let r := Fintype.equivOfCardEq (hj.trans hj'.symm)
  refine ⟨I' ⊕ J',A ⊕ B ⊕ C,inferInstance,inferInstance,inferInstance,
    by simp [hi',hj'],?_,_,product_free (hf.relabel l) (hg.relabel r) hW⟩
  simp only [Fintype.card_sum,ha,hb,hc]
  have even (t : ℕ) : 2 ∣ t*(t+3) := by
    rcases Nat.even_or_odd' t with ⟨k,h|h⟩
    · exact ⟨k*(t+3),by rw [h];ring⟩
    · exact ⟨t*(k+2),by rw [h];ring⟩
  obtain ⟨a,ea⟩ := even m
  obtain ⟨b,eb⟩ := even n
  rw [show (m+n)*(m+n+3) = m*(m+3)+n*(n+3)+2*(m*n) by ring,ea,eb]
  omega
end Wave3.FreeTori
