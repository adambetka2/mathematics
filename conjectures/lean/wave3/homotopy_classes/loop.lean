module
public import wave3.homotopy_classes.clear
public import wave3.homotopy_classes.rotation
@[expose] public section
noncomputable section
namespace Wave3.Classes
open Wave3.FreeTori Matrix Real
variable {I J : Type} [DecidableEq I] [Fintype J] [LinearOrder J]
  {a : Space I → ℝ} {L : ℝ → Mat J}

lemma eliminate (hcard : 3 ≤ Fintype.card J) (h : Circuit L) (ha : Phase a)
    {i j : J} (hij : i < j) (prev : ∀ t r c, c < i → c < r → L t r c = 0) :
    ∃ B : ℝ → Mat J, Circuit B ∧ Deforms (fun x => L (2*a x)) (fun x => B (2*a x)) ∧
      (∀ t, B t j i = 0) ∧ (∀ t r c, c < i → c < r → B t r c = 0) ∧
      (∀ t r, i < r → r ≠ j → B t r i = L t r i) := by
  obtain ⟨M,hm,h₁,hp,hs⟩ := pivot h ha hij.ne
  obtain ⟨c,s,hc,hd,hu,he⟩ := circles hm hp
  let G := fun t => givens i j (c t) (s t)
  have hg (t) : (G t).det ≠ 0 := by
    have d := givens_even hcard hij.ne (a := fun _ : Space I => t/2)
      continuous_const (fun _ _ => ⟨0,by simp⟩)
      hc.smooth.continuous hd.smooth.continuous hc.period hd.period hu
    simpa [G,show 2*(t/2) = t by ring] using d.symm.end_det 0
  have hh := givens_even hcard hij.ne ha.cont ha.shift hc.smooth.continuous
    hd.smooth.continuous hc.period hd.period hu
  refine ⟨fun t => G t * M t,givens_smooth hm hc hd (fun t => by
    rw [det_mul]; exact mul_ne_zero (hg t) (hm.det t)),h₁.trans ?_,?_,?_,?_⟩
  · simpa only [one_mul,G] using hh.symm.mul (hm.refl ha)
  · intro t
    dsimp only [G]
    rw [givens_apply]
    simp [hij.ne',he]
  · intro t r k hk hr
    have H (l) (hl : k < l) : M t l k = 0 :=
      (hs t l k (.inl hk.ne)).trans (prev t l k hk hl)
    dsimp only [G]
    rw [givens_apply,H i hk,H j (hk.trans hij),H r hr]
    simp
  · intro t r hr hne
    dsimp only [G]
    rw [givens_apply,ite_eq_right hr.ne',ite_eq_right hne]
    exact hs t r i (.inr ⟨hr.ne',hne⟩)

lemma triangularize (hcard : 3 ≤ Fintype.card J) (ha : Phase a)
    (s : Finset (J × J)) (L : ℝ → Mat J) (h : Circuit L)
    (full : ∀ j i, (j,i) ∈ s → i < j → ∀ r c, i < c → c < r → (r,c) ∈ s)
    (hs : ∀ r c, c < r → (r,c) ∉ s → ∀ t, L t r c = 0) :
    ∃ B : ℝ → Mat J, Circuit B ∧ Deforms (fun x => L (2*a x)) (fun x => B (2*a x)) ∧
      ∀ t, (B t).IsUpperTriangular := by
  classical
  induction s using Finset.strongInductionOn generalizing L with
  | _ s ih =>
    by_cases hn : (s.filter fun p => p.2 < p.1).Nonempty
    · obtain ⟨⟨j,i⟩,hp,hmin⟩ := Finset.exists_min_image _ Prod.snd hn
      obtain ⟨hm,hij⟩ := Finset.mem_filter.mp hp
      have prev (t r c) (hc : c < i) (hr : c < r) : L t r c = 0 :=
        hs r c hr (fun e => hc.not_ge (hmin (r,c) (Finset.mem_filter.mpr ⟨e,hr⟩))) t
      obtain ⟨M,hM,d,z,p,q⟩ := eliminate hcard h ha hij prev
      have he (r c) (hr : c < r) (e : (r,c) ∉ s.erase (j,i)) (t) : M t r c = 0 := by
        rcases lt_trichotomy c i with hc|rfl|hc
        · exact p t r c hc hr
        · by_cases eq : r = j
          · subst r; exact z t
          rw [q t r hr eq]
          exact hs r c hr (fun k => e (Finset.mem_erase.mpr ⟨by simp [eq],k⟩)) t
        · exact (e (Finset.mem_erase.mpr ⟨by simp [hc.ne'],full j i hm hij r c hc hr⟩)).elim
      have full' (l k) (hle : (l,k) ∈ s.erase (j,i)) (hkl : k < l) (r c) (hkc : k < c) (hcr : c < r) :
          (r,c) ∈ s.erase (j,i) := by
        have hmem := (Finset.mem_erase.mp hle).2
        apply Finset.mem_erase.mpr
        refine ⟨?_,full l k hmem hkl r c hkc hcr⟩
        intro eq
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        exact hkc.not_ge (hmin (l,k) (Finset.mem_filter.mpr ⟨hmem,hkl⟩))
      obtain ⟨B,hb,d',tr⟩ := ih _ (Finset.erase_ssubset hm) M hM full' he
      exact ⟨B,hb,d.trans d',tr⟩
    · refine ⟨L,h,h.refl ha,fun t r c hc => hs r c hc ?_ t⟩
      exact fun he => hn ⟨(r,c),Finset.mem_filter.mpr ⟨he,hc⟩⟩

lemma circuit_even (hcard : 3 ≤ Fintype.card J) (h : Circuit L)
    (ha : Phase a) (hz : a 0 = 0) : Deforms (fun x => L (2*a x)) (fun _ => L 0) := by
  obtain ⟨B,hb,d,hu⟩ := triangularize hcard ha Finset.univ L h
    (by intros; simp) (by intros; simp_all)
  have f := d.trans (triangular hb ha hu)
  exact f.trans (by simpa [hz] using f.at_zero.symm)
end Wave3.Classes
