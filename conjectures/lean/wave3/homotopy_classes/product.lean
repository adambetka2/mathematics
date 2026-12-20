module
public import wave3.homotopy_classes.realize
public import wave3.homotopy_classes.blocks
@[expose] public section
noncomputable section
namespace Wave3.Classes
open Wave3.FreeTori Matrix
variable {I J A B : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  {σ : A → Slot I} {τ : B → Slot J} {F : A → Space I → ℝ} {G : B → Space J → ℝ}

def liftSlot (ρ : I → J) : Slot I → Slot J := Sum.map ρ (Prod.map ρ ρ)

omit [Fintype J] in
lemma entry_pull {f : Space I → ℝ} (hf : Periodic f) (ρ : I → J)
    (hi : Function.Injective ρ) (x : Space J) (s : Slot I) :
    entry (f ∘ proj ρ) x (liftSlot ρ s) = entry f (proj ρ x) s := by
  rcases s with i|⟨i,j⟩
  · exact congrFun (D_pull hf.smooth ρ hi i) x
  · exact congrFun (H_pull hf.smooth ρ hi i j) x

omit [Fintype J] in
lemma entry_off {K : Type} {f : Space I → ℝ} (hf : Periodic f) (ρ : I → J)
    (η : K → J) (h : ∀ i j, ρ i ≠ η j) (x : Space J) (s : Slot K) :
    entry (f ∘ proj ρ) x (liftSlot η s) = 0 := by
  rcases s with i|⟨i,j⟩
  · exact congrFun (D_off hf.smooth ρ (η i) (fun k => h k i)) x
  · exact congrFun (H_off hf.smooth ρ (η i) (η j) (fun k => h k j)) x

def join (σ : A → Slot I) (τ : B → Slot J) : (A ⊕ B) ⊕ (I × J) → Slot (I ⊕ J) :=
  Sum.elim (Sum.elim (liftSlot Sum.inl ∘ σ) (liftSlot Sum.inr ∘ τ))
    (fun p => .inr (.inl p.1,.inr p.2))

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
lemma Covers.joined (hs : Covers σ) (ht : Covers τ) : Covers (join σ τ) := by
  constructor
  · rintro (i|j)
    · obtain ⟨l,h⟩ := hs.1 i
      exact ⟨.inl (.inl l),by simp [join,h,liftSlot]⟩
    · obtain ⟨l,h⟩ := ht.1 j
      exact ⟨.inl (.inr l),by simp [join,h,liftSlot]⟩
  · rintro (i|i) (j|j)
    · obtain ⟨l,h|h⟩ := hs.2 i j <;> exact ⟨.inl (.inl l),by simp [join,h,liftSlot]⟩
    · exact ⟨.inr (i,j),Or.inl rfl⟩
    · exact ⟨.inr (j,i),Or.inr rfl⟩
    · obtain ⟨l,h|h⟩ := ht.2 i j <;> exact ⟨.inl (.inr l),by simp [join,h,liftSlot]⟩

def stack (F : A → Space I → ℝ) (G : B → Space J → ℝ)
    (W : I × J → Space (I ⊕ J) → ℝ) : (A ⊕ B) ⊕ (I × J) → Space (I ⊕ J) → ℝ :=
  Sum.elim (Sum.elim (fun a => F a ∘ proj Sum.inl) (fun b => G b ∘ proj Sum.inr)) W

lemma combine (hf : ∀ i, Periodic (F i)) (hg : ∀ i, Periodic (G i))
    (df : Null (frame σ F)) (dg : Null (frame τ G))
    {W : I × J → Space (I ⊕ J) → ℝ} (hw : ∀ i, Periodic (W i))
    (dw : Null (fun x => Matrix.of fun i j : I × J => H (W i) (.inl j.1) (.inr j.2) x)) :
    (∀ i, Periodic (stack F G W i)) ∧ Null (frame (join σ τ) (stack F G W)) := by
  have il : Function.Injective (Sum.inl : I → I ⊕ J) := Sum.inl_injective
  have ir : Function.Injective (Sum.inr : J → I ⊕ J) := Sum.inr_injective
  constructor
  · rintro ((i|j)|k)
    · exact (hf i).pull _ il
    · exact (hg j).pull _ ir
    · exact hw k
  let P (x : Space (I ⊕ J)) : Matrix (I × J) (A ⊕ B) ℝ :=
    of fun i j => entry (W i) x (join σ τ (.inl j))
  have p (i j) : Periodic (fun x => P x i j) := by
    simp only [P,of_apply]
    rcases join σ τ (.inl j) with l|⟨l,k⟩
    · exact (hw i).first l
    · exact ((hw i).first k).first l
  have pc : Continuous P := continuous_matrix fun i j => (p i j).smooth.continuous
  have pp (l x) : P (x + (2*Real.pi) • e l) = P x := by
    ext i j; exact (p i j).period l x
  convert ((df.pull _ il).block (dg.pull _ ir)).lower dw P pc pp using 1
  funext x
  ext ((i|i)|i) ((j|j)|⟨j,k⟩)
  · exact entry_pull (hf i) _ il x (σ j)
  · exact entry_off (hf i) Sum.inl Sum.inr (by simp) x (τ j)
  · exact congrFun (H_off (hf i).smooth Sum.inl (.inl j) (.inr k) (by simp)) x
  · exact entry_off (hg i) Sum.inr Sum.inl (by simp) x (σ j)
  · exact entry_pull (hg i) _ ir x (τ j)
  · exact congrFun (H_off_left (hg i).smooth Sum.inr (.inl j) (.inr k) (by simp)) x
  all_goals rfl
end Wave3.Classes
