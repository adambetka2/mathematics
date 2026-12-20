module
public import wave3.higher_freeness.curves
public import wave3.higher_freeness.assembly
public import wave3.higher_freeness.partitions
@[expose] public section
noncomputable section
namespace Wave3.HigherFreeness
open Matrix
variable {m s k b : ℕ}

def shifted (a : ℕ) (g : Fin m → ℝ → ℝ) (x : ℝ) :=
  of fun i j : Fin m => iteratedDeriv (a+2*j.val) (g i) x

lemma curves_at (m a : ℕ) (hm : 3 ≤ m) :
    ∃ g : Fin m → ℝ → ℝ, (∀ i, Osc (g i)) ∧ ∀ x, (shifted a g x).det ≠ 0 := by
  obtain ⟨f,hf,he⟩ := all_curves m hm
  choose g hg eq using fun i => (hf i).primitive a
  refine ⟨g,hg,fun x => ?_⟩
  have e : shifted a g x = evenMatrix f x := by
    ext i j : 1
    simp only [shifted,evenMatrix,of_apply]
    rw [Nat.add_comm,iteratedDeriv_eq_iterate,Function.iterate_add_apply,
      ← iteratedDeriv_eq_iterate,← iteratedDeriv_eq_iterate,eq]
  rw [e]; apply he

lemma distinct {J : Type} (L : Layout k b s J) (i : Fin s) (j : J) :
    (L.ix (.inr (.inl i))).val ≠ (L.ix (.inr (.inr j))).val := by
  intro h
  have := L.ix.injective (Subtype.ext h)
  cases Sum.inr.inj this

theorem even_free (m : ℕ) (hm : 3 ≤ m) : ExistsFree (2*m) := by
  obtain ⟨L,hL⟩ := even_layout m hm
  obtain ⟨w,ha,hb⟩ := both L
  obtain ⟨g,hg,he⟩ := curves_at m 2 hm
  apply assemble L w (even_card m hm) ha (fun i => axisY (g i)) (fun i => (hg i).axisY_ok)
  intro x y
  let A := of fun i j => signedEval w i (L.ix (.inr (.inl j)))
  let B := of fun i j => signedEval w i (L.ix (.inr (.inr j)))
  have np (i) : (L.ix (.inr (.inl i))).val.1 ≠ 0 := by
    intro h
    have d := (L.ix (.inr (.inl i))).property
    have p := L.major (.inl i)
    unfold degree at p
    let j : Fin m := ⟨(L.ix (.inr (.inl i))).val.2 / 2 - 1,by omega⟩
    apply distinct L i j
    rw [hL]
    exact Prod.ext h (by dsimp [j]; omega)
  have eq : residual L w (fun i => axisY (g i)) x y = fromBlocks A B 0 (shifted 2 g y) := by
    ext (i|i) (j|j) : 1
    · rfl
    · rfl
    · simp [residual,rowAt,jet_axisY,np]
    · simp [residual,rowAt,jet_axisY,hL,shifted,add_comm]
  rw [eq,det_fromBlocks_zero₂₁]
  exact mul_ne_zero hb (he y)
end Wave3.HigherFreeness
