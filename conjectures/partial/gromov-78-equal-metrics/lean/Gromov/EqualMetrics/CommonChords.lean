module

public import Gromov.EqualMetrics.ShiftWindow

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Topology

namespace Gromov.EqualMetrics.Folding

variable {n q k : ℕ}


open Set Submodule

variable {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def chord (p : E × E) := p.2 - p.1

def Compatible (B : Set (Set E)) (y z : E) : Prop := ∀ U ∈ B, y ∈ U → z ∈ U

def Reaches (u v : J → E) (live : J → Prop) (y : E) : Prop :=
  ∃ (j : J) (I : Set J), (∀ i ∈ I, live i) ∧ y - u j ∈ span ℝ ((fun i => v i - u i) '' I)

lemma finite_chords (P : Set E) :
    ∃ D : Set (E × E), D.Finite ∧ D ⊆ P ×ˢ P ∧ ∀ y ∈ P, ∃ p ∈ D,
      y - p.1 ∈ span ℝ (chord '' D) := by
  classical
  by_cases hp : P.Nonempty
  · obtain ⟨z,hz⟩ := hp
    let V := (fun x => x - z) '' P
    have hg : (span ℝ V).FG := (span ℝ V).fg_top.mp Module.Finite.fg_top
    obtain ⟨s,hs,he⟩ := (fg_span_iff_fg_span_finset_subset V).mp hg
    let d (w : E) := (z,w+z)
    let D := insert (z,z) (d '' (s : Set E))
    refine ⟨D,(s.finite_toSet.image d).insert _,?_,?_⟩
    · rintro p (rfl | ⟨w,hw,rfl⟩)
      · exact ⟨hz,hz⟩
      · obtain ⟨x,hx,rfl⟩ := hs hw
        exact ⟨hz,by simpa [d] using hx⟩
    · intro y hy
      refine ⟨(z,z),Or.inl rfl,?_⟩
      have hsub : (s : Set E) ⊆ chord '' D := by
        intro w hw
        exact ⟨d w,Or.inr (mem_image_of_mem d hw),by simp [d,chord]⟩
      apply span_mono hsub
      rw [← he]
      exact subset_span ⟨y,hy,rfl⟩
  · rw [not_nonempty_iff_eq_empty.mp hp]
    exact ⟨∅,finite_empty,empty_subset _,by simp⟩

lemma sample (B : Set (Set E)) (hB : B.Finite) :
    ∃ (J : Type) (_ : Fintype J) (u v : J → E), ∀ y,
      Reaches u v (fun i => Compatible B y (u i) ∧ Compatible B y (v i)) y := by
  classical
  choose D hd hs hg using (fun A : Set (Set E) => finite_chords (⋂₀ A))
  let C := ⋃ A ∈ 𝒫 B, D A
  have hc : C.Finite := hB.powerset.biUnion fun A _ => hd A
  refine ⟨C,hc.fintype,fun p => p.val.1,fun p => p.val.2,?_⟩
  intro y
  let A := {U ∈ B | y ∈ U}
  have ha : A ∈ 𝒫 B := fun _ h => h.1
  have hsub : D A ⊆ C := fun _ h => mem_biUnion ha h
  have hy : y ∈ ⋂₀ A := mem_sInter.mpr fun _ h => h.2
  obtain ⟨p,hp,he⟩ := hg A y hy
  let I := {p : C | p.val ∈ D A}
  refine ⟨⟨p,hsub hp⟩,I,?_,?_⟩
  · intro j hj
    have hu := hs A hj
    exact ⟨fun U hU h => mem_sInter.mp hu.1 U ⟨hU,h⟩,fun U hU h => mem_sInter.mp hu.2 U ⟨hU,h⟩⟩
  · refine span_mono ?_ he
    rintro _ ⟨p,hp,rfl⟩
    exact ⟨⟨p,hsub hp⟩,hp,rfl⟩

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
lemma compatible_open {B : Set (Set E)} (hB : B.Finite) (hc : ∀ U ∈ B, IsClosed U) (z : E) :
    IsOpen {y | Compatible B y z} := by
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  apply (eventually_all_finite hB).mpr
  intro U hU
  by_cases hz : z ∈ U
  · exact Eventually.of_forall fun _ _ => hz
  · have hn : y ∉ U := fun h => hz (hy U hU h)
    filter_upwards [(hc U hU).isOpen_compl.mem_nhds hn] with x hx
    exact fun h => (hx h).elim

end Gromov.EqualMetrics.Folding
end
