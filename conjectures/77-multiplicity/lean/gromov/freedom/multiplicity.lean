module

public import gromov.freedom.cubes
public import gromov.freedom.chords

@[expose] public section

/-! Multiplicity in the fibre through a generic parametrized immersion, with the entire complement of a chosen open set fixed. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Freedom

open scoped ContDiff Manifold
open Filter Topology Set Targets Jets Jets.RealChart
open Rigidity Unification Bendings Curved Compare
variable {n q : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    {X V : M → R q} {U : Set (M → R q)} {D : Set M} {c : Chart n M}
open Lifting Nash Matrix
variable {k : ℕ} {C : Cover n M} {S : Machine n q k} {ι : Type} [Finite ι]

structure Cube (n : ℕ) {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    (U : Set (M → R q)) (X : M → R q) (D : Set M) {k : ℕ}
    (Y : (Fin k → Time) → M → R q) : Prop where
  maps : Maps n univ Y
  start : Y 0 = X
  regular : ∀ u, Y u ∈ U
  solves : ∀ u, Realizes n X (Y u) univ
  support : ∃ E, IsCompact E ∧ E ⊆ D ∧ ∀ u, EqOn (Y u) X Eᶜ
  separate : ∀ u v, Motion (Y u) (Y v) → u = v

def Many (n : ℕ) {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    (U : Set (M → R q)) (X : M → R q) :=
  ∀ D : Set M, IsOpen D → D.Nonempty → Dᶜ.Nonempty →
    ∀ k : ℕ, ∃ Y : (Fin k → Time) → M → R q, Cube n U X D Y

variable [T2Space M] [ConnectedSpace M]

theorem many (hq : 0 < q) (hl : Lifts C S) (hx : X ∈ ClassOf C S) :
    Many n (ClassOf C S) X := by
  rintro D hd ho ⟨a,ha⟩ l
  have hh : D.Infinite := by
    intro hf
    have hu := IsClopen.eq_univ (s := D) ⟨hf.isClosed,hd⟩ ho
    exact ha (hu.symm ▸ mem_univ a)
  let p := fun i : Fin l => ((Set.Infinite.natEmbedding D hh) i.val).val
  have hp : Function.Injective p := fun _ _ he =>
    Fin.val_injective ((Set.Infinite.natEmbedding D hh).injective (Subtype.ext he))
  obtain ⟨Y,W,E,ε,hw,hc,he,hε,hy,h0,hr,hs,hf,ht⟩ :=
    moves hl hx hd p hp (fun i => ((Set.Infinite.natEmbedding D hh) i.val).property)
      (fun i => radial (X (p i) - X a))
  refine ⟨Y,hy,h0,hr,hs,⟨E,hc,he,hf⟩,?_⟩
  exact distinguish hq hε (p := p) (a := a) (X := X)
    (fun u => hf u (fun h => ha (he h))) (fun u i => ht u i _ (hw i).2.1)

def Unique (n : ℕ) {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    (X : M → R q) := ∀ Y : M → R q, Realizes n X Y univ → Motion X Y

omit [T2Space M] in
lemma one (hg : Global n X) : Unique n X := by
  intro Y hy
  obtain ⟨B,b,hB,h⟩ := hg univ isOpen_univ isConnected_univ Y hy
  exact ⟨B,b,hB,fun z => h z trivial⟩

omit [T2Space M] [ConnectedSpace M] in
lemma Many.mono (h : Many n U X) {T : Set (M → R q)} (ht : U ⊆ T) : Many n T X := by
  intro O ho hn hc l
  obtain ⟨Y,hY⟩ := h O ho hn hc l
  exact ⟨Y,{ hY with regular := fun u => ht (hY.regular u) }⟩

variable [Nontrivial M]

omit [ConnectedSpace M] in
lemma clash_many (h : Unique n X) (hm : Many n U X) : False := by
  obtain ⟨a,b,ha⟩ := exists_pair_ne M
  obtain ⟨Y,hY⟩ := hm {b}ᶜ isClosed_singleton.isOpen_compl ⟨a,ha⟩ ⟨b,by simp⟩ 1
  have hw : Motion (Y 0) (Y 1) := by rw [hY.start]; exact h _ (hY.solves 1)
  exact zero_ne_one (congrFun (hY.separate _ _ hw) 0)

variable [SecondCountableTopology M] [IsManifold 𝓘(ℝ,R n) ∞ M]

theorem multiplicity (hn : 0 < n) (hne : q ≠ slots n) (hi : ∃ X : M → R q, Immersion n X) :
    (Typically n (Unique (M := M) (q := q) n) ↔ q < slots n) ∧
    (Typically n (Many (M := M) (q := q) n univ) ↔ slots n < q) := by
  have lo (h : q < slots n) : Typically n (Unique (M := M) (q := q) n) := by
    obtain ⟨U,hu,hX⟩ := rigid (M := M) hn h
    exact ⟨U,hu,fun _ hx => one (hX _ hx).1⟩
  have high (h : slots n < q) : Typically n (Many (M := M) (q := q) n univ) := by
    obtain ⟨_,_,_,hu,_,hl,_,_⟩ := flexible (M := M) hn h
    refine ⟨_,⟨hu.1,?_,fun X hX => hu.2.2 X hX.1⟩,
      fun _ hf => (many (Nat.zero_le _ |>.trans_lt h) hl hf).mono (subset_univ _)⟩
    intro X hX
    obtain ⟨w,hw⟩ := hu.2.1 X hX
    exact ⟨w,fun Y hY => hw Y hY.1⟩
  refine ⟨⟨fun h => ?_,lo⟩,⟨fun h => ?_,high⟩⟩
  · by_contra ht
    exact clash h (high (by omega)) hi (fun _ => clash_many)
  by_contra ht
  exact clash (lo (by omega)) h hi (fun _ => clash_many)

theorem geometric_tests (hn : 0 < n) (hp : 0 < q) (hne : q ≠ slots n)
    (hi : ∃ X : M → R q, Immersion n X) :
    (Background42 n q ↔ Typically n (Many (M := M) (q := q) n univ)) ∧
    (Background42 n q ↔ Typically n (Slides (M := M) (q := q) n)) ∧
    (¬ Background42 n q ↔ Typically n (Anchored (M := M) (q := q) n)) ∧
    (¬ Background42 n q ↔ Typically n (Unique (M := M) (q := q) n)) := by
  have ht := sharp_background (q := q) hn
  have h0 : ¬ Background42 n q ↔ q < slots n := by rw [ht]; omega
  obtain ⟨hl,hh⟩ := multiplicity hn hne hi
  obtain ⟨ha,hs⟩ := Unification.dichotomy hn hp hne hi
  exact ⟨ht.trans hh.symm,ht.trans hs.symm,h0.trans ha.symm,h0.trans hl.symm⟩

end Gromov.Freedom
end
