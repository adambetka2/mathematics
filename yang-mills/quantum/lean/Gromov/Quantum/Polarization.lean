module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Order
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Gromov.Quantum.Polarization

abbrev Six (α : Type*) := α × α × α × α × α × α

variable {α β : Type*}

def mono (a : α) : Six α := (a,a,a,a,a,a)

structure Polarized (p : Six α → ℝ) : Prop where
  h12 : ∀ a b c d e f,
    p (a,b,c,d,e,f) ≤ (p (a,b,c,b,c,f) + p (a,d,e,d,e,f)) / 2
  h13 : ∀ a b c d e f,
    p (a,b,c,d,e,f) ≤ (p (a,b,c,a,e,c) + p (d,b,f,d,e,f)) / 2
  h14 : ∀ a b c d e f,
    p (a,b,c,d,e,f) ≤ (p (a,b,c,d,a,b) + p (e,f,c,d,e,f)) / 2
  h23 : ∀ a b c d e f,
    p (a,b,c,d,e,f) ≤ (p (a,a,c,d,e,e) + p (b,b,c,d,f,f)) / 2
  h24 : ∀ a b c d e f,
    p (a,b,c,d,e,f) ≤ (p (a,b,a,d,e,d) + p (c,b,c,f,e,f)) / 2
  h34 : ∀ a b c d e f,
    p (a,b,c,d,e,f) ≤ (p (a,b,b,d,d,f) + p (a,c,c,e,e,f)) / 2

def mean (p : Six α → ℝ) : Six α → ℝ
  | (a,b,c,d,e,f) =>
    (p (mono a) + p (mono b) + p (mono c) + p (mono d) + p (mono e) + p (mono f)) / 6

def deficit (p : Six α → ℝ) (x : Six α) : ℝ := p x - mean p x

def relabel (g : β → α) : Six β → Six α
  | (a,b,c,d,e,f) => (g a,g b,g c,g d,g e,g f)

variable {p : Six α → ℝ}

theorem Polarized.relabeling (h : Polarized p) (g : β → α) :
    Polarized (fun x => p (relabel g x)) :=
  ⟨fun _ _ _ _ _ _ => h.h12 _ _ _ _ _ _, fun _ _ _ _ _ _ => h.h13 _ _ _ _ _ _,
   fun _ _ _ _ _ _ => h.h14 _ _ _ _ _ _, fun _ _ _ _ _ _ => h.h23 _ _ _ _ _ _,
   fun _ _ _ _ _ _ => h.h24 _ _ _ _ _ _, fun _ _ _ _ _ _ => h.h34 _ _ _ _ _ _⟩

theorem Polarized.subtract (h : Polarized p) : Polarized (deficit p) := by
  constructor <;> intro a b c d e f <;> simp only [deficit,mean]
  · linarith only [h.h12 a b c d e f]
  · linarith only [h.h13 a b c d e f]
  · linarith only [h.h14 a b c d e f]
  · linarith only [h.h23 a b c d e f]
  · linarith only [h.h24 a b c d e f]
  · linarith only [h.h34 a b c d e f]

theorem consensus (h : Polarized p) (a b c d e f : α)
    (hmax : ∀ x, p x ≤ p (a,b,c,d,e,f)) :
    p (a,b,c,d,e,f) = p (mono a) := by
  let m := p (a,b,c,d,e,f)
  have step {u v w : Six α} (hu : p u = m) (hav : p u ≤ (p v + p w)/2) :
      p v = m := by
    exact le_antisymm (hmax v) (by unfold m at *; linarith only [hu,hav,hmax w])
  have s₁ := step (u := (a,b,c,d,e,f)) rfl (h.h13 a b c d e f)
  have s₂ := step s₁ (h.h23 a b c a e c)
  have s₃ := step s₂ (h.h14 a a c a e e)
  exact (step s₃ (h.h24 a a c a a a)).symm

theorem finite_comparison [Finite α] (h : Polarized p) (x : Six α) :
    p x ≤ mean p x := by
  have : Nonempty (Six α) := ⟨x⟩
  obtain ⟨⟨a,b,c,d,e,f⟩,hm⟩ := Finite.exists_max (deficit p)
  have hc := consensus h.subtract a b c d e f hm
  have hz : deficit p (mono a) = 0 := by
    simp only [deficit,mean,mono]
    ring
  exact sub_nonpos.mp ((hm x).trans_eq (hc.trans hz))

theorem palette (p : Six α → ℝ) (g : Fin 6 → α)
    (h : Polarized (fun x => p (relabel g x))) :
    p (g 0,g 1,g 2,g 3,g 4,g 5) ≤
      (p (mono (g 0)) + p (mono (g 1)) + p (mono (g 2)) +
       p (mono (g 3)) + p (mono (g 4)) + p (mono (g 5))) / 6 :=
  finite_comparison h (0,1,2,3,4,5)

theorem comparison (h : Polarized p) (x : Six α) : p x ≤ mean p x := by
  obtain ⟨a,b,c,d,e,f⟩ := x
  let g : Fin 6 → α := ![a,b,c,d,e,f]
  exact palette p g (h.relabeling g)

theorem pressure (h : Polarized p) (a b c d e f : α) :
    p (a,b,c,d,e,f) ≤
      (p (a,a,a,a,a,a) + p (b,b,b,b,b,b) + p (c,c,c,c,c,c) +
       p (d,d,d,d,d,d) + p (e,e,e,e,e,e) + p (f,f,f,f,f,f)) / 6 :=
  comparison h _

inductive Edge4 : Type
  | e12 | e13 | e14 | e23 | e24 | e34
  deriving DecidableEq

def edgeEnds : Edge4 → Fin 4 × Fin 4
  | .e12 => (0, 1)
  | .e13 => (0, 2)
  | .e14 => (0, 3)
  | .e23 => (1, 2)
  | .e24 => (1, 3)
  | .e34 => (2, 3)

def CopyEdge (e : Edge4) (p : Six α → ℝ) : Prop :=
  match e with
  | .e12 => ∀ a b c d e f, p (a,b,c,d,e,f) ≤ (p (a,b,c,b,c,f) + p (a,d,e,d,e,f)) / 2
  | .e13 => ∀ a b c d e f, p (a,b,c,d,e,f) ≤ (p (a,b,c,a,e,c) + p (d,b,f,d,e,f)) / 2
  | .e14 => ∀ a b c d e f, p (a,b,c,d,e,f) ≤ (p (a,b,c,d,a,b) + p (e,f,c,d,e,f)) / 2
  | .e23 => ∀ a b c d e f, p (a,b,c,d,e,f) ≤ (p (a,a,c,d,e,e) + p (b,b,c,d,f,f)) / 2
  | .e24 => ∀ a b c d e f, p (a,b,c,d,e,f) ≤ (p (a,b,a,d,e,d) + p (c,b,c,f,e,f)) / 2
  | .e34 => ∀ a b c d e f, p (a,b,c,d,e,f) ≤ (p (a,b,b,d,d,f) + p (a,c,c,e,e,f)) / 2

def PolarizedOn (E : Edge4 → Prop) (p : Six α → ℝ) : Prop :=
  ∀ e, E e → CopyEdge e p

def Connected4 (E : Edge4 → Prop) : Prop :=
  ∀ A : Fin 4 → Bool, (∃ i, A i = true) → (∃ j, A j = false) →
    ∃ e, E e ∧ A (edgeEnds e).1 ≠ A (edgeEnds e).2

theorem PolarizedOn.mono {E₁ E₂ : Edge4 → Prop} (hsub : ∀ e, E₁ e → E₂ e)
    (h : PolarizedOn E₂ p) : PolarizedOn E₁ p :=
  fun e he => h e (hsub e he)

theorem PolarizedOn.relabeling {E : Edge4 → Prop} (h : PolarizedOn E p) (g : β → α) :
    PolarizedOn E (fun x => p (relabel g x)) := by
  intro e he
  cases e <;> intro a b c d u v <;> exact h _ he _ _ _ _ _ _

theorem PolarizedOn.subtract {E : Edge4 → Prop} (h : PolarizedOn E p) :
    PolarizedOn E (deficit p) := by
  intro e he
  cases e <;> intro a b c d u v <;> simp only [deficit, mean]
  · linarith only [h .e12 he a b c d u v]
  · linarith only [h .e13 he a b c d u v]
  · linarith only [h .e14 he a b c d u v]
  · linarith only [h .e23 he a b c d u v]
  · linarith only [h .e24 he a b c d u v]
  · linarith only [h .e34 he a b c d u v]

theorem consensus_star (h12 : CopyEdge .e12 p) (h13 : CopyEdge .e13 p) (h14 : CopyEdge .e14 p)
    (a b c d e f : α) (hmax : ∀ x, p x ≤ p (a,b,c,d,e,f)) :
    p (a,b,c,d,e,f) = p (mono a) := by
  let m := p (a,b,c,d,e,f)
  have stepL {u v w : Six α} (hu : p u = m) (hav : p u ≤ (p v + p w) / 2) : p v = m :=
    le_antisymm (hmax v) (by unfold m at *; linarith only [hu, hav, hmax w])
  have stepR {u v w : Six α} (hu : p u = m) (hav : p u ≤ (p v + p w) / 2) : p w = m :=
    le_antisymm (hmax w) (by unfold m at *; linarith only [hu, hav, hmax v])
  have s₁ := stepL (u := (a,b,c,d,e,f)) rfl (h13 a b c d e f)
  have s₂ := stepL s₁ (h14 a b c a e c)
  have s₃ := stepR s₂ (h12 a b c a a b)
  exact (stepL s₃ (h14 a a a a a b)).symm

theorem consensus_path (h12 : CopyEdge .e12 p) (h23 : CopyEdge .e23 p) (h34 : CopyEdge .e34 p)
    (a b c d e f : α) (hmax : ∀ x, p x ≤ p (a,b,c,d,e,f)) :
    p (a,b,c,d,e,f) = p (mono c) := by
  let m := p (a,b,c,d,e,f)
  have stepL {u v w : Six α} (hu : p u = m) (hav : p u ≤ (p v + p w) / 2) : p v = m :=
    le_antisymm (hmax v) (by unfold m at *; linarith only [hu, hav, hmax w])
  have stepR {u v w : Six α} (hu : p u = m) (hav : p u ≤ (p v + p w) / 2) : p w = m :=
    le_antisymm (hmax w) (by unfold m at *; linarith only [hu, hav, hmax v])
  have s₁ := stepL (u := (a,b,c,d,e,f)) rfl (h12 a b c d e f)
  have s₂ := stepL s₁ (h23 a b c b c f)
  have s₃ := stepR s₂ (h34 a a c b c c)
  exact (stepR s₃ (h23 a c c c c c)).symm

private theorem comparison_of_consensus {E : Edge4 → Prop}
    (hcons : ∀ (γ : Type) (q : Six γ → ℝ), PolarizedOn E q →
      ∀ (a b c d e f : γ), (∀ x, q x ≤ q (a,b,c,d,e,f)) → ∃ t, q (a,b,c,d,e,f) = q (mono t))
    (h : PolarizedOn E p) (x : Six α) : p x ≤ mean p x := by
  obtain ⟨a,b,c,d,e,f⟩ := x
  let g : Fin 6 → α := ![a,b,c,d,e,f]
  let q : Six (Fin 6) → ℝ := fun y => p (relabel g y)
  have hq : PolarizedOn E q := h.relabeling g
  have : Nonempty (Six (Fin 6)) := ⟨(0,1,2,3,4,5)⟩
  obtain ⟨⟨a',b',c',d',e',f'⟩, hm⟩ := Finite.exists_max (deficit q)
  obtain ⟨t, ht⟩ := hcons (Fin 6) (deficit q) hq.subtract a' b' c' d' e' f' hm
  have hz : deficit q (mono t) = 0 := by simp only [deficit, mean, mono]; ring
  have hle := sub_nonpos.mp ((hm (0,1,2,3,4,5)).trans_eq (ht.trans hz))
  simpa [q, mean, relabel, mono, g] using hle

theorem pressure_star (h12 : CopyEdge .e12 p) (h13 : CopyEdge .e13 p) (h14 : CopyEdge .e14 p)
    (x : Six α) : p x ≤ mean p x :=
  comparison_of_consensus (E := fun e => e = .e12 ∨ e = .e13 ∨ e = .e14)
    (fun _ _ hq a b c d e f hm =>
      ⟨a, consensus_star (hq .e12 (Or.inl rfl)) (hq .e13 (Or.inr (Or.inl rfl)))
        (hq .e14 (Or.inr (Or.inr rfl))) a b c d e f hm⟩)
    (fun e he => by rcases he with rfl | rfl | rfl <;> assumption) x

theorem pressure_path (h12 : CopyEdge .e12 p) (h23 : CopyEdge .e23 p) (h34 : CopyEdge .e34 p)
    (x : Six α) : p x ≤ mean p x :=
  comparison_of_consensus (E := fun e => e = .e12 ∨ e = .e23 ∨ e = .e34)
    (fun _ _ hq a b c d e f hm =>
      ⟨c, consensus_path (hq .e12 (Or.inl rfl)) (hq .e23 (Or.inr (Or.inl rfl)))
        (hq .e34 (Or.inr (Or.inr rfl))) a b c d e f hm⟩)
    (fun e he => by rcases he with rfl | rfl | rfl <;> assumption) x

private def swap01Six : Six α → Six α | (a,b,c,d,e,f) => (a,d,e,b,c,f)
private def swap12Six : Six α → Six α | (a,b,c,d,e,f) => (b,a,c,d,f,e)
private def swap23Six : Six α → Six α | (a,b,c,d,e,f) => (a,c,b,e,d,f)

private def swap01Edge : Edge4 → Edge4
  | .e12 => .e12 | .e13 => .e23 | .e14 => .e24
  | .e23 => .e13 | .e24 => .e14 | .e34 => .e34

private def swap12Edge : Edge4 → Edge4
  | .e12 => .e13 | .e13 => .e12 | .e14 => .e14
  | .e23 => .e23 | .e24 => .e34 | .e34 => .e24

private def swap23Edge : Edge4 → Edge4
  | .e12 => .e12 | .e13 => .e14 | .e14 => .e13
  | .e23 => .e24 | .e24 => .e23 | .e34 => .e34

private theorem copyEdge_swap01 {e : Edge4} (h : CopyEdge (swap01Edge e) p) :
    CopyEdge e (fun x => p (swap01Six x)) := by
  cases e <;> intro a b c d u f <;> simp only [swap01Six]
  · linarith only [h a d u b c f]
  · exact h a d u b c f
  · exact h a d u b c f
  · exact h a d u b c f
  · exact h a d u b c f
  · exact h a d u b c f

private theorem copyEdge_swap12 {e : Edge4} (h : CopyEdge (swap12Edge e) p) :
    CopyEdge e (fun x => p (swap12Six x)) := by
  cases e <;> intro a b c d u f <;> simp only [swap12Six]
  · exact h b a c d f u
  · exact h b a c d f u
  · exact h b a c d f u
  · linarith only [h b a c d f u]
  · exact h b a c d f u
  · exact h b a c d f u

private theorem copyEdge_swap23 {e : Edge4} (h : CopyEdge (swap23Edge e) p) :
    CopyEdge e (fun x => p (swap23Six x)) := by
  cases e <;> intro a b c d u f <;> simp only [swap23Six]
  · exact h a c b u d f
  · exact h a c b u d f
  · exact h a c b u d f
  · exact h a c b u d f
  · exact h a c b u d f
  · linarith only [h a c b u d f]

private theorem mean_swap01 (x : Six α) : mean (fun y => p (swap01Six y)) x = mean p (swap01Six x) := by
  rcases x with ⟨a,b,c,d,e,f⟩; simp only [mean, swap01Six, mono]; ring

private theorem mean_swap12 (x : Six α) : mean (fun y => p (swap12Six y)) x = mean p (swap12Six x) := by
  rcases x with ⟨a,b,c,d,e,f⟩; simp only [mean, swap12Six, mono]; ring

private theorem mean_swap23 (x : Six α) : mean (fun y => p (swap23Six y)) x = mean p (swap23Six x) := by
  rcases x with ⟨a,b,c,d,e,f⟩; simp only [mean, swap23Six, mono]; ring

private theorem swap01Six_invol (x : Six α) : swap01Six (swap01Six x) = x := by
  rcases x with ⟨a,b,c,d,e,f⟩; rfl

private theorem swap12Six_invol (x : Six α) : swap12Six (swap12Six x) = x := by
  rcases x with ⟨a,b,c,d,e,f⟩; rfl

private theorem swap23Six_invol (x : Six α) : swap23Six (swap23Six x) = x := by
  rcases x with ⟨a,b,c,d,e,f⟩; rfl

private def Suffices (E : Edge4 → Prop) : Prop :=
  ∀ (γ : Type) (q : Six γ → ℝ), PolarizedOn E q → ∀ x, q x ≤ mean q x

private theorem suffices_mono {E₁ E₂ : Edge4 → Prop} (hsub : ∀ e, E₁ e → E₂ e)
    (h : Suffices E₁) : Suffices E₂ :=
  fun γ q hq x => h γ q (hq.mono hsub) x

private theorem suffices_swap01 {E : Edge4 → Prop} (h : Suffices (fun e => E (swap01Edge e))) :
    Suffices E := fun γ q hq x => by
  have h1 := h γ (fun y => q (swap01Six y)) (fun e he => copyEdge_swap01 (hq _ he)) (swap01Six x)
  rwa [swap01Six_invol, mean_swap01, swap01Six_invol] at h1

private theorem suffices_swap12 {E : Edge4 → Prop} (h : Suffices (fun e => E (swap12Edge e))) :
    Suffices E := fun γ q hq x => by
  have h1 := h γ (fun y => q (swap12Six y)) (fun e he => copyEdge_swap12 (hq _ he)) (swap12Six x)
  rwa [swap12Six_invol, mean_swap12, swap12Six_invol] at h1

private theorem suffices_swap23 {E : Edge4 → Prop} (h : Suffices (fun e => E (swap23Edge e))) :
    Suffices E := fun γ q hq x => by
  have h1 := h γ (fun y => q (swap23Six y)) (fun e he => copyEdge_swap23 (hq _ he)) (swap23Six x)
  rwa [swap23Six_invol, mean_swap23, swap23Six_invol] at h1

private theorem connected4_swap01 {E : Edge4 → Prop} (h : Connected4 E) :
    Connected4 (fun e => E (swap01Edge e)) := by
  intro A ht hf
  let A' : Fin 4 → Bool := fun i => A (Equiv.swap (0 : Fin 4) 1 i)
  have ht' : ∃ i, A' i = true := by
    obtain ⟨i, hi⟩ := ht; exact ⟨Equiv.swap 0 1 i, by simp [A', hi]⟩
  have hf' : ∃ j, A' j = false := by
    obtain ⟨j, hj⟩ := hf; exact ⟨Equiv.swap 0 1 j, by simp [A', hj]⟩
  obtain ⟨e, he, hne⟩ := h A' ht' hf'
  refine ⟨swap01Edge e, ?_, ?_⟩
  · cases e <;> exact he
  · cases e <;> simp only [swap01Edge, edgeEnds, A'] at hne ⊢ <;>
      first | exact hne | exact hne.symm

private theorem connected4_swap12 {E : Edge4 → Prop} (h : Connected4 E) :
    Connected4 (fun e => E (swap12Edge e)) := by
  intro A ht hf
  let A' : Fin 4 → Bool := fun i => A (Equiv.swap (1 : Fin 4) 2 i)
  have ht' : ∃ i, A' i = true := by
    obtain ⟨i, hi⟩ := ht; exact ⟨Equiv.swap 1 2 i, by simp [A', hi]⟩
  have hf' : ∃ j, A' j = false := by
    obtain ⟨j, hj⟩ := hf; exact ⟨Equiv.swap 1 2 j, by simp [A', hj]⟩
  obtain ⟨e, he, hne⟩ := h A' ht' hf'
  refine ⟨swap12Edge e, ?_, ?_⟩
  · cases e <;> exact he
  · cases e <;> simp only [swap12Edge, edgeEnds, A'] at hne ⊢ <;>
      first | exact hne | exact hne.symm

private theorem connected4_swap23 {E : Edge4 → Prop} (h : Connected4 E) :
    Connected4 (fun e => E (swap23Edge e)) := by
  intro A ht hf
  let A' : Fin 4 → Bool := fun i => A (Equiv.swap (2 : Fin 4) 3 i)
  have ht' : ∃ i, A' i = true := by
    obtain ⟨i, hi⟩ := ht; exact ⟨Equiv.swap 2 3 i, by simp [A', hi]⟩
  have hf' : ∃ j, A' j = false := by
    obtain ⟨j, hj⟩ := hf; exact ⟨Equiv.swap 2 3 j, by simp [A', hj]⟩
  obtain ⟨e, he, hne⟩ := h A' ht' hf'
  refine ⟨swap23Edge e, ?_, ?_⟩
  · cases e <;> exact he
  · cases e <;> simp only [swap23Edge, edgeEnds, A'] at hne ⊢ <;>
      first | exact hne | exact hne.symm

private theorem suffices_of_e12_e13 {E : Edge4 → Prop} (hc : Connected4 E)
    (h12 : E .e12) (h13 : E .e13) : Suffices E := by
  obtain ⟨e, he, hcross⟩ := hc ![false, false, false, true] ⟨3, rfl⟩ ⟨0, rfl⟩
  cases e
  · exfalso; exact hcross rfl
  · exfalso; exact hcross rfl
  ·
    exact fun γ q hq x => pressure_star (hq .e12 h12) (hq .e13 h13) (hq .e14 he) x
  · exfalso; exact hcross rfl
  ·
    apply suffices_swap12
    apply suffices_swap01
    exact fun γ q hq x => pressure_path (hq .e12 h13) (hq .e23 h12) (hq .e34 he) x
  ·
    apply suffices_swap01
    exact fun γ q hq x => pressure_path (hq .e12 h12) (hq .e23 h13) (hq .e34 he) x

private theorem suffices_of_e12 {E : Edge4 → Prop} (hc : Connected4 E) (h12 : E .e12) :
    Suffices E := by
  obtain ⟨e, he, hcross⟩ := hc ![true, true, false, false] ⟨0, rfl⟩ ⟨2, rfl⟩
  cases e
  · exfalso; exact hcross rfl
  · exact suffices_of_e12_e13 hc h12 he
  · exact suffices_swap23 (suffices_of_e12_e13 (connected4_swap23 hc) h12 he)
  · exact suffices_swap01 (suffices_of_e12_e13 (connected4_swap01 hc) h12 he)
  · exact suffices_swap01 (suffices_swap23
      (suffices_of_e12_e13 (connected4_swap23 (connected4_swap01 hc)) h12 he))
  · exfalso; exact hcross rfl

theorem comparison_of_connected {E : Edge4 → Prop} (hc : Connected4 E) (h : PolarizedOn E p)
    (x : Six α) : p x ≤ mean p x := by
  have hsuff : Suffices E := by
    obtain ⟨e, he, _⟩ := hc ![true, false, false, false] ⟨0, rfl⟩ ⟨1, rfl⟩
    cases e
    · exact suffices_of_e12 hc he
    · exact suffices_swap12 (suffices_of_e12 (connected4_swap12 hc) he)
    · exact suffices_swap23 (suffices_swap12 (suffices_of_e12
        (connected4_swap12 (connected4_swap23 hc)) he))
    · exact suffices_swap01 (suffices_swap12 (suffices_of_e12
        (connected4_swap12 (connected4_swap01 hc)) he))
    · exact suffices_swap01 (suffices_swap23 (suffices_swap12 (suffices_of_e12
        (connected4_swap12 (connected4_swap23 (connected4_swap01 hc))) he)))
    · exact suffices_swap12 (suffices_swap01 (suffices_swap23 (suffices_swap12 (suffices_of_e12
        (connected4_swap12 (connected4_swap23 (connected4_swap01 (connected4_swap12 hc)))) he))))
  obtain ⟨a,b,c,d,e,f⟩ := x
  let g : Fin 6 → α := ![a,b,c,d,e,f]
  have hle := hsuff (Fin 6) (fun y => p (relabel g y)) (h.relabeling g) (0,1,2,3,4,5)
  simpa [mean, relabel, mono, g] using hle

theorem not_connected_counterexample {E : Edge4 → Prop} (hnc : ¬ Connected4 E) :
    ∃ (p : Six Bool → ℝ) (x₀ : Six Bool), PolarizedOn E p ∧ mean p x₀ < p x₀ := by
  unfold Connected4 at hnc
  push Not at hnc
  obtain ⟨A, ⟨i, hi⟩, ⟨j, hj⟩, hcut⟩ := hnc
  let x₀ : Six Bool :=
    (A 0 != A 1, A 0 != A 2, A 0 != A 3, A 1 != A 2, A 1 != A 3, A 2 != A 3)
  let p : Six Bool → ℝ := fun x => if x = x₀ then 1 else 0
  have hp_nn (x : Six Bool) : 0 ≤ p x := by dsimp only [p]; split_ifs <;> norm_num
  have hstep {u v w : Six Bool} (hfix : u = x₀ → v = x₀ ∧ w = x₀) :
      p u ≤ (p v + p w) / 2 := by
    by_cases hu : u = x₀
    · obtain ⟨hv, hw⟩ := hfix hu
      simp only [p, hu, hv, hw, ↓reduceIte]; norm_num
    · have h0 : p u = 0 := by simp [p, hu]
      linarith [hp_nn v, hp_nn w]
  have hpol : PolarizedOn E p := by
    intro e he
    have heq : A (edgeEnds e).1 = A (edgeEnds e).2 := hcut e he
    have bcomm : ∀ u v : Bool, (u != v) = (v != u) := by decide
    cases e <;> intro a b c d u f <;> apply hstep <;> intro h0 <;>
      simp only [x₀, Prod.mk.injEq] at h0 <;>
      rcases h0 with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ <;>
      simp only [edgeEnds] at heq <;>
      simp [x₀, heq, bcomm]
  have hnot_mono (b : Bool) : mono b ≠ x₀ := by
    intro hm
    simp only [mono, x₀, Prod.mk.injEq] at hm
    rcases hm with ⟨h01, h02, h03, h12, h13, h23⟩
    have hneq : A i ≠ A j := by rw [hi, hj]; decide
    cases b
    · have e01 : A 0 = A 1 := by simpa using h01.symm
      have e02 : A 0 = A 2 := by simpa using h02.symm
      have e03 : A 0 = A 3 := by simpa using h03.symm
      have hall : ∀ k : Fin 4, A k = A 0 := fun k => by
        fin_cases k
        · rfl
        · exact e01.symm
        · exact e02.symm
        · exact e03.symm
      exact hneq ((hall i).trans (hall j).symm)
    · cases h0 : A 0 <;> cases h1 : A 1 <;> cases h2 : A 2 <;>
        (rw [h0, h1] at h01; rw [h0, h2] at h02; rw [h1, h2] at h12; simp at h01 h02 h12)
  have hmean0 : mean p x₀ = 0 := by
    have hpb (b : Bool) : p (mono b) = 0 := by simp [p, hnot_mono b]
    simp only [mean, x₀, hpb]
    norm_num
  have hpx0 : p x₀ = 1 := by simp [p]
  exact ⟨p, x₀, hpol, by linarith⟩

theorem polarization_iff_connected (E : Edge4 → Prop) :
    (∀ (α : Type) (p : Six α → ℝ), PolarizedOn E p → ∀ x, p x ≤ mean p x) ↔ Connected4 E := by
  constructor
  · intro hall
    by_contra hnc
    obtain ⟨p, x₀, hpol, hlt⟩ := not_connected_counterexample hnc
    linarith [hall Bool p hpol x₀]
  · intro hc α p hpol x
    exact comparison_of_connected hc hpol x

end Gromov.Quantum.Polarization
