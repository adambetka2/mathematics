module

public import Gromov.Physics.Antipodal.Weight
public import Gromov.Physics.Antipodal.Mesh
public import Mathlib.Analysis.Normed.Group.Basic

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Antipodal

variable {X : Type} [NormedAddCommGroup X] {K L : Set X} {m n : ℕ} {ε : ℝ}

def SymmetricSet (K : Set X) := ∀ x ∈ K, -x ∈ K

def Witness (n : ℕ) (K : Set X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ (m : ℕ) (f : X → Color m),
    (∀ x ∈ K, f (-x) = turn (f x)) →
    (∀ l, Fine K ε l → legal (l.map f)) →
      ∃ a : Chain X, Carried a (Fine K ε) ∧ Cycle (both a) ∧ a (pull f (d (weight m n))) = 1

theorem point {x : X} (hx : x ∈ K) : Witness 0 K := by
  intro ε hε m f _ _
  refine ⟨vertex x,fun _ _ h => h [x] (by simp [Fine,hx,hε]),fun c => ?_,?_⟩
  · rw [both_apply]
    change d c [x] + d c (List.map Neg.neg [x]) = 0
    simp [d]
  · change d (weight m 0) (List.map f [x]) = 1
    simp [d,weight]

theorem symmetric_fine (hK : SymmetricSet K) (l : List X) (hl : Fine K ε l) :
    Fine K ε (l.map Neg.neg) := by
  constructor
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact hK _ (hl.1 _ hx)
  · intro u hu v hv
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hu
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hv
    rw [dist_eq_norm,neg_sub_neg,norm_sub_rev,← dist_eq_norm]
    exact hl.2 x hx y hy

theorem raises {a : Chain X} (ha : Carried a (Fine K ε))
    {f : X → Color m} (ht : ∀ x ∈ K, f (-x) = turn (f x))
    (hl : ∀ l, Fine K ε l → legal (l.map f)) (n : ℕ) :
    both a (pull f (weight m (n+1))) = a (pull f (d (weight m n))) := by
  change a (_ + _) = _
  apply ha
  intro l h
  have he : (l.map Neg.neg).map f = (l.map f).map turn := by
    rw [List.map_map,List.map_map]
    exact List.map_congr_left fun x hx => ht _ (h.1 _ hx)
  simp only [Pi.add_apply,pull,he]
  exact split_weight (hl l h) _

theorem Witness.suspend (hw : Witness n K) (hK : SymmetricSet K) (hc : IsCompact K)
    (hsub : K ⊆ L) (H : ℝ × X → X) (v : X)
    (hH : ContinuousOn H (Set.Icc (0:ℝ) 1 ×ˢ K))
    (hm : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ x ∈ K, H (t,x) ∈ L)
    (h₀ : ∀ x ∈ K, H (0,x) = x) (h₁ : ∀ x ∈ K, H (1,x) = v) :
    Witness (n+1) L := by
  intro ε hε m f ht hl
  obtain ⟨δ,hδ,hh⟩ := mesh hc H hH hm hε
  have he : 0 < min δ ε := lt_min hδ hε
  have ht' : ∀ x ∈ K, f (-x) = turn (f x) := fun x hx => ht _ (hsub hx)
  have hl' : ∀ l, Fine K (min δ ε) l → legal (l.map f) := fun l h =>
    hl l ⟨fun x hx => hsub (h.1 _ hx),fun x hx y hy => (lt_min_iff.mp (h.2 x hx y hy)).2⟩
  obtain ⟨a,ha,ha',ha''⟩ := hw _ he m f ht' hl'
  have hb : Carried (both a) (Fine K δ) := by
    apply both_carried _ (symmetric_fine hK)
    exact fun _ _ h => ha _ _ fun l hl => h l
      ⟨hl.1,fun x hx y hy => (lt_min_iff.mp (hl.2 x hx y hy)).1⟩
  obtain ⟨b,hb',hs⟩ := hh _ hb ha'
  have hu (c : Form X) : b (d c) = both a c := by
    have hu₀ : both a (pull (fun x => H (0,x)) c) = both a c := by
      apply hb
      intro l h
      have hh₀ : l.map (fun x => H (0,x)) = l :=
        (List.map_congr_left (g := id) (fun x hx => h₀ x (h.1 x hx))).trans (List.map_id _)
      rw [pull,hh₀]
    have hu₁ : both a (pull (fun x => H (1,x)) c) = 0 := by
      refine Eq.trans (hb _ (pull (fun _ => v) c) ?_) (both_const a v c)
      exact fun _ h => congrArg c (List.map_congr_left fun x hx => h₁ x (h.1 _ hx))
    rw [hs,hu₀,hu₁,add_zero]
  refine ⟨b,hb',both_cycle hu,?_⟩
  rw [← d_pull,hu,raises ha ht' hl',ha'']

theorem impossible (hw : Witness m K) (hε : 0 < ε) (f : X → Color m)
    (ht : ∀ x ∈ K, f (-x) = turn (f x))
    (hl : ∀ l, Fine K ε l → legal (l.map f)) : False := by
  obtain ⟨a,ha,_,ho⟩ := hw ε hε m f ht hl
  have hz := ha (pull f (d (weight m m))) 0 (fun l h => top_zero (hl l h))
  rw [ho,map_zero] at hz
  exact one_ne_zero hz

end Gromov.Physics.Antipodal
