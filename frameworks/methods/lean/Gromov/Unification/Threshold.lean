module

public import Gromov.Unification.Motion

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Unification
open Gromov.Jets
open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets Matrix

variable {n q : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]

open Rigidity Lifting Nash
variable {k : ℕ} {C : Cover n M} {S : Machine n q k} {X : M → R q}

def Anchored (n : ℕ) {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M] (X : M → R q) :=
  ∀ Y : M → R q, Realizes n X Y univ → ∀ p : M, Y =ᶠ[𝓝 p] X → Y = X

def Typically (n : ℕ) {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    (P : (M → R q) → Prop) := ∃ U, RelativeGeneric n U ∧ ∀ X ∈ U, P X

theorem clash {P Q : (M → R q) → Prop} (h : Typically n P) (h' : Typically n Q)
    (hi : ∃ X : M → R q, Immersion n X) (hn : ∀ X, P X → Q X → False)
    [Nonempty M] [T2Space M] [SecondCountableTopology M] : False := by
  obtain ⟨U,hu,hp⟩ := h
  obtain ⟨V,hv,hq⟩ := h'
  obtain ⟨X,hx⟩ := hi
  obtain ⟨C⟩ := Cover.exists_cover n M
  obtain ⟨Y,hy,_⟩ := hu.2.2 X hx (C.window 0 (fun _ => 1) (fun _ => one_pos))
  obtain ⟨w,hw⟩ := hu.2.1 _ hy
  obtain ⟨Z,hz,he⟩ := hv.2.2 Y (hu.1 Y hy) w
  exact hn Z (hp Z (hw _ (hv.1 Z hz) he)) (hq Z hz)

variable [T2Space M] [Nontrivial M]

omit [Nontrivial M] in
theorem displace (hs : Slides n X) (hp : 0 < q) (a p : M) (ha : p ≠ a) :
    ∃ Y, Realizes n X Y univ ∧ Y =ᶠ[𝓝 a] X ∧ Y p ≠ X p := by
  let v : R q := fun _ => 1
  obtain ⟨Y,W,D,ε,_,hw,_,hd,he,hε,_,_,hy,hfix,ht⟩ :=
    hs {a}ᶜ isClosed_singleton.isOpen_compl p ha v
  have hn : a ∈ Dᶜ := fun h => he h rfl
  refine ⟨Y ε,hy ε,Filter.eventually_of_mem (hd.isClosed.isOpen_compl.mem_nhds hn)
    (fun z hz => hfix _ hz),?_⟩
  rw [ht ε le_rfl _ hw]
  intro h
  have h0 := congrFun (add_eq_left.mp h) ⟨0,hp⟩
  have e : ε.val ≠ 0 := ne_of_gt hε
  exact e (by simpa [v] using h0)

theorem incompatible (hp : 0 < q) (ha : Anchored n X) (hs : Slides n X) : False := by
  obtain ⟨a,p,h⟩ := exists_pair_ne M
  obtain ⟨Y,hy,he,hp⟩ := displace hs hp a p h.symm
  exact hp (congrFun (ha Y hy a he) p)

variable [ConnectedSpace M] [SecondCountableTopology M] [IsManifold 𝓘(ℝ, R n) ∞ M]

theorem dichotomy (hn : 0 < n) (hp : 0 < q) (hneq : q ≠ slots n)
    (hi : ∃ X : M → R q, Immersion n X) :
    (Typically n (Anchored (M := M) (q := q) n) ↔ q < slots n) ∧
    (Typically n (Slides (M := M) (q := q) n) ↔ slots n < q) := by
  have h₀ (hl : q < slots n) : Typically n (Anchored (M := M) (q := q) n) := by
    have hn' : 2 ≤ n := by
      by_contra ht
      have : n = 1 := by omega
      simp [this,slots] at hl
      omega
    obtain ⟨U,hu,hx⟩ := below (M := M) hn' hl hp
    refine ⟨U,hu,fun X hX Y hY p e => ?_⟩
    obtain ⟨_,hf,hg⟩ := hx X hX
    exact funext fun z => fixed hg hf isOpen_univ isConnected_univ hY (mem_univ p) e (mem_univ z)
  have h₁ (hh : slots n < q) : Typically n (Slides (M := M) (q := q) n) := by
    obtain ⟨U,hU,_,_,h⟩ := above (M := M) hn hh
    exact ⟨U,hU,h⟩
  refine ⟨⟨fun h => ?_,h₀⟩,⟨fun h => ?_,h₁⟩⟩
  · by_contra ht
    exact clash h (h₁ (by omega)) hi (fun _ => incompatible hp)
  · by_contra ht
    exact clash (h₀ (by omega)) h hi (fun _ => incompatible hp)

end Gromov.Unification
end
