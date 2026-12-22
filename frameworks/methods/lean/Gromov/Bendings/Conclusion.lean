module

public import Gromov.Bendings.Necessary
public import Gromov.Bendings.Threshold

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Bendings.Paths
open scoped ContDiff Manifold
open Set Targets Nash Patching Lifting Rigidity Unification

variable {n q : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    {U : Set (M → R q)} {X : M → R q}

def Germs (n : ℕ) {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    (U : Set (M → R q)) (X : M → R q) : Prop :=
  ∀ O : Set M, IsOpen O → ∀ K : Set M, IsCompact K → K ⊆ O →
    ∃ W D : Set M, IsOpen W ∧ K ⊆ W ∧ W ⊆ D ∧ IsCompact D ∧ D ⊆ O ∧
      ∀ V : M → R q, BendsOn n X V O →
        ∃ (Z : M → R q) (Y : Time × Unit → M → R q) (ε : Time),
          SmoothMap n Z ∧ EqOn Z V W ∧
          Path n U (fun _ => X) (fun _ => Z) D Y ε ∧
          ∀ t ≤ ε, Realizes n X (Y (t,())) univ

theorem Germs.extends (h : Germs n U X) : Extends n X := by
  intro O ho K hk hi
  obtain ⟨W,D,hw,hkw,hwd,hd,hdo,H⟩ := h O ho K hk hi
  refine ⟨W,D,hw,hkw,hwd,hd,hdo,?_⟩
  intro V hv
  obtain ⟨Z,Y,ε,hz,hin,hy,he⟩ := H V hv
  have hx : SmoothMap n X := (hy.start ()) ▸ maps_smooth hy.maps (0,())
  have hb : BendsOn n X Z univ := necessary hy.velocity hy.maps () hx hz hy.positive
    (fun t ht c x hc => (he t ht c x hc trivial).2)
  exact ⟨Z,hb,hin,hy.velocity_off ()⟩

theorem realize (hg : GoodSet n U) (ha : Integrates n U) (hx : X ∈ U)
    (he : Extends n X) : Germs n U X := by
  intro O ho K hk hi
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (R n) M
  obtain ⟨W,L,hw,hkw,hwl,hl,hlo,H⟩ := he O ho K hk hi
  obtain ⟨D,hd,hld,hdo⟩ := exists_compact_between hl ho hlo
  have hsub : L ⊆ D := hld.trans interior_subset
  refine ⟨W,D,hw,hkw,hwl.trans hsub,hd,hdo,?_⟩
  intro V hv
  obtain ⟨Z,hz,hin,hout⟩ := H V hv
  have hm : Maps n univ (fun _ : Unit => X) :=
    fun _ _ h _ _ => Family.const (reg_map (hg.1 X hx).1 h)
  have hn : Maps n univ (fun _ : Unit => Z) :=
    fun _ _ h _ _ => Family.const (reg_map (global_iff.mp hz).1 h)
  obtain ⟨Y,ε,hy,hy'⟩ := ha Unit L D hl hd hld _ _ (fun _ => hx) hm hn
    (fun _ => hout) (fun _ => hz)
  exact ⟨Z,Y,ε,(global_iff.mp hz).1,hin,hy,
    fun t ht c x hc _ => ⟨(hy.maps c x hc trivial (t,())).atPt,hy' t ht () c hc⟩⟩

variable [Nonempty M] [T2Space M] [SecondCountableTopology M] [IsManifold 𝓘(ℝ,R n) ∞ M]

theorem local_paths (hn : 0 < n) (hq : slots n < q) :
    ∃ U : Set (M → R q), GoodSet n U ∧ Infinitesimal n U ∧ LocallyOpen n U ∧
      Prescribes n U ∧ Integrates n U ∧ ∀ X ∈ U, Germs n U X := by
  obtain ⟨_,_,_,hg,hi,ho,_,he,hp,ha⟩ := generic (M := M) hn hq
  exact ⟨_,hg,hi,ho,hp,ha,fun X hx => realize hg ha hx (he X hx)⟩

theorem criterion [Nontrivial M] [ConnectedSpace M] (hn : 0 < n) (hp : 0 < q)
    (hne : q ≠ slots n) (hi : ∃ X : M → R q, Immersion n X) :
    (∃ U : Set (M → R q), RelativeGeneric n U ∧ ∀ X ∈ U, Germs n U X) ↔ slots n < q := by
  constructor
  · rintro ⟨U,hu,h⟩
    exact (Bendings.dichotomy hn hp hne hi).2.mp ⟨U,hu,fun X hx => (h X hx).extends⟩
  intro hq
  obtain ⟨U,hg,_,_,_,_,h⟩ := local_paths (M := M) hn hq
  refine ⟨U,⟨hg.1,?_,fun X hX => hg.2.2 X hX.1⟩,h⟩
  intro X hx
  obtain ⟨w,hw⟩ := hg.2.1 X hx
  exact ⟨w,fun Y hY => hw Y hY.1⟩

theorem compare [Nontrivial M] [ConnectedSpace M] (hn : 0 < n) (hp : 0 < q)
    (hne : q ≠ slots n) (hi : ∃ X : M → R q, Immersion n X)
    (hr : n ≤ 3 ∨ n + slots n ≤ q + 2 ∨ q ≤ slots n) :
    Curved.Case42 n q ↔
      ∃ U : Set (M → R q), RelativeGeneric n U ∧ ∀ X ∈ U, Germs n U X :=
  (sharp42 hn hr).trans (criterion hn hp hne hi).symm

end Gromov.Bendings.Paths
end
