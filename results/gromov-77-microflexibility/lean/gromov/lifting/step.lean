module

public import gromov.lifting.repair

@[expose] public section

/-! Extend agreement over one further compact patch, repairing only in the transition region. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets Gromov.Nash

namespace Gromov.Lifting

variable {n q k j : ℕ} {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q]
  {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
  {C : Cover n M} {S : Machine n q k} {g : Tensors n M}
  {U V K L W : Set M} {c d : Chart n M} {x : R n}
  {X : P → M → R q} {H Y : Time × P → M → R q}

structure Data (C : Cover n M) (S : Machine n q k) (U V : Set M) (g : Tensors n M)
    (X : P → M → R q) (H : Time × P → M → R q) : Prop where
  large : IsOpen U
  small : IsOpen V
  inside : V ⊆ U
  initial : Sections C S g U X
  family : Maps n V H
  exact : ∀ a, Solves V g (H a)
  start : ∀ p, EqOn (H (0,p)) (X p) V

def Carried (U V : Set M) (g : Tensors n M) (X : P → M → R q) (H : Time × P → M → R q)
    (A : Set M) : Prop :=
  ∃ (Y : Time × P → M → R q) (W D : Set M) (s : Clip),
    IsOpen W ∧ A ⊆ W ∧ W ⊆ V ∧ IsCompact D ∧ D ⊆ V ∧
    Maps n U Y ∧ (∀ a, Solves U g (Y a)) ∧ (∀ p, Y (0,p) = X p) ∧
    (∀ a, EqOn (Y a) (X a.2) Dᶜ) ∧ (∀ a, EqOn (Y a) (H (s.re a)) W) ∧
    (∀ p, (∀ t, EqOn (H (t,p)) (X p) V) → ∀ t, Y (t,p) = X p)

variable [T2Space M] [SecondCountableTopology M] [IsManifold 𝓘(ℝ,R n) ∞ M]
  [CompactSpace P]

theorem Data.step (T : Data C S U V g X H) {A B : Set M} (hA : IsCompact A)
    (prev : Carried U V g X H A) (hB : IsCompact B) {i : ℕ}
    (hi : B ⊆ V ∩ interior (C.K i)) : Carried U V g X H (A ∪ B) := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (R n) M
  obtain ⟨Y,W,D,s,hW,ha,hw,hD,hd,hY,hy,h0,hout,hold,hstat⟩ := prev
  have hv := T.small.inter (isOpen_interior (s := C.K i))
  obtain ⟨F,hF,hbf,hfv⟩ := exists_compact_between hB hv hi
  obtain ⟨χ,hχ,hχ₀,_⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    𝓘(ℝ,R n) (n := ⊤) hB.isClosed hbf
  let O := V ∩ interior {y | χ y = 1}
  have hO : IsOpen O := T.small.inter isOpen_interior
  have hb : B ⊆ O := subset_inter (hi.trans inter_subset_left)
    (subset_interior_iff_mem_nhdsSet.mpr hχ)
  have hov : W ∪ O ⊆ V := union_subset hw inter_subset_left
  have hwo := hW.union hO
  let E := F \ (W ∪ O)
  have hE : IsCompact E := hF.diff hwo
  have he : E ⊆ (V ∩ interior (C.K i)) \ (A ∪ B) :=
    fun _ h => ⟨hfv h.1,fun j => h.2 (union_subset_union ha hb j)⟩
  obtain ⟨L,hL,hel,hl⟩ := exists_compact_between hE
    (hv.sdiff (hA.union hB).isClosed) he
  have hlv : L ⊆ V := fun _ h => (hl h).1.1
  let Z := blend χ Y (H ∘ s.re)
  have hZ : Maps n U Z := maps_blend χ.contMDiff hF.isClosed (hfv.trans inter_subset_left)
    hχ₀ hY (T.family.reparam s.continuous)
  have out (a) : EqOn (Z a) (Y a) Fᶜ := by
    intro y h
    simp [Z,blend,hχ₀ y h]
  have agree (a) : EqOn (Z a) (H (s.re a)) (W ∪ O) := by
    rintro y (h|h)
    · simp [Z,blend,hold a h]
    · have h1 : χ y = 1 := interior_subset h.2
      simp only [Z,blend,Function.comp_apply,h1,one_smul,add_sub_cancel]
  have zero (a) (h : Y a = X a.2) (e : EqOn (H (s.re a)) (X a.2) V) : Z a = X a.2 := by
    funext y
    by_cases hf : y ∈ F
    · simp [Z,blend,h,e (hfv hf).1]
    · exact (out a hf).trans (congrFun h y)
  have hz0 (p : P) : Z (0,p) = X p := zero _ (h0 p) (by rw [s.start]; exact T.start p)
  have hz (a) : Solves (U \ E) g (Z a) := by
    intro c x hx ht
    by_cases hm : c.val.symm x ∈ W ∪ O
    · have e := (agree a).eventuallyEq_of_mem (hwo.mem_nhds hm)
      exact (metric_congr hx e).trans (T.exact _ c x hx (hov hm))
    · have hf : c.val.symm x ∉ F := fun h => ht.2 ⟨h,hm⟩
      have e := (out a).eventuallyEq_of_mem (hF.isClosed.isOpen_compl.mem_nhds hf)
      exact (metric_congr hx e).trans (hy a c x hx ht.1)
  obtain ⟨r,R,hR,hr,hro,hr0⟩ := repair T.large hE hL hel (hlv.trans T.inside)
    (show L ⊆ C.K i from fun _ h => interior_subset (hl h).1.2) T.initial hZ hz0 hz
  refine ⟨R,(W ∪ O) \ L,D ∪ F ∪ L,s.thenDo r,hwo.sdiff hL.isClosed,
    fun _ h => ⟨union_subset_union ha hb h,fun j => (hl j).2 h⟩,
    fun _ h => hov h.1,(hD.union hF).union hL,
    union_subset (union_subset hd (hfv.trans inter_subset_left)) hlv,hR,hr,?_,?_,?_,?_⟩
  · intro p
    exact hr0 (0,p) (by rw [r.start]; exact hz0 p)
  · intro a y h
    have h₁ : y ∉ L := fun e => h (Or.inr e)
    have h₂ : y ∉ F := fun e => h (Or.inl (Or.inr e))
    have h₃ : y ∉ D := fun e => h (Or.inl (Or.inl e))
    exact (hro a h₁).trans ((out _ h₂).trans (hout _ h₃))
  · exact fun a _ h => (hro a h.2).trans (agree _ h.1)
  · intro p e t
    exact hr0 (t,p) (zero _ (hstat p e _) (e _))

end Gromov.Lifting
end
