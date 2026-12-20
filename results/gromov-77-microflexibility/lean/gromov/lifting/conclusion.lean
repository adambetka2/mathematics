module

public import gromov.lifting.step

@[expose] public section

/-! Finite extension, stability of all local tests, and the parametric lifting theorem. -/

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
  [T2Space M] [SecondCountableTopology M] [IsManifold 𝓘(ℝ,R n) ∞ M]
  [CompactSpace P]

theorem Data.finite (T : Data C S U V g X H) (hK : IsCompact K) (hKV : K ⊆ V) :
    Carried U V g X H K := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (R n) M
  let R := Carried U V g X H
  have empty : R ∅ := by
    refine ⟨X ∘ Prod.snd,∅,∅,⟨id,continuous_id,Eventually.of_forall fun _ => rfl⟩,
      isOpen_empty,Subset.rfl,empty_subset _,isCompact_empty,empty_subset _,
      T.initial.1.reparam continuous_snd,fun a => (T.initial.2 a.2).1,
      fun _ => rfl,fun _ _ _ => rfl,fun _ _ h => False.elim h,fun _ _ _ => rfl⟩
  let extend := fun B : Set M => ∀ A, IsCompact A → R A →
    ∃ D, IsCompact D ∧ A ∪ B ⊆ D ∧ R D
  have e : extend K := by
    refine hK.induction_on (p := extend) ?_ ?_ ?_ ?_
    · exact fun A hA h => ⟨A,hA,union_subset Subset.rfl (empty_subset _),h⟩
    · exact fun _ _ h e A hA ha => by
        obtain ⟨D,hD,hs,hr⟩ := e A hA ha
        exact ⟨D,hD,(union_subset_union Subset.rfl h).trans hs,hr⟩
    · intro B E eb ee A hA ha
      obtain ⟨D,hD,h1,hd⟩ := eb A hA ha
      obtain ⟨F,hF,h2,hf⟩ := ee D hD hd
      exact ⟨F,hF,by rw [← union_assoc]; exact (union_subset_union h1 Subset.rfl).trans h2,hf⟩
    · intro y hy
      obtain ⟨i,hi⟩ := C.covers y
      obtain ⟨B,hB,hb,hv⟩ := exists_compact_subset (T.small.inter isOpen_interior)
        (show y ∈ V ∩ interior (C.K i) from ⟨hKV hy,hi⟩)
      exact ⟨B,mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hb),
        fun A hA ha => ⟨A ∪ B,hA.union hB,Subset.rfl,T.step hA ha hB hv⟩⟩
  obtain ⟨D,_,hs,Y,W,F,s,hW,hd,rest⟩ := e ∅ isCompact_empty empty
  exact ⟨Y,W,F,s,hW,subset_union_right.trans (hs.trans hd),rest⟩

omit [SecondCountableTopology M] [IsManifold 𝓘(ℝ,R n) ∞ M] in
lemma stable (hX : Sections C S g U X) (hY : Maps n U Y) (h0 : ∀ p, Y (0,p) = X p)
    (hK : IsCompact K) (hKU : K ⊆ U) (ho : ∀ a, EqOn (Y a) (X a.2) Kᶜ) :
    ∀ᶠ t in 𝓝 (0 : Time), ∀ p, Regular C S U (Y (t,p)) := by
  let B := {i | (C.K i ∩ K).Nonempty}
  have hb : B.Finite := C.small_finite.finite_nonempty_inter_compact hK
  let D := fun i => (C.chart i).val '' (C.K i ∩ K)
  have he : ∀ᶠ t in 𝓝 (0 : Time), ∀ i ∈ B, ∀ p, ∀ x ∈ D i,
      jet k (localMap (Y (t,p)) (C.chart i)) x ∈ S.domain := by
    refine (eventually_all_finite hb).mpr fun i _ => ?_
    have hc : IsCompact (D i) := ((C.compact i).inter_right hK.isClosed).image_of_continuousOn
      ((C.chart i).val.continuousOn.mono (inter_subset_left.trans (C.small_inside i)))
    refine over_set (B := fun z => jet k (localMap (Y z.1) (C.chart i)) z.2 ∈ S.domain) hc ?_
    rintro p _ ⟨y,hy,rfl⟩
    have H := C.small_inside i hy.1
    have hu := (hY _ _ ((C.chart i).val.map_source H)
      (by rw [(C.chart i).val.left_inv H]; exact hKU hy.2) (0,p)).jets k
    apply hu.eventually
    apply S.isOpen.eventually_mem
    dsimp only
    rw [h0]
    exact (hX.2 p).2 i y hy.1 (hKU hy.2)
  filter_upwards [he] with t ht
  intro p i y hy hu
  by_cases hk : y ∈ K
  · exact ht i ⟨y,hy,hk⟩ p _ ⟨y,⟨hy,hk⟩,rfl⟩
  have h := C.small_inside i hy
  have eq : localMap (Y (t,p)) (C.chart i) =ᶠ[𝓝 ((C.chart i).val y)]
      localMap (X p) (C.chart i) := by
    apply local_congr ((C.chart i).val.map_source h)
    rw [(C.chart i).val.left_inv h]
    exact (ho (t,p)).eventuallyEq_of_mem (hK.isClosed.isOpen_compl.mem_nhds hk)
  have hj : jet k (localMap (Y (t,p)) (C.chart i)) ((C.chart i).val y) =
      jet k (localMap (X p) (C.chart i)) ((C.chart i).val y) :=
    funext fun _ => (eq.iteratedFDeriv ℝ _).eq_of_nhds
  rw [hj]
  exact (hX.2 p).2 i y hy hu

theorem lifting (C : Cover n M) (S : Machine n q k) : Lifts C S := by
  intro P tP cP U V K hU hV hK hKV hVU g X H hX hH he h0
  have T : Data C S U V g X H := ⟨hU,hV,hVU,hX,hH,he,h0⟩
  obtain ⟨Y,W,D,s,hW,hkw,hw,hD,hd,hY,hy,hstart,ho,ha,hf⟩ := T.finite hK hKV
  obtain ⟨r,hr⟩ := clip (stable hX hY hstart hD (hd.trans hVU) ho)
  obtain ⟨ε,hε,ht⟩ := interval (r.fixed.and s.fixed)
  refine ⟨Y ∘ r.re,W,D,ε,hW,hkw,hw,hD,hd,hε,
    ⟨hY.reparam r.continuous,fun a => ⟨hy _,hr a.1 a.2⟩⟩,?_,fun a => ho _,?_,?_⟩
  · intro p
    rw [Function.comp_apply,r.start,hstart]
  · intro t h p
    have eq : s.re (r.re (t,p)) = (t,p) := by simp [Clip.re,(ht t h).2,(ht t h).1]
    have heq := ha (r.re (t,p))
    rw [eq] at heq
    exact heq
  · exact fun p h t => hf p h (r.time t)

open Gromov.Universal

omit [T2Space M] [SecondCountableTopology M] [IsManifold 𝓘(ℝ,R n) ∞ M] in
lemma same_class (C : Cover n M) {A : Plan.System n q} {b : RingX n q}
    (hA : Plan.Inverts A b) : ClassOf C (fromPlan hA) = C.admissible b (Expr.budget A b) := by
  ext X
  constructor
  · rintro ⟨hX,h⟩
    refine ⟨hX,fun i => ?_⟩
    rintro _ ⟨y,hy,rfl⟩
    exact h i y hy trivial
  · rintro ⟨hX,h⟩
    exact ⟨hX,fun i y hy _ => h i _ ⟨y,hy,rfl⟩⟩

theorem parametric : Parametric := by
  intro n q hn hq M hM htop hsep hcount hcharts hman
  obtain ⟨C,ρ,A,b,hρ,hA,hU,_⟩ := global_linear hn hq M
  refine ⟨_,C,fromPlan hA,?_,?_,?_,lifting C _⟩ <;> rw [same_class]
  · exact hU
  · exact infinitesimal hρ hA
  · exact locally_open hA hU

end Gromov.Lifting
end
