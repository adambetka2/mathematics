module

public import Gromov.Bendings.Velocity
public import Gromov.Bendings.Above

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Bendings.Paths
open scoped ContDiff Manifold
open Filter Topology Set Targets Nash Patching Lifting

variable {n q k : ℕ} {P M : Type} [TopologicalSpace P] [TopologicalSpace M]
    [ChartedSpace (R n) M] {K D : Set M} {C : Cover n M} {S : Machine n q k}
    {X V : P → M → R q} {g : P → Tensors n M} {Y : Time × P → M → R q}

structure Path (n : ℕ) {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    (U : Set (M → R q)) (X V : P → M → R q) (D : Set M)
    (Y : Time × P → M → R q) (ε : Time) : Prop where
  positive : 0 < ε
  maps : Maps n univ Y
  start : ∀ p, Y (0,p) = X p
  fixed : ∀ a, EqOn (Y a) (X a.2) Dᶜ
  regular : ∀ t ≤ ε, ∀ p, Y (t,p) ∈ U
  remainder : Remainder n (Y - trial X V)
  velocity : Tangent n X V Y

def Prescribes (n : ℕ) {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    (U : Set (M → R q)) : Prop :=
  ∀ (P : Type) [TopologicalSpace P] [CompactSpace P] (K D : Set M),
    IsCompact K → IsCompact D → K ⊆ interior D →
    ∀ X V : P → M → R q, (∀ p, X p ∈ U) → Maps n univ X → Maps n univ V →
    (∀ p, EqOn (V p) 0 Kᶜ) → ∀ g : P → Tensors n M, Data K g →
      ∃ (Y : Time × P → M → R q) (ε : Time), Path n U X V D Y ε ∧
        ∀ t ≤ ε, ∀ p, same (metric (Y (t,p)))
          (metric (X p) + t.val • linearized (X p) (V p) + (t.val^2) • g p)

def Integrates (n : ℕ) {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    (U : Set (M → R q)) : Prop :=
  ∀ (P : Type) [TopologicalSpace P] [CompactSpace P] (K D : Set M),
    IsCompact K → IsCompact D → K ⊆ interior D →
    ∀ X V : P → M → R q, (∀ p, X p ∈ U) → Maps n univ X → Maps n univ V →
    (∀ p, EqOn (V p) 0 Kᶜ) → (∀ p, BendsOn n (X p) (V p) univ) →
      ∃ (Y : Time × P → M → R q) (ε : Time), Path n U X V D Y ε ∧
        ∀ t ≤ ε, ∀ p, same (metric (n := n) (Y (t,p))) (metric (X p))

lemma stable [CompactSpace P] [T2Space M] (hx : ∀ p, X p ∈ ClassOf C S)
    (hy : Maps n univ Y) (h₀ : ∀ p, Y (0,p) = X p)
    (hd : IsCompact D) (ho : ∀ a, EqOn (Y a) (X a.2) Dᶜ) :
    ∀ᶠ t in 𝓝 (0 : Time), ∀ p, Y (t,p) ∈ ClassOf C S := by
  let I := {i | (C.K i ∩ D).Nonempty}
  have hi : I.Finite := C.small_finite.finite_nonempty_inter_compact hd
  let E := fun i => (C.chart i).val '' (C.K i ∩ D)
  have he : ∀ᶠ t in 𝓝 (0 : Time), ∀ i ∈ I, ∀ p, ∀ x ∈ E i,
      jet k (localMap (Y (t,p)) (C.chart i)) x ∈ S.domain := by
    refine (eventually_all_finite hi).mpr fun i _ =>
      over_set (B := fun z => jet k (localMap (Y z.1) (C.chart i)) z.2 ∈ S.domain)
        (((C.compact i).inter_right hd.isClosed).image_of_continuousOn
          ((C.chart i).val.continuousOn.mono (inter_subset_left.trans (C.small_inside i)))) ?_
    rintro p _ ⟨z,hz,rfl⟩
    have hc := (C.chart i).val.map_source (C.small_inside i hz.1)
    apply (hy _ _ hc trivial (0,p)).jets k |>.eventually
    apply S.isOpen.eventually_mem
    dsimp only
    rw [h₀]
    exact (hx p).2 i z hz.1 trivial
  filter_upwards [he] with t ht
  intro p
  refine ⟨maps_smooth hy _,?_⟩
  intro i z hz _
  by_cases h : z ∈ D
  · exact ht i ⟨z,hz,h⟩ p _ ⟨z,⟨hz,h⟩,rfl⟩
  rw [jet_germ (C.small_inside i hz)
    ((ho (t,p)).eventuallyEq_of_mem (hd.isClosed.isOpen_compl.mem_nhds h))]
  exact (hx p).2 i z hz trivial

variable [T2Space M] [IsManifold 𝓘(ℝ,R n) ∞ M] [SecondCountableTopology M]

theorem solve (C : Cover n M) (S : Machine n q k) : Prescribes n (ClassOf C S) := by
  intro P tp cp K D hk hd hi X V hx hX hv ho g hg
  have ha := trial_maps hX hv
  have h₀ (p) : trial X V (0,p) = X p := by simp [trial]
  have hfit (p) : trial X V (0,p) ∈ ClassOf C S := by rw [h₀]; exact hx p
  obtain ⟨U,hu,hu₀,huo,h⟩ := prescribe hk hi (hg.sub (metric_data hk hv ho)) ha hfit
  let Y := trial X V + U
  have hy : Maps n univ Y := ha.add hu.maps
  have hy₀ (p) : Y (0,p) = X p := by simp [Y,h₀,hu₀]
  have hyo (a) : EqOn (Y a) (X a.2) Dᶜ := by
    intro z hz
    have hzk : z ∈ Kᶜ := fun h => hz (interior_subset (hi h))
    simp [Y,trial,ho a.2 hzk,huo a hz]
  obtain ⟨ε,hε,he⟩ := interval ((stable hx hy hy₀ hd hyo).and h)
  have hr : Remainder n (Y - trial X V) := by simpa [Y] using hu
  refine ⟨Y,ε,⟨hε,hy,hy₀,hyo,fun t ht => (he t ht).1,hr,tangent hr⟩,?_⟩
  intro t ht p c x hxc
  refine ((he t ht).2 p c hxc).trans ?_
  simp only [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,trial,
    expansion (maps_smooth hX p) (maps_smooth hv p) t.val hxc,smul_sub]
  abel

omit [T2Space M] [IsManifold 𝓘(ℝ,R n) ∞ M] [SecondCountableTopology M] in
theorem integrate {U : Set (M → R q)} (hs : Prescribes n U) : Integrates n U := by
  intro P tp cp K D hk hd hi X V hx hX hv ho hb
  have hz : Data K (0 : P → Tensors n M) := by
    refine ⟨fun _ => ⟨fun _ => contDiffOn_const,fun _ _ _ _ _ => rfl,?_⟩,
      fun _ _ _ _ => Family.const (Reg.of_global contDiff_const),fun _ _ _ _ _ => rfl⟩
    intro c a x _ _ i j
    simp
  obtain ⟨Y,ε,hy,h⟩ := hs P K D hk hd hi X V hx hX hv ho _ hz
  refine ⟨Y,ε,hy,?_⟩
  intro t ht p c x hxc
  refine (h t ht p c hxc).trans ?_
  simp only [Pi.add_apply,Pi.smul_apply,Pi.zero_apply,(hb p c _ hxc trivial).2,smul_zero,add_zero]

variable [Nonempty M]

theorem generic (hn : 0 < n) (hq : slots n < q) :
    ∃ (k : ℕ) (C : Cover n M) (S : Machine n q k),
      GoodSet n (ClassOf C S) ∧ Infinitesimal n (ClassOf C S) ∧ LocallyOpen n (ClassOf C S) ∧
      Lifts C S ∧ (∀ X ∈ ClassOf C S, Extends n X) ∧
      Prescribes n (ClassOf C S) ∧ Integrates n (ClassOf C S) := by
  obtain ⟨k,C,S,hg,hi,ho,hl,he⟩ := strong77 (M := M) hn hq
  exact ⟨k,C,S,hg,hi,ho,hl,he,solve C S,integrate (solve C S)⟩

end Gromov.Bendings.Paths
end
