module

public import gromov.freedom.paths
public import gromov.unification.background

@[expose] public section

/-! Rigidity, microflexibility and curved inversion measured with the same derivative boxes. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Freedom

open scoped ContDiff Manifold
open Filter Topology Set Targets Jets Jets.RealChart
open Rigidity Unification Bendings Curved Compare
variable {n q : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    {X V : M → R q} {U : Set (M → R q)} {D : Set M} {c : Chart n M}
open Matrix Lifting

def Vanishes (n : ℕ) {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    (X : M → R q) :=
  ∀ c : Chart n M, ∀ p : Curved.domain X c (std q), ∀ D : Set M,
    IsClosed D → Dᶜ.Nonempty → ∀ k, space (identityMetric q) D p k = ⊥

def Abundant (n : ℕ) {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    (X : M → R q) :=
  ∀ c : Chart n M, ∀ p : Curved.domain X c (std q), ∀ D : Set M, IsClosed D →
    c.val.symm p.val ∈ interior D → ∃ k, modes (identityMetric q) D p k > 0

def Law (n : ℕ) {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    {N : Type} [TopologicalSpace N] [ChartedSpace (R q) N]
    (h : Tensors q N) (f : M → N) :=
  ∀ (c : Chart n M) (d : Chart q N) (p : Curved.domain f c d) (D : Set M), IsClosed D →
    c.val.symm p.val ∈ interior D → Rate n (modes h D p) ((q : ℝ) - slots n)

theorem zero_on_support [ConnectedSpace M] (hf : Full X) (hr : KernelRigid n X) :
    Vanishes n X := by
  intro c p D hd ho k
  refine bot_unique (Submodule.span_le.mpr ?_)
  rintro w ⟨V,hv,hz,rfl⟩
  obtain ⟨A,b,_,he⟩ := (hr _ isOpen_univ isConnected_univ _).mp (bends_iff.mp hv)
  obtain ⟨y,hy⟩ := ho
  have hh : ∀ᶠ z in 𝓝 y, A *ᵥ X z + b = (0 : MatQ q) *ᵥ X z + (0 : R q) := by
    filter_upwards [hd.isOpen_compl.eventually_mem hy] with z h
    rw [← he z trivial,hz _ z h trivial]
    simp
  obtain ⟨rfl,rfl⟩ := Unification.unique hf hh
  have h0 : V (std q) = 0 := funext fun z => by simp [he z trivial]
  have hd' : IsOpen (Curved.domain X c (std q)) := by
    have e : Curved.domain X c (std q) = c.val.target :=
      Set.ext fun _ => ⟨fun h => h.1,fun h => ⟨h,trivial⟩⟩
    rw [e]; exact c.val.open_target
  have hY : OnPatch (Curved.domain X c (std q)) (V (std q) ∘ c.val.symm) := by
    rw [h0]; exact fun _ => contDiffAt_const
  have he' := (read_hol hd' p hY).zero (fun x r => by rw [read_val hd' p hY,h0]; rfl) p
  change cut k (readField p (V (std q) ∘ c.val.symm) p) = 0
  rw [he',map_zero]

theorem abundant_of_law (hq : slots n < q) (hl : Law n (identityMetric q) X) :
    Abundant n X := by
  intro c p D hd hi
  have ht := hl c (std q) p D hd hi
  have hp : (0 : ℝ) < q - (slots n : ℝ) := sub_pos.mpr (by exact_mod_cast hq)
  obtain ⟨k,hk⟩ := (Tendsto.eventually_const_lt hp ht).exists
  refine ⟨k+1,Nat.pos_of_ne_zero ?_⟩
  intro he
  simp [he] at hk

variable [T2Space M] [SecondCountableTopology M] [IsManifold 𝓘(ℝ,R n) ∞ M]

theorem curved {N : Type} [TopologicalSpace N] [ChartedSpace (R q) N]
    [IsManifold 𝓘(ℝ,R q) ∞ N] [T2Space N] [SecondCountableTopology N]
    [Nonempty N] [Nonempty M] {h : Tensors q N} (hc : Case42 n q) (hh : PseudoMetric h) :
    ∃ U : Set (M → N), Generic n q U ∧ Inverts n h U ∧
      ∀ f ∈ U, Law n h f ∧ Ambient.Splice n h f := by
  obtain ⟨U,hg,hi,hs⟩ := Ambient.of_case42 (M := M) hc hh
  exact ⟨U,hg,hi,fun f hf => ⟨fun _ _ p _ hd h => density hi hh.1 (hg.1 f hf) hf p hd h,hs f hf⟩⟩

theorem flexible [Nonempty M] (hn : 0 < n) (hq : slots n < q) :
    ∃ (k : ℕ) (C : Cover n M) (S : Nash.Machine n q k),
      let U := ClassOf C S
      GoodSet n U ∧ Infinitesimal n U ∧ Lifts C S ∧ Paths.Integrates n U ∧
      ∀ X ∈ U, Paths.Germs n U X ∧ Abundant n X ∧
        ∀ (c : Chart n M) (p : Curved.domain X c (std q)) (D : Set M), IsClosed D →
          c.val.symm p.val ∈ interior D →
          (∀ k, paths U D p k = space (identityMetric q) D p k) ∧
            Rate n (fun k => Module.finrank ℝ (paths U D p k)) ((q : ℝ) - slots n) := by
  obtain ⟨k,C,S,hg,hi,_,hl,he,_,ha⟩ := Paths.generic (M := M) hn hq
  refine ⟨k,C,S,hg,hi,hl,ha,fun X hx => ?_⟩
  have ht := Paths.realize hg ha hx (he X hx)
  have hs := (hg.1 X hx).1
  have hw : Law n (identityMetric q) X := fun _ _ p _ hd h =>
    density (inverse_as_curved hi) identity_ok.1 (smooth_std.mpr hs) hx p hd h
  refine ⟨ht,abundant_of_law hq hw,fun c p D hd h => ⟨same_jets hs ht p h,?_⟩⟩
  have e : (fun k => Module.finrank ℝ (paths (ClassOf C S) D p k)) =
      modes (identityMetric q) D p := by
    funext j
    rw [same_jets hs ht p h j]
    rfl
  rw [e]
  exact hw c (std q) p D hd h

theorem rigid [ConnectedSpace M] (hn : 0 < n) (hq : q < slots n) :
    ∃ U : Set (M → R q), RelativeGeneric n U ∧ ∀ X ∈ U,
      Global n X ∧ KernelRigid n X ∧ Vanishes n X ∧
      ∀ (c : Chart n M) (p : Curved.domain X c (std q)) (D : Set M),
      IsClosed D → Dᶜ.Nonempty → ∀ k, paths U D p k = ⊥ := by
  obtain ⟨U,hu,h⟩ := strong76 (M := M) hn hq
  refine ⟨U,hu,fun X hx => ?_⟩
  obtain ⟨_,hf,hg,hr⟩ := h X hx
  have hv := zero_on_support hf hr
  refine ⟨hg,hr,hv,fun c p D hd ho k => bot_unique ?_⟩
  exact (tangent_le (hu.1 X hx).1 U D p k).trans_eq (hv c p D hd ho k)

variable [ConnectedSpace M] [Nontrivial M]

omit [SecondCountableTopology M] [IsManifold 𝓘(ℝ,R n) ∞ M] [ConnectedSpace M] in
lemma opposite (h0 : Vanishes n X) (h1 : Abundant n X) : False := by
  obtain ⟨y,z,hy⟩ := exists_pair_ne M
  let c := Curved.Atlas.centerChart n y
  have hc : y ∈ c.val.source := mem_chart_source (R n) y
  let p : Curved.domain X c (std q) := ⟨c.val y,c.val.map_source hc,trivial⟩
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (R n) M
  obtain ⟨D,hd,hi,ho⟩ := exists_compact_between isCompact_singleton
    (isClosed_singleton (X := M) (x := z)).isOpen_compl (singleton_subset_iff.mpr hy)
  have he : c.val.symm p.val = y := c.val.left_inv hc
  obtain ⟨k,hk⟩ := h1 c p D hd.isClosed (he.symm ▸ hi (mem_singleton y))
  have hz : Dᶜ.Nonempty := ⟨z,fun h => ho h rfl⟩
  have e := congrArg (fun S : Submodule ℝ (ArrayAt n k (Fin q)) => Module.finrank ℝ S)
    (h0 c p D hd.isClosed hz k)
  change Module.finrank ℝ (space (identityMetric q) D p k) = Module.finrank ℝ
    (⊥ : Submodule ℝ (ArrayAt n k (Fin q))) at e
  rw [modes,e] at hk
  simp at hk

theorem dichotomy (hn : 0 < n) (hne : q ≠ slots n) (hi : ∃ X : M → R q, Immersion n X) :
    (Typically n (Vanishes (M := M) (q := q) n) ↔ q < slots n) ∧
    (Typically n (Abundant (M := M) (q := q) n) ↔ slots n < q) := by
  have lo (h : q < slots n) : Typically n (Vanishes (M := M) (q := q) n) := by
    obtain ⟨U,hu,hX⟩ := rigid (M := M) hn h
    exact ⟨U,hu,fun _ hx => (hX _ hx).2.2.1⟩
  have high (h : slots n < q) : Typically n (Abundant (M := M) (q := q) n) := by
    obtain ⟨_,_,_,hu,_,_,_,hx⟩ := flexible (M := M) hn h
    refine ⟨_,⟨hu.1,?_,fun X hX => hu.2.2 X hX.1⟩,fun _ hf => (hx _ hf).2.1⟩
    intro X hX
    obtain ⟨w,hw⟩ := hu.2.1 X hX
    exact ⟨w,fun Y hY => hw Y hY.1⟩
  refine ⟨⟨fun h => ?_,lo⟩,⟨fun h => ?_,high⟩⟩
  · by_contra ht
    exact clash h (high (by omega)) hi (fun _ => opposite)
  by_contra ht
  exact clash (lo (by omega)) h hi (fun _ => opposite)

theorem unified_background (hn : 0 < n) (hp : 0 < q) (hne : q ≠ slots n)
    (hi : ∃ X : M → R q, Immersion n X) :
    (Background42 n q ↔ Typically n (Abundant (M := M) (q := q) n)) ∧
    (Background42 n q ↔ ∃ U : Set (M → R q), RelativeGeneric n U ∧ ∀ X ∈ U, Paths.Germs n U X) ∧
    (¬ Background42 n q ↔ Typically n (Vanishes (M := M) (q := q) n)) ∧
    (¬ Background42 n q ↔ Typically n (KernelRigid (M := M) (q := q) n)) := by
  have ht := sharp_background (q := q) hn
  have h0 : ¬ Background42 n q ↔ q < slots n := by rw [ht]; omega
  obtain ⟨hl,hh⟩ := dichotomy hn hne hi
  exact ⟨ht.trans hh.symm,ht.trans (Paths.criterion hn hp hne hi).symm,
    h0.trans hl.symm,h0.trans (Bendings.dichotomy hn hp hne hi).1.symm⟩

theorem unified_layer (hn : 0 < n) (hp : 0 < q) (hne : q ≠ slots n)
    (hi : ∃ X : M → R q, Immersion n X)
    (hr : n ≤ 9 ∨ n ≤ 3 * (q - slots n) + 5 ∨ q ≤ slots n) :
    (Case42 n q ↔ Typically n (Abundant (M := M) (q := q) n)) ∧
    (Case42 n q ↔ ∃ U : Set (M → R q), RelativeGeneric n U ∧ ∀ X ∈ U, Paths.Germs n U X) ∧
    (¬ Case42 n q ↔ Typically n (Vanishes (M := M) (q := q) n)) ∧
    (¬ Case42 n q ↔ Typically n (KernelRigid (M := M) (q := q) n)) := by
  have ht := sharp42_layer hn hr
  have h0 : ¬ Case42 n q ↔ q < slots n := by rw [ht]; omega
  obtain ⟨hl,hh⟩ := dichotomy hn hne hi
  exact ⟨ht.trans hh.symm,ht.trans (Paths.criterion hn hp hne hi).symm,
    h0.trans hl.symm,h0.trans (Bendings.dichotomy hn hp hne hi).1.symm⟩

theorem unified_reorder (hn : 0 < n) (hp : 0 < q) (hne : q ≠ slots n)
    (hi : ∃ X : M → R q, Immersion n X)
    (hr : n ≤ 9 ∨ n ≤ 3 * (q - slots n) + 5 ∨
    n ≤ 4 * (q - slots n) + 3 ∧ n < 3 * (q - slots n + 3) ∨ q ≤ slots n) :
    (Case42 n q ↔ Typically n (Abundant (M := M) (q := q) n)) ∧
    (Case42 n q ↔ ∃ U : Set (M → R q), RelativeGeneric n U ∧ ∀ X ∈ U, Paths.Germs n U X) ∧
    (¬ Case42 n q ↔ Typically n (Vanishes (M := M) (q := q) n)) ∧
    (¬ Case42 n q ↔ Typically n (KernelRigid (M := M) (q := q) n)) := by
  have ht := sharp42_reorder hn hr
  have h0 : ¬ Case42 n q ↔ q < slots n := by rw [ht]; omega
  obtain ⟨hl,hh⟩ := dichotomy hn hne hi
  exact ⟨ht.trans hh.symm,ht.trans (Paths.criterion hn hp hne hi).symm,
    h0.trans hl.symm,h0.trans (Bendings.dichotomy hn hp hne hi).1.symm⟩

theorem unified (hn : 0 < n) (hp : 0 < q) (hne : q ≠ slots n)
    (hi : ∃ X : M → R q, Immersion n X)
    (hr : n ≤ 3 * (q - slots n) + 5 ∨ q ≤ slots n) :
    (Case42 n q ↔ Typically n (Abundant (M := M) (q := q) n)) ∧
    (Case42 n q ↔ ∃ U : Set (M → R q), RelativeGeneric n U ∧ ∀ X ∈ U, Paths.Germs n U X) ∧
    (¬ Case42 n q ↔ Typically n (Vanishes (M := M) (q := q) n)) ∧
    (¬ Case42 n q ↔ Typically n (KernelRigid (M := M) (q := q) n)) :=
  unified_layer hn hp hne hi (.inr hr)

end Gromov.Freedom
end
