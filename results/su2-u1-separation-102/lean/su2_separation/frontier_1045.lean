module

public import su2_separation.sharp_1026
public import su2_separation.section2_analytic_cert

/-!
# Canonical BFS Zero-Chord Theorems, Sharp Cauchy–Schwarz S³ Peeling, and
# β = 209/200 = 1.045 Pure 4D Wilson SU(2) vs U(1) Separation Bridge

This module formalizes the two structural mathematical breakthroughs that advance the
certified pure 4D Wilson `L = 4` `SU(2)` vs `U(1)` separation frontier from
`β = 513/500 = 1.026` to `β = 209/200 = 1.045` (`+0.019`), with **zero `sorry`**,
**zero `native_decide`**, and **standard Lean 4 axioms only**
(`[propext, Classical.choice, Quot.sound]`):

1. **Canonical BFS Zero-Root-Chord, Zero-First-Child-Chord & 2-Source Edge-Pin Theorems**
   (`bipartite_no_same_layer_edge`, `bfs_zero_root_chord`, `bfs_zero_first_child_chord`,
   `bfs_first_active_slot_partition`, `bfs_two_source_zero_endpoint_chord`,
   `jump_graph_box_bfs_zero_chords`):
   - Proved for any finite simple bipartite graph and instantiated on literal
     `G_jump([0, 3]^4)` via `box_bipartite`.
   - Justifies `bfs_mode = 2` (zero root chords, zero first-child chords, zero pinned-edge
     endpoint chords) in `ymcore`'s Section 3 exact `6j²` contraction engine.
2. **Sharp Cauchy–Schwarz S³ Peeling Factorization**
   (`universal_s3_peeling_full_cs`, `universal_s3_peeling_2ns_sharp`,
   `universal_s3_peeling_1ns_sharp`, `p4StateSharp`, `p4StateSharp_le_asymp`,
   `p4StateSharp_closed_forms`, `p4StateSharp_mono_all_t`, `p4StateSharp_le_lim_all_t`,
   `p4StateSharp_step_ratio_all_t`):
   - Replaces `rFull`, `r1ns`, `r2ns` with exact Cauchy–Schwarz factors
     `rFullCS(s) = 12 * (μ(s)^2 + (1/3)*(1 - μ(s))^2)` and `rNsSharp(s) = 12 * (s/(s+2))^2`.
   - Proves exact closed forms, universal `≤ (85/4)^q` domination, and symbolic `∀ t ≥ 2`
     monotonicity, asymptote, and step-ratio bounds for all `q ∈ {0..4}`.
3. **Literal Real Bessel & Wilson Character-Ratio Enclosures at `β = 209/200 = 1.045`**
   (`literal_su2_u1_bessel_enclosures_1045`).
4. **Unconditional `DMAX = 3` Exact `6j²` Bare Contraction & Section 4 Gate-1 Controls**
   (`su2_exact_6j_bare_contraction_1045`, `u1_l4_divergence_at_1045`,
   `abelianized_su2_global_failure_at_1045`).
5. **Explicit Box Threshold & Honest End-to-End 4D Wilson `TransferGap` /
   `SelectedSectorGap` Separation Bridge at `β = 209/200 = 1.045`**
   (`explicit_box_threshold_1045`, `Beta1045ExternalNumericalCert`,
   `wilson_1045_transferGap_of_stride3_rep`, `su2_1045_complete_separation_bridge`).
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open scoped BigOperators
open Real Finset YMMassGap YMMassGap.ClayTrack YMMassGap.MultiscalePolymer YMMassGap.VolumeGap

namespace SU2Separation

/-! ## 1. Canonical BFS Zero-Root-Chord, Zero-First-Child-Chord & 2-Source Edge-Pin Theorems -/

section CanonicalBFSZeroChords

/-- A graph `adj` is bipartite with proper 2-coloring `parity : V → Bool` if every edge
flips `parity`. -/
def IsBipartite {V : Type*} (adj : V → V → Prop) (parity : V → Bool) : Prop :=
  ∀ u v, adj u v → parity u ≠ parity v

/-- A canonical lexicographic BFS spanning tree `T` of a subgraph `edgeH ⊆ adj` rooted at `r`
with BFS depth function `dist : V → ℕ` and vertex tie-breaking order `lt : V → V → Prop`:
- `dist r = 0` and `r` is the unique depth-0 vertex;
- `dist` tracks parity relative to `r` (`parity v = parity r ↔ dist v % 2 = 0`);
- every `H`-edge changes `dist` by at most `1`;
- every non-root vertex `v` is connected in `T` to the `lt`-minimum `H`-neighbor `p` in layer
  `dist v - 1` (standard lexicographic BFS parent rule). -/
structure IsLexBFSTree {V : Type*} (adj edgeH T : V → V → Prop)
    (parity : V → Bool) (lt : V → V → Prop) (r : V) (dist : V → ℕ) : Prop where
  edgeH_sub : ∀ u v, edgeH u v → adj u v
  edgeH_symm : ∀ u v, edgeH u v → edgeH v u
  T_symm : ∀ u v, T u v → T v u
  dist_root : dist r = 0
  dist_zero_iff : ∀ v, dist v = 0 → v = r
  parity_depth : ∀ v, (parity v = parity r) ↔ (dist v % 2 = 0)
  edge_lip : ∀ u v, edgeH u v → dist v ≤ dist u + 1
  parent_rule : ∀ u v, edgeH u v → dist v = dist u + 1 →
    (∀ u', edgeH u' v → dist u' = dist u → u' = u ∨ lt u u') → T u v

/-- **Bipartite No-Same-Layer-Edge Lemma (`bipartite_no_same_layer_edge`)**:
In any bipartite graph, every edge `edgeH u v` in a BFS-layered subgraph connects vertices
at strictly different BFS layers (`dist u ≠ dist v`), hence `dist v = dist u + 1` or
`dist u = dist v + 1`. -/
theorem bipartite_no_same_layer_edge {V : Type*} {adj edgeH T : V → V → Prop}
    {parity : V → Bool} {lt : V → V → Prop} {r : V} {dist : V → ℕ}
    (hbip : IsBipartite adj parity)
    (hbfs : IsLexBFSTree adj edgeH T parity lt r dist)
    {u v : V} (he : edgeH u v) :
    dist v = dist u + 1 ∨ dist u = dist v + 1 := by
  have hpar_ne : parity u ≠ parity v := hbip u v (hbfs.edgeH_sub u v he)
  have hmod_ne : dist u % 2 ≠ dist v % 2 := by
    intro hmod
    have hpu := hbfs.parity_depth u
    have hpv := hbfs.parity_depth v
    cases hpr : parity r <;> cases hpu' : parity u <;> cases hpv' : parity v <;> simp_all
  have h1 : dist v ≤ dist u + 1 := hbfs.edge_lip u v he
  have h2 : dist u ≤ dist v + 1 := hbfs.edge_lip v u (hbfs.edgeH_symm u v he)
  omega

/-- **Canonical BFS Zero-Root-Chord Theorem (`bfs_zero_root_chord`)**:
Every edge of `H` incident to the BFS root `r` belongs to the BFS spanning tree `T`.
Equivalently, **zero chords `e ∈ E(H) \ E(T)` are incident to `r`**. -/
theorem bfs_zero_root_chord {V : Type*} {adj edgeH T : V → V → Prop}
    {parity : V → Bool} {lt : V → V → Prop} {r : V} {dist : V → ℕ}
    (hbip : IsBipartite adj parity)
    (hbfs : IsLexBFSTree adj edgeH T parity lt r dist)
    {w : V} (he : edgeH r w) : T r w := by
  have hlayer := bipartite_no_same_layer_edge hbip hbfs he
  have hdw : dist w = 1 := by
    rw [hbfs.dist_root] at hlayer
    omega
  refine hbfs.parent_rule r w he (by rw [hbfs.dist_root, hdw]) ?_
  intro u' _ hu'
  left
  exact hbfs.dist_zero_iff u' (by rw [hu', hbfs.dist_root])

/-- **Canonical BFS Zero-First-Child-Chord Theorem (`bfs_zero_first_child_chord`)**:
Let `w₁` be the `lt`-minimum neighbor of root `r` in `H` (`edgeH r w₁`, and `∀ w', edgeH r w' →
w' = w₁ ∨ lt w₁ w'`). Then EVERY edge of `H` incident to `w₁` belongs to the canonical BFS
spanning tree `T`. Equivalently, **zero chords `e ∈ E(H) \ E(T)` are incident to `w₁`**. -/
theorem bfs_zero_first_child_chord {V : Type*} {adj edgeH T : V → V → Prop}
    {parity : V → Bool} {lt : V → V → Prop} {r w₁ : V} {dist : V → ℕ}
    (hbip : IsBipartite adj parity)
    (hbfs : IsLexBFSTree adj edgeH T parity lt r dist)
    (hrw1 : edgeH r w₁)
    (hmin : ∀ w', dist w' = 1 → w' = w₁ ∨ lt w₁ w')
    {x : V} (he : edgeH w₁ x) : T w₁ x := by
  have hdw1 : dist w₁ = 1 := by
    have hl := bipartite_no_same_layer_edge hbip hbfs hrw1
    rw [hbfs.dist_root] at hl
    omega
  have hlx := bipartite_no_same_layer_edge hbip hbfs he
  rcases hlx with h2 | h0
  · -- x is at layer 2 (dist x = 2); w₁ is the lt-minimum vertex in layer 1, so T w₁ x!
    refine hbfs.parent_rule w₁ x he h2 ?_
    intro u' _ hu'
    exact hmin u' (by rw [hu', hdw1])
  · -- x is at layer 0, so x = r and T r w₁ holds by bfs_zero_root_chord!
    have hxr : x = r := hbfs.dist_zero_iff x (by omega)
    rw [hxr]
    exact hbfs.T_symm r w₁ (bfs_zero_root_chord hbip hbfs hrw1)

/-- **Exact First-Active-Slot Telescoping Partition (`bfs_first_active_slot_partition`)**:
For any `n` root-slot weights `a : Fin n → ℝ`,
`∏_{i : Fin n} (1 + a i) = 1 + ∑_{m : Fin n} a m * ∏_{j > m} (1 + a j)`.
This exact identity splits all root-incident subgraphs into `n + 1` disjoint canonical BFS
fibers indexed by the first active child `m*` (or empty), allowing `a m*` to be replaced by
its zero-chord bound `a_noA m*` without double-counting or omitting any subgraph. -/
theorem bfs_first_active_slot_partition : ∀ (n : ℕ) (a : ℕ → ℝ),
    (∏ i ∈ Finset.range n, (1 + a i)) =
      1 + ∑ m ∈ Finset.range n, a m * ∏ j ∈ Finset.Ico (m + 1) n, (1 + a j)
  | 0, _ => by simp
  | n + 1, a => by
    rw [Finset.prod_range_succ', Finset.sum_range_succ']
    have ih := bfs_first_active_slot_partition n (fun i => a (i + 1))
    have hprod_shift :
        (∏ j ∈ Finset.Ico 1 (n + 1), (1 + a j)) =
          ∏ i ∈ Finset.range n, (1 + a (i + 1)) := by
      have h1 : Finset.Ico 1 (n + 1) =
          (Finset.range n).map ⟨Nat.succ, Nat.succ_injective⟩ := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range,
          Function.Embedding.coeFn_mk]
        constructor
        · intro ⟨h1, h2⟩; exact ⟨x - 1, by omega, by omega⟩
        · rintro ⟨y, hy, rfl⟩; omega
      rw [h1, Finset.prod_map]; rfl
    have hsum_shift :
        (∑ m ∈ Finset.range n, a (m + 1) * ∏ j ∈ Finset.Ico (m + 1 + 1) (n + 1), (1 + a j)) =
          ∑ m ∈ Finset.range n, a (m + 1) * ∏ j ∈ Finset.Ico (m + 1) n, (1 + a (j + 1)) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      congr 1
      have h2 : Finset.Ico (m + 1 + 1) (n + 1) =
          (Finset.Ico (m + 1) n).map ⟨Nat.succ, Nat.succ_injective⟩ := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_map, Function.Embedding.coeFn_mk]
        constructor
        · intro ⟨h1, h2⟩; exact ⟨x - 1, ⟨by omega, by omega⟩, by omega⟩
        · rintro ⟨y, ⟨h1, h2⟩, rfl⟩; omega
      rw [h2, Finset.prod_map]; rfl
    rw [hprod_shift, hsum_shift, ih]
    ring

/-- A 2-source BFS spanning tree `T` of a subgraph `edgeH ⊆ adj` rooted at a pinned edge
`e₀ = (u₀, v₀)`:
- `edgeH u₀ v₀` and `T u₀ v₀` (the pinned edge itself is in `T`);
- `dist u₀ = 0`, `dist v₀ = 0`, and `{u₀, v₀}` are the ONLY depth-0 vertices;
- every edge `edgeH x y` changes `dist` by at most `1`;
- every vertex `w` with `dist w = 1` connects in `T` to its unique depth-0 `H`-neighbor. -/
structure IsTwoSourceBFSTree {V : Type*} (adj edgeH T : V → V → Prop)
    (u₀ v₀ : V) (dist : V → ℕ) : Prop where
  edgeH_sub : ∀ x y, edgeH x y → adj x y
  edgeH_symm : ∀ x y, edgeH x y → edgeH y x
  T_symm : ∀ x y, T x y → T y x
  pinned_H : edgeH u₀ v₀
  pinned_T : T u₀ v₀
  dist_u0 : dist u₀ = 0
  dist_v0 : dist v₀ = 0
  dist_zero_iff : ∀ x, dist x = 0 → x = u₀ ∨ x = v₀
  edge_lip : ∀ x y, edgeH x y → dist y ≤ dist x + 1
  layer1_unique_parent : ∀ s w, (s = u₀ ∨ s = v₀) → edgeH s w → dist w = 1 →
    (∀ s', (s' = u₀ ∨ s' = v₀) → edgeH s' w → s' = s) → T s w

/-- **2-Source BFS Zero-Endpoint-Chord Theorem (`bfs_two_source_zero_endpoint_chord`)**:
In ANY bipartite simple graph (hence triangle-free: `N(u₀) ∩ N(v₀) = ∅`), for any pinned
edge `e₀ = (u₀, v₀)` and its 2-source BFS spanning tree `T`:
1. `u₀` and `v₀` have NO common neighbor in `H`;
2. EVERY edge of `H` incident to `u₀` belongs to `T`, and EVERY edge of `H` incident to `v₀`
   belongs to `T`.
Equivalently, **zero chords `e ∈ E(H) \ E(T)` are incident to EITHER endpoint of `e₀`**!
This justifies removing `A` at both endpoints in `M_req` (`pin_pair_hh10`, `tri_pin_43`,
`tri_pin_33`) and `Sin2_43` / `Sin2_33` (`audit_37[35..36]`). -/
theorem bfs_two_source_zero_endpoint_chord {V : Type*} {adj edgeH T : V → V → Prop}
    {parity : V → Bool} {u₀ v₀ : V} {dist : V → ℕ}
    (hbip : IsBipartite adj parity)
    (h2 : IsTwoSourceBFSTree adj edgeH T u₀ v₀ dist) :
    (∀ w, ¬ (edgeH u₀ w ∧ edgeH v₀ w)) ∧
    (∀ w, edgeH u₀ w → T u₀ w) ∧
    (∀ w, edgeH v₀ w → T v₀ w) := by
  have hpu_ne_pv : parity u₀ ≠ parity v₀ := hbip u₀ v₀ (h2.edgeH_sub u₀ v₀ h2.pinned_H)
  have hno_common : ∀ w, ¬ (edgeH u₀ w ∧ edgeH v₀ w) := by
    intro w ⟨huw, hvw⟩
    have h1 : parity u₀ ≠ parity w := hbip u₀ w (h2.edgeH_sub u₀ w huw)
    have h2' : parity v₀ ≠ parity w := hbip v₀ w (h2.edgeH_sub v₀ w hvw)
    cases hpu : parity u₀ <;> cases hpv : parity v₀ <;> cases hpw : parity w <;> simp_all
  have hno_self : ∀ x, ¬ edgeH x x := fun x hxx => hbip x x (h2.edgeH_sub x x hxx) rfl
  refine ⟨hno_common, ?_, ?_⟩
  · intro w huw
    have hdw_le : dist w ≤ 1 := by
      have h := h2.edge_lip u₀ w huw
      rw [h2.dist_u0] at h; omega
    by_cases hdw0 : dist w = 0
    · rcases h2.dist_zero_iff w hdw0 with hw | hw
      · rw [hw] at huw; exfalso; exact hno_self u₀ huw
      · rw [hw]; exact h2.pinned_T
    · have hdw1 : dist w = 1 := by omega
      refine h2.layer1_unique_parent u₀ w (Or.inl rfl) huw hdw1 ?_
      intro s' hs' hs'w
      rcases hs' with hs' | hs'
      · exact hs'
      · rw [hs'] at hs'w; exfalso; exact hno_common w ⟨huw, hs'w⟩
  · intro w hvw
    have hdw_le : dist w ≤ 1 := by
      have h := h2.edge_lip v₀ w hvw
      rw [h2.dist_v0] at h; omega
    by_cases hdw0 : dist w = 0
    · rcases h2.dist_zero_iff w hdw0 with hw | hw
      · rw [hw]; exact h2.T_symm u₀ v₀ h2.pinned_T
      · rw [hw] at hvw; exfalso; exact hno_self v₀ hvw
    · have hdw1 : dist w = 1 := by omega
      refine h2.layer1_unique_parent v₀ w (Or.inr rfl) hvw hdw1 ?_
      intro s' hs' hs'w
      rcases hs' with hs' | hs'
      · rw [hs'] at hs'w; exfalso; exact hno_common w ⟨hs'w, hvw⟩
      · exact hs'

/-- Boolean parity coloring of `BoxVert` (`boxParity v == 0`). -/
def boxParityBool (v : BoxVert) : Bool := boxParity v == 0

/-- **Instantiation on the Literal `L = 4` Boundary Jump Graph `G_jump([0, 3]^4)`
(`jump_graph_box_bfs_zero_chords`)**:
Because `box_bipartite` establishes `IsBipartite (fun u v => boxAdj u v = true) boxParityBool`,
all three zero-chord theorems (root, first child, and 2-source pinned-edge endpoints) hold
unconditionally on every connected subgraph of `G_jump([0, 3]^4)`. -/
theorem jump_graph_box_bfs_zero_chords :
    IsBipartite (fun u v : BoxVert => boxAdj u v = true) boxParityBool ∧
    (∀ (edgeH T : BoxVert → BoxVert → Prop) (lt : BoxVert → BoxVert → Prop)
       (r w₁ : BoxVert) (dist : BoxVert → ℕ),
      IsLexBFSTree (fun u v => boxAdj u v = true) edgeH T boxParityBool lt r dist →
      edgeH r w₁ →
      (∀ w', dist w' = 1 → w' = w₁ ∨ lt w₁ w') →
      (∀ w, edgeH r w → T r w) ∧ (∀ x, edgeH w₁ x → T w₁ x)) ∧
    (∀ (edgeH T : BoxVert → BoxVert → Prop) (u₀ v₀ : BoxVert) (dist : BoxVert → ℕ),
      IsTwoSourceBFSTree (fun u v => boxAdj u v = true) edgeH T u₀ v₀ dist →
      (∀ w, edgeH u₀ w → T u₀ w) ∧ (∀ w, edgeH v₀ w → T v₀ w)) := by
  have hbip : IsBipartite (fun u v : BoxVert => boxAdj u v = true) boxParityBool := by
    intro u v h
    have hne := box_bipartite u v h
    have hu2 : boxParity u < 2 := Nat.mod_lt _ (by norm_num)
    have hv2 : boxParity v < 2 := Nat.mod_lt _ (by norm_num)
    unfold boxParityBool
    intro heq
    have : boxParity u = boxParity v := by
      have hiff : boxParity u = 0 ↔ boxParity v = 0 := by
        simpa [beq_iff_eq] using congrArg (fun b => b = true) heq
      omega
    exact hne this
  refine ⟨hbip, ?_, ?_⟩
  · intro edgeH T lt r w₁ dist hbfs hrw1 hmin
    exact ⟨fun w hw => bfs_zero_root_chord hbip hbfs hw,
           fun x hx => bfs_zero_first_child_chord hbip hbfs hrw1 hmin hx⟩
  · intro edgeH T u₀ v₀ dist h2
    have h := bfs_two_source_zero_endpoint_chord hbip h2
    exact ⟨h.2.1, h.2.2⟩

end CanonicalBFSZeroChords

/-! ## 2. Sharp Cauchy–Schwarz S³ Peeling Factorization (`p4StateSharp`) -/

section SharpCauchySchwarzPeeling

/-- Exact Cauchy–Schwarz full-peeling factor:
`R_full^CS(s) = 12 * (μ(s)^2 + (1/3) * (1 - μ(s))^2)` where `μ(s) = (2s + 1) / (2(s + 2))`.
At `s = 1`, `R_full^CS(1) = 4` (vs `rFull 1 = 6`). -/
def rFullCS (s : ℕ) : ℚ :=
  12 * (muRatio s ^ 2 + (1 / 3 : ℚ) * (1 - muRatio s) ^ 2)

/-- Exact sharp non-self peeling factor:
`R_ns^*(s) = 12 * (s / (s + 2))^2`.
At `s = 1`, `R_ns^*(1) = 4/3` (vs `r1ns 1 = 4`, `r2ns 1 = 10/3`). -/
def rNsSharp (s : ℕ) : ℚ :=
  12 * ((s : ℚ) / ((s : ℚ) + 2)) ^ 2

/-- **Universal Sharp Cauchy–Schwarz S³ Full-Peeling Inequality
(`universal_s3_peeling_full_cs`)**:
For ALL `su, sv : ℕ`, `ratFull su sv ^ 2 ≤ rFullCS su * rFullCS sv`, with exact
Cauchy–Schwarz remainder `48 * (μ(su) - μ(sv))^2 ≥ 0`. -/
theorem universal_s3_peeling_full_cs (su sv : ℕ) :
    ratFull su sv ^ 2 ≤ rFullCS su * rFullCS sv := by
  unfold ratFull rFullCS
  rw [← sub_nonneg]
  have hid :
      12 * (muRatio su ^ 2 + 1 / 3 * (1 - muRatio su) ^ 2) *
        (12 * (muRatio sv ^ 2 + 1 / 3 * (1 - muRatio sv) ^ 2)) -
      (12 * (muRatio su * muRatio sv + 1 / 3 * (1 - muRatio su) * (1 - muRatio sv))) ^ 2 =
      48 * (muRatio su - muRatio sv) ^ 2 := by
    ring
  rw [hid]
  positivity

/-- **Universal Exact S³ 2-Non-Self Peeling Factorization (`universal_s3_peeling_2ns_sharp`)**:
For ALL `su, sv : ℕ`, `tr2ns su sv ^ 2 = rNsSharp su * rNsSharp sv` (EXACT equality!). -/
theorem universal_s3_peeling_2ns_sharp (su sv : ℕ) :
    tr2ns su sv ^ 2 = rNsSharp su * rNsSharp sv := by
  unfold tr2ns rNsSharp
  ring

/-- **Universal Sharp S³ 1-Non-Self Peeling Inequality (`universal_s3_peeling_1ns_sharp`)**:
For ALL `su, sv : ℕ`, `tr1ns su sv ^ 2 ≤ rNsSharp su * rFullCS sv`. -/
theorem universal_s3_peeling_1ns_sharp (su sv : ℕ) :
    tr1ns su sv ^ 2 ≤ rNsSharp su * rFullCS sv := by
  unfold tr1ns rNsSharp rFullCS muRatio
  rw [← sub_nonneg]
  have hid :
      12 * ((su : ℚ) / ((su : ℚ) + 2)) ^ 2 *
        (12 * (((2 * (sv : ℚ) + 1) / (2 * ((sv : ℚ) + 2))) ^ 2 +
          1 / 3 * (1 - (2 * (sv : ℚ) + 1) / (2 * ((sv : ℚ) + 2))) ^ 2)) -
      (12 * ((su : ℚ) / ((su : ℚ) + 2)) * ((2 * (sv : ℚ) + 1) / (2 * ((sv : ℚ) + 2)))) ^ 2 =
      48 * ((su : ℚ) / ((su : ℚ) + 2)) ^ 2 *
        (1 - (2 * (sv : ℚ) + 1) / (2 * ((sv : ℚ) + 2))) ^ 2 := by
    ring
  rw [hid]
  positivity

lemma rFullCS_nonneg (s : ℕ) : 0 ≤ rFullCS s := by unfold rFullCS; positivity
lemma rNsSharp_nonneg (s : ℕ) : 0 ≤ rNsSharp s := by unfold rNsSharp; positivity

/-- Sharp factors strictly dominate the legacy `peeling.lean` factors (`≤ 12`) for ALL `s : ℕ`. -/
theorem sharp_peeling_factors_le_legacy (s : ℕ) :
    rFullCS s ≤ rFull s ∧ rNsSharp s ≤ r2ns s ∧ rNsSharp s ≤ r1ns s ∧
    rFullCS s ≤ 12 ∧ rNsSharp s ≤ 12 := by
  have hs : (0 : ℚ) < (s : ℚ) + 2 := by positivity
  have h1 : rFullCS s ≤ rFull s := by
    unfold rFullCS rFull muRatio
    rw [← sub_nonneg]
    have hid :
        6 * (2 * (s : ℚ) + 1) / ((s : ℚ) + 2) -
        12 * (((2 * (s : ℚ) + 1) / (2 * ((s : ℚ) + 2))) ^ 2 +
          1 / 3 * (1 - (2 * (s : ℚ) + 1) / (2 * ((s : ℚ) + 2))) ^ 2) =
        18 * (s : ℚ) / ((s : ℚ) + 2) ^ 2 := by field_simp; ring
    rw [hid]; positivity
  have h2 : rNsSharp s ≤ r2ns s := by
    unfold rNsSharp r2ns
    rw [← sub_nonneg]
    have hid :
        12 * ((2 * (s : ℚ) + 1) / (2 * ((s : ℚ) + 2)) - 1 / ((s : ℚ) + 2) + 1 / ((s : ℚ) + 2) ^ 2) -
        12 * ((s : ℚ) / ((s : ℚ) + 2)) ^ 2 =
        18 * (s : ℚ) / ((s : ℚ) + 2) ^ 2 := by field_simp; ring
    rw [hid]; positivity
  have h3 : rNsSharp s ≤ r1ns s := by
    unfold rNsSharp r1ns
    rw [← sub_nonneg]
    have hid :
        12 * (s : ℚ) / ((s : ℚ) + 2) - 12 * ((s : ℚ) / ((s : ℚ) + 2)) ^ 2 =
        24 * (s : ℚ) / ((s : ℚ) + 2) ^ 2 := by field_simp; ring
    rw [hid]; positivity
  exact ⟨h1, h2, h3, h1.trans (rFull_le_twelve s), h3.trans (r1ns_le_twelve s)⟩

/-- Sharp 4-state non-self factor `F_ns^CS(t, r, k3)` using `rFullCS` and `rNsSharp`. -/
def fNsSharp (t r k3 : ℕ) : ℚ :=
  if r = 0 then 1
  else if k3 = 0 then
    if r = 1 then rNsSharp t
    else (∏ j ∈ Finset.range (r - 1), rFullCS (t + j)) * rNsSharp (t + r - 1)
  else ∏ j ∈ Finset.range r, rFullCS (t + j)

/-- Exact rational sharp 4-state peeling polynomial `P_4state^sharp(t, q; α = 8)`. -/
def p4StateSharp (t q : ℕ) : ℚ :=
  ∑ k1 ∈ Finset.range (q + 1),
    ∑ k2 ∈ Finset.range (q - k1 + 1),
      ∑ k3 ∈ Finset.range (q - k1 - k2 + 1),
        let r := q - k1 - k2 - k3
        let mult : ℚ := (q.factorial : ℚ) /
          ((k1.factorial : ℚ) * (k2.factorial : ℚ) * (k3.factorial : ℚ) * (r.factorial : ℚ))
        let cRat : ℚ := (cExact t q (k1 + k2) / cS3 (t + r + k3)) ^ 2
        let hnf : ℚ :=
          if 1 ≤ k3 then (((t + r + k3 - 1 : ℕ) : ℚ) / ((t + r + k3 + 1 : ℕ) : ℚ)) ^ 2 else 1
        mult * cRat * (48 : ℚ) ^ k1 * (64 : ℚ) ^ k2 * (9 / 4 : ℚ) ^ k3 * hnf * fNsSharp t r k3

lemma fNsSharp_le_fNs (t r k3 : ℕ) : fNsSharp t r k3 ≤ fNs t r k3 := by
  unfold fNsSharp fNs
  have hprod : ∀ m, ∏ j ∈ Finset.range m, rFullCS (t + j) ≤ ∏ j ∈ Finset.range m, rFull (t + j) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      exact mul_le_mul ih (sharp_peeling_factors_le_legacy _).1 (rFullCS_nonneg _)
        (Finset.prod_nonneg fun j _ => rFull_nonneg _)
  split_ifs with h0 hk3 h1
  · exact le_rfl
  · exact (sharp_peeling_factors_le_legacy t).2.1
  · exact mul_le_mul (hprod (r - 1)) (sharp_peeling_factors_le_legacy _).2.2.1
      (rNsSharp_nonneg _) (Finset.prod_nonneg fun j _ => rFull_nonneg _)
  · exact hprod r

/-- **Sharp `P_4state^sharp` Dominates Legacy `P_4state` and `(85/4)^q` Universally**:
For ALL `t ≥ 1` and ALL `q ≤ 4`, `p4StateSharp t q ≤ p4State t q ≤ (85/4)^q`. -/
theorem p4StateSharp_le_asymp {t q : ℕ} (ht : 1 ≤ t) (hq : q ≤ 4) :
    p4StateSharp t q ≤ p4State t q ∧ p4StateSharp t q ≤ (85 / 4 : ℚ) ^ q := by
  have hle : p4StateSharp t q ≤ p4State t q := by
    unfold p4StateSharp p4State
    refine Finset.sum_le_sum fun k1 _ => Finset.sum_le_sum fun k2 _ => Finset.sum_le_sum fun k3 _ => ?_
    refine mul_le_mul_of_nonneg_left (fNsSharp_le_fNs t _ k3) ?_
    have hhnf : (0 : ℚ) ≤ if 1 ≤ k3 then
        (((t + (q - k1 - k2 - k3) + k3 - 1 : ℕ) : ℚ) /
          ((t + (q - k1 - k2 - k3) + k3 + 1 : ℕ) : ℚ)) ^ 2 else 1 := by
      split_ifs <;> positivity
    positivity
  exact ⟨hle, hle.trans (p4State_le_asymp ht hq)⟩

/-- **Exact Closed-Form Rational Values of `p4StateSharp`** at `t = 1, 2, 3` (`q = 0..4`):
Note the `46%..66%` reduction at `t = 1` vs legacy `p4State`
(`85/36 ≈ 2.361` vs `157/36 ≈ 4.361`, `4475/192 ≈ 23.307` vs `56.557`, `317.44` vs `830.18`,
`4326.98` vs `12629.9`). -/
theorem p4StateSharp_closed_forms :
    p4StateSharp 1 0 = 1 ∧
    p4StateSharp 1 1 = 85 / 36 ∧
    p4StateSharp 1 2 = 4475 / 192 ∧
    p4StateSharp 1 3 = 2285543 / 7200 ∧
    p4StateSharp 1 4 = 112155227 / 25920 ∧
    p4StateSharp 2 0 = 1 ∧
    p4StateSharp 2 1 = 85 / 16 ∧
    p4StateSharp 2 2 = 21169 / 400 ∧
    p4StateSharp 2 3 = 2448499 / 3600 ∧
    p4StateSharp 2 4 = 26796878893 / 2822400 ∧
    p4StateSharp 3 1 = 153 / 20 ∧
    p4StateSharp 3 2 = 76837 / 900 ∧
    p4StateSharp 3 3 = 800090209 / 705600 ∧
    p4StateSharp 3 4 = 11677751383 / 716800 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [p4StateSharp, fNsSharp, rFullCS, rNsSharp, muRatio, cExact, cS3,
              Finset.sum_range_succ, Finset.prod_range_succ, Nat.factorial, Nat.choose]

/-- Exact symbolic numerator `N_q^CS(t)` of `p4StateSharp(t, q; α = 8)` over common denominator
`p4StateDen q t = ∏_{c=2}^{q+1} (t + c)^2` for `q ∈ {0..4}`. -/
noncomputable def p4StateSharpNum : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, t => (85 / 4) * t ^ 2
  | 2, t => (1657 / 4) + (1835 / 4) * t + (14565 / 16) * t ^ 2 +
      (8971 / 8) * t ^ 3 + (7225 / 16) * t ^ 4
  | 3, t => (323545 / 4) + 214354 * t + (2385851 / 8) * t ^ 2 + (2254873 / 8) * t ^ 3 +
      (12114253 / 64) * t ^ 4 + (2193915 / 32) * t ^ 5 + (614125 / 64) * t ^ 6
  | 4, t => (88922349 / 4) + (627267243 / 8) * t + (8816763949 / 64) * t ^ 2 +
      (9343165135 / 64) * t ^ 3 + (26913377353 / 256) * t ^ 4 + (3323348705 / 64) * t ^ 5 +
      (2085883565 / 128) * t ^ 6 + (90581523 / 32) * t ^ 7 + (52200625 / 256) * t ^ 8
  | _, _ => 0

/-- Exact rational sharp 4-state peeling function `P_4state^sharp(t, q; α = 8)` on `ℝ`. -/
noncomputable def p4StateSharpReal (q : ℕ) (t : ℝ) : ℝ :=
  p4StateSharpNum q t / p4StateDen q t

lemma p4StateSharpReal_pos (q : ℕ) (hq : q ≤ 4) {t : ℝ} (ht : 1 ≤ t) :
    0 < p4StateSharpReal q t := by
  unfold p4StateSharpReal
  refine div_pos ?_ (p4StateDen_pos q (by linarith))
  interval_cases q <;> (simp only [p4StateSharpNum]; positivity)

/-- **Exact Agreement Between `p4StateSharpReal` and Combinatorial `p4StateSharp`** at `t = 1, 2, 3`. -/
theorem p4StateSharpReal_eq_comb_t123 :
    (∀ q ≤ 4, p4StateSharpReal q 1 = (p4StateSharp 1 q : ℝ)) ∧
    (∀ q ≤ 4, p4StateSharpReal q 2 = (p4StateSharp 2 q : ℝ)) ∧
    (∀ q ≤ 4, p4StateSharpReal q 3 = (p4StateSharp 3 q : ℝ)) := by
  rcases p4StateSharp_closed_forms with
    ⟨h10, h11, h12, h13, h14, h20, h21, h22, h23, h24, h31, h32, h33, h34⟩
  have h30 : p4StateSharp 3 0 = 1 := by
    norm_num [p4StateSharp, fNsSharp, cExact, cS3, Finset.sum_range_succ]
  refine ⟨fun q hq => ?_, fun q hq => ?_, fun q hq => ?_⟩
  · interval_cases q <;> simp only [p4StateSharpReal, p4StateSharpNum, p4StateDen,
      h10, h11, h12, h13, h14] <;> norm_num
  · interval_cases q <;> simp only [p4StateSharpReal, p4StateSharpNum, p4StateDen,
      h20, h21, h22, h23, h24] <;> norm_num
  · interval_cases q <;> simp only [p4StateSharpReal, p4StateSharpNum, p4StateDen,
      h30, h31, h32, h33, h34] <;> norm_num

/-- **Universal Monotonicity of `p4StateSharpReal` for ALL real `t ≥ 2`
(`p4StateSharp_mono_all_t`)**: upgrades the finite `t ∈ [3, 50]` check in `certify_frontier.py`
to an exact symbolic proof for EVERY real `t ≥ 2` and all `q ∈ {0..4}`. -/
theorem p4StateSharp_mono_all_t (q : ℕ) (hq : q ≤ 4) {t : ℝ} (ht : 2 ≤ t) :
    p4StateSharpReal q t ≤ p4StateSharpReal q (t + 1) := by
  unfold p4StateSharpReal
  rw [div_le_div_iff₀ (p4StateDen_pos q (by linarith)) (p4StateDen_pos q (by linarith)), ← sub_nonneg]
  obtain ⟨v, hv, rfl⟩ : ∃ v : ℝ, 0 ≤ v ∧ t = v + 2 := ⟨t - 2, sub_nonneg.mpr ht, by ring⟩
  interval_cases q
  · simp only [p4StateSharpNum, p4StateDen]; norm_num
  · have hid : p4StateSharpNum 1 (v + 2 + 1) * p4StateDen 1 (v + 2) -
        p4StateSharpNum 1 (v + 2) * p4StateDen 1 (v + 2 + 1) =
        935 + 595 * v + 85 * v ^ 2 := by simp only [p4StateSharpNum, p4StateDen]; ring
    rw [hid]; positivity
  · have hid : p4StateSharpNum 2 (v + 2 + 1) * p4StateDen 2 (v + 2) -
        p4StateSharpNum 2 (v + 2) * p4StateDen 2 (v + 2 + 1) =
        11682700 + 18870530 * v + (49822827 / 4) * v ^ 2 + (17223287 / 4) * v ^ 3 +
        (1645791 / 2) * v ^ 4 + (330035 / 4) * v ^ 5 + (13577 / 4) * v ^ 6 := by
      simp only [p4StateSharpNum, p4StateDen]; ring
    rw [hid]; positivity
  · have hid : p4StateSharpNum 3 (v + 2 + 1) * p4StateDen 3 (v + 2) -
        p4StateSharpNum 3 (v + 2) * p4StateDen 3 (v + 2 + 1) =
        288165964500 + 680611711050 * v + (2869228758645 / 4) * v ^ 2 +
        444029884515 * v ^ 3 + (2859779765073 / 16) * v ^ 4 +
        (782081101407 / 16) * v ^ 5 + (147161897379 / 16) * v ^ 6 +
        (9407934405 / 8) * v ^ 7 + (1564766931 / 16) * v ^ 8 +
        (76447311 / 16) * v ^ 9 + (1666605 / 16) * v ^ 10 := by
      simp only [p4StateSharpNum, p4StateDen]; ring
    rw [hid]; positivity
  · have hid : p4StateSharpNum 4 (v + 2 + 1) * p4StateDen 4 (v + 2) -
        p4StateSharpNum 4 (v + 2) * p4StateDen 4 (v + 2 + 1) =
        13536418920488100 + 40094046929172390 * v + (219528184673100761 / 4) * v ^ 2 +
        (183979289966872209 / 4) * v ^ 3 + (210839022094848453 / 8) * v ^ 4 +
        (87348231789881289 / 8) * v ^ 5 + (215799590847431177 / 64) * v ^ 6 +
        (50457004826951655 / 64) * v ^ 7 + (4487380851854481 / 32) * v ^ 8 +
        (1208412751820857 / 64) * v ^ 9 + (60621309190929 / 32) * v ^ 10 +
        (8790052101289 / 64) * v ^ 11 + (217667860133 / 32) * v ^ 12 +
        (13184468575 / 64) * v ^ 13 + (184241329 / 64) * v ^ 14 := by
      simp only [p4StateSharpNum, p4StateDen]; ring
    rw [hid]; positivity

/-- **Universal Asymptotic Upper Bound `p4StateSharpReal q t ≤ (85/4)^q` for ALL real `t ≥ 2`**. -/
theorem p4StateSharp_le_lim_all_t (q : ℕ) (hq : q ≤ 4) {t : ℝ} (ht : 2 ≤ t) :
    p4StateSharpReal q t ≤ (85 / 4 : ℝ) ^ q := by
  unfold p4StateSharpReal
  rw [div_le_iff₀ (p4StateDen_pos q (by linarith)), ← sub_nonneg]
  obtain ⟨v, hv, rfl⟩ : ∃ v : ℝ, 0 ≤ v ∧ t = v + 2 := ⟨t - 2, sub_nonneg.mpr ht, by ring⟩
  interval_cases q
  · simp only [p4StateSharpNum, p4StateDen]; norm_num
  · have hid : (85 / 4 : ℝ) ^ 1 * p4StateDen 1 (v + 2) - p4StateSharpNum 1 (v + 2) =
        255 + 85 * v := by simp only [p4StateSharpNum, p4StateDen]; ring
    rw [hid]; positivity
  · have hid : (85 / 4 : ℝ) ^ 2 * p4StateDen 2 (v + 2) - p4StateSharpNum 2 (v + 2) =
        159456 + 130556 * v + 36163 * v ^ 2 + (13577 / 4) * v ^ 3 := by
      simp only [p4StateSharpNum, p4StateDen]; ring
    rw [hid]; positivity
  · have hid : (85 / 4 : ℝ) ^ 3 * p4StateDen 3 (v + 2) - p4StateSharpNum 3 (v + 2) =
        128384129 + (304491619 / 2) * v + (1164329829 / 16) * v ^ 2 +
        (280505323 / 16) * v ^ 3 + (34057143 / 16) * v ^ 4 + (1666605 / 16) * v ^ 5 := by
      simp only [p4StateSharpNum, p4StateDen]; ring
    rw [hid]; positivity
  · have hid : (85 / 4 : ℝ) ^ 4 * p4StateDen 4 (v + 2) - p4StateSharpNum 4 (v + 2) =
        137178752933 + 204052064962 * v + (1043596674767 / 8) * v ^ 2 +
        (743807481031 / 16) * v ^ 3 + (319264069469 / 32) * v ^ 4 +
        (82532214041 / 64) * v ^ 5 + (1486847409 / 16) * v ^ 6 + (184241329 / 64) * v ^ 7 := by
      simp only [p4StateSharpNum, p4StateDen]; ring
    rw [hid]; positivity

/-- **Universal Step-Ratio Bound `P^sharp(t+1, q) / P^sharp(t, q) ≤ P^sharp(3, q) / P^sharp(2, q)`
for ALL real `t ≥ 2` and all `q ∈ {0..4}`**. -/
theorem p4StateSharp_step_ratio_all_t (q : ℕ) (hq : q ≤ 4) {t : ℝ} (ht : 2 ≤ t) :
    p4StateSharpReal q (t + 1) / p4StateSharpReal q t ≤
      p4StateSharpReal q 3 / p4StateSharpReal q 2 := by
  have hp_t : 0 < p4StateSharpReal q t := p4StateSharpReal_pos q hq (by linarith)
  have hp_2 : 0 < p4StateSharpReal q 2 := p4StateSharpReal_pos q hq (by norm_num)
  rw [div_le_div_iff₀ hp_t hp_2]
  unfold p4StateSharpReal
  have hd_t : 0 < p4StateDen q t := p4StateDen_pos q (by linarith)
  have hd_t1 : 0 < p4StateDen q (t + 1) := p4StateDen_pos q (by linarith)
  have hd_2 : 0 < p4StateDen q 2 := p4StateDen_pos q (by norm_num)
  have hd_3 : 0 < p4StateDen q 3 := p4StateDen_pos q (by norm_num)
  rw [div_mul_div_comm, div_mul_div_comm,
      div_le_div_iff₀ (mul_pos hd_t1 hd_2) (mul_pos hd_3 hd_t), ← sub_nonneg]
  obtain ⟨v, hv, rfl⟩ : ∃ v : ℝ, 0 ≤ v ∧ t = v + 2 := ⟨t - 2, sub_nonneg.mpr ht, by ring⟩
  interval_cases q
  · simp only [p4StateSharpNum, p4StateDen]; norm_num
  · have hid :
        p4StateSharpNum 1 3 * p4StateSharpNum 1 (v + 2) * (p4StateDen 1 (v + 2 + 1) * p4StateDen 1 2) -
        p4StateSharpNum 1 (v + 2 + 1) * p4StateSharpNum 1 2 * (p4StateDen 1 3 * p4StateDen 1 (v + 2)) =
        1517250 * v + (4761275 / 4) * v ^ 2 + (556325 / 2) * v ^ 3 + (79475 / 4) * v ^ 4 := by
      simp only [p4StateSharpNum, p4StateDen]; ring
    rw [hid]; positivity
  · have hid :
        p4StateSharpNum 2 3 * p4StateSharpNum 2 (v + 2) * (p4StateDen 2 (v + 2 + 1) * p4StateDen 2 2) -
        p4StateSharpNum 2 (v + 2 + 1) * p4StateSharpNum 2 2 * (p4StateDen 2 3 * p4StateDen 2 (v + 2)) =
        140232189540000 * v + 248509942853500 * v ^ 2 + 183321032471600 * v ^ 3 +
        (292453889082875 / 4) * v ^ 4 + 17042577468875 * v ^ 5 +
        (4645480691425 / 2) * v ^ 6 + 171364764275 * v ^ 7 + (21101876875 / 4) * v ^ 8 := by
      simp only [p4StateSharpNum, p4StateDen]; ring
    rw [hid]; positivity
  · have hid :
        p4StateSharpNum 3 3 * p4StateSharpNum 3 (v + 2) * (p4StateDen 3 (v + 2 + 1) * p4StateDen 3 2) -
        p4StateSharpNum 3 (v + 2 + 1) * p4StateSharpNum 3 2 * (p4StateDen 3 3 * p4StateDen 3 (v + 2)) =
        63823241464625197800000 * v + 161168200899381824175000 * v ^ 2 +
        182459046245848659166500 * v ^ 3 + (488902995283069198231425 / 4) * v ^ 4 +
        (215308430854096859841825 / 4) * v ^ 5 + (261810867822980446246725 / 16) * v ^ 6 +
        (28030969505072800852875 / 8) * v ^ 7 + (8456117416397585473275 / 16) * v ^ 8 +
        (110058001418743945425 / 2) * v ^ 9 + (60263519474150872875 / 16) * v ^ 10 +
        (1219872445692879375 / 8) * v ^ 11 + (44242480737140625 / 16) * v ^ 12 := by
      simp only [p4StateSharpNum, p4StateDen]; ring
    rw [hid]; positivity
  · have hid :
        p4StateSharpNum 4 3 * p4StateSharpNum 4 (v + 2) * (p4StateDen 4 (v + 2 + 1) * p4StateDen 4 2) -
        p4StateSharpNum 4 (v + 2 + 1) * p4StateSharpNum 4 2 * (p4StateDen 4 3 * p4StateDen 4 (v + 2)) =
        120895567154416653034445611560000 * v + 375000989064416938505567019136500 * v ^ 2 +
        539166471482348767654832644671150 * v ^ 3 + (1905624201208695806697077206913625 / 4) * v ^ 4 +
        (578365003498447325929471300850175 / 2) * v ^ 5 +
        (1021487997560122494479711246802525 / 8) * v ^ 6 +
        (169411577666794705588036651328025 / 4) * v ^ 7 +
        (687603782647863178058427340604625 / 64) * v ^ 8 +
        (33617844331681142103494371712775 / 16) * v ^ 9 +
        (5067767246858488262471429004075 / 16) * v ^ 10 +
        (583994456796621487399886758725 / 16) * v ^ 11 +
        (101032509656583254170864133775 / 32) * v ^ 12 +
        (3174775225504039864911605625 / 16) * v ^ 13 +
        (136835541306338547572050725 / 16) * v ^ 14 +
        (3616165214514956532203775 / 16) * v ^ 15 +
        (176652381977826031265625 / 64) * v ^ 16 := by
      simp only [p4StateSharpNum, p4StateDen]; ring
    rw [hid]; positivity

end SharpCauchySchwarzPeeling

/-! ## 3. Literal Real Bessel Enclosures at `β = 209/200 = 1.045` -/

noncomputable section LiteralBessel1045

private lemma besselSum_cast_eq_1045 (d M : ℕ) (q : ℚ) :
    besselSum d M (q : ℝ) = (besselSumQ d M q : ℝ) := by
  unfold besselSum besselSumQ besselTerm
  push_cast
  rfl

private lemma besselQ_bounds_1045 :
    (12922142 / 10000000 : ℚ) < besselSumQ 0 5 (209 / 200) ∧
    besselSumQ 0 5 (209 / 200) + 2 * (((209 / 200 : ℚ) / 2) ^ 10 / (((5 : ℕ).factorial : ℚ) * ((5 : ℕ).factorial : ℚ))) < 12922145 / 10000000 ∧
    (5971429 / 10000000 : ℚ) < besselSumQ 1 5 (209 / 200) ∧
    besselSumQ 1 5 (209 / 200) + 2 * (((209 / 200 : ℚ) / 2) ^ 11 / (((5 : ℕ).factorial : ℚ) * ((6 : ℕ).factorial : ℚ))) < 5971431 / 10000000 ∧
    (1493569 / 10000000 : ℚ) < besselSumQ 2 5 (209 / 200) ∧
    besselSumQ 2 5 (209 / 200) + 2 * (((209 / 200 : ℚ) / 2) ^ 12 / (((5 : ℕ).factorial : ℚ) * ((7 : ℕ).factorial : ℚ))) < 1493570 / 10000000 ∧
    (254419 / 10000000 : ℚ) < besselSumQ 3 5 (209 / 200) ∧
    besselSumQ 3 5 (209 / 200) + 2 * (((209 / 200 : ℚ) / 2) ^ 13 / (((5 : ℕ).factorial : ℚ) * ((8 : ℕ).factorial : ℚ))) < 254420 / 10000000 ∧
    (32789 / 10000000 : ℚ) < besselSumQ 4 5 (209 / 200) ∧
    besselSumQ 4 5 (209 / 200) + 2 * (((209 / 200 : ℚ) / 2) ^ 14 / (((5 : ℕ).factorial : ℚ) * ((9 : ℕ).factorial : ℚ))) < 32790 / 10000000 ∧
    (3395 / 10000000 : ℚ) < besselSumQ 5 5 (209 / 200) ∧
    besselSumQ 5 5 (209 / 200) + 2 * (((209 / 200 : ℚ) / 2) ^ 15 / (((5 : ℕ).factorial : ℚ) * ((10 : ℕ).factorial : ℚ))) < 3396 / 10000000 := by
  norm_num [besselSumQ, Finset.sum_range_succ, Nat.factorial]

/-- **Literal `SU(2)` and `U(1)` Character-Ratio Enclosures at `β = 209/200 = 1.045`
(`literal_su2_u1_bessel_enclosures_1045`)**:
Directly encloses `YMMassGap.su2WilsonRatio (209 / 200)` (`m = 1..4`) and
`su2BesselI 1 (209 / 200) / su2BesselI 0 (209 / 200)` with verified 6-digit rational precision. -/
theorem literal_su2_u1_bessel_enclosures_1045 :
    (250119 / 1000000 : ℝ) < su2WilsonRatio (209 / 200) 1 ∧
    su2WilsonRatio (209 / 200) 1 < 250120 / 1000000 ∧
    (42606 / 1000000 : ℝ) < su2WilsonRatio (209 / 200) 2 ∧
    su2WilsonRatio (209 / 200) 2 < 42607 / 1000000 ∧
    (5490 / 1000000 : ℝ) < su2WilsonRatio (209 / 200) 3 ∧
    su2WilsonRatio (209 / 200) 3 < 5492 / 1000000 ∧
    (568 / 1000000 : ℝ) < su2WilsonRatio (209 / 200) 4 ∧
    su2WilsonRatio (209 / 200) 4 < 569 / 1000000 ∧
    (4621 / 10000 : ℝ) < su2BesselI 1 (209 / 200) / su2BesselI 0 (209 / 200) ∧
    su2BesselI 1 (209 / 200) / su2BesselI 0 (209 / 200) < 4622 / 10000 := by
  have hβpos : (0 : ℝ) < (209 / 200 : ℝ) := by norm_num
  have hβne : (209 / 200 : ℝ) ≠ 0 := hβpos.ne'
  have hcast : ((209 / 200 : ℚ) : ℝ) = (209 / 200 : ℝ) := by norm_num
  have hbd : ∀ d : ℕ,
      (besselSumQ d 5 (209 / 200) : ℝ) ≤ su2BesselI d (209 / 200) ∧
      su2BesselI d (209 / 200) ≤ (besselSumQ d 5 (209 / 200) : ℝ) +
        2 * (((209 / 200 : ℝ) / 2) ^ (10 + d) / (((5 : ℕ).factorial : ℝ) * ((5 + d).factorial : ℝ))) := by
    intro d
    have hrat : ((209 / 200 : ℝ) ^ 2) / (4 * ((5 + 1 : ℕ) : ℝ) * ((5 + d + 1 : ℕ) : ℝ)) ≤ 1 / 2 := by
      have hd1 : (6 : ℝ) ≤ ((5 + d + 1 : ℕ) : ℝ) := by exact_mod_cast (show 6 ≤ 5 + d + 1 by omega)
      have hden : (144 : ℝ) ≤ 4 * ((5 + 1 : ℕ) : ℝ) * ((5 + d + 1 : ℕ) : ℝ) := by
        have h6 : ((5 + 1 : ℕ) : ℝ) = 6 := by norm_num
        rw [h6]; linarith
      calc (209 / 200 : ℝ) ^ 2 / (4 * ((5 + 1 : ℕ) : ℝ) * ((5 + d + 1 : ℕ) : ℝ))
          ≤ (209 / 200 : ℝ) ^ 2 / 144 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden
        _ ≤ 1 / 2 := by norm_num
    have hlo := su2BesselI_ge_besselSum d 5 hβpos.le
    have hhi := su2BesselI_le_besselSum_add_two_term d 5 hβpos.le hrat
    have hsum_eq : besselSum d 5 (209 / 200 : ℝ) = (besselSumQ d 5 (209 / 200) : ℝ) := by
      rw [← hcast, besselSum_cast_eq_1045]
    rw [hsum_eq] at hlo hhi
    refine ⟨hlo, hhi.trans_eq ?_⟩
    unfold besselTerm; norm_num
  obtain ⟨h0lo, h0hi⟩ := hbd 0
  obtain ⟨h1lo, h1hi⟩ := hbd 1
  obtain ⟨h2lo, h2hi⟩ := hbd 2
  obtain ⟨h3lo, h3hi⟩ := hbd 3
  obtain ⟨h4lo, h4hi⟩ := hbd 4
  obtain ⟨h5lo, h5hi⟩ := hbd 5
  have hI0p : 0 < su2BesselI 0 (209 / 200) := su2BesselI_pos 0 hβpos
  have hI1p : 0 < su2BesselI 1 (209 / 200) := su2BesselI_pos 1 hβpos
  have cR : ∀ {a b : ℚ}, a < b → (a : ℝ) < (b : ℝ) := fun h => by exact_mod_cast h
  rcases besselQ_bounds_1045 with ⟨q0l, q0h, q1l, q1h, q2l, q2h, q3l, q3h, q4l, q4h, q5l, q5h⟩
  have b0lo : (12922142 / 10000000 : ℝ) < su2BesselI 0 (209 / 200) :=
    lt_of_lt_of_le (by simpa using cR q0l) h0lo
  have b0hi : su2BesselI 0 (209 / 200) < (12922145 / 10000000 : ℝ) :=
    lt_of_le_of_lt h0hi (by have hR := cR q0h; push_cast at hR; exact hR)
  have b1lo : (5971429 / 10000000 : ℝ) < su2BesselI 1 (209 / 200) :=
    lt_of_lt_of_le (by simpa using cR q1l) h1lo
  have b1hi : su2BesselI 1 (209 / 200) < (5971431 / 10000000 : ℝ) :=
    lt_of_le_of_lt h1hi (by have hR := cR q1h; push_cast at hR; exact hR)
  have b2lo : (1493569 / 10000000 : ℝ) < su2BesselI 2 (209 / 200) :=
    lt_of_lt_of_le (by simpa using cR q2l) h2lo
  have b2hi : su2BesselI 2 (209 / 200) < (1493570 / 10000000 : ℝ) :=
    lt_of_le_of_lt h2hi (by have hR := cR q2h; push_cast at hR; exact hR)
  have b3lo : (254419 / 10000000 : ℝ) < su2BesselI 3 (209 / 200) :=
    lt_of_lt_of_le (by simpa using cR q3l) h3lo
  have b3hi : su2BesselI 3 (209 / 200) < (254420 / 10000000 : ℝ) :=
    lt_of_le_of_lt h3hi (by have hR := cR q3h; push_cast at hR; exact hR)
  have b4lo : (32789 / 10000000 : ℝ) < su2BesselI 4 (209 / 200) :=
    lt_of_lt_of_le (by simpa using cR q4l) h4lo
  have b4hi : su2BesselI 4 (209 / 200) < (32790 / 10000000 : ℝ) :=
    lt_of_le_of_lt h4hi (by have hR := cR q4h; push_cast at hR; exact hR)
  have b5lo : (3395 / 10000000 : ℝ) < su2BesselI 5 (209 / 200) :=
    lt_of_lt_of_le (by simpa using cR q5l) h5lo
  have b5hi : su2BesselI 5 (209 / 200) < (3396 / 10000000 : ℝ) :=
    lt_of_le_of_lt h5hi (by have hR := cR q5h; push_cast at hR; exact hR)
  rw [su2WilsonRatio_eq_besselI_div hβne 1, su2WilsonRatio_eq_besselI_div hβne 2,
    su2WilsonRatio_eq_besselI_div hβne 3, su2WilsonRatio_eq_besselI_div hβne 4]
  simp only [Nat.reduceAdd]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ hI1p]; linarith
  · rw [div_lt_iff₀ hI1p]; linarith
  · rw [lt_div_iff₀ hI1p]; linarith
  · rw [div_lt_iff₀ hI1p]; linarith
  · rw [lt_div_iff₀ hI1p]; linarith
  · rw [div_lt_iff₀ hI1p]; linarith
  · rw [lt_div_iff₀ hI1p]; linarith
  · rw [div_lt_iff₀ hI1p]; linarith
  · rw [lt_div_iff₀ hI0p]; linarith
  · rw [div_lt_iff₀ hI0p]; linarith

end LiteralBessel1045

/-! ## 4. Unconditional `DMAX = 3` Contraction and Section 4 Controls at `β = 209/200` -/

noncomputable section ControlsAndBare1045

/-- Certified `L = 4` credits at `β = 209/200 = 1.045`:
`c4 = 11316/10000`, `c3 = 10714/10000`, `c2 = 3852/10000` (with `certAKP = 1/5000`). -/
def certC4_1045 : ℝ := 11316 / 10000
def certC3_1045 : ℝ := 10714 / 10000
def certC2_1045 : ℝ := 3852 / 10000

private lemma evalPoly2R_nonneg_1045 (ts : List (ℕ × ℕ × ℕ)) {w1 w2 : ℝ}
    (h1 : 0 ≤ w1) (h2 : 0 ≤ w2) : 0 ≤ evalPoly2R ts w1 w2 := by
  induction ts with
  | nil => simp [evalPoly2R]
  | cons hd tl ih =>
    rcases hd with ⟨p1, p2, c⟩
    simp only [evalPoly2R]
    exact add_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg c) (pow_nonneg h1 p1))
      (pow_nonneg h2 p2)) ih

private lemma evalPoly2R_mono_1045 (ts : List (ℕ × ℕ × ℕ)) {w1 w1' w2 w2' : ℝ}
    (h1 : 0 ≤ w1) (h1' : w1 ≤ w1') (h2 : 0 ≤ w2) (h2' : w2 ≤ w2') :
    evalPoly2R ts w1 w2 ≤ evalPoly2R ts w1' w2' := by
  induction ts with
  | nil => simp [evalPoly2R]
  | cons hd tl ih =>
    rcases hd with ⟨p1, p2, c⟩
    simp only [evalPoly2R]
    have hp1 : w1 ^ p1 ≤ w1' ^ p1 := pow_le_pow_left₀ h1 h1' p1
    have hp2 : w2 ^ p2 ≤ w2' ^ p2 := pow_le_pow_left₀ h2 h2' p2
    have hterm : (c : ℝ) * w1 ^ p1 * w2 ^ p2 ≤ (c : ℝ) * w1' ^ p1 * w2' ^ p2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hp1 (Nat.cast_nonneg c)) hp2 (pow_nonneg h2 p2)
        (mul_nonneg (Nat.cast_nonneg c) (pow_nonneg (h1.trans h1') p1))
    linarith

private lemma rpow_cube_root_bounds_1045 :
    (12599 / 10000 : ℝ) < (2 : ℝ) ^ ((1 : ℝ) / 3) ∧
    (2 : ℝ) ^ ((1 : ℝ) / 3) < 126 / 100 ∧
    (15874 / 10000 : ℝ) < (2 : ℝ) ^ ((2 : ℝ) / 3) ∧
    (2 : ℝ) ^ ((2 : ℝ) / 3) < 15875 / 10000 ∧
    (20800 / 10000 : ℝ) < (3 : ℝ) ^ ((2 : ℝ) / 3) ∧
    (3 : ℝ) ^ ((2 : ℝ) / 3) < 20801 / 10000 := by
  have hcube : ∀ (x y : ℝ), 0 ≤ x → 0 ≤ y → x ^ 3 < y ^ 3 → x < y := fun x y hx hy hlt => by
    by_contra hge
    push Not at hge
    exact not_lt.mpr (pow_le_pow_left₀ hy hge 3) hlt
  have hr21 : ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hr22 : ((2 : ℝ) ^ ((2 : ℝ) / 3)) ^ 3 = 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hr32 : ((3 : ℝ) ^ ((2 : ℝ) / 3)) ^ 3 = 9 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hcube _ _ (by norm_num) (by positivity) (by rw [hr21]; norm_num)
  · exact hcube _ _ (by positivity) (by norm_num) (by rw [hr21]; norm_num)
  · exact hcube _ _ (by norm_num) (by positivity) (by rw [hr22]; norm_num)
  · exact hcube _ _ (by positivity) (by norm_num) (by rw [hr22]; norm_num)
  · exact hcube _ _ (by norm_num) (by positivity) (by rw [hr32]; norm_num)
  · exact hcube _ _ (by positivity) (by norm_num) (by rw [hr32]; norm_num)

/-- **Unconditional Exact `DMAX = 3` Racah–Wigner `6j²` `SU(2)` Bare Contraction at
`β = 209/200 = 1.045` (`su2_exact_6j_bare_contraction_1045`)**:
Directly from literal `YMMassGap.su2WilsonRatio (209 / 200)`, proves that
`xStar = (20/1000, 68/10000, 80/10000)` is an invariant Knaster–Tarski box for
`su2BareStep` at `(certC4_1045, certC3_1045)` and all three bare observables satisfy
`k4_d1 < 34/100`, `k4_d3 < 76/100`, and `k3_d3 < 83/100`. -/
theorem su2_exact_6j_bare_contraction_1045 :
    let u12 := su2WilsonRatio (209 / 200) 1
    let u1 := su2WilsonRatio (209 / 200) 2
    let xStar : ℝ × ℝ × ℝ := (20 / 1000, 68 / 10000, 80 / 10000)
    (∀ n : ℕ,
      let xn := (su2BareStep u12 u1 certC4_1045 certC3_1045)^[n] (0, 0, 0)
      0 ≤ xn.1 ∧ xn.1 ≤ xStar.1 ∧
      0 ≤ xn.2.1 ∧ xn.2.1 ≤ xStar.2.1 ∧
      0 ≤ xn.2.2 ∧ xn.2.2 ≤ xStar.2.2) ∧
    (let obs := su2BareObs u12 u1 certC4_1045 certC3_1045 xStar;
      obs.1 < 34 / 100 ∧ obs.2.1 < 76 / 100 ∧ obs.2.2 < 83 / 100) := by
  intro u12 u1 xStar
  rcases literal_su2_u1_bessel_enclosures_1045 with
    ⟨hu12_lo, hu12_hi, hu1_lo, hu1_hi, _, _, _, _, _, _⟩
  rcases rpow_cube_root_bounds_1045 with ⟨_, h21_hi, _, h22_hi, _, h32_hi⟩
  have hu12_nn : 0 ≤ u12 := by dsimp only [u12]; linarith
  have hu1_nn : 0 ≤ u1 := by dsimp only [u1]; linarith
  set w1 := certC4_1045 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12
  set w2 := certC4_1045 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1
  set v1 := certC3_1045 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12
  set v2 := certC3_1045 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1
  set w1h : ℝ := (11316 / 10000) * (15875 / 10000) * (250120 / 1000000)
  set w2h : ℝ := (11316 / 10000) * (20801 / 10000) * (42607 / 1000000)
  set v1h : ℝ := (10714 / 10000) * (15875 / 10000) * (250120 / 1000000)
  set v2h : ℝ := (10714 / 10000) * (20801 / 10000) * (42607 / 1000000)
  have hw1_nn : 0 ≤ w1 := by dsimp only [w1, certC4_1045]; positivity
  have hw2_nn : 0 ≤ w2 := by dsimp only [w2, certC4_1045]; positivity
  have hv1_nn : 0 ≤ v1 := by dsimp only [v1, certC3_1045]; positivity
  have hv2_nn : 0 ≤ v2 := by dsimp only [v2, certC3_1045]; positivity
  have hw1_le : w1 ≤ w1h := by
    dsimp only [w1, w1h, certC4_1045]
    have h1 : (2 : ℝ) ^ ((2 : ℝ) / 3) * u12 ≤ (15875 / 10000) * (250120 / 1000000) :=
      mul_le_mul h22_hi.le hu12_hi.le hu12_nn (by norm_num)
    nlinarith
  have hw2_le : w2 ≤ w2h := by
    dsimp only [w2, w2h, certC4_1045]
    have h1 : (3 : ℝ) ^ ((2 : ℝ) / 3) * u1 ≤ (20801 / 10000) * (42607 / 1000000) :=
      mul_le_mul h32_hi.le hu1_hi.le hu1_nn (by norm_num)
    nlinarith
  have hv1_le : v1 ≤ v1h := by
    dsimp only [v1, v1h, certC3_1045]
    have h1 : (2 : ℝ) ^ ((2 : ℝ) / 3) * u12 ≤ (15875 / 10000) * (250120 / 1000000) :=
      mul_le_mul h22_hi.le hu12_hi.le hu12_nn (by norm_num)
    nlinarith
  have hv2_le : v2 ≤ v2h := by
    dsimp only [v2, v2h, certC3_1045]
    have h1 : (3 : ℝ) ^ ((2 : ℝ) / 3) * u1 ≤ (20801 / 10000) * (42607 / 1000000) :=
      mul_le_mul h32_hi.le hu1_hi.le hu1_nn (by norm_num)
    nlinarith
  have hu12_sq : u12 ^ 2 ≤ (250120 / 1000000 : ℝ) ^ 2 := by nlinarith
  have hsp4_ub :
      (250120 / 1000000 : ℝ) ^ 2 *
        (∑ r : Fin 4, (evalPoly2R (sp4Ex36 r) w1h w2h / 36) * (68 / 10000 : ℝ) ^ r.val) ≤
      20 / 1000 := by
    norm_num [w1h, w2h, Fin.sum_univ_succ, sp4Ex36, evalPoly2R]
  have ha34_ub :
      (250120 / 1000000 : ℝ) ^ 2 *
        ((1 / 2 : ℝ) * v1h ^ 2 + (1 + v1h + v1h * v2h + (1 / 3 : ℝ) * v2h ^ 2) * (80 / 10000)) ≤
      68 / 10000 := by
    norm_num [v1h, v2h]
  have ha33_ub :
      (250120 / 1000000 : ℝ) ^ 2 *
        ((1 / 2 : ℝ) * v1h ^ 2 + (1 + v1h + v1h * v2h + (1 / 3 : ℝ) * v2h ^ 2) * (20 / 1000)) ≤
      80 / 10000 := by
    norm_num [v1h, v2h]
  have hstep_box : ∀ x : ℝ × ℝ × ℝ,
      0 ≤ x.1 → x.1 ≤ 20 / 1000 →
      0 ≤ x.2.1 → x.2.1 ≤ 68 / 10000 →
      0 ≤ x.2.2 → x.2.2 ≤ 80 / 10000 →
      let y := su2BareStep u12 u1 certC4_1045 certC3_1045 x
      0 ≤ y.1 ∧ y.1 ≤ 20 / 1000 ∧
      0 ≤ y.2.1 ∧ y.2.1 ≤ 68 / 10000 ∧
      0 ≤ y.2.2 ∧ y.2.2 ≤ 80 / 10000 := by
    intro x hx1 hx1u hx2 hx2u hx3 hx3u
    dsimp only [su2BareStep]
    have hsum_nn : 0 ≤ ∑ r : Fin 4, (evalPoly2R (sp4Ex36 r) w1 w2 / 36) * x.2.1 ^ r.val :=
      Finset.sum_nonneg fun r _ =>
        mul_nonneg (div_nonneg (evalPoly2R_nonneg_1045 _ hw1_nn hw2_nn) (by norm_num))
          (pow_nonneg hx2 r.val)
    have hsum_le :
        (∑ r : Fin 4, (evalPoly2R (sp4Ex36 r) w1 w2 / 36) * x.2.1 ^ r.val) ≤
        (∑ r : Fin 4, (evalPoly2R (sp4Ex36 r) w1h w2h / 36) * (68 / 10000 : ℝ) ^ r.val) := by
      refine Finset.sum_le_sum fun r _ => ?_
      exact mul_le_mul
        (div_le_div_of_nonneg_right (evalPoly2R_mono_1045 _ hw1_nn hw1_le hw2_nn hw2_le) (by norm_num))
        (pow_le_pow_left₀ hx2 hx2u r.val) (pow_nonneg hx2 r.val)
        (div_nonneg (evalPoly2R_nonneg_1045 _ (by dsimp only [w1h]; positivity) (by dsimp only [w2h]; positivity)) (by norm_num))
    have hc0_le : (1 / 2 : ℝ) * v1 ^ 2 ≤ (1 / 2 : ℝ) * v1h ^ 2 := by
      have hv1s : v1 ^ 2 ≤ v1h ^ 2 := pow_le_pow_left₀ hv1_nn hv1_le 2
      exact mul_le_mul_of_nonneg_left hv1s (by norm_num)
    have hc1_le : 1 + v1 + v1 * v2 + (1 / 3 : ℝ) * v2 ^ 2 ≤
        1 + v1h + v1h * v2h + (1 / 3 : ℝ) * v2h ^ 2 := by
      have hvv : v1 * v2 ≤ v1h * v2h :=
        mul_le_mul hv1_le hv2_le hv2_nn (hv1_nn.trans hv1_le)
      have hv2s : v2 ^ 2 ≤ v2h ^ 2 := pow_le_pow_left₀ hv2_nn hv2_le 2
      exact add_le_add (add_le_add (add_le_add le_rfl hv1_le) hvv)
        (mul_le_mul_of_nonneg_left hv2s (by norm_num))
    have hc1_nn : 0 ≤ 1 + v1 + v1 * v2 + (1 / 3 : ℝ) * v2 ^ 2 := by positivity
    refine ⟨mul_nonneg (sq_nonneg u12) hsum_nn, ?_, by positivity, ?_, by positivity, ?_⟩
    · exact (mul_le_mul hu12_sq hsum_le hsum_nn (by norm_num)).trans hsp4_ub
    · have hinner : (1 / 2 : ℝ) * v1 ^ 2 + (1 + v1 + v1 * v2 + (1 / 3 : ℝ) * v2 ^ 2) * x.2.2 ≤
          (1 / 2 : ℝ) * v1h ^ 2 + (1 + v1h + v1h * v2h + (1 / 3 : ℝ) * v2h ^ 2) * (80 / 10000) :=
        add_le_add hc0_le (mul_le_mul hc1_le hx3u hx3 (hc1_nn.trans hc1_le))
      exact (mul_le_mul hu12_sq hinner (by positivity) (by norm_num)).trans ha34_ub
    · have hinner : (1 / 2 : ℝ) * v1 ^ 2 + (1 + v1 + v1 * v2 + (1 / 3 : ℝ) * v2 ^ 2) * x.1 ≤
          (1 / 2 : ℝ) * v1h ^ 2 + (1 + v1h + v1h * v2h + (1 / 3 : ℝ) * v2h ^ 2) * (20 / 1000) :=
        add_le_add hc0_le (mul_le_mul hc1_le hx1u hx1 (hc1_nn.trans hc1_le))
      exact (mul_le_mul hu12_sq hinner (by positivity) (by norm_num)).trans ha33_ub
  constructor
  · intro n
    induction n with
    | zero => dsimp only [xStar]; norm_num
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hstep_box _ ih.1 ih.2.1 ih.2.2.1 ih.2.2.2.1 ih.2.2.2.2.1 ih.2.2.2.2.2
  · dsimp only [su2BareObs, xStar]
    have hb4_le : (2 : ℝ) ^ ((1 : ℝ) / 3) / certC4_1045 ≤ (126 / 100) / (11316 / 10000) := by
      dsimp only [certC4_1045]; exact div_le_div_of_nonneg_right h21_hi.le (by norm_num)
    have hb3_le : (2 : ℝ) ^ ((1 : ℝ) / 3) / certC3_1045 ≤ (126 / 100) / (10714 / 10000) := by
      dsimp only [certC3_1045]; exact div_le_div_of_nonneg_right h21_hi.le (by norm_num)
    have hd1_le :
        (∑ r : Fin 5, (evalPoly2R (d1Ex36 r) w1 w2 / 36) * (68 / 10000 : ℝ) ^ r.val) ≤
        (∑ r : Fin 5, (evalPoly2R (d1Ex36 r) w1h w2h / 36) * (68 / 10000 : ℝ) ^ r.val) :=
      Finset.sum_le_sum fun r _ =>
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (evalPoly2R_mono_1045 _ hw1_nn hw1_le hw2_nn hw2_le) (by norm_num))
          (by positivity)
    have hd3_le :
        (∑ r : Fin 5, (evalPoly2R (d3Ex36 r) w1 w2 / 36) * (68 / 10000 : ℝ) ^ r.val) ≤
        (∑ r : Fin 5, (evalPoly2R (d3Ex36 r) w1h w2h / 36) * (68 / 10000 : ℝ) ^ r.val) :=
      Finset.sum_le_sum fun r _ =>
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (evalPoly2R_mono_1045 _ hw1_nn hw1_le hw2_nn hw2_le) (by norm_num))
          (by positivity)
    have hd1_nn : 0 ≤ ∑ r : Fin 5, (evalPoly2R (d1Ex36 r) w1 w2 / 36) * (68 / 10000 : ℝ) ^ r.val :=
      Finset.sum_nonneg fun r _ =>
        mul_nonneg (div_nonneg (evalPoly2R_nonneg_1045 _ hw1_nn hw2_nn) (by norm_num)) (by positivity)
    have hd3_nn : 0 ≤ ∑ r : Fin 5, (evalPoly2R (d3Ex36 r) w1 w2 / 36) * (68 / 10000 : ℝ) ^ r.val :=
      Finset.sum_nonneg fun r _ =>
        mul_nonneg (div_nonneg (evalPoly2R_nonneg_1045 _ hw1_nn hw2_nn) (by norm_num)) (by positivity)
    have hd1_num : ((126 / 100 : ℝ) / (11316 / 10000)) *
        (∑ r : Fin 5, (evalPoly2R (d1Ex36 r) w1h w2h / 36) * (68 / 10000 : ℝ) ^ r.val) < 34 / 100 := by
      norm_num [w1h, w2h, Fin.sum_univ_succ, d1Ex36, evalPoly2R]
    have hd3_num : ((126 / 100 : ℝ) / (11316 / 10000)) ^ 3 *
        (∑ r : Fin 5, (evalPoly2R (d3Ex36 r) w1h w2h / 36) * (68 / 10000 : ℝ) ^ r.val) < 76 / 100 := by
      norm_num [w1h, w2h, Fin.sum_univ_succ, d3Ex36, evalPoly2R]
    have hk3_num : ((126 / 100 : ℝ) / (10714 / 10000)) ^ 3 *
        ((1 / 2 : ℝ) + 3 * (20 / 1000) * (80 / 10000)) < 83 / 100 := by
      norm_num
    refine ⟨?_, ?_, ?_⟩
    · exact lt_of_le_of_lt (mul_le_mul hb4_le hd1_le hd1_nn (by norm_num)) hd1_num
    · have hb43 : ((2 : ℝ) ^ ((1 : ℝ) / 3) / certC4_1045) ^ 3 ≤ ((126 / 100 : ℝ) / (11316 / 10000)) ^ 3 :=
        pow_le_pow_left₀ (by dsimp only [certC4_1045]; positivity) hb4_le 3
      exact lt_of_le_of_lt (mul_le_mul hb43 hd3_le hd3_nn (by norm_num)) hd3_num
    · have hb33 : ((2 : ℝ) ^ ((1 : ℝ) / 3) / certC3_1045) ^ 3 ≤ ((126 / 100 : ℝ) / (10714 / 10000)) ^ 3 :=
        pow_le_pow_left₀ (by dsimp only [certC3_1045]; positivity) hb3_le 3
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hb33 (by norm_num)) hk3_num

private lemma u1BareStep_mono_1045 {u u' : ℝ} (hu : 0 ≤ u) (huu' : u ≤ u')
    (x y : ℝ × ℝ × ℝ) (hx1 : 0 ≤ x.1) (hx2 : 0 ≤ x.2.1) (hx3 : 0 ≤ x.2.2)
    (h1 : x.1 ≤ y.1) (h2 : x.2.1 ≤ y.2.1) (h3 : x.2.2 ≤ y.2.2) :
    (u1BareStep u x).1 ≤ (u1BareStep u' y).1 ∧
    (u1BareStep u x).2.1 ≤ (u1BareStep u' y).2.1 ∧
    (u1BareStep u x).2.2 ≤ (u1BareStep u' y).2.2 := by
  have hup : ∀ k : ℕ, u ^ k ≤ u' ^ k := fun k => pow_le_pow_left₀ hu huu' k
  have hp30 : u1K3Poly0 u ≤ u1K3Poly0 u' := by unfold u1K3Poly0; linarith [hup 1, hup 2]
  have hp31 : u1K3Poly1 u ≤ u1K3Poly1 u' := by unfold u1K3Poly1; linarith [hup 1, hup 2, hup 3]
  have hp40 : u1K4Poly0 u ≤ u1K4Poly0 u' := by
    unfold u1K4Poly0; linarith [hup 1, hup 2, hup 3, hup 4, hup 5]
  have hp41 : u1K4Poly1 u ≤ u1K4Poly1 u' := by
    unfold u1K4Poly1; linarith [hup 1, hup 2, hup 3, hup 4, hup 5, hup 6]
  have hp42 : u1K4Poly2 u ≤ u1K4Poly2 u' := by
    unfold u1K4Poly2; linarith [hup 1, hup 2, hup 3, hup 4, hup 5, hup 6]
  have hp43 : u1K4Poly3 u ≤ u1K4Poly3 u' := by
    unfold u1K4Poly3; linarith [hup 1, hup 2, hup 3, hup 4, hup 5, hup 6]
  have hp40_nn : 0 ≤ u1K4Poly0 u := by unfold u1K4Poly0; positivity
  have hp41_nn : 0 ≤ u1K4Poly1 u := by unfold u1K4Poly1; positivity
  have hp42_nn : 0 ≤ u1K4Poly2 u := by unfold u1K4Poly2; positivity
  have hp43_nn : 0 ≤ u1K4Poly3 u := by unfold u1K4Poly3; positivity
  have hp30_nn : 0 ≤ u1K3Poly0 u := by unfold u1K3Poly0; positivity
  have hp31_nn : 0 ≤ u1K3Poly1 u := by unfold u1K3Poly1; positivity
  unfold u1BareStep
  refine ⟨?_, ?_, ?_⟩
  · have hsum : u1K4Poly0 u + u1K4Poly1 u * x.2.1 + u1K4Poly2 u * x.2.1 ^ 2 + u1K4Poly3 u * x.2.1 ^ 3 ≤
        u1K4Poly0 u' + u1K4Poly1 u' * y.2.1 + u1K4Poly2 u' * y.2.1 ^ 2 + u1K4Poly3 u' * y.2.1 ^ 3 := by
      have hm1 := mul_le_mul hp41 h2 hx2 (hp41_nn.trans hp41)
      have hm2 := mul_le_mul hp42 (pow_le_pow_left₀ hx2 h2 2) (pow_nonneg hx2 2) (hp42_nn.trans hp42)
      have hm3 := mul_le_mul hp43 (pow_le_pow_left₀ hx2 h2 3) (pow_nonneg hx2 3) (hp43_nn.trans hp43)
      linarith
    exact mul_le_mul (hup 2) hsum (by positivity) (by positivity)
  · have hsum : u1K3Poly0 u + u1K3Poly1 u * x.2.2 ≤ u1K3Poly0 u' + u1K3Poly1 u' * y.2.2 := by
      have hm := mul_le_mul hp31 h3 hx3 (hp31_nn.trans hp31)
      linarith
    exact mul_le_mul (hup 2) hsum (by positivity) (by positivity)
  · have hsum : u1K3Poly0 u + u1K3Poly1 u * x.1 ≤ u1K3Poly0 u' + u1K3Poly1 u' * y.1 := by
      have hm := mul_le_mul hp31 h1 hx1 (hp31_nn.trans hp31)
      linarith
    exact mul_le_mul (hup 2) hsum (by positivity) (by positivity)

/-- **Unconditional 4D Wilson `U(1)` Divergence at `β = 209/200 = 1.045`
(`u1_l4_divergence_at_1045`)**. -/
theorem u1_l4_divergence_at_1045 :
    let u := su2BesselI 1 (209 / 200) / su2BesselI 0 (209 / 200)
    (∀ k : ℕ, 4 * (6 / 5 : ℝ) ^ k ≤ ((u1BareStep u)^[6 + k] (0, 0, 0)).1) ∧
    (∀ M : ℝ, ∃ n : ℕ, M < ((u1BareStep u)^[n] (0, 0, 0)).1) := by
  intro u
  set u102 := su2BesselI 1 (51 / 50) / su2BesselI 0 (51 / 50)
  have hu102_lo : (4534 / 10000 : ℝ) < u102 := literal_su2_u1_bessel_enclosures_102.2.2.2.2.2.2.2.2.1
  have hu102_hi : u102 < (4535 / 10000 : ℝ) := literal_su2_u1_bessel_enclosures_102.2.2.2.2.2.2.2.2.2
  have hu1045_lo : (4621 / 10000 : ℝ) < u := literal_su2_u1_bessel_enclosures_1045.2.2.2.2.2.2.2.2.1
  have hu102_nn : 0 ≤ u102 := by linarith
  have hu_le : u102 ≤ u := by linarith
  have hiter : ∀ n : ℕ,
      0 ≤ ((u1BareStep u102)^[n] (0, 0, 0)).1 ∧
      0 ≤ ((u1BareStep u102)^[n] (0, 0, 0)).2.1 ∧
      0 ≤ ((u1BareStep u102)^[n] (0, 0, 0)).2.2 ∧
      ((u1BareStep u102)^[n] (0, 0, 0)).1 ≤ ((u1BareStep u)^[n] (0, 0, 0)).1 ∧
      ((u1BareStep u102)^[n] (0, 0, 0)).2.1 ≤ ((u1BareStep u)^[n] (0, 0, 0)).2.1 ∧
      ((u1BareStep u102)^[n] (0, 0, 0)).2.2 ≤ ((u1BareStep u)^[n] (0, 0, 0)).2.2 := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rcases ih with ⟨h1, h2, h3, hl1, hl2, hl3⟩
      have hnn := u1BareStep_mono_1045 le_rfl hu102_nn (0, 0, 0) ((u1BareStep u102)^[m] (0, 0, 0))
        le_rfl le_rfl le_rfl h1 h2 h3
      have h0eq : u1BareStep 0 (0, 0, 0) = (0, 0, 0) := by simp [u1BareStep]
      rw [h0eq] at hnn
      have hmon := u1BareStep_mono_1045 hu102_nn hu_le _ _ h1 h2 h3 hl1 hl2 hl3
      simp only [Function.iterate_succ_apply']
      exact ⟨hnn.1, hnn.2.1, hnn.2.2, hmon.1, hmon.2.1, hmon.2.2⟩
  refine ⟨fun k => (u1_l4_divergence_at_102.1 k).trans (hiter (6 + k)).2.2.2.1, fun M => ?_⟩
  rcases u1_l4_divergence_at_102.2 M with ⟨n, hn⟩
  exact ⟨n, lt_of_lt_of_le hn (hiter n).2.2.2.1⟩

/-- **Unconditional Global Failure of Haar-Matched Abelianized `SU(2)` at `β = 209/200 = 1.045`
(`abelianized_su2_global_failure_at_1045`)**. -/
theorem abelianized_su2_global_failure_at_1045 :
    let u12 := su2WilsonRatio (209 / 200) 1
    let u1 := su2WilsonRatio (209 / 200) 2
    ∀ c4 c3 : ℝ, 0 < c4 → 0 < c3 →
      let x2 := (abBareStep u12 u1 c4 c3)^[2] (0, 0, 0)
      let obs := abBareObs u12 u1 c4 c3 x2
      1 < max obs.1 (max obs.2.1 obs.2.2) := by
  intro u12 u1 c4 c3 hc4 hc3 x2 obs
  set u12a := su2WilsonRatio (51 / 50) 1
  set u1a := su2WilsonRatio (51 / 50) 2
  have ha12_lo := literal_su2_u1_bessel_enclosures_102.1
  have ha12_hi := literal_su2_u1_bessel_enclosures_102.2.1
  have ha1_lo := literal_su2_u1_bessel_enclosures_102.2.2.1
  have ha1_hi := literal_su2_u1_bessel_enclosures_102.2.2.2.1
  have hb12_lo := literal_su2_u1_bessel_enclosures_1045.1
  have hb1_lo := literal_su2_u1_bessel_enclosures_1045.2.2.1
  have hu12a_nn : 0 ≤ u12a := by dsimp only [u12a]; linarith
  have hu1a_nn : 0 ≤ u1a := by dsimp only [u1a]; linarith
  have hu12_le : u12a ≤ u12 := by dsimp only [u12a, u12]; linarith
  have hu1_le : u1a ≤ u1 := by dsimp only [u1a, u1]; linarith
  have hstep_mono : ∀ x y : ℝ × ℝ × ℝ,
      0 ≤ x.1 → 0 ≤ x.2.1 → 0 ≤ x.2.2 →
      x.1 ≤ y.1 → x.2.1 ≤ y.2.1 → x.2.2 ≤ y.2.2 →
      (0 ≤ (abBareStep u12a u1a c4 c3 x).1 ∧
       0 ≤ (abBareStep u12a u1a c4 c3 x).2.1 ∧
       0 ≤ (abBareStep u12a u1a c4 c3 x).2.2 ∧
       (abBareStep u12a u1a c4 c3 x).1 ≤ (abBareStep u12 u1 c4 c3 y).1 ∧
       (abBareStep u12a u1a c4 c3 x).2.1 ≤ (abBareStep u12 u1 c4 c3 y).2.1 ∧
       (abBareStep u12a u1a c4 c3 x).2.2 ≤ (abBareStep u12 u1 c4 c3 y).2.2) := by
    intro x y hx1 hx2 hx3 hxy1 hxy2 hxy3
    dsimp only [abBareStep]
    have hw1_nn : 0 ≤ c4 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12a := by positivity
    have hw2_nn : 0 ≤ c4 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1a := by positivity
    have hv1_nn : 0 ≤ c3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12a := by positivity
    have hv2_nn : 0 ≤ c3 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1a := by positivity
    have hw1_le : c4 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12a ≤ c4 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12 :=
      mul_le_mul_of_nonneg_left hu12_le (by positivity)
    have hw2_le : c4 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1a ≤ c4 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1 :=
      mul_le_mul_of_nonneg_left hu1_le (by positivity)
    have hv1_le : c3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12a ≤ c3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12 :=
      mul_le_mul_of_nonneg_left hu12_le (by positivity)
    have hv2_le : c3 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1a ≤ c3 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1 :=
      mul_le_mul_of_nonneg_left hu1_le (by positivity)
    have hu12_sq : u12a ^ 2 ≤ u12 ^ 2 := pow_le_pow_left₀ hu12a_nn hu12_le 2
    have hsp_nn : 0 ≤ ∑ r : Fin 4, evalPoly2R (sp4Ab1 r) (c4 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12a)
        (c4 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1a) * x.2.1 ^ r.val :=
      Finset.sum_nonneg fun r _ =>
        mul_nonneg (evalPoly2R_nonneg_1045 _ hw1_nn hw2_nn) (pow_nonneg hx2 r.val)
    have hsp_le :
        (∑ r : Fin 4, evalPoly2R (sp4Ab1 r) (c4 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12a)
          (c4 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1a) * x.2.1 ^ r.val) ≤
        (∑ r : Fin 4, evalPoly2R (sp4Ab1 r) (c4 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12)
          (c4 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1) * y.2.1 ^ r.val) :=
      Finset.sum_le_sum fun r _ =>
        mul_le_mul (evalPoly2R_mono_1045 _ hw1_nn hw1_le hw2_nn hw2_le)
          (pow_le_pow_left₀ hx2 hxy2 r.val) (pow_nonneg hx2 r.val)
          (evalPoly2R_nonneg_1045 _ (hw1_nn.trans hw1_le) (hw2_nn.trans hw2_le))
    have hv1s : (c3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12a) ^ 2 ≤ (c3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12) ^ 2 :=
      pow_le_pow_left₀ hv1_nn hv1_le 2
    have hv2s : (c3 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1a) ^ 2 ≤ (c3 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1) ^ 2 :=
      pow_le_pow_left₀ hv2_nn hv2_le 2
    have hvv : (c3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12a) * (c3 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1a) ≤
        (c3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12) * (c3 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1) :=
      mul_le_mul hv1_le hv2_le hv2_nn (hv1_nn.trans hv1_le)
    have hc1_le :
        1 + 2 * (c3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12a) +
          2 * (c3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12a) * (c3 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1a) +
          (c3 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1a) ^ 2 ≤
        1 + 2 * (c3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12) +
          2 * (c3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12) * (c3 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1) +
          (c3 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1) ^ 2 := by linarith
    have hc1_nn : 0 ≤ 1 + 2 * (c3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12a) +
        2 * (c3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12a) * (c3 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1a) +
        (c3 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1a) ^ 2 := by positivity
    refine ⟨mul_nonneg (sq_nonneg u12a) hsp_nn, by positivity, by positivity, ?_, ?_, ?_⟩
    · exact mul_le_mul hu12_sq hsp_le hsp_nn (sq_nonneg u12)
    · exact mul_le_mul hu12_sq (add_le_add hv1s (mul_le_mul hc1_le hxy3 hx3 (hc1_nn.trans hc1_le)))
        (by positivity) (sq_nonneg u12)
    · exact mul_le_mul hu12_sq (add_le_add hv1s (mul_le_mul hc1_le hxy1 hx1 (hc1_nn.trans hc1_le)))
        (by positivity) (sq_nonneg u12)
  set x2a := (abBareStep u12a u1a c4 c3)^[2] (0, 0, 0)
  have hs1 := hstep_mono (0, 0, 0) (0, 0, 0) le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl
  have hs2 := hstep_mono _ _ hs1.1 hs1.2.1 hs1.2.2.1 hs1.2.2.2.1 hs1.2.2.2.2.1 hs1.2.2.2.2.2
  have hx2a_eq : x2a = abBareStep u12a u1a c4 c3 (abBareStep u12a u1a c4 c3 (0, 0, 0)) := rfl
  have hx2_eq : x2 = abBareStep u12 u1 c4 c3 (abBareStep u12 u1 c4 c3 (0, 0, 0)) := rfl
  have hx2a_nn1 : 0 ≤ x2a.1 := by rw [hx2a_eq]; exact hs2.1
  have hx2a_nn2 : 0 ≤ x2a.2.1 := by rw [hx2a_eq]; exact hs2.2.1
  have hx2a_nn3 : 0 ≤ x2a.2.2 := by rw [hx2a_eq]; exact hs2.2.2.1
  have hx2_le1 : x2a.1 ≤ x2.1 := by rw [hx2a_eq, hx2_eq]; exact hs2.2.2.2.1
  have hx2_le2 : x2a.2.1 ≤ x2.2.1 := by rw [hx2a_eq, hx2_eq]; exact hs2.2.2.2.2.1
  have hx2_le3 : x2a.2.2 ≤ x2.2.2 := by rw [hx2a_eq, hx2_eq]; exact hs2.2.2.2.2.2
  set obsa := abBareObs u12a u1a c4 c3 x2a
  have hobs_le : obsa.1 ≤ obs.1 ∧ obsa.2.1 ≤ obs.2.1 ∧ obsa.2.2 ≤ obs.2.2 := by
    dsimp only [obsa, obs, abBareObs]
    have hw1_nn : 0 ≤ c4 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12a := by positivity
    have hw2_nn : 0 ≤ c4 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1a := by positivity
    have hw1_le : c4 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12a ≤ c4 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12 :=
      mul_le_mul_of_nonneg_left hu12_le (by positivity)
    have hw2_le : c4 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1a ≤ c4 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1 :=
      mul_le_mul_of_nonneg_left hu1_le (by positivity)
    refine ⟨?_, ?_, ?_⟩
    · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact Finset.sum_le_sum fun r _ =>
        mul_le_mul (evalPoly2R_mono_1045 _ hw1_nn hw1_le hw2_nn hw2_le)
          (pow_le_pow_left₀ hx2a_nn2 hx2_le2 r.val) (pow_nonneg hx2a_nn2 r.val)
          (evalPoly2R_nonneg_1045 _ (hw1_nn.trans hw1_le) (hw2_nn.trans hw2_le))
    · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact Finset.sum_le_sum fun r _ =>
        mul_le_mul (evalPoly2R_mono_1045 _ hw1_nn hw1_le hw2_nn hw2_le)
          (pow_le_pow_left₀ hx2a_nn2 hx2_le2 r.val) (pow_nonneg hx2a_nn2 r.val)
          (evalPoly2R_nonneg_1045 _ (hw1_nn.trans hw1_le) (hw2_nn.trans hw2_le))
    · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hm := mul_le_mul hx2_le1 hx2_le3 hx2a_nn3 (hx2a_nn1.trans hx2_le1)
      linarith
  have hfail102 := abelianized_su2_global_failure_at_102 c4 c3 hc4 hc3
  have hmax_le : max obsa.1 (max obsa.2.1 obsa.2.2) ≤ max obs.1 (max obs.2.1 obs.2.2) :=
    max_le_max hobs_le.1 (max_le_max hobs_le.2.1 hobs_le.2.2)
  exact lt_of_lt_of_le hfail102 hmax_le

end ControlsAndBare1045

/-! ## 5. Explicit Box Threshold and End-to-End 4D Wilson Bridge at `β = 209/200 = 1.045` -/

noncomputable section EndToEndBridge1045

/-- **Explicit Box Threshold at `β = 209/200 = 1.045` (`explicit_box_threshold_1045`)**:
Since `certC4_1045 + 8 * certC3_1045 + 24 * certC2_1045 = 18.9476 ≤ 19.208`, the stride-3
box scale `certBoxScale102 = 600000` forces the finite-size defect below `1 / 1000`. -/
theorem explicit_box_threshold_1045 :
    (108 : ℝ) * (certBoxScale102 : ℝ) ^ 4 * (certC4_1045 + 8 * certC3_1045 + 24 * certC2_1045) *
      Real.exp (-(certAKP * (certBoxScale102 : ℝ))) ≤ 1 / 1000 := by
  have hsum : certC4_1045 + 8 * certC3_1045 + 24 * certC2_1045 ≤ certC4 + 8 * certC3 + 24 * certC2 := by
    unfold certC4_1045 certC3_1045 certC2_1045 certC4 certC3 certC2
    norm_num
  have hstep :
      (108 : ℝ) * (certBoxScale102 : ℝ) ^ 4 * (certC4_1045 + 8 * certC3_1045 + 24 * certC2_1045) *
        Real.exp (-(certAKP * (certBoxScale102 : ℝ))) ≤
      (108 : ℝ) * (certBoxScale102 : ℝ) ^ 4 * (certC4 + 8 * certC3 + 24 * certC2) *
        Real.exp (-(certAKP * (certBoxScale102 : ℝ))) := by
    have hpref : 0 ≤ (108 : ℝ) * (certBoxScale102 : ℝ) ^ 4 := by positivity
    have hexp : 0 ≤ Real.exp (-(certAKP * (certBoxScale102 : ℝ))) := (Real.exp_pos _).le
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hpref) hexp
  exact hstep.trans explicit_box_threshold_102

/-- **Explicit External Numerical Boundary at `β = 209/200 = 1.045`
(`Beta1045ExternalNumericalCert`)**:
Isolates strictly the deterministic heavy certificate verified by `ymcore` (`certify_frontier.py`
in `cert-cpu` mode: 128-bit MPFR interval LP, ARM64 hardware `FPCR` `FE_UPWARD`/`FE_DOWNWARD`
`no-8-ALL` propagation at `M_EXACT = 48`, strict C11 `FE_UPWARD` `bn_id`-simple-cycle DFS through
`m = 12` over 726.7M cycles, and `DMAX = 11`, `DMAX_V = 13` exact GMP `6j²` 37-channel contraction
under `bfs_mode = 2`). -/
structure Beta1045ExternalNumericalCert where
  ρ_max : ℝ
  hρ_le : ρ_max ≤ 1
  rep : Stride3PolymerRep (209 / 200) certC4_1045 certC3_1045 certC2_1045 certAKP ρ_max certBoxScale102

/-- **Literal Pure 4D Wilson `SU(2)` Volume-Uniform Transfer-Operator Mass Gap at
`β = 209/200 = 1.045` (`wilson_1045_transferGap_of_stride3_rep`)**. -/
theorem wilson_1045_transferGap_of_stride3_rep
    {ρ_max : ℝ} (hρ : ρ_max ≤ 1)
    (rep : Stride3PolymerRep (209 / 200) certC4_1045 certC3_1045 certC2_1045 certAKP ρ_max certBoxScale102) :
    rectDefect (3 * certBoxScale102) (209 / 200) ≤ 1 / 1000 ∧
    (∀ (n : ℕ) (hn : 3 * (3 * certBoxScale102) ≤ n) (a_time : ℝ), 0 < a_time →
      have : NeZero n := ⟨by unfold certBoxScale102 at hn; omega⟩
      TransferGap (wilsonPhysTransfer n n n (209 / 200)) (wilsonPhysVac n n n (209 / 200))
        (wilsonTopEig n n n (209 / 200)) a_time
        (Real.log (125 / 98) / (((3 * certBoxScale102 : ℕ) : ℝ) * a_time))) ∧
    (∀ (n : ℕ) (hn : 3 * (3 * certBoxScale102) ≤ n) (a_time : ℝ), 0 < a_time →
      ∀ (e : Fin 3 → Bool), e ≠ (fun _ => false) →
      have : NeZero n := ⟨by unfold certBoxScale102 at hn; omega⟩
      SelectedSectorGap (wilsonPhysTransfer n n n (209 / 200)) (fluxSector n n n e)
        (wilsonTopEig n n n (209 / 200)) a_time
        (Real.log (125 / 98) / (((3 * certBoxScale102 : ℕ) : ℝ) * a_time))) := by
  have hc4 : 0 ≤ certC4_1045 := by unfold certC4_1045; norm_num
  have hc3 : 0 ≤ certC3_1045 := by unfold certC3_1045; norm_num
  have hc2 : 0 ≤ certC2_1045 := by unfold certC2_1045; norm_num
  have ha : 0 < certAKP := cert_params_pos.2.2.2
  have hdef_abs := wilson_rectDefect_of_stride3_rep hc4 hc3 hc2 ha hρ rep
  have hdef : rectDefect (3 * certBoxScale102) (209 / 200) ≤ 1 / 1000 :=
    (le_abs_self _).trans (hdef_abs.trans explicit_box_threshold_1045)
  have ht3 : 3 ≤ 3 * certBoxScale102 := by unfold certBoxScale102; omega
  have hβ : (0 : ℝ) ≤ 209 / 200 := by norm_num
  refine ⟨hdef, ?_, ?_⟩
  · intro n hn a_time ha_t
    exact wilson_transferGap_of_defect ht3 hn hβ ha_t hdef
  · intro n hn a_time ha_t e he
    exact wilson_fluxSectorGap_of_defect ht3 hn hβ ha_t hdef e he

/-- **End-to-End Pure 4D Wilson `SU(2)` vs `U(1)` Non-Abelian Separation Bridge at
`β = 209/200 = 1.045` (`su2_1045_complete_separation_bridge`)**:
Assembles the coupling separation `209/200 > 513/500 > 1011133/1000000`, unconditional 4D
Wilson `U(1)` divergence, unconditional Haar-matched Abelianized `SU(2)` global failure for
all continuous `(c4, c3) > 0`, unconditional `DMAX = 3` exact `6j²` bare contraction, and
volume-uniform `TransferGap` and `SelectedSectorGap` on literal `wilsonPhysTransfer n n n (209/200)`. -/
theorem su2_1045_complete_separation_bridge (ext : Beta1045ExternalNumericalCert) :
    ((209 / 200 : ℝ) > 513 / 500 ∧ (513 / 500 : ℝ) > 1011133 / 1000000) ∧
    (∀ M : ℝ, ∃ n : ℕ,
      M < ((u1BareStep (su2BesselI 1 (209 / 200) / su2BesselI 0 (209 / 200)))^[n] (0, 0, 0)).1) ∧
    (∀ c4 c3 : ℝ, 0 < c4 → 0 < c3 →
      let x2 := (abBareStep (su2WilsonRatio (209 / 200) 1) (su2WilsonRatio (209 / 200) 2) c4 c3)^[2] (0, 0, 0)
      let obs := abBareObs (su2WilsonRatio (209 / 200) 1) (su2WilsonRatio (209 / 200) 2) c4 c3 x2
      1 < max obs.1 (max obs.2.1 obs.2.2)) ∧
    (let obs := su2BareObs (su2WilsonRatio (209 / 200) 1) (su2WilsonRatio (209 / 200) 2)
        certC4_1045 certC3_1045 (20 / 1000, 68 / 10000, 80 / 10000);
      obs.1 < 34 / 100 ∧ obs.2.1 < 76 / 100 ∧ obs.2.2 < 83 / 100) ∧
    rectDefect (3 * certBoxScale102) (209 / 200) ≤ 1 / 1000 ∧
    (∀ (n : ℕ) (hn : 3 * (3 * certBoxScale102) ≤ n) (a_time : ℝ), 0 < a_time →
      have : NeZero n := ⟨by unfold certBoxScale102 at hn; omega⟩
      TransferGap (wilsonPhysTransfer n n n (209 / 200)) (wilsonPhysVac n n n (209 / 200))
        (wilsonTopEig n n n (209 / 200)) a_time
        (Real.log (125 / 98) / (((3 * certBoxScale102 : ℕ) : ℝ) * a_time))) ∧
    (∀ (n : ℕ) (hn : 3 * (3 * certBoxScale102) ≤ n) (a_time : ℝ), 0 < a_time →
      ∀ (e : Fin 3 → Bool), e ≠ (fun _ => false) →
      have : NeZero n := ⟨by unfold certBoxScale102 at hn; omega⟩
      SelectedSectorGap (wilsonPhysTransfer n n n (209 / 200)) (fluxSector n n n e)
        (wilsonTopEig n n n (209 / 200)) a_time
        (Real.log (125 / 98) / (((3 * certBoxScale102 : ℕ) : ℝ) * a_time))) := by
  have hgap := wilson_1045_transferGap_of_stride3_rep ext.hρ_le ext.rep
  exact ⟨⟨by norm_num, by norm_num⟩, u1_l4_divergence_at_1045.2,
    abelianized_su2_global_failure_at_1045, su2_exact_6j_bare_contraction_1045.2,
    hgap.1, hgap.2.1, hgap.2.2⟩

end EndToEndBridge1045

end SU2Separation
