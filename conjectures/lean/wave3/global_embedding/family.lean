module
public import wave3.global_embedding.global
@[expose] public section
noncomputable section
namespace Wave3.GlobalEmbedding
open Gromov Gromov.Targets Set Filter Topology
open scoped ContDiff Manifold
variable {n q : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {f g h : Chart n M → R n → F} {T : Test n M} {d : ℕ} {ε : ℝ}

lemma Bound.halves (hf : Bound T d (ε/2) f g) (hg : Bound T d (ε/2) g h) :
    Bound T d ε f h := by
  intro i x hx
  have hh := (norm_sub_le_norm_sub_add_norm_sub _
    (jet d (g (T.c i)) ((T.c i).val x)) _).trans_lt (add_lt_add (hf i x hx) (hg i x hx))
  rwa [add_halves] at hh

/-- Collapse finitely many jet tests to one order, one radius and one chart family. -/
lemma combine {ι : Type} [Fintype ι] (S : ι → Test n M) (k : ι → ℕ)
    (r : ι → ℝ) (hr : ∀ i, 0 < r i) :
    ∃ (T : Test n M) (d : ℕ) (ε : ℝ), 0 < ε ∧
      ∀ g h : Tensors n M, Bound T d ε g h → ∀ i, Bound (S i) (k i) (r i) g h := by
  obtain ⟨ε,hε,he⟩ := radius r hr
  let d := Finset.univ.sup k
  let T : Test n M := {
    I := Σ i, (S i).I
    fin := inferInstance
    c := fun j => (S j.1).c j.2
    K := fun j => (S j.1).K j.2
    compact := fun j => (S j.1).compact j.2
    inside := fun j => (S j.1).inside j.2 }
  refine ⟨T,d,ε,hε,fun g h hc i j x hx => ?_⟩
  have hki : k i ≤ d := Finset.le_sup (f := k) (Finset.mem_univ i)
  apply (pi_norm_lt_iff (hr i)).mpr
  intro l
  let l' : Fin (d+1) := ⟨l.val,by omega⟩
  exact ((pi_norm_lt_iff hε).mp (hc ⟨i,j⟩ x hx) l').trans (he i)

variable {P : Type} [TopologicalSpace P] {Z : P → M → R q}

/-- Continuity of the center maps in C¹ and their metrics in C∞,
tested on finite systems of compact chart pieces. -/
def Family (n : ℕ) {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    (Z : P → M → R q) : Prop :=
  ∀ t : P, ∀ T : Test n M, ∀ ε : ℝ, 0 < ε →
    (∀ᶠ u in 𝓝 t, Bound T 1 ε (localMap (Z t)) (localMap (Z u))) ∧
    ∀ d, ∀ᶠ u in 𝓝 t, Bound T d ε (metric (Z t)) (metric (Z u))

variable [CompactSpace M] [IsManifold 𝓘(ℝ,R n) ∞ M]

/-- A compact family of regular centers has a common finite order and positive
threshold, even when the pointwise correction theorem supplies unrelated tests. -/
theorem uniform [CompactSpace P] (hZ : Family n Z)
    (hi : ∀ t, Immersion n (Z t)) (he : ∀ t, Topology.IsEmbedding (Z t))
    (hc : ∀ t, ∀ a b : ℝ, 0 < a → 0 < b → ∃ B : Budget n M, Controls B (Z t) a b)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hb' : b < 1) :
    ∃ (S : Test n M) (k : ℕ) (r : ℝ), 0 < r ∧ ∀ t, ∀ g : Tensors n M,
      SmoothTensor g → Bound S k r (metric (Z t)) g →
        ∃ (Y : M → R q) (T : Test n M), (∀ x, ∃ i, x ∈ T.K i) ∧ Realizes g Y ∧
          Bound T 1 a (localMap (Z t)) (localMap Y) ∧
          (∀ x, ‖Y x - Z t x‖ ≤ a) ∧ ∀ x y, (1-b) * ‖Z t x - Z t y‖ ≤ ‖Y x - Y y‖ := by
  classical
  choose B hB using fun t => hc t (a/2) (b/2) (half_pos ha) (half_pos hb)
  have local_bound (t : P) : ∀ᶠ u in 𝓝 t,
      Bound (B t).output 1 (B t).cap (localMap (Z t)) (localMap (Z u)) ∧
      Bound (B t).input (B t).order ((B t).tolerance/2) (metric (Z t)) (metric (Z u)) :=
    (hZ t _ _ (B t).safe).1.and ((hZ t _ _ (half_pos (B t).pos)).2 _)
  choose V hv ho hm using fun t => mem_nhds_iff.mp (local_bound t)
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover V ho
    (fun t _ => mem_iUnion.mpr ⟨t,hm t⟩)
  obtain ⟨S,k,r,hr,H⟩ := combine (fun i : ↥s => (B i.val).input)
    (fun i => (B i.val).order) (fun i => (B i.val).tolerance/2)
    (fun i => half_pos (B i.val).pos)
  refine ⟨S,k,r,hr,fun t g hg h => ?_⟩
  obtain ⟨p,hp,ht⟩ := mem_iUnion₂.mp (hs (mem_univ t))
  obtain ⟨h₁,h₂⟩ := hv p ht
  obtain ⟨hd,hx⟩ := (hB p).2.1 (Z t) (hi t).1 h₁
  obtain ⟨Y,hy,hy',hyx,hyl⟩ := corrected (hB p) (he p) (by linarith) hg
    (h₂.halves (H _ _ h ⟨p,hp⟩))
  refine ⟨Y,(B p).output,(B p).covers,hy,?_,fun x => ?_,fun x y => ?_⟩
  · apply Bound.halves (g := localMap (Z p))
    · intro i x hx
      rw [norm_sub_rev]
      exact (h₁ i x hx).trans_le (hB p).1
    exact fun i x hx => (hy' i x hx).trans_le (hB p).1
  · have H := norm_sub_le_norm_sub_add_norm_sub (Y x) (Z p x) (Z t x)
    rw [norm_sub_rev (Z p x)] at H
    linarith [hx x,hyx x]
  · have hu := hd x y
    rw [show (Z t x - Z p x) - (Z t y - Z p y) =
      (Z t x - Z t y) - (Z p x - Z p y) by abel] at hu
    have hu' := norm_le_norm_sub_add (Z t x - Z t y) (Z p x - Z p y)
    have hbnd := mul_le_mul_of_nonneg_left (hu'.trans (add_le_add_left hu _))
      (sub_nonneg.mpr hb'.le)
    nlinarith [hyl x y,mul_nonneg (sq_nonneg b) (norm_nonneg (Z p x - Z p y))]
end Wave3.GlobalEmbedding
