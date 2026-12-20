module

public import gromov.localized
public import gromov.colors

@[expose] public section

/-! Control in all overlapping windows with one common derivative order. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Patching

variable {n q k : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
  {C : Cover n M} {ρ : Partition n M} {p : M}

open Gromov.Nash

variable {a b : ℕ} {D : Cover n M} {X Y U : M → R q} {g h : Tensors n M}
  {c d : Chart n M} {x : R n} {i j : ℕ}

abbrev Pos := {r : ℝ // 0 < r}
abbrev Gauge := ℕ → Pos

def half (r : Gauge) : Gauge := fun i => ⟨(r i).val / 2,half_pos (r i).property⟩

def meet (r s : Gauge) : Gauge :=
  fun i => ⟨min (r i).val (s i).val,lt_min (r i).property (s i).property⟩

def Box (D : Cover n M) (a : ℕ) (r : Gauge) {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : Chart n M → R n → F) :=
  ∀ i, ∀ p ∈ D.L i, Control a (f (D.chart i)) ((D.chart i).val p) (r i).val

variable {r s : Gauge} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : Chart n M → R n → F}

lemma Box.mono (h : Box D a r f) (hb : b ≤ a) (hs : ∀ i, (r i).val ≤ (s i).val) :
    Box D b s f := fun i p hp => (h i p hp).mono hb (hs i)

lemma Box.left (h : Box D (max a b) (meet r s) f) : Box D a r f :=
  h.mono (le_max_left _ _) (fun _ => min_le_left _ _)
lemma Box.right (h : Box D (max a b) (meet r s) f) : Box D b s f :=
  h.mono (le_max_right _ _) (fun _ => min_le_right _ _)

def tests (D : Cover n M) (a : ℕ) (r : Gauge) : Window n M :=
  ⟨a,D.chart,D.L,D.large,D.inside,D.localFinite,fun i => (r i).val,fun i => (r i).property⟩

lemma from_close (hg : SmoothTensor g) (hh : SmoothTensor h) (he : Close (tests D a r) g h) :
    Box D a r (h-g) := by
  intro i p hp
  have hx := (D.chart i).val.map_source (D.inside i hp)
  rw [control_iff,Pi.sub_apply,jet_sub
    ((hh.1 _).contDiffAt ((D.chart i).val.open_target.mem_nhds hx))
    ((hg.1 _).contDiffAt ((D.chart i).val.open_target.mem_nhds hx)),norm_sub_rev]
  exact (he i p hp).le

lemma reg_map (h : SmoothMap n X) (hx : x ∈ c.val.target) : Reg (localMap X c) x :=
  (c.val.open_target.eventually_mem hx).mono fun y hy => patch_of_map h c ⟨y,hy⟩

lemma reg_tensor (h : SmoothTensor g) (hx : x ∈ c.val.target) : Reg (g c) x :=
  (c.val.open_target.eventually_mem hx).mono fun _ hy =>
    (h.1 c).contDiffAt (c.val.open_target.mem_nhds hy)

lemma soon_pos {P : ℝ → Prop} (h : ∀ᶠ r in 𝓝 (0:ℝ), P r) : ∃ r : Pos, P r.val := by
  obtain ⟨d,hd,h⟩ := Metric.mem_nhds_iff.mp h
  exact ⟨⟨d/2,half_pos hd⟩,h (Metric.mem_ball.mpr (by
    rw [Real.dist_eq,sub_zero,abs_of_pos (half_pos hd)]
    exact half_lt_self hd))⟩

variable [IsManifold 𝓘(ℝ,R n) ∞ M]

lemma reg_change (hx : x ∈ overlap c d) : Reg (changeCoord c d) x :=
  ((overlap_open c d).eventually_mem hx).mono fun _ hy => change_smooth hy

lemma across {K : Set M} (hK : IsCompact K) (hc : K ⊆ c.val.source) (hd : K ⊆ d.val.source)
    (a : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in 𝓝 (0:ℝ), ∀ p ∈ K, ∀ U : M → R q, SmoothMap n U →
      Control a (localMap U d) (d.val p) r →
      Control a (localMap U c) (c.val p) ε := by
  have hi {p} (hp : p ∈ K) : c.val p ∈ overlap c d :=
    ⟨c.val.map_source (hc hp),by rw [mem_preimage,c.val.left_inv (hc hp)]; exact hd hp⟩
  have ht := hK.image_of_continuousOn (c.val.continuousOn.mono hc)
  obtain ⟨B,hB,H⟩ := Nash.compact_control ht (u := changeCoord c d)
    (by rintro _ ⟨p,hp,rfl⟩; exact change_smooth (hi hp)) a
  have he : ContinuousAt (fun r : ℝ => (a.factorial : ℝ) * r * B^a) 0 := by fun_prop
  filter_upwards [he.eventually (gt_mem_nhds (a := ε) (by simpa))] with r hr
  intro p hp U hU h
  have h₀ : Growth 0 a (changeCoord c d) (c.val p) B 1 :=
    Control.growth (k := 0) (j := a)
      (by rw [Nat.zero_add]; exact H _ (mem_image_of_mem _ hp)) le_rfl
  have hd' : changeCoord c d (c.val p) = d.val p := by
    rw [changeCoord,Function.comp_apply,c.val.left_inv (hc hp)]
  have he := h₀.comp le_rfl hB (reg_change (hi hp)) (reg_map hU (switched (hi hp)).1)
    (by rw [hd']; exact h : Control a (localMap U d) (changeCoord c d (c.val p)) r)
  apply Control.congr _ (map_change (hi hp) U).symm
  intro l hl
  have ha := he l (by omega)
  rw [one_pow,mul_one] at ha
  exact ha.trans (le_of_lt hr)

variable [T2Space M]

theorem transfer (D : Cover n M) (w : Window n M) (q : ℕ) :
    ∃ r : Gauge, ∀ i j, ∀ p ∈ D.L i, p ∈ w.K j → ∀ U : M → R q, SmoothMap n U →
      Control w.order (localMap U (D.chart i)) ((D.chart i).val p) (r i).val →
      Control w.order (localMap U (w.chart j)) ((w.chart j).val p) (w.eps j / 2) := by
  suffices hh : ∀ i, ∃ t : Pos, ∀ j, ∀ p ∈ D.L i, p ∈ w.K j → ∀ U : M → R q, SmoothMap n U →
      Control w.order (localMap U (D.chart i)) ((D.chart i).val p) t.val →
      Control w.order (localMap U (w.chart j)) ((w.chart j).val p) (w.eps j / 2) from
    Classical.skolem.mp hh
  intro i
  refine soon_pos (P := fun t => ∀ j, ∀ p ∈ D.L i, p ∈ w.K j → ∀ U : M → R q, SmoothMap n U →
    Control w.order (localMap U (D.chart i)) ((D.chart i).val p) t →
    Control w.order (localMap U (w.chart j)) ((w.chart j).val p) (w.eps j / 2)) ?_
  have h := w.localFinite.finite_nonempty_inter_compact (D.large i)
  have he (j : ℕ) (_ : (w.K j ∩ D.L i).Nonempty) :=
    across (q := q) ((w.compact j).inter (D.large i))
      (inter_subset_left.trans (w.inside j)) (inter_subset_right.trans (D.inside i))
      w.order (half_pos (w.pos j))
  filter_upwards [(eventually_all_finite h).mpr he] with t ht
  exact fun j p hp hj => ht j ⟨p,hj,hp⟩ p ⟨hj,hp⟩

theorem to_window (D : Cover n M) (w : Window n M) (q : ℕ) :
    ∃ r : Gauge, ∀ X Y : M → R q, SmoothMap n X → SmoothMap n Y →
      Box D w.order r (localMap (Y-X)) → Close w (localMap X) (localMap Y) := by
  obtain ⟨r,H⟩ := transfer D w q
  refine ⟨r,fun X Y hX hY h j p hp => ?_⟩
  obtain ⟨i,hi⟩ := D.covers p
  have hi' := interior_subset (D.nested i (interior_subset hi))
  have he := H i j p hi' hp _ (hY.sub hX) (h i p hi')
  have hx := (w.chart j).val.map_source (w.inside j hp)
  rw [norm_sub_rev,← jet_sub (reg_map hY hx).atPt (reg_map hX hx).atPt]
  exact (control_iff.mp he).trans_lt (half_lt_self (w.pos j))

end Gromov.Patching
end
