module
public import wave3.periodic_metrics.translate
@[expose] public section
noncomputable section
namespace Wave3.PeriodicMetrics
open Gromov.Targets Gromov.Nash HigherOrderPDE HigherOrderPDE.Engine HigherOrderPDE.HigherIsometric
open Set Filter Topology Metric
open scoped ContDiff
variable {n q m d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {Y : R n → R q}

def Solve (Y : R n → R q) (s : Finset (R n)) : Prop :=
  ∀ m : ℕ, ∀ r : ℝ, 0 < r → ∃ j : ℕ, ∃ ε : ℝ, 0 < ε ∧
    ∀ X : R n → R q, Torus X → Small j (X-Y) ε →
    ∀ e : R n → Target2 n, Torus e → (∀ x, ValidTarget2 (e x)) → Small j e ε →
    ∃ u : R n → R q, Torus u ∧ Small m u r ∧ ∀ x,
      (e x = 0 ∨ ∃ z : Lattice n, ∃ a ∈ s, x+shift z ∈ core a) →
      Psi2 (X+u) x = Psi2 X x + e x

lemma single (a : R n)
    (h : UniformCompactOpen Psi2 ValidTarget2 Y (mid a) (outer a))
    (m : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ j : ℕ, ∃ ε : ℝ, 0 < ε ∧ ∀ X : R n → R q, Torus X → Small j (X-Y) ε →
      ∀ e : R n → Target2 n, Torus e → (∀ x, ValidTarget2 (e x)) → Small j e ε →
      ∃ (u : R n → R q) (b : R n → Target2 n), Torus u ∧ Small m u r ∧ Torus b ∧
        Small m b r ∧ (∀ x, ValidTarget2 (b x)) ∧ Psi2 (X+u) = Psi2 X + b ∧
        (∀ x, e x = 0 → b x = 0) ∧ (∀ x z, x+shift z ∈ core a → b x = e x) := by
  obtain ⟨j,δ,hδ,solve⟩ := h m r hr
  obtain ⟨φ,hφ⟩ := cutoff a
  obtain ⟨ε,hε,sm⟩ := hφ.control (Target2 n) (max j m) (lt_min hδ hr)
  refine ⟨max j m,min ε δ,lt_min hε hδ,fun X hx hs e he hv hsmall => ?_⟩
  have hp : ContDiff ℝ ∞ (piece φ e) := hφ.smooth.smul he.1
  have hb := sm e he.1 fun x _ => (hsmall x).mono le_rfl (min_le_left _ _)
  obtain ⟨u,hu,ho,ht,eq⟩ := solve (fun _ _ => Reg.of_global hx.1)
    (fun x _ => (hs x).mono (le_max_left _ _) (min_le_right _ _)) hp
    (fun x => valid_scale (hv x) (φ x)) (hφ.off_mid e)
    (hb.mono (le_max_left _ _) (min_le_left _ _))
  have hb' := tiled hp (hφ.off_outer e)
  refine ⟨tile u,tile (piece φ e),tiled hu ho,small_tile ho (fun x _ => ht x) hr,hb',
    small_tile (hφ.off_outer e) (fun x _ =>
      (hb x).mono (le_max_right _ _) (min_le_right _ _)) hr,?_,
    tile_solution hx ho (hφ.off_outer e) eq,?_,?_⟩
  · intro x
    obtain ⟨t,et⟩ := local_slice hφ he x
    rw [et]; exact valid_scale (hv x) t
  · intro x h0
    obtain ⟨t,et⟩ := local_slice hφ he x
    rw [et,h0,smul_zero]
  · intro x z hz
    rw [← hb'.2 x z,(hφ.on_core e hz).eq_of_nhds,he.2]

lemma successive (hy : Torus Y)
    (h : ∀ a, UniformCompactOpen Psi2 ValidTarget2 Y (mid a) (outer a))
    (s : Finset (R n)) : Solve Y s := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro m r hr
    refine ⟨0,1,zero_lt_one,fun X _ _ e _ _ _ =>
      ⟨0,⟨contDiff_const,fun _ _ => rfl⟩,?_,?_⟩⟩
    · intro x
      rw [control_iff,jet_zero (EventuallyEq.refl _ _),norm_zero]
      exact hr.le
    · intro x hx
      simp only [Finset.notMem_empty,false_and,exists_false,or_false] at hx
      rw [hx,add_zero,add_zero]
  | @insert a s _ ih =>
    intro m r hr
    obtain ⟨j,δ,hδ,rest⟩ := ih m (r/2) (half_pos hr)
    obtain ⟨l,ε,hε,step⟩ := single a (h a) (max j m) (lt_min (half_pos hδ) (half_pos hr))
    refine ⟨max l j,min ε (δ/2),lt_min hε (half_pos hδ),fun X hx hs e he hv hsmall => ?_⟩
    obtain ⟨u,b,hu,su,hb,sb,vb,eq,ez,ec⟩ := step X hx
      (hs.mono (le_max_left _ _) (min_le_left _ _)) e he hv
      (hsmall.mono (le_max_left _ _) (min_le_left _ _))
    have cx : Small j (X+u-Y) δ := by
      rw [show X+u-Y = (X-Y)+u by abel]
      intro x
      exact (((hs x).mono (le_max_right _ _) (min_le_right _ _)).add
        ((su x).mono (le_max_left _ _) (min_le_left _ _))
        (hx.sub hy).1.contDiffAt hu.1.contDiffAt).mono le_rfl (add_halves δ).le
    have ce : Small j (e-b) δ := fun x =>
      (((hsmall x).mono (le_max_right _ _) (min_le_right _ _)).sub
        ((sb x).mono (le_max_left _ _) (min_le_left _ _))
        he.1.contDiffAt hb.1.contDiffAt).mono le_rfl (add_halves δ).le
    obtain ⟨v,hv',sv,ev⟩ := rest _ (hx.add hu) cx _ (he.sub hb)
      (fun x => valid_diff (hv x) (vb x)) ce
    refine ⟨u+v,hu.add hv',fun x => (((su x).mono (le_max_right _ _) (min_le_right _ _)).add
      (sv x) hu.1.contDiffAt hv'.1.contDiffAt).mono le_rfl (add_halves r).le,fun x hcov => ?_⟩
    have ok : (e-b) x = 0 ∨ ∃ z : Lattice n, ∃ a ∈ s, x+shift z ∈ core a := by
      rcases hcov with h0|⟨z,c,hc,hz⟩
      · left; simp [ez x h0,h0]
      rcases Finset.mem_insert.mp hc with rfl|hs'
      · left; simp [ec x z hz]
      · exact Or.inr ⟨z,c,hs',hz⟩
    rw [← add_assoc,ev x ok,eq,Pi.add_apply,Pi.sub_apply]
    abel
end Wave3.PeriodicMetrics
