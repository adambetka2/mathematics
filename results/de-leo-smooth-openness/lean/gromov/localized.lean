module

public import gromov.exact_result

@[expose] public section

/-! Uniform local openness for tensors with prescribed support. The map can also vary. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff
open Gromov.Targets Filter Metric Set Topology

namespace Gromov.Nash

variable {n q k j : ℕ} {F G H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
  {f : R n → F} {g : R n → G} {x : R n} {B C t : ℝ}

variable {m i d : ℕ} {S : Machine n q k} {c : Clock m}
  {X u : R n → R q} {g₀ : R n → Mat n} {Z : Setup S m}

variable {Y : R n → R q} {K L : Set (R n)}

lemma jet_sub {v : R n → F} (hf : ContDiffAt ℝ ∞ f x) (hv : ContDiffAt ℝ ∞ v x)
    (k : ℕ) : jet k (f-v) x = jet k f x - jet k v x :=
  funext fun _ => iteratedFDeriv_sub_apply (hf.of_le (by simp)) (hv.of_le (by simp))

lemma jet_add {v : R n → F} (hf : ContDiffAt ℝ ∞ f x) (hv : ContDiffAt ℝ ∞ v x)
    (k : ℕ) : jet k (f+v) x = jet k f x + jet k v x :=
  funext fun _ => iteratedFDeriv_add_apply (hf.of_le (by simp)) (hv.of_le (by simp))

theorem layer_finite (n j : ℕ) (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] : FiniteDimensional ℝ (Layer n F j) := by
  induction j with
  | zero =>
    exact (continuousMultilinearCurryFin0 ℝ (R n) F).symm.toLinearEquiv.finiteDimensional
  | succ j ih =>
    let e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j+1) => R n) F
    exact e.symm.toLinearEquiv.finiteDimensional

instance tower_finite (n k : ℕ) (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] : FiniteDimensional ℝ (Tower n k F) := by
  let h (i : Fin (k+1)) : FiniteDimensional ℝ (Layer n F i.val) := layer_finite _ _ _
  change FiniteDimensional ℝ ((i : Fin (k+1)) → Layer n F i.val)
  infer_instance

lemma compact_region (S : Machine n q k) (hL : IsCompact L) (hY : ∀ x ∈ L, Reg Y x)
    (hf : ∀ x ∈ L, jet k Y x ∈ S.domain) :
    ∃ (P : S.Region) (η : ℝ), 0 < η ∧ ∀ x ∈ L, ∀ z, dist z (jet k Y x) ≤ η → z ∈ P.carrier := by
  let : ProperSpace (Tower n k (R q)) := FiniteDimensional.proper ℝ _
  have hl := hL.image_of_continuousOn (f := jet k Y)
    (fun x hx => (jet_smooth (hY x hx).atPt k).continuousAt.continuousWithinAt)
  obtain ⟨η,hη,hh⟩ := hl.exists_cthickening_subset_open S.isOpen (image_subset_iff.mpr hf)
  exact ⟨⟨_,hl.cthickening,hh⟩,η,hη,fun x hx _ hz =>
    closedBall_subset_cthickening (mem_image_of_mem _ hx) η (mem_closedBall.mpr hz)⟩

lemma initial_bound (hY : Reg Y x) (hX : Reg X x) (he : Reg g₀ x)
    (hy : Control (j+1) Y x B) (hx : Control (j+1) (X-Y) x 1)
    (hg : Control j g₀ x 1) :
    Control j X x (B+1) ∧ Control j (phi X + g₀) x
      (‖gram n q‖ * 2^j * (B+1) * (B+1) + 1) := by
  have hh := hy.add hx hY.atPt (hX.sub hY).atPt
  rw [add_sub_cancel] at hh
  exact ⟨hh.mono (Nat.le_succ _) le_rfl,(bound_pair hX hX hh hh).add hg
    (reg_phi hX).atPt he.atPt⟩

def loss (m : ℕ) := order m + 1

lemma after_loss (m : ℕ) : m ≤ loss m := by unfold loss order; omega

/-- K and L are nested compact chart sets. The reference map Y need only be
regular near L. The actual base X and metric increment e are both variable. -/
theorem localized (S : Machine n q k) (hm : k+1 ≤ m)
    (hK : IsCompact K) (hL : IsCompact L) (hKL : K ⊆ interior L)
    (hY : ∀ x ∈ L, Reg Y x) (hf : ∀ x ∈ L, jet k Y x ∈ S.domain)
    {r : ℝ} (hr : 0 < r) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {X : R n → R q} {e : R n → Mat n},
      (∀ x ∈ L, Reg X x) → (∀ x ∈ L, Control (loss m) (X-Y) x ε) →
      ContDiff ℝ ∞ e → (∀ x i l, e x i l = e x l i) → Off K e → Small (loss m) e ε →
      ∃ u : R n → R q, ContDiff ℝ ∞ u ∧ Off L u ∧ Small m u r ∧
        phi (X+u) = phi X + e := by
  obtain ⟨P,η,hη,hP⟩ := compact_region S hL hY hf
  obtain ⟨d,hd,hL'⟩ := hK.exists_cthickening_subset_open isOpen_interior hKL
  obtain ⟨D,hD⟩ := P.compact.exists_bound_of_continuousOn
    (S.regular.continuousOn.mono P.inside)
  obtain ⟨B,hB,h⟩ := compact_control hL (fun x hx => (hY x hx).atPt) (loss m)
  let δ := min r (min (d/2) (η/2))
  have hp : 0 < δ := by unfold δ; positivity
  have hδr : δ ≤ r := min_le_left _ _
  have hδd : δ ≤ d/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδη : δ ≤ η/2 := (min_le_right _ _).trans (min_le_right _ _)
  let b := max (B+1) (‖gram n q‖ * 2^order m * (B+1) * (B+1) + 1)
  have hb : 1 ≤ b := (show 1 ≤ B+1 by linarith).trans (le_max_left _ _)
  let W : Setup S m := ⟨hm,K,hK,δ,hp,P,max 0 D,le_max_left _ _,
    fun z hz => (hD z hz).trans (le_max_right _ _),b,hb⟩
  have hw : W.outer ⊆ L := (cthickening_mono (show δ*2 ≤ d by linarith) K).trans
    (hL'.trans interior_subset)
  obtain ⟨a,ha,H⟩ := compact_inversion W
  let ε := min 1 (min δ a)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεδ : ε ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have hεa : ε ≤ a := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε,by unfold ε; positivity,?_⟩
  intro X e hX hx he hs ho hm'
  have hg (x : R n) : Reg e x := Reg.of_global he
  have hi : Input W X (phi X + e) := by
    refine ⟨fun x hz => hX x (hw hz),fun x hz => (reg_phi (hX x (hw hz))).add (hg x),
      ?_,fun x hz => by rw [Pi.add_apply,ho x hz,add_zero],?_,?_⟩
    · intro x _
      exact Eventually.of_forall fun y i l => by
        simp only [Pi.add_apply,phi_symm X y i l,hs y i l]
    · intro x hz
      have hy := hw hz
      obtain ⟨h1,h2⟩ := initial_bound (j := order m) (hY x hy) (hX x hy) (hg x)
        (h x hy) ((hx x hy).mono le_rfl hε1) ((hm' x).mono (Nat.le_succ _) hε1)
      exact ⟨h1.mono le_rfl (le_max_left _ _),h2.mono le_rfl (le_max_right _ _)⟩
    · intro x hz v hv hc
      have hy := hw hz
      apply hP x hy
      rw [dist_eq_norm_sub,jet_add (hX x hy).atPt hv,add_sub_right_comm,
        ← jet_sub (hX x hy).atPt (hY x hy).atPt]
      refine (norm_add_le _ _).trans ?_
      have a1 := control_iff.mp ((hx x hy).mono
        (show k ≤ loss m by have := after_loss m; omega) hεδ)
      have a2 := control_iff.mp (hc.mono (show k ≤ m by omega) (le_refl δ))
      exact (add_le_add a1 a2).trans (by linarith)
  have he' : Small k (phi X + e - phi X) a := by
    rw [add_sub_cancel_left]
    exact hm'.mono (by have := after_loss m; omega) hεa
  obtain ⟨u,hu,ho',h₀,h₁⟩ := H hi he'
  exact ⟨u,hu,fun x hx => ho' x (fun ht => hx (hw ht)),h₀.mono le_rfl hδr,h₁⟩

end Gromov.Nash
end
