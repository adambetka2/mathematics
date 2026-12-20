module

public import gromov.immersion

@[expose] public section

/-! A chartwise finite-jet theorem including the topology of avoidance
on compact sets, with real maps in the types of the global statement. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff
open Filter Topology Gromov.Jets Gromov.Jets.RealChart Gromov.Universal

namespace Gromov.Targets

variable {n q k : ℕ} {O : Set (R n)} {b : RingX n q} {ι : Type} [Fintype ι]

def addFamily (X : R n → R q) (Y : ι → R n → R q) (u : Params ι) (x : R n) : R q :=
  X x + ∑ i, u i • Y i x

lemma addFamily_onPatch {X : R n → R q} {Y : ι → R n → R q}
    (hX : OnPatch O X) (hY : ∀ i, OnPatch O (Y i)) (u : Params ι) :
    OnPatch O (addFamily X Y u) :=
  fun x => (hX x).add (ContDiffAt.sum fun i _ => (contDiffAt_const (c := u i)).smul (hY i x))

lemma fits_congr {X Y : R n → R q} (he : ∀ x ∈ O, X =ᶠ[𝓝 x] Y) (hf : Fits O X b k) :
    Fits O Y b k := by
  intro x hx
  have hh : jet k X x = jet k Y x := funext fun i =>
    ((he x hx).iteratedFDeriv ℝ i.val).eq_of_nhds
  rw [← hh]
  exact hf x hx

theorem chart_dense (hn : 0 < n) (hq : slots n < q) (hb : Covered (limit n) b)
    (hk : Expr.weight b ≤ k) (hO : IsOpen O) (p : O) :
    ∃ Y : Parameters n q → R n → R q, (∀ i, OnPatch O (Y i)) ∧
      ∀ X : R n → R q, OnPatch O X →
        Dense {u : Params (Parameters n q) | Fits O (addFamily X Y u) b k} := by
  obtain ⟨B,hB⟩ := rich_family hO p q (limit n)
  let Y : Parameters n q → R n → R q := fun i x r => (B i r).val (retract p x)
  have hy : ∀ i, OnPatch O (Y i) :=
    fun i x => contDiffAt_pi.mpr fun r => (show Smooth p _ from (B i r).property) x
  refine ⟨Y,hy,?_⟩
  intro X hX
  apply (avoid hb hB (parameters_pos hn hq) (fields hO p hX)).mono
  intro u hu
  apply (fits_iff hO p (addFamily_onPatch hX hy u) b hk).mpr
  have he : fields hO p (addFamily_onPatch hX hy u) = fields hO p hX + vary B u := by
    funext r
    apply Subtype.ext
    funext x
    change (X x.val + ∑ i, u i • Y i x.val) r =
      X x.val r + (smoothRing p).val (vary B u r) x
    simp [vary,Fintype.linearCombination_apply,Finset.sum_apply,map_sum,Y]
  rw [he]
  exact hu

theorem fits_tolerance {K : Set (R n)} {X : R n → R q} (hK : IsCompact K)
    (hX : OnPatch K X) (hf : Fits K X b k) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ Y : R n → R q, (∀ x ∈ K, ‖jet k X x - jet k Y x‖ < ε) →
      Fits K Y b k := by
  let V := {z : Tower n k (R q) | denom b k z ≠ 0}
  have ho : IsOpen V := isOpen_ne_fun (denom_smooth b k).continuous continuous_const
  have hi : jet k X '' K ⊆ V := by rintro _ ⟨x,hx,rfl⟩; exact hf x hx
  have hc : ContinuousOn (jet k X) K :=
    fun x hx => (jet_smooth (hX ⟨x,hx⟩) k).continuousAt.continuousWithinAt
  obtain ⟨ε,hε,he⟩ := (hK.image_of_continuousOn hc).exists_thickening_subset_open ho hi
  refine ⟨ε,hε,fun Y hY x hx => he (Metric.mem_thickening_iff.mpr ⟨_,⟨x,hx,rfl⟩,?_⟩)⟩
  rw [dist_comm,dist_eq_norm]
  exact hY x hx

/-- Single smooth rule, open jet relation, uniform order, immersion and
dense parameters in every chart. No charts or maps are fixed in advance. -/
theorem patch (hn : 0 < n) (hq : slots n < q) :
    ∃ (k : ℕ) (b : RingX n q) (r : Rule n q k k),
    IsOpen (domain b k) ∧ ContDiffOn ℝ ∞ r (domain b k) ∧
    ∀ O : Set (R n), IsOpen O →
      (∀ X : R n → R q, OnPatch O X → Fits O X b k →
        (∀ x ∈ O, Function.Injective (fderiv ℝ X x)) ∧
        ∀ h : R n → Mat n, OnPatch O h → SymmetricOn O h →
        ∃ Y : R n → R q, OnPatch O Y ∧
          (∀ x ∈ O, ∀ i j, variation X Y x i j = h x i j) ∧
          (∀ x ∈ O, Y x = r (x,jet k X x) (jet k h x))) ∧
      (O.Nonempty → ∃ Y : Parameters n q → R n → R q, (∀ i, OnPatch O (Y i)) ∧
        ∀ X : R n → R q, OnPatch O X →
          Dense {u : Params (Parameters n q) | Fits O (addFamily X Y u) b k}) := by
  obtain ⟨b,_,A,hA,hcov⟩ := Plan.uniform hn hq
  let k := Expr.budget A b
  refine ⟨k,b,recipe A b k,domain_open b k,recipe_smooth A b k,fun O hO => ⟨?_,?_⟩⟩
  · intro X hX hf
    refine ⟨fits_immersion hA hO hX hf,fun h hh hs => ?_⟩
    exact ⟨_,displacement_smooth A b k hX hf hh,recipe_inverse hA hO hX hf hh hs,
      fun _ _ => rfl⟩
  · rintro ⟨x,hx⟩
    exact chart_dense hn hq hcov (le_max_left _ _) hO ⟨x,hx⟩

end Gromov.Targets
end
