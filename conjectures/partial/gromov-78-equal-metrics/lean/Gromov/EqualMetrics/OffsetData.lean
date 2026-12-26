module

public import Gromov.EqualMetrics.GridOffset

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Topology

namespace Gromov.EqualMetrics.Folding

variable {n q k : ℕ}
open Set Gromov.Targets
open scoped Manifold ContDiff
variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (R n) M] [IsManifold 𝓘(ℝ, R n) ∞ M]
variable {T : Type} [Fintype T]


namespace Fine

lemma residual_avoid {E V : Type} [TopologicalSpace E] [TopologicalSpace V] [T2Space V]
    {p : E → V} (hp : Continuous p) (ho : IsOpenMap p) {s : Set V} (hs : IsSigmaCompact s)
    (hd : Dense sᶜ) : ∀ᶠ x in residual E, p x ∉ s := by
  obtain ⟨K,hK,rfl⟩ := hs
  have he : ∀ᶠ x in residual E, ∀ i, p x ∉ K i := by
    refine eventually_countable_forall.mpr fun i => ?_
    have hi : Dense (K i)ᶜ := hd.mono (compl_subset_compl.mpr (subset_iUnion K i))
    exact residual_of_dense_open ((hK i).isClosed.isOpen_compl.preimage hp) (hi.preimage ho)
  filter_upwards [he] with x hx
  simpa only [mem_iUnion,not_exists] using hx

omit [T2Space M] in
lemma good_shifts {P : Type} [TopologicalSpace P] {p : P → Shift T} (hp : Continuous p)
    (ho : IsOpenMap p) {h : M → Shift T} (hh : ContMDiff 𝓘(ℝ,R n) 𝓘(ℝ,Shift T) ∞ h) :
    ∀ᶠ b in residual P, GoodShift n h (p b) := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (R n) M
  have he : ∀ᶠ b in residual P, ∀ (e : Pick T n) (z : Fin (n+1) → ℤ),
      restrictCoords e (p b) ∉ range (shiftTest h e z) := by
    refine eventually_countable_forall.mpr fun e => eventually_countable_forall.mpr fun z => ?_
    have hd : ContMDiff 𝓘(ℝ, R n) 𝓘(ℝ, R (n+1)) ∞ (shiftTest h e z) :=
      contMDiff_pi_module_iff.mpr fun i =>
        contMDiff_const.sub ((contMDiff_pi_module_iff.mp hh) (e i))
    refine residual_avoid ((restrictCoords e).continuous.comp hp)
      (((restrictCoords e).isOpenMap e.injective.surjective_comp_right).comp ho) ?_ (thin_image hd)
    simpa only [image_univ] using isSigmaCompact_univ.image hd.continuous
  filter_upwards [he] with b hb
  intro x e
  by_contra! hbad
  let z (i : Fin (n+1)) := ⌊h x (e i) + p b (e i)⌋
  apply hb e z
  refine ⟨x,?_⟩
  funext i
  have hu := hbad i
  unfold Int.fract at hu
  change (z i : ℝ) + 1/2 - h x (e i) = p b (e i)
  unfold z
  linarith

omit [T2Space M] [TopologicalSpace M] [SecondCountableTopology M]
  [ChartedSpace (R n) M] [IsManifold 𝓘(ℝ, R n) ∞ M] in
lemma depth_good {h : M → Shift T} {b : Shift T} (hb : GoodShift n h b)
    (hn : n ≤ q) (hT : q < Fintype.card T) (x : M) : 0 < depth hT (h x + b) := by
  apply depth_pos
  intro e
  let j : Fin (n+1) ↪ Fin (q+1) := Fin.castLEEmb (by omega)
  obtain ⟨i,hi⟩ := hb x (j.trans e)
  exact ⟨j i,hi⟩

abbrev Space (k q : ℕ) := Option (Fin k × Fin q)
def pick (a : Fin k) (i : Fin q) : Space k q := some (a,i)

lemma room (hk : 0 < k) : q < Fintype.card (Space k q) := by
  simp only [Space,Fintype.card_option,Fintype.card_prod,Fintype.card_fin]
  exact Nat.lt_succ_of_le (Nat.le_mul_of_pos_left _ hk)

structure Data (n k q : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (R n) M]
    (F : Fin k → M → R q) (ε : M → ℝ) where
  h : M → Shift (Space k q)
  H : M → ℝ
  d : M → Shift (Space k q)
  smooth : ContMDiff 𝓘(ℝ,R n) 𝓘(ℝ,Shift (Space k q)) ∞ h
  precision : ∀ x, radius (Space k q) q / H x < ε x
  offset : ∀ b : Shift (Space k q), ‖b‖ < 1 → ∀ x, Offset (H x) (d x) (h x + b)
  represents : ∀ a x, F a x = fun i => factor (Space k q) q * (d x (pick a i) - d x none)

variable {F : Fin k → M → R q} {ε : M → ℝ}

lemma data_exists (hF : ∀ a, Continuous (F a)) (hε : Continuous ε) (hp : ∀ x, 0 < ε x) :
    Nonempty (Data n k q M F ε) := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (R n) M
  let T := Space k q
  let c := factor T q
  let r := radius T q
  have hc : 0 < c := factor_pos _ _
  have hr : 0 < r := radius_pos _ _
  let d (x : M) (j : T) := Option.elim j (0:ℝ) (fun i => F i.1 x i.2 / c)
  have hd : Continuous d := by
    refine continuous_pi fun i => ?_
    cases i with
    | none => exact continuous_const
    | some i => exact ((continuous_apply i.2).comp (hF i.1)).div_const c
  let H (x : M) := 10 + 4 * ‖d x‖ + r / ε x
  have hH : Continuous H :=
    (continuous_const.add (continuous_const.mul hd.norm)).add
      (continuous_const.div hε (fun x => (hp x).ne'))
  have hl (x : M) : 10 ≤ H x := by
    have := hp x
    unfold H
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)
  have hv : Continuous (fun x i => (H x + d x i)^2) := continuous_pi fun i =>
    (hH.add ((continuous_apply i).comp hd)).pow 2
  obtain ⟨h,hh,_⟩ := hv.exists_contMDiff_approx 𝓘(ℝ, R n) ⊤ continuous_const (fun _ => zero_lt_one)
  refine ⟨h,H,d,h.contMDiff,?_,?_,?_⟩
  · intro x
    have hu : r / ε x < H x := by unfold H; linarith [norm_nonneg (d x)]
    have hh' := (div_lt_iff₀ (hp x)).mp hu
    exact (div_lt_iff₀ (lt_of_lt_of_le (by norm_num : (0:ℝ)<10) (hl x))).mpr
      (hh'.trans_eq (mul_comm _ _))
  · intro b hb x
    refine ⟨hl x,?_,?_⟩
    · intro i
      have hi := norm_le_pi_norm (d x) i
      rw [Real.norm_eq_abs] at hi
      have hx := div_pos hr (hp x)
      unfold H
      linarith
    · intro i
      have h₁ := (dist_le_pi_dist (h x) (fun i => (H x + d x i)^2) i).trans_lt (hh x)
      rw [Real.dist_eq] at h₁
      have h₂ := (norm_le_pi_norm b i).trans_lt hb
      rw [Real.norm_eq_abs] at h₂
      rw [Pi.add_apply]
      obtain ⟨_,_⟩ := abs_lt.mp h₁
      obtain ⟨_,_⟩ := abs_lt.mp h₂
      exact abs_le.mpr ⟨by linarith,by linarith⟩
  · intro a x
    funext i
    change F a x i = c * (F a x i / c - 0)
    rw [sub_zero,mul_div_cancel₀ _ hc.ne']

end Fine

end Gromov.EqualMetrics.Folding
end
