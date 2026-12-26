module

public import Gromov.EqualMetrics.LowSkeleton
public import Gromov.EqualMetrics.CommonCover

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Topology

namespace Gromov.EqualMetrics.Folding

variable {n q k : ℕ}


open Set Gromov.Targets
open scoped Manifold ContDiff

variable {T : Type} [Fintype T]

lemma projected_error {μ : ℝ} (hμ : 0 < μ) (e : Fin q → T) (x : A T) (y : R q)
    (hx : ∀ i, |x (e i) - (μ * shrink T q)⁻¹ * y i| ≤ 3) :
    dist (μ • (project e x).ofLp) y ≤ μ * shrink T q * 3 := by
  have hc := mul_pos hμ (shrink_pos T q)
  rw [dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  have he : μ * (shrink T q * x (e i)) - y i =
      μ * shrink T q * (x (e i) - (μ * shrink T q)⁻¹ * y i) := by
    rw [mul_sub,mul_inv_cancel_left₀ hc.ne',mul_assoc]
  rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,project_coord,Real.norm_eq_abs,he,abs_mul,abs_of_pos hc]
  exact mul_le_mul_of_nonneg_left (hx i) hc.le

lemma combined_error {μ : ℝ} (hμ : 0 < μ) (e : Fin q → T) (x : A T) (y g : R q) (w : A (Fin q))
    (hx : ∀ i, |x (e i) - (μ * shrink T q)⁻¹ * y i| ≤ 3)
    (hw : dist w (project e x) ≤ diameter T + margin T / 2)
    (hg : ‖g - μ • w.ofLp‖ ≤ μ) :
    ‖g - y‖ ≤ μ * (1 + (diameter T + margin T / 2) + shrink T q * 3) := by
  have he : dist (μ • w.ofLp) (μ • (project e x).ofLp) ≤ μ * (diameter T + margin T / 2) := by
    rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos hμ,dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (view_dist hw) hμ.le
  rw [← dist_eq_norm] at hg ⊢
  refine (dist_triangle g (μ • w.ofLp) y).trans ?_
  refine (add_le_add hg ((dist_triangle _ _ _).trans
    (add_le_add he (projected_error hμ e x y hx)))).trans_eq ?_
  ring

theorem sufficient (hk : 0 < k) (hn : n ≤ q) {r : ℕ∞ω} (hr : r ≤ ∞) :
    Approximation n k q r := by
  intro M _ _ _ _ _ _ F hF K hK ε hε
  let T := Fin k × Fin q
  let e (a : Fin k) (i : Fin q) : T := (a,i)
  have hq : q ≤ Fintype.card T := by
    simp only [T,Fintype.card_prod,Fintype.card_fin]
    exact Nat.le_mul_of_pos_left _ hk
  let B := 1 + (diameter T + margin T / 2) + shrink T q * 3
  have hd := diameter_pos T
  have hm := margin_pos T
  have hs := shrink_pos T q
  have hB : 0 < B := by unfold B; positivity
  let μ := ε / 2 / B
  have hμ : 0 < μ := by unfold μ; positivity
  let f (x : M) (i : T) := (μ * shrink T q)⁻¹ * F i.1 x i.2
  have hf : Continuous f := continuous_pi fun i =>
    continuous_const.mul ((continuous_apply i.2).comp (hF i.1))
  obtain ⟨P,p,hP,hC,hp,hpm,he⟩ := skeleton (n := n) hf hK
  choose v ht hv using (fun a => grid_fold hP hq (fun C h => (hC C h).trans hn) (e a))
  obtain ⟨G,hG,hg,hclose⟩ := smooth_tiles (n := n) (mesh_compact hP) ht hp hpm hμ
  refine ⟨G,fun a => (hG a).of_le hr,hg,?_⟩
  intro a x hx
  refine (combined_error hμ (e a) (p x) (F a x) (G a x) (v a (p x))
    (fun i => he x hx (e a i)) (hv a _ (hpm x)) (hclose a x)).trans_lt ?_
  change ε / 2 / B * B < ε
  rw [div_mul_cancel₀ _ hB.ne']
  exact half_lt_self hε

end Gromov.EqualMetrics.Folding
end
