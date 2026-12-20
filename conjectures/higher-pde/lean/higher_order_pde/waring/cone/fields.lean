module

public import higher_order_pde.waring.cone.sharp

@[expose] public section

/-! Realization for globally bounded smooth fields already forces the full
slope identity. Every finite slope is obtained while staying inside the strip. -/

set_option autoImplicit false
noncomputable section

namespace HigherOrderPDE.Waring.Cone
open Finset Filter Topology
open scoped ContDiff
open Gromov.Targets
open HigherOrderPDE.Waring.Exact.Lower

variable {n p q : ℕ}

def Fields (p : ℕ) (H : Plane → R q) :=
  (∀ z : Plane, |z.2| < 1 → ContDiffAt ℝ ∞ H z) ∧
  ∀ c : ℝ → ℝ, ContDiff ℝ ∞ c → (∀ t, |c t| < 1) →
    ∀ x, (∑ i, (deriv (fun y => H (y,c y)) x i)^p) = c x

lemma bounded_slope (x a b : ℝ) (ha : |a| < 1) :
    ∃ c : ℝ → ℝ, ContDiff ℝ ∞ c ∧ (∀ t, |c t| < 1) ∧
      c x = a ∧ HasDerivAt c b x := by
  let k := (1 - |a|) / 2
  have hk : 0 < k := by unfold k; linarith
  let u := fun y : ℝ => (y-x)*(b/k)
  let c := fun y => a + k * (u y / (1 + (u y)^2))
  have hd (t : ℝ) : 1 + (u t)^2 ≠ 0 := by positivity
  have hu : ContDiff ℝ ∞ u := by unfold u; fun_prop
  have hh : ContDiff ℝ ∞ c :=
    contDiff_const.add (contDiff_const.mul (hu.div (contDiff_const.add (hu.pow 2)) hd))
  refine ⟨c,hh,fun t => ?_,by simp [c,u],?_⟩
  · have hm : |u t / (1 + (u t)^2)| ≤ 1 := by
      rw [abs_div,abs_of_pos (by positivity : 0 < 1 + (u t)^2),
        div_le_iff₀ (by positivity),one_mul]
      exact abs_le.mpr ⟨by nlinarith [sq_nonneg (u t+1)],by nlinarith [sq_nonneg (u t-1)]⟩
    refine (abs_add_le a _).trans_lt ?_
    rw [abs_mul,abs_of_pos hk]
    apply lt_of_le_of_lt (add_le_add_right (mul_le_mul_of_nonneg_left hm hk.le) _)
    unfold k
    linarith
  · have h : HasDerivAt u (b/k) x := by
      simpa [u] using (((hasDerivAt_id' x).sub_const x).mul_const (b/k))
    have hr := ((h.div ((h.pow 2).const_add 1) (hd x)).const_mul k).const_add a
    simpa [c,u,mul_div_cancel₀ _ hk.ne'] using hr

theorem fields_iff {H : Plane → R q} : Fields p H ↔ Strip p H := by
  constructor
  · rintro ⟨hh,he⟩ x a ha
    refine ⟨hh (x,a) ha,fun b => ?_⟩
    obtain ⟨c,hc,hb,hx,hd⟩ := bounded_slope x a b ha
    have pair : HasDerivAt (fun y => (y,c y)) (1,b) x :=
      (hasDerivAt_id' x).prodMk hd
    have hg := ((hh (x,c x) (hb x)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt x pair
    have h := he c hc hb x
    change powerSum p (deriv (H ∘ (fun y => (y,c y))) x) = c x at h
    rw [hg.deriv,hx] at h
    exact h
  · intro h
    refine ⟨fun z hz => (h _ _ hz).1,fun c hc hb x => ?_⟩
    have hd := (hc.differentiable (by simp) x).hasDerivAt
    have pair : HasDerivAt (fun y => (y,c y)) (1,deriv c x) x :=
      (hasDerivAt_id' x).prodMk hd
    have hg := (((h x (c x) (hb x)).1).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt x pair
    change powerSum p (deriv (H ∘ (fun y => (y,c y))) x) = c x
    rw [hg.deriv]
    exact (h x (c x) (hb x)).2 _

theorem fields_minimum (hp : 2 ≤ p) (ho : Odd p) :
    IsLeast {q : ℕ | ∃ H : Plane → R q, Fields p H} (p+2) := by
  simp_rw [fields_iff]
  exact minimum hp ho

end HigherOrderPDE.Waring.Cone
