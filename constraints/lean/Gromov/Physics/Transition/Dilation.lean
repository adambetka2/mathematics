module

public import Gromov.Physics.Transition.Decoder
public import Gromov.Physics.Obstruction.Green

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Transition
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Einstein.Augmented Gromov.Targets Gromov.Nash
open scoped Matrix Topology

open Shrinking Obstruction

def degree : Entry → ℕ
  | Sum.inl _ => 2
  | Sum.inr _ => 1

private lemma strain_scale (r a : ℝ) (Z K : SMat 3) (i j : Fin 3) :
    stress a (r • Z) (r • K) i j = r * stress a Z K i j := by
  simp only [stress, tr_scale, Pi.smul_apply, smul_eq_mul]
  ring

theorem dilate_adj {K : Tensor} (N : Vec 3 → ℝ) (V : Vec 3 → Vec 3)
    (hn : ContDiff ℝ ∞ N) (hv : ContDiff ℝ ∞ V) {t r : ℝ} {x : Vec 3}
    (hp : r • x ∈ vacPatch3) (ha : K x = second t r x)
    (hd : ∀ a i j, pderiv a (fun y => K y i j) x = r^2*(bg t r x).2 a i j)
    (e : Entry) :
    adjField K (fun y => N (r • y)) (fun y => V (r • y)) x e =
      r^(degree e) * adjField (vacK3 t) N V (r • x) e := by
  let H : SMat 3 := fun i j => pderiv i (pderiv j N) (r • x)
  let Z : SMat 3 := fun i j => pderiv i (fun z => V z j) (r • x)
  let J := (bg t r x).2
  have hn' : ∀ i j, pderiv i (pderiv j (fun z : Vec 3 => N (r • z))) x =
      (r^2 • H) i j := scale_deriv2 hn x r
  have hv' : ∀ i j, pderiv i (fun z : Vec 3 => V (r • z) j) x =
      (r • Z) i j := fun i j => pderiv_dilate ((contDiff_pi.mp hv j).differentiable (by simp) _) _
  have hd' : ∀ a i j, pderiv a (fun y => K y i j) x =
      (r^2 • J) a i j := hd
  have he : ∀ a i j, pderiv a (fun y => vacK3 t y i j) (r • x) =
      J a i j := pderiv_vacK3 t hp
  rcases e with p|p
  · change adjEinsteinH flatMetric K _ _ x p.1 p.2 = r^2 *
      adjEinsteinH flatMetric (vacK3 t) N V (r • x) p.1 p.2
    rw [flat_h (V := fun z => V (r • z)) hn' hv' hd',
      flat_h (H := H) (Z := Z) (fun _ _ => rfl) (fun _ _ => rfl) he, ha, second,
      curvature_scale,drift_scale]
    simp only [rev,tr_scale,Pi.smul_apply,smul_eq_mul]
    ring
  · simp only [adjField,einsteinFlat,degree]
    rw [flat_k _ _ (V := fun z => V (r • z)) hv',
      flat_k N (vacK3 t) (Z := Z) (fun _ _ => rfl), ha, second, strain_scale, pow_one]

def Extended (t r : ℝ) (K : Tensor) : Prop :=
  ContDiff ℝ ∞ K ∧ (∀ x, IsSymm (K x)) ∧ Agrees (L t r) K ∧
  (∀ x ∈ unitBall, K x = second t r x) ∧
  (∀ x ∈ unitBall, ∀ a i j, pderiv a (fun y => K y i j) x = r^2*(bg t r x).2 a i j)

theorem extended (t : ℝ) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1/2) : ∃ K, Extended t r K := by
  have h₁ : (0:ℝ) < 1/2 := by norm_num
  have h₂ : (1:ℝ)/2 < 3/4 := by norm_num
  let G := vacK3Global (1/2) (3/4) h₁ h₂ t
  let K (x : Vec 3) := r • G (r • x)
  obtain ⟨hg,hs,hh,_⟩ := vacK3Global_properties h₁ h₂ (by norm_num) t
  have hb : |r| ≤ 1/2 := by rwa [abs_of_pos hr]
  have he {x : Vec 3} (hx : x ∈ unitBall) : K =ᶠ[𝓝 x] second t r := by
    filter_upwards [unitBall_isOpen.mem_nhds hx] with y hy
    exact congrArg (r • ·) (hh _ (Metric.ball_subset_closedBall (chart_ball hr hr' hy)))
  have hd {x : Vec 3} (hx : x ∈ unitBall) (a i j : Fin 3) :
      pderiv a (fun y => K y i j) x = r^2*(bg t r x).2 a i j := by
    refine (pderiv_congr a ((he hx).mono fun _ hy => congrFun (congrFun hy i) j)).trans ?_
    exact second_pderiv t hb (unitBall_subset_closedBallE_one hx) a i j
  exact ⟨K,(contDiff_const (c := r)).smul (hg.comp (by fun_prop :
      ContDiff ℝ ∞ (fun x : Vec 3 => r • x))),
    fun x i j => congrArg (r * ·) (hs (r • x) i j),
    weak_agrees (bg_continuous t hb)
      (fun x hx i j => congrFun (congrFun (he hx).self_of_nhds i) j) (fun x hx => hd hx),
    fun _ hx => (he hx).self_of_nhds, fun _ hx => hd hx⟩

end Gromov.Physics.Transition
