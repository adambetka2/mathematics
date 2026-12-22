module

public import MassGap.Vacuum.Frame

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open Set Filter Topology YMMassGap.Bending
namespace YMMassGap.Vacuum.Magnetic

section Stars
variable {G : Type} [NormedAddCommGroup G]

def debit (d : Fin 6 → G) := (∑ j, ‖d j‖^2) - ‖d 0‖^2/2

theorem single_star (d : Fin 6 → G) : ‖∑ j, d j‖^2 ≤ 7 * debit d := by
  let a : Fin 7 → ℝ := ![‖d 0‖/2,‖d 0‖/2,‖d 1‖,‖d 2‖,‖d 3‖,‖d 4‖,‖d 5‖]
  have hi := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin 7 => (1:ℝ)) a
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one,Nat.cast_ofNat] at hi
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp [debit,a,Fin.sum_univ_succ] at hi ⊢
  linarith only [hi]

theorem two_stars (d : Fin 4 → Fin 6 → G) {m E : ℝ}
    (rotate : ∀ i, ‖∑ j, d i j‖^2 = m)
    (trace : ∑ i, debit (d i) ≤ E) : 4*m ≤ 7*E := by
  have h := Finset.sum_le_sum (s:=Finset.univ) fun i _ => single_star (d i)
  simp only [rotate, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat, ← Finset.mul_sum] at h
  linarith only [trace,h]
end Stars

variable {L A : Type} [Fintype L] [CommRing A] [Algebra ℝ A]
namespace Core
variable (C : Core (Axis L) A)

structure Direction where
  act : A →ₗ[ℝ] A
  product : ∀ f g, act (f*g) = act f * g + f * act g
  killing : ∀ f, act (lap C.X f) = lap C.X (act f)

namespace Direction
variable {C} (Y : C.Direction)

theorem twice (f g : A) :
    Y.act (grad C.X f g) + Y.act (grad C.X f g) =
      grad C.X (Y.act f) g + grad C.X (Y.act f) g +
      (grad C.X f (Y.act g) + grad C.X f (Y.act g)) := by
  have he := Y.killing (f*g)
  rw [C.lap_product,map_add,map_add,map_add,Y.product,Y.product,Y.killing,Y.killing,
    Y.product] at he
  have add (a b : A) : lap C.X (a+b) = lap C.X a + lap C.X b := by
    simp [lap, map_add,Finset.sum_add_distrib]
  rw [add,C.lap_product,C.lap_product] at he
  linear_combination he

theorem equation (f : A) :
    Y.act (C.H f) = C.H (Y.act f) -
      (grad C.X (Y.act C.ℓ) f + grad C.X (Y.act C.ℓ) f) := by
  unfold H
  rw [map_sub,map_neg,map_add,Y.killing,Y.twice]
  ring

theorem source :
    C.H (Y.act C.ℓ) = -Y.act C.V := by
  have h₀ : Y.act 1 = 0 := by
    have h := Y.product 1 1
    simp at h
    exact h
  have h := congrArg Y.act C.ground
  rw [map_add,Y.killing,map_sub,map_smul,h₀,smul_zero,sub_zero] at h
  have he := Y.twice C.ℓ C.ℓ
  rw [C.grad_comm (Y.act C.ℓ) C.ℓ] at he
  have hk := congrArg (fun z : A => (1/2:ℝ) • z) he
  rw [← two_smul ℝ (Y.act _),← two_smul ℝ (_ + _),smul_smul,smul_smul,
    show (1/2:ℝ)*2 = 1 by norm_num,one_smul,one_smul] at hk
  unfold H
  rw [hk] at h
  linear_combination -h

theorem riccati (Z : C.Direction) :
    C.H (Y.act (Z.act C.ℓ)) = -Y.act (Z.act C.V) +
      (grad C.X (Y.act C.ℓ) (Z.act C.ℓ) + grad C.X (Y.act C.ℓ) (Z.act C.ℓ)) := by
  have h := Y.equation (Z.act C.ℓ)
  rw [Z.source,map_neg] at h
  linear_combination -h

end Direction

def rowSq (z : A →ₐ[ℝ] ℝ) (u : A) (k : L) :=
  ∑ i : Fin 3, (z (C.X (k,i) u))^2

structure Peak (K W : L → L → ℝ) (e f : L) where
  Y : C.Direction
  Z : C.Direction
  z : A →ₐ[ℝ] ℝ
  height : z (Y.act (Z.act C.ℓ)) = K e f
  force : -z (Y.act (Z.act C.V)) ≤ W e f
  first : ∀ k, C.rowSq z (Y.act C.ℓ) k ≤ (K e k)^2
  second : ∀ k, C.rowSq z (Z.act C.ℓ) k ≤ (K f k)^2
  G : Type
  [normed : NormedAddCommGroup G]
  d : Fin 4 → Fin 6 → G
  rotate : ∀ i, ‖∑ j, d i j‖^2 = z (Y.act (Z.act C.ℓ))
  trace : ∑ i, debit (d i) ≤ z (C.H (Y.act (Z.act C.ℓ)))

attribute [instance] Peak.normed

variable {C} {K W : L → L → ℝ} {e f : L}

theorem Peak.bound (p : C.Peak K W e f) (nn : ∀ i j, 0 ≤ K i j) :
    4/7*K e f ≤ W e f + 2*∑ k, K e k*K f k := by
  have gt := two_stars p.d p.rotate p.trace
  rw [p.height,p.Y.riccati p.Z,map_add,map_neg,map_add] at gt
  have gc : p.z (grad C.X (p.Y.act C.ℓ) (p.Z.act C.ℓ)) ≤ ∑ k, K e k*K f k := by
    unfold grad
    rw [map_sum,Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun k _ => ?_
    simp only [map_mul]
    refine le_of_sq_le_sq ?_ (mul_nonneg (nn e k) (nn f k))
    rw [mul_pow]
    refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i : Fin 3 => p.z (C.X (k,i) (p.Y.act C.ℓ)))
      (fun i : Fin 3 => p.z (C.X (k,i) (p.Z.act C.ℓ)))).trans ?_
    exact mul_le_mul (p.first k) (p.second k)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
  linarith only [gt,p.force,gc]

structure WilsonRows (W : L → L → ℝ) (b : ℝ) where
  count : L → L → ℕ
  links : ∀ e, ∑ f, count e f ≤ 16
  curvature : ∀ e f, W e f ≤ b/4 * (count e f : ℝ)

theorem WilsonRows.cost {b : ℝ} (law : WilsonRows W b) (hb : 0 ≤ b) (i : L) :
    ∑ j, W i j ≤ 4*b := by
  refine (Finset.sum_le_sum (s:=Finset.univ) fun j _ => law.curvature i j).trans ?_
  rw [← Finset.mul_sum,← Nat.cast_sum]
  have hi : (∑ j, law.count i j : ℕ) ≤ 16 := law.links i
  have h : ((∑ j, law.count i j : ℕ) : ℝ) ≤ 16 := by exact_mod_cast hi
  linarith only [mul_le_mul_of_nonneg_left h hb]

theorem row_alternative {b R : ℝ} (nn : ∀ i j, 0 ≤ K i j)
    (sym : ∀ i j, K i j = K j i)
    (maxrow : ∀ i, ∑ j, K i j ≤ R)
    (atrow : ∑ j, K e j = R) (hb : 0 ≤ b) (law : WilsonRows W b)
    (peaks : ∀ j, C.Peak K W e j) :
    4/7*R ≤ 4*b + 2*R^2 := by
  have h := Finset.sum_le_sum (s:=Finset.univ) fun j _ => (peaks j).bound nn
  rw [← Finset.mul_sum,atrow,Finset.sum_add_distrib,← Finset.mul_sum] at h
  have ht : ∑ j, ∑ k, K e k*K j k ≤ R^2 := by
    rw [Finset.sum_comm,sq,← atrow,Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← Finset.mul_sum,atrow]
    exact mul_le_mul_of_nonneg_left
      ((Finset.sum_congr rfl fun j _ => sym j k).le.trans (maxrow k)) (nn e k)
  linarith only [h,law.cost hb e,ht]
end Core

theorem small_branch {b r : ℝ} {R : ℝ → ℝ} (hb : 0 ≤ b)
    (start : R 0 < r) (continuous : ContinuousOn R (Icc 0 b))
    (barrier : 4*b + 2*r^2 < 4/7*r)
    (alt : ∀ t ∈ Icc 0 b, 4/7*R t ≤ 4*t + 2*(R t)^2) :
    R b < r := by
  by_contra! h
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc hb continuous ⟨start.le,h⟩
  have hc := alt t ht
  rw [he] at hc
  linarith only [hc,ht.2,barrier]

namespace Core
variable (C : Core (Axis L) A)

def localEnergy (f : A) (e : L) :=
  ∑ i : Fin 3, C.X (e,i) f * C.X (e,i) f

def cross (f : A) (e j : L) :=
  ∑ i : Fin 3, ∑ k : Fin 3,
    C.X (e,i) f * (C.X (j,k) (C.score (e,i)) * C.X (j,k) f)

theorem cross_sum (f : A) :
    ∑ i, C.mixed f i = ∑ e, ∑ j, C.avg (C.cross f e j) := by
  unfold mixed cross grad
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [Finset.mul_sum,map_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]

structure Blocks (K : L → L → ℝ) : Prop where
  positive : ∀ u : A, (∀ z : A →ₐ[ℝ] ℝ, 0 ≤ z u) → 0 ≤ C.avg u
  nn : ∀ e f, 0 ≤ K e f
  sym : ∀ e f, K e f = K f e
  op : ∀ (z : A →ₐ[ℝ] ℝ) (e j : L) (v w : Fin 3 → ℝ),
    2*(∑ i, ∑ k, v i * (z (C.X (j,k) (C.score (e,i))) * w k)) ≤
      K e j * ((∑ i, v i ^ 2) + ∑ k, w k ^ 2)

variable {C} {K : L → L → ℝ}

theorem Blocks.pair (B : C.Blocks K) (f : A) (e j : L) :
    2*C.avg (C.cross f e j) ≤ K e j *
      (C.avg (C.localEnergy f e) + C.avg (C.localEnergy f j)) := by
  have h : 0 ≤ C.avg (K e j • (C.localEnergy f e + C.localEnergy f j) -
      (C.cross f e j + C.cross f e j)) := by
    refine B.positive _ fun z => ?_
    have he := B.op z e j (fun i => z (C.X (e,i) f)) (fun k => z (C.X (j,k) f))
    simp only [map_sub,map_smul,smul_eq_mul,map_add,cross,localEnergy,map_sum,map_mul]
    simp only [sq] at he
    linarith only [he]
  rw [map_sub,map_smul,smul_eq_mul,map_add,map_add] at h
  linarith only [h]

theorem Blocks.control (B : C.Blocks K) {R : ℝ} (rows : ∀ i, ∑ j, K i j ≤ R) (f : A) :
    ∑ i, C.mixed f i ≤ R*C.avg (grad C.X f f) := by
  let v := fun i => C.avg (C.localEnergy f i)
  have vn (i : L) : 0 ≤ v i := by
    simp only [v,localEnergy,map_sum]
    exact Finset.sum_nonneg fun _ _ => C.pos _
  have g : C.avg (grad C.X f f) = ∑ i, v i := by
    simp only [grad,Fintype.sum_prod_type,v,localEnergy,map_sum]
  have h : ∑ i, ∑ j, K i j * v i ≤ R * ∑ i, v i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (rows i) (vn i)
  have eq : ∑ i, ∑ j, K i j * v j = ∑ i, ∑ j, K i j * v i := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [B.sym j i]
  have hh : ∑ i, ∑ j, 2*C.avg (C.cross f i j) ≤
      ∑ i, ∑ j, K i j * (v i + v j) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => B.pair f i j
  simp only [mul_add,Finset.sum_add_distrib,← Finset.mul_sum] at hh
  rw [C.cross_sum,g]
  linarith only [h,eq,hh]

structure Path (C₀ : Core (Axis L) A) (b : ℝ) where
  model : ℝ → Core (Axis L) A
  terminal : model b = C₀
  K : ℝ → L → L → ℝ
  W : ℝ → L → L → ℝ
  R : ℝ → ℝ
  continuous : ContinuousOn R (Icc 0 b)
  start : R 0 = 0
  blocks : ∀ t ∈ Icc 0 b, (model t).Blocks (K t)
  maxrow : ∀ t ∈ Icc 0 b, ∀ i, ∑ j, K t i j ≤ R t
  which : ℝ → L
  attained : ∀ t ∈ Icc 0 b, ∑ j, K t (which t) j = R t
  cost : ∀ t ∈ Icc 0 b, WilsonRows (W t) t
  peaks : ∀ t ∈ Icc 0 b, ∀ j, (model t).Peak (K t) (W t) (which t) j

namespace Path
variable {b : ℝ} (P : C.Path b)
include P

theorem small (hb : 0 ≤ b) (h : b < 1/98) : P.R b < 1/7 := by
  refine small_branch hb (by rw [P.start]; norm_num) P.continuous (by linarith only [h]) ?_
  intro t ht
  exact row_alternative (P.blocks t ht).nn (P.blocks t ht).sym (P.maxrow t ht)
    (P.attained t ht) ht.1 (P.cost t ht) (P.peaks t ht)

theorem hessian (hb : 0 ≤ b) (h : b < 1/98) (f : A) :
    ∑ i, C.mixed f i ≤ (1/7)*C.avg (grad C.X f f) := by
  have endpt : b ∈ Icc 0 b := right_mem_Icc.mpr hb
  have B := P.blocks b endpt
  rw [P.terminal] at B
  exact B.control (fun i => (P.maxrow b endpt i).trans (P.small hb h).le) f

theorem neutral (frame : C.Frame) (hb : 0 ≤ b) (h : b < 1/98) (f : A) :
    (3/14)*C.avg (grad C.X f f) ≤ C.avg (C.H f * C.H f) := by
  rw [C.balance frame]
  linarith only [P.hessian hb h f,C.bending_pos f]

end Path
end Core

theorem Probe.two_stars {B : Box} (P : Probe B) {b t : ℝ} (path : B.core.Path b)
    (hb : 0 ≤ b) (h : b < 1/98) (ht : P.law.cut < t) :
    (3/14)*B.κ*P.law.M t ≤ P.bend t + B.κ/2 * P.law.M t + P.vacuum t := by
  rw [← P.split ht,Spectrum.M,P.mean ht,P.moment ht,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (P.law.pos ht).le
  linarith only [mul_le_mul_of_nonneg_left (path.neutral B.frame hb h (P.filtered t))
    (sq_nonneg B.κ)]

end YMMassGap.Vacuum.Magnetic

namespace YMMassGap.Vacuum.Magnetic

theorem Probe.edge {B : Box} (P : Probe B) {b : ℝ} (path : B.core.Path b)
    (hb : 0 ≤ b) (h : b < 1/98) (live : P.law.Excited) :
    (3/14)*B.κ ≤ P.law.edge := by
  apply ge_of_tendsto (Crossing.edge_limit live)
  filter_upwards [eventually_gt_atTop P.law.cut] with t ht
  have he := P.two_stars path hb h ht
  rw [← P.split ht,Spectrum.M,← mul_div_assoc] at he
  exact (le_div_iff₀ (P.law.moment_pos live ht)).mpr
    ((div_le_div_iff_of_pos_right (P.law.pos ht)).mp he)

theorem Match.exit_small {B : ℕ → Box} {S : Spectrum} (D : Match B S)
    (he : S.Excited) (grow : Tendsto (fun n => (B n).κ) atTop atTop)
    {b : ℕ → ℝ} (hb : ∀ n, 0 ≤ b n) (paths : ∀ n, (B n).core.Path (b n)) :
    ∀ᶠ n in atTop, 1/98 ≤ b n := by
  let t := S.cut+1
  have ht : S.cut < t := by unfold t; linarith
  let q := Response.second S t / S.N t
  have hp := Response.mean_convergence D.experiment.refinement ht
  have pos := hp.eventually_const_lt (div_pos (S.moment_pos he ht) (S.pos ht))
  filter_upwards [pos,(D.experiment.price_limit he ht).eventually_lt_const
    (show q < q+1 by linarith),grow.eventually (eventually_gt_atTop (14*(q+1)/3))]
    with n hn hm hk
  by_contra! h
  have hs := (D.probe n).two_stars (paths n) (hb n) h
    ((D.experiment.refinement.cut n).trans_lt ht)
  have hc := (le_div_iff₀ hn).mpr (show
    (3/14)*(B n).κ*(D.experiment.cutoff n).M t ≤ D.experiment.net n t from hs)
  linarith only [hc,hm,hk]

end YMMassGap.Vacuum.Magnetic
