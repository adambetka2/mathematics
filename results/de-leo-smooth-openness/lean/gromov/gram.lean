module

public import gromov.products

@[expose] public section

/-! The metric as a bilinear expression in two derivatives. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff
open Gromov.Targets Filter Metric Set Topology

namespace Gromov.Nash

variable {n q k j : ℕ} {F G H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
  {f : R n → F} {g : R n → G} {x : R n} {B C t : ℝ}

abbrev Slope (n q : ℕ) := Lin (R n) (R q)

def gramLinear (n q : ℕ) : Slope n q →ₗ[ℝ] Slope n q →ₗ[ℝ] Mat n := by
  refine LinearMap.mk₂ ℝ (fun d e i l => ∑ r, d (basisVector i) r * e (basisVector l) r)
    ?_ ?_ ?_ ?_
  · intro d e h
    ext i l
    simp [add_mul,Finset.sum_add_distrib]
  · intro c d h
    ext i l
    simp [mul_assoc,Finset.mul_sum]
  · intro d e h
    ext i l
    simp [mul_add,Finset.sum_add_distrib]
  · intro c d h
    ext i l
    simp [Finset.mul_sum,mul_left_comm]

def gram (n q : ℕ) : Lin (Slope n q) (Lin (Slope n q) (Mat n)) :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp (gramLinear n q))

def pair (X Y : R n → R q) (x : R n) : Mat n :=
  gram n q (fderiv ℝ X x) (fderiv ℝ Y x)

def phi (X : R n → R q) : R n → Mat n := pair X X

variable {X Y V : R n → R q} {h : R n → Mat n}

lemma pair_eq (X Y : R n → R q) (x : R n) (i l : Fin n) :
    pair X Y x i l = ∑ r, fderiv ℝ X x (basisVector i) r *
      fderiv ℝ Y x (basisVector l) r := rfl

lemma phi_symm (X : R n → R q) (x : R n) (i l : Fin n) :
    phi X x i l = phi X x l i := by
  rw [phi,pair_eq,pair_eq]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma variation_eq (X V : R n → R q) : variation X V = pair X V + pair V X := by
  funext x i l
  simp only [variation,Pi.add_apply,pair_eq,Finset.sum_add_distrib]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

lemma Reg.deriv (hf : Reg f x) : Reg (fderiv ℝ f) x :=
  hf.mono fun _ hy => hy.fderiv_right (by simp)

lemma Reg.add {v : R n → F} (hf : Reg f x) (hv : Reg v x) : Reg (f+v) x :=
  (hf.and hv).mono fun _ hy => hy.1.add hy.2

lemma Reg.sub {v : R n → F} (hf : Reg f x) (hv : Reg v x) : Reg (f-v) x :=
  (hf.and hv).mono fun _ hy => hy.1.sub hy.2

lemma Reg.bilin (hf : Reg f x) (hg : Reg g x) (L : Lin F (Lin G H)) :
    Reg (fun y => L (f y) (g y)) x :=
  (hf.and hg).mono fun z hz => (L.contDiff.contDiffAt.comp (f := f) z hz.1).clm_apply hz.2

lemma reg_pair (hX : Reg X x) (hY : Reg Y x) : Reg (pair X Y) x :=
  hX.deriv.bilin hY.deriv (gram n q)

lemma reg_phi (hX : Reg X x) : Reg (phi X) x := reg_pair hX hX

lemma growth_pair (hX : Reg X x) (hY : Reg Y x)
    (hx : Growth (k+1) j X x B t) (hy : Growth (k+1) j Y x C t) (ht : 1 ≤ t) :
    Growth k j (pair X Y) x (‖gram n q‖ * 2^(k+j) * B * C) t :=
  hx.deriv.bilin hy.deriv ht hX.deriv hY.deriv (gram n q)

lemma bound_pair (hX : Reg X x) (hY : Reg Y x)
    (hx : Control (k+1) X x B) (hy : Control (k+1) Y x C) :
    Control k (pair X Y) x (‖gram n q‖ * 2^k * B * C) := by
  have h : Growth (k+1) 0 X x B 1 := hx.growth (j := 0) le_rfl
  exact (growth_pair hX hY h (hy.growth (j := 0) le_rfl) le_rfl).low

lemma step_eq (hX : Reg X x) (hY : Reg Y x) (hV : Reg V x)
    (he : variation X V =ᶠ[𝓝 x] h - phi X) :
    h - phi (X+Y) =ᶠ[𝓝 x] pair X (V-Y) + pair (V-Y) X - phi Y := by
  rw [variation_eq] at he
  filter_upwards [hX,hY,hV,he] with y hx hy hv hxy
  change pair X V y + pair V X y = h y - pair X X y at hxy
  have ha := hx.differentiableAt (by simp)
  have hb := hy.differentiableAt (by simp)
  have hc := hv.differentiableAt (by simp)
  have addA (a b : Lin (Slope n q) (Mat n)) (z : Slope n q) :
      (a+b) z = a z + b z := rfl
  have subA (a b : Lin (Slope n q) (Mat n)) (z : Slope n q) :
      (a-b) z = a z - b z := rfl
  simp only [Pi.sub_apply,Pi.add_apply,phi,pair,fderiv_add ha hb,fderiv_sub hc hb,
    map_add,map_sub,addA,subA] at hxy ⊢
  rw [← sub_add_cancel (h y) (gram n q (fderiv ℝ X y) (fderiv ℝ X y)),← hxy]
  abel

lemma Control.congr {u : R n → F} (hf : Control k f x B) (he : f =ᶠ[𝓝 x] u) :
    Control k u x B := fun i hi => by
  rw [← (he.iteratedFDeriv ℝ i).eq_of_nhds]
  exact hf i hi

lemma step_bound {D : ℝ} (hX : Reg X x) (hY : Reg Y x) (hV : Reg V x)
    (he : variation X V =ᶠ[𝓝 x] h - phi X) (hx : Control (k+1) X x B)
    (hy : Control (k+1) Y x C) (hv : Control (k+1) (V-Y) x D) :
    Control k (h - phi (X+Y)) x (‖gram n q‖ * 2^k * (2*B*D + C^2)) := by
  have hu := hV.sub hY
  have hr := (reg_pair hX hu).add (reg_pair hu hX)
  have hp := (bound_pair hX hu hx hv).add (bound_pair hu hX hv hx)
    (reg_pair hX hu).atPt (reg_pair hu hX).atPt
  exact ((hp.sub (bound_pair hY hY hy hy) hr.atPt (reg_phi hY).atPt).congr
    (step_eq hX hY hV he).symm).mono le_rfl (le_of_eq (by ring))

end Gromov.Nash
end
