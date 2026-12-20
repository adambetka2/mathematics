module

public import ym_mass_gap.opposite.arcs

/-! Quadratic improvement for small angular redistributions with a shared
Haar component. All densities here are relative to probability Haar. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open MeasureTheory Real
open Gromov.Quantum.ThermalScale YMMassGap.RigidityStep

open YMMassGap.MasterAssembly.SU2SchwingerDyson
namespace YMMassGap.Opposite.Field

variable {f s w : SU2 → ℝ} {a D : ℝ} {n : ℕ}

lemma path_estimate (cf : Continuous f) (cs : Continuous s) (ns : ∀ u, 0 ≤ s u)
    (bound : ∀ u v, f u - f v ≤ displacement (u,v) + s v)
    (cw : Continuous w) (nw : ∀ u, 0 ≤ w u) (uw : ∀ u, w u ≤ D)
    (mass : ∫ u, w u ∂su2Haar = a) (hn : 0 < n) (g : SU2) :
    (∫ u, w u*f u ∂su2Haar) - (∫ u, w u*f (g*u) ∂su2Haar) ≤
      n*(a*(π/n)^2 + D*(∫ u, s u ∂su2Haar)) := by
  obtain ⟨x,h0,h1,steps⟩ := short_path g n hn
  let F (i : ℕ) := ∫ u, w u * f (x i*u) ∂su2Haar
  have h (i : ℕ) : F i - F (i+1) ≤ a*(π/n)^2 + D*(∫ u, s u ∂su2Haar) := by
    have ch (j : ℕ) : Continuous (fun u => w u * f (x j*u)) :=
      cw.mul (cf.comp (continuous_const.mul continuous_id'))
    have ct : Continuous (fun u => s (x (i+1)*u)) :=
      cs.comp (continuous_const.mul continuous_id')
    unfold F
    rw [← integral_sub (ci (ch i)) (ci (ch (i+1))),← mass,← integral_mul_const,
      ← integral_su2Haar_mul_left (x (i+1)) s,← integral_const_mul,
      ← integral_add (ci (cw.mul_const _)) (ci (ct.const_mul _))]
    apply integral_mono (ci ((ch i).sub (ch (i+1)))) (ci ((cw.mul_const _).add (ct.const_mul _)))
    intro u
    simp only [Pi.sub_apply,Pi.add_apply]
    rw [← mul_sub]
    apply (mul_le_mul_of_nonneg_left ((bound _ _).trans
      (add_le_add (steps i u) le_rfl)) (nw u)).trans
    rw [mul_add]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (uw u) (ns _))
  have b := Finset.sum_le_sum (s:=Finset.range n) fun i _ => h i
  rw [Finset.sum_range_sub',Finset.sum_const,Finset.card_range,nsmul_eq_mul] at b
  simpa only [F,h0,h1,one_mul] using b

theorem relay (cf : Continuous f) (cs : Continuous s) (ns : ∀ u, 0 ≤ s u)
    (bound : ∀ u v, f u - f v ≤ displacement (u,v) + s v)
    (cw : Continuous w) (nw : ∀ u, 0 ≤ w u) (uw : ∀ u, w u ≤ D)
    (mass : ∫ u, w u ∂su2Haar = a) (hn : 0 < n) :
    (∫ u, w u*f u ∂su2Haar) - a*(∫ u, f u ∂su2Haar) ≤
      a*π^2/n + n*D*(∫ u, s u ∂su2Haar) := by
  have z : Continuous (fun p : SU2 × SU2 => w p.2*f (p.1*p.2)) :=
    (cw.comp continuous_snd).mul (cf.comp (continuous_fst.mul continuous_snd))
  have hh : Integrable (fun p : SU2 × SU2 => w p.2*f (p.1*p.2))
      (su2Haar.prod su2Haar) := ci z
  have t := integral_mono (μ:=su2Haar)
    ((integrable_const _).sub hh.integral_prod_left) (integrable_const _)
    (fun g => path_estimate cf cs ns bound cw nw uw mass hn g)
  simp only [Pi.sub_apply] at t
  rw [integral_sub (integrable_const _) hh.integral_prod_left,integral_integral_swap (f:=fun g u => w u*f (g*u)) hh] at t
  simp_rw [integral_const_mul,integral_su2Haar_mul_right _ f] at t
  rw [integral_mul_const,mass] at t
  simp only [integral_const,probReal_univ,one_smul] at t
  apply t.trans_eq
  field_simp


lemma signed_relay (cf : Continuous f) (cs : Continuous s) (ns : ∀ u, 0 ≤ s u)
    (bound : ∀ u v, f u - f v ≤ displacement (u,v) + s v)
    (cw : Continuous w) (uw : ∀ u, |w u| ≤ a)
    (mass : ∫ u, w u ∂su2Haar = 0) (hn : 0 < n) :
    (∫ u, w u*f u ∂su2Haar) ≤
      a*π^2/n + n*(2*a)*(∫ u, s u ∂su2Haar) := by
  have b (u) : 0 ≤ w u+a := by linarith [(abs_le.mp (uw u)).1]
  have c (u) : w u+a ≤ 2*a := by linarith [(abs_le.mp (uw u)).2]
  have m : (∫ u, w u+a ∂su2Haar) = a := by
    rw [integral_add (ci cw) (integrable_const _),mass]
    simp
  have r := relay cf cs ns bound (cw.add_const a) b c m hn
  simp only [add_mul (w _) a] at r
  rw [integral_add (f:=fun u => w u*f u) (g:=fun u => a*f u) (ci (cw.mul cf)) (ci (cf.const_mul a)),
    integral_const_mul,add_sub_cancel_right] at r
  exact r

variable {J : Type} [Fintype J] {L T : ℕ} [NeZero L] [NeZero T]
  (M : Observation SU2 J) (e : Link4 L T) (b : ℝ) (F G : Config4 L T → ℝ)

def diagonal (x : SU2) := prediction M b F G (x,x)
def first (x : SU2) : (J → ℝ) × (J → ℝ) := ((diagonal M b F G x).1,0)

/-- The reference prediction contains an α fraction of the uniform shell.
Only the difference of the two predictions needs a signed density. -/
def Spread (α ε : ℝ) :=
  ∃ y ∈ convexHull ℝ (Set.range (diagonal M b F G)), ∃ h : SU2 → ℝ,
    Continuous h ∧ (∀ u, |h u| ≤ ε) ∧ (∫ u, h u ∂su2Haar) = 0 ∧
    observed M e b F G = (1-α) • y + α • (∫ u, diagonal M b F G u ∂su2Haar) +
      (∫ u, h u • first M b F G u ∂su2Haar)

theorem spread_price {α ε : ℝ} (hα : α ≤ 1) (hn : 0 < n) (room : n*(2*ε) ≤ α)
    (feasible : ∃ d : Directions, Fits d M e b F G)
    (data : Spread M e b F G α ε) : Price M e b F G (ε*π^2/n) := by
  obtain ⟨y,hy,h,ch,uh,mh,eq⟩ := data
  apply (fixed_price M e b F G feasible).mpr
  intro l v bound
  let k := diagonal M b F G
  let j := first M b F G
  have ck : Continuous k := (prediction_cont M b F G).comp
    (continuous_id'.prodMk continuous_id')
  have cj : Continuous j := ck.fst.prodMk continuous_const
  have ub (u) : l (k u) ≤ v := by
    have d := bound (u,u)
    simpa [k,diagonal,displacement,qnormSq,qdot] using d
  have ly : l y ≤ v := by
    have sub : Set.range k ⊆ {x | l x ≤ v} := by
      rintro _ ⟨x,rfl⟩
      exact ub x
    exact convexHull_min sub (convex_halfSpace_le l.toLinearMap.isLinear v) hy
  let f := fun u => l (j u)
  let s := fun u => v - l (k u)
  have nn (u) : 0 ≤ s u := sub_nonneg.mpr (ub u)
  have cs : Continuous s := continuous_const.sub (l.continuous.comp ck)
  have bd (u w) : f u-f w ≤ displacement (u,w)+s w := by
    have id : j u-j w+k w = prediction M b F G (u,w) := by
      ext i <;> simp [j,k,first,diagonal,prediction]
    have p := bound (u,w)
    rw [← id,map_add,map_sub] at p
    unfold f s
    linarith
  have r := signed_relay (l.continuous.comp cj) cs nn bd ch uh mh hn
  have d := mul_le_mul_of_nonneg_right room (integral_nonneg (μ:=su2Haar) nn)
  unfold s at r d
  rw [integral_sub (g:=fun u => l (k u)) (integrable_const _) (ci (l.continuous.comp ck))] at r d
  simp only [integral_const,probReal_univ,one_smul] at r d
  change observed M e b F G = (1-α) • y + α • (∫ u, k u ∂su2Haar) +
    (∫ u, h u • j u ∂su2Haar) at eq
  rw [eq,map_add,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
    ← l.integral_comp_comm (ck.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
    ← l.integral_comp_comm (show Integrable (fun u => h u • j u) su2Haar from
      (ch.smul cj).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  simp only [map_smul,smul_eq_mul,Function.comp_apply] at *
  linarith only [r,d,mul_le_mul_of_nonneg_left ly (sub_nonneg.mpr hα)]


theorem quadratic_price {α ε : ℝ} (pos : 0 < α) (hα : α ≤ 1) (room : 2*ε ≤ α)
    (feasible : ∃ d : Directions, Fits d M e b F G)
    (data : Spread M e b F G α ε) : Price M e b F G (4*π^2*ε^2/α) := by
  have ep : 0 ≤ ε := by
    obtain ⟨_,_,h,_,u,_⟩ := data
    exact (abs_nonneg _).trans (u 1)
  rcases ep.eq_or_lt with h|h
  · subst ε
    simpa using spread_price M e b F G hα (by norm_num : 0 < (1:ℕ))
      (by simpa using pos.le) feasible data
  let n := ⌊α/(2*ε)⌋₊
  have lo : (n:ℝ)*(2*ε) ≤ α := (le_div_iff₀ (by positivity)).mp
    (Nat.floor_le (by positivity))
  have hi : α < ((n:ℝ)+1)*(2*ε) :=
    (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)
  have hn : 0 < n := by
    by_contra! no
    have hz : n = 0 := by omega
    rw [hz,Nat.cast_zero] at hi
    linarith
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have bound : α ≤ 4*n*ε := by nlinarith
  obtain ⟨d,fit,cost,card⟩ := (price_iff _ _ _ _ _ _).mp
    (spread_price M e b F G hα hn lo feasible data)
  apply (price_iff _ _ _ _ _ _).mpr
  refine ⟨d,fit,cost.trans ?_,card⟩
  rw [div_le_div_iff₀ (by positivity) pos]
  linarith only [mul_le_mul_of_nonneg_left bound (show 0 ≤ ε*π^2 by positivity)]

theorem fresh_price {α ε : ℝ} (pos : 0 < α) (hα : α ≤ 1) (room : 2*ε ≤ α)
    (hL : 2 ≤ L) (hT : 2 ≤ T)
    (cf : Continuous F) (nf : ∀ U, 0 ≤ F U) (of' : Blind e F)
    (cg : Continuous G) (ng : ∀ U, 0 ≤ G U) (og : Blind e G)
    (data : Spread M e b F G α ε) : Price M e b F G (4*π^2*ε^2/α) := by
  obtain ⟨d,f,_⟩ := fits_exists hL hT M b cf nf of' cg ng og
  exact quadratic_price M e b F G pos hα room ⟨d,f⟩ data

end YMMassGap.Opposite.Field
