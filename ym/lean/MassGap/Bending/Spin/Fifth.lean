module

public import MassGap.Bending.Spin.Grade

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace YMMassGap.Bending.YM.Fifth
open Spin Newton Gap

def second (b : ℝ) := 161/39*b^2
def mass (b : ℝ) := 4*b+second b
def error (b : ℝ) := 2*((1-2/57)/3)*(4*b)*second b+1/3*second b^2
def disc (b : ℝ) := (1-2/3*mass b)^2-4/3*error b
def rad (b : ℝ) := 3/2*(1-2/3*mass b-Real.sqrt (disc b))

theorem polynomial (b : ℝ) :
    disc b = 1-16*b/3+(64/9-4/3*(161/39))*b^2+32/9*(161/39)*(2/57)*b^3 := by
  unfold disc mass error second
  ring

theorem positive {b : ℝ} (hb : 0 ≤ b) (hu : b ≤ 2003/10000) :
    0 < 1-2/3*mass b ∧ 0 < disc b := by
  have he : mass b ≤ mass (2003/10000) := by
    unfold mass second
    gcongr
  have hf : error b ≤ error (2003/10000) := by
    unfold error second
    gcongr
  have hp : 0 < 1-2/3*mass b := by
    refine lt_of_lt_of_le (b:=1-2/3*mass (2003/10000)) ?_ (by linarith)
    norm_num [mass,second]
  refine ⟨hp,lt_of_lt_of_le (b:=disc (2003/10000)) ?_ ?_⟩
  · norm_num [disc,error,mass,second]
  · have hh := pow_le_pow_left₀
      (show 0 ≤ 1-2/3*mass (2003/10000) by norm_num [mass,second])
      (show 1-2/3*mass (2003/10000) ≤ 1-2/3*mass b by linarith) 2
    unfold disc
    linarith

theorem admissible {b : ℝ} (hb : 0 ≤ b) (hu : b ≤ 2003/10000) :
    0 ≤ rad b ∧ error b+(2/3*mass b)*rad b+1/3*rad b^2 = rad b ∧
    2/3*mass b+2*(1/3)*rad b < 1 := by
  obtain ⟨hp,hd⟩ := positive hb hu
  have hl := Real.sqrt_pos.mpr hd
  have he := Real.sq_sqrt hd.le
  have hn : 0 ≤ error b := by
    unfold error second
    have hh : (0:ℝ) < 1-2/57 := by norm_num
    positivity
  have hs : Real.sqrt (disc b) ≤ 1-2/3*mass b := by
    apply (Real.sqrt_le_left hp.le).mpr
    unfold disc
    linarith
  have hg : disc b = (1-2/3*mass b)^2-4/3*error b := rfl
  unfold rad
  exact ⟨by linarith, by linarith only [he,hg],by linarith⟩

theorem endpoint : (249:ℝ)/1000 < 6*Real.sqrt (disc (1/5)) := by
  have he : ((249:ℝ)/6000)^2 < disc (1/5) := by norm_num [disc,mass,error,second]
  linarith only [(Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 249/6000)).mpr he]

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem vacuum (B : X →ₗ[ℝ] X →ₗ[ℝ] X) (v : X) {b : ℝ}
    (hb : 0 ≤ b) (hu : b ≤ 2003/10000) (hv : ‖v‖ ≤ 4*b)
    (quad : ∀ x y, ‖B x y‖ ≤ 1/3*‖x‖*‖y‖)
    (hs : B v (B v v) = B (B v v) v) (hq : ‖B v v‖ ≤ second b)
    (hc : ‖B v (B v v)‖ ≤ (1-2/57)/3*(4*b)*second b) :
    ∃ z, ‖z‖ ≤ mass b+rad b ∧ v+B z z = z := by
  let w := v+B v v
  obtain ⟨h₀,h₁,h₂⟩ := admissible hb hu
  have hw : ‖w‖ ≤ mass b := (norm_add_le _ _).trans (add_le_add hv hq)
  have he : ‖residual B v w‖ ≤ error b := by
    have ha : residual B v w =
        B v (B v v) + B (B v v) v + B (B v v) (B v v) := by
      simp only [Newton.residual,w,map_add,LinearMap.add_apply]
      abel
    rw [ha,← hs]
    have hh := (norm_add_le (B v (B v v)+B v (B v v)) (B (B v v) (B v v))).trans
      (add_le_add (norm_add_le _ _) (quad _ _))
    exact hh.trans (by unfold error;linarith only [hc,pow_le_pow_left₀ (norm_nonneg _) hq 2])
  have hd (x : X) :
      ‖x - (LinearMap.id : X →ₗ[ℝ] X) (linear B w x)‖ ≤ (2/3*mass b)*‖x‖ := by
    simp only [LinearMap.id_apply,linear,sub_sub_cancel]
    refine (norm_add_le _ _).trans ?_
    linarith only [quad w x,quad x w,mul_le_mul_of_nonneg_right hw (norm_nonneg x)]
  have hp : 0 ≤ mass b := (norm_nonneg _).trans hw
  obtain ⟨z,hz,hf⟩ := solve B LinearMap.id v w (by norm_num) (by positivity) h₀
    (fun _ _ h => h) he hd quad h₁.le h₂
  exact ⟨z,by linarith only [hz,hw,norm_sub_norm_le z w],hf⟩

theorem physical (B : X →ₗ[ℝ] X →ₗ[ℝ] X) (M : X →ₗ[ℝ] Y →ₗ[ℝ] Y)
    (v : X) {b : ℝ} (hb : 0 ≤ b) (hu : b ≤ 2003/10000) (hv : ‖v‖ ≤ 4*b)
    (vac : ∀ x y, ByFusion (B x y) ‖x‖ ‖y‖ 0)
    (modes : ∀ x y, ByFusion (M x y) ‖x‖ ‖y‖ 0)
    (hs : B v (B v v) = B (B v v) v) (hq : Second (B v v) b)
    (hc : ByFusion (B v (B v v)) (4*b) (second b) (2/57)) :
    ∃ z, ‖z‖ ≤ mass b+rad b ∧ v+B z z = z ∧ ∀ (lam : ℝ) (f y : Y), 0 ≤ lam → y ≠ 0 →
      6*‖f‖ ≤ ‖y‖ → drift M z y = lam • f → 6*Real.sqrt (disc b) ≤ lam := by
  obtain ⟨z,hz,hf⟩ := vacuum B v hb hu hv
    (fun x y => by simpa only [sub_zero] using limiting (vac x y) (norm_nonneg _) (by norm_num))
    hs (second_bound hq) (limiting hc (by positivity) (by norm_num))
  refine ⟨z,hz,hf,?_⟩
  intro lam f y hlam hy hg he
  have hh := direct M z (by norm_num) hlam (by norm_num)
    (fun x y => show ‖M x y‖ ≤ 1/3*‖x‖*‖y‖ by
      simpa only [sub_zero] using limiting (modes x y) (norm_nonneg _) (by norm_num)) hz hy hg he
  unfold rad at hh
  linarith only [hh]

end YMMassGap.Bending.YM.Fifth
