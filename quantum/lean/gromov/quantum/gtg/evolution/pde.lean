module

public import gromov.quantum.gtg.evolution.continuum

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Topology
open Finset Set Real
namespace Gromov.Quantum.GTG.Evolution

variable {u v w z a b : Field} {ν β ρ κ c m δ t : ℝ}

/-- u, its time derivative v, spatial derivative w and second derivative z. -/
structure Jet (u v w z : Field) : Prop where
  cu : Joint u
  cv : Joint v
  cw : Joint w
  time : ∀ s x, HasDerivAt (fun r => u r x) (v s x) s
  space : ∀ s x, HasDerivAt (u s) (w s x) x
  second : ∀ s x, HasDerivAt (w s) (z s x) x
  periodic : ∀ s, u s 1 = u s 0 ∧ w s 1 = w s 0

def mass (u : Field) := total (fun s x => u s x ^ 2)
def diss (ν κ : ℝ) (u w : Field) :=
  total (fun s x => 2*ν*w s x ^ 2 + 2*κ*u s x ^ 4)

/-- Viscous Burgers and Allen–Cahn, including the combined equation. -/
theorem parabolic (h : Jet u v w z)
    (eq : ∀ x, v t x = ν*z t x - β*u t x*w t x + ρ*u t x - κ*u t x^3) :
    Flow (mass u) (diss ν κ u w) (2*ρ) t := by
  have cu := h.cu
  have cv := h.cv
  unfold Joint at cu cv
  apply integrate (b := fun s x => 2*u s x*v s x)
    (fun x => 2*ν*(u t x*w t x) - (2*β/3)*u t x^3)
  · exact cu.pow 2
  · exact (continuous_const.mul ((h.cw.slice t).pow 2)).add
      (continuous_const.mul ((h.cu.slice t).pow 4))
  · exact (continuous_const.mul cu).mul cv
  · intro s x
    convert (h.time s x).pow 2 using 1
    ring
  · intro x
    have hu := h.space t x
    convert ((hu.mul (h.second t x)).const_mul (2*ν)).sub
      ((hu.pow 3).const_mul (2*β/3)) using 1
    rw [eq x]
    ring
  · rw [(h.periodic t).1, (h.periodic t).2]

theorem parabolic_bound (h : Jet u v w z) (hn : 0 ≤ ν) (hl : 0 ≤ κ)
    {r s : ℝ} (hrs : r ≤ s)
    (eq : ∀ t ∈ Icc r s, ∀ x, v t x = ν*z t x - β*u t x*w t x + ρ*u t x - κ*u t x^3) :
    mass u s ≤ exp (2*ρ*(s-r)) * mass u r := by
  obtain ⟨l,hloss,step⟩ := Flow.window (k := 0) hrs
    (fun t ht => parabolic h (eq t ht)) (fun t _ => by
      rw [zero_mul]
      exact total_nonneg (d := fun y x => 2*ν*w y x ^ 2 + 2*κ*u y x ^ 4)
        (t := t) (fun x => by positivity))
  unfold Step at step
  rw [sub_zero] at step
  exact (le_add_of_nonneg_right hloss).trans_eq step

def waveEnergy (c m κ : ℝ) (u v w : Field) :=
  total (fun s x => v s x^2 + c^2*w s x^2 + m^2*u s x^2 + κ/2*u s x^4)

/-- Damped nonlinear Klein–Gordon. b is the common mixed derivative. -/
theorem wave (h : Jet u v w z) (ca : Joint a) (cb : Joint b)
    (acc : ∀ s x, HasDerivAt (fun r => v r x) (a s x) s)
    (mix : ∀ s x, HasDerivAt (fun r => w r x) (b s x) s)
    (vx : ∀ x, HasDerivAt (v t) (b t x) x) (per : v t 1 = v t 0)
    (eq : ∀ x, a t x = c^2*z t x - m^2*u t x - κ*u t x^3 - δ*v t x) :
    Flow (waveEnergy c m κ u v w) (total (fun s x => 2*δ*v s x^2)) 0 t := by
  have cu := h.cu
  have cv := h.cv
  have cw := h.cw
  unfold Joint at cu cv cw ca cb
  apply integrate (b := fun s x => 2*v s x*a s x + 2*c^2*w s x*b s x +
    2*m^2*u s x*v s x + 2*κ*u s x^3*v s x) (fun x => 2*c^2*(v t x*w t x))
  · unfold Joint
    fun_prop
  · exact continuous_const.mul ((h.cv.slice t).pow 2)
  · unfold Joint
    fun_prop
  · intro s x
    have hu := h.time s x
    convert ((((acc s x).pow 2).add (((mix s x).pow 2).const_mul (c^2))).add
      ((hu.pow 2).const_mul (m^2))).add ((hu.pow 4).const_mul (κ/2)) using 1
    ring
  · intro x
    convert ((vx x).mul (h.second t x)).const_mul (2*c^2) using 1
    rw [eq x]
    ring
  · rw [per, (h.periodic t).2]

end Gromov.Quantum.GTG.Evolution
