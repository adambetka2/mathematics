module

public import MassGap.Locality.Dual

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace YMMassGap.Vacuum.Magnetic.Core
variable {ι J A : Type} [Fintype ι] [Fintype J] [CommRing A] [Algebra ℝ A]
  (C : Core ι A)

def divergence (v : ι → A) := ∑ i, C.X i (v i)
def pairing (v w : J → A) := ∑ j, v j * w j

theorem adaptive_parts (v : ι → A) (f : A) :
    C.avg (pairing v (fun i => C.X i f)) =
      -C.avg (C.divergence v * f) - 2*C.avg (pairing v C.score * f) := by
  have p (i : ι) :
      C.avg (v i * C.X i f) =
      -C.avg (C.X i (v i) * f) - 2*C.avg ((v i*C.score i)*f) := by
    have d := C.parts i (v i * f)
    rw [C.product,map_add,← mul_assoc,mul_comm (C.X i C.ℓ) (v i)] at d
    unfold score; linarith only [d]
  simp only [pairing,divergence,Finset.sum_mul,map_sum,p,
    Finset.sum_sub_distrib,Finset.sum_neg_distrib,Finset.mul_sum]

theorem adaptive_identity (s : ℝ) (v : ι → A) (d : A) :
    let e := d + s • pairing v C.score
    C.avg (d*d) = C.avg (e*d) + (s/2)*C.avg (C.divergence v * d) +
      (s/2)*C.avg (pairing v (fun i => C.X i d)) := by
  intro e
  unfold e
  rw [add_mul,smul_mul_assoc,map_add,map_smul,smul_eq_mul,C.adaptive_parts]
  ring

theorem adaptive_second (s : ℝ) (v : ι → A) :
    let d := s • pairing v C.score
    let T := ∑ i, ∑ j, v i * C.X i (v j) * C.score j
    let K := ∑ i, ∑ j, v i * v j * C.X i (C.score j)
    2*C.avg (d*d) =
      -s*C.avg (C.divergence v * d) - s^2*C.avg T - s^2*C.avg K := by
  intro d T K
  have deriv : pairing v (fun i => C.X i d) = s • (T + K) := by
    simp only [d,pairing,map_smul,map_sum,C.product,mul_smul_comm,Finset.mul_sum,mul_add,
      ← mul_assoc,Finset.sum_add_distrib,← Finset.smul_sum,T,K]
  have pd := C.adaptive_parts v d
  rw [deriv,map_smul,smul_eq_mul,map_add] at pd
  have ds : C.avg (d*d) = s * C.avg (pairing v C.score * d) := by
    change C.avg ((s • pairing v C.score)*d) = _
    rw [smul_mul_assoc,map_smul,smul_eq_mul]
  linear_combination 2*ds + s*pd

theorem phase_parts (a b f : A) (q d : ι → A) (s : ℝ)
    (free : C.divergence q = 0)
    (phase : ∀ i, s • C.X i b = -(a * d i)) :
    s*C.avg (b*pairing q (fun i => C.X i f)) =
      C.avg ((a*pairing q d)*f) - 2*s*C.avg ((b*pairing q C.score)*f) := by
  have p := C.adaptive_parts q (b*f)
  rw [free,zero_mul,map_zero] at p
  have key : s • pairing q (fun i => C.X i (b*f)) =
      -(a*pairing q d)*f + s • (b*pairing q (fun i => C.X i f)) := by
    simp only [pairing,C.product,Finset.smul_sum,Finset.mul_sum,Finset.sum_mul,
      ← Finset.sum_neg_distrib,neg_mul,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_add,smul_add,← mul_assoc,← smul_mul_assoc,← mul_smul_comm,phase,
      show q i * (b * C.X i f) = b * (q i * C.X i f) by ring]
    ring
  have hp := congrArg C.avg key
  rw [map_smul,smul_eq_mul,p,map_add,map_smul,smul_eq_mul,neg_mul,map_neg,
    show pairing q C.score * (b*f) = b*pairing q C.score*f by ring] at hp
  linarith only [hp]

theorem weak_motion (a b f : A) (q d : ι → A) (s : ℝ)
    (free : C.divergence q = 0)
    (phase : ∀ i, s • C.X i b = -(a * d i)) (c k : A) :
    C.avg ((-(a*c)-(b*k+b*k))*f) +
      s*C.avg (b*pairing d (fun i => C.X i f)) =
    C.avg ((a*(pairing q d-c))*f) -
      2*C.avg ((b*(k+s • pairing q C.score))*f) +
      s*C.avg (b*pairing (fun i => d i-q i) (fun i => C.X i f)) := by
  have split : pairing (fun i => d i-q i) (fun i => C.X i f) =
      pairing d (fun i => C.X i f) - pairing q (fun i => C.X i f) := by
    simp only [pairing,sub_mul,Finset.sum_sub_distrib]
  rw [split,mul_sub b,map_sub,mul_sub a,sub_mul,map_sub,sub_mul,neg_mul,
    add_mul,map_sub,map_neg,map_add,mul_add b,mul_smul_comm,add_mul,smul_mul_assoc,
    map_add,map_smul,smul_eq_mul]
  linarith only [C.phase_parts a b f q d s free phase]

end YMMassGap.Vacuum.Magnetic.Core
