module
public import wave3.mixed_hessian.pair
@[expose] public section
noncomputable section
namespace Wave3.MixedHessian
open Wave3.FreeTori Real Finset

def realSide (i : Fin 5) (l : Fin 4) :=
  partR (carrier i) (harmonic l) (a i l) (b i l) (c i l) (d i l)
def imagSide (i : Fin 5) (l : Fin 4) :=
  partI (carrier i) (harmonic l) (a i l) (b i l) (c i l) (d i l)
def re (L : ℝ) (i : Fin 5) := wave (carrier i) L 0 + fun z => ∑ l, realSide i l z
def im (L : ℝ) (i : Fin 5) := wave (carrier i) 0 L + fun z => ∑ l, imagSide i l z
def F (L : ℝ) : Block → Domain → ℝ := Sum.elim (fun i => re L i.castSucc) (im L)

lemma real_ok (i : Fin 5) (l : Fin 4) : Periodic (realSide i l) :=
  add_ok (wave_ok ..) (wave_ok ..)
lemma imag_ok (i : Fin 5) (l : Fin 4) : Periodic (imagSide i l) :=
  add_ok (wave_ok ..) (wave_ok ..)

theorem periodic (L : ℝ) : ∀ i, Periodic (F L i)
  | .inl i => add_ok (wave_ok ..) (sum_ok (real_ok i.castSucc))
  | .inr i => add_ok (wave_ok ..) (sum_ok (imag_ok i))

def correction (i : Fin 5) (t s : ℝ) (j k : Fin 3) : ℝ :=
  ∑ l : Fin 4,
    ((d i l * cos (theta l t s) - c i l * sin (theta l t s)) *
      ((p i j:ℝ)*q i k + (h l j:ℝ)*h l k) +
    (b i l * cos (theta l t s) - a i l * sin (theta l t s)) *
      ((p i j:ℝ)*h l k + (h l j:ℝ)*q i k))

lemma main (L : ℝ) (i : Fin 5) (j k : Fin 3) (z : Domain) :
    let P := angle (carrier i) z
    let R := H (re L i) (.inl j) (.inr k) z
    let S := H (im L i) (.inl j) (.inr k) z;
    -(cos P * R + sin P * S) = L * ((p i j:ℝ)*q i k) + correction i (phaseX z) (phaseY z) j k ∧
    -(-sin P * R + cos P * S) = lower i (phaseX z) (phaseY z) j k := by
  let P := angle (carrier i) z
  have r := real_ok i
  have t := imag_ok i
  have base : -(cos P * H (wave (carrier i) L 0) (.inl j) (.inr k) z +
      sin P * H (wave (carrier i) 0 L) (.inl j) (.inr k) z) = L*((p i j:ℝ)*q i k) := by
    rw [wave_h,wave_h]
    unfold wave
    change -(cos P * (-(p i j:ℝ)*q i k*(L*cos P+0*sin P)) +
      sin P * (-(p i j:ℝ)*q i k*(0*cos P+L*sin P))) = _
    linear_combination L * (p i j:ℝ) * (q i k:ℝ) * Real.sin_sq_add_cos_sq P
  have zero : -(-sin P * H (wave (carrier i) L 0) (.inl j) (.inr k) z +
      cos P * H (wave (carrier i) 0 L) (.inl j) (.inr k) z) = 0 := by
    rw [wave_h,wave_h]
    unfold wave P; ring
  have side (l) := rotated_part (carrier i) (harmonic l)
    (a i l) (b i l) (c i l) (d i l) (.inl j) (.inr k) z
  simp only [harmonic_angle] at side
  have split (a b x y u v : ℝ) :
      -(a*(x+u)+b*(y+v)) = -(a*x+b*y) + -(a*u+b*v) := by ring
  simp only [re,im,add_h (wave_ok ..) (sum_ok r),add_h (wave_ok ..) (sum_ok t),sum_h r,sum_h t]
  constructor
  · rw [split,base]
    simp only [correction,mul_sum,← sum_add_distrib,← sum_neg_distrib]
    exact congrArg (_ + ·) (sum_congr rfl fun l _ => (side l).1)
  · rw [split,zero,zero_add]
    simp only [lower,mul_sum,← sum_add_distrib,← sum_neg_distrib]
    exact sum_congr rfl fun l _ => (side l).2
end Wave3.MixedHessian
