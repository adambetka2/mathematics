module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace
namespace YMMassGap.Bending.ColorCost

theorem band {r w m d : ℝ} (hr : r ≤ 1/2) (hr' : 0 ≤ r) (hm : 0 ≤ m)
    (clip : (1-r^2)*m ≤ 3*r*w + 4*r*d) :
    m ≤ 4*r*w + 16/3*r*d := by
  have p := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr' hr 2) hm
  linarith

theorem shorter {a b x y dist r : ℝ} (ha : 0 < a) (hb : b ≤ a)
    (hx : 0 ≤ x) (hr : 0 ≤ r)
    (area : a * dist ≤ a * y + b * x) (aligned : x^2+y^2 < r^2/2) :
    dist < r := by
  have p : dist ≤ x + y := by
    apply le_of_mul_le_mul_left _ ha
    nlinarith only [area, mul_le_mul_of_nonneg_right hb hx]
  have z : x+y < r := by
    by_contra! h
    nlinarith only [aligned, sq_nonneg (x-y), pow_le_pow_left₀ hr h 2]
  exact p.trans_lt z

theorem two_bands {Q D r v bad : ℝ} (hQ : 0 ≤ Q) (hD : Q ≤ D) (hr : 0 ≤ r)
    (hv : v ≤ 9 * Q * D)
    (p : bad ≤ 8*r*Q + 16/3*r*Real.sqrt v) :
    bad ≤ 24*r*Real.sqrt (Q*D) := by
  have a : Q ≤ Real.sqrt (Q*D) := by
    rw [Real.le_sqrt hQ (mul_nonneg hQ (hQ.trans hD))]
    nlinarith only [mul_le_mul_of_nonneg_left hD hQ]
  have b : Real.sqrt v ≤ 3 * Real.sqrt (Q*D) := by
    calc
      _ ≤ Real.sqrt (3^2 * (Q*D)) := Real.sqrt_le_sqrt (by linarith)
      _ = _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 3)]
  linarith only [p, mul_le_mul_of_nonneg_left a hr, mul_le_mul_of_nonneg_left b hr]

theorem width {Q D : ℝ} (hQ : 0 < Q) (hD : Q ≤ D) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1/2 ∧ 24*r*Real.sqrt (Q*D) ≤ Q/2 ∧ 2304*r^2*D = Q := by
  have hd := hQ.trans_le hD
  have hp := Real.sqrt_pos.mpr (mul_pos hQ hd)
  have he := Real.sq_sqrt (mul_pos hQ hd).le
  have h : Q ≤ Real.sqrt (Q*D) := by
    rw [Real.le_sqrt hQ.le (mul_pos hQ hd).le]
    nlinarith only [mul_le_mul_of_nonneg_left hD hQ.le]
  refine ⟨Q / (48 * Real.sqrt (Q*D)), by positivity, ?_, ?_, ?_⟩
  · field_simp
    linarith
  · field_simp
    linarith
  · field_simp
    nlinarith

theorem loop {a b c d z : ℝ} (hz : 0 ≤ z) (tel : z ≤ a+b+c+d) :
    z^2 ≤ 4 * (a^2+b^2+c^2+d^2) := by
  nlinarith only [pow_le_pow_left₀ hz tel 2, sq_nonneg (a-b), sq_nonneg (c-d),
    sq_nonneg (a+b-c-d)]

theorem uncertainty {Q D G : ℝ} (hQ : 0 < Q) (hD : Q ≤ D)
    (bounds : ∀ r : ℝ, 0 < r → r ≤ 1/2 → ∃ bad : ℝ,
      bad ≤ 24*r*Real.sqrt (Q*D) ∧ 2*r^2*(Q-bad) ≤ 16*G) :
    Q^2/36864 ≤ G*D := by
  obtain ⟨r, hr, h, small, eq⟩ := width hQ hD
  obtain ⟨bad, mass, returning⟩ := bounds r hr h
  have p : r^2 * Q ≤ 16*G := by
    linarith only [returning, mul_le_mul_of_nonneg_left (mass.trans small) (sq_nonneg r)]
  linarith only [mul_le_mul_of_nonneg_right p (hQ.le.trans hD),
    congrArg (fun z : ℝ => z*Q) eq]

theorem rigidity {beta T G W : ℝ} (hb : 1 ≤ beta) (hg : 0 ≤ G)
    (estimate : 1/36864 ≤ G * (T + (1+beta))) (cs : T^2 ≤ W) :
    beta/221184 ≤ W + beta^2/2*G := by
  have hb' : 0 ≤ beta := by linarith
  rcases le_total T beta with h|h
  · have u := mul_le_mul_of_nonneg_left (show T+(1+beta) ≤ 3*beta by linarith) hg
    have q := mul_le_mul_of_nonneg_left (estimate.trans u) hb'
    nlinarith only [q, (sq_nonneg T).trans cs]
  · nlinarith only [pow_le_pow_left₀ hb' h 2, cs, mul_nonneg (sq_nonneg beta) hg,
      mul_nonneg (sub_nonneg.mpr hb) hb']

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem signed_identity (a m n k : H) (force contraction : ℝ)
    (parts : 2 * ⟪a,m-k⟫ = -force + 2 * ‖n‖^2 + 2 * contraction) :
    ‖a - (2:ℝ) • m‖^2 = ‖a‖^2 + 2*force + 4*(‖m‖^2-‖n‖^2)
      - 4*⟪a,k⟫ - 4*contraction := by
  rw [inner_sub_right] at parts
  rw [norm_sub_sq_real, norm_smul, real_inner_smul_right,
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  linarith only [parts]

theorem cancellation {positive residual Q k beta E : ℝ}
    (hp : 0 < positive) (hb : 0 < beta) (hk : 0 < k)
    (bound : beta*Q/221184 ≤ positive)
    (energy : k^2*(positive+residual) ≤ E^2*Q) :
    1-221184*E^2/(k^2*beta) ≤ -residual/positive := by
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left bound (sq_nonneg E),
    mul_le_mul_of_nonneg_left energy hb.le]

theorem integrated {p r c k d K I mass : ℝ}
    (hc : 0 < c) (hk : 0 < k) (hK : 0 ≤ K)
    (cost : c*I ≤ p) (response : -(1-d^2/(c*k^2))*p ≤ r)
    (id : p+r = K) (cs : mass^2 ≤ K*I) : d*mass ≤ k*K := by
  have h : d^2 * I ≤ k^2 * K := by
    field_simp at response
    apply le_of_mul_le_mul_left _ hc
    rw [← id]
    nlinarith only [response, mul_le_mul_of_nonneg_left cost (sq_nonneg d)]
  have v : (d*mass)^2 ≤ (k*K)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left cs (sq_nonneg d),
      mul_le_mul_of_nonneg_left h hK]
  nlinarith only [v, mul_nonneg hk.le hK]

theorem singular {x d : ℝ} (hx : 0 ≤ x) (hd : 0 < d) :
    x-d ≤ x^2 / Real.sqrt (x^2+d^2) := by
  have hp : 0 < x^2+d^2 := by positivity
  have hu : Real.sqrt (x^2+d^2) ≤ x+d := by
    rw [Real.sqrt_le_iff]
    exact ⟨by linarith, by nlinarith⟩
  rcases le_total x d with h|h
  · exact (sub_nonpos.mpr h).trans (by positivity)
  rw [le_div_iff₀ (Real.sqrt_pos.mpr hp)]
  nlinarith only [mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr h), sq_nonneg d]

theorem residual {energy trial flat trace err a c z : ℝ}
    (upper : energy ≤ flat + trial) (lower : flat - err ≤ trace)
    (square : energy = a + c + trace) (defect : z ≤ c) :
    a + z ≤ trial + err := by linarith

theorem surface {y r c u p q : ℝ} (hy : 0 < y)
    (hp : 0 ≤ p) (hu : 0 ≤ u) (hq : 0 ≤ q)
    (test : y^4 ≤ u*p*q) (size : p ≤ c*r*y) (curl : q ≤ c*y) :
    y^2 ≤ c^2*r*u := by
  have a := mul_le_mul size curl hq (hp.trans size)
  apply le_of_mul_le_mul_left _ (pow_pos hy 2)
  nlinarith only [test, mul_le_mul_of_nonneg_left a hu]

theorem local_cost {reading error t r energy price : ℝ}
    (ht : 0 < t) (hprice : 0 < price) (hr : 0 ≤ r) (he : 0 ≤ energy)
    (visible : t + error ≤ reading)
    (test : reading ≤ Real.sqrt (r*energy/price) + error) :
    price*t^2 ≤ r*energy := by
  have a : t ≤ Real.sqrt (r*energy/price) := by linarith
  rw [Real.le_sqrt ht.le (div_nonneg (mul_nonneg hr he) hprice.le),
    le_div_iff₀ hprice, mul_comm] at a
  exact a

theorem adjoint (x y z p q r : ℝ) :
    (y*r-z*q)^2+(z*p-x*r)^2+(x*q-y*p)^2 =
       (x^2+y^2+z^2)*(p^2+q^2+r^2)-(x*p+y*q+z*r)^2 := by ring

theorem bridge {D B E z scale : ℝ} (hs : 0 ≤ scale)
    (spinTwo : B ≤ (1+2*z)/3*D) (electric : scale*(D-B) ≤ E) :
    scale*(2/3)*(1-z)*D ≤ E := by
  nlinarith only [mul_le_mul_of_nonneg_left spinTwo hs, electric]

theorem normalized {D mass E z scale d : ℝ}
    (hm : 0 < mass) (hd : 0 < d) (hs : 0 ≤ scale) (hz : z ≤ 1)
    (upper : mass ≤ d*D) (cost : scale*(2/3)*(1-z)*D ≤ E) :
    scale*(2/3)*(1-z)/d ≤ E/mass := by
  rw [div_le_div_iff₀ hd hm]
  have v : 0 ≤ scale*(2/3)*(1-z) :=
    mul_nonneg (mul_nonneg hs (by norm_num)) (sub_nonneg.mpr hz)
  nlinarith only [mul_le_mul_of_nonneg_left upper v,
    mul_le_mul_of_nonneg_right cost hd.le]

theorem bounded_eight {w variance : ℝ} (size : |w| ≤ 8) (norm : 1 ≤ variance) :
    |w / Real.sqrt variance| ≤ 8 := by
  have p := Real.sqrt_le_sqrt norm
  rw [Real.sqrt_one] at p
  rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _), div_le_iff₀ (by linarith)]
  linarith

end YMMassGap.Bending.ColorCost
