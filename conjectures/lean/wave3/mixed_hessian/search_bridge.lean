module
public import wave3.mixed_hessian.search_tables
public import wave3.higher_freeness.phase

@[expose] public section
namespace Wave3.MixedHessian
open Wave3.HigherFreeness Wave3.HigherFreeness.Certifier Bi
open scoped ComplexConjugate

def starG (z : G) : G := (z.1,-z.2)
def embed (g : Fin 4 → G) : Poly :=
  [[starG (g 3),starG (g 2),starG (g 1)],
   [starG (g 0),(0,0),g 0],
   [g 1,g 2,g 3]]

def initial (i : Fin 4) (j : Block) : ℤ :=
  p i.castSucc (col j).1 * q i.castSucc (col j).2

def coefficient (i : Fin 5) (j : Block) (l : Fin 4) : G :=
  let m := (col j).1
  let n := (col j).2
  let X := p i m*q i n + h l m*h l n
  let Y := p i m*h l n + h l m*q i n
  (a i l*X+c i l*Y,-(b i l*X+d i l*Y))

def dot (f : Block → ℤ) := Seven.isum 4 (fun i => f (.inl i)) +
  Seven.isum 5 (fun i => f (.inr i))

def projected (i j : Fin 5) (l : Fin 4) : G :=
  (dot (fun k => (coefficient i k l).1 * witness k (.inr j)),
   dot (fun k => (coefficient i k l).2 * witness k (.inr j)))

lemma dot_eq (f : Block → ℤ) : dot f = ∑ i, f i := by
  rw [Fintype.sum_sum_type,dot,Seven.isum_eq,Seven.isum_eq]

set_option maxHeartbeats 3000000
theorem top_witness : ∀ i : Fin 4, ∀ j : Block,
    dot (fun k => initial i k * witness k j) = if Sum.inl i = j then 20 else 0 := by
  decide +kernel

theorem lower_witness : ∀ i j : Fin 5, embed (projected i j) = residual i j := by
  decide +kernel

noncomputable section

def trigSum (t s : ℝ) (g : Fin 4 → G) : ℝ :=
  ∑ l, ((g l).1 * Real.cos (theta l t s) - (g l).2 * Real.sin (theta l t s))

lemma coord_lower (t s : ℝ) (i : Fin 5) (j : Block) :
    lower i t s (col j).1 (col j).2 = trigSum t s (coefficient i j) := by
  unfold lower trigSum
  apply Finset.sum_congr rfl
  intro l _
  unfold coefficient
  push_cast
  ring

lemma pair_val (z : G) (x : ℝ) :
    ((2:ℂ) * ↑((z.1:ℝ) * Real.cos x - (z.2:ℝ) * Real.sin x)) =
      val z * phase x + conj (val z) * conj (phase x) := by
  rw [← map_mul,Complex.add_conj]
  simp [val,phase,Complex.mul_re]

lemma unit_phase (t : ℝ) : phase t * conj (phase t) = 1 := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,phase,Complex.norm_exp_ofReal_mul_I]
  norm_num

lemma star_val (z : G) : val (starG z) = conj (val z) := by simp [starG,val]

lemma ev_embed (t s : ℝ) (g : Fin 4 → G) :
    ev₂ (phase t) (phase s) (embed g) =
      (phase t * phase s * 2) * (trigSum t s g : ℂ) := by
  unfold trigSum
  rw [mul_assoc,Complex.ofReal_sum,Finset.mul_sum]
  simp_rw [pair_val]
  have e0 : theta 0 t s = s := by
    change (↑(0:ℤ):ℝ)*t + (↑(1:ℤ):ℝ)*s = s
    simp
  have e1 : theta 1 t s = t + -s := by
    change (↑(1:ℤ):ℝ)*t + (↑(-1:ℤ):ℝ)*s = _
    simp
  have e2 : theta 2 t s = t := by
    change (↑(1:ℤ):ℝ)*t + (↑(0:ℤ):ℝ)*s = _
    simp
  have e3 : theta 3 t s = t+s := by
    change (↑(1:ℤ):ℝ)*t + (↑(1:ℤ):ℝ)*s = _
    simp
  have ez : val (0,0) = 0 := by simp [val]
  rw [show (Finset.univ : Finset (Fin 4)) = {0,1,2,3} by decide]
  simp only [Finset.sum_insert,Finset.sum_singleton,Finset.mem_insert,Finset.mem_singleton,
    show (0:Fin 4) ≠ 1 by decide,show (0:Fin 4) ≠ 2 by decide,
    show (0:Fin 4) ≠ 3 by decide,show (1:Fin 4) ≠ 2 by decide,
    show (1:Fin 4) ≠ 3 by decide,show (2:Fin 4) ≠ 3 by decide,
    or_self,not_false_eq_true,e0,e1,e2,e3,Seven.phase_add,Seven.phase_neg,
    map_mul,starRingEnd_self_apply,embed,ev₂,ev,star_val,ez]
  linear_combination
    -(conj (val (g 1)) * phase s^2 + conj (val (g 2)) * phase s +
      conj (val (g 3)) * phase s * conj (phase s)) * unit_phase t -
    (phase t * conj (val (g 0)) + phase t^2 * val (g 1) + conj (val (g 3))) * unit_phase s
end
end Wave3.MixedHessian
