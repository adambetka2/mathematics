module

public import JetDimension.Spanning
public import JetDimension.FiniteRows

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset Filter Topology

namespace Wave3.JetDimension.Graded

open Gromov Gromov.Jets Gromov.Jets.RealChart HigherOrderPDE HigherOrderPDE.Waring HigherOrderPDE.HigherIsometric Module LinearMap
open scoped ContDiff
variable {n q m d k : ℕ}

variable {T : Type} {R : T → Splits n}

lemma mean_same {I : Type} (L : List I) (hL : L ≠ []) (f : I → ℝ) (r : ℝ)
    (h : ∀ i ∈ L, f i = r) : mean L f = r := by
  rw [mean_congr (g := fun _ => r) L h,mean,List.map_const',List.sum_replicate,nsmul_eq_mul]
  have hn : (L.length : ℝ) ≠ 0 := by simp [hL]
  exact inv_mul_cancel_left₀ hn r

def signal (L : Splits n) (u v : Vec n) :=
  mean L fun s =>
    wave (v-u) s.1 * wave u s.2 + wave u s.1 * wave (v-u) s.2

lemma signal_zero (H : Pattern R m) (t : T) (u : Vec n) :
    signal (R t) u 0 = wave u (H.power t) * (2 * (-1 : ℝ) ^ H.degree t) := by
  apply mean_same _ (H.exists_pair t)
  intro s hs
  obtain ⟨hl,hr⟩ := H.degrees t s hs
  rw [zero_sub,wave_neg,wave_neg,hl,hr,← H.combine t s hs,wave_add]
  ring

lemma signal_continuous (L : Splits n) (u : Vec n) : Continuous (signal L u) := by
  unfold signal mean
  refine continuous_const.mul ?_
  induction L with
  | nil => exact continuous_const
  | cons s L ih =>
    simp only [List.map_cons,List.sum_cons]
    refine Continuous.add ?_ ih
    unfold wave
    fun_prop

lemma select_waves [Fintype T] (H : Pattern R m) :
    ∃ U : Fin (Fintype.card T) → Vec n,
      LinearIndependent ℝ (fun i t => signal (R t) (U i) 0) := by
  let F : Vec n → T → ℝ := fun u t => signal (R t) u 0
  apply select F
  apply power_span H.power H.unique (fun t => 2 * (-1 : ℝ)^H.degree t)
    (fun t => by exact mul_ne_zero two_ne_zero (pow_ne_zero _ (by norm_num)))
  exact Filter.Eventually.of_forall fun u => Submodule.subset_span
    ⟨u,funext fun t => signal_zero H t u⟩

lemma shift_wave (u : Vec n) (α : MI n) : shift (wave u) α = wave u α • wave u := by
  funext β
  simp [shift,wave_add,mul_comm]

lemma combine_waves (u v : Vec n) (x y b : MI n) :
    times (shift (wave (v-u)) x) (shift (wave u) y) b +
      times (shift (wave u) x) (shift (wave (v-u)) y) b =
      (wave (v-u) x * wave u y + wave u x * wave (v-u) y) * wave v b := by
  simp only [shift_wave,times_scale,times_scale_left,wave_times,sub_add_cancel,add_sub_cancel]
  ring

def channel (r : Fin q) (u : Vec n) : Jet n (Fin q) ℝ := fun j => if j = r then wave u else 0

def first (L : Splits n) (z w : Jet n (Fin q) ℝ) (b : MI n) :=
  mean L fun s => ∑ r,
    (times (shift (w r) s.1) (shift (z r) s.2) b +
      times (shift (z r) s.1) (shift (w r) s.2) b)

lemma first_wave (L : Splits n) (U : Fin q → Vec n) (r : Fin q) (v : Vec n) (b : MI n) :
    first L (fun i => wave (U i)) (channel r (v-U r)) b =
      signal L (U r) v * wave v b := by
  simp only [first,signal,mean,mul_assoc,← List.sum_map_mul_right]
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro s _
  rw [Finset.sum_eq_single_of_mem r (Finset.mem_univ _)]
  · simp only [channel,↓reduceIte]
    exact combine_waves _ _ _ _ _
  · intro j _ hj
    have hz (y : MI n) : shift (channel r (v-U r) j) y = 0 := by
      funext a
      simp [shift,channel,hj]
    rw [hz,hz,times_zero_left,times_zero_right,zero_add]

end Wave3.JetDimension.Graded
end
