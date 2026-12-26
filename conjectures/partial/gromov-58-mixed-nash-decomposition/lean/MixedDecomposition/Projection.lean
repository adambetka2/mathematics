module

public import MixedDecomposition.Flux

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset Filter Topology

namespace Wave3.Mixed.Adjoint

open Gromov Gromov.Jets Gromov.Jets.RealChart HigherOrderPDE HigherOrderPDE.Waring Wave3.Pullbacks Module LinearMap
open scoped ContDiff
variable {n a b d k : ℕ}

open Wave3.Pullbacks.Frame (priority prior distinguish)

def cut (b : Box n k) : Density n k →ₗ[ℝ] Stress n where
  toFun e t := extend e t (coord b)
  map_add' e f := by funext t; simp [extend_add]
  map_smul' c e := by funext t; simp [extend_scale]

def sample (k : ℕ) (g : MI n → Stress n) : Density n k := fun p => g (coord p.2) p.1

lemma sample_eq (g : MI n → Stress n) (y : MI n) (hy : ∀ i, y i < k+1) (t : SymSlot n) :
    extend (sample k g) t y = g y t := by
  rw [extend,dite_eq_left hy]
  rfl

lemma cut_sample (g : MI n → Stress n) (b : Box n k) :
    cut b (sample k g) = g (coord b) :=
  funext fun _ => sample_eq g _ (fun i => Nat.lt_succ_of_lt (b i).isLt) _

def tap (l : Fin n) (α : Box n k) (v : Stress n) :=
  sample k (fun y => if y = coord α + unitMI l then v else 0)

lemma tap_algebraic {l : Fin n} {v : Stress n} {u : Direction n} (hv : pair v (quad u) = 0)
    (α b : Box n k) : pair (cut b (tap l α v)) (quad u) = 0 := by
  rw [tap,cut_sample]
  split
  · exact hv
  · exact dotProduct_zero (quad u)

lemma tap_flow (l : Fin n) (v : Stress n) (u : Direction n) (w : Scalar n ℝ)
    (α b : Box n k) (h : priority l (coord b) ≤ priority l (coord α)) :
    flow u k w (tap l α v) b =
      if b = α then w 0 * vertical v l u else 0 := by
  rw [flow_apply]
  have hp := prior h
  have ht (i : Fin n) (t : SymSlot n) :
      times (extend (tap l α v) t) w (coord b + unitMI i) =
        w 0 * (if b = α ∧ i = l then v t else 0) := by
    have hc (j : Fin n) : (coord b + unitMI i) j < k+1 := by
      have hh : coord b j < k := (b j).isLt
      simp only [Pi.add_apply,unitMI]
      split <;> omega
    rw [times_symm,times_principal]
    · rw [tap,sample_eq _ _ hc]
      simp only [distinguish h,coord_injective.eq_iff]
      split <;> rfl
    · intro y hy
      simp only [tap,extend]
      split
      · change (if y = coord α + unitMI l then v else 0) t = 0
        rw [ite_eq_right (fun he => by rw [he,deg_step,deg_step] at hy; omega)]
        rfl
      · rfl
  simp only [ht]
  by_cases he : b = α
  · subst b
    simp [vertical,pair,dotProduct,Finset.mul_sum,mul_left_comm]
  · simp [he]

variable {U : Fin a → Direction n} {l : Fin n} {J : Finset (Fin a)}

lemma prescribe (h : LinearIndependent ℝ (family l U J))
    (p : Fin a → ℝ) (q : ↥J → ℝ) :
    ∃ v, (∀ i, pair v (quad (U i)) = p i) ∧ (∀ j : J, vertical v l (U j.val) = q j) := by
  obtain ⟨v,hv⟩ := dual_onto h (Sum.elim p q)
  exact ⟨v,fun i => hv (.inl i),fun j => hv (.inr j)⟩

lemma fit_square (h : LinearIndependent ℝ (family l U J)) (p : Fin a → Box n k → ℝ) :
    ∃ e : Density n k, ∀ b i, pair (cut b e) (quad (U i)) = p i b := by
  choose v hv _ using fun b => prescribe h (fun i => p i b) 0
  refine ⟨sample k (Function.extend coord v 0),fun b i => ?_⟩
  rw [cut_sample,coord_injective.extend_apply]
  exact hv b i


lemma partial_fit (h : LinearIndependent ℝ (family l U J))
    {w : Fin a → Scalar n ℝ} (hw : ∀ i, w i 0 ≠ 0)
    (p : Fin a → Box n k → ℝ) (q : Fin a → Box n k → ℝ) (S : Finset (Box n k)) :
    ∃ e : Density n k, (∀ b i, pair (cut b e) (quad (U i)) = p i b) ∧
      ∀ b ∈ S, ∀ j : J, flow (U j.val) k (w j.val) e b = q j.val b := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hs : S.Nonempty
    · obtain ⟨α,hα,hmax⟩ := S.exists_max_image (fun b => priority l (coord b)) hs
      obtain ⟨e,he,hf⟩ := ih (S.erase α) (Finset.erase_ssubset hα)
      let r (j : J) := (q j.val α - flow (U j.val) k (w j.val) e α) / w j.val 0
      obtain ⟨v,hv,hr⟩ := prescribe h 0 r
      refine ⟨e + tap l α v, fun b i => ?_,fun b hb j => ?_⟩
      · rw [map_add]
        change (quad (U i)) ⬝ᵥ (cut b e + cut b (tap l α v)) = _
        rw [dotProduct_add]
        exact ((congrArg₂ (· + ·) (he b i) (tap_algebraic (l := l) (hv i) α b))).trans
          (add_zero _)
      · rw [map_add,Pi.add_apply,tap_flow l _ _ _ _ _ (hmax b hb),hr j]
        by_cases heq : b = α
        · subst b
          simp [r,hw,mul_div_cancel₀]
        · simp [heq,hf b (Finset.mem_erase.mpr ⟨heq,hb⟩) j]
    · obtain ⟨e,he⟩ := fit_square h p
      exact ⟨e,he,fun _ hb => (hs ⟨_,hb⟩).elim⟩

theorem projected (h : LinearIndependent ℝ (family l U J))
    {w : Fin a → Scalar n ℝ} (hw : ∀ i, w i 0 ≠ 0)
    (p : Fin a → Box n k → ℝ) (q : Fin a → Box n k → ℝ) :
    ∃ e : Density n k, (∀ b i, pair (cut b e) (quad (U i)) = p i b) ∧
      ∀ i ∈ J, flow (U i) k (w i) e = q i := by
  obtain ⟨e,he,hf⟩ := partial_fit h hw p q Finset.univ
  exact ⟨e,he,fun i hi => funext fun b => hf b (Finset.mem_univ b) ⟨i,hi⟩⟩

end Wave3.Mixed.Adjoint
end
