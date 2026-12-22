module

public import MassGap.Bending.Boxes

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset Filter Real Set Topology
namespace YMMassGap.Bending.Current

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {C : ℕ → ℝ} {a L ρ K : ℝ} {n i : ℕ}

theorem convex (hw : Boxes.Window C (2*n)) (hi : i+2 ≤ 2*n) :
    C (i+1) - C (i+2) ≤ C i - C (i+1) := by
  have ha := hw.pos i (by omega)
  have hc := hw.pos (i+2) hi
  by_contra! h
  have he : C i+C (i+2) < 2*C (i+1) := by linarith
  have hb := pow_lt_pow_left₀ he (by positivity) (show 2 ≠ (0:ℕ) by decide)
  nlinarith only [hb,hw.cs i hi,sq_nonneg (C i-C (i+2))]

theorem slide (hw : Boxes.Window C (2*n)) (hi : i < n) :
    C i-C (i+n) ≤ C 0-C n := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hh : ∀ j, i ≤ j → j ≤ i+n → C j-C (j+1) ≤ C i-C (i+1) := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ j _ h =>
        intro h'
        exact (convex hw (by omega)).trans (h (by omega))
    rw [show i+1+n = i+n+1 by omega]
    linarith only [ih (by omega),hh (i+n) (by omega) le_rfl]

theorem telescope (g : ℕ → H) (hg : ∀ i < n, ∀ j < n,
    ⟪g i,g j⟫ = C (i+j)-C (i+j+1)) :
    ‖∑ i ∈ range n, g i‖^2 = ∑ i ∈ range n, (C i-C (i+n)) := by
  rw [← real_inner_self_eq_norm_sq,sum_inner]
  refine sum_congr rfl fun i hi => ?_
  rw [inner_sum]
  refine Eq.trans (sum_congr rfl fun j hj => hg i (mem_range.mp hi) j (mem_range.mp hj)) ?_
  simpa only [← Nat.add_assoc, Nat.add_zero] using sum_range_sub' (fun j => C (i+j)) n

theorem upper (hw : Boxes.Window C (2*n)) (g : ℕ → H)
    (hg : ∀ i < n, ∀ j < n, ⟪g i,g j⟫ = C (i+j)-C (i+j+1)) :
    ‖∑ i ∈ range n, g i‖^2 ≤ n*(C 0-C n) := by
  rw [telescope g hg]
  simpa only [sum_const,card_range,nsmul_eq_mul] using
    sum_le_sum (s:=range n) (fun i hi => slide hw (mem_range.mp hi))

theorem finite (hw : Boxes.Window C (2*n)) (hn : 0 < n) (ha : 0 < a) (hr : 0 ≤ ρ)
    (g : ℕ → H) (j : H)
    (hg : ∀ i < n, ∀ l < n, ⟪g i,g l⟫ = C (i+l)-C (i+l+1))
    (cost : a*‖j‖^2 ≤ K*C 0)
    (test : ρ*n*C n ≤ ∑ i ∈ range n, ⟪j,g i⟫) :
    ρ^2*(a*n)*(C n)^2 ≤ K*C 0*(C 0-C n) := by
  have hc := hw.pos n (by omega)
  rw [← inner_sum] at test
  have hx := pow_le_pow_left₀ (by positivity) (test.trans (real_inner_le_norm _ _)) 2
  rw [mul_pow ‖j‖] at hx
  have hc' := (mul_nonneg ha.le (sq_nonneg ‖j‖)).trans cost
  have hh := mul_le_mul cost (upper hw g hg) (sq_nonneg _) hc'
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < n by positivity)
  linarith only [hh,mul_le_mul_of_nonneg_left hx ha.le]

def Block (A B L ρ K : ℝ) : Prop :=
  ∃ (C : ℕ → ℕ → ℝ) (n : ℕ → ℕ) (a : ℕ → ℝ),
    Tendsto (fun u => a u*n u) atTop (𝓝 L) ∧
    Tendsto (fun u => C u 0) atTop (𝓝 A) ∧
    Tendsto (fun u => C u (n u)) atTop (𝓝 B) ∧
    ∀ᶠ u in atTop, Boxes.Window (C u) (2*n u) ∧ 0 < n u ∧ 0 < a u ∧
      ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
        (g : ℕ → E) (j : E),
        (∀ i < n u, ∀ l < n u, ⟪g i,g l⟫ = C u (i+l)-C u (i+l+1)) ∧
        a u*‖j‖^2 ≤ K*C u 0 ∧
        ρ*(n u:ℝ)*C u (n u) ≤ ∑ i ∈ range (n u), ⟪j,g i⟫

theorem pass {A B : ℝ} (h : Block A B L ρ K) (hr : 0 ≤ ρ) :
    ρ^2*L*B^2 ≤ K*A*(A-B) := by
  obtain ⟨C,n,a,hw,h₀,h₁,he⟩ := h
  refine le_of_tendsto_of_tendsto ((hw.const_mul _).mul (h₁.pow 2))
    ((h₀.const_mul K).mul (h₀.sub h₁)) ?_
  filter_upwards [he] with u hu
  obtain ⟨hC,hn,ha,E,eu,ei,g,j,hg,hc,ht⟩ := hu
  exact finite hC hn ha hr g j hg hc ht

variable {S : Spectrum} {m : ℝ}

theorem late (hr : 0 ≤ ρ) (hL : 0 < L)
    (h : ∃ᶠ t in atTop, Block (S.D t) (S.D (t+L)) L ρ K) :
    ρ^2*L*exp (-L*S.edge)^2 ≤ K*(1-exp (-L*S.edge)) := by
  have he := S.moving_ratio (r:=fun t => t+L) (a:=L)
    (Eventually.of_forall fun _ => le_add_of_nonneg_right hL.le) (by simp)
  have hh := ((he.pow 2).const_mul (ρ^2*L)).sub ((he.const_sub 1).const_mul K)
  rw [← sub_nonpos]
  apply le_of_tendsto_of_frequently hh
  refine (h.and_eventually (eventually_gt_atTop S.cut)).mono ?_
  rintro t ⟨hb,ht⟩
  have hp := S.pos ht
  change ρ^2*L*(S.D (t+L)/S.D t)^2-K*(1-S.D (t+L)/S.D t) ≤ 0
  field_simp
  linarith only [pass hb hr]

theorem one (hm : 0 ≤ m) (hw : Ward.Packets m S.edge)
    (hr : 0 ≤ ρ) (hK : 0 < K) (hL : 0 < L)
    (h : ∃ᶠ t in atTop, Block (S.D t) (S.D (t+L)) L ρ K) :
    log ((1+√(1+4*ρ^2*L/K))/2)/(2*L) ≤ m := by
  have he := late hr hL h
  rw [neg_mul,exp_neg] at he
  have hp := exp_pos (L*S.edge)
  have hx : 1 ≤ exp (L*S.edge) := one_le_exp_iff.mpr (mul_nonneg hL.le S.nonneg)
  field_simp at he
  have hs : √(1+4*ρ^2*L/K) ≤ 2*exp (L*S.edge)-1 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by linarith,?_⟩
    rw [← le_sub_iff_add_le',div_le_iff₀ hK]
    linarith only [he]
  have hu := log_le_log (by positivity : 0 < (1+√(1+4*ρ^2*L/K))/2)
    (show (1+√(1+4*ρ^2*L/K))/2 ≤ exp (L*S.edge) by linarith)
  rw [log_exp] at hu
  rw [div_le_iff₀ (by positivity)]
  linarith only [hu,mul_le_mul_of_nonneg_left (Ward.threshold hm hw) hL.le]

theorem sharp (hm : 0 ≤ m) (hw : Ward.Packets m S.edge)
    (hr : 0 ≤ ρ) (hK : 0 < K)
    (h : ∃ᶠ L in 𝓝[>] (0:ℝ), ∃ᶠ t in atTop, Block (S.D t) (S.D (t+L)) L ρ K) :
    ρ^2/(2*K) ≤ m := by
  have hc : Continuous (fun x : ℝ => ρ^2*exp (-x*S.edge)^2) := by fun_prop
  have hh : ρ^2*exp (-(0:ℝ)*S.edge)^2 ≤ K*S.edge := by
    apply le_of_tendsto_of_frequently (hc.continuousWithinAt (x:=0) (s:=Ioi 0)).tendsto
    refine (h.and_eventually eventually_mem_nhdsWithin).mono ?_
    rintro x ⟨hx,hp⟩
    have hu : 0 < x := hp
    have hl := late hr hu hx
    apply le_of_mul_le_mul_right _ hu
    linarith only [hl,mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-x*S.edge)) hK.le]
  simp only [neg_zero,zero_mul,exp_zero,one_pow,mul_one] at hh
  rw [div_le_iff₀ (by positivity)]
  linarith only [hh,mul_le_mul_of_nonneg_left (Ward.threshold hm hw) hK.le]

end YMMassGap.Bending.Current
