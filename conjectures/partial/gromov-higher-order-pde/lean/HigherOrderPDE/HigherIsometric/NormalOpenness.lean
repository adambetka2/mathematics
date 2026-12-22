module

public import HigherOrderPDE.HigherIsometric.NormalForm
public import HigherOrderPDE.Engine.Composition
public import HigherOrderPDE.HigherIsometric.Axis.Conclusion

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff Topology
open Filter Finset Gromov.Targets Gromov.Nash
open HigherOrderPDE.MongeAmpere HigherOrderPDE.Engine

namespace HigherOrderPDE.HigherIsometric.Normal

variable {n q : ℕ}

abbrev Data (n q : ℕ) :=
  ((Fin n → R q) × (Fin n → Fin n → R q)) × (Mat n × (Fin n → Mat n))

def gramOf (p : Data n q) : Mat n := fun i j => ∑ r, p.1.1 i r * p.1.1 j r

def slopeOf (p : Data n q) : Fin n → Mat n :=
  fun k i j => ∑ r, (p.1.2 k i r * p.1.1 j r + p.1.1 i r * p.1.2 k j r)

def change (p : Data n q) : TenP n 4 :=
  three (HigherIsometric.Normal.correction (gramOf p + p.2.1) (slopeOf p + p.2.2)) -
    three (HigherIsometric.Normal.correction (gramOf p) (slopeOf p))

def Regular2 (n q : ℕ) : Set (Data n q) :=
  {p | (Matrix.of (gramOf p)).det ≠ 0 ∧ (Matrix.of (gramOf p + p.2.1)).det ≠ 0}

def record (X : R n → R q) (e : R n → Mat n) (x : R n) : Data n q :=
  ((fun i => d1 i X x, fun i j => d2 i j X x), (e x, fun k => d1 k e x))

section Smooth
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma det_smooth {A : E → Matrix (Fin n) (Fin n) ℝ} {y : E}
    (h : ∀ i j, ContDiffAt ℝ ∞ (fun z => A z i j) y) :
    ContDiffAt ℝ ∞ (fun z => (A z).det) y := by
  simp_rw [Matrix.det_apply']
  exact ContDiffAt.sum fun σ _ => contDiffAt_const.mul (contDiffAt_prod fun i _ => h _ _)

lemma inverse_smooth {A : E → Matrix (Fin n) (Fin n) ℝ} {y : E}
    (h : ∀ i j, ContDiffAt ℝ ∞ (fun z => A z i j) y) (hd : (A y).det ≠ 0) (a b : Fin n) :
    ContDiffAt ℝ ∞ (fun z => (A z)⁻¹ a b) y := by
  have hf : (fun z => (A z)⁻¹ a b) = fun z => ((A z).det)⁻¹ * (A z).adjugate a b := by
    funext z
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  rw [hf]
  refine ((det_smooth h).inv hd).mul ?_
  simp_rw [Matrix.adjugate_apply]
  refine det_smooth fun i j => ?_
  by_cases hi : i = b
  · subst hi
    simp only [Matrix.updateRow_self]
    exact contDiffAt_const
  · simp only [Matrix.updateRow_ne hi]
    exact h i j

lemma correction_smooth {G : E → Mat n} {D : E → Fin n → Mat n} {y : E}
    (hG : ∀ i j, ContDiffAt ℝ ∞ (fun z => G z i j) y)
    (hD : ∀ k i j, ContDiffAt ℝ ∞ (fun z => D z k i j) y)
    (hd : (Matrix.of (G y)).det ≠ 0) (I : Fin 4 → Fin n) :
    ContDiffAt ℝ ∞ (fun z => HigherIsometric.Normal.correction (G z) (D z) I) y := by
  have hc (a i j : Fin n) : ContDiffAt ℝ ∞ (fun z => christoffel (D z) a i j) y :=
    contDiffAt_const.mul (((hD i j a).add (hD j i a)).sub (hD a i j))
  refine ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ => ?_
  exact ((inverse_smooth (A := fun z => Matrix.of (G z)) hG hd a b).mul (hc _ _ _)).mul (hc _ _ _)

lemma three_smooth {B : E → TenP n 4} {y : E}
    (h : ∀ I, ContDiffAt ℝ ∞ (fun z => B z I) y) (I : Fin 4 → Fin n) :
    ContDiffAt ℝ ∞ (fun z => three (B z) I) y :=
  contDiffAt_const.mul (((h _).add (h _)).add (h _))

end Smooth

lemma gramOf_smooth (i j : Fin n) : ContDiff ℝ ∞ (fun p : Data n q => gramOf p i j) := by
  unfold gramOf
  fun_prop

lemma slopeOf_smooth (k i j : Fin n) : ContDiff ℝ ∞ (fun p : Data n q => slopeOf p k i j) := by
  unfold slopeOf
  fun_prop

lemma regular2_open : IsOpen (Regular2 n q) := by
  have h1 : Continuous (fun p : Data n q => (Matrix.of (gramOf p)).det) :=
    continuous_iff_continuousAt.mpr fun p => (det_smooth (A := fun p => Matrix.of (gramOf p))
      fun i j => (gramOf_smooth i j).contDiffAt).continuousAt
  have h2 : Continuous (fun p : Data n q => (Matrix.of (gramOf p + p.2.1)).det) :=
    continuous_iff_continuousAt.mpr fun p => (det_smooth
      (A := fun p => Matrix.of (gramOf p + p.2.1)) fun i j =>
        ((gramOf_smooth i j).add (by fun_prop)).contDiffAt).continuousAt
  exact (isOpen_ne_fun h1 continuous_const).inter (isOpen_ne_fun h2 continuous_const)

lemma change_smooth : ContDiffOn ℝ ∞ (change (n := n) (q := q)) (Regular2 n q) := by
  rintro p ⟨h1, h2⟩
  refine ContDiffAt.contDiffWithinAt (contDiffAt_pi.mpr fun I => ContDiffAt.sub ?_ ?_)
  · exact three_smooth (correction_smooth (G := fun p : Data n q => gramOf p + p.2.1)
      (D := fun p => slopeOf p + p.2.2)
      (fun i j => ((gramOf_smooth i j).add (by fun_prop)).contDiffAt)
      (fun k i j => ((slopeOf_smooth k i j).add (by fun_prop)).contDiffAt) h2) I
  · exact three_smooth (correction_smooth (G := fun p : Data n q => gramOf p)
      (D := fun p => slopeOf p) (fun i j => (gramOf_smooth i j).contDiffAt)
      (fun k i j => (slopeOf_smooth k i j).contDiffAt) h1) I

lemma change_zero (d : (Fin n → R q) × (Fin n → Fin n → R q)) : change (d, (0, 0)) = 0 := by
  have h1 : gramOf (d, ((0 : Mat n), (0 : Fin n → Mat n))) + 0 =
      gramOf (d, ((0 : Mat n), (0 : Fin n → Mat n))) := add_zero _
  have h2 : slopeOf (d, ((0 : Mat n), (0 : Fin n → Mat n))) + 0 =
      slopeOf (d, ((0 : Mat n), (0 : Fin n → Mat n))) := add_zero _
  unfold change
  rw [h1, h2, sub_self]

lemma gramOf_record (X : R n → R q) (e : R n → Mat n) (x : R n) :
    gramOf (record X e x) = metric2 X x := rfl

lemma slopeOf_record {X : R n → R q} {x : R n} (hX : Reg X x) (e : R n → Mat n) :
    slopeOf (record X e x) = fun k => d1 k (metric2 X) x := by
  funext k i j
  exact (d1_metric2 hX k i j).symm

lemma reg_record {X : R n → R q} {e : R n → Mat n} {x : R n} (hX : Reg X x) (he : Reg e x) :
    Reg (record X e) x :=
  reg_prodMk (reg_prodMk (reg_pi fun i => reg_d1 hX i)
    (reg_pi fun i => reg_pi fun j => reg_d2 hX i j)) (reg_prodMk he (reg_pi fun k => reg_d1 he k))

lemma d1_zero_fun {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (k : Fin n) (x : R n) :
    d1 k (0 : R n → F) x = 0 := by
  have h : fderiv ℝ (0 : R n → F) x = 0 := by
    rw [show (0 : R n → F) = fun _ => 0 from rfl]
    exact fderiv_const_apply 0
  unfold d1
  rw [h]
  rfl

lemma control_record {k : ℕ} {X Y : R n → R q} {e : R n → Mat n} {x : R n} {B : ℝ}
    (hX : Reg X x) (hY : Reg Y x) (he : Reg e x) (h1 : Control (k + 2) (X - Y) x B)
    (h2 : Control (k + 1) e x B) :
    Control k (record X e - record Y 0) x B := by
  have hB : 0 ≤ B := h1.nonneg
  have hXY : Reg (X - Y) x := hX.sub hY
  have hr := reg_record hXY he
  have e1 : record X e - record Y 0 =ᶠ[𝓝 x] record (X - Y) e := by
    filter_upwards [eventually_eventually_nhds.mpr hX, eventually_eventually_nhds.mpr hY]
      with y hx hy
    have a (i : Fin n) : d1 i (X - Y) y = d1 i X y - d1 i Y y := (d1_sub_ev hx hy i).self_of_nhds
    have b (i j : Fin n) : d2 i j (X - Y) y = d2 i j X y - d2 i j Y y :=
      (d2_sub_ev hx hy i j).self_of_nhds
    have c (l : Fin n) : d1 l (0 : R n → Mat n) y = 0 := d1_zero_fun l y
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
    · funext i; exact (a i).symm
    · funext i j; exact (b i j).symm
    · exact sub_zero _
    · funext l
      change d1 l e y - d1 l (0 : R n → Mat n) y = d1 l e y
      rw [c, sub_zero]
  have hc : Control k (record (X - Y) e) x B := by
    refine control_prodMk (reg_prodMk (reg_pi fun i => reg_d1 hXY i)
      (reg_pi fun i => reg_pi fun j => reg_d2 hXY i j))
      (reg_prodMk he (reg_pi fun l => reg_d1 he l)) ?_ ?_
    · refine control_prodMk (reg_pi fun i => reg_d1 hXY i)
        (reg_pi fun i => reg_pi fun j => reg_d2 hXY i j) ?_ ?_
      · exact control_pi (reg_pi fun i => reg_d1 hXY i) hB fun i =>
          control_d1 hXY (h1.mono (by omega) le_rfl) i
      · exact control_pi (reg_pi fun i => reg_pi fun j => reg_d2 hXY i j) hB fun i =>
          control_pi (reg_pi fun j => reg_d2 hXY i j) hB fun j => control_d2 hXY h1 i j
    · refine control_prodMk he (reg_pi fun l => reg_d1 he l) (h2.mono (by omega) le_rfl) ?_
      exact control_pi (reg_pi fun l => reg_d1 he l) hB fun l => control_d1 he h2 l
  intro i hi
  rw [(e1.iteratedFDeriv ℝ i).self_of_nhds]
  exact hc i hi

theorem immersed_of_machine {d : ℕ} (M : GenMachine (psi2Op n q) d) {X : R n → R q} {x : R n}
    (hX : Reg X x) (hd : jet d X x ∈ M.domain) : Immersed X x := by
  intro h0
  obtain ⟨v, hv, he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  let h : R n → Target2 n := fun _ => (fun i j => if i = j then 1 else 0, 0)
  have hs := M.solves (h := h) hX hd (Eventually.of_forall fun _ => contDiffAt_const)
    (Eventually.of_forall fun _ => ⟨fun i j => by simp [h, eq_comm], fun σ I => rfl⟩)
  set V : R n → R q := fun y => M.coeff (jet d X y) (jet d h y)
  have hm (i j : Fin n) : ∑ r, (d1 i X x r * d1 j V x r + d1 i V x r * d1 j X x r) =
      if i = j then 1 else 0 := congrFun (congrFun (congrArg Prod.fst hs) i) j
  have hz (r : Fin q) : ∑ i, v i * d1 i X x r = 0 := by
    have hq : ∑ r, (∑ i, v i * d1 i X x r) ^ 2 = 0 := by
      rw [← metric_quadratic]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hh : ∑ j, metric2 X x i j * v j = 0 := congrFun he i
      calc ∑ j, v i * v j * metric2 X x i j = v i * ∑ j, metric2 X x i j * v j := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = 0 := by rw [hh, mul_zero]
    exact pow_eq_zero_iff (two_ne_zero) |>.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun r _ => sq_nonneg _).mp hq r (mem_univ r))
  have hsum : ∑ i, ∑ j, v i * v j *
      ∑ r, (d1 i X x r * d1 j V x r + d1 i V x r * d1 j X x r) = ∑ i, v i ^ 2 := by
    simp_rw [hm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [sq]
  have hzero : ∑ i, ∑ j, v i * v j *
      ∑ r, (d1 i X x r * d1 j V x r + d1 i V x r * d1 j X x r) = 0 := by
    have e : ∑ i, ∑ j, v i * v j *
        ∑ r, (d1 i X x r * d1 j V x r + d1 i V x r * d1 j X x r) =
        ∑ r, 2 * ((∑ i, v i * d1 i X x r) * ∑ j, v j * d1 j V x r) := by
      have s1 (r : Fin q) : 2 * ((∑ i, v i * d1 i X x r) * ∑ j, v j * d1 j V x r) =
          ∑ i, ∑ j, v i * v j * (d1 i X x r * d1 j V x r + d1 i V x r * d1 j X x r) := by
        have a : (∑ i, v i * d1 i X x r) * ∑ j, v j * d1 j V x r =
            ∑ i, ∑ j, v i * v j * (d1 i X x r * d1 j V x r) := by
          rw [Finset.sum_mul_sum]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        have b : (∑ j, v j * d1 j V x r) * ∑ i, v i * d1 i X x r =
            ∑ i, ∑ j, v i * v j * (d1 i V x r * d1 j X x r) := by
          rw [Finset.sum_mul_sum]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        rw [two_mul]
        nth_rewrite 2 [mul_comm]
        rw [a, b]
        simp_rw [← Finset.sum_add_distrib, ← mul_add]
      simp_rw [s1, Finset.mul_sum]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
    rw [e]
    exact Finset.sum_eq_zero fun r _ => by rw [hz r, zero_mul, mul_zero]
  rw [hsum] at hzero
  apply hv
  funext i
  exact pow_eq_zero_iff (two_ne_zero) |>.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).mp hzero i (mem_univ i))

theorem transfer {Y : R n → R q} {K L : Set (R n)} (hY : ContDiff ℝ ∞ Y)
    (hI : ∀ x ∈ L, Immersed Y x) (hK : IsCompact K) (hL : IsCompact L) (hs : K ⊆ interior L)
    (h : UniformCompactOpen (Psi2 (n := n) (q := q)) ValidTarget2 Y K L) :
    UniformCompactOpen (Omega2 (n := n) (q := q)) ValidTarget2 Y K L := by
  intro m r hr
  obtain ⟨s, ε, he, H⟩ := h m r hr
  have hYr (x : R n) : Reg Y x := Eventually.of_forall fun _ => hY.contDiffAt
  have hzr (x : R n) : Reg (0 : R n → Mat n) x := Eventually.of_forall fun _ => contDiffAt_const
  have h0 (x : R n) : change (record Y 0 x) = 0 := by
    have : record Y 0 x = ((fun i => d1 i Y x, fun i j => d2 i j Y x), ((0 : Mat n), 0)) := by
      refine Prod.ext rfl (Prod.ext rfl ?_)
      funext k
      exact d1_zero_fun k x
    rw [this, change_zero]
  obtain ⟨δ, hd, hc⟩ := control_comp (w₀ := record Y 0) regular2_open change_smooth hL
    (fun x _ => reg_record (hYr x) (hzr x))
    (fun x hx => ⟨hI x hx, by
      have : gramOf (record Y 0 x) + (record Y 0 x).2.1 = metric2 Y x := add_zero _
      rw [this]
      exact hI x hx⟩) s (half_pos he)
  refine ⟨s + 2, min (ε / 2) δ, lt_min (half_pos he) hd, ?_⟩
  intro X e hX hXY hes hev hoff hsm
  have her (x : R n) : Reg e x := Eventually.of_forall fun _ => hes.contDiffAt
  have he1 : ContDiff ℝ ∞ (fun x => (e x).1) := hes.fst
  have he1r (x : R n) : Reg (fun x => (e x).1) x := Eventually.of_forall fun _ => he1.contDiffAt
  have hsm1 (x : R n) : Control (s + 1) (fun x => (e x).1) x (min (ε / 2) δ) := by
    intro i hi
    have hh := (ContinuousLinearMap.fst ℝ (Mat n) (TenP n 4)).norm_iteratedFDeriv_comp_left
      (f := e) (x := x) (N := ∞) (n := i) hes.contDiffAt (by exact_mod_cast le_top)
    exact (hh.trans (mul_le_of_le_one_left (norm_nonneg _)
      (ContinuousLinearMap.norm_fst_le ..))).trans (hsm x i (by omega))
  let w : R n → Data n q := record X (fun x => (e x).1)
  have hw (x : R n) (hx : x ∈ L) : w x ∈ Regular2 n q ∧
      Control s (change ∘ w - change ∘ record Y 0) x (ε / 2) :=
    hc x hx (reg_record (hX x hx) (he1r x))
      ((control_record (hX x hx) (hYr x) (he1r x) (hXY x hx) (hsm1 x)).mono le_rfl
        (min_le_right _ _))
  let c : R n → TenP n 4 := change ∘ w
  have hc0 : change ∘ w - change ∘ record Y 0 = c := by
    funext x
    change change (w x) - change (record Y 0 x) = change (w x)
    rw [h0, sub_zero]
  have hoffc : Off K c := by
    intro x hx
    have e0 : (fun x => (e x).1) =ᶠ[𝓝 x] 0 := by
      filter_upwards [hoff.near hK.isClosed hx] with y hy
      rw [hy]
      rfl
    have : w x = ((fun i => d1 i X x, fun i j => d2 i j X x), ((0 : Mat n), 0)) := by
      refine Prod.ext rfl (Prod.ext e0.self_of_nhds ?_)
      funext k
      exact (d1_congr e0 k).trans (d1_zero_fun k x)
    change change (w x) = 0
    rw [this, change_zero]
  have hKL : K ⊆ L := hs.trans interior_subset
  have hcs : ContDiff ℝ ∞ c := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ K
    · exact (change_smooth.contDiffAt (regular2_open.mem_nhds (hw x (hKL hx)).1)).comp x
        (reg_record (hX x (hKL hx)) (he1r x)).atPt
    · exact contDiffAt_const.congr_of_eventuallyEq (hoffc.near hK.isClosed hx)
  have hcsm : Gromov.Nash.Small s c (ε / 2) := by
    intro x
    by_cases hx : x ∈ K
    · have := (hw x (hKL hx)).2
      rwa [hc0] at this
    · intro i _
      rw [((hoffc.near hK.isClosed hx).iteratedFDeriv ℝ i).self_of_nhds]
      simp only [iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
      positivity
  have hsymS (x : R n) (hx : x ∈ L) : ∀ k i j, slopeOf (w x) k i j = slopeOf (w x) k j i := by
    intro k i j
    exact Finset.sum_congr rfl fun r _ => by ring
  have hsymD (x : R n) : ∀ k i j, (w x).2.2 k i j = (w x).2.2 k j i := by
    intro k i j
    have hdiff : DifferentiableAt ℝ (fun x => (e x).1) x := he1.differentiable (by simp) x
    have a (i j : Fin n) : d1 k (fun x => (e x).1) x i j = d1 k (fun x => (e x).1 i j) x := by
      have b := (hasFDerivAt_pi'.mp (hasFDerivAt_pi'.mp hdiff.hasFDerivAt i) j).fderiv
      exact (congrArg (fun L : R n →L[ℝ] ℝ => L (basisVector k)) b).symm
    change d1 k (fun x => (e x).1) x i j = d1 k (fun x => (e x).1) x j i
    rw [a, a]
    exact congrArg (fun f => d1 k f x) (funext fun y => (hev y).1 i j)
  have hcv (x : R n) : IsSymTen (c x) := by
    by_cases hx : x ∈ K
    · have hL' := hKL hx
      have s1 := three_correction_symm (G := gramOf (w x)) (D := slopeOf (w x))
        (fun i j => metric2_comm X x i j) (hsymS x hL')
      have s2 := three_correction_symm (G := gramOf (w x) + (w x).2.1)
        (D := slopeOf (w x) + (w x).2.2)
        (fun i j => congrArg₂ (· + ·) (metric2_comm X x i j) ((hev x).1 i j))
        (fun k i j => congrArg₂ (· + ·) (hsymS x hL' k i j) (hsymD x k i j))
      intro σ I
      exact congrArg₂ (· - ·) (s2 σ I) (s1 σ I)
    · rw [hoffc x hx]
      intro σ I
      rfl
  let e' : R n → Target2 n := fun x => ((e x).1, (e x).2 + c x)
  have hzero2 : ContDiff ℝ ∞ (fun x => ((0 : Mat n), c x)) := contDiff_const.prodMk hcs
  have hee : e' = e + fun x => ((0 : Mat n), c x) := by
    funext x
    exact Prod.ext (add_zero _).symm rfl
  obtain ⟨u, hu, huL, hus, heq⟩ := H (X := X) (e := e') hX
    (fun x hx => (hXY x hx).mono (by omega) ((min_le_left _ _).trans (by linarith)))
    (by rw [hee]; exact hes.add hzero2)
    (fun x => ⟨(hev x).1, fun σ I => congrArg₂ (· + ·) ((hev x).2 σ I) (hcv x σ I)⟩)
    (fun x hx => by
      change ((e x).1, (e x).2 + c x) = 0
      rw [hoff x hx, hoffc x hx]
      exact Prod.ext rfl (add_zero _))
    (by
      intro x
      rw [hee]
      have h2 : Control s (fun x => ((0 : Mat n), c x)) x (ε / 2) :=
        control_prodMk (Eventually.of_forall fun _ => contDiffAt_const)
          (Eventually.of_forall fun _ => hcs.contDiffAt)
          (by
            intro i _
            rw [show (fun _ : R n => (0 : Mat n)) = 0 from rfl]
            simp only [iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
            positivity) (hcsm x)
      exact (((hsm x).mono (by omega) (min_le_left _ _)).add h2 hes.contDiffAt
        hzero2.contDiffAt).mono le_rfl (by linarith))
  refine ⟨u, hu, huL, hus, ?_⟩
  have hmet : metric2 (X + u) = metric2 X + fun x => (e x).1 := by
    funext x
    exact congrArg Prod.fst (congrFun heq x)
  have hext (x : R n) : extrinsic4 (X + u) x = extrinsic4 X x + ((e x).2 + c x) :=
    congrArg Prod.snd (congrFun heq x)
  funext x
  by_cases hx : x ∈ L
  · have hXx := hX x hx
    have hux : Reg u x := Eventually.of_forall fun _ => hu.contDiffAt
    have hXu : Reg (X + u) x := hXx.add hux
    obtain ⟨g1, g2⟩ := (hw x hx).1
    have hi1 : Immersed X x := g1
    have hi2 : Immersed (X + u) x := by
      unfold Immersed
      rw [congrFun hmet x]
      exact g2
    have hD : (fun k => d1 k (metric2 (X + u)) x) =
        (fun k => d1 k (metric2 X) x) + fun k => d1 k (fun x => (e x).1) x := by
      funext k
      rw [hmet]
      exact d1_add ((reg_metric2 hXx).atPt.differentiableAt (by simp))
        (he1.differentiable (by simp) x) k
    refine Prod.ext (congrFun hmet x) ?_
    change curvature4 (X + u) x = curvature4 X x + (e x).2
    rw [curvature4_eq hXu hi2, curvature4_eq hXx hi1, hext, hD, congrFun hmet x]
    have hcx : c x = three (HigherIsometric.Normal.correction (metric2 X x + (e x).1)
        ((fun k => d1 k (metric2 X) x) + fun k => d1 k (fun x => (e x).1) x)) -
        three (HigherIsometric.Normal.correction (metric2 X x) (fun k => d1 k (metric2 X) x)) := by
      change change (w x) = _
      unfold change
      rw [slopeOf_record hXx]
      rfl
    rw [hcx]
    simp only [Pi.add_apply]
    abel
  · have hu0 : u =ᶠ[𝓝 x] 0 := huL.near hL.isClosed hx
    have hXu : X + u =ᶠ[𝓝 x] X := by
      filter_upwards [hu0] with y hy
      change X y + u y = X y
      rw [hy]
      exact add_zero _
    have hex : e x = 0 := hoff x fun hk => hx (hKL hk)
    have h1 (i : Fin n) : d1 i (X + u) x = d1 i X x := d1_congr hXu i
    have h2 (i j : Fin n) : d2 i j (X + u) x = d2 i j X x := d2_congr hXu i j
    change Omega2 (X + u) x = Omega2 X x + e x
    rw [hex, add_zero]
    have hg : metric2 (X + u) x = metric2 X x := by
      funext i j
      simp only [metric2, h1]
    have hsf (i j : Fin n) : secondForm (X + u) x i j = secondForm X x i j := by
      funext r
      simp only [secondForm, coefficient, tangential, hg, h1, h2]
    refine Prod.ext hg ?_
    funext I
    simp only [Omega2, curvature4, three, normalGram, hsf]

theorem curvature_openness (hn : 0 < n) (hq : qThreshold n < q) :
    ∃ U : Set (R n → R q), StrongGeneric n q U ∧
      ∀ X ∈ U, (∀ x, LinearIndependent ℝ (fun i => d1 i X x)) ∧
        ∀ K L : Set (R n), IsCompact K → IsCompact L → K ⊆ interior L →
          UniformCompactOpen (Omega2 (n := n) (q := q)) ValidTarget2 X K L := by
  obtain ⟨d, M, U, hU, h⟩ := Axis.all_points hn hq
  refine ⟨U, hU, fun X hX => ?_⟩
  have hs : ContDiff ℝ ∞ X := hU.1 X hX
  have hi (x : R n) : Immersed X x := immersed_of_machine M
    (Eventually.of_forall fun _ => hs.contDiffAt) ((h X hX).1 x)
  exact ⟨fun x => (immersed_iff X x).mp (hi x), fun K L hK hL hKL =>
    transfer hs (fun x _ => hi x) hK hL hKL ((h X hX).2 K L hK hL hKL)⟩

end HigherOrderPDE.HigherIsometric.Normal
end
