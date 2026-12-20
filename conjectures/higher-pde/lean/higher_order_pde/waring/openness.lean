module

public import higher_order_pde.waring.seed
public import higher_order_pde.engine.jet_estimates
public import higher_order_pde.engine.generalized_nash
public import higher_order_pde.monge_ampere.identities

@[expose] public section

/-! Smooth local openness for the Differential Waring operator
`Φ_p(f) = ∑_{a=1}^q (df^a)^{⊗p}` (Gromov Items 13–15, p. 9 & Item 53, p. 48)
at the sharp Gromov threshold `q > s_{n,p} = C(n + p - 1, p)`:
1. Instantiates `waringOp n p q : NonlinearOp n q 1 (TenP n p)` using `prod_add_split`
   and `JetEstimates`.
2. Compiles any universal polynomial multiplier `b ∈ idealWaring n p q` into a
   `GenMachine (waringOp n p q) d`.
3. Proves sharp smooth local openness for `p = 3` (`waring_p3_openness`) and for all
   general `p ≥ 3` (`waring_general_openness`) — in fact for every `p ≥ 2` and `n ≥ 1`! -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators
open Filter Topology Set Metric
open Gromov.Targets Gromov.Nash Gromov.Jets Gromov.Jets.RealChart Gromov.Universal
open HigherOrderPDE HigherOrderPDE.Engine HigherOrderPDE.MongeAmpere

namespace HigherOrderPDE.Waring

section TenPSymmetry

variable {n p q : ℕ}

lemma phiP_isSymTen (f : R n → R q) (x : R n) : IsSymTen (PhiP p f x) := by
  intro σ I
  unfold PhiP
  refine Finset.sum_congr rfl fun a _ => ?_
  exact Equiv.prod_comp σ fun m => d1 (I m) f x a

lemma linPhiP_isSymTen (f u : R n → R q) (x : R n) : IsSymTen (linPhiP p f u x) := by
  intro σ I
  unfold linPhiP
  refine Finset.sum_congr rfl fun a _ => ?_
  conv_lhs => rw [← Equiv.sum_comp σ.symm]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : (I ∘ σ) (σ.symm k) = I k := by simp
  rw [hk]
  congr 1
  have herase : Finset.univ.erase (σ.symm k) = (Finset.univ.erase k).map σ.symm.toEmbedding := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map, Equiv.toEmbedding_apply]
    constructor
    · intro hne
      exact ⟨σ j, fun h => hne (by rw [← h, Equiv.symm_apply_apply]), Equiv.symm_apply_apply σ j⟩
    · rintro ⟨m, hm, rfl⟩
      exact fun h => hm (σ.symm.injective h)
  rw [herase, Finset.prod_map]
  refine Finset.prod_congr rfl fun m _ => by simp

/-- Two tuples with the same unordered symmetric slot differ by a permutation of `Fin p`. -/
lemma exists_perm_of_symOfTuple_eq {I J : Fin p → Fin n} (h : symOfTuple I = symOfTuple J) :
    ∃ σ : Equiv.Perm (Fin p), I ∘ σ = J := by
  have hperm : (List.ofFn I).Perm (List.ofFn J) :=
    Multiset.coe_eq_coe.mp (congrArg Subtype.val h)
  have hbij : ∀ x : Fin n,
      (Finset.univ.filter fun k : Fin p => I k = x).card =
      (Finset.univ.filter fun k : Fin p => J k = x).card := by
    intro x
    have hc := hperm.count_eq x
    rw [List.count_ofFn, List.count_ofFn] at hc
    simpa [eq_comm] using hc
  have hex : ∀ x : Fin n, Nonempty
      ({k : Fin p // J k = x} ≃ {k : Fin p // I k = x}) := fun x => by
    refine ⟨Fintype.equivOfCardEq ?_⟩
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact (hbij x).symm
  let e : ∀ x : Fin n, {k : Fin p // J k = x} ≃ {k : Fin p // I k = x} := fun x => (hex x).some
  let σ : Equiv.Perm (Fin p) :=
    ((Equiv.sigmaFiberEquiv J).symm.trans (Equiv.sigmaCongrRight e)).trans (Equiv.sigmaFiberEquiv I)
  refine ⟨σ, funext fun k => ?_⟩
  exact (e (J k) ⟨k, rfl⟩).property

/-- Coordinate projection of `TenP n p` onto a symmetric slot `t : SymSlotP n p`. -/
def slotP (t : SymSlotP n p) : TenP n p →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (repT t)

lemma slotP_separates (u v : TenP n p) (hu : IsSymTen u) (hv : IsSymTen v)
    (h : ∀ t : SymSlotP n p, slotP t u = slotP t v) : u = v := by
  funext I
  let t := symOfTuple I
  obtain ⟨σ, hσ⟩ := exists_perm_of_symOfTuple_eq (symOfTuple_repT t)
  rw [← hσ, hu σ (repT t), hv σ (repT t)]
  exact h t

end TenPSymmetry

section NonlinearOperator

variable {n p q m j : ℕ}

lemma reg_phiP {X : R n → R q} {x : R n} (hX : Reg X x) : Reg (PhiP p X) x :=
  reg_pi fun I => reg_finset_sum Finset.univ fun a _ =>
    reg_finset_prod Finset.univ fun r _ => reg_coord (reg_d1 hX (I r)) a

lemma reg_linPhiP {X V : R n → R q} {x : R n} (hX : Reg X x) (hV : Reg V x) :
    Reg (linPhiP p X V) x :=
  reg_pi fun I => reg_finset_sum Finset.univ fun a _ =>
    reg_finset_sum Finset.univ fun k _ =>
      reg_mul_real (reg_coord (reg_d1 hV (I k)) a)
        (reg_finset_prod (Finset.univ.erase k) fun r _ => reg_coord (reg_d1 hX (I r)) a)

lemma growth_phiP {X : R n → R q} {x : R n} {B t : ℝ} (hX : Reg X x) (ht : 1 ≤ t)
    (hB : Growth (m + 1) j X x B t) :
    Growth m j (PhiP p X) x ((q : ℝ) * ((2 ^ (m + j)) ^ p * B ^ p)) t := by
  have hB0 : 0 ≤ B := hB.low.nonneg
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  have hM0 : 0 ≤ (q : ℝ) * ((2 ^ (m + j)) ^ p * B ^ p) := by positivity
  refine growth_pi (reg_phiP hX) hM0 ht0 fun I => ?_
  have hsum := growth_finset_sum (B := (2 ^ (m + j)) ^ p * B ^ p)
    (Finset.univ : Finset (Fin q))
    (fun a _ => reg_finset_prod Finset.univ fun r _ => reg_coord (reg_d1 hX (I r)) a)
    (by positivity) ht0
    (fun a _ => by
      have hp := growth_finset_prod (Finset.univ : Finset (Fin p))
        (fun r _ => reg_coord (reg_d1 hX (I r)) a) (fun _ => B) (fun _ _ => hB0) ht
        (fun r _ => growth_coord (reg_d1 hX (I r)) (growth_d1 hX hB (I r)) a)
      simpa [Finset.card_fin, Finset.prod_const] using hp)
  simpa [PhiP, Finset.card_fin] using hsum

lemma control_linPhiP {X V : R n → R q} {x : R n} {B D : ℝ}
    (hX : Reg X x) (hV : Reg V x)
    (hB : Control (m + 1) X x B) (hD : Control (m + 1) V x D) :
    Control m (linPhiP p X V) x
      ((q : ℝ) * ((p : ℝ) * (2 ^ m * D * ((2 ^ m) ^ (p - 1) * B ^ (p - 1))))) := by
  have hB0 : 0 ≤ B := hB.nonneg
  have hD0 : 0 ≤ D := hD.nonneg
  let K : ℝ := 2 ^ m * D * ((2 ^ m) ^ (p - 1) * B ^ (p - 1))
  have hK0 : 0 ≤ K := by positivity
  have hM0 : 0 ≤ (q : ℝ) * ((p : ℝ) * K) := by positivity
  refine control_pi (reg_linPhiP hX hV) hM0 fun I => ?_
  have houter := control_finset_sum (B := (p : ℝ) * K) (Finset.univ : Finset (Fin q))
    (fun a _ => reg_finset_sum Finset.univ fun k _ =>
      reg_mul_real (reg_coord (reg_d1 hV (I k)) a)
        (reg_finset_prod (Finset.univ.erase k) fun r _ => reg_coord (reg_d1 hX (I r)) a))
    (by positivity)
    (fun a _ => by
      have hinner := control_finset_sum (B := K) (Finset.univ : Finset (Fin p))
        (fun k _ => reg_mul_real (reg_coord (reg_d1 hV (I k)) a)
          (reg_finset_prod (Finset.univ.erase k) fun r _ => reg_coord (reg_d1 hX (I r)) a))
        hK0
        (fun k _ => by
          have hpr := control_finset_prod (Finset.univ.erase k)
            (fun r _ => reg_coord (reg_d1 hX (I r)) a) (fun _ => B) (fun _ _ => hB0)
            (fun r _ => control_coord (reg_d1 hX (I r)) (control_d1 hX hB (I r)) a)
          have hcard : (Finset.univ.erase k : Finset (Fin p)).card = p - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin]
          rw [hcard, Finset.prod_const, hcard] at hpr
          exact control_mul_real (reg_coord (reg_d1 hV (I k)) a)
            (reg_finset_prod (Finset.univ.erase k) fun r _ => reg_coord (reg_d1 hX (I r)) a)
            (control_coord (reg_d1 hV (I k)) (control_d1 hV hD (I k)) a) hpr)
      simpa [Finset.card_fin] using hinner)
  simpa [linPhiP, Finset.card_fin] using houter

/-- Higher-order remainder `remPhiP p X Y` in `PhiP p (X + Y) = PhiP p X + linPhiP p X Y + remPhiP p X Y`. -/
def remPhiP (p : ℕ) (X Y : R n → R q) (y : R n) : TenP n p :=
  fun I => ∑ a : Fin q,
    ∑ t ∈ (Finset.univ : Finset (Fin p)).powerset.filter (fun t => 2 ≤ t.card),
      (∏ r ∈ t, d1 (I r) Y y a) * (∏ r ∈ Finset.univ \ t, d1 (I r) X y a)

lemma reg_remPhiP {X Y : R n → R q} {x : R n} (hX : Reg X x) (hY : Reg Y x) :
    Reg (remPhiP p X Y) x :=
  reg_pi fun I => reg_finset_sum Finset.univ fun a _ =>
    reg_finset_sum _ fun t _ =>
      reg_mul_real
        (reg_finset_prod t fun r _ => reg_coord (reg_d1 hY (I r)) a)
        (reg_finset_prod (Finset.univ \ t) fun r _ => reg_coord (reg_d1 hX (I r)) a)

lemma control_remPhiP {X Y : R n → R q} {x : R n} {B C : ℝ}
    (hX : Reg X x) (hY : Reg Y x)
    (hB : Control (m + 1) X x B) (hC : Control (m + 1) Y x C) (hC1 : C ≤ 1) :
    Control m (remPhiP p X Y) x
      ((q : ℝ) * (((2 ^ p : ℕ) : ℝ) * (2 ^ m * ((2 ^ m) ^ p * (max B 1) ^ p) * C ^ 2))) := by
  have hB0 : 0 ≤ B := hB.nonneg
  have hC0 : 0 ≤ C := hC.nonneg
  have hB1 : 1 ≤ max B 1 := le_max_right B 1
  have hBM : B ≤ max B 1 := le_max_left B 1
  let K : ℝ := 2 ^ m * ((2 ^ m) ^ p * (max B 1) ^ p) * C ^ 2
  have hK0 : 0 ≤ K := by positivity
  have hM0 : 0 ≤ (q : ℝ) * (((2 ^ p : ℕ) : ℝ) * K) := by positivity
  refine control_pi (reg_remPhiP hX hY) hM0 fun I => ?_
  let F := (Finset.univ : Finset (Fin p)).powerset.filter (fun t => 2 ≤ t.card)
  have hFcard : (F.card : ℝ) ≤ ((2 ^ p : ℕ) : ℝ) := by
    have h1 : F.card ≤ (Finset.univ : Finset (Fin p)).powerset.card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    rw [Finset.card_powerset, Finset.card_fin] at h1
    exact_mod_cast h1
  have houter := control_finset_sum (B := ((2 ^ p : ℕ) : ℝ) * K) (Finset.univ : Finset (Fin q))
    (fun a _ => reg_finset_sum F fun t _ =>
      reg_mul_real
        (reg_finset_prod t fun r _ => reg_coord (reg_d1 hY (I r)) a)
        (reg_finset_prod (Finset.univ \ t) fun r _ => reg_coord (reg_d1 hX (I r)) a))
    (by positivity)
    (fun a _ => by
      have hinner := control_finset_sum (B := K) F
        (fun t _ => reg_mul_real
          (reg_finset_prod t fun r _ => reg_coord (reg_d1 hY (I r)) a)
          (reg_finset_prod (Finset.univ \ t) fun r _ => reg_coord (reg_d1 hX (I r)) a))
        hK0
        (fun t ht => by
          have ht2 : 2 ≤ t.card := (Finset.mem_filter.mp ht).2
          have htp : t.card ≤ p := by simpa using Finset.card_le_univ t
          have hcard_sdiff : (Finset.univ \ t).card = p - t.card := by
            rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_fin]
          have hcY := control_finset_prod t (fun r _ => reg_coord (reg_d1 hY (I r)) a)
            (fun _ => C) (fun _ _ => hC0)
            (fun r _ => control_coord (reg_d1 hY (I r)) (control_d1 hY hC (I r)) a)
          rw [Finset.prod_const] at hcY
          have hcX := control_finset_prod (Finset.univ \ t) (fun r _ => reg_coord (reg_d1 hX (I r)) a)
            (fun _ => B) (fun _ _ => hB0)
            (fun r _ => control_coord (reg_d1 hX (I r)) (control_d1 hX hB (I r)) a)
          rw [Finset.prod_const, hcard_sdiff] at hcX
          have hmul := control_mul_real
            (reg_finset_prod t fun r _ => reg_coord (reg_d1 hY (I r)) a)
            (reg_finset_prod (Finset.univ \ t) fun r _ => reg_coord (reg_d1 hX (I r)) a)
            hcY hcX
          refine hmul.mono le_rfl ?_
          have hCpow : C ^ t.card ≤ C ^ 2 := pow_le_pow_of_le_one hC0 hC1 ht2
          have hBpow : B ^ (p - t.card) ≤ (max B 1) ^ p := by
            calc B ^ (p - t.card) ≤ (max B 1) ^ (p - t.card) :=
                  pow_le_pow_left₀ hB0 hBM _
              _ ≤ (max B 1) ^ p := pow_le_pow_right₀ hB1 (Nat.sub_le p t.card)
          have h2pow : (2 ^ m : ℝ) ^ t.card * (2 ^ m : ℝ) ^ (p - t.card) = (2 ^ m : ℝ) ^ p := by
            rw [← pow_add, Nat.add_sub_of_le htp]
          calc 2 ^ m * ((2 ^ m) ^ t.card * C ^ t.card) * ((2 ^ m) ^ (p - t.card) * B ^ (p - t.card))
              = 2 ^ m * (((2 ^ m) ^ t.card * (2 ^ m) ^ (p - t.card)) * B ^ (p - t.card)) * C ^ t.card := by
                ring
            _ = 2 ^ m * ((2 ^ m) ^ p * B ^ (p - t.card)) * C ^ t.card := by rw [h2pow]
            _ ≤ K := by dsimp only [K]; gcongr)
      refine hinner.mono le_rfl ?_
      exact mul_le_mul_of_nonneg_right hFcard hK0)
  simpa [remPhiP, F, K, Finset.card_fin] using houter

/-- The Differential Waring operator `Φ_p` packaged as a `NonlinearOp n q 1 (TenP n p)`. -/
def waringOp (n p q : ℕ) : NonlinearOp n q 1 (TenP n p) where
  phi := PhiP p
  variation := linPhiP p
  Valid := IsSymTen
  valid_sub := fun ha hb σ I => by simp only [Pi.sub_apply, ha σ I, hb σ I]
  valid_add := fun ha hb σ I => by simp only [Pi.add_apply, ha σ I, hb σ I]
  valid_phi := fun _ => phiP_isSymTen _ _
  reg_phi := fun hX => reg_phiP hX
  local_phi := fun {X Y x} hXY => by
    funext I
    unfold PhiP
    refine Finset.sum_congr rfl fun a _ => Finset.prod_congr rfl fun r _ => ?_
    rw [d1_congr hXY (I r)]
  growth_phi := fun k j B hB => by
    have hB0 : 0 ≤ B := zero_le_one.trans hB
    refine ⟨(q : ℝ) * ((2 ^ (k + j)) ^ p * B ^ p), by positivity, ?_⟩
    intro X x t hX ht hg
    exact growth_phiP hX ht hg
  step_bound := fun k B hB => by
    let M1 : ℝ := (q : ℝ) * ((p : ℝ) * (2 ^ k * ((2 ^ k) ^ (p - 1) * B ^ (p - 1))))
    let M2 : ℝ := (q : ℝ) * (((2 ^ p : ℕ) : ℝ) * (2 ^ k * ((2 ^ k) ^ p * (max B 1) ^ p)))
    let M : ℝ := max M1 M2
    refine ⟨M, le_trans (by positivity) (le_max_left M1 M2), ?_⟩
    intro X Y V h x C D hX hY hV heq hXB hYC hC1 hVD
    have hC0 : 0 ≤ C := hYC.nonneg
    have hD0 : 0 ≤ D := hVD.nonneg
    have hstep : h - PhiP p (X + Y) =ᶠ[𝓝 x] linPhiP p X (V - Y) - remPhiP p X Y := by
      filter_upwards [hX, hY, hV, heq] with y hx hy hv hxy
      have hdX : DifferentiableAt ℝ X y := hx.differentiableAt (by simp)
      have hdY : DifferentiableAt ℝ Y y := hy.differentiableAt (by simp)
      have hdV : DifferentiableAt ℝ V y := hv.differentiableAt (by simp)
      funext I
      have hxyI := congrFun hxy I
      change linPhiP p X V y I = h y I - PhiP p X y I at hxyI
      have hlin_sub : linPhiP p X (V - Y) y I = linPhiP p X V y I - linPhiP p X Y y I := by
        unfold linPhiP
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [d1_sub hdV hdY, Pi.sub_apply]
        ring
      have hexp : PhiP p (X + Y) y I = PhiP p X y I + linPhiP p X Y y I + remPhiP p X Y y I := by
        unfold PhiP linPhiP remPhiP
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hadd : (∏ r : Fin p, d1 (I r) (X + Y) y a) =
            ∏ r : Fin p, (d1 (I r) X y a + d1 (I r) Y y a) :=
          Finset.prod_congr rfl fun r _ => by rw [d1_add hdX hdY, Pi.add_apply]
        rw [hadd, prod_add_split]
      change h y I - PhiP p (X + Y) y I = linPhiP p X (V - Y) y I - remPhiP p X Y y I
      rw [hexp, hlin_sub, hxyI]
      ring
    have h1 := control_linPhiP (p := p) hX (hV.sub hY) hXB hVD
    have h2 := control_remPhiP (p := p) hX hY hXB hYC hC1
    have hsub := h1.sub h2 (reg_linPhiP hX (hV.sub hY)).atPt (reg_remPhiP hX hY).atPt
    refine (hsub.congr hstep.symm).mono le_rfl ?_
    have h1' : (q : ℝ) * ((p : ℝ) * (2 ^ k * D * ((2 ^ k) ^ (p - 1) * B ^ (p - 1)))) = M1 * D := by
      dsimp only [M1]; ring
    have h2' : (q : ℝ) * (((2 ^ p : ℕ) : ℝ) * (2 ^ k * ((2 ^ k) ^ p * (max B 1) ^ p) * C ^ 2)) =
        M2 * C ^ 2 := by
      dsimp only [M2]; ring
    rw [h1', h2']
    have hm1 : M1 * D ≤ M * D := mul_le_mul_of_nonneg_right (le_max_left M1 M2) hD0
    have hm2 : M2 * C ^ 2 ≤ M * C ^ 2 := mul_le_mul_of_nonneg_right (le_max_right M1 M2) (sq_nonneg C)
    linarith
  limit_phi := fun {X u u_lim x} hX hu hulim htend => by
    have hd1_tend (a : Fin q) (l : Fin n) :
        Tendsto (fun i => d1 l (X + u i) x a) atTop (𝓝 (d1 l (X + u_lim) x a)) := by
      have hf1 := htend 1 le_rfl
      have hconv : Tendsto (fun i => iteratedFDeriv ℝ 1 (u i) x ![basisVector l] a) atTop
          (𝓝 (iteratedFDeriv ℝ 1 u_lim x ![basisVector l] a)) :=
        ((continuous_apply a).comp (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => R n) (R q)
          ![basisVector l]).continuous).continuousAt.tendsto.comp hf1
      have heq (v : R n → R q) (hv : ContDiff ℝ ∞ v) :
          d1 l (X + v) x a = d1 l X x a + iteratedFDeriv ℝ 1 v x ![basisVector l] a := by
        rw [d1_add (hX.atPt.differentiableAt (by simp)) (hv.contDiffAt.differentiableAt (by simp)),
          Pi.add_apply]
        congr 1
        unfold d1
        rw [iteratedFDeriv_one_apply]
        rfl
      simp_rw [fun i => heq (u i) (hu i), heq u_lim hulim]
      exact tendsto_const_nhds.add hconv
    rw [tendsto_pi_nhds]
    intro I
    unfold PhiP
    have hprod_tend (a : Fin q) :
        Tendsto (fun i => ∏ r : Fin p, d1 (I r) (X + u i) x a) atTop
          (𝓝 (∏ r : Fin p, d1 (I r) (X + u_lim) x a)) := by
      induction (Finset.univ : Finset (Fin p)) using Finset.cons_induction with
      | empty => simp
      | cons r s hr ih =>
        simp only [Finset.prod_cons]
        exact (hd1_tend a (I r)).mul ih
    induction (Finset.univ : Finset (Fin q)) using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      simp only [Finset.sum_cons]
      exact (hprod_tend a).add ih

end NonlinearOperator

section MachineAndOpenness

variable {n p q : ℕ}

/-- Build a `GenMachine (waringOp n p q) d` directly from any polynomial multiplier `b ∈ idealWaring n p q`. -/
theorem waring_machine_of_multiplier {b : RingX n q} (hb : b ∈ idealWaring n p q) :
    ∃ (d : ℕ) (S : GenMachine (waringOp n p q) d),
      Expr.weight b ≤ d ∧ S.domain = {z : Tower n d (R q) | denom b d z ≠ 0} := by
  obtain ⟨A, hA⟩ := of_multiplierT hb
  let d := ExprT.budgetT A b
  refine ⟨d, machineOfPlanT (waringOp n p q) slotP (F_Waring n p q) A b d le_rfl hA
    slotP_separates (fun _ _ => linPhiP_isSymTen _ _ _) ?_, le_max_left _ _, rfl⟩
  intro O hO pt X V hX hV
  let P := Expr.fieldModel hO (fields hO pt hX)
  refine ⟨linWaring_op P p, fun s h a => adjT_F_Waring P s h a, fun s => ?_⟩
  have hev_U (a : Fin q) (i : Fin n) : (P.ev (U a i)).val pt = d1 i X pt.val a :=
    (model_U hO (underlying (fields hO pt hX)) (fun r => (fields hO pt hX r).property) a i pt).trans
      (partial_eq hO pt pt hX i a)
  have hev_D (a : Fin q) (i : Fin n) : (P.D i (fields hO pt hV a)).val pt = d1 i V pt.val a :=
    partial_eq hO pt pt hV i a
  have hfn_sum {ι : Type} (T : Finset ι) (g : ι → Fn pt) :
      ((∑ x ∈ T, g x : Fn pt) : O → ℝ) pt = ∑ x ∈ T, ((g x : Fn pt) : O → ℝ) pt := by
    induction T using Finset.cons_induction with
    | empty => rfl
    | cons x t hx ih => rw [Finset.sum_cons, Finset.sum_cons, Subalgebra.coe_add, Pi.add_apply, ih]
  have hfn_prod {ι : Type} (T : Finset ι) (g : ι → Fn pt) :
      ((∏ x ∈ T, g x : Fn pt) : O → ℝ) pt = ∏ x ∈ T, ((g x : Fn pt) : O → ℝ) pt := by
    induction T using Finset.cons_induction with
    | empty => rfl
    | cons x t hx ih => rw [Finset.prod_cons, Finset.prod_cons, Subalgebra.coe_mul, Pi.mul_apply, ih]
  change ((∑ a : Fin q, ∑ r : Fin p,
    P.D (repT s r) (fields hO pt hV a) *
      ∏ m ∈ Finset.univ.erase r, P.ev (U a (repT s m)) : Fn pt) : O → ℝ) pt =
    linPhiP p X V pt.val (repT s)
  rw [hfn_sum]
  unfold linPhiP
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hfn_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Subalgebra.coe_mul, Pi.mul_apply, hfn_prod, hev_D]
  congr 1
  exact Finset.prod_congr rfl fun m _ => hev_U a (repT s m)

/-- **Main Differential Waring Sharp Threshold & Smooth Local Openness Theorem**
(Gromov Items 13–15, p. 9 & Item 53, p. 48):
for EVERY `n ≥ 1`, EVERY `p ≥ 2` (in particular `p = 3` and general `p ≥ 3`), EVERY
`q > s_{n,p} = C(n + p - 1, p)`, and EVERY point `x₀ ∈ ℝ^n`:
1. There is a strong Whitney open-dense set `U ⊆ C^∞(ℝ^n, ℝ^q)` and a single finite-order
   linear differential right inverse `GenMachine (waringOp n p q) d`.
2. For EVERY `X ∈ U`, there is a compact neighborhood `L` of `x₀` (`x₀ ∈ interior L`) on which
   `Φ_p` is uniformly compactly open (`UniformCompactOpen (PhiP p) IsSymTen X K L`) for EVERY
   compact `K ⊆ interior L`! -/
theorem waring_general_openness {n p q : ℕ} (hn : 0 < n) (hp : 2 ≤ p) (hq : symDim n p < q)
    (x₀ : R n) :
    ∃ (d : ℕ) (S : GenMachine (waringOp n p q) d) (U : Set (R n → R q)),
      StrongGeneric n q U ∧
      ∀ X ∈ U,
        ∃ L : Set (R n), IsCompact L ∧ x₀ ∈ interior L ∧
          (∀ x ∈ L, jet d X x ∈ S.domain) ∧
          ∀ K : Set (R n), IsCompact K → K ⊆ interior L →
            UniformCompactOpen (PhiP p (n := n) (q := q)) IsSymTen X K L := by
  obtain ⟨b, hb_mem, hb_ne⟩ := waring_universal_seed hn hp hq
  obtain ⟨d, S, hd_w, hdom_eq⟩ := waring_machine_of_multiplier hb_mem
  let U : Set (R n → R q) := {X | ContDiff ℝ ∞ X ∧ denom b d (jet d X x₀) ≠ 0}
  refine ⟨d, S, U, strongGeneric_nonzero_at hb_ne hd_w x₀, ?_⟩
  intro X ⟨hsm, hne⟩
  have hcont : ContinuousAt (fun x => jet d X x) x₀ := (jet_smooth hsm.contDiffAt d).continuousAt
  have hnhds : (fun x => jet d X x) ⁻¹' S.domain ∈ 𝓝 x₀ :=
    hcont (S.isOpen.mem_nhds (by rw [hdom_eq]; exact hne))
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  let L : Set (R n) := Metric.closedBall x₀ (ρ / 2)
  have hLcomp : IsCompact L := isCompact_closedBall x₀ (ρ / 2)
  have hx₀L : x₀ ∈ interior L := by
    apply interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball
    exact Metric.mem_ball_self (by positivity)
  have hLdom : ∀ x ∈ L, jet d X x ∈ S.domain := fun x hx =>
    hball (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hx) (by linarith)))
  refine ⟨L, hLcomp, hx₀L, hLdom, fun K hK hKL => ?_⟩
  exact uniformCompactOpen_of_machine S hK hLcomp hKL (fun x _ => Reg.of_global hsm) hLdom

/-- Explicit `p = 3` sharp smooth local openness theorem (`q > s_{n,3} = C(n + 2, 3)`). -/
theorem waring_p3_openness {n q : ℕ} (hn : 0 < n) (hq : symDim n 3 < q) (x₀ : R n) :
    ∃ (d : ℕ) (S : GenMachine (waringOp n 3 q) d) (U : Set (R n → R q)),
      StrongGeneric n q U ∧
      ∀ X ∈ U,
        ∃ L : Set (R n), IsCompact L ∧ x₀ ∈ interior L ∧
          (∀ x ∈ L, jet d X x ∈ S.domain) ∧
          ∀ K : Set (R n), IsCompact K → K ⊆ interior L →
            UniformCompactOpen (PhiP 3 (n := n) (q := q)) IsSymTen X K L :=
  waring_general_openness hn (by decide) hq x₀

end MachineAndOpenness

end HigherOrderPDE.Waring
end
