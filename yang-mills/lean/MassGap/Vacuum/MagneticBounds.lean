module

public import MassGap.Vacuum.Frame
public import Mathlib.Algebra.MvPolynomial.PDeriv

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Set Real Filter Topology BigOperators
open YMMassGap.Vacuum.Magnetic

namespace YMMassGap.Vacuum.Magnetic

section LocalizedRepair

variable {ι A : Type} [Fintype ι] [DecidableEq ι] [CommRing A] [Algebra ℝ A]
  (C : Core ι A)

def Core.localContact (i : ι) (S : Finset ι) : ℝ :=
  ∑ j ∈ S, C.avg (C.X j (C.score i) * C.X j (C.score i))

def Core.farContact (i : ι) (S : Finset ι) : ℝ :=
  ∑ j ∈ Sᶜ, C.avg (C.X j (C.score i) * C.X j (C.score i))

def Core.localStiff (i : ι) (S : Finset ι) : ℝ :=
  ∑ j ∈ S, C.avg (C.X j (C.force i) * C.X j (C.force i))

def Core.localPower (i : ι) (S : Finset ι) : ℝ :=
  ∑ j ∈ S, C.avg (C.X j (C.force i) * C.X j (C.score i))

def Core.localCoupling (f : A) (i : ι) (S : Finset ι) : ℝ :=
  ∑ j ∈ S, C.avg (C.X i f * (C.X j (C.force i) * C.X j f))

def Core.localQuartic (f : A) (i : ι) (S : Finset ι) : ℝ :=
  ∑ j ∈ S, C.avg (C.X i f * (C.X i f * (C.X j f * C.X j f)))

def Core.farQuartic (f : A) (i : ι) (S : Finset ι) : ℝ :=
  ∑ j ∈ Sᶜ, C.avg (C.X i f * (C.X i f * (C.X j f * C.X j f)))

def Core.localMixed (f : A) (i : ι) (S : Finset ι) : ℝ :=
  ∑ j ∈ S, C.avg (C.X i f * (C.X j (C.score i) * C.X j f))

def Core.farMixed (f : A) (i : ι) (S : Finset ι) : ℝ :=
  ∑ j ∈ Sᶜ, C.avg (C.X i f * (C.X j (C.score i) * C.X j f))

def Core.localDefect (i : ι) (S : Finset ι) : ℝ :=
  C.localStiff i S * C.localContact i S - C.localPower i S ^ 2

def Core.localSpread (f : A) (i : ι) (S : Finset ι) : ℝ :=
  C.localStiff i S * C.localQuartic f i S - C.localCoupling f i S ^ 2

def Core.localUpper (f : A) (i : ι) (S : Finset ι) : ℝ :=
  (C.localPower i S * C.localCoupling f i S +
      Real.sqrt (C.localDefect i S * C.localSpread f i S)) / C.localStiff i S +
    Real.sqrt (C.farContact i S * C.farQuartic f i S)

def Core.localFloor (S : ι → Finset ι) (f : A) : ℝ :=
  ∑ i, (C.raw f i - 2 * C.localUpper f i (S i))

omit [DecidableEq ι] in
private theorem Core.avg_expand (a : ℝ) (x y : A) :
    C.avg ((a • x - y) * (a • x - y)) =
      a ^ 2 * C.avg (x * x) + C.avg (y * y) - 2 * a * C.avg (x * y) := by
  rw [sub_mul, mul_sub, mul_sub, smul_mul_assoc, mul_smul_comm, smul_smul,
    smul_mul_assoc, mul_smul_comm, mul_comm y x, map_sub, map_sub, map_sub, map_smul, map_smul]
  simp only [smul_eq_mul]
  ring

omit [DecidableEq ι] in
private theorem Core.sum_cs_le (T : Finset ι) (u v : ι → A) :
    ∑ j ∈ T, C.avg (u j * v j) ≤
      Real.sqrt ((∑ j ∈ T, C.avg (u j * u j)) * (∑ j ∈ T, C.avg (v j * v j))) := by
  set U := ∑ j ∈ T, C.avg (u j * u j)
  set V := ∑ j ∈ T, C.avg (v j * v j)
  set W := ∑ j ∈ T, C.avg (u j * v j)
  have hU : 0 ≤ U := Finset.sum_nonneg fun _ _ => C.pos _
  have hV : 0 ≤ V := Finset.sum_nonneg fun _ _ => C.pos _
  have hquad (t : ℝ) : 0 ≤ t ^ 2 * U - 2 * t * W + V := by
    have hsum : 0 ≤ ∑ j ∈ T, C.avg ((t • u j - v j) * (t • u j - v j)) :=
      Finset.sum_nonneg fun _ _ => C.pos _
    have hexp : ∑ j ∈ T, C.avg ((t • u j - v j) * (t • u j - v j)) =
        t ^ 2 * U - 2 * t * W + V := by
      simp only [C.avg_expand, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    linarith only [hsum, hexp]
  by_cases hW : W ≤ 0
  · exact hW.trans (Real.sqrt_nonneg _)
  · push Not at hW
    rcases hU.eq_or_lt with hU0 | hUpos
    · have := hquad ((V + 1) / (2 * W))
      rw [← hU0, mul_zero, zero_sub] at this
      have hdiv : 2 * ((V + 1) / (2 * W)) * W = V + 1 := by field_simp
      linarith only [this, hdiv]
    · have := hquad (W / U)
      have hsq : W ^ 2 ≤ U * V := by
        have h1 : (W / U) ^ 2 * U - 2 * (W / U) * W + V = V - W ^ 2 / U := by field_simp; ring
        rw [h1] at this
        have h2 : W ^ 2 / U ≤ V := by linarith only [this]
        rwa [div_le_iff₀ hUpos, mul_comm] at h2
      exact (Real.le_sqrt_of_sq_le hsq)

theorem Core.mixed_split (f : A) (i : ι) (S : Finset ι) :
    C.mixed f i = C.localMixed f i S + C.farMixed f i S := by
  unfold Core.mixed Core.localMixed Core.farMixed grad
  simp only [Finset.mul_sum, map_sum]
  exact (Finset.sum_add_sum_compl S _).symm

theorem Core.contact_split (i : ι) (S : Finset ι) :
    C.contactCost i = C.localContact i S + C.farContact i S := by
  unfold Core.contactCost
  rw [← C.contact i]
  unfold Core.localContact Core.farContact grad
  rw [map_sum]
  exact (Finset.sum_add_sum_compl S _).symm

omit [DecidableEq ι] in
theorem Core.localDefect_nonneg (i : ι) (S : Finset ι) : 0 ≤ C.localDefect i S := by
  have hcs := C.sum_cs_le S (fun j => C.X j (C.force i)) (fun j => C.X j (C.score i))
  have hcs' := C.sum_cs_le S (fun j => -C.X j (C.force i)) (fun j => C.X j (C.score i))
  change C.localPower i S ≤ Real.sqrt (C.localStiff i S * C.localContact i S) at hcs
  have hneg : ∑ j ∈ S, C.avg (-C.X j (C.force i) * C.X j (C.score i)) = -C.localPower i S := by
    unfold Core.localPower
    simp only [neg_mul, map_neg, Finset.sum_neg_distrib]
  have hnegSq : ∑ j ∈ S, C.avg (-C.X j (C.force i) * -C.X j (C.force i)) = C.localStiff i S := by
    unfold Core.localStiff
    simp only [neg_mul_neg]
  change ∑ j ∈ S, C.avg (-C.X j (C.force i) * C.X j (C.score i)) ≤
    Real.sqrt ((∑ j ∈ S, C.avg (-C.X j (C.force i) * -C.X j (C.force i))) * C.localContact i S) at hcs'
  rw [hneg, hnegSq] at hcs'
  have habs : |C.localPower i S| ≤ Real.sqrt (C.localStiff i S * C.localContact i S) :=
    abs_le.mpr ⟨by linarith only [hcs'], hcs⟩
  have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hnn : 0 ≤ C.localStiff i S * C.localContact i S :=
    mul_nonneg (Finset.sum_nonneg fun _ _ => C.pos _) (Finset.sum_nonneg fun _ _ => C.pos _)
  rw [sq_abs, Real.sq_sqrt hnn] at hsq
  unfold Core.localDefect
  linarith only [hsq]

omit [DecidableEq ι] in
theorem Core.localSpread_nonneg (f : A) (i : ι) (S : Finset ι) : 0 ≤ C.localSpread f i S := by
  have hcs := C.sum_cs_le S (fun j => C.X j (C.force i)) (fun j => C.X i f * C.X j f)
  have hcs' := C.sum_cs_le S (fun j => -C.X j (C.force i)) (fun j => C.X i f * C.X j f)
  have hA : ∑ j ∈ S, C.avg (C.X j (C.force i) * (C.X i f * C.X j f)) = C.localCoupling f i S := by
    unfold Core.localCoupling
    refine Finset.sum_congr rfl fun j _ => congrArg C.avg (by ring)
  have hB : ∑ j ∈ S, C.avg (C.X i f * C.X j f * (C.X i f * C.X j f)) = C.localQuartic f i S := by
    unfold Core.localQuartic
    refine Finset.sum_congr rfl fun j _ => congrArg C.avg (by ring)
  have hA' : ∑ j ∈ S, C.avg (-C.X j (C.force i) * (C.X i f * C.X j f)) = -C.localCoupling f i S := by
    unfold Core.localCoupling
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => by
      rw [neg_mul, map_neg]
      exact congrArg (fun x => -C.avg x) (by ring)
  have hS' : ∑ j ∈ S, C.avg (-C.X j (C.force i) * -C.X j (C.force i)) = C.localStiff i S := by
    unfold Core.localStiff; simp only [neg_mul_neg]
  change ∑ j ∈ S, C.avg (C.X j (C.force i) * (C.X i f * C.X j f)) ≤
    Real.sqrt (C.localStiff i S * ∑ j ∈ S, C.avg (C.X i f * C.X j f * (C.X i f * C.X j f))) at hcs
  rw [hA, hB] at hcs
  rw [hA', hB, hS'] at hcs'
  have habs : |C.localCoupling f i S| ≤ Real.sqrt (C.localStiff i S * C.localQuartic f i S) :=
    abs_le.mpr ⟨by linarith only [hcs'], hcs⟩
  have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hnn : 0 ≤ C.localStiff i S * C.localQuartic f i S :=
    mul_nonneg (Finset.sum_nonneg fun _ _ => C.pos _)
      (by rw [← hB]; exact Finset.sum_nonneg fun _ _ => C.pos _)
  rw [sq_abs, Real.sq_sqrt hnn] at hsq
  unfold Core.localSpread
  linarith only [hsq]

omit [DecidableEq ι] in
theorem Core.localMixed_le (f : A) (i : ι) (S : Finset ι) (hd : 0 < C.localStiff i S) :
    C.localMixed f i S ≤
      (C.localPower i S * C.localCoupling f i S +
        Real.sqrt (C.localDefect i S * C.localSpread f i S)) / C.localStiff i S := by
  let r : ℝ := C.localPower i S / C.localStiff i S
  let s : ℝ := C.localCoupling f i S / C.localStiff i S
  let u : ι → A := fun j => C.X j (C.score i) - r • C.X j (C.force i)
  let v : ι → A := fun j => C.X i f * C.X j f - s • C.X j (C.force i)
  have hcs := C.sum_cs_le S u v
  have hU : ∑ j ∈ S, C.avg (u j * u j) = C.localDefect i S / C.localStiff i S := by
    have h1 : ∀ j ∈ S, C.avg (u j * u j) =
        C.avg (C.X j (C.score i) * C.X j (C.score i)) +
        r ^ 2 * C.avg (C.X j (C.force i) * C.X j (C.force i)) -
        2 * r * C.avg (C.X j (C.force i) * C.X j (C.score i)) := by
      intro j _
      have h := C.avg_expand r (C.X j (C.force i)) (C.X j (C.score i))
      have hneg : u j * u j = (r • C.X j (C.force i) - C.X j (C.score i)) *
          (r • C.X j (C.force i) - C.X j (C.score i)) := by dsimp only [u]; ring
      rw [hneg, h]; ring
    rw [Finset.sum_congr rfl h1]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    change C.localContact i S + r ^ 2 * C.localStiff i S - 2 * r * C.localPower i S = _
    unfold r Core.localDefect
    field_simp; ring
  have hV : ∑ j ∈ S, C.avg (v j * v j) = C.localSpread f i S / C.localStiff i S := by
    have h1 : ∀ j ∈ S, C.avg (v j * v j) =
        C.avg (C.X i f * (C.X i f * (C.X j f * C.X j f))) +
        s ^ 2 * C.avg (C.X j (C.force i) * C.X j (C.force i)) -
        2 * s * C.avg (C.X i f * (C.X j (C.force i) * C.X j f)) := by
      intro j _
      have h := C.avg_expand s (C.X j (C.force i)) (C.X i f * C.X j f)
      have hneg : v j * v j = (s • C.X j (C.force i) - C.X i f * C.X j f) *
          (s • C.X j (C.force i) - C.X i f * C.X j f) := by dsimp only [v]; ring
      rw [hneg, h, show C.X i f * C.X j f * (C.X i f * C.X j f) =
          C.X i f * (C.X i f * (C.X j f * C.X j f)) by ring,
        show C.X j (C.force i) * (C.X i f * C.X j f) =
          C.X i f * (C.X j (C.force i) * C.X j f) by ring]
      ring
    rw [Finset.sum_congr rfl h1]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    change C.localQuartic f i S + s ^ 2 * C.localStiff i S - 2 * s * C.localCoupling f i S = _
    unfold s Core.localSpread
    field_simp; ring
  have hUV : ∑ j ∈ S, C.avg (u j * v j) =
      C.localMixed f i S - C.localPower i S * C.localCoupling f i S / C.localStiff i S := by
    have h1 : ∀ j ∈ S, C.avg (u j * v j) =
        C.avg (C.X i f * (C.X j (C.score i) * C.X j f)) -
        r * C.avg (C.X i f * (C.X j (C.force i) * C.X j f)) -
        s * C.avg (C.X j (C.force i) * C.X j (C.score i)) +
        (r * s) * C.avg (C.X j (C.force i) * C.X j (C.force i)) := by
      intro j _
      dsimp only [u, v]
      rw [sub_mul, mul_sub, mul_sub, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
        mul_smul_comm, smul_smul, map_sub, map_sub, map_sub, map_smul, map_smul, map_smul,
        smul_eq_mul, smul_eq_mul, smul_eq_mul,
        show C.X j (C.score i) * (C.X i f * C.X j f) =
          C.X i f * (C.X j (C.score i) * C.X j f) by ring,
        show C.X j (C.force i) * (C.X i f * C.X j f) =
          C.X i f * (C.X j (C.force i) * C.X j f) by ring,
        show C.X j (C.score i) * C.X j (C.force i) =
          C.X j (C.force i) * C.X j (C.score i) by ring]
      ring
    rw [Finset.sum_congr rfl h1]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change C.localMixed f i S - r * C.localCoupling f i S - s * C.localPower i S +
      r * s * C.localStiff i S = _
    unfold r s
    field_simp; ring
  rw [hUV, hU, hV] at hcs
  have hsqrt : Real.sqrt (C.localDefect i S / C.localStiff i S *
      (C.localSpread f i S / C.localStiff i S)) =
      Real.sqrt (C.localDefect i S * C.localSpread f i S) / C.localStiff i S := by
    rw [show C.localDefect i S / C.localStiff i S * (C.localSpread f i S / C.localStiff i S) =
        (C.localDefect i S * C.localSpread f i S) / C.localStiff i S ^ 2 by ring,
      Real.sqrt_div (mul_nonneg (C.localDefect_nonneg i S) (C.localSpread_nonneg f i S)),
      Real.sqrt_sq hd.le]
  rw [hsqrt] at hcs
  rw [add_div]
  linarith only [hcs]

theorem Core.farMixed_le (f : A) (i : ι) (S : Finset ι) :
    C.farMixed f i S ≤ Real.sqrt (C.farContact i S * C.farQuartic f i S) := by
  have hcs := C.sum_cs_le Sᶜ (fun j => C.X j (C.score i)) (fun j => C.X i f * C.X j f)
  have h1 : ∑ j ∈ Sᶜ, C.avg (C.X j (C.score i) * (C.X i f * C.X j f)) = C.farMixed f i S := by
    unfold Core.farMixed
    refine Finset.sum_congr rfl fun j _ => congrArg C.avg (by ring)
  have h2 : ∑ j ∈ Sᶜ, C.avg (C.X i f * C.X j f * (C.X i f * C.X j f)) = C.farQuartic f i S := by
    unfold Core.farQuartic
    refine Finset.sum_congr rfl fun j _ => congrArg C.avg (by ring)
  rwa [h1, h2] at hcs

theorem Core.local_certified (S : ι → Finset ι) (f : A)
    (hd : ∀ i, 0 < C.localStiff i (S i)) :
    C.localFloor S f ≤ C.avg (C.H f * C.H f) := by
  rw [C.bochner]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [C.mixed_split f i (S i)]
  have h1 := C.localMixed_le f i (S i) (hd i)
  have h2 := C.farMixed_le f i (S i)
  unfold Core.localUpper
  linarith only [h1, h2]

theorem Core.floor_le_localFloor (S : ι → Finset ι) (f : A)
    (hd : ∀ i, 0 < C.stiffness i)
    (hforce : ∀ i, ∀ j ∉ S i, C.X j (C.force i) = 0)
    (hscore : ∀ i, ∀ j ∉ S i, C.X j (C.score i) = 0) :
    C.floor f ≤ C.localFloor S f := by
  refine Finset.sum_le_sum fun i _ => ?_
  have hstiff : C.localStiff i (S i) = C.stiffness i := by
    unfold Core.localStiff Core.stiffness grad
    rw [map_sum]
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
    simp [hforce i j hj]
  have hcontact : C.localContact i (S i) = C.contactCost i := by
    rw [C.contact_split i (S i)]
    have hfar : C.farContact i (S i) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      simp [hscore i j (Finset.mem_compl.mp hj)]
    linarith only [hfar]
  have hfarC : C.farContact i (S i) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    simp [hscore i j (Finset.mem_compl.mp hj)]
  have hpower : C.localPower i (S i) = C.power i := by
    have hfull : C.avg (grad C.X (C.force i) (C.score i)) = C.power i := by
      rw [C.grad_comm, C.green, C.source, Core.power]
    rw [← hfull]
    unfold Core.localPower grad
    rw [map_sum]
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
    simp [hforce i j hj]
  have hcoup : C.localCoupling f i (S i) = C.coupling f i := by
    unfold Core.localCoupling Core.coupling grad
    simp only [Finset.mul_sum, map_sum]
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
    simp [hforce i j hj]
  have hquart : C.localQuartic f i (S i) ≤ C.quartic f i := by
    unfold Core.localQuartic Core.quartic grad
    simp only [Finset.mul_sum, map_sum]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => ?_
    have : C.X i f * (C.X i f * (C.X j f * C.X j f)) = (C.X i f * C.X j f) * (C.X i f * C.X j f) := by ring
    rw [this]; exact C.pos _
  have hdef : C.localDefect i (S i) = C.defect i := by
    unfold Core.localDefect Core.defect; rw [hstiff, hcontact, hpower]
  have hspr : C.localSpread f i (S i) ≤ C.spread f i := by
    unfold Core.localSpread Core.spread
    rw [hstiff, hcoup]
    nlinarith only [hquart, hd i]
  have hupper : C.localUpper f i (S i) ≤ C.upper f i := by
    unfold Core.localUpper Core.upper
    rw [hfarC, zero_mul, Real.sqrt_zero, add_zero, hstiff, hpower, hcoup, hdef]
    refine div_le_div_of_nonneg_right ?_ (hd i).le
    have hsq := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hspr (C.defect_nonneg i (hd i)))
    linarith only [hsq]
  linarith only [hupper]

end LocalizedRepair

section IndependentVolumeObstruction

variable {ι A : Type} [Fintype ι] [DecidableEq ι] [CommRing A] [Algebra ℝ A]

structure IndependentCopies (N : ℕ) (C : Core (Fin N × ι) A) where
  f : Fin N → A
  raw1 : ι → ℝ
  stiff1 : ι → ℝ
  contact1 : ι → ℝ
  power1 : ι → ℝ
  coup1 : ι → ℝ
  quart1 : ι → ℝ
  grad1 : ι → ℝ
  stiff_pos : ∀ i, 0 < stiff1 i
  grad_nonneg : ∀ i, 0 ≤ grad1 i
  f_local : ∀ k l i, k ≠ l → C.X (k, i) (f l) = 0
  force_local : ∀ k l i j, k ≠ l → C.X (l, j) (C.force (k, i)) = 0
  score_local : ∀ k l i j, k ≠ l → C.X (l, j) (C.score (k, i)) = 0
  eq_raw : ∀ k i, C.raw (f k) (k, i) = raw1 i
  eq_stiff : ∀ k i, C.stiffness (k, i) = stiff1 i
  eq_contact : ∀ k i, C.contactCost (k, i) = contact1 i
  eq_power : ∀ k i, C.power (k, i) = power1 i
  eq_coup : ∀ k i, C.coupling (f k) (k, i) = coup1 i
  eq_quart : ∀ k i, C.quartic (f k) (k, i) = quart1 i
  eq_grad : ∀ k i, C.avg (C.X (k, i) (f k) * C.X (k, i) (f k)) = grad1 i
  factor : ∀ k l i j, k ≠ l →
    C.avg (C.X (k, i) (f k) * (C.X (k, i) (f k) * (C.X (l, j) (f l) * C.X (l, j) (f l)))) =
      grad1 i * grad1 j

namespace IndependentCopies

variable {N : ℕ} {C : Core (Fin N × ι) A} (I : IndependentCopies N C)

def delocalized : A := ∑ k : Fin N, I.f k

def M1 : ℝ := ∑ i : ι, I.grad1 i

def defect1 (i : ι) : ℝ := I.stiff1 i * I.contact1 i - I.power1 i ^ 2

def spread1 (i : ι) : ℝ := I.stiff1 i * I.quart1 i - I.coup1 i ^ 2

omit [DecidableEq ι] in
theorem X_delocalized (k : Fin N) (i : ι) :
    C.X (k, i) I.delocalized = C.X (k, i) (I.f k) := by
  unfold delocalized
  rw [map_sum]
  refine Finset.sum_eq_single k (fun l _ hlk => I.f_local k l i (Ne.symm hlk)) (by simp)

omit [DecidableEq ι] in
theorem dirichlet_delocalized :
    C.avg (grad C.X I.delocalized I.delocalized) = (N : ℝ) * I.M1 := by
  unfold grad M1
  rw [map_sum, Fintype.sum_prod_type]
  have hcopy (k : Fin N) :
      ∑ i : ι, C.avg (C.X (k, i) I.delocalized * C.X (k, i) I.delocalized) = ∑ i : ι, I.grad1 i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [I.X_delocalized, I.eq_grad]
  simp only [hcopy, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

omit [DecidableEq ι] in
theorem raw_delocalized (k : Fin N) (i : ι) :
    C.raw I.delocalized (k, i) = I.raw1 i := by
  rw [← I.eq_raw k i]
  unfold Core.raw grad
  simp only [I.X_delocalized]

omit [DecidableEq ι] in
theorem coupling_delocalized (k : Fin N) (i : ι) :
    C.coupling I.delocalized (k, i) = I.coup1 i := by
  rw [← I.eq_coup k i]
  unfold Core.coupling grad
  simp only [Finset.mul_sum, map_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hkl : k = l
  · subst hkl; rw [I.X_delocalized, I.X_delocalized]
  · simp [I.force_local k l i j hkl]

omit [DecidableEq ι] in
theorem quartic_delocalized (k : Fin N) (i : ι) :
    C.quartic I.delocalized (k, i) = I.quart1 i + ((N : ℝ) - 1) * I.grad1 i * I.M1 := by
  have h1 : C.quartic (I.f k) (k, i) =
      ∑ j : ι, C.avg (C.X (k, i) (I.f k) * (C.X (k, i) (I.f k) *
        (C.X (k, j) (I.f k) * C.X (k, j) (I.f k)))) := by
    unfold Core.quartic grad
    simp only [Finset.mul_sum, map_sum, Fintype.sum_prod_type]
    refine Finset.sum_eq_single k (fun l _ hlk => Finset.sum_eq_zero fun j _ => ?_) (by simp)
    simp [I.f_local l k j hlk]
  unfold Core.quartic grad
  simp only [Finset.mul_sum, map_sum, Fintype.sum_prod_type]
  have hterm (l : Fin N) (j : ι) :
      C.avg (C.X (k, i) I.delocalized * (C.X (k, i) I.delocalized *
        (C.X (l, j) I.delocalized * C.X (l, j) I.delocalized))) =
      if l = k then
        C.avg (C.X (k, i) (I.f k) * (C.X (k, i) (I.f k) *
          (C.X (k, j) (I.f k) * C.X (k, j) (I.f k))))
      else I.grad1 i * I.grad1 j := by
    rw [I.X_delocalized, I.X_delocalized]
    split_ifs with hlk
    · subst hlk; rfl
    · exact I.factor k l i j (Ne.symm hlk)
  simp only [hterm]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  simp only [↓reduceIte, ← h1, I.eq_quart]
  have hrest : ∑ l ∈ Finset.univ.erase k, ∑ j : ι,
      (if l = k then C.avg (C.X (k, i) (I.f k) * (C.X (k, i) (I.f k) *
        (C.X (k, j) (I.f k) * C.X (k, j) (I.f k))))
      else I.grad1 i * I.grad1 j) = ((N : ℝ) - 1) * I.grad1 i * I.M1 := by
    have hinner : ∀ l ∈ Finset.univ.erase k,
        (∑ j : ι, if l = k then C.avg (C.X (k, i) (I.f k) * (C.X (k, i) (I.f k) *
          (C.X (k, j) (I.f k) * C.X (k, j) (I.f k))))
        else I.grad1 i * I.grad1 j) = I.grad1 i * I.M1 := by
      intro l hl
      have hne : l ≠ k := (Finset.mem_erase.mp hl).1
      simp only [hne, ↓reduceIte, ← Finset.mul_sum, M1]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hN1 : 1 ≤ N := Fin.pos k
    rw [Nat.cast_sub hN1, Nat.cast_one]
    ring
  rw [hrest]

omit [DecidableEq ι] in

theorem floor_delocalized :
    C.floor I.delocalized =
      (N : ℝ) * ∑ i : ι, (I.raw1 i -
        2 * ((I.power1 i * I.coup1 i +
          Real.sqrt (I.defect1 i * (I.spread1 i + ((N : ℝ) - 1) * I.stiff1 i * I.grad1 i * I.M1))) /
          I.stiff1 i)) := by
  unfold Core.floor Core.upper Core.defect Core.spread
  rw [Fintype.sum_prod_type]
  have hcopy (k : Fin N) :
      ∑ i : ι, (C.raw I.delocalized (k, i) -
        2 * ((C.power (k, i) * C.coupling I.delocalized (k, i) +
          Real.sqrt ((C.stiffness (k, i) * C.contactCost (k, i) - C.power (k, i) ^ 2) *
            (C.stiffness (k, i) * C.quartic I.delocalized (k, i) -
              C.coupling I.delocalized (k, i) ^ 2))) / C.stiffness (k, i))) =
      ∑ i : ι, (I.raw1 i -
        2 * ((I.power1 i * I.coup1 i +
          Real.sqrt (I.defect1 i * (I.spread1 i + ((N : ℝ) - 1) * I.stiff1 i * I.grad1 i * I.M1))) /
          I.stiff1 i)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [I.raw_delocalized, I.eq_power, I.coupling_delocalized, I.eq_stiff, I.eq_contact,
      I.quartic_delocalized]
    unfold defect1 spread1
    ring_nf
  simp only [hcopy, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

omit [DecidableEq ι] in

theorem floor_ratio_le (hN : 1 ≤ N) (hM : 0 < I.M1) (i₀ : ι) :
    C.floor I.delocalized / C.avg (grad C.X I.delocalized I.delocalized) ≤
      (∑ i : ι, (I.raw1 i - 2 * I.power1 i * I.coup1 i / I.stiff1 i)) / I.M1 -
      2 * Real.sqrt (I.defect1 i₀ * I.grad1 i₀ / (I.stiff1 i₀ * I.M1)) * Real.sqrt ((N : ℝ) - 1) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (0 : ℝ) ≤ (N : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  rw [I.floor_delocalized, I.dirichlet_delocalized, mul_div_mul_left _ _ hNpos.ne']
  have hdef_nn (i : ι) : 0 ≤ I.defect1 i := by
    let k0 : Fin N := ⟨0, by omega⟩
    have := C.defect_nonneg (k0, i) (by rw [I.eq_stiff]; exact I.stiff_pos i)
    rwa [Core.defect, I.eq_stiff, I.eq_contact, I.eq_power] at this
  have hspr_nn (i : ι) : 0 ≤ I.spread1 i := by
    let k0 : Fin N := ⟨0, by omega⟩
    have := C.spread_nonneg (I.f k0) (k0, i) (by rw [I.eq_stiff]; exact I.stiff_pos i)
    rwa [Core.spread, I.eq_stiff, I.eq_quart, I.eq_coup] at this
  have hsum_le :
      ∑ i : ι, (I.raw1 i - 2 * ((I.power1 i * I.coup1 i +
        Real.sqrt (I.defect1 i * (I.spread1 i + ((N : ℝ) - 1) * I.stiff1 i * I.grad1 i * I.M1))) /
        I.stiff1 i)) ≤
      (∑ i : ι, (I.raw1 i - 2 * I.power1 i * I.coup1 i / I.stiff1 i)) -
      2 * Real.sqrt (I.defect1 i₀ * (((N : ℝ) - 1) * I.stiff1 i₀ * I.grad1 i₀ * I.M1)) /
        I.stiff1 i₀ := by
    have hsplit :
        ∑ i : ι, (I.raw1 i - 2 * ((I.power1 i * I.coup1 i +
          Real.sqrt (I.defect1 i * (I.spread1 i + ((N : ℝ) - 1) * I.stiff1 i * I.grad1 i * I.M1))) /
          I.stiff1 i)) =
        (∑ i : ι, (I.raw1 i - 2 * I.power1 i * I.coup1 i / I.stiff1 i)) -
        ∑ i : ι, 2 * Real.sqrt (I.defect1 i *
          (I.spread1 i + ((N : ℝ) - 1) * I.stiff1 i * I.grad1 i * I.M1)) / I.stiff1 i := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsplit]
    have hterm :
        2 * Real.sqrt (I.defect1 i₀ * (((N : ℝ) - 1) * I.stiff1 i₀ * I.grad1 i₀ * I.M1)) /
          I.stiff1 i₀ ≤
        ∑ i : ι, 2 * Real.sqrt (I.defect1 i *
          (I.spread1 i + ((N : ℝ) - 1) * I.stiff1 i * I.grad1 i * I.M1)) / I.stiff1 i := by
      have hge := Finset.single_le_sum (s := Finset.univ)
        (f := fun i : ι => 2 * Real.sqrt (I.defect1 i *
          (I.spread1 i + ((N : ℝ) - 1) * I.stiff1 i * I.grad1 i * I.M1)) / I.stiff1 i)
        (fun i _ => div_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (I.stiff_pos i).le)
        (Finset.mem_univ i₀)
      refine le_trans ?_ hge
      refine div_le_div_of_nonneg_right ?_ (I.stiff_pos i₀).le
      refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num)
      nlinarith only [hdef_nn i₀, hspr_nn i₀]
    linarith only [hterm]
  have hdiv := div_le_div_of_nonneg_right hsum_le hM.le
  rw [sub_div] at hdiv
  have hst := I.stiff_pos i₀
  have hdef := hdef_nn i₀
  have hgr := I.grad_nonneg i₀
  have hterm_eq :
      2 * Real.sqrt (I.defect1 i₀ * (((N : ℝ) - 1) * I.stiff1 i₀ * I.grad1 i₀ * I.M1)) /
        I.stiff1 i₀ / I.M1 =
      2 * Real.sqrt (I.defect1 i₀ * I.grad1 i₀ / (I.stiff1 i₀ * I.M1)) *
        Real.sqrt ((N : ℝ) - 1) := by
    have hsq1 : Real.sqrt (I.defect1 i₀ * (((N : ℝ) - 1) * I.stiff1 i₀ * I.grad1 i₀ * I.M1)) =
        Real.sqrt (I.defect1 i₀ * I.grad1 i₀ * (I.stiff1 i₀ * I.M1)) * Real.sqrt ((N : ℝ) - 1) := by
      rw [← Real.sqrt_mul (by positivity)]
      congr 1; ring
    have hsq2 : Real.sqrt (I.defect1 i₀ * I.grad1 i₀ * (I.stiff1 i₀ * I.M1)) /
        (I.stiff1 i₀ * I.M1) =
        Real.sqrt (I.defect1 i₀ * I.grad1 i₀ / (I.stiff1 i₀ * I.M1)) := by
      conv_lhs => arg 2; rw [← Real.sqrt_sq (mul_nonneg hst.le hM.le)]
      rw [← Real.sqrt_div (by positivity)]
      congr 1; field_simp
    rw [hsq1]
    calc 2 * (Real.sqrt (I.defect1 i₀ * I.grad1 i₀ * (I.stiff1 i₀ * I.M1)) *
            Real.sqrt ((N : ℝ) - 1)) / I.stiff1 i₀ / I.M1
        = 2 * (Real.sqrt (I.defect1 i₀ * I.grad1 i₀ * (I.stiff1 i₀ * I.M1)) /
            (I.stiff1 i₀ * I.M1)) * Real.sqrt ((N : ℝ) - 1) := by ring
      _ = 2 * Real.sqrt (I.defect1 i₀ * I.grad1 i₀ / (I.stiff1 i₀ * I.M1)) *
            Real.sqrt ((N : ℝ) - 1) := by rw [hsq2]
  rw [hterm_eq] at hdiv
  exact hdiv

omit [DecidableEq ι] in

theorem local_trial_reading_le (k : Fin N) (i : ι) {a : ℝ} (ha : 0 < a) (u : A)
    (hu : ∀ l j, l ≠ k → C.X (l, j) u = 0) :
    C.reading I.delocalized (k, i) a u ≤
      I.raw1 i + 2 * C.avg (C.force (k, i) * u) - a * I.contact1 i -
        (((N : ℝ) - 1) * I.grad1 i * I.M1) / a := by
  have hsq : ((N : ℝ) - 1) * I.grad1 i * I.M1 ≤ C.square I.delocalized (k, i) u := by
    unfold Core.square
    rw [Fintype.sum_prod_type]
    have hsub : ∑ l ∈ Finset.univ.erase k, ∑ j : ι,
        C.avg ((C.X (k, i) I.delocalized * C.X (l, j) I.delocalized + C.X (l, j) u) *
          (C.X (k, i) I.delocalized * C.X (l, j) I.delocalized + C.X (l, j) u)) ≤
        ∑ l : Fin N, ∑ j : ι,
        C.avg ((C.X (k, i) I.delocalized * C.X (l, j) I.delocalized + C.X (l, j) u) *
          (C.X (k, i) I.delocalized * C.X (l, j) I.delocalized + C.X (l, j) u)) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ =>
        Finset.sum_nonneg fun _ _ => C.pos _
    refine le_trans ?_ hsub
    have hinner : ∀ l ∈ Finset.univ.erase k,
        ∑ j : ι, C.avg ((C.X (k, i) I.delocalized * C.X (l, j) I.delocalized + C.X (l, j) u) *
          (C.X (k, i) I.delocalized * C.X (l, j) I.delocalized + C.X (l, j) u)) =
        I.grad1 i * I.M1 := by
      intro l hl
      have hne : l ≠ k := (Finset.mem_erase.mp hl).1
      unfold M1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hu l j hne, add_zero, I.X_delocalized, I.X_delocalized,
        show C.X (k, i) (I.f k) * C.X (l, j) (I.f l) * (C.X (k, i) (I.f k) * C.X (l, j) (I.f l)) =
          C.X (k, i) (I.f k) * (C.X (k, i) (I.f k) * (C.X (l, j) (I.f l) * C.X (l, j) (I.f l))) by ring,
        I.factor k l i j (Ne.symm hne)]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hN1 : 1 ≤ N := Fin.pos k
    rw [Nat.cast_sub hN1, Nat.cast_one]
    apply le_of_eq; ring
  unfold Core.reading
  rw [I.raw_delocalized, I.eq_contact]
  have hdiv := div_le_div_of_nonneg_right hsq ha.le
  linarith only [hdiv]

theorem localFloor_delocalized_ratio (hN : 1 ≤ N) (_hM : 0 < I.M1) :
    let S : Fin N × ι → Finset (Fin N × ι) := fun p => Finset.univ.filter fun q => q.1 = p.1
    C.localFloor S I.delocalized / C.avg (grad C.X I.delocalized I.delocalized) =
      (∑ i : ι, (I.raw1 i - 2 * ((I.power1 i * I.coup1 i +
        Real.sqrt (I.defect1 i * I.spread1 i)) / I.stiff1 i))) / I.M1 := by
  intro S
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hfloor : C.localFloor S I.delocalized =
      (N : ℝ) * ∑ i : ι, (I.raw1 i - 2 * ((I.power1 i * I.coup1 i +
        Real.sqrt (I.defect1 i * I.spread1 i)) / I.stiff1 i)) := by
    unfold Core.localFloor Core.localUpper
    rw [Fintype.sum_prod_type]
    have hcopy (k : Fin N) :
        ∑ i : ι, (C.raw I.delocalized (k, i) - 2 * (
          (C.localPower (k, i) (S (k, i)) * C.localCoupling I.delocalized (k, i) (S (k, i)) +
            Real.sqrt (C.localDefect (k, i) (S (k, i)) *
              C.localSpread I.delocalized (k, i) (S (k, i)))) /
            C.localStiff (k, i) (S (k, i)) +
          Real.sqrt (C.farContact (k, i) (S (k, i)) *
            C.farQuartic I.delocalized (k, i) (S (k, i))))) =
        ∑ i : ι, (I.raw1 i - 2 * ((I.power1 i * I.coup1 i +
          Real.sqrt (I.defect1 i * I.spread1 i)) / I.stiff1 i)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hst : C.localStiff (k, i) (S (k, i)) = I.stiff1 i := by
        rw [← I.eq_stiff k i]
        unfold Core.localStiff Core.stiffness grad
        rw [map_sum]
        refine Finset.sum_subset (Finset.subset_univ _) fun q _ hq => ?_
        have hne : k ≠ q.1 := fun h => hq (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.symm⟩)
        simp [I.force_local k q.1 i q.2 hne]
      have hfc : C.farContact (k, i) (S (k, i)) = 0 := by
        refine Finset.sum_eq_zero fun q hq => ?_
        have hne : k ≠ q.1 := fun h =>
          (Finset.mem_compl.mp hq) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.symm⟩)
        simp [I.score_local k q.1 i q.2 hne]
      have hco : C.localContact (k, i) (S (k, i)) = I.contact1 i := by
        have hsp := C.contact_split (k, i) (S (k, i))
        rw [hfc, add_zero, I.eq_contact] at hsp
        exact hsp.symm
      have hpo : C.localPower (k, i) (S (k, i)) = I.power1 i := by
        rw [← I.eq_power k i]
        have hfull : C.avg (grad C.X (C.force (k, i)) (C.score (k, i))) = C.power (k, i) := by
          rw [C.grad_comm, C.green, C.source, Core.power]
        rw [← hfull]
        unfold Core.localPower grad
        rw [map_sum]
        refine Finset.sum_subset (Finset.subset_univ _) fun q _ hq => ?_
        have hne : k ≠ q.1 := fun h => hq (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.symm⟩)
        simp [I.force_local k q.1 i q.2 hne]
      have hcp : C.localCoupling I.delocalized (k, i) (S (k, i)) = I.coup1 i := by
        rw [← I.coupling_delocalized k i]
        unfold Core.localCoupling Core.coupling grad
        simp only [Finset.mul_sum, map_sum]
        refine Finset.sum_subset (Finset.subset_univ _) fun q _ hq => ?_
        have hne : k ≠ q.1 := fun h => hq (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.symm⟩)
        simp [I.force_local k q.1 i q.2 hne]
      have hqu : C.localQuartic I.delocalized (k, i) (S (k, i)) = I.quart1 i := by
        rw [← I.eq_quart k i]
        unfold Core.localQuartic Core.quartic grad
        simp only [Finset.mul_sum, map_sum]
        trans ∑ q ∈ S (k, i), C.avg (C.X (k, i) (I.f k) *
            (C.X (k, i) (I.f k) * (C.X q (I.f k) * C.X q (I.f k))))
        · refine Finset.sum_congr rfl fun q hq => ?_
          have hqk : q.1 = k := (Finset.mem_filter.mp hq).2
          rw [I.X_delocalized, show q = (k, q.2) from Prod.ext hqk rfl, I.X_delocalized]
        · refine Finset.sum_subset (Finset.subset_univ _) fun q _ hq => ?_
          have hne : q.1 ≠ k := fun h => hq (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          simp [I.f_local q.1 k q.2 hne]
      rw [I.raw_delocalized, hst, hfc, zero_mul, Real.sqrt_zero, add_zero, hpo, hcp,
        Core.localDefect, Core.localSpread, hst, hco, hpo, hqu, hcp]
      rfl
    simp only [hcopy, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hfloor, I.dirichlet_delocalized, mul_div_mul_left _ _ hNpos.ne']

end IndependentCopies
end IndependentVolumeObstruction

section CoupledGaussianCounterexample

open MvPolynomial

def gaussMom (v : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 0
  | n + 2 => v * ((n + 1 : ℕ) : ℝ) * gaussMom v n

private theorem gaussMom_succ_eq (v : ℝ) (n : ℕ) :
    gaussMom v (n + 1) = v * (n : ℝ) * gaussMom v (n - 1) := by
  cases n with
  | zero => simp [gaussMom]
  | succ m => simp [gaussMom]

def gauss1D (s : ℝ) : Polynomial ℝ →ₗ[ℝ] ℝ where
  toFun p := ∑ n ∈ p.support, p.coeff n * gaussMom (1 / (2 * s)) n
  map_add' p q := by
    have h1 : ∑ n ∈ p.support, p.coeff n * gaussMom (1 / (2 * s)) n =
        ∑ n ∈ p.support ∪ q.support, p.coeff n * gaussMom (1 / (2 * s)) n :=
      Finset.sum_subset Finset.subset_union_left fun n _ hn => by
        simp [Polynomial.notMem_support_iff.mp hn]
    have h2 : ∑ n ∈ q.support, q.coeff n * gaussMom (1 / (2 * s)) n =
        ∑ n ∈ p.support ∪ q.support, q.coeff n * gaussMom (1 / (2 * s)) n :=
      Finset.sum_subset Finset.subset_union_right fun n _ hn => by
        simp [Polynomial.notMem_support_iff.mp hn]
    have h3 : ∑ n ∈ (p + q).support, (p + q).coeff n * gaussMom (1 / (2 * s)) n =
        ∑ n ∈ p.support ∪ q.support, (p + q).coeff n * gaussMom (1 / (2 * s)) n :=
      Finset.sum_subset Polynomial.support_add fun n _ hn => by
        rw [Polynomial.notMem_support_iff.mp hn, zero_mul]
    rw [h1, h2, h3, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => by rw [Polynomial.coeff_add]; ring
  map_smul' r p := by
    simp only [RingHom.id_apply, smul_eq_mul]
    have hcoeff : ∀ n, (r • p).coeff n = r * p.coeff n := fun n => by
      rw [Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul]
    have hsub : (r • p).support ⊆ p.support := by
      intro n hn
      rw [Polynomial.mem_support_iff, hcoeff] at hn
      exact Polynomial.mem_support_iff.mpr (right_ne_zero_of_mul hn)
    have h1 : ∑ n ∈ (r • p).support, (r • p).coeff n * gaussMom (1 / (2 * s)) n =
        ∑ n ∈ p.support, (r • p).coeff n * gaussMom (1 / (2 * s)) n :=
      Finset.sum_subset hsub fun n _ hn => by
        rw [Polynomial.notMem_support_iff.mp hn, zero_mul]
    rw [h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => by rw [hcoeff]; ring

theorem gauss1D_monomial (s : ℝ) (n : ℕ) (a : ℝ) :
    gauss1D s (Polynomial.monomial n a) = a * gaussMom (1 / (2 * s)) n := by
  change ∑ k ∈ (Polynomial.monomial n a).support,
    (Polynomial.monomial n a).coeff k * gaussMom (1 / (2 * s)) k = _
  by_cases ha : a = 0
  · subst ha; simp
  · rw [Polynomial.support_monomial n ha, Finset.sum_singleton, Polynomial.coeff_monomial_same]

theorem gauss1D_one (s : ℝ) : gauss1D s 1 = 1 := by
  rw [← Polynomial.C_1, ← Polynomial.monomial_zero_left, gauss1D_monomial]
  simp [gaussMom]

theorem gauss1D_ibp {s : ℝ} (hs : s ≠ 0) (p : Polynomial ℝ) :
    gauss1D s (Polynomial.derivative p) = 2 * s * gauss1D s (Polynomial.X * p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, mul_add, hp, hq]
  | monomial n a =>
    rw [Polynomial.derivative_monomial, gauss1D_monomial, Polynomial.X_mul_monomial,
      gauss1D_monomial, gaussMom_succ_eq]
    cases n with
    | zero => simp [gaussMom]
    | succ m =>
      have h2s : 2 * s ≠ 0 := mul_ne_zero (by norm_num) hs
      push_cast
      field_simp

private def hermite (s : ℝ) : ℕ → Polynomial ℝ
  | 0 => 1
  | k + 1 => Polynomial.C (2 * s) * Polynomial.X * hermite s k - Polynomial.derivative (hermite s k)

private theorem hermite_deriv {s : ℝ} (k : ℕ) :
    Polynomial.derivative (hermite s k) =
      match k with
      | 0 => 0
      | m + 1 => Polynomial.C (2 * s * ((m + 1 : ℕ) : ℝ)) * hermite s m := by
  induction k with
  | zero => simp [hermite]
  | succ m ih =>
    simp only [hermite, map_sub, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul,
      zero_add, Polynomial.derivative_X, mul_one, ih]
    cases m with
    | zero => simp [hermite]
    | succ r =>
      simp only [Nat.cast_succ, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul,
        zero_add]

      change Polynomial.C (2 * s) * hermite s (r + 1) +
        Polynomial.C (2 * s) * Polynomial.X *
          (Polynomial.C (2 * s * ((r : ℝ) + 1)) * hermite s r) -
        Polynomial.C (2 * s * ((r : ℝ) + 1)) *
          Polynomial.derivative (hermite s r) =
        Polynomial.C (2 * s * ((r : ℝ) + 1 + 1)) * hermite s (r + 1)
      have hstep : hermite s (r + 1) =
          Polynomial.C (2 * s) * Polynomial.X * hermite s r - Polynomial.derivative (hermite s r) := rfl
      have hC : Polynomial.C (2 * s * ((r : ℝ) + 1 + 1)) =
          Polynomial.C (2 * s) + Polynomial.C (2 * s * ((r : ℝ) + 1)) := by
        rw [← map_add]; congr 1; ring
      rw [hC, add_mul, hstep]
      ring

private theorem hermite_step_inner {s : ℝ} (hs : s ≠ 0) (p : Polynomial ℝ) (k : ℕ) :
    gauss1D s (p * hermite s (k + 1)) = gauss1D s (Polynomial.derivative p * hermite s k) := by
  have hibp := gauss1D_ibp hs (p * hermite s k)
  rw [Polynomial.derivative_mul, map_add] at hibp
  have hrw : p * hermite s (k + 1) =
      Polynomial.C (2 * s) * (Polynomial.X * (p * hermite s k)) -
        p * Polynomial.derivative (hermite s k) := by
    simp only [hermite]; ring
  rw [hrw, map_sub, Polynomial.C_mul', map_smul, smul_eq_mul]
  linarith only [hibp]

private theorem hermite_orth {s : ℝ} (hs : s ≠ 0) (j k : ℕ) :
    gauss1D s (hermite s j * hermite s k) =
      if j = k then (2 * s) ^ j * (Nat.factorial j : ℝ) else 0 := by
  induction j generalizing k with
  | zero =>
    cases k with
    | zero => simp [hermite, gauss1D_one]
    | succ m =>
      rw [hermite_step_inner hs]
      simp [hermite]
  | succ j ih =>
    cases k with
    | zero =>
      rw [mul_comm, hermite_step_inner hs]
      simp [hermite]
    | succ m =>
      rw [hermite_step_inner hs, hermite_deriv]
      dsimp only
      rw [mul_assoc, Polynomial.C_mul', map_smul, smul_eq_mul, ih m]
      by_cases hjm : j = m
      · subst hjm
        simp [Nat.factorial_succ, pow_succ]
        ring
      · simp [hjm]

private theorem hermite_degree {s : ℝ} (hs : s ≠ 0) (k : ℕ) :
    (hermite s k).natDegree = k ∧ (hermite s k).leadingCoeff = (2 * s) ^ k := by
  induction k with
  | zero => simp [hermite]
  | succ m ih =>
    have h1 : (Polynomial.C (2 * s) * Polynomial.X * hermite s m).natDegree = m + 1 ∧
        (Polynomial.C (2 * s) * Polynomial.X * hermite s m).leadingCoeff = (2 * s) ^ (m + 1) := by
      have h2s : (2 * s : ℝ) ≠ 0 := mul_ne_zero (by norm_num) hs
      have hne : hermite s m ≠ 0 := by
        intro h0; have := ih.2; rw [h0, Polynomial.leadingCoeff_zero] at this
        exact pow_ne_zero m h2s this.symm
      have hCX : Polynomial.C (2 * s) * Polynomial.X ≠ 0 :=
        mul_ne_zero (Polynomial.C_ne_zero.mpr h2s) Polynomial.X_ne_zero
      have hdegCX : (Polynomial.C (2 * s) * Polynomial.X).natDegree = 1 := by
        rw [Polynomial.natDegree_C_mul h2s, Polynomial.natDegree_X]
      have hlcCX : (Polynomial.C (2 * s) * Polynomial.X).leadingCoeff = 2 * s := by
        rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, Polynomial.leadingCoeff_X, mul_one]
      constructor
      · rw [Polynomial.natDegree_mul hCX hne, hdegCX, ih.1, add_comm]
      · rw [Polynomial.leadingCoeff_mul, hlcCX, ih.2, pow_succ']
    have h2 : (Polynomial.derivative (hermite s m)).natDegree < m + 1 :=
      (Polynomial.natDegree_derivative_le _).trans_lt (by omega)
    have hlt : (Polynomial.derivative (hermite s m)).natDegree <
        (Polynomial.C (2 * s) * Polynomial.X * hermite s m).natDegree := by
      rw [h1.1]; exact h2
    change (Polynomial.C (2 * s) * Polynomial.X * hermite s m -
        Polynomial.derivative (hermite s m)).natDegree = m + 1 ∧
      (Polynomial.C (2 * s) * Polynomial.X * hermite s m -
        Polynomial.derivative (hermite s m)).leadingCoeff = (2 * s) ^ (m + 1)
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt,
      Polynomial.leadingCoeff_sub_of_degree_lt (Polynomial.degree_lt_degree hlt)]
    exact h1

private theorem hermite_span {s : ℝ} (hs : s ≠ 0) (p : Polynomial ℝ) :
    ∃ (n : ℕ) (c : ℕ → ℝ), p = ∑ k ∈ Finset.range n, Polynomial.C (c k) * hermite s k := by
  induction hd : p.natDegree using Nat.strong_induction_on generalizing p with
  | ind d ih =>
    by_cases hp : p = 0
    · exact ⟨0, fun _ => 0, by simp [hp]⟩
    · have h2s : (2 * s : ℝ) ≠ 0 := mul_ne_zero (by norm_num) hs
      let α : ℝ := p.leadingCoeff / (2 * s) ^ d
      let q : Polynomial ℝ := p - Polynomial.C α * hermite s d
      have hdegH := hermite_degree hs d
      have hq_deg : q = 0 ∨ q.natDegree < d := by
        by_cases hq0 : q = 0
        · exact Or.inl hq0
        · right
          have hdeg_term : (Polynomial.C α * hermite s d).natDegree = d := by
            have hα : α ≠ 0 := div_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp) (pow_ne_zero d h2s)
            rw [Polynomial.natDegree_C_mul hα, hdegH.1]
          have hlc_eq : p.leadingCoeff = (Polynomial.C α * hermite s d).leadingCoeff := by
            rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hdegH.2]
            dsimp only [α]; field_simp
          have hdeg_eq : p.degree = (Polynomial.C α * hermite s d).degree := by
            rw [Polynomial.degree_eq_natDegree hp, Polynomial.degree_eq_natDegree (by
              intro h0; rw [h0, Polynomial.leadingCoeff_zero] at hlc_eq
              exact Polynomial.leadingCoeff_ne_zero.mpr hp hlc_eq), hd, hdeg_term]
          have hlt := Polynomial.degree_sub_lt_left hdeg_eq hp hlc_eq
          rw [Polynomial.degree_eq_natDegree hq0, Polynomial.degree_eq_natDegree hp, hd] at hlt
          exact WithBot.coe_lt_coe.mp hlt
      rcases hq_deg with hq0 | hqlt
      · refine ⟨d + 1, fun k => if k = d then α else 0, ?_⟩
        rw [Finset.sum_eq_single d (fun k _ hkd => by simp [hkd]) (by simp)]
        simp only [↓reduceIte]
        exact sub_eq_zero.mp hq0
      · obtain ⟨m, cm, hcm⟩ := ih q.natDegree hqlt q rfl
        let N := max m (d + 1)
        refine ⟨N, fun k => (if k < m then cm k else 0) + (if k = d then α else 0), ?_⟩
        have hsplit : ∑ k ∈ Finset.range N,
            Polynomial.C ((if k < m then cm k else 0) + (if k = d then α else 0)) * hermite s k =
            (∑ k ∈ Finset.range N, Polynomial.C (if k < m then cm k else 0) * hermite s k) +
            (∑ k ∈ Finset.range N, Polynomial.C (if k = d then α else 0) * hermite s k) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => by rw [map_add, add_mul]
        rw [hsplit]
        have hsum1 : ∑ k ∈ Finset.range N, Polynomial.C (if k < m then cm k else 0) * hermite s k = q := by
          rw [hcm]
          rw [← Finset.sum_subset (Finset.range_mono (le_max_left m (d + 1))) (fun k _ hk => by
            have hge : ¬ k < m := by simpa [Finset.mem_range] using hk
            simp [hge])]
          refine Finset.sum_congr rfl fun k hk => by simp [Finset.mem_range.mp hk]
        have hsum2 : ∑ k ∈ Finset.range N, Polynomial.C (if k = d then α else 0) * hermite s k =
            Polynomial.C α * hermite s d := by
          rw [Finset.sum_eq_single d (fun k _ hkd => by simp [hkd])
            (fun hd' => absurd (Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self d)
              (le_max_right m (d + 1)))) hd')]
          simp
        rw [hsum1, hsum2]
        dsimp only [q]; abel

def gauss2D (s0 s1 : ℝ) : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ where
  toFun f := ∑ e ∈ f.support, f.coeff e *
    (gaussMom (1 / (2 * s0)) (e 0) * gaussMom (1 / (2 * s1)) (e 1))
  map_add' f g := by
    have h1 : ∑ e ∈ f.support, f.coeff e *
        (gaussMom (1 / (2 * s0)) (e 0) * gaussMom (1 / (2 * s1)) (e 1)) =
        ∑ e ∈ f.support ∪ g.support, f.coeff e *
        (gaussMom (1 / (2 * s0)) (e 0) * gaussMom (1 / (2 * s1)) (e 1)) :=
      Finset.sum_subset Finset.subset_union_left fun e _ he => by
        rw [MvPolynomial.notMem_support_iff.mp he, zero_mul]
    have h2 : ∑ e ∈ g.support, g.coeff e *
        (gaussMom (1 / (2 * s0)) (e 0) * gaussMom (1 / (2 * s1)) (e 1)) =
        ∑ e ∈ f.support ∪ g.support, g.coeff e *
        (gaussMom (1 / (2 * s0)) (e 0) * gaussMom (1 / (2 * s1)) (e 1)) :=
      Finset.sum_subset Finset.subset_union_right fun e _ he => by
        rw [MvPolynomial.notMem_support_iff.mp he, zero_mul]
    have h3 : ∑ e ∈ (f + g).support, (f + g).coeff e *
        (gaussMom (1 / (2 * s0)) (e 0) * gaussMom (1 / (2 * s1)) (e 1)) =
        ∑ e ∈ f.support ∪ g.support, (f + g).coeff e *
        (gaussMom (1 / (2 * s0)) (e 0) * gaussMom (1 / (2 * s1)) (e 1)) :=
      Finset.sum_subset MvPolynomial.support_add fun e _ he => by
        rw [MvPolynomial.notMem_support_iff.mp he, zero_mul]
    rw [h1, h2, h3, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => by
      have hadd : (f + g).coeff e = f.coeff e + g.coeff e := by simp
      rw [hadd]
      ring
  map_smul' r f := by
    simp only [RingHom.id_apply, smul_eq_mul]
    have hcoeff : ∀ e, (r • f).coeff e = r * f.coeff e := fun e => by
      simp [smul_eq_mul]
    have hsub : (r • f).support ⊆ f.support := by
      intro e he
      rw [MvPolynomial.mem_support_iff, hcoeff] at he
      exact MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul he)
    have h1 : ∑ e ∈ (r • f).support, (r • f).coeff e *
        (gaussMom (1 / (2 * s0)) (e 0) * gaussMom (1 / (2 * s1)) (e 1)) =
        ∑ e ∈ f.support, (r • f).coeff e *
        (gaussMom (1 / (2 * s0)) (e 0) * gaussMom (1 / (2 * s1)) (e 1)) :=
      Finset.sum_subset hsub fun e _ he => by
        rw [MvPolynomial.notMem_support_iff.mp he, zero_mul]
    rw [h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => by rw [hcoeff]; ring

theorem gauss2D_monomial (s0 s1 : ℝ) (e : Fin 2 →₀ ℕ) (a : ℝ) :
    gauss2D s0 s1 (MvPolynomial.monomial e a) =
      a * (gaussMom (1 / (2 * s0)) (e 0) * gaussMom (1 / (2 * s1)) (e 1)) := by
  change ∑ d ∈ (MvPolynomial.monomial e a).support,
    (MvPolynomial.monomial e a).coeff d *
      (gaussMom (1 / (2 * s0)) (d 0) * gaussMom (1 / (2 * s1)) (d 1)) = _
  by_cases ha : a = 0
  · subst ha; simp
  · simp [MvPolynomial.support_monomial, ha, MvPolynomial.coeff_monomial]

theorem gauss2D_one (s0 s1 : ℝ) : gauss2D s0 s1 1 = 1 := by
  have h1 : (1 : MvPolynomial (Fin 2) ℝ) = MvPolynomial.monomial 0 1 := rfl
  rw [h1, gauss2D_monomial]
  simp [gaussMom]

theorem gauss2D_prod (s0 s1 : ℝ) (p q : Polynomial ℝ) :
    gauss2D s0 s1 (Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) p *
        Polynomial.aeval (MvPolynomial.X (1 : Fin 2)) q) =
      gauss1D s0 p * gauss1D s1 q := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ => simp only [map_add, add_mul, h₁, h₂]
  | monomial m a =>
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ h₁ h₂ => simp only [map_add, mul_add, h₁, h₂]
    | monomial n b =>
      simp only [Polynomial.aeval_monomial, algebraMap_eq, gauss1D_monomial]
      have hmon : (MvPolynomial.C a * MvPolynomial.X (0 : Fin 2) ^ m) *
          (MvPolynomial.C b * MvPolynomial.X (1 : Fin 2) ^ n) =
          MvPolynomial.monomial (Finsupp.single (0 : Fin 2) m + Finsupp.single (1 : Fin 2) n) (a * b) := by
        rw [← MvPolynomial.monomial_zero', MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial,
          MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial]
        simp
      rw [hmon, gauss2D_monomial]
      simp only [add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
        Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero, zero_add]
      ring

theorem gauss2D_pos {s0 s1 : ℝ} (hs0 : 0 < s0) (hs1 : 0 < s1) (f : MvPolynomial (Fin 2) ℝ) :
    0 ≤ gauss2D s0 s1 (f * f) := by

  have hexp : ∃ (M K : ℕ) (c : ℕ → ℕ → ℝ),
      f = ∑ j ∈ Finset.range M, ∑ k ∈ Finset.range K,
        MvPolynomial.C (c j k) *
          Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) (hermite s0 j) *
          Polynomial.aeval (MvPolynomial.X (1 : Fin 2)) (hermite s1 k) := by
    induction f using MvPolynomial.induction_on' with
    | add f₁ f₂ h₁ h₂ =>
      obtain ⟨M₁, K₁, c₁, hf₁⟩ := h₁
      obtain ⟨M₂, K₂, c₂, hf₂⟩ := h₂
      refine ⟨max M₁ M₂, max K₁ K₂, fun j k =>
        (if j < M₁ ∧ k < K₁ then c₁ j k else 0) + (if j < M₂ ∧ k < K₂ then c₂ j k else 0), ?_⟩
      have hsum : ∀ (M' K' : ℕ) (hM : M' ≤ max M₁ M₂) (hK : K' ≤ max K₁ K₂) (c' : ℕ → ℕ → ℝ),
          ∑ j ∈ Finset.range (max M₁ M₂), ∑ k ∈ Finset.range (max K₁ K₂),
            MvPolynomial.C (if j < M' ∧ k < K' then c' j k else 0) *
              Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) (hermite s0 j) *
              Polynomial.aeval (MvPolynomial.X (1 : Fin 2)) (hermite s1 k) =
          ∑ j ∈ Finset.range M', ∑ k ∈ Finset.range K',
            MvPolynomial.C (c' j k) *
              Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) (hermite s0 j) *
              Polynomial.aeval (MvPolynomial.X (1 : Fin 2)) (hermite s1 k) := by
        intro M' K' hM hK c'
        have h1 : ∑ j ∈ Finset.range M', ∑ k ∈ Finset.range (max K₁ K₂),
            MvPolynomial.C (if j < M' ∧ k < K' then c' j k else 0) *
              Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) (hermite s0 j) *
              Polynomial.aeval (MvPolynomial.X (1 : Fin 2)) (hermite s1 k) =
          ∑ j ∈ Finset.range (max M₁ M₂), ∑ k ∈ Finset.range (max K₁ K₂),
            MvPolynomial.C (if j < M' ∧ k < K' then c' j k else 0) *
              Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) (hermite s0 j) *
              Polynomial.aeval (MvPolynomial.X (1 : Fin 2)) (hermite s1 k) := by
          refine Finset.sum_subset (Finset.range_mono hM) fun j _ hj => ?_
          have hj' : ¬ j < M' := by simpa [Finset.mem_range] using hj
          exact Finset.sum_eq_zero fun k _ => by simp [hj']
        rw [← h1]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj' : j < M' := Finset.mem_range.mp hj
        have h2 : ∑ k ∈ Finset.range K',
            MvPolynomial.C (if j < M' ∧ k < K' then c' j k else 0) *
              Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) (hermite s0 j) *
              Polynomial.aeval (MvPolynomial.X (1 : Fin 2)) (hermite s1 k) =
          ∑ k ∈ Finset.range (max K₁ K₂),
            MvPolynomial.C (if j < M' ∧ k < K' then c' j k else 0) *
              Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) (hermite s0 j) *
              Polynomial.aeval (MvPolynomial.X (1 : Fin 2)) (hermite s1 k) := by
          refine Finset.sum_subset (Finset.range_mono hK) fun k _ hk => ?_
          have hk' : ¬ k < K' := by simpa [Finset.mem_range] using hk
          simp [hk']
        rw [← h2]
        refine Finset.sum_congr rfl fun k hk => ?_
        simp [hj', Finset.mem_range.mp hk]
      have hsplit : ∑ j ∈ Finset.range (max M₁ M₂), ∑ k ∈ Finset.range (max K₁ K₂),
          MvPolynomial.C ((if j < M₁ ∧ k < K₁ then c₁ j k else 0) +
            (if j < M₂ ∧ k < K₂ then c₂ j k else 0)) *
            Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) (hermite s0 j) *
            Polynomial.aeval (MvPolynomial.X (1 : Fin 2)) (hermite s1 k) =
          (∑ j ∈ Finset.range (max M₁ M₂), ∑ k ∈ Finset.range (max K₁ K₂),
            MvPolynomial.C (if j < M₁ ∧ k < K₁ then c₁ j k else 0) *
              Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) (hermite s0 j) *
              Polynomial.aeval (MvPolynomial.X (1 : Fin 2)) (hermite s1 k)) +
          (∑ j ∈ Finset.range (max M₁ M₂), ∑ k ∈ Finset.range (max K₁ K₂),
            MvPolynomial.C (if j < M₂ ∧ k < K₂ then c₂ j k else 0) *
              Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) (hermite s0 j) *
              Polynomial.aeval (MvPolynomial.X (1 : Fin 2)) (hermite s1 k)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => by rw [map_add]; ring
      rw [hsplit, hsum M₁ K₁ (le_max_left _ _) (le_max_left _ _) c₁,
        hsum M₂ K₂ (le_max_right _ _) (le_max_right _ _) c₂, ← hf₁, ← hf₂]
    | monomial e a =>
      obtain ⟨M, c0, hc0⟩ := hermite_span hs0.ne' (Polynomial.X ^ (e 0))
      obtain ⟨K, c1, hc1⟩ := hermite_span hs1.ne' (Polynomial.X ^ (e 1))
      refine ⟨M, K, fun j k => a * c0 j * c1 k, ?_⟩
      have he : MvPolynomial.monomial e a =
          MvPolynomial.C a *
            Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) ((Polynomial.X : Polynomial ℝ) ^ (e 0)) *
            Polynomial.aeval (MvPolynomial.X (1 : Fin 2)) ((Polynomial.X : Polynomial ℝ) ^ (e 1)) := by
        have heq : e = Finsupp.single (0 : Fin 2) (e 0) + Finsupp.single (1 : Fin 2) (e 1) := by
          ext i; fin_cases i <;> simp
        simp only [map_pow, Polynomial.aeval_X, ← MvPolynomial.monomial_zero',
          MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, zero_add, mul_one]
        exact congrArg (fun d => MvPolynomial.monomial d a) heq
      rw [he, hc0, hc1]
      simp only [map_sum, map_mul, Polynomial.aeval_C, algebraMap_eq]
      rw [show MvPolynomial.C a *
            (∑ x ∈ Finset.range M, MvPolynomial.C (c0 x) *
              Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) (hermite s0 x)) =
            ∑ x ∈ Finset.range M, MvPolynomial.C a * (MvPolynomial.C (c0 x) *
              Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) (hermite s0 x)) by
          rw [Finset.mul_sum],
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
  obtain ⟨M, K, c, hf⟩ := hexp
  have hsq : gauss2D s0 s1 (f * f) =
      ∑ j ∈ Finset.range M, ∑ k ∈ Finset.range K,
        c j k ^ 2 * ((2 * s0) ^ j * (Nat.factorial j : ℝ)) *
          ((2 * s1) ^ k * (Nat.factorial k : ℝ)) := by
    conv_lhs => rw [hf]
    rw [Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mul_sum, map_sum]
    have hinner :
        ∑ j' ∈ Finset.range M, ∑ k' ∈ Finset.range K,
          gauss2D s0 s1 (MvPolynomial.C (c j k) *
              Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) (hermite s0 j) *
              Polynomial.aeval (MvPolynomial.X (1 : Fin 2)) (hermite s1 k) *
            (MvPolynomial.C (c j' k') *
              Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) (hermite s0 j') *
              Polynomial.aeval (MvPolynomial.X (1 : Fin 2)) (hermite s1 k'))) =
        c j k ^ 2 * ((2 * s0) ^ j * (Nat.factorial j : ℝ)) *
          ((2 * s1) ^ k * (Nat.factorial k : ℝ)) := by
      have hterm (j' k' : ℕ) :
          gauss2D s0 s1 (MvPolynomial.C (c j k) *
              Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) (hermite s0 j) *
              Polynomial.aeval (MvPolynomial.X (1 : Fin 2)) (hermite s1 k) *
            (MvPolynomial.C (c j' k') *
              Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) (hermite s0 j') *
              Polynomial.aeval (MvPolynomial.X (1 : Fin 2)) (hermite s1 k'))) =
          (c j k * c j' k') *
            ((if j = j' then (2 * s0) ^ j * (Nat.factorial j : ℝ) else 0) *
             (if k = k' then (2 * s1) ^ k * (Nat.factorial k : ℝ) else 0)) := by
        have hrw : MvPolynomial.C (c j k) *
              Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) (hermite s0 j) *
              Polynomial.aeval (MvPolynomial.X (1 : Fin 2)) (hermite s1 k) *
            (MvPolynomial.C (c j' k') *
              Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) (hermite s0 j') *
              Polynomial.aeval (MvPolynomial.X (1 : Fin 2)) (hermite s1 k')) =
            (c j k * c j' k') •
              (Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) (hermite s0 j * hermite s0 j') *
               Polynomial.aeval (MvPolynomial.X (1 : Fin 2)) (hermite s1 k * hermite s1 k')) := by
          simp only [map_mul, Algebra.smul_def, algebraMap_eq]
          ring
        rw [hrw, map_smul, smul_eq_mul, gauss2D_prod, hermite_orth hs0.ne', hermite_orth hs1.ne']
      simp only [hterm]
      rw [Finset.sum_eq_single j (fun j' _ hj' => Finset.sum_eq_zero fun k' _ => by
          simp [Ne.symm hj']) (fun h => absurd hj h)]
      rw [Finset.sum_eq_single k (fun k' _ hk' => by simp [Ne.symm hk'])
        (fun h => absurd hk h)]
      simp only [↓reduceIte]
      ring
    simpa only [Finset.mul_sum, map_sum] using hinner
  rw [hsq]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity

theorem gauss2D_pderiv0 {s0 s1 : ℝ} (hs0 : s0 ≠ 0) (f : MvPolynomial (Fin 2) ℝ) :
    gauss2D s0 s1 (MvPolynomial.pderiv 0 f) = 2 * s0 * gauss2D s0 s1 (MvPolynomial.X 0 * f) := by
  induction f using MvPolynomial.induction_on' with
  | add f g hf hg => simp only [map_add, mul_add, hf, hg]
  | monomial e a =>
    rw [MvPolynomial.pderiv_monomial, gauss2D_monomial,
      show MvPolynomial.X (0 : Fin 2) * MvPolynomial.monomial e a =
        MvPolynomial.monomial (e + Finsupp.single 0 1) a by
        rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, add_comm, one_mul],
      gauss2D_monomial]
    simp only [Finsupp.tsub_apply, add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), tsub_zero, add_zero]
    rw [gaussMom_succ_eq]
    have h2s : 2 * s0 ≠ 0 := mul_ne_zero (by norm_num) hs0
    field_simp

theorem gauss2D_pderiv1 {s0 s1 : ℝ} (hs1 : s1 ≠ 0) (f : MvPolynomial (Fin 2) ℝ) :
    gauss2D s0 s1 (MvPolynomial.pderiv 1 f) = 2 * s1 * gauss2D s0 s1 (MvPolynomial.X 1 * f) := by
  induction f using MvPolynomial.induction_on' with
  | add f g hf hg => simp only [map_add, mul_add, hf, hg]
  | monomial e a =>
    rw [MvPolynomial.pderiv_monomial, gauss2D_monomial,
      show MvPolynomial.X (1 : Fin 2) * MvPolynomial.monomial e a =
        MvPolynomial.monomial (e + Finsupp.single 1 1) a by
        rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, add_comm, one_mul],
      gauss2D_monomial]
    simp only [Finsupp.tsub_apply, add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), tsub_zero, add_zero]
    rw [gaussMom_succ_eq]
    have h2s : 2 * s1 ≠ 0 := mul_ne_zero (by norm_num) hs1
    field_simp

private theorem pderiv_smul (i : Fin 2) (c : ℝ) (f : MvPolynomial (Fin 2) ℝ) :
    MvPolynomial.pderiv i (c • f) = c • MvPolynomial.pderiv i f :=
  (MvPolynomial.pderiv i).toLinearMap.map_smul c f

private theorem pderiv_one (i : Fin 2) :
    MvPolynomial.pderiv i (1 : MvPolynomial (Fin 2) ℝ) = 0 :=
  Derivation.map_one_eq_zero _

def rotX (i : Fin 2) : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] MvPolynomial (Fin 2) ℝ :=
  if i = 0 then
    (1 / Real.sqrt 2) • ((MvPolynomial.pderiv (0 : Fin 2)).toLinearMap +
      (MvPolynomial.pderiv (1 : Fin 2)).toLinearMap)
  else
    (1 / Real.sqrt 2) • ((MvPolynomial.pderiv (0 : Fin 2)).toLinearMap -
      (MvPolynomial.pderiv (1 : Fin 2)).toLinearMap)

private theorem rotX_zero (f : MvPolynomial (Fin 2) ℝ) :
    rotX 0 f = (1 / Real.sqrt 2) • (MvPolynomial.pderiv 0 f + MvPolynomial.pderiv 1 f) := rfl

private theorem rotX_one (f : MvPolynomial (Fin 2) ℝ) :
    rotX 1 f = (1 / Real.sqrt 2) • (MvPolynomial.pderiv 0 f - MvPolynomial.pderiv 1 f) := by
  unfold rotX
  simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
  rfl

private theorem pderiv_comm (i j : Fin 2) (f : MvPolynomial (Fin 2) ℝ) :
    MvPolynomial.pderiv i (MvPolynomial.pderiv j f) =
      MvPolynomial.pderiv j (MvPolynomial.pderiv i f) := by
  induction f using MvPolynomial.induction_on' with
  | add f g hf hg => simp only [map_add, hf, hg]
  | monomial e a =>
    simp only [MvPolynomial.pderiv_monomial]
    by_cases hij : i = j
    · subst hij; rfl
    · simp only [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hij,
        Finsupp.single_eq_of_ne (Ne.symm hij), tsub_zero]
      congr 1
      · ext k; simp [tsub_right_comm]
      · ring

private theorem lap_rotX (f : MvPolynomial (Fin 2) ℝ) :
    lap rotX f =
      MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 f) +
        MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 f) := by
  unfold lap
  rw [Fin.sum_univ_two, rotX_zero, rotX_zero, rotX_one, rotX_one]
  simp only [pderiv_smul, map_add, map_sub, smul_add, smul_sub, smul_smul, pderiv_comm 1 0]
  have hhalf : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = (1 / 2 : ℝ) := by
    rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
  simp only [hhalf, ← smul_add, ← smul_sub]
  have hsum :
      (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 f) +
        MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 f) +
        (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 f) +
          MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 f))) +
      (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 f) -
        MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 f) -
        (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 f) -
          MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 f))) =
      (2 : ℝ) • (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 f) +
        MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 f)) := by
    rw [two_smul]; abel
  rw [hsum, smul_smul]
  norm_num

private theorem grad_rotX (f g : MvPolynomial (Fin 2) ℝ) :
    grad rotX f g =
      MvPolynomial.pderiv 0 f * MvPolynomial.pderiv 0 g +
        MvPolynomial.pderiv 1 f * MvPolynomial.pderiv 1 g := by
  unfold grad
  rw [Fin.sum_univ_two, rotX_zero, rotX_zero, rotX_one, rotX_one]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
  have hhalf : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = (1 / 2 : ℝ) := by
    rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
  rw [hhalf, ← smul_add]
  have hsum :
      (MvPolynomial.pderiv 0 f + MvPolynomial.pderiv 1 f) *
        (MvPolynomial.pderiv 0 g + MvPolynomial.pderiv 1 g) +
      (MvPolynomial.pderiv 0 f - MvPolynomial.pderiv 1 f) *
        (MvPolynomial.pderiv 0 g - MvPolynomial.pderiv 1 g) =
      (2 : ℝ) • (MvPolynomial.pderiv 0 f * MvPolynomial.pderiv 0 g +
        MvPolynomial.pderiv 1 f * MvPolynomial.pderiv 1 g) := by
    rw [two_smul]; ring
  rw [hsum, smul_smul]
  norm_num

private theorem pderiv_X_sq (i j : Fin 2) :
    MvPolynomial.pderiv i (MvPolynomial.X j ^ 2 : MvPolynomial (Fin 2) ℝ) =
      if i = j then (2 : ℝ) • MvPolynomial.X j else 0 := by
  simp only [sq, Derivation.leibniz, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    simp [two_smul]
  · simp [hij, MvPolynomial.pderiv_X_of_ne (Ne.symm hij)]

private theorem pderiv_ell0 (s0 s1 : ℝ) :
    MvPolynomial.pderiv (0 : Fin 2)
        (-(s0 / 2 : ℝ) • (MvPolynomial.X (0 : Fin 2) ^ 2 : MvPolynomial (Fin 2) ℝ) -
          (s1 / 2 : ℝ) • (MvPolynomial.X (1 : Fin 2) ^ 2)) =
      (-s0 : ℝ) • MvPolynomial.X (0 : Fin 2) := by
  rw [map_sub, pderiv_smul, pderiv_smul, pderiv_X_sq, pderiv_X_sq]
  simp only [↓reduceIte, show (0 : Fin 2) ≠ 1 by decide, smul_zero, sub_zero, smul_smul]
  congr 1; ring

private theorem pderiv_ell1 (s0 s1 : ℝ) :
    MvPolynomial.pderiv (1 : Fin 2)
        (-(s0 / 2 : ℝ) • (MvPolynomial.X (0 : Fin 2) ^ 2 : MvPolynomial (Fin 2) ℝ) -
          (s1 / 2 : ℝ) • (MvPolynomial.X (1 : Fin 2) ^ 2)) =
      (-s1 : ℝ) • MvPolynomial.X (1 : Fin 2) := by
  rw [map_sub, pderiv_smul, pderiv_smul, pderiv_X_sq, pderiv_X_sq]
  simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, smul_zero, zero_sub, smul_smul, ← neg_smul]
  congr 1; ring

def coupledGaussianCore (s0 s1 : ℝ) (hs0 : 0 < s0) (hs1 : 0 < s1) :
    Core (Fin 2) (MvPolynomial (Fin 2) ℝ) where
  X := rotX
  avg := gauss2D s0 s1
  ℓ := -(s0 / 2 : ℝ) • (MvPolynomial.X 0 ^ 2) - (s1 / 2 : ℝ) • (MvPolynomial.X 1 ^ 2)
  V := (s0 ^ 2 : ℝ) • (MvPolynomial.X 0 ^ 2) + (s1 ^ 2 : ℝ) • (MvPolynomial.X 1 ^ 2)
  E₀ := s0 + s1
  one := gauss2D_one s0 s1
  pos := gauss2D_pos hs0 hs1
  product := by
    intro i f g
    match i with
    | 0 =>
      rw [rotX_zero, rotX_zero, rotX_zero]
      simp only [Derivation.leibniz, smul_eq_mul, Algebra.smul_def]
      ring
    | 1 =>
      rw [rotX_one, rotX_one, rotX_one]
      simp only [Derivation.leibniz, smul_eq_mul, Algebra.smul_def]
      ring
  killing := by
    intro i f
    rw [lap_rotX, lap_rotX]
    match i with
    | 0 =>
      rw [rotX_zero, rotX_zero]
      simp only [map_add, pderiv_smul, smul_add, pderiv_comm 1 0]
      abel
    | 1 =>
      rw [rotX_one, rotX_one]
      simp only [map_add, map_sub, pderiv_smul, smul_add, smul_sub, pderiv_comm 1 0]
      abel
  parts := by
    intro i f
    match i with
    | 0 =>
      rw [rotX_zero, rotX_zero, pderiv_ell0, pderiv_ell1]
      simp only [map_smul, map_add, add_mul, smul_mul_assoc, smul_eq_mul,
        gauss2D_pderiv0 hs0.ne', gauss2D_pderiv1 hs1.ne']
      ring
    | 1 =>
      rw [rotX_one, rotX_one, pderiv_ell0, pderiv_ell1]
      simp only [map_smul, map_sub, sub_mul, smul_mul_assoc, smul_eq_mul,
        gauss2D_pderiv0 hs0.ne', gauss2D_pderiv1 hs1.ne']
      ring
  ground := by
    rw [lap_rotX, grad_rotX, pderiv_ell0, pderiv_ell1, pderiv_smul, pderiv_smul,
      MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_self]
    simp only [Algebra.smul_def, map_neg, map_add, map_pow]
    ring

theorem coupledGaussian_floor_eq {s0 s1 : ℝ} (hs0 : 0 < s0) (hs1 : 0 < s1) (hlt : s0 < s1) :
    let C := coupledGaussianCore s0 s1 hs0 hs1
    let f : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0
    (∀ i, 0 < C.stiffness i) ∧
    C.avg (grad C.X f f) = 1 ∧
    C.avg (C.H f * C.H f) = 2 * s0 ∧
    C.floor f = 2 * s0 * (s0 ^ 4 + 2 * s0 * s1 ^ 3 - s1 ^ 4) / (s0 ^ 4 + s1 ^ 4) := by
  intro C f
  have hX0 : ∀ i : Fin 2, C.X i f = (1 / Real.sqrt 2 : ℝ) • (1 : MvPolynomial (Fin 2) ℝ) := by
    intro i
    fin_cases i
    · change rotX 0 (MvPolynomial.X 0) = _
      rw [rotX_zero, MvPolynomial.pderiv_X_self,
        MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero]
    · change rotX 1 (MvPolynomial.X 0) = _
      rw [rotX_one, MvPolynomial.pderiv_X_self,
        MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), sub_zero]
  have hX0_const (i j : Fin 2) : C.X j (C.X i f) = 0 := by
    rw [hX0 i, map_smul]
    fin_cases j
    · change (1 / Real.sqrt 2 : ℝ) • rotX 0 1 = 0
      rw [rotX_zero, pderiv_one, pderiv_one]; simp
    · change (1 / Real.sqrt 2 : ℝ) • rotX 1 1 = 0
      rw [rotX_one, pderiv_one, pderiv_one]; simp
  have hraw (i : Fin 2) : C.raw f i = 0 := by
    unfold Core.raw grad
    simp [hX0_const]
  have hgradf : grad C.X f f = 1 := by
    change grad rotX (MvPolynomial.X 0) (MvPolynomial.X 0) = 1
    rw [grad_rotX]
    simp [MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
  have hdir : C.avg (grad C.X f f) = 1 := by
    rw [hgradf]; exact C.one
  have havg_x0sq : gauss2D s0 s1 (MvPolynomial.X 0 * MvPolynomial.X 0) = 1 / (2 * s0) := by
    rw [← sq, MvPolynomial.X_pow_eq_monomial, gauss2D_monomial]
    simp [gaussMom]
  have havg_x1sq : gauss2D s0 s1 (MvPolynomial.X 1 * MvPolynomial.X 1) = 1 / (2 * s1) := by
    rw [← sq, MvPolynomial.X_pow_eq_monomial, gauss2D_monomial]
    simp [gaussMom]
  have havg_x01 : gauss2D s0 s1 (MvPolynomial.X 0 * MvPolynomial.X 1) = 0 := by
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, gauss2D_monomial]
    simp [gaussMom]
  have havg_x10 : gauss2D s0 s1 (MvPolynomial.X 1 * MvPolynomial.X 0) = 0 := by
    rw [mul_comm]; exact havg_x01
  have hHf : C.H f = (2 * s0 : ℝ) • MvPolynomial.X 0 := by
    unfold Core.H
    change -lap rotX (MvPolynomial.X 0) -
      (grad rotX C.ℓ (MvPolynomial.X 0) + grad rotX C.ℓ (MvPolynomial.X 0)) = _
    rw [lap_rotX, grad_rotX]
    have hd0 : MvPolynomial.pderiv 0 C.ℓ = (-s0 : ℝ) • MvPolynomial.X 0 := by
      change MvPolynomial.pderiv 0
        (-(s0 / 2 : ℝ) • (MvPolynomial.X 0 ^ 2) - (s1 / 2 : ℝ) • (MvPolynomial.X 1 ^ 2)) = _
      rw [map_sub, pderiv_smul, pderiv_smul, pderiv_X_sq, pderiv_X_sq]
      simp only [↓reduceIte, show (0 : Fin 2) ≠ 1 by decide, smul_zero, sub_zero, smul_smul]
      congr 1; ring
    rw [hd0, MvPolynomial.pderiv_X_self,
      MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
      pderiv_one, map_zero, add_zero, neg_zero, zero_sub, mul_one, mul_zero, add_zero,
      ← add_smul, ← neg_smul]
    congr 1; ring
  have hH2 : C.avg (C.H f * C.H f) = 2 * s0 := by
    rw [hHf, smul_mul_assoc, mul_smul_comm, smul_smul, map_smul, smul_eq_mul]
    change (2 * s0 * (2 * s0)) * gauss2D s0 s1 (MvPolynomial.X 0 * MvPolynomial.X 0) = 2 * s0
    rw [havg_x0sq]
    field_simp
  have hdV0 : MvPolynomial.pderiv 0 C.V = (2 * s0 ^ 2 : ℝ) • MvPolynomial.X 0 := by
    change MvPolynomial.pderiv 0
      ((s0 ^ 2 : ℝ) • (MvPolynomial.X 0 ^ 2) + (s1 ^ 2 : ℝ) • (MvPolynomial.X 1 ^ 2)) = _
    rw [map_add, pderiv_smul, pderiv_smul, pderiv_X_sq, pderiv_X_sq]
    simp only [↓reduceIte, show (0 : Fin 2) ≠ 1 by decide, smul_zero, add_zero, smul_smul]
    congr 1; ring
  have hdV1 : MvPolynomial.pderiv 1 C.V = (2 * s1 ^ 2 : ℝ) • MvPolynomial.X 1 := by
    change MvPolynomial.pderiv 1
      ((s0 ^ 2 : ℝ) • (MvPolynomial.X 0 ^ 2) + (s1 ^ 2 : ℝ) • (MvPolynomial.X 1 ^ 2)) = _
    rw [map_add, pderiv_smul, pderiv_smul, pderiv_X_sq, pderiv_X_sq]
    simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, smul_zero, zero_add, smul_smul]
    congr 1; ring
  have hsqrt2 : (1 / Real.sqrt 2) * 2 = Real.sqrt 2 := by
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp; linarith
  have hF0 : C.force 0 =
      (-(Real.sqrt 2 * s0 ^ 2) : ℝ) • MvPolynomial.X 0 +
        (-(Real.sqrt 2 * s1 ^ 2) : ℝ) • MvPolynomial.X 1 := by
    change -(rotX 0 C.V) = _
    rw [rotX_zero, hdV0, hdV1, smul_add, smul_smul, smul_smul, neg_add, ← neg_smul, ← neg_smul]
    congr 2
    · rw [show -(1 / Real.sqrt 2 * (2 * s0 ^ 2)) = -((1 / Real.sqrt 2 * 2) * s0 ^ 2) by ring, hsqrt2]
    · rw [show -(1 / Real.sqrt 2 * (2 * s1 ^ 2)) = -((1 / Real.sqrt 2 * 2) * s1 ^ 2) by ring, hsqrt2]
  have hF1 : C.force 1 =
      (-(Real.sqrt 2 * s0 ^ 2) : ℝ) • MvPolynomial.X 0 +
        (Real.sqrt 2 * s1 ^ 2 : ℝ) • MvPolynomial.X 1 := by
    change -(rotX 1 C.V) = _
    rw [rotX_one, hdV0, hdV1, smul_sub, smul_smul, smul_smul, neg_sub, sub_eq_add_neg, add_comm, ← neg_smul]
    congr 2
    · rw [show -(1 / Real.sqrt 2 * (2 * s0 ^ 2)) = -((1 / Real.sqrt 2 * 2) * s0 ^ 2) by ring, hsqrt2]
    · rw [show 1 / Real.sqrt 2 * (2 * s1 ^ 2) = (1 / Real.sqrt 2 * 2) * s1 ^ 2 by ring, hsqrt2]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hstiff (i : Fin 2) : C.stiffness i = 2 * (s0 ^ 4 + s1 ^ 4) := by
    unfold Core.stiffness
    change gauss2D s0 s1 (grad rotX (C.force i) (C.force i)) = _
    rw [grad_rotX]
    fin_cases i
    · change gauss2D s0 s1 (MvPolynomial.pderiv 0 (C.force 0) * MvPolynomial.pderiv 0 (C.force 0) +
        MvPolynomial.pderiv 1 (C.force 0) * MvPolynomial.pderiv 1 (C.force 0)) = _
      rw [hF0]
      simp only [map_add, pderiv_smul, MvPolynomial.pderiv_X_self,
        MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
        MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
        smul_zero, add_zero, zero_add, mul_smul_comm, smul_smul, mul_one,
        map_smul, smul_eq_mul, gauss2D_one]
      ring_nf; rw [hsq2]; ring
    · change gauss2D s0 s1 (MvPolynomial.pderiv 0 (C.force 1) * MvPolynomial.pderiv 0 (C.force 1) +
        MvPolynomial.pderiv 1 (C.force 1) * MvPolynomial.pderiv 1 (C.force 1)) = _
      rw [hF1]
      simp only [map_add, pderiv_smul, MvPolynomial.pderiv_X_self,
        MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
        MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
        smul_zero, add_zero, zero_add, mul_smul_comm, smul_smul, mul_one,
        map_smul, smul_eq_mul, gauss2D_one]
      ring_nf; rw [hsq2]; ring
  have hcontact (i : Fin 2) : C.contactCost i = (s0 ^ 2 + s1 ^ 2) / 2 := by
    unfold Core.contactCost
    change -gauss2D s0 s1 (rotX i (C.force i)) / 2 = _
    fin_cases i
    · change -gauss2D s0 s1 (rotX 0 (C.force 0)) / 2 = _
      rw [rotX_zero, hF0]
      simp only [map_add, pderiv_smul, MvPolynomial.pderiv_X_self,
        MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
        MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
        smul_zero, add_zero, zero_add, map_smul, smul_eq_mul, gauss2D_one]
      field_simp; ring
    · change -gauss2D s0 s1 (rotX 1 (C.force 1)) / 2 = _
      rw [rotX_one, hF1]
      simp only [map_add, map_sub, pderiv_smul, MvPolynomial.pderiv_X_self,
        MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
        MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
        smul_zero, add_zero, zero_add, map_smul, smul_eq_mul, gauss2D_one]
      field_simp; ring
  have hpower (i : Fin 2) : C.power i = s0 ^ 3 + s1 ^ 3 := by
    unfold Core.power
    change gauss2D s0 s1 (C.force i * C.force i) = _
    fin_cases i
    · change gauss2D s0 s1 (C.force 0 * C.force 0) = _
      rw [hF0]
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, map_add, map_smul,
        smul_eq_mul, havg_x0sq, havg_x1sq, havg_x01, havg_x10, mul_zero, add_zero, zero_add]
      field_simp; ring_nf; rw [hsq2]
    · change gauss2D s0 s1 (C.force 1 * C.force 1) = _
      rw [hF1]
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, map_add, map_smul,
        smul_eq_mul, havg_x0sq, havg_x1sq, havg_x01, havg_x10, mul_zero, add_zero, zero_add]
      field_simp; ring_nf; rw [hsq2]
  have hcoup (i : Fin 2) : C.coupling f i = -s0 ^ 2 := by
    unfold Core.coupling
    change gauss2D s0 s1 (C.X i f * grad rotX (C.force i) (MvPolynomial.X 0)) = _
    rw [hX0 i, grad_rotX]
    fin_cases i
    · change gauss2D s0 s1 ((1 / Real.sqrt 2 : ℝ) • (1 : MvPolynomial (Fin 2) ℝ) *
        (MvPolynomial.pderiv 0 (C.force 0) * MvPolynomial.pderiv 0 (MvPolynomial.X 0) +
         MvPolynomial.pderiv 1 (C.force 0) * MvPolynomial.pderiv 1 (MvPolynomial.X 0))) = _
      rw [hF0]
      simp only [map_add, pderiv_smul, MvPolynomial.pderiv_X_self,
        MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
        MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
        smul_zero, add_zero, mul_one, mul_zero, smul_mul_assoc,
        one_mul, map_smul, smul_eq_mul, gauss2D_one]
      field_simp
    · change gauss2D s0 s1 ((1 / Real.sqrt 2 : ℝ) • (1 : MvPolynomial (Fin 2) ℝ) *
        (MvPolynomial.pderiv 0 (C.force 1) * MvPolynomial.pderiv 0 (MvPolynomial.X 0) +
         MvPolynomial.pderiv 1 (C.force 1) * MvPolynomial.pderiv 1 (MvPolynomial.X 0))) = _
      rw [hF1]
      simp only [map_add, pderiv_smul, MvPolynomial.pderiv_X_self,
        MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
        MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
        smul_zero, add_zero, mul_one, mul_zero, smul_mul_assoc,
        one_mul, map_smul, smul_eq_mul, gauss2D_one]
      field_simp
  have hquart (i : Fin 2) : C.quartic f i = 1 / 2 := by
    unfold Core.quartic
    rw [hX0 i, hgradf, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul, mul_one, map_smul,
      smul_eq_mul, C.one, mul_one, one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
  have hstiff_pos (i : Fin 2) : 0 < C.stiffness i := by
    rw [hstiff i]; positivity
  refine ⟨hstiff_pos, hdir, hH2, ?_⟩
  have hupper (i : Fin 2) :
      C.upper f i = (-(s0 ^ 2 * (s0 ^ 3 + s1 ^ 3)) + s0 * s1 ^ 3 * (s1 - s0)) /
        (2 * (s0 ^ 4 + s1 ^ 4)) := by
    unfold Core.upper Core.defect Core.spread
    rw [hstiff i, hcontact i, hpower i, hcoup i, hquart i]
    have hprod : (2 * (s0 ^ 4 + s1 ^ 4) * ((s0 ^ 2 + s1 ^ 2) / 2) - (s0 ^ 3 + s1 ^ 3) ^ 2) *
        (2 * (s0 ^ 4 + s1 ^ 4) * (1 / 2) - (-s0 ^ 2) ^ 2) =
        (s0 * s1 ^ 3 * (s1 - s0)) ^ 2 := by ring
    have hnn : 0 ≤ s0 * s1 ^ 3 * (s1 - s0) := by
      have h1 : 0 < s0 * s1 ^ 3 := mul_pos hs0 (pow_pos hs1 3)
      nlinarith only [h1, hlt]
    rw [hprod, Real.sqrt_sq hnn]
    ring
  unfold Core.floor
  simp only [Fin.sum_univ_two, hraw, hupper, zero_sub]
  field_simp; ring

theorem coupledGaussian_floor_neg :
    let C := coupledGaussianCore 1 4 zero_lt_one (by norm_num)
    let f : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0
    (∀ i, 0 < C.stiffness i) ∧
    C.avg (grad C.X f f) = 1 ∧
    C.avg (C.H f * C.H f) = 2 ∧
    C.floor f = -254 / 257 ∧
    C.floor f < 0 := by
  have h := coupledGaussian_floor_eq (s0 := 1) (s1 := 4) zero_lt_one (by norm_num) (by norm_num)
  refine ⟨h.1, h.2.1, ?_, ?_, ?_⟩
  · linarith only [h.2.2.1]
  · rw [h.2.2.2]; norm_num
  · rw [h.2.2.2]; norm_num

end CoupledGaussianCounterexample

end YMMassGap.Vacuum.Magnetic
