module

public import su2_separation.section2_3_cert

/-
Sharp Peter-Weyl Mixed-Spin Bounds, Directed-Rounding Split Soundness, and
Beta = 513/500 = 1.026 Non-Abelian Separation Bridge

This module formalizes the mathematical upgrades that extend the certified
L = 4 4D Wilson SU(2) vs U(1) separation frontier from beta = 1.022 to
beta = 513/500 = 1.026, with zero sorry, zero custom axioms, and zero
native_decide:

1. Universal sharp Peter-Weyl mixed-spin constant sharpCom:
   1 (k = 1), 2 * sqrt 2 (k = 2), 503/100 (k = 3), 19 * k^2 (k >= 4),
   verified exhaustively by pure kernel decide across all 945 splits for
   k_i in {1, 2, 3} (t = 1, 2, 3; q <= 6 - 2t) together with the analytic
   reduction for all unbounded tuples containing any leg with k >= 4.
2. IEEE-754 FE_UPWARD negative-sign split upper bound
   (fe_upward_split_upper_bound) and split-degree simple-cycle plus
   no-8-ALL superset domination (exact_dfs_superset_split_sound).
3. Literal real Bessel and character-ratio enclosures at beta = 513/500
   (literal_su2_u1_bessel_enclosures_1026).
4. Unconditional DMAX = 3 exact 6j^2 SU(2) bare contraction, unconditional
   4D Wilson U(1) divergence, and unconditional Haar-matched Abelianized
   SU(2) global failure for all continuous (c4, c3) > 0 at beta = 513/500.
5. Explicit box threshold and honest end-to-end separation bridge into
   literal TransferGap and SelectedSectorGap at beta = 513/500.
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

open scoped BigOperators
open Real Finset YMMassGap YMMassGap.ClayTrack YMMassGap.MultiscalePolymer YMMassGap.VolumeGap

namespace SU2Separation

/- ## 1. Universal Sharp Peter-Weyl Mixed-Spin Constant `sharpCom` -/

section SharpCom

/-- Sharp universal Peter-Weyl mixed-spin factor `C_om(2k)`:
`1` at `k = 1`, `2 * √2` at `k = 2`, `503 / 100` at `k = 3`, and `19 * k^2` for `k ≥ 4`. -/
noncomputable def sharpCom : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | 2 => 2 * Real.sqrt 2
  | 3 => 503 / 100
  | k => 19 * (k : ℝ) ^ 2

lemma sharpCom_pos {k : ℕ} (hk : 1 ≤ k) : 0 < sharpCom k := by
  match k with
  | 0 => omega
  | 1 => simp only [sharpCom]; norm_num
  | 2 => simp only [sharpCom]; positivity
  | 3 => simp only [sharpCom]; norm_num
  | n + 4 => simp only [sharpCom]; positivity

lemma sharpCom_sq_two : (sharpCom 2) ^ 2 = 8 := by
  simp only [sharpCom]
  have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith

lemma k_sq_le_ratio_mul_sharpCom {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) ^ 2 ≤ (900 / 503 : ℝ) * sharpCom k := by
  match k with
  | 0 => omega
  | 1 => simp only [sharpCom]; norm_num
  | 2 =>
    simp only [sharpCom]
    have hsqrt : (14 / 10 : ℝ) ≤ Real.sqrt 2 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    nlinarith
  | 3 => simp only [sharpCom]; norm_num
  | n + 4 =>
    simp only [sharpCom]
    have hnn : (0 : ℝ) ≤ ((n + 4 : ℕ) : ℝ) ^ 2 := by positivity
    nlinarith

/-- **Universal All-`k` Reduction for `sharpCom` (`sharp_com_universal_k_ge_4_reduction`)**:
For any vertex with `ks.length ≤ 6` legs (`k_i ≥ 1`) containing at least one leg `k ≥ 4`,
the standard universal `k^2` product is dominated by the `sharpCom` product:
`∏_{k ∈ ks} k^2 ≤ ∏_{k ∈ ks} sharpCom k`.
Combined with `characters.lean`'s universal `C_om(2k) = k^2` bound, this reduces the entire
infinite mixed-spin family to the finite set `k_i ∈ {1, 2, 3}`. -/
theorem sharp_com_universal_k_ge_4_reduction (ks : List ℕ)
    (hlen : ks.length ≤ 6)
    (hpos : ∀ k ∈ ks, 1 ≤ k)
    (hge4 : ∃ k ∈ ks, 4 ≤ k) :
    (ks.map (fun (k : ℕ) => ((k : ℝ) ^ 2))).prod ≤ (ks.map sharpCom).prod := by
  let fSq : ℕ → ℝ := fun k => (k : ℝ) ^ 2
  change (ks.map fSq).prod ≤ (ks.map sharpCom).prod
  have hgen : ∀ (l : List ℕ), (∀ k ∈ l, 1 ≤ k) →
      (l.map fSq).prod ≤ (900 / 503 : ℝ) ^ l.length * (l.map sharpCom).prod := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a tl ih =>
      intro ha
      have ha1 : 1 ≤ a := ha a (List.mem_cons_self ..)
      have htl : ∀ k ∈ tl, 1 ≤ k := fun k hk => ha k (List.mem_cons_of_mem a hk)
      have hhead : fSq a ≤ (900 / 503 : ℝ) * sharpCom a := k_sq_le_ratio_mul_sharpCom ha1
      have htail := ih htl
      have hprod_nn : 0 ≤ (tl.map fSq).prod :=
        List.prod_nonneg fun x hx => by
          rcases List.mem_map.mp hx with ⟨k, _, rfl⟩; dsimp only [fSq]; positivity
      have hs_nn : 0 ≤ (900 / 503 : ℝ) * sharpCom a :=
        mul_nonneg (by norm_num) (sharpCom_pos ha1).le
      rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, List.length_cons, pow_succ']
      calc fSq a * (tl.map fSq).prod
          ≤ ((900 / 503 : ℝ) * sharpCom a) *
              ((900 / 503 : ℝ) ^ tl.length * (tl.map sharpCom).prod) :=
            mul_le_mul hhead htail hprod_nn hs_nn
        _ = (900 / 503 : ℝ) * (900 / 503 : ℝ) ^ tl.length * (sharpCom a * (tl.map sharpCom).prod) := by
            ring
  rcases hge4 with ⟨k0, hk0_mem, hk0_ge4⟩
  rcases List.append_of_mem hk0_mem with ⟨l1, l2, rfl⟩
  have h1 : ∀ k ∈ l1, 1 ≤ k := fun k hk => hpos k (by simp [hk])
  have h2 : ∀ k ∈ l2, 1 ≤ k := fun k hk => hpos k (by simp [hk])
  have hk0_eq : sharpCom k0 = 19 * fSq k0 := by
    dsimp only [fSq]
    match k0 with
    | 0 | 1 | 2 | 3 => omega
    | n + 4 => rfl
  have hl1 := hgen l1 h1
  have hl2 := hgen l2 h2
  have hlen12 : l1.length + l2.length ≤ 5 := by
    simp only [List.length_append, List.length_cons] at hlen; omega
  have hpow_le : (900 / 503 : ℝ) ^ (l1.length + l2.length) ≤ 19 := by
    calc (900 / 503 : ℝ) ^ (l1.length + l2.length)
        ≤ (900 / 503 : ℝ) ^ 5 := pow_le_pow_right₀ (by norm_num) hlen12
      _ ≤ 19 := by norm_num
  have hnn1 : 0 ≤ (l1.map fSq).prod :=
    List.prod_nonneg fun x hx => by rcases List.mem_map.mp hx with ⟨k, _, rfl⟩; dsimp only [fSq]; positivity
  have hnn2 : 0 ≤ (l2.map fSq).prod :=
    List.prod_nonneg fun x hx => by rcases List.mem_map.mp hx with ⟨k, _, rfl⟩; dsimp only [fSq]; positivity
  have hs1 : 0 ≤ (l1.map sharpCom).prod :=
    List.prod_nonneg fun x hx => by
      rcases List.mem_map.mp hx with ⟨k, hk, rfl⟩; exact (sharpCom_pos (h1 k hk)).le
  have hs2 : 0 ≤ (l2.map sharpCom).prod :=
    List.prod_nonneg fun x hx => by
      rcases List.mem_map.mp hx with ⟨k, hk, rfl⟩; exact (sharpCom_pos (h2 k hk)).le
  rw [List.map_append, List.map_cons, List.prod_append, List.prod_cons,
      List.map_append, List.map_cons, List.prod_append, List.prod_cons, hk0_eq]
  have hmul12 :
      (l1.map fSq).prod * (l2.map fSq).prod ≤
      (900 / 503 : ℝ) ^ (l1.length + l2.length) *
        ((l1.map sharpCom).prod * (l2.map sharpCom).prod) := by
    rw [pow_add]
    calc (l1.map fSq).prod * (l2.map fSq).prod
        ≤ ((900 / 503 : ℝ) ^ l1.length * (l1.map sharpCom).prod) *
            ((900 / 503 : ℝ) ^ l2.length * (l2.map sharpCom).prod) :=
          mul_le_mul hl1 hl2 hnn2 (by positivity)
      _ = (900 / 503 : ℝ) ^ l1.length * (900 / 503 : ℝ) ^ l2.length *
            ((l1.map sharpCom).prod * (l2.map sharpCom).prod) := by ring
  have hk0_nn : 0 ≤ fSq k0 := by dsimp only [fSq]; positivity
  calc (l1.map fSq).prod * (fSq k0 * (l2.map fSq).prod)
      = fSq k0 * ((l1.map fSq).prod * (l2.map fSq).prod) := by ring
    _ ≤ fSq k0 * ((900 / 503 : ℝ) ^ (l1.length + l2.length) *
          ((l1.map sharpCom).prod * (l2.map sharpCom).prod)) :=
        mul_le_mul_of_nonneg_left hmul12 hk0_nn
    _ ≤ fSq k0 * (19 * ((l1.map sharpCom).prod * (l2.map sharpCom).prod)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hpow_le (mul_nonneg hs1 hs2)) hk0_nn
    _ = (l1.map sharpCom).prod * (19 * fSq k0 * (l2.map sharpCom).prod) := by ring

/-- Generate all nondecreasing lists of length `n` over `{1, 2, 3}` (sorted multisets of `k_i`). -/
def genMultisets123 : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | n + 1, minVal =>
    ([1, 2, 3].filter (fun k => minVal ≤ k)).flatMap fun k =>
      (genMultisets123 n k).map (k :: ·)

/-- Count occurrences of `v` in a list. -/
def countVal (v : ℕ) (l : List ℕ) : ℕ :=
  l.foldl (fun acc x => if x == v then acc + 1 else acc) 0

/-- Exact integer cross-multiplied check for
`(pwOpNormSq (2*L) (2*R) q / pwOpNormSq (2_L) (2_R) q)^2 <= 8^n2 * (503/100)^(2*n3)`. -/
def checkSharpComSplit (L R : List ℕ) (q : ℕ) : Bool :=
  let b := pwOpNormSqPair (List.replicate L.length 2) (List.replicate R.length 2) q
  if b.1 == 0 then true
  else
    let p := pwOpNormSqPair (L.map (2 * ·)) (R.map (2 * ·)) q
    let n2 := countVal 2 L + countVal 2 R
    let n3 := countVal 3 L + countVal 3 R
    let lhs := p.1 * p.1 * b.2 * b.2 * (10000 ^ n3)
    let rhs := (8 ^ n2) * (253009 ^ n3) * b.1 * b.1 * p.2 * p.2
    Nat.ble lhs rhs

def checkSharpComDegree (t : ℕ) : Bool :=
  (List.range (7 - 2 * t)).all fun q =>
    (List.range (2 * t + 1)).all fun nL =>
      let nR := 2 * t - nL
      (genMultisets123 nL 1).all fun L =>
        (genMultisets123 nR 1).all fun R =>
          checkSharpComSplit L R q

/-- **Exhaustive Kernel-Verified `t = 1` (`105` Splits) Sharp `C_om` Certificate**:
Verifies `pwOpNormSq(2L, 2R, q) ≤ (∏ sharpCom) * base` for all `q ∈ 0..4`, all `(nL, nR)` with
`nL + nR = 2`, and all `k_i ∈ {1, 2, 3}` by pure kernel `decide`. -/
theorem sharp_com_t1_cert : checkSharpComDegree 1 = true := by
  decide

/-- **Exhaustive Kernel-Verified `t = 2` (`378` Splits) Sharp `C_om` Certificate**:
Verifies `pwOpNormSq(2L, 2R, q) ≤ (∏ sharpCom) * base` for all `q ∈ 0..2`, all `(nL, nR)` with
`nL + nR = 4`, and all `k_i ∈ {1, 2, 3}` by pure kernel `decide`. -/
theorem sharp_com_t2_cert : checkSharpComDegree 2 = true := by
  decide

/-- **Exhaustive Kernel-Verified `t = 3` (`462` Splits) Sharp `C_om` Certificate**:
Verifies `pwOpNormSq(2L, 2R, 0) ≤ (∏ sharpCom) * base` for all `(nL, nR)` with `nL + nR = 6`
and all `k_i ∈ {1, 2, 3}` by pure kernel `decide`. -/
theorem sharp_com_t3_cert : checkSharpComDegree 3 = true := by
  decide

/-- **Exact Sharp Extremals for `C_om(4) = 2√2` and `C_om(6) ≤ 503/100`**:
Certifies the two attaining configurations:
- `t = 1, q = 4, L = [], R = [4, 4]`: `pwOpNormSq = 23328`, baseline `2916`, exact ratio `8 = (2√2)^2`.
- `t = 3, q = 0, L = [], R = [6, 6, 6, 6, 6, 6]`: `pwOpNormSq = 5178816`, baseline `320`,
  ratio `5178816 / 320 < (503 / 100)^6`. -/
theorem sharp_com_exact_extremals :
    pwOpNormSq [] [4, 4] 4 = 23328 ∧
    pwOpNormSq [] [2, 2] 4 = 2916 ∧
    (23328 : ℚ) / 2916 = 8 ∧
    pwOpNormSq [] [6, 6, 6, 6, 6, 6] 0 = 5178816 ∧
    pwOpNormSq [] [2, 2, 2, 2, 2, 2] 0 = 320 ∧
    (5178816 : ℚ) / 320 < (503 / 100 : ℚ) ^ 6 := by
  refine ⟨?_, ?_, by norm_num, ?_, ?_, by norm_num⟩
  · simpa using pwOpNormSq_eq_nat [] [4, 4] 4 23328 (by decide) (by decide)
  · simpa using pwOpNormSq_eq_nat [] [2, 2] 4 2916 (by decide) (by decide)
  · simpa using pwOpNormSq_eq_nat [] [6, 6, 6, 6, 6, 6] 0 5178816 (by decide) (by decide)
  · simpa using pwOpNormSq_eq_nat [] [2, 2, 2, 2, 2, 2] 0 320 (by decide) (by decide)

end SharpCom

/- ## 2. Directed-Rounding Negative-Sign Split and Split-Degree Cycle Domination -/

section DirectedRoundingAndSplit

/-- **IEEE-754 `FE_UPWARD` Negative-Sign Split Soundness (`fe_upward_split_upper_bound`)**:
Justifies the directed-rounding cycle accumulator in `certify_1026.py`:
if `0 ≤ W0 ≤ W`, `0 ≤ wf0_lo ≤ W0`, `W ≤ wf_hi`, `0 ≤ CS ≤ CA`, `CA ≤ ca_hi`,
`-CA ≤ neg_ca_lo`, and `CS ≤ cs_hi`, then
`W0 * CS + (W - W0) * CA ≤ wf_hi * ca_hi + wf0_lo * min 0 (neg_ca_lo + cs_hi)`.
Every intermediate product and addition is monotone upward, so evaluating the right-hand
side under `FE_UPWARD` produces a valid upper bound without switching rounding modes inside
the DFS recursion. -/
theorem fe_upward_split_upper_bound
    {W W0 wf_hi wf0_lo CA CS ca_hi neg_ca_lo cs_hi : ℝ}
    (hW0_nn : 0 ≤ W0) (hW0_le : W0 ≤ W)
    (hwf0_le : wf0_lo ≤ W0) (hwf_hi : W ≤ wf_hi)
    (hCS_nn : 0 ≤ CS) (hCS_le : CS ≤ CA)
    (hca_hi : CA ≤ ca_hi) (hneg_ca : -CA ≤ neg_ca_lo) (hcs_hi : CS ≤ cs_hi) :
    W0 * CS + (W - W0) * CA ≤ wf_hi * ca_hi + wf0_lo * min 0 (neg_ca_lo + cs_hi) := by
  have hCA_nn : 0 ≤ CA := hCS_nn.trans hCS_le
  have hW_nn : 0 ≤ W := hW0_nn.trans hW0_le
  have hdiff_le : CS - CA ≤ min 0 (neg_ca_lo + cs_hi) :=
    le_min (by linarith) (by linarith)
  have hmin_nonpos : min 0 (neg_ca_lo + cs_hi) ≤ 0 := min_le_left _ _
  have h1 : W * CA ≤ wf_hi * ca_hi :=
    mul_le_mul hwf_hi hca_hi hCA_nn (hW_nn.trans hwf_hi)
  have h2 : W0 * (CS - CA) ≤ wf0_lo * min 0 (neg_ca_lo + cs_hi) := by
    calc W0 * (CS - CA)
        ≤ W0 * min 0 (neg_ca_lo + cs_hi) := mul_le_mul_of_nonneg_left hdiff_le hW0_nn
      _ ≤ wf0_lo * min 0 (neg_ca_lo + cs_hi) :=
          mul_le_mul_of_nonpos_right hwf0_le hmin_nonpos
  have hrew : W0 * CS + (W - W0) * CA = W * CA + W0 * (CS - CA) := by ring
  linarith

/-- **Split-Degree Simple-Cycle Plus `no-8-ALL` Superset Domination
(`exact_dfs_superset_split_sound`)**:
Splitting a finite simple-cycle set `S` into short cycles `S_short` (`len ≤ M`, bounded
individually by `v_short`) and long cycles `S_long` (`len > M`, contained in the `no-8-ALL`
superset `T_long` and bounded by `vhi_ulo_split_sound`) rigorously upper-bounds the full
simple-cycle sum. -/
theorem exact_dfs_superset_split_sound
    {α : Type*} [DecidableEq α]
    (S_short S_long T_long : Finset α)
    (hsub : S_long ⊆ T_long)
    (u v v_short : α → ℝ) (f_s f_m V_hi U_lo : ℝ)
    (hu : ∀ x ∈ T_long, 0 ≤ u x)
    (huv : ∀ x ∈ T_long, u x ≤ v x)
    (hfs : 0 ≤ f_s) (hfm : f_s ≤ f_m)
    (hV : ∑ x ∈ T_long, v x ≤ V_hi)
    (hU : U_lo ≤ ∑ x ∈ T_long, u x)
    (hshort : ∀ x ∈ S_short, u x * f_s + (v x - u x) * f_m ≤ v_short x) :
    (∑ x ∈ S_short, (u x * f_s + (v x - u x) * f_m)) +
      (∑ x ∈ S_long, (u x * f_s + (v x - u x) * f_m)) ≤
    (∑ x ∈ S_short, v_short x) + (V_hi * f_m - U_lo * (f_m - f_s)) := by
  have h1 : ∑ x ∈ S_short, (u x * f_s + (v x - u x) * f_m) ≤ ∑ x ∈ S_short, v_short x :=
    Finset.sum_le_sum hshort
  have h2 := vhi_ulo_split_sound hsub hu huv hfs hfm hV hU
  linarith

end DirectedRoundingAndSplit

/- ## 3. Literal Real Bessel Enclosures at `β = 513/500 = 1.026` -/

noncomputable section LiteralBessel1026

private lemma besselSum_cast_eq_1026 (d M : ℕ) (q : ℚ) :
    besselSum d M (q : ℝ) = (besselSumQ d M q : ℝ) := by
  unfold besselSum besselSumQ besselTerm
  push_cast
  rfl

private lemma besselQ_bounds_1026 :
    (12809981 / 10000000 : ℚ) < besselSumQ 0 5 (513 / 500) ∧
    besselSumQ 0 5 (513 / 500) + 2 * (((513 / 500 : ℚ) / 2) ^ 10 / (((5 : ℕ).factorial : ℚ) * ((5 : ℕ).factorial : ℚ))) < 12809983 / 10000000 ∧
    (5835294 / 10000000 : ℚ) < besselSumQ 1 5 (513 / 500) ∧
    besselSumQ 1 5 (513 / 500) + 2 * (((513 / 500 : ℚ) / 2) ^ 11 / (((5 : ℕ).factorial : ℚ) * ((6 : ℕ).factorial : ℚ))) < 5835295 / 10000000 ∧
    (1435139 / 10000000 : ℚ) < besselSumQ 2 5 (513 / 500) ∧
    besselSumQ 2 5 (513 / 500) + 2 * (((513 / 500 : ℚ) / 2) ^ 12 / (((5 : ℕ).factorial : ℚ) * ((7 : ℕ).factorial : ℚ))) < 1435140 / 10000000 ∧
    (240208 / 10000000 : ℚ) < besselSumQ 3 5 (513 / 500) ∧
    besselSumQ 3 5 (513 / 500) + 2 * (((513 / 500 : ℚ) / 2) ^ 13 / (((5 : ℕ).factorial : ℚ) * ((8 : ℕ).factorial : ℚ))) < 240209 / 10000000 ∧
    (30410 / 10000000 : ℚ) < besselSumQ 4 5 (513 / 500) ∧
    besselSumQ 4 5 (513 / 500) + 2 * (((513 / 500 : ℚ) / 2) ^ 14 / (((5 : ℕ).factorial : ℚ) * ((9 : ℕ).factorial : ℚ))) < 30411 / 10000000 ∧
    (3093 / 10000000 : ℚ) < besselSumQ 5 5 (513 / 500) ∧
    besselSumQ 5 5 (513 / 500) + 2 * (((513 / 500 : ℚ) / 2) ^ 15 / (((5 : ℕ).factorial : ℚ) * ((10 : ℕ).factorial : ℚ))) < 3094 / 10000000 := by
  norm_num [besselSumQ, Finset.sum_range_succ, Nat.factorial]

/-- **Literal `SU(2)` and `U(1)` Character-Ratio Enclosures at `β = 513/500 = 1.026`
(`literal_su2_u1_bessel_enclosures_1026`)**:
Directly encloses `YMMassGap.su2WilsonRatio (513 / 500)` (`m = 1..4`) and
`su2BesselI 1 (513 / 500) / su2BesselI 0 (513 / 500)` with verified 6-digit rational
precision via `su2BesselI_eq_tsum_besselTerm`. -/
theorem literal_su2_u1_bessel_enclosures_1026 :
    (245941 / 1000000 : ℝ) < su2WilsonRatio (513 / 500) 1 ∧
    su2WilsonRatio (513 / 500) 1 < 245942 / 1000000 ∧
    (41164 / 1000000 : ℝ) < su2WilsonRatio (513 / 500) 2 ∧
    su2WilsonRatio (513 / 500) 2 < 41165 / 1000000 ∧
    (5211 / 1000000 : ℝ) < su2WilsonRatio (513 / 500) 3 ∧
    su2WilsonRatio (513 / 500) 3 < 5212 / 1000000 ∧
    (530 / 1000000 : ℝ) < su2WilsonRatio (513 / 500) 4 ∧
    su2WilsonRatio (513 / 500) 4 < 531 / 1000000 ∧
    (4555 / 10000 : ℝ) < su2BesselI 1 (513 / 500) / su2BesselI 0 (513 / 500) ∧
    su2BesselI 1 (513 / 500) / su2BesselI 0 (513 / 500) < 4556 / 10000 := by
  have hβpos : (0 : ℝ) < (513 / 500 : ℝ) := by norm_num
  have hβne : (513 / 500 : ℝ) ≠ 0 := hβpos.ne'
  have hcast : ((513 / 500 : ℚ) : ℝ) = (513 / 500 : ℝ) := by norm_num
  have hbd : ∀ d : ℕ,
      (besselSumQ d 5 (513 / 500) : ℝ) ≤ su2BesselI d (513 / 500) ∧
      su2BesselI d (513 / 500) ≤ (besselSumQ d 5 (513 / 500) : ℝ) +
        2 * (((513 / 500 : ℝ) / 2) ^ (10 + d) / (((5 : ℕ).factorial : ℝ) * ((5 + d).factorial : ℝ))) := by
    intro d
    have hrat : ((513 / 500 : ℝ) ^ 2) / (4 * ((5 + 1 : ℕ) : ℝ) * ((5 + d + 1 : ℕ) : ℝ)) ≤ 1 / 2 := by
      have hd1 : (6 : ℝ) ≤ ((5 + d + 1 : ℕ) : ℝ) := by exact_mod_cast (show 6 ≤ 5 + d + 1 by omega)
      have hden : (144 : ℝ) ≤ 4 * ((5 + 1 : ℕ) : ℝ) * ((5 + d + 1 : ℕ) : ℝ) := by
        have h6 : ((5 + 1 : ℕ) : ℝ) = 6 := by norm_num
        rw [h6]; linarith
      calc (513 / 500 : ℝ) ^ 2 / (4 * ((5 + 1 : ℕ) : ℝ) * ((5 + d + 1 : ℕ) : ℝ))
          ≤ (513 / 500 : ℝ) ^ 2 / 144 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden
        _ ≤ 1 / 2 := by norm_num
    have hlo := su2BesselI_ge_besselSum d 5 hβpos.le
    have hhi := su2BesselI_le_besselSum_add_two_term d 5 hβpos.le hrat
    have hsum_eq : besselSum d 5 (513 / 500 : ℝ) = (besselSumQ d 5 (513 / 500) : ℝ) := by
      rw [← hcast, besselSum_cast_eq_1026]
    rw [hsum_eq] at hlo hhi
    refine ⟨hlo, hhi.trans_eq ?_⟩
    unfold besselTerm; norm_num
  obtain ⟨h0lo, h0hi⟩ := hbd 0
  obtain ⟨h1lo, h1hi⟩ := hbd 1
  obtain ⟨h2lo, h2hi⟩ := hbd 2
  obtain ⟨h3lo, h3hi⟩ := hbd 3
  obtain ⟨h4lo, h4hi⟩ := hbd 4
  obtain ⟨h5lo, h5hi⟩ := hbd 5
  have hI0p : 0 < su2BesselI 0 (513 / 500) := su2BesselI_pos 0 hβpos
  have hI1p : 0 < su2BesselI 1 (513 / 500) := su2BesselI_pos 1 hβpos
  have cR : ∀ {a b : ℚ}, a < b → (a : ℝ) < (b : ℝ) := fun h => by exact_mod_cast h
  rcases besselQ_bounds_1026 with ⟨q0l, q0h, q1l, q1h, q2l, q2h, q3l, q3h, q4l, q4h, q5l, q5h⟩
  have b0lo : (12809981 / 10000000 : ℝ) < su2BesselI 0 (513 / 500) :=
    lt_of_lt_of_le (by simpa using cR q0l) h0lo
  have b0hi : su2BesselI 0 (513 / 500) < (12809983 / 10000000 : ℝ) :=
    lt_of_le_of_lt h0hi (by have hR := cR q0h; push_cast at hR; exact hR)
  have b1lo : (5835294 / 10000000 : ℝ) < su2BesselI 1 (513 / 500) :=
    lt_of_lt_of_le (by simpa using cR q1l) h1lo
  have b1hi : su2BesselI 1 (513 / 500) < (5835295 / 10000000 : ℝ) :=
    lt_of_le_of_lt h1hi (by have hR := cR q1h; push_cast at hR; exact hR)
  have b2lo : (1435139 / 10000000 : ℝ) < su2BesselI 2 (513 / 500) :=
    lt_of_lt_of_le (by simpa using cR q2l) h2lo
  have b2hi : su2BesselI 2 (513 / 500) < (1435140 / 10000000 : ℝ) :=
    lt_of_le_of_lt h2hi (by have hR := cR q2h; push_cast at hR; exact hR)
  have b3lo : (240208 / 10000000 : ℝ) < su2BesselI 3 (513 / 500) :=
    lt_of_lt_of_le (by simpa using cR q3l) h3lo
  have b3hi : su2BesselI 3 (513 / 500) < (240209 / 10000000 : ℝ) :=
    lt_of_le_of_lt h3hi (by have hR := cR q3h; push_cast at hR; exact hR)
  have b4lo : (30410 / 10000000 : ℝ) < su2BesselI 4 (513 / 500) :=
    lt_of_lt_of_le (by simpa using cR q4l) h4lo
  have b4hi : su2BesselI 4 (513 / 500) < (30411 / 10000000 : ℝ) :=
    lt_of_le_of_lt h4hi (by have hR := cR q4h; push_cast at hR; exact hR)
  have b5lo : (3093 / 10000000 : ℝ) < su2BesselI 5 (513 / 500) :=
    lt_of_lt_of_le (by simpa using cR q5l) h5lo
  have b5hi : su2BesselI 5 (513 / 500) < (3094 / 10000000 : ℝ) :=
    lt_of_le_of_lt h5hi (by have hR := cR q5h; push_cast at hR; exact hR)
  rw [su2WilsonRatio_eq_besselI_div hβne 1, su2WilsonRatio_eq_besselI_div hβne 2,
    su2WilsonRatio_eq_besselI_div hβne 3, su2WilsonRatio_eq_besselI_div hβne 4]
  simp only [Nat.reduceAdd]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ hI1p]; linarith
  · rw [div_lt_iff₀ hI1p]; linarith
  · rw [lt_div_iff₀ hI1p]; linarith
  · rw [div_lt_iff₀ hI1p]; linarith
  · rw [lt_div_iff₀ hI1p]; linarith
  · rw [div_lt_iff₀ hI1p]; linarith
  · rw [lt_div_iff₀ hI1p]; linarith
  · rw [div_lt_iff₀ hI1p]; linarith
  · rw [lt_div_iff₀ hI0p]; linarith
  · rw [div_lt_iff₀ hI0p]; linarith

end LiteralBessel1026

/- ## 4. Unconditional `DMAX = 3` Contraction and Section 4 Controls at `β = 513/500` -/

noncomputable section ControlsAndBare1026

/-- Certified L = 4 credits at `β = 513/500 = 1.026`:
`c4 = 1124/1000`, `c3 = 1071/1000`, `c2 = 388/1000` (with `certAKP = 1/5000`). -/
def certC4_1026 : ℝ := 1124 / 1000
def certC3_1026 : ℝ := 1071 / 1000
def certC2_1026 : ℝ := 388 / 1000

private lemma evalPoly2R_nonneg_1026 (ts : List (ℕ × ℕ × ℕ)) {w1 w2 : ℝ}
    (h1 : 0 ≤ w1) (h2 : 0 ≤ w2) : 0 ≤ evalPoly2R ts w1 w2 := by
  induction ts with
  | nil => simp [evalPoly2R]
  | cons hd tl ih =>
    rcases hd with ⟨p1, p2, c⟩
    simp only [evalPoly2R]
    exact add_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg c) (pow_nonneg h1 p1))
      (pow_nonneg h2 p2)) ih

private lemma evalPoly2R_mono_1026 (ts : List (ℕ × ℕ × ℕ)) {w1 w1' w2 w2' : ℝ}
    (h1 : 0 ≤ w1) (h1' : w1 ≤ w1') (h2 : 0 ≤ w2) (h2' : w2 ≤ w2') :
    evalPoly2R ts w1 w2 ≤ evalPoly2R ts w1' w2' := by
  induction ts with
  | nil => simp [evalPoly2R]
  | cons hd tl ih =>
    rcases hd with ⟨p1, p2, c⟩
    simp only [evalPoly2R]
    have hp1 : w1 ^ p1 ≤ w1' ^ p1 := pow_le_pow_left₀ h1 h1' p1
    have hp2 : w2 ^ p2 ≤ w2' ^ p2 := pow_le_pow_left₀ h2 h2' p2
    have hterm : (c : ℝ) * w1 ^ p1 * w2 ^ p2 ≤ (c : ℝ) * w1' ^ p1 * w2' ^ p2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hp1 (Nat.cast_nonneg c)) hp2 (pow_nonneg h2 p2)
        (mul_nonneg (Nat.cast_nonneg c) (pow_nonneg (h1.trans h1') p1))
    linarith

private lemma rpow_cube_root_bounds_1026 :
    (12599 / 10000 : ℝ) < (2 : ℝ) ^ ((1 : ℝ) / 3) ∧
    (2 : ℝ) ^ ((1 : ℝ) / 3) < 126 / 100 ∧
    (15874 / 10000 : ℝ) < (2 : ℝ) ^ ((2 : ℝ) / 3) ∧
    (2 : ℝ) ^ ((2 : ℝ) / 3) < 15875 / 10000 ∧
    (20800 / 10000 : ℝ) < (3 : ℝ) ^ ((2 : ℝ) / 3) ∧
    (3 : ℝ) ^ ((2 : ℝ) / 3) < 20801 / 10000 := by
  have hcube : ∀ (x y : ℝ), 0 ≤ x → 0 ≤ y → x ^ 3 < y ^ 3 → x < y := fun x y hx hy hlt => by
    by_contra hge
    push Not at hge
    exact not_lt.mpr (pow_le_pow_left₀ hy hge 3) hlt
  have hr21 : ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hr22 : ((2 : ℝ) ^ ((2 : ℝ) / 3)) ^ 3 = 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hr32 : ((3 : ℝ) ^ ((2 : ℝ) / 3)) ^ 3 = 9 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hcube _ _ (by norm_num) (by positivity) (by rw [hr21]; norm_num)
  · exact hcube _ _ (by positivity) (by norm_num) (by rw [hr21]; norm_num)
  · exact hcube _ _ (by norm_num) (by positivity) (by rw [hr22]; norm_num)
  · exact hcube _ _ (by positivity) (by norm_num) (by rw [hr22]; norm_num)
  · exact hcube _ _ (by norm_num) (by positivity) (by rw [hr32]; norm_num)
  · exact hcube _ _ (by positivity) (by norm_num) (by rw [hr32]; norm_num)

/-- **Unconditional Exact `DMAX = 3` Racah-Wigner `6j²` `SU(2)` Bare Contraction at
`β = 513/500 = 1.026` (`su2_exact_6j_bare_contraction_1026`)**:
Directly from literal `YMMassGap.su2WilsonRatio (513 / 500)`, proves that
`xStar = (18/1000, 62/10000, 72/10000)` is an invariant Knaster-Tarski box for
`su2BareStep` at `(certC4_1026, certC3_1026)` and that all three bare observables satisfy
`k4_d1 < 32/100`, `k4_d3 < 74/100`, and `k3_d3 < 82/100`. -/
theorem su2_exact_6j_bare_contraction_1026 :
    let u12 := su2WilsonRatio (513 / 500) 1
    let u1 := su2WilsonRatio (513 / 500) 2
    let xStar : ℝ × ℝ × ℝ := (18 / 1000, 62 / 10000, 72 / 10000)
    (∀ n : ℕ,
      let xn := (su2BareStep u12 u1 certC4_1026 certC3_1026)^[n] (0, 0, 0)
      0 ≤ xn.1 ∧ xn.1 ≤ xStar.1 ∧
      0 ≤ xn.2.1 ∧ xn.2.1 ≤ xStar.2.1 ∧
      0 ≤ xn.2.2 ∧ xn.2.2 ≤ xStar.2.2) ∧
    (let obs := su2BareObs u12 u1 certC4_1026 certC3_1026 xStar;
      obs.1 < 32 / 100 ∧ obs.2.1 < 74 / 100 ∧ obs.2.2 < 82 / 100) := by
  intro u12 u1 xStar
  rcases literal_su2_u1_bessel_enclosures_1026 with
    ⟨hu12_lo, hu12_hi, hu1_lo, hu1_hi, _, _, _, _, _, _⟩
  rcases rpow_cube_root_bounds_1026 with ⟨_, h21_hi, _, h22_hi, _, h32_hi⟩
  have hu12_nn : 0 ≤ u12 := by dsimp only [u12]; linarith
  have hu1_nn : 0 ≤ u1 := by dsimp only [u1]; linarith
  set w1 := certC4_1026 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12
  set w2 := certC4_1026 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1
  set v1 := certC3_1026 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12
  set v2 := certC3_1026 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1
  set w1h : ℝ := (1124 / 1000) * (15875 / 10000) * (245942 / 1000000)
  set w2h : ℝ := (1124 / 1000) * (20801 / 10000) * (41165 / 1000000)
  set v1h : ℝ := (1071 / 1000) * (15875 / 10000) * (245942 / 1000000)
  set v2h : ℝ := (1071 / 1000) * (20801 / 10000) * (41165 / 1000000)
  have hw1_nn : 0 ≤ w1 := by dsimp only [w1, certC4_1026]; positivity
  have hw2_nn : 0 ≤ w2 := by dsimp only [w2, certC4_1026]; positivity
  have hv1_nn : 0 ≤ v1 := by dsimp only [v1, certC3_1026]; positivity
  have hv2_nn : 0 ≤ v2 := by dsimp only [v2, certC3_1026]; positivity
  have hw1_le : w1 ≤ w1h := by
    dsimp only [w1, w1h, certC4_1026]
    have h1 : (2 : ℝ) ^ ((2 : ℝ) / 3) * u12 ≤ (15875 / 10000) * (245942 / 1000000) :=
      mul_le_mul h22_hi.le hu12_hi.le hu12_nn (by norm_num)
    nlinarith
  have hw2_le : w2 ≤ w2h := by
    dsimp only [w2, w2h, certC4_1026]
    have h1 : (3 : ℝ) ^ ((2 : ℝ) / 3) * u1 ≤ (20801 / 10000) * (41165 / 1000000) :=
      mul_le_mul h32_hi.le hu1_hi.le hu1_nn (by norm_num)
    nlinarith
  have hv1_le : v1 ≤ v1h := by
    dsimp only [v1, v1h, certC3_1026]
    have h1 : (2 : ℝ) ^ ((2 : ℝ) / 3) * u12 ≤ (15875 / 10000) * (245942 / 1000000) :=
      mul_le_mul h22_hi.le hu12_hi.le hu12_nn (by norm_num)
    nlinarith
  have hv2_le : v2 ≤ v2h := by
    dsimp only [v2, v2h, certC3_1026]
    have h1 : (3 : ℝ) ^ ((2 : ℝ) / 3) * u1 ≤ (20801 / 10000) * (41165 / 1000000) :=
      mul_le_mul h32_hi.le hu1_hi.le hu1_nn (by norm_num)
    nlinarith
  have hu12_sq : u12 ^ 2 ≤ (245942 / 1000000 : ℝ) ^ 2 := by nlinarith
  have hsp4_ub :
      (245942 / 1000000 : ℝ) ^ 2 *
        (∑ r : Fin 4, (evalPoly2R (sp4Ex36 r) w1h w2h / 36) * (62 / 10000 : ℝ) ^ r.val) ≤
      18 / 1000 := by
    norm_num [w1h, w2h, Fin.sum_univ_succ, sp4Ex36, evalPoly2R]
  have ha34_ub :
      (245942 / 1000000 : ℝ) ^ 2 *
        ((1 / 2 : ℝ) * v1h ^ 2 + (1 + v1h + v1h * v2h + (1 / 3 : ℝ) * v2h ^ 2) * (72 / 10000)) ≤
      62 / 10000 := by
    norm_num [v1h, v2h]
  have ha33_ub :
      (245942 / 1000000 : ℝ) ^ 2 *
        ((1 / 2 : ℝ) * v1h ^ 2 + (1 + v1h + v1h * v2h + (1 / 3 : ℝ) * v2h ^ 2) * (18 / 1000)) ≤
      72 / 10000 := by
    norm_num [v1h, v2h]
  have hstep_box : ∀ x : ℝ × ℝ × ℝ,
      0 ≤ x.1 → x.1 ≤ 18 / 1000 →
      0 ≤ x.2.1 → x.2.1 ≤ 62 / 10000 →
      0 ≤ x.2.2 → x.2.2 ≤ 72 / 10000 →
      let y := su2BareStep u12 u1 certC4_1026 certC3_1026 x
      0 ≤ y.1 ∧ y.1 ≤ 18 / 1000 ∧
      0 ≤ y.2.1 ∧ y.2.1 ≤ 62 / 10000 ∧
      0 ≤ y.2.2 ∧ y.2.2 ≤ 72 / 10000 := by
    intro x hx1 hx1u hx2 hx2u hx3 hx3u
    dsimp only [su2BareStep]
    have hsum_nn : 0 ≤ ∑ r : Fin 4, (evalPoly2R (sp4Ex36 r) w1 w2 / 36) * x.2.1 ^ r.val :=
      Finset.sum_nonneg fun r _ =>
        mul_nonneg (div_nonneg (evalPoly2R_nonneg_1026 _ hw1_nn hw2_nn) (by norm_num))
          (pow_nonneg hx2 r.val)
    have hsum_le :
        (∑ r : Fin 4, (evalPoly2R (sp4Ex36 r) w1 w2 / 36) * x.2.1 ^ r.val) ≤
        (∑ r : Fin 4, (evalPoly2R (sp4Ex36 r) w1h w2h / 36) * (62 / 10000 : ℝ) ^ r.val) := by
      refine Finset.sum_le_sum fun r _ => ?_
      exact mul_le_mul
        (div_le_div_of_nonneg_right (evalPoly2R_mono_1026 _ hw1_nn hw1_le hw2_nn hw2_le) (by norm_num))
        (pow_le_pow_left₀ hx2 hx2u r.val) (pow_nonneg hx2 r.val)
        (div_nonneg (evalPoly2R_nonneg_1026 _ (by dsimp only [w1h]; positivity) (by dsimp only [w2h]; positivity)) (by norm_num))
    have hc0_le : (1 / 2 : ℝ) * v1 ^ 2 ≤ (1 / 2 : ℝ) * v1h ^ 2 := by
      have hv1s : v1 ^ 2 ≤ v1h ^ 2 := pow_le_pow_left₀ hv1_nn hv1_le 2
      exact mul_le_mul_of_nonneg_left hv1s (by norm_num)
    have hc1_le : 1 + v1 + v1 * v2 + (1 / 3 : ℝ) * v2 ^ 2 ≤
        1 + v1h + v1h * v2h + (1 / 3 : ℝ) * v2h ^ 2 := by
      have hvv : v1 * v2 ≤ v1h * v2h :=
        mul_le_mul hv1_le hv2_le hv2_nn (hv1_nn.trans hv1_le)
      have hv2s : v2 ^ 2 ≤ v2h ^ 2 := pow_le_pow_left₀ hv2_nn hv2_le 2
      exact add_le_add (add_le_add (add_le_add le_rfl hv1_le) hvv)
        (mul_le_mul_of_nonneg_left hv2s (by norm_num))
    have hc1_nn : 0 ≤ 1 + v1 + v1 * v2 + (1 / 3 : ℝ) * v2 ^ 2 := by positivity
    refine ⟨mul_nonneg (sq_nonneg u12) hsum_nn, ?_, by positivity, ?_, by positivity, ?_⟩
    · exact (mul_le_mul hu12_sq hsum_le hsum_nn (by norm_num)).trans hsp4_ub
    · have hinner : (1 / 2 : ℝ) * v1 ^ 2 + (1 + v1 + v1 * v2 + (1 / 3 : ℝ) * v2 ^ 2) * x.2.2 ≤
          (1 / 2 : ℝ) * v1h ^ 2 + (1 + v1h + v1h * v2h + (1 / 3 : ℝ) * v2h ^ 2) * (72 / 10000) :=
        add_le_add hc0_le (mul_le_mul hc1_le hx3u hx3 (hc1_nn.trans hc1_le))
      exact (mul_le_mul hu12_sq hinner (by positivity) (by norm_num)).trans ha34_ub
    · have hinner : (1 / 2 : ℝ) * v1 ^ 2 + (1 + v1 + v1 * v2 + (1 / 3 : ℝ) * v2 ^ 2) * x.1 ≤
          (1 / 2 : ℝ) * v1h ^ 2 + (1 + v1h + v1h * v2h + (1 / 3 : ℝ) * v2h ^ 2) * (18 / 1000) :=
        add_le_add hc0_le (mul_le_mul hc1_le hx1u hx1 (hc1_nn.trans hc1_le))
      exact (mul_le_mul hu12_sq hinner (by positivity) (by norm_num)).trans ha33_ub
  constructor
  · intro n
    induction n with
    | zero => dsimp only [xStar]; norm_num
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hstep_box _ ih.1 ih.2.1 ih.2.2.1 ih.2.2.2.1 ih.2.2.2.2.1 ih.2.2.2.2.2
  · dsimp only [su2BareObs, xStar]
    have hb4_le : (2 : ℝ) ^ ((1 : ℝ) / 3) / certC4_1026 ≤ (126 / 100) / (1124 / 1000) := by
      dsimp only [certC4_1026]; exact div_le_div_of_nonneg_right h21_hi.le (by norm_num)
    have hb3_le : (2 : ℝ) ^ ((1 : ℝ) / 3) / certC3_1026 ≤ (126 / 100) / (1071 / 1000) := by
      dsimp only [certC3_1026]; exact div_le_div_of_nonneg_right h21_hi.le (by norm_num)
    have hd1_le :
        (∑ r : Fin 5, (evalPoly2R (d1Ex36 r) w1 w2 / 36) * (62 / 10000 : ℝ) ^ r.val) ≤
        (∑ r : Fin 5, (evalPoly2R (d1Ex36 r) w1h w2h / 36) * (62 / 10000 : ℝ) ^ r.val) :=
      Finset.sum_le_sum fun r _ =>
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (evalPoly2R_mono_1026 _ hw1_nn hw1_le hw2_nn hw2_le) (by norm_num))
          (by positivity)
    have hd3_le :
        (∑ r : Fin 5, (evalPoly2R (d3Ex36 r) w1 w2 / 36) * (62 / 10000 : ℝ) ^ r.val) ≤
        (∑ r : Fin 5, (evalPoly2R (d3Ex36 r) w1h w2h / 36) * (62 / 10000 : ℝ) ^ r.val) :=
      Finset.sum_le_sum fun r _ =>
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (evalPoly2R_mono_1026 _ hw1_nn hw1_le hw2_nn hw2_le) (by norm_num))
          (by positivity)
    have hd1_nn : 0 ≤ ∑ r : Fin 5, (evalPoly2R (d1Ex36 r) w1 w2 / 36) * (62 / 10000 : ℝ) ^ r.val :=
      Finset.sum_nonneg fun r _ =>
        mul_nonneg (div_nonneg (evalPoly2R_nonneg_1026 _ hw1_nn hw2_nn) (by norm_num)) (by positivity)
    have hd3_nn : 0 ≤ ∑ r : Fin 5, (evalPoly2R (d3Ex36 r) w1 w2 / 36) * (62 / 10000 : ℝ) ^ r.val :=
      Finset.sum_nonneg fun r _ =>
        mul_nonneg (div_nonneg (evalPoly2R_nonneg_1026 _ hw1_nn hw2_nn) (by norm_num)) (by positivity)
    have hd1_num : ((126 / 100 : ℝ) / (1124 / 1000)) *
        (∑ r : Fin 5, (evalPoly2R (d1Ex36 r) w1h w2h / 36) * (62 / 10000 : ℝ) ^ r.val) < 32 / 100 := by
      norm_num [w1h, w2h, Fin.sum_univ_succ, d1Ex36, evalPoly2R]
    have hd3_num : ((126 / 100 : ℝ) / (1124 / 1000)) ^ 3 *
        (∑ r : Fin 5, (evalPoly2R (d3Ex36 r) w1h w2h / 36) * (62 / 10000 : ℝ) ^ r.val) < 74 / 100 := by
      norm_num [w1h, w2h, Fin.sum_univ_succ, d3Ex36, evalPoly2R]
    have hk3_num : ((126 / 100 : ℝ) / (1071 / 1000)) ^ 3 *
        ((1 / 2 : ℝ) + 3 * (18 / 1000) * (72 / 10000)) < 82 / 100 := by
      norm_num
    refine ⟨?_, ?_, ?_⟩
    · exact lt_of_le_of_lt (mul_le_mul hb4_le hd1_le hd1_nn (by norm_num)) hd1_num
    · have hb43 : ((2 : ℝ) ^ ((1 : ℝ) / 3) / certC4_1026) ^ 3 ≤ ((126 / 100 : ℝ) / (1124 / 1000)) ^ 3 :=
        pow_le_pow_left₀ (by dsimp only [certC4_1026]; positivity) hb4_le 3
      exact lt_of_le_of_lt (mul_le_mul hb43 hd3_le hd3_nn (by norm_num)) hd3_num
    · have hb33 : ((2 : ℝ) ^ ((1 : ℝ) / 3) / certC3_1026) ^ 3 ≤ ((126 / 100 : ℝ) / (1071 / 1000)) ^ 3 :=
        pow_le_pow_left₀ (by dsimp only [certC3_1026]; positivity) hb3_le 3
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hb33 (by norm_num)) hk3_num

private lemma u1BareStep_mono_1026 {u u' : ℝ} (hu : 0 ≤ u) (huu' : u ≤ u')
    (x y : ℝ × ℝ × ℝ) (hx1 : 0 ≤ x.1) (hx2 : 0 ≤ x.2.1) (hx3 : 0 ≤ x.2.2)
    (h1 : x.1 ≤ y.1) (h2 : x.2.1 ≤ y.2.1) (h3 : x.2.2 ≤ y.2.2) :
    (u1BareStep u x).1 ≤ (u1BareStep u' y).1 ∧
    (u1BareStep u x).2.1 ≤ (u1BareStep u' y).2.1 ∧
    (u1BareStep u x).2.2 ≤ (u1BareStep u' y).2.2 := by
  have hup : ∀ k : ℕ, u ^ k ≤ u' ^ k := fun k => pow_le_pow_left₀ hu huu' k
  have hp30 : u1K3Poly0 u ≤ u1K3Poly0 u' := by unfold u1K3Poly0; linarith [hup 1, hup 2]
  have hp31 : u1K3Poly1 u ≤ u1K3Poly1 u' := by unfold u1K3Poly1; linarith [hup 1, hup 2, hup 3]
  have hp40 : u1K4Poly0 u ≤ u1K4Poly0 u' := by
    unfold u1K4Poly0; linarith [hup 1, hup 2, hup 3, hup 4, hup 5]
  have hp41 : u1K4Poly1 u ≤ u1K4Poly1 u' := by
    unfold u1K4Poly1; linarith [hup 1, hup 2, hup 3, hup 4, hup 5, hup 6]
  have hp42 : u1K4Poly2 u ≤ u1K4Poly2 u' := by
    unfold u1K4Poly2; linarith [hup 1, hup 2, hup 3, hup 4, hup 5, hup 6]
  have hp43 : u1K4Poly3 u ≤ u1K4Poly3 u' := by
    unfold u1K4Poly3; linarith [hup 1, hup 2, hup 3, hup 4, hup 5, hup 6]
  have hp40_nn : 0 ≤ u1K4Poly0 u := by unfold u1K4Poly0; positivity
  have hp41_nn : 0 ≤ u1K4Poly1 u := by unfold u1K4Poly1; positivity
  have hp42_nn : 0 ≤ u1K4Poly2 u := by unfold u1K4Poly2; positivity
  have hp43_nn : 0 ≤ u1K4Poly3 u := by unfold u1K4Poly3; positivity
  have hp30_nn : 0 ≤ u1K3Poly0 u := by unfold u1K3Poly0; positivity
  have hp31_nn : 0 ≤ u1K3Poly1 u := by unfold u1K3Poly1; positivity
  unfold u1BareStep
  refine ⟨?_, ?_, ?_⟩
  · have hsum : u1K4Poly0 u + u1K4Poly1 u * x.2.1 + u1K4Poly2 u * x.2.1 ^ 2 + u1K4Poly3 u * x.2.1 ^ 3 ≤
        u1K4Poly0 u' + u1K4Poly1 u' * y.2.1 + u1K4Poly2 u' * y.2.1 ^ 2 + u1K4Poly3 u' * y.2.1 ^ 3 := by
      have hm1 := mul_le_mul hp41 h2 hx2 (hp41_nn.trans hp41)
      have hm2 := mul_le_mul hp42 (pow_le_pow_left₀ hx2 h2 2) (pow_nonneg hx2 2) (hp42_nn.trans hp42)
      have hm3 := mul_le_mul hp43 (pow_le_pow_left₀ hx2 h2 3) (pow_nonneg hx2 3) (hp43_nn.trans hp43)
      linarith
    exact mul_le_mul (hup 2) hsum (by positivity) (by positivity)
  · have hsum : u1K3Poly0 u + u1K3Poly1 u * x.2.2 ≤ u1K3Poly0 u' + u1K3Poly1 u' * y.2.2 := by
      have hm := mul_le_mul hp31 h3 hx3 (hp31_nn.trans hp31)
      linarith
    exact mul_le_mul (hup 2) hsum (by positivity) (by positivity)
  · have hsum : u1K3Poly0 u + u1K3Poly1 u * x.1 ≤ u1K3Poly0 u' + u1K3Poly1 u' * y.1 := by
      have hm := mul_le_mul hp31 h1 hx1 (hp31_nn.trans hp31)
      linarith
    exact mul_le_mul (hup 2) hsum (by positivity) (by positivity)

/-- **Unconditional 4D Wilson `U(1)` Divergence at `β = 513/500 = 1.026`
(`u1_l4_divergence_at_1026`)**:
Since `u(513/500) > 4555/10000 > 4535/10000 > u(51/50)`, monotonicity of `u1BareStep`
yields exponential blowup `4 * (6/5)^k` and divergence to `+∞`. -/
theorem u1_l4_divergence_at_1026 :
    let u := su2BesselI 1 (513 / 500) / su2BesselI 0 (513 / 500)
    (∀ k : ℕ, 4 * (6 / 5 : ℝ) ^ k ≤ ((u1BareStep u)^[6 + k] (0, 0, 0)).1) ∧
    (∀ M : ℝ, ∃ n : ℕ, M < ((u1BareStep u)^[n] (0, 0, 0)).1) := by
  intro u
  set u102 := su2BesselI 1 (51 / 50) / su2BesselI 0 (51 / 50)
  have hu102_lo : (4534 / 10000 : ℝ) < u102 := literal_su2_u1_bessel_enclosures_102.2.2.2.2.2.2.2.2.1
  have hu102_hi : u102 < (4535 / 10000 : ℝ) := literal_su2_u1_bessel_enclosures_102.2.2.2.2.2.2.2.2.2
  have hu1026_lo : (4555 / 10000 : ℝ) < u := literal_su2_u1_bessel_enclosures_1026.2.2.2.2.2.2.2.2.1
  have hu102_nn : 0 ≤ u102 := by linarith
  have hu_le : u102 ≤ u := by linarith
  have hiter : ∀ n : ℕ,
      0 ≤ ((u1BareStep u102)^[n] (0, 0, 0)).1 ∧
      0 ≤ ((u1BareStep u102)^[n] (0, 0, 0)).2.1 ∧
      0 ≤ ((u1BareStep u102)^[n] (0, 0, 0)).2.2 ∧
      ((u1BareStep u102)^[n] (0, 0, 0)).1 ≤ ((u1BareStep u)^[n] (0, 0, 0)).1 ∧
      ((u1BareStep u102)^[n] (0, 0, 0)).2.1 ≤ ((u1BareStep u)^[n] (0, 0, 0)).2.1 ∧
      ((u1BareStep u102)^[n] (0, 0, 0)).2.2 ≤ ((u1BareStep u)^[n] (0, 0, 0)).2.2 := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rcases ih with ⟨h1, h2, h3, hl1, hl2, hl3⟩
      have hnn := u1BareStep_mono_1026 le_rfl hu102_nn (0, 0, 0) ((u1BareStep u102)^[m] (0, 0, 0))
        le_rfl le_rfl le_rfl h1 h2 h3
      have h0eq : u1BareStep 0 (0, 0, 0) = (0, 0, 0) := by
        simp [u1BareStep]
      rw [h0eq] at hnn
      have hmon := u1BareStep_mono_1026 hu102_nn hu_le _ _ h1 h2 h3 hl1 hl2 hl3
      simp only [Function.iterate_succ_apply']
      exact ⟨hnn.1, hnn.2.1, hnn.2.2, hmon.1, hmon.2.1, hmon.2.2⟩
  refine ⟨fun k => (u1_l4_divergence_at_102.1 k).trans (hiter (6 + k)).2.2.2.1, fun M => ?_⟩
  rcases u1_l4_divergence_at_102.2 M with ⟨n, hn⟩
  exact ⟨n, lt_of_lt_of_le hn (hiter n).2.2.2.1⟩

/-- **Unconditional Global Failure of Haar-Matched Abelianized `SU(2)` at `β = 513/500 = 1.026`
(`abelianized_su2_global_failure_at_1026`)**:
Because `u_{1/2}(513/500) > u_{1/2}(51/50)` and `u_1(513/500) > u_1(51/50)`, monotonicity
of `abBareStep` and `abBareObs` in `(u12, u1)` implies `1 < max(k4_d1, k4_d3, k3_d3)` for
every continuous credit pair `(c4, c3) ∈ (0, ∞)^2`. -/
theorem abelianized_su2_global_failure_at_1026 :
    let u12 := su2WilsonRatio (513 / 500) 1
    let u1 := su2WilsonRatio (513 / 500) 2
    ∀ c4 c3 : ℝ, 0 < c4 → 0 < c3 →
      let x2 := (abBareStep u12 u1 c4 c3)^[2] (0, 0, 0)
      let obs := abBareObs u12 u1 c4 c3 x2
      1 < max obs.1 (max obs.2.1 obs.2.2) := by
  intro u12 u1 c4 c3 hc4 hc3 x2 obs
  set u12a := su2WilsonRatio (51 / 50) 1
  set u1a := su2WilsonRatio (51 / 50) 2
  have ha12_lo := literal_su2_u1_bessel_enclosures_102.1
  have ha12_hi := literal_su2_u1_bessel_enclosures_102.2.1
  have ha1_lo := literal_su2_u1_bessel_enclosures_102.2.2.1
  have ha1_hi := literal_su2_u1_bessel_enclosures_102.2.2.2.1
  have hb12_lo := literal_su2_u1_bessel_enclosures_1026.1
  have hb1_lo := literal_su2_u1_bessel_enclosures_1026.2.2.1
  have hu12a_nn : 0 ≤ u12a := by dsimp only [u12a]; linarith
  have hu1a_nn : 0 ≤ u1a := by dsimp only [u1a]; linarith
  have hu12_le : u12a ≤ u12 := by dsimp only [u12a, u12]; linarith
  have hu1_le : u1a ≤ u1 := by dsimp only [u1a, u1]; linarith
  have hstep_mono : ∀ x y : ℝ × ℝ × ℝ,
      0 ≤ x.1 → 0 ≤ x.2.1 → 0 ≤ x.2.2 →
      x.1 ≤ y.1 → x.2.1 ≤ y.2.1 → x.2.2 ≤ y.2.2 →
      (0 ≤ (abBareStep u12a u1a c4 c3 x).1 ∧
       0 ≤ (abBareStep u12a u1a c4 c3 x).2.1 ∧
       0 ≤ (abBareStep u12a u1a c4 c3 x).2.2 ∧
       (abBareStep u12a u1a c4 c3 x).1 ≤ (abBareStep u12 u1 c4 c3 y).1 ∧
       (abBareStep u12a u1a c4 c3 x).2.1 ≤ (abBareStep u12 u1 c4 c3 y).2.1 ∧
       (abBareStep u12a u1a c4 c3 x).2.2 ≤ (abBareStep u12 u1 c4 c3 y).2.2) := by
    intro x y hx1 hx2 hx3 hxy1 hxy2 hxy3
    dsimp only [abBareStep]
    have hw1_nn : 0 ≤ c4 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12a := by positivity
    have hw2_nn : 0 ≤ c4 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1a := by positivity
    have hv1_nn : 0 ≤ c3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12a := by positivity
    have hv2_nn : 0 ≤ c3 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1a := by positivity
    have hw1_le : c4 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12a ≤ c4 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12 :=
      mul_le_mul_of_nonneg_left hu12_le (by positivity)
    have hw2_le : c4 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1a ≤ c4 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1 :=
      mul_le_mul_of_nonneg_left hu1_le (by positivity)
    have hv1_le : c3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12a ≤ c3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12 :=
      mul_le_mul_of_nonneg_left hu12_le (by positivity)
    have hv2_le : c3 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1a ≤ c3 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1 :=
      mul_le_mul_of_nonneg_left hu1_le (by positivity)
    have hu12_sq : u12a ^ 2 ≤ u12 ^ 2 := pow_le_pow_left₀ hu12a_nn hu12_le 2
    have hsp_nn : 0 ≤ ∑ r : Fin 4, evalPoly2R (sp4Ab1 r) (c4 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12a)
        (c4 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1a) * x.2.1 ^ r.val :=
      Finset.sum_nonneg fun r _ =>
        mul_nonneg (evalPoly2R_nonneg_1026 _ hw1_nn hw2_nn) (pow_nonneg hx2 r.val)
    have hsp_le :
        (∑ r : Fin 4, evalPoly2R (sp4Ab1 r) (c4 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12a)
          (c4 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1a) * x.2.1 ^ r.val) ≤
        (∑ r : Fin 4, evalPoly2R (sp4Ab1 r) (c4 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12)
          (c4 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1) * y.2.1 ^ r.val) :=
      Finset.sum_le_sum fun r _ =>
        mul_le_mul (evalPoly2R_mono_1026 _ hw1_nn hw1_le hw2_nn hw2_le)
          (pow_le_pow_left₀ hx2 hxy2 r.val) (pow_nonneg hx2 r.val)
          (evalPoly2R_nonneg_1026 _ (hw1_nn.trans hw1_le) (hw2_nn.trans hw2_le))
    have hv1s : (c3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12a) ^ 2 ≤ (c3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12) ^ 2 :=
      pow_le_pow_left₀ hv1_nn hv1_le 2
    have hv2s : (c3 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1a) ^ 2 ≤ (c3 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1) ^ 2 :=
      pow_le_pow_left₀ hv2_nn hv2_le 2
    have hvv : (c3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12a) * (c3 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1a) ≤
        (c3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12) * (c3 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1) :=
      mul_le_mul hv1_le hv2_le hv2_nn (hv1_nn.trans hv1_le)
    have hc1_le :
        1 + 2 * (c3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12a) +
          2 * (c3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12a) * (c3 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1a) +
          (c3 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1a) ^ 2 ≤
        1 + 2 * (c3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12) +
          2 * (c3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12) * (c3 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1) +
          (c3 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1) ^ 2 := by
      linarith
    have hc1_nn : 0 ≤ 1 + 2 * (c3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12a) +
        2 * (c3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12a) * (c3 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1a) +
        (c3 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1a) ^ 2 := by positivity
    refine ⟨mul_nonneg (sq_nonneg u12a) hsp_nn, by positivity, by positivity, ?_, ?_, ?_⟩
    · exact mul_le_mul hu12_sq hsp_le hsp_nn (sq_nonneg u12)
    · exact mul_le_mul hu12_sq (add_le_add hv1s (mul_le_mul hc1_le hxy3 hx3 (hc1_nn.trans hc1_le)))
        (by positivity) (sq_nonneg u12)
    · exact mul_le_mul hu12_sq (add_le_add hv1s (mul_le_mul hc1_le hxy1 hx1 (hc1_nn.trans hc1_le)))
        (by positivity) (sq_nonneg u12)
  set x2a := (abBareStep u12a u1a c4 c3)^[2] (0, 0, 0)
  have hs1 := hstep_mono (0, 0, 0) (0, 0, 0) le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl
  have hs2 := hstep_mono _ _ hs1.1 hs1.2.1 hs1.2.2.1 hs1.2.2.2.1 hs1.2.2.2.2.1 hs1.2.2.2.2.2
  have hx2a_eq : x2a = abBareStep u12a u1a c4 c3 (abBareStep u12a u1a c4 c3 (0, 0, 0)) := rfl
  have hx2_eq : x2 = abBareStep u12 u1 c4 c3 (abBareStep u12 u1 c4 c3 (0, 0, 0)) := rfl
  have hx2a_nn1 : 0 ≤ x2a.1 := by rw [hx2a_eq]; exact hs2.1
  have hx2a_nn2 : 0 ≤ x2a.2.1 := by rw [hx2a_eq]; exact hs2.2.1
  have hx2a_nn3 : 0 ≤ x2a.2.2 := by rw [hx2a_eq]; exact hs2.2.2.1
  have hx2_le1 : x2a.1 ≤ x2.1 := by rw [hx2a_eq, hx2_eq]; exact hs2.2.2.2.1
  have hx2_le2 : x2a.2.1 ≤ x2.2.1 := by rw [hx2a_eq, hx2_eq]; exact hs2.2.2.2.2.1
  have hx2_le3 : x2a.2.2 ≤ x2.2.2 := by rw [hx2a_eq, hx2_eq]; exact hs2.2.2.2.2.2
  set obsa := abBareObs u12a u1a c4 c3 x2a
  have hobs_le : obsa.1 ≤ obs.1 ∧ obsa.2.1 ≤ obs.2.1 ∧ obsa.2.2 ≤ obs.2.2 := by
    dsimp only [obsa, obs, abBareObs]
    have hw1_nn : 0 ≤ c4 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12a := by positivity
    have hw2_nn : 0 ≤ c4 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1a := by positivity
    have hw1_le : c4 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12a ≤ c4 * (2 : ℝ) ^ ((2 : ℝ) / 3) * u12 :=
      mul_le_mul_of_nonneg_left hu12_le (by positivity)
    have hw2_le : c4 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1a ≤ c4 * (3 : ℝ) ^ ((2 : ℝ) / 3) * u1 :=
      mul_le_mul_of_nonneg_left hu1_le (by positivity)
    refine ⟨?_, ?_, ?_⟩
    · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact Finset.sum_le_sum fun r _ =>
        mul_le_mul (evalPoly2R_mono_1026 _ hw1_nn hw1_le hw2_nn hw2_le)
          (pow_le_pow_left₀ hx2a_nn2 hx2_le2 r.val) (pow_nonneg hx2a_nn2 r.val)
          (evalPoly2R_nonneg_1026 _ (hw1_nn.trans hw1_le) (hw2_nn.trans hw2_le))
    · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact Finset.sum_le_sum fun r _ =>
        mul_le_mul (evalPoly2R_mono_1026 _ hw1_nn hw1_le hw2_nn hw2_le)
          (pow_le_pow_left₀ hx2a_nn2 hx2_le2 r.val) (pow_nonneg hx2a_nn2 r.val)
          (evalPoly2R_nonneg_1026 _ (hw1_nn.trans hw1_le) (hw2_nn.trans hw2_le))
    · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hm := mul_le_mul hx2_le1 hx2_le3 hx2a_nn3 (hx2a_nn1.trans hx2_le1)
      linarith
  have hfail102 := abelianized_su2_global_failure_at_102 c4 c3 hc4 hc3
  have hmax_le : max obsa.1 (max obsa.2.1 obsa.2.2) ≤ max obs.1 (max obs.2.1 obs.2.2) :=
    max_le_max hobs_le.1 (max_le_max hobs_le.2.1 hobs_le.2.2)
  exact lt_of_lt_of_le hfail102 hmax_le

end ControlsAndBare1026

/- ## 5. Explicit Box Threshold and End-to-End Bridge at `β = 513/500 = 1.026` -/

noncomputable section EndToEndBridge1026

/-- **Explicit Box Threshold at `β = 513/500 = 1.026` (`explicit_box_threshold_1026`)**:
Because `certC4_1026 + 8 * certC3_1026 + 24 * certC2_1026 < certC4 + 8 * certC3 + 24 * certC2`,
the identical stride-3 box scale `certBoxScale102 = 600000` forces the finite-size defect
below `1 / 1000`. -/
theorem explicit_box_threshold_1026 :
    (108 : ℝ) * (certBoxScale102 : ℝ) ^ 4 * (certC4_1026 + 8 * certC3_1026 + 24 * certC2_1026) *
      Real.exp (-(certAKP * (certBoxScale102 : ℝ))) ≤ 1 / 1000 := by
  have hsum : certC4_1026 + 8 * certC3_1026 + 24 * certC2_1026 ≤ certC4 + 8 * certC3 + 24 * certC2 := by
    unfold certC4_1026 certC3_1026 certC2_1026 certC4 certC3 certC2
    norm_num
  have hstep :
      (108 : ℝ) * (certBoxScale102 : ℝ) ^ 4 * (certC4_1026 + 8 * certC3_1026 + 24 * certC2_1026) *
        Real.exp (-(certAKP * (certBoxScale102 : ℝ))) ≤
      (108 : ℝ) * (certBoxScale102 : ℝ) ^ 4 * (certC4 + 8 * certC3 + 24 * certC2) *
        Real.exp (-(certAKP * (certBoxScale102 : ℝ))) := by
    have hpref : 0 ≤ (108 : ℝ) * (certBoxScale102 : ℝ) ^ 4 := by positivity
    have hexp : 0 ≤ Real.exp (-(certAKP * (certBoxScale102 : ℝ))) := (Real.exp_pos _).le
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hpref) hexp
  exact hstep.trans explicit_box_threshold_102

/-- **Explicit External Numerical Boundary at `β = 513/500 = 1.026`
(`Beta1026ExternalNumericalCert`)**:
Isolates strictly the external deterministic computations verified by `certify_1026.py`
(`128`-bit MPFR interval LP, Metal GPU `cert-gpu` / ARM64 NEON `cert-cpu` `no-8-ALL`
propagation at `M_EXACT = 48`, hardware `FE_UPWARD` `bn_id`-simple-cycle DFS through
`m = 12`, and `DMAX = 11` exact GMP `6j²` 37-channel contraction `ρ_max = 0.99266 < 1`). -/
structure Beta1026ExternalNumericalCert where
  ρ_max : ℝ
  hρ_le : ρ_max ≤ 1
  rep : Stride3PolymerRep (513 / 500) certC4_1026 certC3_1026 certC2_1026 certAKP ρ_max certBoxScale102

/-- **Literal 4D Wilson `SU(2)` Volume-Uniform Transfer-Operator Mass Gap at `β = 513/500 = 1.026`
(`wilson_1026_transferGap_of_stride3_rep`)**. -/
theorem wilson_1026_transferGap_of_stride3_rep
    {ρ_max : ℝ} (hρ : ρ_max ≤ 1)
    (rep : Stride3PolymerRep (513 / 500) certC4_1026 certC3_1026 certC2_1026 certAKP ρ_max certBoxScale102) :
    rectDefect (3 * certBoxScale102) (513 / 500) ≤ 1 / 1000 ∧
    (∀ (n : ℕ) (hn : 3 * (3 * certBoxScale102) ≤ n) (a_time : ℝ), 0 < a_time →
      have : NeZero n := ⟨by unfold certBoxScale102 at hn; omega⟩
      TransferGap (wilsonPhysTransfer n n n (513 / 500)) (wilsonPhysVac n n n (513 / 500))
        (wilsonTopEig n n n (513 / 500)) a_time
        (Real.log (125 / 98) / (((3 * certBoxScale102 : ℕ) : ℝ) * a_time))) ∧
    (∀ (n : ℕ) (hn : 3 * (3 * certBoxScale102) ≤ n) (a_time : ℝ), 0 < a_time →
      ∀ (e : Fin 3 → Bool), e ≠ (fun _ => false) →
      have : NeZero n := ⟨by unfold certBoxScale102 at hn; omega⟩
      SelectedSectorGap (wilsonPhysTransfer n n n (513 / 500)) (fluxSector n n n e)
        (wilsonTopEig n n n (513 / 500)) a_time
        (Real.log (125 / 98) / (((3 * certBoxScale102 : ℕ) : ℝ) * a_time))) := by
  have hc4 : 0 ≤ certC4_1026 := by unfold certC4_1026; norm_num
  have hc3 : 0 ≤ certC3_1026 := by unfold certC3_1026; norm_num
  have hc2 : 0 ≤ certC2_1026 := by unfold certC2_1026; norm_num
  have ha : 0 < certAKP := cert_params_pos.2.2.2
  have hdef_abs := wilson_rectDefect_of_stride3_rep hc4 hc3 hc2 ha hρ rep
  have hdef : rectDefect (3 * certBoxScale102) (513 / 500) ≤ 1 / 1000 :=
    (le_abs_self _).trans (hdef_abs.trans explicit_box_threshold_1026)
  have ht3 : 3 ≤ 3 * certBoxScale102 := by unfold certBoxScale102; omega
  have hβ : (0 : ℝ) ≤ 513 / 500 := by norm_num
  refine ⟨hdef, ?_, ?_⟩
  · intro n hn a_time ha_t
    exact wilson_transferGap_of_defect ht3 hn hβ ha_t hdef
  · intro n hn a_time ha_t e he
    exact wilson_fluxSectorGap_of_defect ht3 hn hβ ha_t hdef e he

/-- **End-to-End 4D Wilson `SU(2)` vs `U(1)` Non-Abelian Separation Bridge at `β = 513/500 = 1.026`
(`su2_1026_complete_separation_bridge`)**:
Assembles the coupling separation `513/500 > 1022/1000 > 1011133/1000000`, unconditional 4D
Wilson `U(1)` divergence, unconditional Haar-matched Abelianized `SU(2)` global failure for all
continuous `(c4, c3) > 0`, unconditional `DMAX = 3` exact `6j²` bare contraction, and
volume-uniform `TransferGap` and `SelectedSectorGap` on literal `wilsonPhysTransfer n n n (513/500)`. -/
theorem su2_1026_complete_separation_bridge (ext : Beta1026ExternalNumericalCert) :
    ((513 / 500 : ℝ) > 1022 / 1000 ∧ (1022 / 1000 : ℝ) > 1011133 / 1000000) ∧
    (∀ M : ℝ, ∃ n : ℕ,
      M < ((u1BareStep (su2BesselI 1 (513 / 500) / su2BesselI 0 (513 / 500)))^[n] (0, 0, 0)).1) ∧
    (∀ c4 c3 : ℝ, 0 < c4 → 0 < c3 →
      let x2 := (abBareStep (su2WilsonRatio (513 / 500) 1) (su2WilsonRatio (513 / 500) 2) c4 c3)^[2] (0, 0, 0)
      let obs := abBareObs (su2WilsonRatio (513 / 500) 1) (su2WilsonRatio (513 / 500) 2) c4 c3 x2
      1 < max obs.1 (max obs.2.1 obs.2.2)) ∧
    (let obs := su2BareObs (su2WilsonRatio (513 / 500) 1) (su2WilsonRatio (513 / 500) 2)
        certC4_1026 certC3_1026 (18 / 1000, 62 / 10000, 72 / 10000);
      obs.1 < 32 / 100 ∧ obs.2.1 < 74 / 100 ∧ obs.2.2 < 82 / 100) ∧
    rectDefect (3 * certBoxScale102) (513 / 500) ≤ 1 / 1000 ∧
    (∀ (n : ℕ) (hn : 3 * (3 * certBoxScale102) ≤ n) (a_time : ℝ), 0 < a_time →
      have : NeZero n := ⟨by unfold certBoxScale102 at hn; omega⟩
      TransferGap (wilsonPhysTransfer n n n (513 / 500)) (wilsonPhysVac n n n (513 / 500))
        (wilsonTopEig n n n (513 / 500)) a_time
        (Real.log (125 / 98) / (((3 * certBoxScale102 : ℕ) : ℝ) * a_time))) ∧
    (∀ (n : ℕ) (hn : 3 * (3 * certBoxScale102) ≤ n) (a_time : ℝ), 0 < a_time →
      ∀ (e : Fin 3 → Bool), e ≠ (fun _ => false) →
      have : NeZero n := ⟨by unfold certBoxScale102 at hn; omega⟩
      SelectedSectorGap (wilsonPhysTransfer n n n (513 / 500)) (fluxSector n n n e)
        (wilsonTopEig n n n (513 / 500)) a_time
        (Real.log (125 / 98) / (((3 * certBoxScale102 : ℕ) : ℝ) * a_time))) := by
  have hgap := wilson_1026_transferGap_of_stride3_rep ext.hρ_le ext.rep
  exact ⟨⟨by norm_num, by norm_num⟩, u1_l4_divergence_at_1026.2,
    abelianized_su2_global_failure_at_1026, su2_exact_6j_bare_contraction_1026.2,
    hgap.1, hgap.2.1, hgap.2.2⟩

end EndToEndBridge1026

end SU2Separation
