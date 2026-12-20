module

public import gromov.local_decomp.spacetime_germ.cert_data_i8
public import gromov.local_decomp.spacetime_germ.cert_data_k3

@[expose] public section

/-!
Master mod-19 rank certificate assembly:
telescopes `FullRowRank 0 → ⋯ → FullRowRank 10` and combines degree-11 pivot, syzygy-1,
syzygy-2, and non-pivot families to prove `5364 ≤ M_19.rank`.
-/

set_option autoImplicit false

open scoped Matrix

namespace Gromov.LocalDecomp.SpacetimeGerm

private lemma fullRowRank_of_prev {D : ℕ} (h : FullRowRank (D - 1)) (hD1 : 1 ≤ D) :
    ∀ f : RowIdx → ZMod 19, (∀ r, D ≤ miDeg r.1.val → f r = 0) → f ᵥ* M_half = 0 → f = 0 :=
  fun f hf => h f (fun r hgt => hf r (by omega))

private lemma card_tele_ge {D e1 e2 e3 : ℕ} (hD : D ≤ 11)
    (hsum : (if 3 ≤ D then (D - 3 + 3).choose 3 else 0) ≤ e1 + e2 + e3)
    (hle : (if 3 ≤ D then (D - 3 + 3).choose 3 else 0) ≤ 4 * (D + 3).choose 3) :
    Fintype.card { row : RowIdx // miDeg row.1.val ≤ D } ≤ Fintype.card (TeleIdx D e1 e2 e3) := by
  simp only [TeleIdx, Fintype.card_sum, Fintype.card_fin, card_PivIdx, card_row_lt_add_eq hD]
  rw [card_HomMI_val D hD]
  split_ifs with h3
  · rw [card_HomMI_val (D - 3) (by omega)]
    simp only [h3, ↓reduceIte] at hsum hle
    omega
  · omega

private theorem fullRowRank_0 : FullRowRank 0 := by
  have htele := telescope_linearIndependent w3_prime_mod19 w3_not_dvd_w0_mod19 w3_coeff_3000_mod19
    hValidPhi_cert.2.2 (D := 0) (e1 := 0) (e2 := 0) (e3 := 0) (by omega)
    (fun f hf _ => funext fun r => hf r (Nat.zero_le _))
    (by omega) (by omega)
    Fin.elim0 Fin.elim0 (fun j => j.elim0) (fun j => j.elim0) (fun i => i.elim0)
    Fin.elim0 Fin.elim0 (fun j => j.elim0) (fun j => j.elim0) (fun i => i.elim0)
    Fin.elim0 Fin.elim0 (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) (fun i => i.elim0)
  exact fullRowRank_of_linIndep _ htele.1 htele.2 (card_tele_ge (by omega) (by decide) (by decide))

private theorem fullRowRank_1 : FullRowRank 1 := by
  have htele := telescope_linearIndependent w3_prime_mod19 w3_not_dvd_w0_mod19 w3_coeff_3000_mod19
    hValidPhi_cert.2.2 (D := 1) (e1 := 0) (e2 := 0) (e3 := 0) (by omega)
    (fullRowRank_of_prev fullRowRank_0 (by omega))
    (by omega) (by omega)
    Fin.elim0 Fin.elim0 (fun j => j.elim0) (fun j => j.elim0) (fun i => i.elim0)
    Fin.elim0 Fin.elim0 (fun j => j.elim0) (fun j => j.elim0) (fun i => i.elim0)
    Fin.elim0 Fin.elim0 (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) (fun i => i.elim0)
  exact fullRowRank_of_linIndep _ htele.1 htele.2 (card_tele_ge (by omega) (by decide) (by decide))

private theorem fullRowRank_2 : FullRowRank 2 := by
  have htele := telescope_linearIndependent w3_prime_mod19 w3_not_dvd_w0_mod19 w3_coeff_3000_mod19
    hValidPhi_cert.2.2 (D := 2) (e1 := 0) (e2 := 0) (e3 := 0) (by omega)
    (fullRowRank_of_prev fullRowRank_1 (by omega))
    (by omega) (by omega)
    Fin.elim0 Fin.elim0 (fun j => j.elim0) (fun j => j.elim0) (fun i => i.elim0)
    Fin.elim0 Fin.elim0 (fun j => j.elim0) (fun j => j.elim0) (fun i => i.elim0)
    Fin.elim0 Fin.elim0 (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) (fun i => i.elim0)
  exact fullRowRank_of_linIndep _ htele.1 htele.2 (card_tele_ge (by omega) (by decide) (by decide))

private theorem fullRowRank_3 : FullRowRank 3 := by
  have htele := telescope_linearIndependent w3_prime_mod19 w3_not_dvd_w0_mod19 w3_coeff_3000_mod19
    hValidPhi_cert.2.2 (D := 3) (e1 := 1) (e2 := 0) (e3 := 0) (by omega)
    (fullRowRank_of_prev fullRowRank_2 (by omega))
    (by omega) (by omega)
    syz1_sel_3 K1_vec_3 (fun j => (K1_spec_3 j).1) (fun j => (K1_spec_3 j).2.1) (fun i j => (K1_spec_3 j).2.2 i)
    Fin.elim0 Fin.elim0 (fun j => j.elim0) (fun j => j.elim0) (fun i => i.elim0)
    Fin.elim0 Fin.elim0 (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) (fun i => i.elim0)
  exact fullRowRank_of_linIndep _ htele.1 htele.2 (card_tele_ge (by omega) (by decide) (by decide))

private theorem fullRowRank_4 : FullRowRank 4 := by
  have htele := telescope_linearIndependent w3_prime_mod19 w3_not_dvd_w0_mod19 w3_coeff_3000_mod19
    hValidPhi_cert.2.2 (D := 4) (e1 := 4) (e2 := 0) (e3 := 0) (by omega)
    (fullRowRank_of_prev fullRowRank_3 (by omega))
    (by omega) (by omega)
    syz1_sel_4 K1_vec_4 (fun j => (K1_spec_4 j).1) (fun j => (K1_spec_4 j).2.1) (fun i j => (K1_spec_4 j).2.2 i)
    Fin.elim0 Fin.elim0 (fun j => j.elim0) (fun j => j.elim0) (fun i => i.elim0)
    Fin.elim0 Fin.elim0 (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) (fun i => i.elim0)
  exact fullRowRank_of_linIndep _ htele.1 htele.2 (card_tele_ge (by omega) (by decide) (by decide))

private theorem fullRowRank_5 : FullRowRank 5 := by
  have htele := telescope_linearIndependent w3_prime_mod19 w3_not_dvd_w0_mod19 w3_coeff_3000_mod19
    hValidPhi_cert.2.2 (D := 5) (e1 := 10) (e2 := 0) (e3 := 0) (by omega)
    (fullRowRank_of_prev fullRowRank_4 (by omega))
    (by omega) (by omega)
    syz1_sel_5 K1_vec_5 (fun j => (K1_spec_5 j).1) (fun j => (K1_spec_5 j).2.1) (fun i j => (K1_spec_5 j).2.2 i)
    Fin.elim0 Fin.elim0 (fun j => j.elim0) (fun j => j.elim0) (fun i => i.elim0)
    Fin.elim0 Fin.elim0 (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) (fun i => i.elim0)
  exact fullRowRank_of_linIndep _ htele.1 htele.2 (card_tele_ge (by omega) (by decide) (by decide))

private theorem fullRowRank_6 : FullRowRank 6 := by
  have htele := telescope_linearIndependent w3_prime_mod19 w3_not_dvd_w0_mod19 w3_coeff_3000_mod19
    hValidPhi_cert.2.2 (D := 6) (e1 := 16) (e2 := 4) (e3 := 0) (by omega)
    (fullRowRank_of_prev fullRowRank_5 (by omega))
    (by omega) (by omega)
    syz1_sel_6 K1_vec_6 (fun j => (K1_spec_6 j).1) (fun j => (K1_spec_6 j).2.1) (fun i j => (K1_spec_6 j).2.2 i)
    syz2_sel_5 K2_vec_5 (fun j row hlt => (K2_spec_5 j).1 row (by omega)) (fun j => (K2_spec_5 j).2.1) (fun i j => (K2_spec_5 j).2.2 i)
    Fin.elim0 Fin.elim0 (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) (fun i => i.elim0)
  exact fullRowRank_of_linIndep _ htele.1 htele.2 (card_tele_ge (by omega) (by decide) (by decide))

private theorem fullRowRank_7 : FullRowRank 7 := by
  have htele := telescope_linearIndependent w3_prime_mod19 w3_not_dvd_w0_mod19 w3_coeff_3000_mod19
    hValidPhi_cert.2.2 (D := 7) (e1 := 22) (e2 := 13) (e3 := 0) (by omega)
    (fullRowRank_of_prev fullRowRank_6 (by omega))
    (by omega) (by omega)
    syz1_sel_7 K1_vec_7 (fun j => (K1_spec_7 j).1) (fun j => (K1_spec_7 j).2.1) (fun i j => (K1_spec_7 j).2.2 i)
    syz2_sel_6 K2_vec_6 (fun j row hlt => (K2_spec_6 j).1 row (by omega)) (fun j => (K2_spec_6 j).2.1) (fun i j => (K2_spec_6 j).2.2 i)
    Fin.elim0 Fin.elim0 (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) (fun i => i.elim0)
  exact fullRowRank_of_linIndep _ htele.1 htele.2 (card_tele_ge (by omega) (by decide) (by decide))

private theorem fullRowRank_8 : FullRowRank 8 := by
  have htele := telescope_linearIndependent w3_prime_mod19 w3_not_dvd_w0_mod19 w3_coeff_3000_mod19
    hValidPhi_cert.2.2 (D := 8) (e1 := 28) (e2 := 22) (e3 := 6) (by omega)
    (fullRowRank_of_prev fullRowRank_7 (by omega))
    (by omega) (by omega)
    syz1_sel_8 K1_vec_8 (fun j => (K1_spec_8 j).1) (fun j => (K1_spec_8 j).2.1) (fun i j => (K1_spec_8 j).2.2 i)
    syz2_sel_7 K2_vec_7 (fun j row hlt => (K2_spec_7 j).1 row (by omega)) (fun j => (K2_spec_7 j).2.1) (fun i j => (K2_spec_7 j).2.2 i)
    nonpiv_sel_8 K3_vec_8 (fun j => (K3_spec_8 j).1) (fun j => (K3_spec_8 j).2.1) (fun j => (K3_spec_8 j).2.2.1) (fun j => (K3_spec_8 j).2.2.2.1) (fun i j => (K3_spec_8 j).2.2.2.2 i)
  exact fullRowRank_of_linIndep _ htele.1 htele.2 (card_tele_ge (by omega) (by decide) (by decide))

private theorem fullRowRank_9 : FullRowRank 9 := by
  have htele := telescope_linearIndependent w3_prime_mod19 w3_not_dvd_w0_mod19 w3_coeff_3000_mod19
    hValidPhi_cert.2.2 (D := 9) (e1 := 34) (e2 := 22) (e3 := 28) (by omega)
    (fullRowRank_of_prev fullRowRank_8 (by omega))
    (by omega) (by omega)
    syz1_sel_9 K1_vec_9 (fun j => (K1_spec_9 j).1) (fun j => (K1_spec_9 j).2.1) (fun i j => (K1_spec_9 j).2.2 i)
    syz2_sel_8 K2_vec_8 (fun j row hlt => (K2_spec_8 j).1 row (by omega)) (fun j => (K2_spec_8 j).2.1) (fun i j => (K2_spec_8 j).2.2 i)
    nonpiv_sel_9 K3_vec_9 (fun j => (K3_spec_9 j).1) (fun j => (K3_spec_9 j).2.1) (fun j => (K3_spec_9 j).2.2.1) (fun j => (K3_spec_9 j).2.2.2.1) (fun i j => (K3_spec_9 j).2.2.2.2 i)
  exact fullRowRank_of_linIndep _ htele.1 htele.2 (card_tele_ge (by omega) (by decide) (by decide))

private theorem fullRowRank_10 : FullRowRank 10 := by
  have htele := telescope_linearIndependent w3_prime_mod19 w3_not_dvd_w0_mod19 w3_coeff_3000_mod19
    hValidPhi_cert.2.2 (D := 10) (e1 := 40) (e2 := 22) (e3 := 58) (by omega)
    (fullRowRank_of_prev fullRowRank_9 (by omega))
    (by omega) (by omega)
    syz1_sel_10 K1_vec_10 (fun j => (K1_spec_10 j).1) (fun j => (K1_spec_10 j).2.1) (fun i j => (K1_spec_10 j).2.2 i)
    syz2_sel_9 K2_vec_9 (fun j row hlt => (K2_spec_9 j).1 row (by omega)) (fun j => (K2_spec_9 j).2.1) (fun i j => (K2_spec_9 j).2.2 i)
    nonpiv_sel_10 K3_vec_10 (fun j => (K3_spec_10 j).1) (fun j => (K3_spec_10 j).2.1) (fun j => (K3_spec_10 j).2.2.1) (fun j => (K3_spec_10 j).2.2.2.1) (fun i j => (K3_spec_10 j).2.2.2.2 i)
  exact fullRowRank_of_linIndep _ htele.1 htele.2 (card_tele_ge (by omega) (by decide) (by decide))

/-- **Main Mod-19 Rank Certificate Theorem**: `5364 ≤ M_19.rank`. -/
theorem rank_M_19 : 5364 ≤ M_19.rank := by
  have htele := telescope_linearIndependent w3_prime_mod19 w3_not_dvd_w0_mod19 w3_coeff_3000_mod19
    hValidPhi_cert.2.2 (D := 11) (e1 := 46) (e2 := 22) (e3 := 1) (by omega)
    (fullRowRank_of_prev fullRowRank_10 (by omega))
    (by omega) (by omega)
    syz1_sel_11 K1_vec_11 (fun j => (K1_spec_11 j).1) (fun j => (K1_spec_11 j).2.1) (fun i j => (K1_spec_11 j).2.2 i)
    syz2_sel_10 K2_vec_10 (fun j row hlt => (K2_spec_10 j).1 row (by omega)) (fun j => (K2_spec_10 j).2.1) (fun i j => (K2_spec_10 j).2.2 i)
    nonpiv_sel_11 K3_vec_11 (fun j => (K3_spec_11 j).1) (fun j => (K3_spec_11 j).2.1)
    (fun j => (K3_spec_11 j).2.2.1) (fun j => (K3_spec_11 j).2.2.2.1) (fun i j => (K3_spec_11 j).2.2.2.2 i)
  have hrk := rank_M_19_of_linIndep _ htele.2
  have hlt11 : Fintype.card { r : RowIdx // miDeg r.1.val < 11 } = 4004 := by
    rw [← card_row_le_10]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun r => by omega)
  have hcard : Fintype.card (TeleIdx 11 46 22 1) = 5364 := by
    simp only [TeleIdx, Fintype.card_sum, Fintype.card_fin, card_PivIdx, hlt11]
    rw [card_HomMI_val 11 (by omega), card_HomMI_val 8 (by omega)]
    decide
  omega

end Gromov.LocalDecomp.SpacetimeGerm
end
