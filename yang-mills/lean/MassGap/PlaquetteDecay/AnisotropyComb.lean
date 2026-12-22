module

public import MassGap.PlaquetteDecay.HypercubicSymmetry

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped BigOperators Classical
open YMMassGap.Excitation

namespace YMMassGap.PlaquetteDecay

abbrev SiteZ3 := ℤ × ℤ × ℤ

abbrev EdgeZ3 := SiteZ3 × Fin 3

def stepZ3 (v : SiteZ3) (d : Fin 3) : SiteZ3 :=
  match d with
  | ⟨0, _⟩ => (v.1 + 1, v.2.1, v.2.2)
  | ⟨1, _⟩ => (v.1, v.2.1 + 1, v.2.2)
  | ⟨2, _⟩ => (v.1, v.2.1, v.2.2 + 1)

def edgeZ3Inc (w : SiteZ3) (e : EdgeZ3) : Prop :=
  w = e.1 ∨ w = stepZ3 e.1 e.2

private lemma stepZ3_ne_self (v : SiteZ3) (d : Fin 3) : stepZ3 v d ≠ v := by
  rcases v with ⟨x, y, z⟩
  fin_cases d <;> simp [stepZ3]

private lemma stepZ3_inj {v₁ v₂ : SiteZ3} {d : Fin 3} (h : stepZ3 v₁ d = stepZ3 v₂ d) :
    v₁ = v₂ := by
  rcases v₁ with ⟨x1, y1, z1⟩
  rcases v₂ with ⟨x2, y2, z2⟩
  fin_cases d <;> simp only [stepZ3, Prod.mk.injEq] at h ⊢ <;> omega

def parityZ3 (v : SiteZ3) : ℤ := (v.1 + v.2.1 + v.2.2) % 2

private lemma parityZ3_stepZ3_ne (v : SiteZ3) (d : Fin 3) :
    parityZ3 (stepZ3 v d) ≠ parityZ3 v := by
  rcases v with ⟨x, y, z⟩
  fin_cases d <;> simp [parityZ3, stepZ3] <;> omega

private lemma parityZ3_eq_of_edgeZ3Inc_ne {u w : SiteZ3} {e : EdgeZ3}
    (hu : edgeZ3Inc u e) (hw : edgeZ3Inc w e) (hne : u ≠ w) :
    parityZ3 u ≠ parityZ3 w := by
  rcases hu with rfl | rfl <;> rcases hw with h | h
  · exact absurd h.symm hne
  · rw [h]; exact (parityZ3_stepZ3_ne e.1 e.2).symm
  · rw [h]; exact parityZ3_stepZ3_ne e.1 e.2
  · exact absurd h.symm hne

private lemma edgeZ3_eq_of_inc_both {u v : SiteZ3} (huv : u ≠ v) {e₁ e₂ : EdgeZ3}
    (hu1 : edgeZ3Inc u e₁) (hv1 : edgeZ3Inc v e₁)
    (hu2 : edgeZ3Inc u e₂) (hv2 : edgeZ3Inc v e₂) : e₁ = e₂ := by
  rcases e₁ with ⟨a, d1⟩
  rcases e₂ with ⟨b, d2⟩
  have h1 : (a = u ∧ stepZ3 a d1 = v) ∨ (a = v ∧ stepZ3 a d1 = u) := by
    rcases hu1 with rfl | h1 <;> rcases hv1 with rfl | h2
    · exact absurd rfl huv
    · exact Or.inl ⟨rfl, h2.symm⟩
    · exact Or.inr ⟨rfl, h1.symm⟩
    · exact absurd (h1.trans h2.symm) huv
  have h2 : (b = u ∧ stepZ3 b d2 = v) ∨ (b = v ∧ stepZ3 b d2 = u) := by
    rcases hu2 with rfl | ha <;> rcases hv2 with rfl | hb
    · exact absurd rfl huv
    · exact Or.inl ⟨rfl, hb.symm⟩
    · exact Or.inr ⟨rfl, ha.symm⟩
    · exact absurd (ha.trans hb.symm) huv
  have hcoord : ∀ (p : SiteZ3) (i j : Fin 3), stepZ3 p i = stepZ3 p j → i = j := by
    intro ⟨x, y, z⟩ i j h
    fin_cases i <;> fin_cases j <;> simp only [stepZ3, Prod.mk.injEq] at h <;> first | rfl | omega
  have hno_rev : ∀ (p q : SiteZ3) (i j : Fin 3), stepZ3 p i = q → stepZ3 q j = p → False := by
    intro ⟨x1, y1, z1⟩ ⟨x2, y2, z2⟩ i j h1 h2
    fin_cases i <;> fin_cases j <;> simp only [stepZ3, Prod.mk.injEq] at h1 h2 <;> omega
  rcases h1 with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;> rcases h2 with ⟨rfl, h2⟩ | ⟨rfl, h2⟩
  · exact Prod.ext rfl (hcoord _ _ _ (h1.trans h2.symm))
  · exact absurd (hno_rev _ _ _ _ h1 h2) id
  · exact absurd (hno_rev _ _ _ _ h2 h1) id
  · exact Prod.ext rfl (hcoord _ _ _ (h1.trans h2.symm))

private lemma exists_other_endpoint {u : SiteZ3} {e : EdgeZ3} (hu : edgeZ3Inc u e) :
    ∃ w : SiteZ3, w ≠ u ∧ edgeZ3Inc w e ∧ parityZ3 w ≠ parityZ3 u := by
  rcases hu with rfl | h
  · exact ⟨stepZ3 e.1 e.2, stepZ3_ne_self e.1 e.2, Or.inr rfl, parityZ3_stepZ3_ne e.1 e.2⟩
  · rw [h]
    exact ⟨e.1, (stepZ3_ne_self e.1 e.2).symm, Or.inl rfl, (parityZ3_stepZ3_ne e.1 e.2).symm⟩

private lemma exists_other_edge {E : Finset EdgeZ3} {w : SiteZ3} {e₀ : EdgeZ3}
    (he₀ : e₀ ∈ E) (hinc : edgeZ3Inc w e₀)
    (hdeg : 2 ≤ (E.filter fun e => edgeZ3Inc w e).card) :
    ∃ e₁ ∈ E, e₁ ≠ e₀ ∧ edgeZ3Inc w e₁ := by
  have hmem : e₀ ∈ E.filter fun e => edgeZ3Inc w e := Finset.mem_filter.mpr ⟨he₀, hinc⟩
  have hpos : 0 < ((E.filter fun e => edgeZ3Inc w e).erase e₀).card := by
    rw [Finset.card_erase_of_mem hmem]; omega
  obtain ⟨e₁, he₁⟩ := Finset.card_pos.mp hpos
  rw [Finset.mem_erase, Finset.mem_filter] at he₁
  exact ⟨e₁, he₁.2.1, he₁.1, he₁.2.2⟩

theorem z3_min_deg_two_bound (E : Finset EdgeZ3) (hE : E.Nonempty)
    (hdeg : ∀ w : SiteZ3, (∃ e ∈ E, edgeZ3Inc w e) →
      2 ≤ (E.filter fun e => edgeZ3Inc w e).card) :
    6 ≤ 2 * (E.filter fun e => e.2 ≠ 2).card + (E.filter fun e => e.2 = 2).card := by

  have hcard4 : 4 ≤ E.card := by
    obtain ⟨e₀, he₀⟩ := hE
    let u := e₀.1
    let v := stepZ3 e₀.1 e₀.2
    have huv : u ≠ v := (stepZ3_ne_self e₀.1 e₀.2).symm
    have hpu_ne_pv : parityZ3 u ≠ parityZ3 v := (parityZ3_stepZ3_ne e₀.1 e₀.2).symm
    obtain ⟨e₁, he₁, he₁_ne, hu1⟩ :=
      exists_other_edge he₀ (Or.inl rfl) (hdeg u ⟨e₀, he₀, Or.inl rfl⟩)
    obtain ⟨w₁, hw₁_ne_u, hw₁_e1, hpw1_ne_pu⟩ := exists_other_endpoint hu1
    have hw₁_ne_v : w₁ ≠ v := fun h =>
      he₁_ne (edgeZ3_eq_of_inc_both huv hu1 (h ▸ hw₁_e1) (Or.inl rfl) (Or.inr rfl))
    obtain ⟨e₂, he₂, he₂_ne, hv2⟩ :=
      exists_other_edge he₀ (Or.inr rfl) (hdeg v ⟨e₀, he₀, Or.inr rfl⟩)
    obtain ⟨w₂, hw₂_ne_v, hw₂_e2, hpw2_ne_pv⟩ := exists_other_endpoint hv2
    have hw₂_ne_u : w₂ ≠ u := fun h =>
      he₂_ne (edgeZ3_eq_of_inc_both huv (h ▸ hw₂_e2) hv2 (Or.inl rfl) (Or.inr rfl))
    have he₁_ne_e₂ : e₁ ≠ e₂ := fun h =>
      he₁_ne (edgeZ3_eq_of_inc_both huv hu1 (h ▸ hv2) (Or.inl rfl) (Or.inr rfl))
    have hw₁_ne_w₂ : w₁ ≠ w₂ := by
      intro h
      have hpu_mod : parityZ3 u = 0 ∨ parityZ3 u = 1 := by unfold parityZ3; omega
      have hpv_mod : parityZ3 v = 0 ∨ parityZ3 v = 1 := by unfold parityZ3; omega
      have hpw1_mod : parityZ3 w₁ = 0 ∨ parityZ3 w₁ = 1 := by unfold parityZ3; omega
      have h1 : parityZ3 w₁ ≠ parityZ3 u := hpw1_ne_pu
      have h2 : parityZ3 w₂ ≠ parityZ3 v := hpw2_ne_pv
      rw [h] at h1 hpw1_mod
      omega
    obtain ⟨e₃, he₃, he₃_ne_e1, hw1_e3⟩ :=
      exists_other_edge he₁ hw₁_e1 (hdeg w₁ ⟨e₁, he₁, hw₁_e1⟩)
    have he₃_ne_e0 : e₃ ≠ e₀ := by
      intro h; rw [h] at hw1_e3
      rcases hw1_e3 with h1 | h2
      · exact hw₁_ne_u h1
      · exact hw₁_ne_v h2
    have he₃_ne_e2 : e₃ ≠ e₂ := by
      intro h; rw [h] at hw1_e3
      have h2end : ∀ x, edgeZ3Inc x e₂ → x = v ∨ x = w₂ := by
        intro x hx
        rcases hv2 with hv2' | hv2' <;> rcases hw₂_e2 with hw2' | hw2'
        · exact absurd (hv2'.trans hw2'.symm) hw₂_ne_v.symm
        · rcases hx with rfl | rfl
          · exact Or.inl hv2'.symm
          · exact Or.inr hw2'.symm
        · rcases hx with rfl | rfl
          · exact Or.inr hw2'.symm
          · exact Or.inl hv2'.symm
        · exact absurd (hv2'.trans hw2'.symm) hw₂_ne_v.symm
      rcases h2end w₁ hw1_e3 with h1 | h2
      · exact hw₁_ne_v h1
      · exact hw₁_ne_w₂ h2
    have hsub : ({e₀, e₁, e₂, e₃} : Finset EdgeZ3) ⊆ E := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have hcard_eq : ({e₀, e₁, e₂, e₃} : Finset EdgeZ3).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [he₃_ne_e2.symm]
      · simp [he₁_ne_e₂, he₃_ne_e1.symm]
      · simp [he₁_ne.symm, he₂_ne.symm, he₃_ne_e0.symm]
    exact hcard_eq ▸ Finset.card_le_card hsub

  have hhoriz2 : 2 ≤ (E.filter fun e => e.2 ≠ 2).card := by
    let V : Finset SiteZ3 := E.biUnion fun e => {e.1, stepZ3 e.1 e.2}
    have hV_mem : ∀ w, w ∈ V ↔ ∃ e ∈ E, edgeZ3Inc w e := by
      intro w
      simp [V, edgeZ3Inc]
    have hV_ne : V.Nonempty := by
      obtain ⟨e₀, he₀⟩ := hE
      exact ⟨e₀.1, (hV_mem e₀.1).mpr ⟨e₀, he₀, Or.inl rfl⟩⟩
    let zMax : ℤ := V.sup' hV_ne fun w => w.2.2
    let zMin : ℤ := V.inf' hV_ne fun w => w.2.2
    have hz_le : ∀ w ∈ V, w.2.2 ≤ zMax := fun w hw => Finset.le_sup' (fun w : SiteZ3 => w.2.2) hw
    have hz_ge : ∀ w ∈ V, zMin ≤ w.2.2 := fun w hw => Finset.inf'_le (fun w : SiteZ3 => w.2.2) hw
    by_cases heq : zMin = zMax
    · have hfilt : E.filter (fun e => e.2 ≠ 2) = E := by
        refine Finset.filter_true_of_mem fun e he => ?_
        intro h2
        have h1 : e.1 ∈ V := (hV_mem e.1).mpr ⟨e, he, Or.inl rfl⟩
        have h2v : stepZ3 e.1 e.2 ∈ V := (hV_mem _).mpr ⟨e, he, Or.inr rfl⟩
        have ha : e.1.2.2 = zMax := le_antisymm (hz_le _ h1) (heq ▸ hz_ge _ h1)
        have hb : (stepZ3 e.1 e.2).2.2 = zMax := le_antisymm (hz_le _ h2v) (heq ▸ hz_ge _ h2v)
        rw [h2] at hb
        simp [stepZ3] at hb
        omega
      rw [hfilt]; omega
    · have hlt : zMin < zMax := lt_of_le_of_ne (by
        obtain ⟨w, hw⟩ := hV_ne; exact (hz_ge w hw).trans (hz_le w hw)) heq
      obtain ⟨wMax, hwMax_V, hwMax_z0⟩ := Finset.exists_mem_eq_sup' hV_ne (fun w : SiteZ3 => w.2.2)
      obtain ⟨wMin, hwMin_V, hwMin_z0⟩ := Finset.exists_mem_eq_inf' hV_ne (fun w : SiteZ3 => w.2.2)
      have hwMax_z : wMax.2.2 = zMax := hwMax_z0.symm
      have hwMin_z : wMin.2.2 = zMin := hwMin_z0.symm

      have htop : ∃ eT ∈ E, eT.2 ≠ 2 ∧ eT.1.2.2 = zMax := by
        have hdegMax := hdeg wMax ((hV_mem wMax).mp hwMax_V)
        obtain ⟨e1, he1⟩ := Finset.card_pos.mp (by omega : 0 < (E.filter fun e => edgeZ3Inc wMax e).card)
        rw [Finset.mem_filter] at he1
        obtain ⟨e2, he2_E, he2_ne, he2_inc⟩ := exists_other_edge he1.1 he1.2 hdegMax
        have hv_unique : ∀ e ∈ E, edgeZ3Inc wMax e → e.2 = 2 →
            e = ((wMax.1, wMax.2.1, wMax.2.2 - 1), 2) := by
          intro ⟨⟨x, y, z⟩, d⟩ he hinc hd
          dsimp only at hd; subst hd
          rcases hinc with h1 | h2
          · exfalso
            have hstep : stepZ3 (x, y, z) 2 ∈ V := (hV_mem _).mpr ⟨((x, y, z), 2), he, Or.inr rfl⟩
            have hle := hz_le _ hstep
            simp only [stepZ3] at hle
            have hz1 : wMax.2.2 = z := by rw [h1]
            omega
          · simp only [stepZ3] at h2
            rcases wMax with ⟨wx, wy, wz⟩
            simp only [Prod.mk.injEq] at h2
            exact Prod.ext (Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega) (by dsimp only; omega))) rfl
        have hhz : ∀ e ∈ E, edgeZ3Inc wMax e → e.2 ≠ 2 → e.1.2.2 = zMax := by
          intro ⟨⟨x, y, z⟩, d⟩ _ hinc hd
          dsimp only at hd ⊢
          rcases hinc with h1 | h2
          · have hz1 : wMax.2.2 = z := by rw [h1]
            omega
          · fin_cases d
            · simp only [stepZ3] at h2
              have hz1 : wMax.2.2 = z := by rw [h2]
              omega
            · simp only [stepZ3] at h2
              have hz1 : wMax.2.2 = z := by rw [h2]
              omega
            · exact absurd rfl hd
        by_cases h1 : e1.2 = 2
        · by_cases h2 : e2.2 = 2
          · exact absurd ((hv_unique e2 he2_E he2_inc h2).trans (hv_unique e1 he1.1 he1.2 h1).symm) he2_ne
          · exact ⟨e2, he2_E, h2, hhz e2 he2_E he2_inc h2⟩
        · exact ⟨e1, he1.1, h1, hhz e1 he1.1 he1.2 h1⟩

      have hbot : ∃ eB ∈ E, eB.2 ≠ 2 ∧ eB.1.2.2 = zMin := by
        have hdegMin := hdeg wMin ((hV_mem wMin).mp hwMin_V)
        obtain ⟨e1, he1⟩ := Finset.card_pos.mp (by omega : 0 < (E.filter fun e => edgeZ3Inc wMin e).card)
        rw [Finset.mem_filter] at he1
        obtain ⟨e2, he2_E, he2_ne, he2_inc⟩ := exists_other_edge he1.1 he1.2 hdegMin
        have hv_unique : ∀ e ∈ E, edgeZ3Inc wMin e → e.2 = 2 → e = (wMin, 2) := by
          intro ⟨⟨x, y, z⟩, d⟩ he hinc hd
          dsimp only at hd; subst hd
          rcases hinc with h1 | h2
          · exact Prod.ext h1.symm rfl
          · exfalso
            have hbase : (x, y, z) ∈ V := (hV_mem _).mpr ⟨((x, y, z), 2), he, Or.inl rfl⟩
            have hge : zMin ≤ z := hz_ge _ hbase
            simp only [stepZ3] at h2
            have hz1 : wMin.2.2 = z + 1 := by rw [h2]
            omega
        have hhz : ∀ e ∈ E, edgeZ3Inc wMin e → e.2 ≠ 2 → e.1.2.2 = zMin := by
          intro ⟨⟨x, y, z⟩, d⟩ _ hinc hd
          dsimp only at hd ⊢
          rcases hinc with h1 | h2
          · have hz1 : wMin.2.2 = z := by rw [h1]
            omega
          · fin_cases d
            · simp only [stepZ3] at h2
              have hz1 : wMin.2.2 = z := by rw [h2]
              omega
            · simp only [stepZ3] at h2
              have hz1 : wMin.2.2 = z := by rw [h2]
              omega
            · exact absurd rfl hd
        by_cases h1 : e1.2 = 2
        · by_cases h2 : e2.2 = 2
          · exact absurd ((hv_unique e2 he2_E he2_inc h2).trans (hv_unique e1 he1.1 he1.2 h1).symm) he2_ne
          · exact ⟨e2, he2_E, h2, hhz e2 he2_E he2_inc h2⟩
        · exact ⟨e1, he1.1, h1, hhz e1 he1.1 he1.2 h1⟩
      obtain ⟨eT, heT_E, heT_h, heT_z⟩ := htop
      obtain ⟨eB, heB_E, heB_h, heB_z⟩ := hbot
      have hneTB : eT ≠ eB := fun h => by rw [h] at heT_z; omega
      have hsub : ({eT, eB} : Finset EdgeZ3) ⊆ E.filter fun e => e.2 ≠ 2 := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨heT_E, heT_h⟩
        · exact Finset.mem_filter.mpr ⟨heB_E, heB_h⟩
      have hc2 : ({eT, eB} : Finset EdgeZ3).card = 2 := by
        rw [Finset.card_pair hneTB]
      calc 2 = ({eT, eB} : Finset EdgeZ3).card := hc2.symm
        _ ≤ (E.filter fun e => e.2 ≠ 2).card := Finset.card_le_card hsub

  have hpart : (E.filter fun e => e.2 ≠ 2).card + (E.filter fun e => e.2 = 2).card = E.card := by
    have h := Finset.card_filter_add_card_filter_not (s := E) (p := fun e : EdgeZ3 => e.2 = 2)
    have hne_eq : (E.filter fun e => e.2 ≠ 2) = E.filter fun e => ¬ (e.2 = 2) := rfl
    rw [hne_eq]
    omega
  omega

abbrev CubePlaq (K : ℕ) := CubeSite K × (Fin 4 × Fin 4)

def plaqAdj (K : ℕ) (q r : CubePlaq K) : Prop :=
  q ≠ r ∧ ¬ Disjoint (cubePlaqLinks K q) (cubePlaqLinks K r)

lemma plaqAdj_symm {K : ℕ} {q r : CubePlaq K} (h : plaqAdj K q r) : plaqAdj K r q :=
  ⟨h.1.symm, fun hd => h.2 hd.symm⟩

def q0Cube (K : ℕ) (hK : 1 ≤ K) : CubePlaq K :=
  unitPlaq0 K hK

def qkCube (K k : ℕ) (hk : k + 1 ≤ K) : CubePlaq K :=
  mkCubePlaq K (0, 0, (k : ℤ), (k : ℤ))
    (by
      rw [siteZ4Norm_le_iff]
      simp only [Int.natAbs_zero, Int.natAbs_natCast]
      omega)
    (0, 1)

lemma q0Cube_mem (K : ℕ) (hK : 1 ≤ K) : q0Cube K hK ∈ cubePlaqSet K := by
  unfold q0Cube unitPlaq0 mkCubePlaq cubePlaqSet isCubePlaq
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, show ((0, 1) : Fin 4 × Fin 4) ∈ plaqPairs4 by decide, ?_⟩
  simp only [cubeToZ4_z4ToCube, stepSiteZ4, siteZ4Norm_le_iff, Int.natAbs_zero]
  omega

lemma qkCube_mem (K k : ℕ) (hk : k + 1 ≤ K) : qkCube K k hk ∈ cubePlaqSet K := by
  unfold qkCube mkCubePlaq cubePlaqSet isCubePlaq
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, show ((0, 1) : Fin 4 × Fin 4) ∈ plaqPairs4 by decide, ?_⟩
  simp only [cubeToZ4_z4ToCube, stepSiteZ4, siteZ4Norm_le_iff, Int.natAbs_zero, Int.natAbs_natCast]
  omega

lemma cubePlaqLinks_q0Cube (K : ℕ) (hK : 1 ≤ K) :
    cubePlaqLinks K (q0Cube K hK) = plaqLinksZ4 (0, 0, 0, 0) 0 1 :=
  cubePlaqLinks_unitPlaq0_eq hK

lemma cubePlaqLinks_qkCube (K k : ℕ) (hk : k + 1 ≤ K) :
    cubePlaqLinks K (qkCube K k hk) = plaqLinksZ4 (0, 0, (k : ℤ), (k : ℤ)) 0 1 := by
  unfold cubePlaqLinks qkCube mkCubePlaq
  simp [cubeToZ4_z4ToCube]

lemma q0Cube_ne_qkCube {K k : ℕ} (hk1 : 1 ≤ k) (hkK : k + 1 ≤ K) :
    q0Cube K (by omega) ≠ qkCube K k hkK := by
  intro h
  have hz := congrArg (fun q => (cubeToZ4 K q.1).2.2.2) h
  unfold q0Cube unitPlaq0 qkCube mkCubePlaq at hz
  simp only [cubeToZ4_z4ToCube] at hz
  omega

def ReachIn {α : Type*} (adj : α → α → Prop) (U : Finset α) (x y : α) : Prop :=
  Relation.ReflTransGen (fun a b => a ∈ U ∧ b ∈ U ∧ adj a b) x y

def IsConn {α : Type*} (adj : α → α → Prop) (C : Finset α) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, ReachIn adj C x y

private lemma exists_boundary_edge_of_reach {α : Type*} {adj : α → α → Prop} {U : Finset α}
    {x y : α} (h : ReachIn adj U x y) (P : α → Prop) (hx : P x) (hy : ¬ P y) :
    ∃ a ∈ U, ∃ b ∈ U, adj a b ∧ P a ∧ ¬ P b := by
  induction h with
  | refl => exact absurd hx hy
  | @tail b c hxb hbc ih =>
    by_cases hb : P b
    · exact ⟨b, hbc.1, c, hbc.2.1, hbc.2.2, hb, hy⟩
    · exact ih hb

private lemma mem_plaqLinksZ4_z3_bounds {z : SiteZ4} {μ ν : Fin 4} (hlt : μ < ν) {e : LinkZ4}
    (he : e ∈ plaqLinksZ4 z μ ν) :
    (ν ≠ 3 → e.1.2.2.2 = z.2.2.2) ∧
    (ν = 3 → e.1.2.2.2 = z.2.2.2 ∨ e.1.2.2.2 = z.2.2.2 + 1) := by
  simp only [plaqLinksZ4, Finset.mem_insert, Finset.mem_singleton] at he
  rcases z with ⟨z0, z1, z2, z3⟩
  constructor
  · intro hν3
    have hμ3 : μ ≠ 3 := fun h => by subst h; fin_cases ν <;> simp at hlt
    rcases he with rfl | rfl | rfl | rfl
    · rfl
    · fin_cases μ <;> simp [stepSiteZ4] at hμ3 ⊢
    · fin_cases ν <;> simp [stepSiteZ4] at hν3 ⊢
    · rfl
  · intro hν3
    subst hν3
    have hμ3 : μ ≠ 3 := ne_of_lt hlt
    rcases he with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · fin_cases μ <;> simp [stepSiteZ4] at hμ3 ⊢
    · exact Or.inr rfl
    · exact Or.inl rfl

private lemma mem_plaqLinksZ4_z2_bounds {z : SiteZ4} {μ ν : Fin 4} (hlt : μ < ν) {e : LinkZ4}
    (he : e ∈ plaqLinksZ4 z μ ν) :
    (μ ≠ 2 ∧ ν ≠ 2 → e.1.2.2.1 = z.2.2.1) ∧
    (μ = 2 ∨ ν = 2 → e.1.2.2.1 = z.2.2.1 ∨ e.1.2.2.1 = z.2.2.1 + 1) := by
  simp only [plaqLinksZ4, Finset.mem_insert, Finset.mem_singleton] at he
  rcases z with ⟨z0, z1, z2, z3⟩
  constructor
  · rintro ⟨hμ2, hν2⟩
    rcases he with rfl | rfl | rfl | rfl
    · rfl
    · fin_cases μ <;> simp [stepSiteZ4] at hμ2 ⊢
    · fin_cases ν <;> simp [stepSiteZ4] at hν2 ⊢
    · rfl
  · intro h2
    rcases he with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · fin_cases μ <;> simp [stepSiteZ4]
    · fin_cases ν <;> simp [stepSiteZ4]
    · exact Or.inl rfl

private lemma link_dir3_mem_plaqLinksZ4_iff {z u : SiteZ4} {μ ν : Fin 4} (hlt : μ < ν) :
    (u, (3 : Fin 4)) ∈ plaqLinksZ4 z μ ν ↔
      ν = 3 ∧ (u = z ∨ u = stepSiteZ4 z μ) := by
  have hμ3 : μ ≠ 3 := by intro h; subst h; fin_cases ν <;> simp at hlt
  simp only [plaqLinksZ4, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro (⟨_, h⟩ | ⟨hu, hν⟩ | ⟨_, h⟩ | ⟨hu, hν⟩)
    · exact absurd h.symm hμ3
    · exact ⟨hν.symm, Or.inr hu⟩
    · exact absurd h.symm hμ3
    · exact ⟨hν.symm, Or.inl hu⟩
  · rintro ⟨rfl, rfl | rfl⟩
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)

private lemma link_dir2_mem_plaqLinksZ4_iff {z u : SiteZ4} {μ ν : Fin 4} (hlt : μ < ν) :
    (u, (2 : Fin 4)) ∈ plaqLinksZ4 z μ ν ↔
      (μ = 2 ∧ (u = z ∨ u = stepSiteZ4 z ν)) ∨ (ν = 2 ∧ (u = z ∨ u = stepSiteZ4 z μ)) := by
  simp only [plaqLinksZ4, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro (⟨hu, hμ⟩ | ⟨hu, hν⟩ | ⟨hu, hμ⟩ | ⟨hu, hν⟩)
    · exact Or.inl ⟨hμ.symm, Or.inl hu⟩
    · exact Or.inr ⟨hν.symm, Or.inr hu⟩
    · exact Or.inl ⟨hμ.symm, Or.inr hu⟩
    · exact Or.inr ⟨hν.symm, Or.inl hu⟩
  · rintro (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)

private def slab3Set {K : ℕ} (S : Finset (CubePlaq K)) (t : ℕ) : Finset (CubePlaq K) :=
  S.filter fun q => q.2.2 = 3 ∧ (cubeToZ4 K q.1).2.2.2 = (t : ℤ)

private def slab2Set {K : ℕ} (S : Finset (CubePlaq K)) (s : ℕ) : Finset (CubePlaq K) :=
  S.filter fun q => (q.2.1 = 2 ∨ q.2.2 = 2) ∧ (cubeToZ4 K q.1).2.2.1 = (s : ℤ)

private def toEdge3 {K : ℕ} (q : CubePlaq K) : EdgeZ3 :=
  let z := cubeToZ4 K q.1
  ((z.1, z.2.1, z.2.2.1), if q.2.1 = 0 then 0 else if q.2.1 = 1 then 1 else 2)

private def toEdge2 {K : ℕ} (q : CubePlaq K) : EdgeZ3 :=
  let z := cubeToZ4 K q.1
  ((z.1, z.2.1, z.2.2.2), if q.2 = (0, 2) then 0 else if q.2 = (1, 2) then 1 else 2)

private lemma slab3_bound {K k : ℕ} (hk1 : 1 ≤ k) (hkK : k + 1 ≤ K)
    {S : Finset (CubePlaq K)} (hS : S ⊆ cubePlaqSet K)
    (hconn : ReachIn (plaqAdj K) (S ∪ {q0Cube K (by omega), qkCube K k hkK})
      (q0Cube K (by omega)) (qkCube K k hkK))
    (hdeg : ∀ ez : LinkZ4,
      ez ∉ cubePlaqLinks K (q0Cube K (by omega)) →
      ez ∉ cubePlaqLinks K (qkCube K k hkK) →
      (∃ q ∈ S, ez ∈ cubePlaqLinks K q) →
      2 ≤ (S.filter fun q => ez ∈ cubePlaqLinks K q).card)
    {t : ℕ} (htk : t < k) :
    6 ≤ 2 * ((slab3Set S t).filter fun q => q.2.1 ≠ 2).card +
        ((slab3Set S t).filter fun q => q.2.1 = 2).card := by
  have hK1 : 1 ≤ K := by omega
  let q0 := q0Cube K hK1
  let qk := qkCube K k hkK
  have hq0_not_dir3 : ∀ ez : LinkZ4, ez.2 = 3 → ez ∉ cubePlaqLinks K q0 := by
    intro ez hez hmem
    rw [cubePlaqLinks_q0Cube K hK1] at hmem
    simp only [plaqLinksZ4, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl <;> simp at hez
  have hqk_not_dir3 : ∀ ez : LinkZ4, ez.2 = 3 → ez ∉ cubePlaqLinks K qk := by
    intro ez hez hmem
    rw [cubePlaqLinks_qkCube K k hkK] at hmem
    simp only [plaqLinksZ4, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl <;> simp at hez
  let E := (slab3Set S t).image toEdge3
  have hinj : Set.InjOn toEdge3 (slab3Set S t : Set (CubePlaq K)) := by
    intro q₁ hq₁ q₂ hq₂ heq
    rw [Finset.mem_coe, slab3Set, Finset.mem_filter] at hq₁ hq₂
    have hlt₁ : q₁.2.1 < q₁.2.2 := (mem_plaqPairs4_iff _).mp (Finset.mem_filter.mp (hS hq₁.1)).2.1
    have hlt₂ : q₂.2.1 < q₂.2.2 := (mem_plaqPairs4_iff _).mp (Finset.mem_filter.mp (hS hq₂.1)).2.1
    have hν₁ : q₁.2.2 = 3 := hq₁.2.1
    have hν₂ : q₂.2.2 = 3 := hq₂.2.1
    simp only [toEdge3, Prod.mk.injEq] at heq
    have hsite : cubeToZ4 K q₁.1 = cubeToZ4 K q₂.1 := by
      rcases h1 : cubeToZ4 K q₁.1 with ⟨a0, a1, a2, a3⟩
      rcases h2 : cubeToZ4 K q₂.1 with ⟨b0, b1, b2, b3⟩
      rw [h1] at heq hq₁
      rw [h2] at heq hq₂
      exact Prod.ext heq.1.1 (Prod.ext heq.1.2.1 (Prod.ext heq.1.2.2 (hq₁.2.2.trans hq₂.2.2.symm)))
    have hμ : q₁.2.1 = q₂.2.1 := by
      rcases q₁ with ⟨_, μ₁, ν₁⟩
      rcases q₂ with ⟨_, μ₂, ν₂⟩
      dsimp only at hlt₁ hlt₂ hν₁ hν₂ heq
      subst hν₁; subst hν₂
      fin_cases μ₁ <;> fin_cases μ₂ <;> simp at hlt₁ hlt₂ heq ⊢
    exact Prod.ext (cubeToZ4_injective K hsite) (Prod.ext hμ (hν₁.trans hν₂.symm))
  have hE_ne : E.Nonempty := by
    let P : CubePlaq K → Prop := fun q => ∃ e ∈ cubePlaqLinks K q, e.1.2.2.2 ≤ (t : ℤ)
    have hPq0 : P q0 := by
      refine ⟨((0, 0, 0, 0), 0), ?_, by dsimp only; omega⟩
      rw [cubePlaqLinks_q0Cube K hK1]; simp [plaqLinksZ4]
    have hPqk : ¬ P qk := by
      rintro ⟨e, he, hle⟩
      rw [cubePlaqLinks_qkCube K k hkK] at he
      simp only [plaqLinksZ4, stepSiteZ4, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl <;> dsimp only at hle <;> omega
    obtain ⟨a, haU, b, _, hab, hPa, hPb⟩ := exists_boundary_edge_of_reach hconn P hPq0 hPqk
    obtain ⟨e_sh, he_a, he_b⟩ := Finset.not_disjoint_iff.mp hab.2
    have he_sh_gt : (t : ℤ) < e_sh.1.2.2.2 := by
      by_contra hle; exact hPb ⟨e_sh, he_b, not_lt.mp hle⟩
    obtain ⟨e_lo, he_lo_a, he_lo_le⟩ := hPa
    have ha_mem : a ∈ cubePlaqSet K := by
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at haU
      rcases haU with h | rfl | rfl
      · exact hS h
      · exact q0Cube_mem K hK1
      · exact qkCube_mem K k hkK
    have halt : a.2.1 < a.2.2 := (mem_plaqPairs4_iff _).mp (Finset.mem_filter.mp ha_mem).2.1
    have hν3 : a.2.2 = 3 := by
      by_contra hne
      have h1 := (mem_plaqLinksZ4_z3_bounds halt he_a).1 hne
      have h2 := (mem_plaqLinksZ4_z3_bounds halt he_lo_a).1 hne
      omega
    have hz3 : (cubeToZ4 K a.1).2.2.2 = (t : ℤ) := by
      have h1 := (mem_plaqLinksZ4_z3_bounds halt he_a).2 hν3
      have h2 := (mem_plaqLinksZ4_z3_bounds halt he_lo_a).2 hν3
      omega
    have haS : a ∈ S := by
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at haU
      rcases haU with h | rfl | rfl
      · exact h
      · exfalso; simp [q0Cube, unitPlaq0, mkCubePlaq] at hν3
      · exfalso; simp [qkCube, mkCubePlaq] at hν3
    exact ⟨toEdge3 a, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨haS, hν3, hz3⟩)⟩
  have hE_deg : ∀ w : SiteZ3, (∃ e ∈ E, edgeZ3Inc w e) →
      2 ≤ (E.filter fun e => edgeZ3Inc w e).card := by
    intro w ⟨e, heE, hinc⟩
    obtain ⟨q, hq_sl, rfl⟩ := Finset.mem_image.mp heE
    let ez : LinkZ4 := ((w.1, w.2.1, w.2.2, (t : ℤ)), 3)
    have hq_iff : ∀ r ∈ S, ez ∈ cubePlaqLinks K r ↔
        r ∈ slab3Set S t ∧ edgeZ3Inc w (toEdge3 r) := by
      intro r hrS
      have hr_lt : r.2.1 < r.2.2 := (mem_plaqPairs4_iff _).mp (Finset.mem_filter.mp (hS hrS)).2.1
      unfold cubePlaqLinks
      rw [link_dir3_mem_plaqLinksZ4_iff hr_lt]
      rcases hz : cubeToZ4 K r.1 with ⟨x0, x1, x2, x3⟩
      rcases w with ⟨w0, w1, w2⟩
      rcases r with ⟨_, μ, ν⟩
      dsimp only at hr_lt hz ⊢
      simp only [slab3Set, toEdge3, edgeZ3Inc, Finset.mem_filter, hrS, true_and, hz]
      constructor
      · rintro ⟨hν3, hst | hst⟩
        · simp only [Prod.mk.injEq] at hst
          exact ⟨⟨hν3, hst.2.2.2.symm⟩, Or.inl (Prod.ext hst.1 (Prod.ext hst.2.1 hst.2.2.1))⟩
        · subst hν3
          fin_cases μ
          · simp only [stepSiteZ4, Prod.mk.injEq] at hst
            exact ⟨⟨rfl, hst.2.2.2.symm⟩, Or.inr (by simp [stepZ3, hst.1, hst.2.1, hst.2.2.1])⟩
          · simp only [stepSiteZ4, Prod.mk.injEq] at hst
            exact ⟨⟨rfl, hst.2.2.2.symm⟩, Or.inr (by simp [stepZ3, hst.1, hst.2.1, hst.2.2.1])⟩
          · simp only [stepSiteZ4, Prod.mk.injEq] at hst
            exact ⟨⟨rfl, hst.2.2.2.symm⟩, Or.inr (by simp [stepZ3, hst.1, hst.2.1, hst.2.2.1])⟩
          · exact absurd hr_lt (by decide)
      · rintro ⟨⟨hν3, hx3⟩, hw | hw⟩
        · simp only [Prod.mk.injEq] at hw
          exact ⟨hν3, Or.inl (Prod.ext hw.1 (Prod.ext hw.2.1 (Prod.ext hw.2.2 hx3.symm)))⟩
        · subst hν3
          fin_cases μ
          · simp [stepZ3] at hw
            exact ⟨rfl, Or.inr (by simp [stepSiteZ4, hw.1, hw.2.1, hw.2.2, hx3])⟩
          · simp [stepZ3] at hw
            exact ⟨rfl, Or.inr (by simp [stepSiteZ4, hw.1, hw.2.1, hw.2.2, hx3])⟩
          · simp [stepZ3] at hw
            exact ⟨rfl, Or.inr (by simp [stepSiteZ4, hw.1, hw.2.1, hw.2.2, hx3])⟩
          · exact absurd hr_lt (by decide)
    have hq_S : q ∈ S := (Finset.mem_filter.mp hq_sl).1
    have hdeg_ez := hdeg ez (hq0_not_dir3 ez rfl) (hqk_not_dir3 ez rfl)
      ⟨q, hq_S, (hq_iff q hq_S).mpr ⟨hq_sl, hinc⟩⟩
    have hsub : ((slab3Set S t).filter fun r => edgeZ3Inc w (toEdge3 r)).image toEdge3 ⊆
        E.filter fun e => edgeZ3Inc w e := by
      intro x hx
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
      rw [Finset.mem_filter] at hr
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hr.1, hr.2⟩
    have hcard_eq : ((slab3Set S t).filter fun r => edgeZ3Inc w (toEdge3 r)).card =
        (S.filter fun r => ez ∈ cubePlaqLinks K r).card := by
      congr 1; ext r
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hr_sl, hr_inc⟩
        have hrS := (Finset.mem_filter.mp hr_sl).1
        exact ⟨hrS, (hq_iff r hrS).mpr ⟨hr_sl, hr_inc⟩⟩
      · rintro ⟨hrS, hrez⟩
        exact (hq_iff r hrS).mp hrez
    have hcard_img : (((slab3Set S t).filter fun r => edgeZ3Inc w (toEdge3 r)).image toEdge3).card =
        ((slab3Set S t).filter fun r => edgeZ3Inc w (toEdge3 r)).card :=
      Finset.card_image_of_injOn (hinj.mono (by intro r hr; exact (Finset.mem_filter.mp hr).1))
    calc
      2 ≤ (S.filter fun r => ez ∈ cubePlaqLinks K r).card := hdeg_ez
      _ = (((slab3Set S t).filter fun r => edgeZ3Inc w (toEdge3 r)).image toEdge3).card := by
            rw [hcard_img, hcard_eq]
      _ ≤ (E.filter fun e => edgeZ3Inc w e).card := Finset.card_le_card hsub
  have hbd := z3_min_deg_two_bound E hE_ne hE_deg
  have hfilt_ne : (E.filter fun e => e.2 ≠ 2).card =
      ((slab3Set S t).filter fun q => q.2.1 ≠ 2).card := by
    have heq_img : E.filter (fun e => e.2 ≠ 2) =
        ((slab3Set S t).filter fun q => q.2.1 ≠ 2).image toEdge3 := by
      ext e
      simp only [E, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨q, hq, rfl⟩, hne⟩
        refine ⟨q, ⟨hq, ?_⟩, rfl⟩
        intro h2; apply hne; simp [toEdge3, h2]
      · rintro ⟨q, ⟨hq, hne⟩, rfl⟩
        refine ⟨⟨q, hq, rfl⟩, ?_⟩
        have hlt : q.2.1 < q.2.2 := (mem_plaqPairs4_iff _).mp (Finset.mem_filter.mp (hS (Finset.mem_filter.mp hq).1)).2.1
        have hν3 : q.2.2 = 3 := (Finset.mem_filter.mp hq).2.1
        rcases q with ⟨_, μ, ν⟩
        dsimp only [toEdge3] at hlt hν3 hne ⊢
        subst hν3
        fin_cases μ <;> simp at hlt hne ⊢
    rw [heq_img]
    exact Finset.card_image_of_injOn (hinj.mono (by intro r hr; exact (Finset.mem_filter.mp hr).1))
  have hfilt_eq : (E.filter fun e => e.2 = 2).card =
      ((slab3Set S t).filter fun q => q.2.1 = 2).card := by
    have heq_img : E.filter (fun e => e.2 = 2) =
        ((slab3Set S t).filter fun q => q.2.1 = 2).image toEdge3 := by
      ext e
      simp only [E, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨q, hq, rfl⟩, he2⟩
        refine ⟨q, ⟨hq, ?_⟩, rfl⟩
        have hlt : q.2.1 < q.2.2 := (mem_plaqPairs4_iff _).mp (Finset.mem_filter.mp (hS (Finset.mem_filter.mp hq).1)).2.1
        have hν3 : q.2.2 = 3 := (Finset.mem_filter.mp hq).2.1
        rcases q with ⟨_, μ, ν⟩
        dsimp only [toEdge3] at hlt hν3 he2 ⊢
        subst hν3
        fin_cases μ <;> simp at hlt he2 ⊢
      · rintro ⟨q, ⟨hq, h2⟩, rfl⟩
        exact ⟨⟨q, hq, rfl⟩, by simp [toEdge3, h2]⟩
    rw [heq_img]
    exact Finset.card_image_of_injOn (hinj.mono (by intro r hr; exact (Finset.mem_filter.mp hr).1))
  rwa [hfilt_ne, hfilt_eq] at hbd

private lemma slab2_bound {K k : ℕ} (hk1 : 1 ≤ k) (hkK : k + 1 ≤ K)
    {S : Finset (CubePlaq K)} (hS : S ⊆ cubePlaqSet K)
    (hconn : ReachIn (plaqAdj K) (S ∪ {q0Cube K (by omega), qkCube K k hkK})
      (q0Cube K (by omega)) (qkCube K k hkK))
    (hdeg : ∀ ez : LinkZ4,
      ez ∉ cubePlaqLinks K (q0Cube K (by omega)) →
      ez ∉ cubePlaqLinks K (qkCube K k hkK) →
      (∃ q ∈ S, ez ∈ cubePlaqLinks K q) →
      2 ≤ (S.filter fun q => ez ∈ cubePlaqLinks K q).card)
    {s : ℕ} (hsk : s < k) :
    6 ≤ 2 * ((slab2Set S s).filter fun q => q.2 ≠ (2, 3)).card +
        ((slab2Set S s).filter fun q => q.2 = (2, 3)).card := by
  have hK1 : 1 ≤ K := by omega
  let q0 := q0Cube K hK1
  let qk := qkCube K k hkK
  have hq0_not_dir2 : ∀ ez : LinkZ4, ez.2 = 2 → ez ∉ cubePlaqLinks K q0 := by
    intro ez hez hmem
    rw [cubePlaqLinks_q0Cube K hK1] at hmem
    simp only [plaqLinksZ4, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl <;> simp at hez
  have hqk_not_dir2 : ∀ ez : LinkZ4, ez.2 = 2 → ez ∉ cubePlaqLinks K qk := by
    intro ez hez hmem
    rw [cubePlaqLinks_qkCube K k hkK] at hmem
    simp only [plaqLinksZ4, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl <;> simp at hez
  let E := (slab2Set S s).image toEdge2
  have hinj : Set.InjOn toEdge2 (slab2Set S s : Set (CubePlaq K)) := by
    intro q₁ hq₁ q₂ hq₂ heq
    rw [Finset.mem_coe, slab2Set, Finset.mem_filter] at hq₁ hq₂
    have hlt₁ : q₁.2.1 < q₁.2.2 := (mem_plaqPairs4_iff _).mp (Finset.mem_filter.mp (hS hq₁.1)).2.1
    have hlt₂ : q₂.2.1 < q₂.2.2 := (mem_plaqPairs4_iff _).mp (Finset.mem_filter.mp (hS hq₂.1)).2.1
    simp only [toEdge2, Prod.mk.injEq] at heq
    have hsite : cubeToZ4 K q₁.1 = cubeToZ4 K q₂.1 := by
      rcases h1 : cubeToZ4 K q₁.1 with ⟨a0, a1, a2, a3⟩
      rcases h2 : cubeToZ4 K q₂.1 with ⟨b0, b1, b2, b3⟩
      rw [h1] at heq hq₁
      rw [h2] at heq hq₂
      exact Prod.ext heq.1.1 (Prod.ext heq.1.2.1 (Prod.ext (hq₁.2.2.trans hq₂.2.2.symm) heq.1.2.2))
    have hclass : ∀ p : Fin 4 × Fin 4, p.1 < p.2 → (p.1 = 2 ∨ p.2 = 2) →
        p = (0, 2) ∨ p = (1, 2) ∨ p = (2, 3) := by
      rintro ⟨μ, ν⟩ hlt h2
      fin_cases μ <;> fin_cases ν <;> simp at hlt h2 ⊢
    have hp : q₁.2 = q₂.2 := by
      rcases hclass q₁.2 hlt₁ hq₁.2.1 with h1 | h1 | h1 <;>
        rcases hclass q₂.2 hlt₂ hq₂.2.1 with h2 | h2 | h2 <;>
        rw [h1, h2] at heq ⊢ <;> simp at heq ⊢
    exact Prod.ext (cubeToZ4_injective K hsite) hp
  have hE_ne : E.Nonempty := by
    let P : CubePlaq K → Prop := fun q => ∃ e ∈ cubePlaqLinks K q, e.1.2.2.1 ≤ (s : ℤ)
    have hPq0 : P q0 := by
      refine ⟨((0, 0, 0, 0), 0), ?_, by dsimp only; omega⟩
      rw [cubePlaqLinks_q0Cube K hK1]; simp [plaqLinksZ4]
    have hPqk : ¬ P qk := by
      rintro ⟨e, he, hle⟩
      rw [cubePlaqLinks_qkCube K k hkK] at he
      simp only [plaqLinksZ4, stepSiteZ4, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl <;> dsimp only at hle <;> omega
    obtain ⟨a, haU, b, _, hab, hPa, hPb⟩ := exists_boundary_edge_of_reach hconn P hPq0 hPqk
    obtain ⟨e_sh, he_a, he_b⟩ := Finset.not_disjoint_iff.mp hab.2
    have he_sh_gt : (s : ℤ) < e_sh.1.2.2.1 := by
      by_contra hle; exact hPb ⟨e_sh, he_b, not_lt.mp hle⟩
    obtain ⟨e_lo, he_lo_a, he_lo_le⟩ := hPa
    have ha_mem : a ∈ cubePlaqSet K := by
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at haU
      rcases haU with h | rfl | rfl
      · exact hS h
      · exact q0Cube_mem K hK1
      · exact qkCube_mem K k hkK
    have halt : a.2.1 < a.2.2 := (mem_plaqPairs4_iff _).mp (Finset.mem_filter.mp ha_mem).2.1
    have hhas2 : a.2.1 = 2 ∨ a.2.2 = 2 := by
      by_contra hno
      push Not at hno
      have h1 := (mem_plaqLinksZ4_z2_bounds halt he_a).1 hno
      have h2 := (mem_plaqLinksZ4_z2_bounds halt he_lo_a).1 hno
      omega
    have hz2 : (cubeToZ4 K a.1).2.2.1 = (s : ℤ) := by
      have h1 := (mem_plaqLinksZ4_z2_bounds halt he_a).2 hhas2
      have h2 := (mem_plaqLinksZ4_z2_bounds halt he_lo_a).2 hhas2
      omega
    have haS : a ∈ S := by
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at haU
      rcases haU with h | rfl | rfl
      · exact h
      · exfalso; simp [q0Cube, unitPlaq0, mkCubePlaq] at hhas2
      · exfalso; simp [qkCube, mkCubePlaq] at hhas2
    exact ⟨toEdge2 a, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨haS, hhas2, hz2⟩)⟩
  have hE_deg : ∀ w : SiteZ3, (∃ e ∈ E, edgeZ3Inc w e) →
      2 ≤ (E.filter fun e => edgeZ3Inc w e).card := by
    intro w ⟨e, heE, hinc⟩
    obtain ⟨q, hq_sl, rfl⟩ := Finset.mem_image.mp heE
    let ez : LinkZ4 := ((w.1, w.2.1, (s : ℤ), w.2.2), 2)
    have hq_iff : ∀ r ∈ S, ez ∈ cubePlaqLinks K r ↔
        r ∈ slab2Set S s ∧ edgeZ3Inc w (toEdge2 r) := by
      intro r hrS
      have hr_lt : r.2.1 < r.2.2 := (mem_plaqPairs4_iff _).mp (Finset.mem_filter.mp (hS hrS)).2.1
      unfold cubePlaqLinks
      rw [link_dir2_mem_plaqLinksZ4_iff hr_lt]
      rcases hz : cubeToZ4 K r.1 with ⟨x0, x1, x2, x3⟩
      rcases w with ⟨w0, w1, w3⟩
      rcases r with ⟨_, μ, ν⟩
      dsimp only at hr_lt hz ⊢
      simp only [slab2Set, toEdge2, edgeZ3Inc, Finset.mem_filter, hrS, true_and, hz]
      fin_cases μ <;> fin_cases ν
      all_goals first
        | (exfalso; revert hr_lt; decide)
        | (simp [stepSiteZ4, stepZ3]; done)
        | (simp [stepSiteZ4, stepZ3];
           constructor
           · rintro (⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩)
             · exact ⟨h2.symm, Or.inl ⟨h0, h1, h3⟩⟩
             · exact ⟨h2.symm, Or.inr ⟨h0, h1, h3⟩⟩
           · rintro ⟨h2, ⟨h0, h1, h3⟩ | ⟨h0, h1, h3⟩⟩
             · exact Or.inl ⟨h0, h1, h2.symm, h3⟩
             · exact Or.inr ⟨h0, h1, h2.symm, h3⟩)
    have hq_S : q ∈ S := (Finset.mem_filter.mp hq_sl).1
    have hdeg_ez := hdeg ez (hq0_not_dir2 ez rfl) (hqk_not_dir2 ez rfl)
      ⟨q, hq_S, (hq_iff q hq_S).mpr ⟨hq_sl, hinc⟩⟩
    have hsub : ((slab2Set S s).filter fun r => edgeZ3Inc w (toEdge2 r)).image toEdge2 ⊆
        E.filter fun e => edgeZ3Inc w e := by
      intro x hx
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
      rw [Finset.mem_filter] at hr
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hr.1, hr.2⟩
    have hcard_eq : ((slab2Set S s).filter fun r => edgeZ3Inc w (toEdge2 r)).card =
        (S.filter fun r => ez ∈ cubePlaqLinks K r).card := by
      congr 1; ext r
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hr_sl, hr_inc⟩
        have hrS := (Finset.mem_filter.mp hr_sl).1
        exact ⟨hrS, (hq_iff r hrS).mpr ⟨hr_sl, hr_inc⟩⟩
      · rintro ⟨hrS, hrez⟩
        exact (hq_iff r hrS).mp hrez
    have hcard_img : (((slab2Set S s).filter fun r => edgeZ3Inc w (toEdge2 r)).image toEdge2).card =
        ((slab2Set S s).filter fun r => edgeZ3Inc w (toEdge2 r)).card :=
      Finset.card_image_of_injOn (hinj.mono (by intro r hr; exact (Finset.mem_filter.mp hr).1))
    calc
      2 ≤ (S.filter fun r => ez ∈ cubePlaqLinks K r).card := hdeg_ez
      _ = (((slab2Set S s).filter fun r => edgeZ3Inc w (toEdge2 r)).image toEdge2).card := by
            rw [hcard_img, hcard_eq]
      _ ≤ (E.filter fun e => edgeZ3Inc w e).card := Finset.card_le_card hsub
  have hbd := z3_min_deg_two_bound E hE_ne hE_deg
  have hfilt_ne : (E.filter fun e => e.2 ≠ 2).card =
      ((slab2Set S s).filter fun q => q.2 ≠ (2, 3)).card := by
    have heq_img : E.filter (fun e => e.2 ≠ 2) =
        ((slab2Set S s).filter fun q => q.2 ≠ (2, 3)).image toEdge2 := by
      ext e
      simp only [E, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨q, hq, rfl⟩, hne⟩
        refine ⟨q, ⟨hq, ?_⟩, rfl⟩
        intro h23; apply hne; simp [toEdge2, h23]
      · rintro ⟨q, ⟨hq, hne⟩, rfl⟩
        refine ⟨⟨q, hq, rfl⟩, ?_⟩
        have hlt : q.2.1 < q.2.2 := (mem_plaqPairs4_iff _).mp (Finset.mem_filter.mp (hS (Finset.mem_filter.mp hq).1)).2.1
        have h2 := (Finset.mem_filter.mp hq).2.1
        rcases q with ⟨_, μ, ν⟩
        dsimp only [toEdge2] at hlt h2 hne ⊢
        fin_cases μ <;> fin_cases ν <;> simp at hlt h2 hne ⊢
    rw [heq_img]
    exact Finset.card_image_of_injOn (hinj.mono (by intro r hr; exact (Finset.mem_filter.mp hr).1))
  have hfilt_eq : (E.filter fun e => e.2 = 2).card =
      ((slab2Set S s).filter fun q => q.2 = (2, 3)).card := by
    have heq_img : E.filter (fun e => e.2 = 2) =
        ((slab2Set S s).filter fun q => q.2 = (2, 3)).image toEdge2 := by
      ext e
      simp only [E, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨q, hq, rfl⟩, he2⟩
        refine ⟨q, ⟨hq, ?_⟩, rfl⟩
        have hlt : q.2.1 < q.2.2 := (mem_plaqPairs4_iff _).mp (Finset.mem_filter.mp (hS (Finset.mem_filter.mp hq).1)).2.1
        have h2 := (Finset.mem_filter.mp hq).2.1
        rcases q with ⟨_, μ, ν⟩
        dsimp only [toEdge2] at hlt h2 he2 ⊢
        fin_cases μ <;> fin_cases ν <;> simp at hlt h2 he2 ⊢
      · rintro ⟨q, ⟨hq, h23⟩, rfl⟩
        exact ⟨⟨q, hq, rfl⟩, by simp [toEdge2, h23]⟩
    rw [heq_img]
    exact Finset.card_image_of_injOn (hinj.mono (by intro r hr; exact (Finset.mem_filter.mp hr).1))
  rwa [hfilt_ne, hfilt_eq] at hbd

theorem diag_slab_plaq_card_lower {K k : ℕ} (hk1 : 1 ≤ k) (hkK : k + 1 ≤ K)
    {S : Finset (CubePlaq K)} (hS : S ⊆ cubePlaqSet K)
    (hconn : ReachIn (plaqAdj K) (S ∪ {q0Cube K (by omega), qkCube K k hkK})
      (q0Cube K (by omega)) (qkCube K k hkK))
    (hdeg : ∀ ez : LinkZ4,
      ez ∉ cubePlaqLinks K (q0Cube K (by omega)) →
      ez ∉ cubePlaqLinks K (qkCube K k hkK) →
      (∃ q ∈ S, ez ∈ cubePlaqLinks K q) →
      2 ≤ (S.filter fun q => ez ∈ cubePlaqLinks K q).card) :
    6 * k ≤ S.card := by
  let w3 (t : ℕ) (q : CubePlaq K) : ℕ :=
    if q.2.2 = 3 ∧ (cubeToZ4 K q.1).2.2.2 = (t : ℤ) then (if q.2.1 ≠ 2 then 2 else 1) else 0
  let w2 (s : ℕ) (q : CubePlaq K) : ℕ :=
    if (q.2.1 = 2 ∨ q.2.2 = 2) ∧ (cubeToZ4 K q.1).2.2.1 = (s : ℤ) then
      (if q.2 ≠ (2, 3) then 2 else 1)
    else 0
  have hw3_eq : ∀ t : ℕ, ∑ q ∈ S, w3 t q =
      2 * ((slab3Set S t).filter fun q => q.2.1 ≠ 2).card +
        ((slab3Set S t).filter fun q => q.2.1 = 2).card := by
    intro t
    rw [Finset.card_eq_sum_ones, Finset.card_eq_sum_ones, Finset.mul_sum,
      slab3Set, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    dsimp only [w3]
    by_cases h1 : q.2.2 = 3 ∧ (cubeToZ4 K q.1).2.2.2 = (t : ℤ) <;>
      by_cases h2 : q.2.1 = 2 <;> simp [h1, h2]
  have hw2_eq : ∀ s : ℕ, ∑ q ∈ S, w2 s q =
      2 * ((slab2Set S s).filter fun q => q.2 ≠ (2, 3)).card +
        ((slab2Set S s).filter fun q => q.2 = (2, 3)).card := by
    intro s
    rw [Finset.card_eq_sum_ones, Finset.card_eq_sum_ones, Finset.mul_sum,
      slab2Set, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    dsimp only [w2]
    by_cases h1 : (q.2.1 = 2 ∨ q.2.2 = 2) ∧ (cubeToZ4 K q.1).2.2.1 = (s : ℤ) <;>
      by_cases h2 : q.2 = (2, 3) <;> simp [h1, h2]
  have hsum_single : ∀ (z : ℤ) (c : ℕ),
      (∑ i ∈ Finset.range k, if z = (i : ℤ) then c else 0) ≤ c := by
    intro z c
    by_cases hz : ∃ i ∈ Finset.range k, z = (i : ℤ)
    · obtain ⟨i₀, hi₀, rfl⟩ := hz
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro b _ hb; simp [show (i₀ : ℤ) ≠ (b : ℤ) by omega]
      · intro h; exact absurd hi₀ h
    · push Not at hz
      have h0 : ∑ i ∈ Finset.range k, (if z = (i : ℤ) then c else 0) = 0 :=
        Finset.sum_eq_zero fun i hi => by simp [hz i hi]
      omega
  have hper_q : ∀ q ∈ S, (∑ t ∈ Finset.range k, w3 t q) + (∑ s ∈ Finset.range k, w2 s q) ≤ 2 := by
    intro q hqS
    have hlt : q.2.1 < q.2.2 := (mem_plaqPairs4_iff _).mp (Finset.mem_filter.mp (hS hqS)).2.1
    rcases q with ⟨c, μ, ν⟩
    have h3_le : ∀ (c3 : ℕ),
        (∀ t, w3 t (c, μ, ν) ≤ if (cubeToZ4 K c).2.2.2 = (t : ℤ) then c3 else 0) →
        (∑ t ∈ Finset.range k, w3 t (c, μ, ν)) ≤ c3 := fun c3 hc3 =>
      (Finset.sum_le_sum fun t _ => hc3 t).trans (hsum_single _ c3)
    have h2_le : ∀ (c2 : ℕ),
        (∀ s, w2 s (c, μ, ν) ≤ if (cubeToZ4 K c).2.2.1 = (s : ℤ) then c2 else 0) →
        (∑ s ∈ Finset.range k, w2 s (c, μ, ν)) ≤ c2 := fun c2 hc2 =>
      (Finset.sum_le_sum fun s _ => hc2 s).trans (hsum_single _ c2)
    have hp_cases : (μ, ν) = (0, 1) ∨ (μ, ν) = (0, 2) ∨ (μ, ν) = (0, 3) ∨
        (μ, ν) = (1, 2) ∨ (μ, ν) = (1, 3) ∨ (μ, ν) = (2, 3) := by
      dsimp only at hlt
      fin_cases μ <;> fin_cases ν <;> simp at hlt ⊢
    rcases hp_cases with h | h | h | h | h | h <;> rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    · have a := h3_le 0 fun t => by simp [w3]
      have b := h2_le 0 fun s => by simp [w2]
      omega
    · have a := h3_le 0 fun t => by simp [w3]
      have b := h2_le 2 fun s => by by_cases hs : (cubeToZ4 K c).2.2.1 = (s : ℤ) <;> simp [w2, hs]
      omega
    · have a := h3_le 2 fun t => by by_cases ht : (cubeToZ4 K c).2.2.2 = (t : ℤ) <;> simp [w3, ht]
      have b := h2_le 0 fun s => by simp [w2]
      omega
    · have a := h3_le 0 fun t => by simp [w3]
      have b := h2_le 2 fun s => by by_cases hs : (cubeToZ4 K c).2.2.1 = (s : ℤ) <;> simp [w2, hs]
      omega
    · have a := h3_le 2 fun t => by by_cases ht : (cubeToZ4 K c).2.2.2 = (t : ℤ) <;> simp [w3, ht]
      have b := h2_le 0 fun s => by simp [w2]
      omega
    · have a := h3_le 1 fun t => by by_cases ht : (cubeToZ4 K c).2.2.2 = (t : ℤ) <;> simp [w3, ht]
      have b := h2_le 1 fun s => by by_cases hs : (cubeToZ4 K c).2.2.1 = (s : ℤ) <;> simp [w2, hs]
      omega
  have h12k : 12 * k ≤ 2 * S.card := by
    have hL3 : 6 * k ≤ ∑ t ∈ Finset.range k, ∑ q ∈ S, w3 t q := by
      calc 6 * k = ∑ _t ∈ Finset.range k, 6 := by simp [mul_comm]
        _ ≤ ∑ t ∈ Finset.range k, ∑ q ∈ S, w3 t q :=
              Finset.sum_le_sum fun t ht =>
                (slab3_bound hk1 hkK hS hconn hdeg (Finset.mem_range.mp ht)).trans_eq (hw3_eq t).symm
    have hL2 : 6 * k ≤ ∑ s ∈ Finset.range k, ∑ q ∈ S, w2 s q := by
      calc 6 * k = ∑ _s ∈ Finset.range k, 6 := by simp [mul_comm]
        _ ≤ ∑ s ∈ Finset.range k, ∑ q ∈ S, w2 s q :=
              Finset.sum_le_sum fun s hs =>
                (slab2_bound hk1 hkK hS hconn hdeg (Finset.mem_range.mp hs)).trans_eq (hw2_eq s).symm
    have htot : (∑ t ∈ Finset.range k, ∑ q ∈ S, w3 t q) +
        (∑ s ∈ Finset.range k, ∑ q ∈ S, w2 s q) ≤ 2 * S.card := by
      rw [Finset.sum_comm, Finset.sum_comm (s := Finset.range k), ← Finset.sum_add_distrib]
      calc ∑ q ∈ S, ((∑ t ∈ Finset.range k, w3 t q) + ∑ s ∈ Finset.range k, w2 s q)
          ≤ ∑ _q ∈ S, 2 := Finset.sum_le_sum hper_q
        _ = 2 * S.card := by simp [mul_comm]
    omega
  omega

private def IsWalk {α : Type*} (adj : α → α → Prop) : α → List α → α → Prop
  | a, [], b => a = b
  | a, x :: xs, b => adj a x ∧ IsWalk adj x xs b

private lemma isWalk_append {α : Type*} {adj : α → α → Prop} {a b c : α} {w₁ w₂ : List α}
    (h1 : IsWalk adj a w₁ b) (h2 : IsWalk adj b w₂ c) :
    IsWalk adj a (w₁ ++ w₂) c := by
  induction w₁ generalizing a with
  | nil => cases h1; exact h2
  | cons x xs ih => exact ⟨h1.1, ih h1.2⟩

private lemma reachIn_symm {α : Type*} {adj : α → α → Prop} (hsym : ∀ {a b}, adj a b → adj b a)
    {U : Finset α} {x y : α} (h : ReachIn adj U x y) : ReachIn adj U y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hbc ih =>
    exact Relation.ReflTransGen.head ⟨hbc.2.1, hbc.1, hsym hbc.2.2⟩ ih

private lemma reachIn_mono {α : Type*} {adj : α → α → Prop} {U V : Finset α} (hUV : U ⊆ V)
    {x y : α} (h : ReachIn adj U x y) : ReachIn adj V x y := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hbc ih => exact ih.tail ⟨hUV hbc.1, hUV hbc.2.1, hbc.2.2⟩

private lemma exists_spanning_walk {α : Type*} [DecidableEq α] {adj : α → α → Prop}
    (hsym : ∀ {a b}, adj a b → adj b a) (C : Finset α) (r : α) (hr : r ∈ C) (hC : IsConn adj C) :
    ∃ w : List α, w.length = 2 * (C.card - 1) ∧ IsWalk adj r w r ∧ (r :: w).toFinset = C := by
  induction hn : C.card using Nat.strong_induction_on generalizing C r with
  | ind n ih =>
    by_cases h1 : n ≤ 1
    · have hCeq : C = {r} := by
        ext x
        simp only [Finset.mem_singleton]
        exact ⟨fun hx => Finset.card_le_one.mp (hn.trans_le h1) x hx r hr, fun hx => hx ▸ hr⟩
      refine ⟨[], by rw [← hn, hCeq]; simp, rfl, by rw [hCeq]; simp⟩
    · have hgt : 1 < C.card := by omega
      have herase_ne : (C.erase r).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hr]; omega

      obtain ⟨y₀, hy₀⟩ := herase_ne
      have hreach := hC r hr y₀ (Finset.mem_of_mem_erase hy₀)
      have hxy : ∃ x ∈ C.erase r, adj r x := by
        obtain ⟨a, haC, b, hbC, hab, ha_eq, hb_ne⟩ :=
          exists_boundary_edge_of_reach hreach (fun u => u = r) rfl (Finset.ne_of_mem_erase hy₀)
        subst ha_eq
        exact ⟨b, Finset.mem_erase.mpr ⟨hb_ne, hbC⟩, hab⟩
      obtain ⟨x, hx_er, hrx⟩ := hxy

      let B : Finset α := (C.erase r).filter fun v => ReachIn adj (C.erase r) x v
      have hxB : x ∈ B := Finset.mem_filter.mpr ⟨hx_er, Relation.ReflTransGen.refl⟩
      have hB_sub : B ⊆ C.erase r := Finset.filter_subset _ _
      have hr_not_B : r ∉ B := fun h => (Finset.mem_erase.mp (hB_sub h)).1 rfl
      have hB_conn : IsConn adj B := by
        intro u hu v hv
        have hu' := Finset.mem_filter.mp hu
        have hv' := Finset.mem_filter.mp hv
        have huv : ReachIn adj (C.erase r) u v :=
          (reachIn_symm hsym hu'.2).trans hv'.2
        have hlift : ∀ {a b : α}, a ∈ B → ReachIn adj (C.erase r) a b → ReachIn adj B a b := by
          intro a b ha hpath
          induction hpath with
          | refl => exact Relation.ReflTransGen.refl
          | @tail p q h_ap h_pq ihp =>
            have hpB : p ∈ B := Finset.mem_filter.mpr ⟨h_pq.1, (Finset.mem_filter.mp ha).2.trans h_ap⟩
            have hqB : q ∈ B := Finset.mem_filter.mpr
              ⟨h_pq.2.1, (Finset.mem_filter.mp hpB).2.trans (Relation.ReflTransGen.single h_pq)⟩
            exact ihp.tail ⟨hpB, hqB, h_pq.2.2⟩
        exact hlift hu huv

      let A : Finset α := C \ B
      have hrA : r ∈ A := Finset.mem_sdiff.mpr ⟨hr, hr_not_B⟩
      have hA_conn : IsConn adj A := by

        have hto_r : ∀ v ∈ A, ReachIn adj A v r := by
          intro v hvA
          have hvC : v ∈ C := (Finset.mem_sdiff.mp hvA).1
          have hpath : ReachIn adj C v r := hC v hvC r hr
          have hsub_path : ∀ {a b : α}, a ∈ A → ReachIn adj C a b →
              ReachIn adj A a b ∨ ReachIn adj A a r := by
            intro a b ha h_ab
            induction h_ab with
            | refl => exact Or.inl Relation.ReflTransGen.refl
            | @tail p q h_ap h_pq ihp =>
              rcases ihp with hpA | hpR
              · by_cases hpr : p = r
                · subst hpr; exact Or.inr hpA
                · have hp_memA : p ∈ A := by
                    cases hpA with
                    | refl => exact ha
                    | tail _ hstep => exact hstep.2.1
                  have hp_notB : p ∉ B := (Finset.mem_sdiff.mp hp_memA).2
                  by_cases hqr : q = r
                  · subst hqr
                    exact Or.inr (hpA.tail ⟨hp_memA, hrA, h_pq.2.2⟩)
                  · have hq_notB : q ∉ B := by
                      intro hqB
                      have hp_er : p ∈ C.erase r := Finset.mem_erase.mpr ⟨hpr, h_pq.1⟩
                      have hq_er : q ∈ C.erase r := Finset.mem_erase.mpr ⟨hqr, h_pq.2.1⟩
                      have hxp : ReachIn adj (C.erase r) x p :=
                        (Finset.mem_filter.mp hqB).2.tail ⟨hq_er, hp_er, hsym h_pq.2.2⟩
                      exact hp_notB (Finset.mem_filter.mpr ⟨hp_er, hxp⟩)
                    have hq_memA : q ∈ A := Finset.mem_sdiff.mpr ⟨h_pq.2.1, hq_notB⟩
                    exact Or.inl (hpA.tail ⟨hp_memA, hq_memA, h_pq.2.2⟩)
              · exact Or.inr hpR
          rcases hsub_path hvA hpath with h | h
          · exact h
          · exact h
        intro u hu v hv
        exact (hto_r u hu).trans (reachIn_symm hsym (hto_r v hv))
      have hB_pos : 1 ≤ B.card := Finset.card_pos.mpr ⟨x, hxB⟩
      have hA_pos : 1 ≤ A.card := Finset.card_pos.mpr ⟨r, hrA⟩
      have hB_sub_C : B ⊆ C := hB_sub.trans (Finset.erase_subset r C)
      have hsum_card : A.card + B.card = C.card := by
        rw [Finset.card_sdiff_add_card_eq_card hB_sub_C]
      have hB_lt : B.card < n := by omega
      have hA_lt : A.card < n := by omega
      obtain ⟨wB, hwB_len, hwB_walk, hwB_set⟩ := ih B.card hB_lt B x hxB hB_conn rfl
      obtain ⟨wA, hwA_len, hwA_walk, hwA_set⟩ := ih A.card hA_lt A r hrA hA_conn rfl
      let w : List α := x :: (wB ++ (r :: wA))
      refine ⟨w, ?_, ?_, ?_⟩
      · simp only [w, List.length_cons, List.length_append]
        omega
      · exact ⟨hrx, isWalk_append hwB_walk ⟨hsym hrx, hwA_walk⟩⟩
      · have hAB_union : A ∪ B = C := Finset.sdiff_union_of_subset hB_sub_C
        rw [← hAB_union, ← hwA_set, ← hwB_set]
        ext v
        simp only [w, List.mem_toFinset, List.mem_cons, List.mem_append, Finset.mem_union]
        tauto

theorem connected_subsets_card_le {α : Type*} [Fintype α] [DecidableEq α]
    (adj : α → α → Prop) (hsym : ∀ {a b}, adj a b → adj b a) (D : ℕ) (_hD : 1 ≤ D)
    (hdeg : ∀ x : α, (Finset.univ.filter fun y => adj x y).card ≤ D)
    (r : α) (m : ℕ) (_hm : 1 ≤ m) :
    ((Finset.univ : Finset (Finset α)).filter fun C =>
      r ∈ C ∧ C.card = m ∧ IsConn adj C).card ≤ D ^ (2 * (m - 1)) := by

  have hex_step : ∀ x : α, ∃ f : Fin D → α, ∀ y : α, adj x y → ∃ d : Fin D, f d = y := by
    intro x
    let N := Finset.univ.filter fun y => adj x y
    let e := N.equivFin
    refine ⟨fun d => if h : d.val < N.card then (e.symm ⟨d.val, h⟩).1 else x, ?_⟩
    intro y hxy
    have hyN : y ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hxy⟩
    let k := e ⟨y, hyN⟩
    have hkD : k.val < D := lt_of_lt_of_le k.isLt (hdeg x)
    refine ⟨⟨k.val, hkD⟩, ?_⟩
    simp only [k.isLt, ↓reduceDIte, Fin.eta]
    exact congrArg Subtype.val (e.symm_apply_apply ⟨y, hyN⟩)
  choose step hstep using hex_step

  let walkList : ∀ (L : ℕ), α → (Fin L → Fin D) → List α :=
    fun L => Nat.rec (fun _ _ => []) (fun n rec cur c =>
      let nxt := step cur (c 0)
      nxt :: rec nxt (fun i => c i.succ)) L
  let decode : (Fin (2 * (m - 1)) → Fin D) → Finset α :=
    fun c => (r :: walkList (2 * (m - 1)) r c).toFinset
  have hcode : ∀ (L : ℕ) (cur : α) (w : List α) (endv : α),
      w.length = L → IsWalk adj cur w endv →
      ∃ c : Fin L → Fin D, walkList L cur c = w := by
    intro L
    induction L with
    | zero =>
      intro cur w _ hlen _
      cases w with
      | nil => exact ⟨Fin.elim0, rfl⟩
      | cons _ _ => simp at hlen
    | succ n ih =>
      intro cur w endv hlen hwalk
      cases w with
      | nil => simp at hlen
      | cons x xs =>
        obtain ⟨d0, hd0⟩ := hstep cur x hwalk.1
        obtain ⟨cRest, hcRest⟩ := ih x xs endv (by simpa using hlen) hwalk.2
        refine ⟨Fin.cons (α := fun _ => Fin D) d0 cRest, ?_⟩
        change step cur (Fin.cons (α := fun _ => Fin D) d0 cRest 0) ::
            walkList n (step cur (Fin.cons (α := fun _ => Fin D) d0 cRest 0))
              (fun i => Fin.cons (α := fun _ => Fin D) d0 cRest i.succ) =
          x :: xs
        simp only [Fin.cons_zero, Fin.cons_succ, hd0, hcRest]
  have hsub : ((Finset.univ : Finset (Finset α)).filter fun C =>
        r ∈ C ∧ C.card = m ∧ IsConn adj C) ⊆
      (Finset.univ : Finset (Fin (2 * (m - 1)) → Fin D)).image decode := by
    intro C hC
    rw [Finset.mem_filter] at hC
    obtain ⟨w, hw_len, hw_walk, hw_set⟩ := exists_spanning_walk hsym C r hC.2.1 hC.2.2.2
    rw [hC.2.2.1] at hw_len
    obtain ⟨c, hc⟩ := hcode (2 * (m - 1)) r w r hw_len hw_walk
    exact Finset.mem_image.mpr ⟨c, Finset.mem_univ c, by simp only [decode, hc, hw_set]⟩
  calc
    ((Finset.univ : Finset (Finset α)).filter fun C =>
        r ∈ C ∧ C.card = m ∧ IsConn adj C).card
        ≤ ((Finset.univ : Finset (Fin (2 * (m - 1)) → Fin D)).image decode).card :=
          Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin (2 * (m - 1)) → Fin D)).card := Finset.card_image_le
    _ = D ^ (2 * (m - 1)) := by simp

def stepBackSiteZ4 (z : SiteZ4) (μ : Fin 4) : SiteZ4 :=
  match μ with
  | ⟨0, _⟩ => (z.1 - 1, z.2.1, z.2.2.1, z.2.2.2)
  | ⟨1, _⟩ => (z.1, z.2.1 - 1, z.2.2.1, z.2.2.2)
  | ⟨2, _⟩ => (z.1, z.2.1, z.2.2.1 - 1, z.2.2.2)
  | ⟨3, _⟩ => (z.1, z.2.1, z.2.2.1, z.2.2.2 - 1)

private lemma eq_stepBackSiteZ4_of_step {z w : SiteZ4} {μ : Fin 4}
    (h : stepSiteZ4 z μ = w) : z = stepBackSiteZ4 w μ := by
  rcases z with ⟨z0, z1, z2, z3⟩
  rcases w with ⟨w0, w1, w2, w3⟩
  fin_cases μ <;> simp only [stepSiteZ4, stepBackSiteZ4, Prod.mk.injEq] at h ⊢ <;> omega

theorem plaqs_containing_link_card_le_six (K : ℕ) (ez : LinkZ4) :
    ((cubePlaqSet K).filter fun r => ez ∈ cubePlaqLinks K r).card ≤ 6 := by
  let cand : Finset (SiteZ4 × (Fin 4 × Fin 4)) :=
    (Finset.univ.erase ez.2).biUnion fun ν =>
      let pair := if ez.2 < ν then (ez.2, ν) else (ν, ez.2)
      {(ez.1, pair), (stepBackSiteZ4 ez.1 ν, pair)}
  have hcand_card : cand.card ≤ 6 := by
    calc
      cand.card ≤ ∑ ν ∈ (Finset.univ : Finset (Fin 4)).erase ez.2,
            ({(ez.1, if ez.2 < ν then (ez.2, ν) else (ν, ez.2)),
              (stepBackSiteZ4 ez.1 ν, if ez.2 < ν then (ez.2, ν) else (ν, ez.2))} :
              Finset (SiteZ4 × (Fin 4 × Fin 4))).card := Finset.card_biUnion_le
      _ ≤ ∑ _ν ∈ (Finset.univ : Finset (Fin 4)).erase ez.2, 2 :=
            Finset.sum_le_sum fun _ _ => Finset.card_le_two
      _ = 2 * ((Finset.univ : Finset (Fin 4)).erase ez.2).card := by simp [mul_comm]
      _ = 6 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; decide
  let toZ4 : CubePlaq K → SiteZ4 × (Fin 4 × Fin 4) := fun r => (cubeToZ4 K r.1, r.2)
  have hinj : Function.Injective toZ4 := by
    intro r₁ r₂ h
    rcases Prod.mk.inj h with ⟨h1, h2⟩
    exact Prod.ext (cubeToZ4_injective K h1) h2
  have hsub : ((cubePlaqSet K).filter fun r => ez ∈ cubePlaqLinks K r).image toZ4 ⊆ cand := by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_filter] at hr
    have hlt : r.2.1 < r.2.2 := (mem_plaqPairs4_iff _).mp (Finset.mem_filter.mp hr.1).2.1
    have hmem := hr.2
    unfold cubePlaqLinks plaqLinksZ4 at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases ez with ⟨z, α⟩
    rcases r with ⟨c, μ, ν⟩
    dsimp only [toZ4, cand] at hlt hmem ⊢
    rcases hmem with h1 | h2 | h3 | h4
    · rcases Prod.mk.inj h1 with ⟨hz, hα⟩
      subst hα
      refine Finset.mem_biUnion.mpr ⟨ν, Finset.mem_erase.mpr ⟨(ne_of_lt hlt).symm, Finset.mem_univ _⟩, ?_⟩
      simp [hlt, hz]
    · rcases Prod.mk.inj h2 with ⟨hz, hα⟩
      have hnot : ¬ (ν < μ) := lt_asymm hlt
      refine Finset.mem_biUnion.mpr ⟨μ, Finset.mem_erase.mpr ⟨by rw [hα]; exact ne_of_lt hlt, Finset.mem_univ _⟩, ?_⟩
      simp [hα, hnot, eq_stepBackSiteZ4_of_step hz.symm]
    · rcases Prod.mk.inj h3 with ⟨hz, hα⟩
      subst hα
      refine Finset.mem_biUnion.mpr ⟨ν, Finset.mem_erase.mpr ⟨(ne_of_lt hlt).symm, Finset.mem_univ _⟩, ?_⟩
      simp [hlt, eq_stepBackSiteZ4_of_step hz.symm]
    · rcases Prod.mk.inj h4 with ⟨hz, hα⟩
      have hnot : ¬ (ν < μ) := lt_asymm hlt
      refine Finset.mem_biUnion.mpr ⟨μ, Finset.mem_erase.mpr ⟨by rw [hα]; exact ne_of_lt hlt, Finset.mem_univ _⟩, ?_⟩
      simp [hα, hnot, hz]
  calc
    ((cubePlaqSet K).filter fun r => ez ∈ cubePlaqLinks K r).card
        = (((cubePlaqSet K).filter fun r => ez ∈ cubePlaqLinks K r).image toZ4).card :=
          (Finset.card_image_of_injective _ hinj).symm
    _ ≤ cand.card := Finset.card_le_card hsub
    _ ≤ 6 := hcand_card

theorem plaqs_touching_card_le_24 (K : ℕ) {q : CubePlaq K} (hq : q ∈ cubePlaqSet K) :
    ((cubePlaqSet K).filter fun r => ¬ Disjoint (cubePlaqLinks K q) (cubePlaqLinks K r)).card ≤ 24 := by
  have hsub : ((cubePlaqSet K).filter fun r =>
        ¬ Disjoint (cubePlaqLinks K q) (cubePlaqLinks K r)) ⊆
      (cubePlaqLinks K q).biUnion fun ez =>
        (cubePlaqSet K).filter fun r => ez ∈ cubePlaqLinks K r := by
    intro r hr
    rw [Finset.mem_filter] at hr
    obtain ⟨ez, hez_q, hez_r⟩ := Finset.not_disjoint_iff.mp hr.2
    exact Finset.mem_biUnion.mpr ⟨ez, hez_q, Finset.mem_filter.mpr ⟨hr.1, hez_r⟩⟩
  calc
    ((cubePlaqSet K).filter fun r => ¬ Disjoint (cubePlaqLinks K q) (cubePlaqLinks K r)).card
        ≤ ((cubePlaqLinks K q).biUnion fun ez =>
            (cubePlaqSet K).filter fun r => ez ∈ cubePlaqLinks K r).card :=
          Finset.card_le_card hsub
    _ ≤ ∑ ez ∈ cubePlaqLinks K q, ((cubePlaqSet K).filter fun r => ez ∈ cubePlaqLinks K r).card :=
          Finset.card_biUnion_le
    _ ≤ ∑ _ez ∈ cubePlaqLinks K q, 6 :=
          Finset.sum_le_sum fun ez _ => plaqs_containing_link_card_le_six K ez
    _ = 24 := by rw [Finset.sum_const, cubePlaqLinks_card hq]; decide

theorem cube_connected_clusters_card_le (K : ℕ) {q₀ : CubePlaq K} (hq₀ : q₀ ∈ cubePlaqSet K)
    {m : ℕ} (hm : 1 ≤ m) :
    ((cubePlaqSet K).powerset.filter fun C =>
      q₀ ∈ C ∧ C.card = m ∧ IsConn (plaqAdj K) C).card ≤ 24 ^ (2 * (m - 1)) := by
  let Q := { q : CubePlaq K // q ∈ cubePlaqSet K }
  let adjQ : Q → Q → Prop := fun a b => plaqAdj K a.1 b.1
  have hsymQ : ∀ {a b : Q}, adjQ a b → adjQ b a := fun h => plaqAdj_symm h
  have hdegQ : ∀ x : Q, (Finset.univ.filter fun y : Q => adjQ x y).card ≤ 24 := by
    intro x
    let emb : Q → CubePlaq K := Subtype.val
    have hsub : (Finset.univ.filter fun y : Q => adjQ x y).image emb ⊆
        (cubePlaqSet K).filter fun r => ¬ Disjoint (cubePlaqLinks K x.1) (cubePlaqLinks K r) := by
      intro r hr
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hr
      rw [Finset.mem_filter] at hy
      exact Finset.mem_filter.mpr ⟨y.2, hy.2.2⟩
    calc
      (Finset.univ.filter fun y : Q => adjQ x y).card
          = ((Finset.univ.filter fun y : Q => adjQ x y).image emb).card :=
            (Finset.card_image_of_injective _ Subtype.val_injective).symm
      _ ≤ ((cubePlaqSet K).filter fun r =>
            ¬ Disjoint (cubePlaqLinks K x.1) (cubePlaqLinks K r)).card :=
            Finset.card_le_card hsub
      _ ≤ 24 := plaqs_touching_card_le_24 K x.2
  have hbdQ := connected_subsets_card_le adjQ hsymQ 24 (by omega) hdegQ ⟨q₀, hq₀⟩ m hm
  let lift : Finset Q → Finset (CubePlaq K) := fun S => S.image Subtype.val
  have hsub_lift : ((cubePlaqSet K).powerset.filter fun C =>
        q₀ ∈ C ∧ C.card = m ∧ IsConn (plaqAdj K) C) ⊆
      ((Finset.univ : Finset (Finset Q)).filter fun S =>
        ⟨q₀, hq₀⟩ ∈ S ∧ S.card = m ∧ IsConn adjQ S).image lift := by
    intro C hC
    rw [Finset.mem_filter, Finset.mem_powerset] at hC
    let S : Finset Q := Finset.univ.filter fun x : Q => x.1 ∈ C
    have hliftS : lift S = C := by
      ext q
      simp only [lift, S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact hx
      · intro hqC; exact ⟨⟨q, hC.1 hqC⟩, hqC, rfl⟩
    refine Finset.mem_image.mpr ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩, hliftS⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC.2.1⟩
    · have hcard : (lift S).card = S.card :=
        Finset.card_image_of_injective _ Subtype.val_injective
      rw [← hcard, hliftS, hC.2.2.1]
    · intro a ha b hb
      have hpath := hC.2.2.2 a.1 (Finset.mem_filter.mp ha).2 b.1 (Finset.mem_filter.mp hb).2
      have hpull : ∀ {x y : CubePlaq K}, (hx : x ∈ cubePlaqSet K) → (hy : y ∈ cubePlaqSet K) →
          ReachIn (plaqAdj K) C x y → ReachIn adjQ S ⟨x, hx⟩ ⟨y, hy⟩ := by
        intro x y hx hy hr
        induction hr with
        | refl => exact Relation.ReflTransGen.refl
        | @tail p q hxp hpq ih =>
          have hpQ : p ∈ cubePlaqSet K := hC.1 hpq.1
          exact (ih hpQ).tail
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpq.1⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpq.2.1⟩, hpq.2.2⟩
      exact hpull a.2 b.2 hpath
  calc
    ((cubePlaqSet K).powerset.filter fun C =>
        q₀ ∈ C ∧ C.card = m ∧ IsConn (plaqAdj K) C).card
        ≤ (((Finset.univ : Finset (Finset Q)).filter fun S =>
            ⟨q₀, hq₀⟩ ∈ S ∧ S.card = m ∧ IsConn adjQ S).image lift).card :=
          Finset.card_le_card hsub_lift
    _ ≤ ((Finset.univ : Finset (Finset Q)).filter fun S =>
          ⟨q₀, hq₀⟩ ∈ S ∧ S.card = m ∧ IsConn adjQ S).card := Finset.card_image_le
    _ ≤ 24 ^ (2 * (m - 1)) := by simpa only [Q, adjQ] using hbdQ

end YMMassGap.PlaquetteDecay
end
