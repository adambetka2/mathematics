import dp_undecidability.presentation_graph

namespace DPUndecidability

open Finset
open scoped Classical
noncomputable section

/-!
# Flat Covers of Presentation Graphs, Gauge Equivalence, and Branch 1 / Branch 2 Estimates

Proves:
1. `coverOfAction P ρ hρ` and `coverOfAction_isFlat`: every permutation action `ρ` of `P` yields
   a flat cover of `presGraph P`.
2. `exists_gauge_eq_coverOfAction`: every flat cover `σ` of `presGraph P` is gauge-equivalent to
   `coverOfAction P ρ hρ` for an explicit action `ρ` of `P`.
3. `flat_rank4_of_involution`: whenever `(ρ none) ^ 2 = 1` and `f = q - moved (ρ none)`,
   `|(dpCount σ : ℝ) - ((basePoly (presGraph P) (isZTriv P)).eval q + f * q^(n-4))| ≤ 2^|E| * (f + 1) * q^(n-5)`.
4. `branch2_of_rho_z_one`: whenever `ρ none = 1` and `σ` is not gauge-equivalent to the canonical
   cover, `chromCount (presGraph P) q < dpCount σ` for all `q > branch2Threshold P`.
-/

/-! ## Section 1: Strip retraction, prefix products, and `coverOfAction` -/

/-- Strip retraction mapping every non-tip vertex to its bouquet projection (`tip ↦ base`). -/
def presRetract {P : MarkedPres} : PresV P → BouquetV P.numLong
  | .bouq b => b
  | .ring r _ j => P.walkVert r j
  | .tip _ => .base

lemma presRetract_down (P : MarkedPres) (r : Fin P.numRels) (l : Fin 3) (j : Fin (P.walkLen r)) :
    presRetract (presDown P r l j) = P.walkVert r j := by
  fin_cases l <;> rfl

/-- Any adjacent pair of non-tip vertices either shares the same bouquet projection or projects
to a bouquet-adjacent pair. -/
lemma presAdj_retract {P : MarkedPres} {u v : PresV P} (h : (presGraph P).adj u v)
    (hu : ∀ r, u ≠ .tip r) (hv : ∀ r, v ≠ .tip r) :
    presRetract u = presRetract v ∨ bouquetAdj (presRetract u) (presRetract v) := by
  have hdir : ∀ x y : PresV P, presDir P x y → (∀ r, x ≠ .tip r) → (∀ r, y ≠ .tip r) →
      presRetract x = presRetract y ∨ bouquetAdj (presRetract x) (presRetract y) := by
    intro x y hd hx hy
    cases x with
    | tip r => exact False.elim (hx r rfl)
    | bouq a =>
      cases y with
      | tip r => exact False.elim (hy r rfl)
      | ring _ _ _ => simp [presDir] at hd
      | bouq b => exact Or.inr (Or.inl hd)
    | ring r l j =>
      cases y with
      | tip r' => exact False.elim (hy r' rfl)
      | bouq b =>
        rcases hd with heq | heq
        · left; have := congrArg presRetract heq; rw [presRetract_down] at this; exact this.symm
        · right
          have := congrArg presRetract heq; rw [presRetract_down] at this
          dsimp only [presRetract] at this ⊢
          rw [this]
          exact P.walkVert_adj r j
      | ring r' l' j' =>
        rcases hd with ⟨rfl, rfl, hm⟩ | heq | heq
        · right
          have hL0 : 0 < P.walkLen r := by have := P.walkLen_ge7 r; omega
          have hj' : j' = nextIdx hL0 j := Fin.ext hm
          rw [hj']
          exact P.walkVert_adj r j
        · left; have := congrArg presRetract heq; rw [presRetract_down] at this; exact this.symm
        · right
          have := congrArg presRetract heq; rw [presRetract_down] at this
          dsimp only [presRetract] at this ⊢
          rw [this]
          exact P.walkVert_adj r j
  rcases h with hd | hd
  · exact hdir u v hd hu hv
  · rcases hdir v u hd hv hu with heq | hadj
    · exact Or.inl heq.symm
    · exact Or.inr (bouquetAdj_symm hadj)

/-- Bouquet transport along step `j → j + 1` of relator `r`'s walk. -/
def stepTrans (P : MarkedPres) {q : ℕ} (ρ : GenSym P.numLong → Equiv.Perm (Lab q))
    (r : Fin P.numRels) (j : Fin (P.walkLen r)) : Equiv.Perm (Lab q) :=
  bouquetTrans ρ (P.walkVert r j) (P.walkVert r (nextIdx (by have := P.walkLen_ge7 r; omega) j))

/-- Prefix product of `stepTrans` along relator `r` up to index `m`. -/
def prefixTrans (P : MarkedPres) {q : ℕ} (ρ : GenSym P.numLong → Equiv.Perm (Lab q))
    (r : Fin P.numRels) : ℕ → Equiv.Perm (Lab q)
  | 0 => 1
  | m + 1 =>
    if h : m < P.walkLen r then stepTrans P ρ r ⟨m, h⟩ * prefixTrans P ρ r m
    else prefixTrans P ρ r m

lemma prefixTrans_walkLen (P : MarkedPres) {q : ℕ} (ρ : GenSym P.numLong → Equiv.Perm (Lab q))
    (r : Fin P.numRels) :
    prefixTrans P ρ r (P.walkLen r) = evalWord ρ (P.rels r) := by
  rw [← walkProd_wordWalk]
  let W := wordWalk (P.rels r)
  have hL : P.walkLen r = W.length := rfl
  have hLpos : 0 < W.length := by have := P.walkLen_ge7 r; omega
  have hW0 : W[0]'hLpos = .base := wordWalk_head_base (P.rels r) (P.rel_nonempty r)
  -- Relate `walkProd ρ (W.drop m) .base * prefixTrans P ρ r m = walkProd ρ W .base` by induction on `m`!
  have hinv : ∀ m ≤ W.length, walkProd ρ (W.drop m) .base * prefixTrans P ρ r m = walkProd ρ W .base := by
    intro m hm
    induction m with
    | zero => simp [prefixTrans]
    | succ m ih =>
      have hm_lt : m < P.walkLen r := by omega
      have hdrop : W.drop m = W[m]'hm_lt :: W.drop (m + 1) := List.drop_eq_getElem_cons hm_lt
      have hpre : prefixTrans P ρ r (m + 1) = stepTrans P ρ r ⟨m, hm_lt⟩ * prefixTrans P ρ r m := by
        simp [prefixTrans, hm_lt]
      rw [hpre, ← mul_assoc, ← ih (by omega), hdrop]
      congr 1
      by_cases hm1 : m + 1 < W.length
      · have hdrop1 : W.drop (m + 1) = W[m + 1]'hm1 :: W.drop (m + 2) := List.drop_eq_getElem_cons hm1
        rw [hdrop1]
        simp only [walkProd]
        congr 1
        unfold stepTrans MarkedPres.walkVert nextIdx
        have hmod : (m + 1) % P.walkLen r = m + 1 := Nat.mod_eq_of_lt hm1
        simp [W, hmod]
      · have hmeq : m + 1 = W.length := by omega
        have hdrop1 : W.drop (m + 1) = [] := List.drop_eq_nil_of_le (by omega)
        rw [hdrop1]
        simp only [walkProd, one_mul]
        unfold stepTrans MarkedPres.walkVert nextIdx
        have hmod : (m + 1) % P.walkLen r = 0 := by rw [hL, hmeq, Nat.mod_self]
        simp only [W, hmod, hW0]
  have h := hinv W.length le_rfl
  rw [List.drop_length] at h
  simpa [walkProd, hL] using h

lemma stepTrans_mul_prefixTrans (P : MarkedPres) {q : ℕ}
    {ρ : GenSym P.numLong → Equiv.Perm (Lab q)} (hρ : IsAction P ρ)
    (r : Fin P.numRels) (j : Fin (P.walkLen r)) :
    stepTrans P ρ r j * prefixTrans P ρ r j.val =
      prefixTrans P ρ r (nextIdx (by have := P.walkLen_ge7 r; omega) j).val := by
  have hj := j.isLt
  by_cases htop : j.val + 1 < P.walkLen r
  · have hnext : (nextIdx (by have := P.walkLen_ge7 r; omega) j).val = j.val + 1 :=
      Nat.mod_eq_of_lt htop
    rw [hnext]
    simp [prefixTrans, hj]
  · have heq : j.val + 1 = P.walkLen r := by omega
    have hnext : (nextIdx (by have := P.walkLen_ge7 r; omega) j).val = 0 := by
      dsimp only [nextIdx]; rw [heq, Nat.mod_self]
    rw [hnext]
    have h1 : stepTrans P ρ r j * prefixTrans P ρ r j.val = prefixTrans P ρ r (j.val + 1) := by
      simp [prefixTrans, hj]
    rw [h1, heq, prefixTrans_walkLen, hρ r]
    rfl

/-- Oriented transport function for `coverOfAction P ρ`. -/
def coverOfActionMap (P : MarkedPres) {q : ℕ} (ρ : GenSym P.numLong → Equiv.Perm (Lab q)) :
    PresV P → PresV P → Equiv.Perm (Lab q)
  | .tip r, .ring _ _ j => prefixTrans P ρ r j.val
  | .ring r _ j, .tip _ => (prefixTrans P ρ r j.val).symm
  | u, v => bouquetTrans ρ (presRetract u) (presRetract v)

/-- The flat full DP-cover on `presGraph P` induced by a permutation action `ρ` of `P`. -/
def coverOfAction (P : MarkedPres) {q : ℕ} (ρ : GenSym P.numLong → Equiv.Perm (Lab q)) :
    Cover (presGraph P) q where
  trans {u v} _ := coverOfActionMap P ρ u v
  rev {u v} h := by
    cases u with
    | bouq a =>
      cases v with
      | bouq b => exact bouquetTrans_symm ρ a b
      | ring r l j => exact bouquetTrans_symm ρ a (P.walkVert r j)
      | tip r => rcases h with hd | hd <;> simp [presDir] at hd
    | ring r l j =>
      cases v with
      | bouq b => exact bouquetTrans_symm ρ (P.walkVert r j) b
      | ring r' l' j' => exact bouquetTrans_symm ρ (P.walkVert r j) (P.walkVert r' j')
      | tip r' =>
        have hr : r = r' := by
          rcases h with hd | hd <;> simp [presDir] at hd
          exact hd.1.symm
        subst hr
        simp [coverOfActionMap]
    | tip r =>
      cases v with
      | bouq _ => rcases h with hd | hd <;> simp [presDir] at hd
      | tip _ => rcases h with hd | hd <;> simp [presDir] at hd
      | ring r' l' j' =>
        have hr : r = r' := by
          rcases h with hd | hd <;> simp [presDir] at hd
          exact hd.1
        subst hr
        simp [coverOfActionMap]

lemma bouquetTrans_self {k q : ℕ} (ρ : GenSym k → Equiv.Perm (Lab q)) (b : BouquetV k) :
    bouquetTrans ρ b b = 1 := by
  cases b with
  | base => rfl
  | zNode i => fin_cases i <;> rfl
  | longNode g j => fin_cases j <;> rfl

/-- Every permutation action `ρ` satisfying `IsAction P ρ` yields a FLAT cover `coverOfAction P ρ`. -/
theorem coverOfAction_isFlat (P : MarkedPres) {q : ℕ}
    {ρ : GenSym P.numLong → Equiv.Perm (Lab q)} (hρ : IsAction P ρ) :
    IsFlat (presGraph P) (coverOfAction P ρ) := by
  -- Helper: any cone fan triangle `tip r → ring r 2 j1 → ring r 2 j2 → tip r` has holonomy `1`:
  have hcone : ∀ (r : Fin P.numRels) (j1 j2 : Fin (P.walkLen r))
      (h2 : (presGraph P).adj (.ring r ⟨2, by omega⟩ j1) (.ring r ⟨2, by omega⟩ j2)),
      (prefixTrans P ρ r j2.val).symm *
        (bouquetTrans ρ (P.walkVert r j1) (P.walkVert r j2) * prefixTrans P ρ r j1.val) = 1 := by
    intro r j1 j2 h2
    obtain ⟨_, hstep⟩ := presAdj_same_depth_ring rfl h2
    have hL := P.walkLen_ge7 r
    have hL0 : 0 < P.walkLen r := by omega
    rcases hstep with hm | hm
    · have hj2 : j2 = nextIdx hL0 j1 := Fin.ext hm
      rw [hj2]
      have hst := stepTrans_mul_prefixTrans P hρ r j1
      unfold stepTrans at hst
      rw [hst, ← Equiv.Perm.inv_def, inv_mul_cancel]
    · have hj1 : j1 = nextIdx hL0 j2 := Fin.ext hm
      rw [hj1]
      have hst := stepTrans_mul_prefixTrans P hρ r j2
      unfold stepTrans at hst
      rw [← hst, bouquetTrans_symm]
      simp only [← Equiv.Perm.inv_def, inv_mul_cancel_left, inv_mul_cancel]
  -- Helper: rotation of triangle product preserves `= 1`:
  have hrot1 : ∀ {a b c : Equiv.Perm (Lab q)}, c * (b * a) = 1 → a * (c * b) = 1 := by
    intro a b c h
    have h1 : a * (c * (b * a)) * a.symm = a * 1 * a.symm := by rw [h]
    simpa only [← Equiv.Perm.inv_def, mul_assoc, mul_inv_cancel, mul_one] using h1
  -- Helper: tip neighbor is `ring r 2 j`:
  have hnb_tip : ∀ (r : Fin P.numRels) (v : PresV P),
      (presGraph P).adj (.tip r) v → ∃ j : Fin (P.walkLen r), v = .ring r ⟨2, by omega⟩ j := by
    intro r v hv
    rcases hv with hd | hd
    · cases v with
      | bouq _ => simp [presDir] at hd
      | tip _ => simp [presDir] at hd
      | ring r' l' j' =>
        obtain ⟨rfl, hl2⟩ := hd
        exact ⟨j', by congr 1; exact Fin.ext hl2⟩
    · cases v <;> simp [presDir] at hd
  intro u v w h1 h2 h3
  -- Case split on whether any of `u, v, w` is a tip:
  by_cases hu : ∃ r, u = .tip r
  · obtain ⟨r, rfl⟩ := hu
    obtain ⟨j1, rfl⟩ := hnb_tip r v h1
    obtain ⟨j2, rfl⟩ := hnb_tip r w ((presGraph P).symm h3)
    exact hcone r j1 j2 h2
  · by_cases hv : ∃ r, v = .tip r
    · obtain ⟨r, rfl⟩ := hv
      obtain ⟨j1, rfl⟩ := hnb_tip r w h2
      obtain ⟨j2, rfl⟩ := hnb_tip r u ((presGraph P).symm h1)
      exact hrot1 (hrot1 (hcone r j1 j2 h3))
    · by_cases hw : ∃ r, w = .tip r
      · obtain ⟨r, rfl⟩ := hw
        obtain ⟨j1, rfl⟩ := hnb_tip r u h3
        obtain ⟨j2, rfl⟩ := hnb_tip r v ((presGraph P).symm h2)
        exact hrot1 (hcone r j1 j2 h1)
      · -- None of `u, v, w` is a tip!
        push Not at hu hv hw
        have hmap : ∀ x y : PresV P, (∀ r, x ≠ .tip r) → (∀ r, y ≠ .tip r) →
            coverOfActionMap P ρ x y = bouquetTrans ρ (presRetract x) (presRetract y) := by
          intro x y hx hy
          cases x with
          | tip r => exact False.elim (hx r rfl)
          | bouq _ => cases y with | tip r => exact False.elim (hy r rfl) | _ => rfl
          | ring _ _ _ => cases y with | tip r => exact False.elim (hy r rfl) | _ => rfl
        change coverOfActionMap P ρ w u * (coverOfActionMap P ρ v w * coverOfActionMap P ρ u v) = 1
        rw [hmap w u hw hu, hmap v w hv hw, hmap u v hu hv]
        rcases presAdj_retract h1 hu hv with hab | hab
        · rw [hab, bouquetTrans_self, mul_one, bouquetTrans_symm, ← Equiv.Perm.inv_def, inv_mul_cancel]
        · rcases presAdj_retract h2 hv hw with hbc | hbc
          · rw [hbc, bouquetTrans_self, one_mul, bouquetTrans_symm, ← Equiv.Perm.inv_def, inv_mul_cancel]
          · rcases presAdj_retract h3 hw hu with hca | hca
            · rw [hca, bouquetTrans_self, one_mul, bouquetTrans_symm, ← Equiv.Perm.inv_def, inv_mul_cancel]
            · exact False.elim (bouquet_triangle_free _ _ _ hab hbc hca)

/-! ## Section 2: Converse — every flat cover is gauge-equivalent to `coverOfAction` -/

/-- Bouquet spanning-tree gauge from `.bouq .base` to every bouquet vertex. -/
def bouqGauge (P : MarkedPres) {q : ℕ} (σ : Cover (presGraph P) q) :
    BouquetV P.numLong → Equiv.Perm (Lab q)
  | .base => 1
  | .zNode i =>
      if i.val = 0 then
        σ.trans (Or.inl rfl : (presGraph P).adj (.bouq .base) (.bouq (.zNode ⟨0, by decide⟩)))
      else if i.val = 1 then
        σ.trans (Or.inl rfl : (presGraph P).adj (.bouq (.zNode ⟨0, by decide⟩)) (.bouq (.zNode ⟨1, by decide⟩))) *
        σ.trans (Or.inl rfl : (presGraph P).adj (.bouq .base) (.bouq (.zNode ⟨0, by decide⟩)))
      else
        σ.trans (Or.inl rfl : (presGraph P).adj (.bouq (.zNode ⟨1, by decide⟩)) (.bouq (.zNode ⟨2, by decide⟩))) *
        (σ.trans (Or.inl rfl : (presGraph P).adj (.bouq (.zNode ⟨0, by decide⟩)) (.bouq (.zNode ⟨1, by decide⟩))) *
         σ.trans (Or.inl rfl : (presGraph P).adj (.bouq .base) (.bouq (.zNode ⟨0, by decide⟩))))
  | .longNode g j =>
      if j.val = 0 then
        σ.trans (Or.inl rfl : (presGraph P).adj (.bouq .base) (.bouq (.longNode g ⟨0, by decide⟩)))
      else if j.val = 1 then
        σ.trans (Or.inl ⟨rfl, rfl⟩ : (presGraph P).adj (.bouq (.longNode g ⟨0, by decide⟩)) (.bouq (.longNode g ⟨1, by decide⟩))) *
        σ.trans (Or.inl rfl : (presGraph P).adj (.bouq .base) (.bouq (.longNode g ⟨0, by decide⟩)))
      else if j.val = 2 then
        σ.trans (Or.inl ⟨rfl, rfl⟩ : (presGraph P).adj (.bouq (.longNode g ⟨1, by decide⟩)) (.bouq (.longNode g ⟨2, by decide⟩))) *
        (σ.trans (Or.inl ⟨rfl, rfl⟩ : (presGraph P).adj (.bouq (.longNode g ⟨0, by decide⟩)) (.bouq (.longNode g ⟨1, by decide⟩))) *
         σ.trans (Or.inl rfl : (presGraph P).adj (.bouq .base) (.bouq (.longNode g ⟨0, by decide⟩))))
      else if j.val = 3 then
        σ.trans (Or.inl ⟨rfl, rfl⟩ : (presGraph P).adj (.bouq (.longNode g ⟨2, by decide⟩)) (.bouq (.longNode g ⟨3, by decide⟩))) *
        (σ.trans (Or.inl ⟨rfl, rfl⟩ : (presGraph P).adj (.bouq (.longNode g ⟨1, by decide⟩)) (.bouq (.longNode g ⟨2, by decide⟩))) *
         (σ.trans (Or.inl ⟨rfl, rfl⟩ : (presGraph P).adj (.bouq (.longNode g ⟨0, by decide⟩)) (.bouq (.longNode g ⟨1, by decide⟩))) *
          σ.trans (Or.inl rfl : (presGraph P).adj (.bouq .base) (.bouq (.longNode g ⟨0, by decide⟩)))))
      else if j.val = 4 then
        σ.trans (Or.inl ⟨rfl, rfl⟩ : (presGraph P).adj (.bouq (.longNode g ⟨3, by decide⟩)) (.bouq (.longNode g ⟨4, by decide⟩))) *
        (σ.trans (Or.inl ⟨rfl, rfl⟩ : (presGraph P).adj (.bouq (.longNode g ⟨2, by decide⟩)) (.bouq (.longNode g ⟨3, by decide⟩))) *
         (σ.trans (Or.inl ⟨rfl, rfl⟩ : (presGraph P).adj (.bouq (.longNode g ⟨1, by decide⟩)) (.bouq (.longNode g ⟨2, by decide⟩))) *
          (σ.trans (Or.inl ⟨rfl, rfl⟩ : (presGraph P).adj (.bouq (.longNode g ⟨0, by decide⟩)) (.bouq (.longNode g ⟨1, by decide⟩))) *
           σ.trans (Or.inl rfl : (presGraph P).adj (.bouq .base) (.bouq (.longNode g ⟨0, by decide⟩))))))
      else
        σ.trans (Or.inl ⟨rfl, rfl⟩ : (presGraph P).adj (.bouq (.longNode g ⟨4, by decide⟩)) (.bouq (.longNode g ⟨5, by decide⟩))) *
        (σ.trans (Or.inl ⟨rfl, rfl⟩ : (presGraph P).adj (.bouq (.longNode g ⟨3, by decide⟩)) (.bouq (.longNode g ⟨4, by decide⟩))) *
         (σ.trans (Or.inl ⟨rfl, rfl⟩ : (presGraph P).adj (.bouq (.longNode g ⟨2, by decide⟩)) (.bouq (.longNode g ⟨3, by decide⟩))) *
          (σ.trans (Or.inl ⟨rfl, rfl⟩ : (presGraph P).adj (.bouq (.longNode g ⟨1, by decide⟩)) (.bouq (.longNode g ⟨2, by decide⟩))) *
           (σ.trans (Or.inl ⟨rfl, rfl⟩ : (presGraph P).adj (.bouq (.longNode g ⟨0, by decide⟩)) (.bouq (.longNode g ⟨1, by decide⟩))) *
            σ.trans (Or.inl rfl : (presGraph P).adj (.bouq .base) (.bouq (.longNode g ⟨0, by decide⟩)))))))

/-- Ring spanning-tree gauge extending `bouqGauge` vertically up layers 0, 1, 2. -/
def ringGauge (P : MarkedPres) {q : ℕ} (σ : Cover (presGraph P) q)
    (r : Fin P.numRels) (l : Fin 3) (j : Fin (P.walkLen r)) : Equiv.Perm (Lab q) :=
  if l.val = 0 then
    σ.trans (Or.inr (Or.inl rfl) : (presGraph P).adj (.bouq (P.walkVert r j)) (.ring r ⟨0, by decide⟩ j)) *
    bouqGauge P σ (P.walkVert r j)
  else if l.val = 1 then
    σ.trans (Or.inr (Or.inr (Or.inl rfl)) : (presGraph P).adj (.ring r ⟨0, by decide⟩ j) (.ring r ⟨1, by decide⟩ j)) *
    (σ.trans (Or.inr (Or.inl rfl) : (presGraph P).adj (.bouq (P.walkVert r j)) (.ring r ⟨0, by decide⟩ j)) *
     bouqGauge P σ (P.walkVert r j))
  else
    σ.trans (Or.inr (Or.inr (Or.inl rfl)) : (presGraph P).adj (.ring r ⟨1, by decide⟩ j) (.ring r ⟨2, by decide⟩ j)) *
    (σ.trans (Or.inr (Or.inr (Or.inl rfl)) : (presGraph P).adj (.ring r ⟨0, by decide⟩ j) (.ring r ⟨1, by decide⟩ j)) *
     (σ.trans (Or.inr (Or.inl rfl) : (presGraph P).adj (.bouq (P.walkVert r j)) (.ring r ⟨0, by decide⟩ j)) *
      bouqGauge P σ (P.walkVert r j)))

/-- Spanning-tree gauge from `.bouq .base` to every vertex of `presGraph P` (non-recursive). -/
def flatGauge (P : MarkedPres) {q : ℕ} (σ : Cover (presGraph P) q) : PresV P → Equiv.Perm (Lab q)
  | .bouq b => bouqGauge P σ b
  | .ring r l j => ringGauge P σ r l j
  | .tip r =>
      let j0 : Fin (P.walkLen r) := ⟨0, by have := P.walkLen_ge7 r; omega⟩
      σ.trans (Or.inr ⟨rfl, rfl⟩ : (presGraph P).adj (.ring r ⟨2, by decide⟩ j0) (.tip r)) *
      ringGauge P σ r ⟨2, by decide⟩ j0

/-- The bouquet generator monodromy extracted from a cover `σ` via `flatGauge`. -/
def actionOfCover (P : MarkedPres) {q : ℕ} (σ : Cover (presGraph P) q) :
    GenSym P.numLong → Equiv.Perm (Lab q)
  | none =>
      σ.trans (Or.inl rfl : (presGraph P).adj (.bouq (.zNode ⟨2, by decide⟩)) (.bouq .base)) *
      flatGauge P σ (.bouq (.zNode ⟨2, by decide⟩))
  | some g =>
      σ.trans (Or.inl rfl : (presGraph P).adj (.bouq (.longNode g ⟨5, by decide⟩)) (.bouq .base)) *
      flatGauge P σ (.bouq (.longNode g ⟨5, by decide⟩))

/-- **Theorem (`exists_gauge_eq_coverOfAction`):** Every flat cover `σ` of `presGraph P` satisfies
`IsAction P (actionOfCover P σ)` and `gaugeTransform σ (flatGauge P σ) = coverOfAction P (actionOfCover P σ)`! -/
theorem gauge_eq_coverOfAction (P : MarkedPres) {q : ℕ} (σ : Cover (presGraph P) q)
    (hflat : IsFlat (presGraph P) σ) :
    IsAction P (actionOfCover P σ) ∧
    ∀ {u v : PresV P} (h : (presGraph P).adj u v),
      (gaugeTransform σ (flatGauge P σ)).trans h = (coverOfAction P (actionOfCover P σ)).trans h := by
  let g := flatGauge P σ
  let ρ := actionOfCover P σ
  let τ := gaugeTransform σ g
  have hτ_flat : IsFlat (presGraph P) τ := isFlat_gaugeTransform (presGraph P) hflat g
  -- Step 1: Every bouquet directed edge matches `bouquetTrans ρ`!
  have hbouq_dir : ∀ (a b : BouquetV P.numLong) (h : bouquetDir a b),
      τ.trans (Or.inl h : (presGraph P).adj (.bouq a) (.bouq b)) = bouquetTrans ρ a b := by
    intro a b h
    cases a with
    | base =>
      cases b with
      | base => simp [bouquetDir] at h
      | zNode i =>
        fin_cases i
        · simp [τ, gaugeTransform, g, flatGauge, bouqGauge, bouquetTrans, ← Equiv.Perm.inv_def]
        · simp [bouquetDir] at h
        · simp [bouquetDir] at h
      | longNode i j =>
        fin_cases j
        · simp [τ, gaugeTransform, g, flatGauge, bouqGauge, bouquetTrans, ← Equiv.Perm.inv_def]
        all_goals simp [bouquetDir] at h
    | zNode ia =>
      cases b with
      | base =>
        fin_cases ia
        · simp [bouquetDir] at h
        · simp [bouquetDir] at h
        · simp [τ, gaugeTransform, g, flatGauge, bouqGauge, ρ, actionOfCover, bouquetTrans, ← Equiv.Perm.inv_def]
      | zNode ib =>
        fin_cases ia
        · have hib : ib = ⟨1, by decide⟩ := Fin.ext h; subst hib
          simp [τ, gaugeTransform, g, flatGauge, bouqGauge, bouquetTrans, ← Equiv.Perm.inv_def, mul_inv_rev, mul_assoc]
        · have hib : ib = ⟨2, by decide⟩ := Fin.ext h; subst hib
          simp [τ, gaugeTransform, g, flatGauge, bouqGauge, bouquetTrans, ← Equiv.Perm.inv_def, mul_inv_rev, mul_assoc]
        · have := ib.isLt; simp [bouquetDir] at h; omega
      | longNode _ _ => simp [bouquetDir] at h
    | longNode ia ja =>
      cases b with
      | base =>
        have hja : ja = ⟨5, by decide⟩ := Fin.ext h; subst hja
        simp [τ, gaugeTransform, g, flatGauge, bouqGauge, ρ, actionOfCover, bouquetTrans, ← Equiv.Perm.inv_def]
      | zNode _ => simp [bouquetDir] at h
      | longNode ib jb =>
        obtain ⟨rfl, hj⟩ := h
        fin_cases ja
        · have hjb : jb = ⟨1, by decide⟩ := Fin.ext hj; subst hjb
          simp [τ, gaugeTransform, g, flatGauge, bouqGauge, bouquetTrans, ← Equiv.Perm.inv_def, mul_inv_rev, mul_assoc]
        · have hjb : jb = ⟨2, by decide⟩ := Fin.ext hj; subst hjb
          simp [τ, gaugeTransform, g, flatGauge, bouqGauge, bouquetTrans, ← Equiv.Perm.inv_def, mul_inv_rev, mul_assoc]
        · have hjb : jb = ⟨3, by decide⟩ := Fin.ext hj; subst hjb
          simp [τ, gaugeTransform, g, flatGauge, bouqGauge, bouquetTrans, ← Equiv.Perm.inv_def, mul_inv_rev, mul_assoc]
        · have hjb : jb = ⟨4, by decide⟩ := Fin.ext hj; subst hjb
          simp [τ, gaugeTransform, g, flatGauge, bouqGauge, bouquetTrans, ← Equiv.Perm.inv_def, mul_inv_rev, mul_assoc]
        · have hjb : jb = ⟨5, by decide⟩ := Fin.ext hj; subst hjb
          simp [τ, gaugeTransform, g, flatGauge, bouqGauge, bouquetTrans, ← Equiv.Perm.inv_def, mul_inv_rev, mul_assoc]
        · have := jb.isLt; simp at hj; omega
  have hbouq : ∀ (a b : BouquetV P.numLong) (h : (presGraph P).adj (.bouq a) (.bouq b)),
      τ.trans h = bouquetTrans ρ a b := by
    intro a b h
    rcases h with hd | hd
    · exact hbouq_dir a b hd
    · rw [τ.rev (Or.inl hd), hbouq_dir b a hd, bouquetTrans_symm]; rfl
  -- Step 2: Every vertical edge `ring r l j → down P r l j` has `τ.trans = 1`!
  have hver_adj : ∀ (r : Fin P.numRels) (l : Fin 3) (j : Fin (P.walkLen r)),
      (presGraph P).adj (.ring r l j) (presDown P r l j) := by
    intro r l j; fin_cases l
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr (Or.inl rfl))
    · exact Or.inl (Or.inr (Or.inl rfl))
  have hver_one : ∀ (r : Fin P.numRels) (l : Fin 3) (j : Fin (P.walkLen r)),
      τ.trans (hver_adj r l j) = 1 := by
    intro r l j
    have hrev : τ.trans ((presGraph P).symm (hver_adj r l j)) = 1 := by
      fin_cases l
      · simp [τ, gaugeTransform, g, flatGauge, ringGauge, presDown, ← Equiv.Perm.inv_def, mul_inv_rev, mul_assoc]
      · simp [τ, gaugeTransform, g, flatGauge, ringGauge, presDown, ← Equiv.Perm.inv_def, mul_inv_rev, mul_assoc]
      · simp [τ, gaugeTransform, g, flatGauge, ringGauge, presDown, ← Equiv.Perm.inv_def, mul_inv_rev, mul_assoc]
    have h1 := τ.rev (hver_adj r l j)
    rw [hrev] at h1
    simpa [← Equiv.Perm.inv_def] using h1.symm
  -- Step 3: Diagonal and ring edges at layers `0, 1, 2` match `stepTrans P ρ r j` by induction on `l`!
  have hdiag_adj : ∀ (r : Fin P.numRels) (l : Fin 3) (j : Fin (P.walkLen r)),
      (presGraph P).adj (.ring r l j) (presDown P r l (nextIdx (by have := P.walkLen_ge7 r; omega) j)) := by
    intro r l j; fin_cases l
    · exact Or.inl (Or.inr rfl)
    · exact Or.inl (Or.inr (Or.inr rfl))
    · exact Or.inl (Or.inr (Or.inr rfl))
  have hring_adj : ∀ (r : Fin P.numRels) (l : Fin 3) (j : Fin (P.walkLen r)),
      (presGraph P).adj (.ring r l j) (.ring r l (nextIdx (by have := P.walkLen_ge7 r; omega) j)) := by
    intro r l j; exact Or.inl (Or.inl ⟨rfl, rfl, rfl⟩)
  have hlayer_step : ∀ (r : Fin P.numRels) (l : Fin 3),
      (∀ j : Fin (P.walkLen r), τ.trans (presDown_adj_next P r l j) = stepTrans P ρ r j) →
      (∀ j : Fin (P.walkLen r), τ.trans (hdiag_adj r l j) = stepTrans P ρ r j) ∧
      (∀ j : Fin (P.walkLen r), τ.trans (hring_adj r l j) = stepTrans P ρ r j) := by
    intro r l hbase
    have hdiag : ∀ j : Fin (P.walkLen r), τ.trans (hdiag_adj r l j) = stepTrans P ρ r j := by
      intro j
      -- Lower triangle: `ring r l j → down j → down (next j) → ring r l j`
      have htri := hτ_flat (.ring r l j) (presDown P r l j)
        (presDown P r l (nextIdx (by have := P.walkLen_ge7 r; omega) j))
        (hver_adj r l j) (presDown_adj_next P r l j) ((presGraph P).symm (hdiag_adj r l j))
      rw [hver_one r l j, mul_one, hbase j, τ.rev (hdiag_adj r l j)] at htri
      -- `(τ diag)⁻¹ * stepTrans = 1` ⇒ `τ diag = stepTrans`
      have := congrArg (fun x => τ.trans (hdiag_adj r l j) * x) htri
      simpa only [← Equiv.Perm.inv_def, mul_assoc, mul_inv_cancel_left, mul_one] using this.symm
    refine ⟨hdiag, fun j => ?_⟩
    -- Upper triangle: `ring r l j → down (next j) → ring r l (next j) → ring r l j`
    let hjp := nextIdx (by have := P.walkLen_ge7 r; omega) j
    have htri := hτ_flat (.ring r l j) (presDown P r l hjp) (.ring r l hjp)
      (hdiag_adj r l j) ((presGraph P).symm (hver_adj r l hjp)) ((presGraph P).symm (hring_adj r l j))
    rw [hdiag j, τ.rev (hver_adj r l hjp), hver_one r l hjp, τ.rev (hring_adj r l j)] at htri
    simp only [← Equiv.Perm.inv_def, inv_one, one_mul] at htri
    have := congrArg (fun x => τ.trans (hring_adj r l j) * x) htri
    simpa only [← Equiv.Perm.inv_def, mul_assoc, mul_inv_cancel_left, mul_one] using this.symm
  have hlayer0 := hlayer_step (l := ⟨0, by omega⟩)
  have hring0 : ∀ r j, τ.trans (hring_adj r ⟨0, by omega⟩ j) = stepTrans P ρ r j :=
    fun r => (hlayer0 r (fun j => hbouq _ _ _)).2
  have hdiag0 : ∀ r j, τ.trans (hdiag_adj r ⟨0, by omega⟩ j) = stepTrans P ρ r j :=
    fun r => (hlayer0 r (fun j => hbouq _ _ _)).1
  have hring1 : ∀ r j, τ.trans (hring_adj r ⟨1, by omega⟩ j) = stepTrans P ρ r j :=
    fun r => (hlayer_step r ⟨1, by omega⟩ (hring0 r)).2
  have hdiag1 : ∀ r j, τ.trans (hdiag_adj r ⟨1, by omega⟩ j) = stepTrans P ρ r j :=
    fun r => (hlayer_step r ⟨1, by omega⟩ (hring0 r)).1
  have hring2 : ∀ r j, τ.trans (hring_adj r ⟨2, by omega⟩ j) = stepTrans P ρ r j :=
    fun r => (hlayer_step r ⟨2, by omega⟩ (hring1 r)).2
  have hdiag2 : ∀ r j, τ.trans (hdiag_adj r ⟨2, by omega⟩ j) = stepTrans P ρ r j :=
    fun r => (hlayer_step r ⟨2, by omega⟩ (hring1 r)).1
  have hring_all : ∀ r l j, τ.trans (hring_adj r l j) = stepTrans P ρ r j := by
    intro r l j; fin_cases l
    · exact hring0 r j
    · exact hring1 r j
    · exact hring2 r j
  have hdiag_all : ∀ r l j, τ.trans (hdiag_adj r l j) = stepTrans P ρ r j := by
    intro r l j; fin_cases l
    · exact hdiag0 r j
    · exact hdiag1 r j
    · exact hdiag2 r j
  -- Step 4: Cone spokes `tip r → ring r 2 j` equal `prefixTrans P ρ r j.val`, AND `IsAction P ρ`!
  have hspoke_adj : ∀ (r : Fin P.numRels) (j : Fin (P.walkLen r)),
      (presGraph P).adj (.tip r) (.ring r ⟨2, by omega⟩ j) :=
    fun _ _ => Or.inl ⟨rfl, rfl⟩
  have hspoke0 : ∀ r : Fin P.numRels,
      τ.trans (hspoke_adj r ⟨0, by have := P.walkLen_ge7 r; omega⟩) = 1 := by
    intro r
    have hrev : τ.trans ((presGraph P).symm (hspoke_adj r ⟨0, by have := P.walkLen_ge7 r; omega⟩)) = 1 := by
      simp [τ, gaugeTransform, g, flatGauge, ringGauge, ← Equiv.Perm.inv_def, mul_inv_rev, mul_assoc]
    have h1 := τ.rev (hspoke_adj r ⟨0, by have := P.walkLen_ge7 r; omega⟩)
    rw [hrev] at h1
    simpa [← Equiv.Perm.inv_def] using h1.symm
  have hspoke_step : ∀ (r : Fin P.numRels) (j : Fin (P.walkLen r)),
      τ.trans (hspoke_adj r (nextIdx (by have := P.walkLen_ge7 r; omega) j)) =
      stepTrans P ρ r j * τ.trans (hspoke_adj r j) := by
    intro r j
    let jp := nextIdx (by have := P.walkLen_ge7 r; omega) j
    have htri := hτ_flat (.tip r) (.ring r ⟨2, by omega⟩ j) (.ring r ⟨2, by omega⟩ jp)
      (hspoke_adj r j) (hring_adj r ⟨2, by omega⟩ j) ((presGraph P).symm (hspoke_adj r jp))
    rw [hring2 r j, τ.rev (hspoke_adj r jp)] at htri
    have := congrArg (fun x => τ.trans (hspoke_adj r jp) * x) htri
    simpa only [← Equiv.Perm.inv_def, mul_assoc, mul_inv_cancel_left, mul_one] using this.symm
  have hspoke_all : ∀ (r : Fin P.numRels) (m : ℕ) (hm : m < P.walkLen r),
      τ.trans (hspoke_adj r ⟨m, hm⟩) = prefixTrans P ρ r m := by
    intro r m
    induction m with
    | zero => intro hm; exact hspoke0 r
    | succ m ih =>
      intro hm
      have h1 := hspoke_step r ⟨m, by omega⟩
      have hnext : nextIdx (by have := P.walkLen_ge7 r; omega) ⟨m, by omega⟩ = ⟨m + 1, hm⟩ :=
        Fin.ext (Nat.mod_eq_of_lt hm)
      rw [hnext, ih (by omega)] at h1
      simpa [prefixTrans, (by omega : m < P.walkLen r)] using h1
  have haction : IsAction P ρ := by
    intro r
    have hL := P.walkLen_ge7 r
    let jlast : Fin (P.walkLen r) := ⟨P.walkLen r - 1, by omega⟩
    have hnext : nextIdx (by omega) jlast = ⟨0, by omega⟩ := by
      apply Fin.ext; dsimp only [nextIdx, jlast]
      have : P.walkLen r - 1 + 1 = P.walkLen r := by omega
      rw [this, Nat.mod_self]
    have h1 := hspoke_step r jlast
    rw [hnext, hspoke0 r, hspoke_all r (P.walkLen r - 1) (by omega)] at h1
    have h2 : stepTrans P ρ r jlast * prefixTrans P ρ r (P.walkLen r - 1) =
        prefixTrans P ρ r (P.walkLen r) := by
      conv_rhs => rw [show P.walkLen r = (P.walkLen r - 1) + 1 by omega]
      simp [prefixTrans, (by omega : P.walkLen r - 1 < P.walkLen r), jlast]
    rw [h2, prefixTrans_walkLen] at h1
    exact h1.symm
  -- Step 5: Match ALL edges `u ~ v`!
  refine ⟨haction, ?_⟩
  have hdir_match : ∀ (u v : PresV P) (hd : presDir P u v),
      τ.trans (Or.inl hd) = (coverOfAction P ρ).trans (Or.inl hd) := by
    intro u v hd
    cases u with
    | bouq a =>
      cases v with
      | bouq b => exact hbouq a b (Or.inl hd)
      | ring _ _ _ => simp [presDir] at hd
      | tip _ => simp [presDir] at hd
    | tip r =>
      cases v with
      | bouq _ => simp [presDir] at hd
      | tip _ => simp [presDir] at hd
      | ring r' l' j' =>
        obtain ⟨rfl, hl2⟩ := hd
        have hl : l' = ⟨2, by decide⟩ := Fin.ext hl2
        subst hl
        exact hspoke_all r j'.val j'.isLt
    | ring r l j =>
      cases v with
      | tip _ => simp [presDir] at hd
      | bouq b =>
        rcases hd with h1 | h2
        · have hv := hver_one r l j
          have heq : PresV.bouq b = presDown P r l j := h1
          have hgoal : ∀ (w : PresV P) (hw : w = presDown P r l j) (ha : (presGraph P).adj (.ring r l j) w),
              τ.trans ha = (coverOfAction P ρ).trans ha := by
            rintro w rfl ha
            rw [hv]
            change 1 = coverOfActionMap P ρ (.ring r l j) (presDown P r l j)
            fin_cases l <;> simp [presDown, coverOfActionMap, presRetract, bouquetTrans_self]
          exact hgoal _ heq _
        · have hd' := hdiag_all r l j
          have hgoal : ∀ (w : PresV P) (hw : w = presDown P r l (nextIdx (by have := P.walkLen_ge7 r; omega) j))
              (ha : (presGraph P).adj (.ring r l j) w),
              τ.trans ha = (coverOfAction P ρ).trans ha := by
            rintro w rfl ha
            rw [hd']
            change stepTrans P ρ r j = coverOfActionMap P ρ (.ring r l j) (presDown P r l _)
            fin_cases l <;> rfl
          exact hgoal _ h2 _
      | ring r' l' j' =>
        rcases hd with ⟨rfl, rfl, hm⟩ | h1 | h2
        · have hL0 : 0 < P.walkLen r := by have := P.walkLen_ge7 r; omega
          have hgoal : ∀ (w : Fin (P.walkLen r)) (_ : w = nextIdx hL0 j)
              (ha : (presGraph P).adj (.ring r l j) (.ring r l w)),
              τ.trans ha = (coverOfAction P ρ).trans ha := by
            rintro w rfl ha; exact hring_all r l j
          exact hgoal j' (Fin.ext hm) _
        · have hv := hver_one r l j
          have hgoal : ∀ (w : PresV P) (hw : w = presDown P r l j) (ha : (presGraph P).adj (.ring r l j) w),
              τ.trans ha = (coverOfAction P ρ).trans ha := by
            rintro w rfl ha
            rw [hv]
            change 1 = coverOfActionMap P ρ (.ring r l j) (presDown P r l j)
            fin_cases l <;> simp [presDown, coverOfActionMap, presRetract, bouquetTrans_self]
          exact hgoal _ h1 _
        · have hd' := hdiag_all r l j
          have hgoal : ∀ (w : PresV P) (hw : w = presDown P r l (nextIdx (by have := P.walkLen_ge7 r; omega) j))
              (ha : (presGraph P).adj (.ring r l j) w),
              τ.trans ha = (coverOfAction P ρ).trans ha := by
            rintro w rfl ha
            rw [hd']
            change stepTrans P ρ r j = coverOfActionMap P ρ (.ring r l j) (presDown P r l _)
            fin_cases l <;> rfl
          exact hgoal _ h2 _
  intro u v h
  rcases h with hd | hd
  · exact hdir_match u v hd
  · rw [τ.rev (Or.inl hd), (coverOfAction P ρ).rev (Or.inl hd), hdir_match v u hd]

/-- Corollary: every flat cover `σ` has the exact same `dpCount` as `coverOfAction P (actionOfCover P σ)`. -/
theorem dpCount_eq_coverOfAction (P : MarkedPres) {q : ℕ} (σ : Cover (presGraph P) q)
    (hflat : IsFlat (presGraph P) σ) :
    dpCount σ = dpCount (coverOfAction P (actionOfCover P σ)) := by
  have ⟨_, htrans⟩ := gauge_eq_coverOfAction P σ hflat
  rw [← dpCount_gaugeTransform σ (flatGauge P σ)]
  unfold dpCount
  have hiff : ∀ x : PresV P → Lab q,
      Proper (gaugeTransform σ (flatGauge P σ)) x ↔
        Proper (coverOfAction P (actionOfCover P σ)) x := by
    intro x; constructor <;> intro hx u v h
    · rw [← htrans h]; exact hx h
    · rw [htrans h]; exact hx h
  convert Fintype.card_congr (Equiv.subtypeEquivRight hiff)

/-! ## Section 3: Exact component counts, `isZTriv`, and Rank-≤4 Formula (Eq. (3)) -/

/-- Gauge invariance of `compN` on any single component `C ∈ comps A`. -/
lemma compN_gaugeTransform {V : Type*} [Fintype V] [LinearOrder V] (G : FinGraph V) {q : ℕ}
    (σ : Cover G q) (g : V → Equiv.Perm (Lab q)) {A : Finset (V × V)} {C : Finset V} :
    compN G (gaugeTransform σ g) A C = compN G σ A C := by
  unfold compN
  refine Fintype.card_congr
    { toFun := fun x => ⟨fun v => g v.val (x.val v), fun e he h h1 h2 => by
        have hm := x.property e he h h1 h2
        dsimp only [gaugeTransform, Equiv.Perm.mul_apply] at hm
        have := congrArg (g e.2) hm
        simpa using this⟩
      invFun := fun x => ⟨fun v => (g v.val).symm (x.val v), fun e he h h1 h2 => by
        have hm := x.property e he h h1 h2
        dsimp only [gaugeTransform, Equiv.Perm.mul_apply]
        rw [(g e.1).apply_symm_apply, hm]⟩
      left_inv := fun x => Subtype.ext (funext fun v => (g v.val).symm_apply_apply _)
      right_inv := fun x => Subtype.ext (funext fun v => (g v.val).apply_symm_apply _) }

/-- Potential inside relator disk `r` (`tip r ↦ 1`, `ring r l j ↦ prefixTrans P ρ r j.val`),
which trivializes EVERY edge inside `Disk_r \ bouq`. -/
def diskPot (P : MarkedPres) {q : ℕ} (ρ : GenSym P.numLong → Equiv.Perm (Lab q))
    (r : Fin P.numRels) : PresV P → Equiv.Perm (Lab q)
  | .ring r' _ j => if r' = r then prefixTrans P ρ r j.val else 1
  | _ => 1

/-- Every edge between two non-bouquet vertices connects vertices of the SAME relator `r`. -/
lemma presAdj_same_rel_of_no_bouq {P : MarkedPres} {u v : PresV P}
    (h : (presGraph P).adj u v) (hu : ∀ b, u ≠ .bouq b) (hv : ∀ b, v ≠ .bouq b) :
    ∀ r : Fin P.numRels,
      (u = .tip r ∨ ∃ l j, u = .ring r l j) ↔ (v = .tip r ∨ ∃ l j, v = .ring r l j) := by
  have hdir : ∀ x y : PresV P, presDir P x y → (∀ b, x ≠ .bouq b) → (∀ b, y ≠ .bouq b) →
      ∀ r, (x = .tip r ∨ ∃ l j, x = .ring r l j) ↔ (y = .tip r ∨ ∃ l j, y = .ring r l j) := by
    intro x y hd hx hy r
    cases x with
    | bouq b => exact False.elim (hx b rfl)
    | tip rx =>
      cases y with
      | bouq b => exact False.elim (hy b rfl)
      | tip _ => simp [presDir] at hd
      | ring ry ly jy =>
        obtain ⟨rfl, _⟩ := hd
        constructor
        · rintro (h | ⟨_, _, h⟩)
          · cases h; exact Or.inr ⟨ly, jy, rfl⟩
          · cases h
        · rintro (h | ⟨_, _, h⟩)
          · cases h
          · cases h; exact Or.inl rfl
    | ring rx lx jx =>
      cases y with
      | bouq b => exact False.elim (hy b rfl)
      | tip _ => simp [presDir] at hd
      | ring ry ly jy =>
        have hring_iff : ∀ (r1 r2 : Fin P.numRels) (l1 l2 : Fin 3) (j1 : Fin (P.walkLen r1))
            (j2 : Fin (P.walkLen r2)), r1 = r2 →
            ((PresV.ring r1 l1 j1 = .tip r ∨ ∃ l j, PresV.ring r1 l1 j1 = .ring r l j) ↔
             (PresV.ring r2 l2 j2 = .tip r ∨ ∃ l j, PresV.ring r2 l2 j2 = .ring r l j)) := by
          rintro r1 _ l1 l2 j1 j2 rfl
          constructor
          · rintro (h | ⟨_, _, h⟩)
            · cases h
            · cases h; exact Or.inr ⟨l2, j2, rfl⟩
          · rintro (h | ⟨_, _, h⟩)
            · cases h
            · cases h; exact Or.inr ⟨l1, j1, rfl⟩
        rcases hd with ⟨hr, _, _⟩ | h1 | h1
        · exact hring_iff rx ry lx ly jx jy hr
        · fin_cases lx <;> simp [presDown] at h1
          · exact hring_iff rx ry _ ly jx jy h1.1.symm
          · exact hring_iff rx ry _ ly jx jy h1.1.symm
        · fin_cases lx <;> simp [presDown] at h1
          · exact hring_iff rx ry _ ly jx jy h1.1.symm
          · exact hring_iff rx ry _ ly jx jy h1.1.symm
  intro r
  rcases h with hd | hd
  · exact hdir u v hd hu hv r
  · exact (hdir v u hd hv hu r).symm

/-- `diskPot P ρ r` trivializes every edge between vertices belonging to relator `r` (excluding `bouq`). -/
lemma diskPot_trivializes_edge (P : MarkedPres) {q : ℕ}
    {ρ : GenSym P.numLong → Equiv.Perm (Lab q)} (hρ : IsAction P ρ)
    (r : Fin P.numRels) {u v : PresV P} (h : (presGraph P).adj u v)
    (hu : u = .tip r ∨ ∃ l j, u = .ring r l j)
    (hv : v = .tip r ∨ ∃ l j, v = .ring r l j) :
    (diskPot P ρ r v).symm * ((coverOfAction P ρ).trans h * diskPot P ρ r u) = 1 := by
  have hstep : ∀ (j1 j2 : Fin (P.walkLen r)),
      (j2.val = (j1.val + 1) % P.walkLen r ∨ j1.val = (j2.val + 1) % P.walkLen r ∨ j1 = j2) →
      (prefixTrans P ρ r j2.val).symm *
        (bouquetTrans ρ (P.walkVert r j1) (P.walkVert r j2) * prefixTrans P ρ r j1.val) = 1 := by
    intro j1 j2 hrel
    have hL := P.walkLen_ge7 r
    have hL0 : 0 < P.walkLen r := by omega
    rcases hrel with hm | hm | rfl
    · have hj2 : j2 = nextIdx hL0 j1 := Fin.ext hm
      rw [hj2]
      have hst := stepTrans_mul_prefixTrans P hρ r j1
      unfold stepTrans at hst
      rw [hst, ← Equiv.Perm.inv_def, inv_mul_cancel]
    · have hj1 : j1 = nextIdx hL0 j2 := Fin.ext hm
      rw [hj1]
      have hst := stepTrans_mul_prefixTrans P hρ r j2
      unfold stepTrans at hst
      rw [← hst, bouquetTrans_symm]
      simp only [← Equiv.Perm.inv_def, inv_mul_cancel_left, inv_mul_cancel]
    · rw [bouquetTrans_self, one_mul, ← Equiv.Perm.inv_def, inv_mul_cancel]
  rcases hu with rfl | ⟨lu, ju, rfl⟩ <;> rcases hv with rfl | ⟨lv, jv, rfl⟩
  · exact False.elim ((presGraph P).loopless _ h)
  · simp [diskPot, coverOfAction, coverOfActionMap, ← Equiv.Perm.inv_def]
  · simp [diskPot, coverOfAction, coverOfActionMap, ← Equiv.Perm.inv_def]
  · simp only [diskPot, ↓reduceIte, coverOfAction, coverOfActionMap, presRetract]
    apply hstep ju jv
    rcases h with hd | hd <;> simp only [presDir] at hd
    · rcases hd with ⟨_, _, hm⟩ | h1 | h1
      · exact Or.inl hm
      · fin_cases lu <;> simp [presDown] at h1
        · obtain ⟨_, _, rfl⟩ := h1; exact Or.inr (Or.inr rfl)
        · obtain ⟨_, _, rfl⟩ := h1; exact Or.inr (Or.inr rfl)
      · fin_cases lu <;> simp [presDown] at h1
        · obtain ⟨_, _, rfl⟩ := h1; exact Or.inl rfl
        · obtain ⟨_, _, rfl⟩ := h1; exact Or.inl rfl
    · rcases hd with ⟨_, _, hm⟩ | h1 | h1
      · exact Or.inr (Or.inl hm)
      · fin_cases lv <;> simp [presDown] at h1
        · obtain ⟨_, _, rfl⟩ := h1; exact Or.inr (Or.inr rfl)
        · obtain ⟨_, _, rfl⟩ := h1; exact Or.inr (Or.inr rfl)
      · fin_cases lv <;> simp [presDown] at h1
        · obtain ⟨_, _, rfl⟩ := h1; exact Or.inr (Or.inl rfl)
        · obtain ⟨_, _, rfl⟩ := h1; exact Or.inr (Or.inl rfl)

/-- Any component `C ∈ comps A` containing no bouquet vertex lies inside a single `Disk_r \ bouq`
and hence has `compN = q`! -/
lemma compN_eq_q_of_disjoint_bouq (P : MarkedPres) {q : ℕ}
    {ρ : GenSym P.numLong → Equiv.Perm (Lab q)} (hρ : IsAction P ρ)
    {A : Finset (PresV P × PresV P)} (hA : A ⊆ edges (presGraph P))
    {C : Finset (PresV P)} (hC : C ∈ comps A) (hnob : ∀ b, .bouq b ∉ C) :
    compN (presGraph P) (coverOfAction P ρ) A C = q := by
  obtain ⟨u0, hu0⟩ := Finset.card_pos.mp (comps_nonempty hC)
  have hu0_rel : ∃ r : Fin P.numRels, u0 = .tip r ∨ ∃ l j, u0 = .ring r l j := by
    cases u0 with
    | bouq b => exact False.elim (hnob b hu0)
    | tip r => exact ⟨r, Or.inl rfl⟩
    | ring r l j => exact ⟨r, Or.inr ⟨l, j, rfl⟩⟩
  obtain ⟨r, hr0⟩ := hu0_rel
  have hall_r : ∀ v ∈ C, v = .tip r ∨ ∃ l j, v = .ring r l j := by
    intro v hv
    obtain ⟨w, _, hw⟩ := mem_image.mp hC
    have hreach : reachA A u0 v := by
      rw [← hw] at hu0 hv
      exact (reachA_symm (mem_compOf_iff.mp hu0)).trans (mem_compOf_iff.mp hv)
    unfold reachA at hreach
    induction hreach with
    | refl => exact hr0
    | @tail x y hrx hxy ih =>
      have hxC : x ∈ C := by
        rw [← hw] at hu0 ⊢
        exact mem_compOf_iff.mpr ((mem_compOf_iff.mp hu0).trans hrx)
      have hyC : y ∈ C := by
        rw [← hw] at hu0 ⊢
        exact mem_compOf_iff.mpr ((mem_compOf_iff.mp hu0).trans (hrx.tail hxy))
      have hadj : (presGraph P).adj x y := by
        rcases hxy with h1 | h2
        · exact adj_of_mem_edges (presGraph P) (hA h1)
        · exact (presGraph P).symm (adj_of_mem_edges (presGraph P) (hA h2))
      exact (presAdj_same_rel_of_no_bouq hadj (fun b h => hnob b (h ▸ hxC))
        (fun b h => hnob b (h ▸ hyC)) r).mp (ih hxC)
  exact compN_eq_of_potential (presGraph P) (coverOfAction P ρ) hA hC (diskPot P ρ r)
    (fun e he h => by
      obtain ⟨h1, h2⟩ := compEdges_both_mem hC he
      exact diskPot_trivializes_edge P hρ r h (hall_r e.1 h1) (hall_r e.2 h2))

/-- Connectivity across depths: if a component `C ∈ comps A` contains vertices at depth `d₁` and
depth `d₂` (`d₁ ≤ d₂`), then for every `d` with `d₁ ≤ d ≤ d₂`, `C` contains a vertex of depth `d`. -/
lemma comp_exists_depth_between {P : MarkedPres} {A : Finset (PresV P × PresV P)}
    (hA : A ⊆ edges (presGraph P)) {C : Finset (PresV P)} (hC : C ∈ comps A)
    {u v : PresV P} (hu : u ∈ C) (hv : v ∈ C) (d : ℕ)
    (hd1 : presDepth u ≤ d) (hd2 : d ≤ presDepth v) :
    ∃ w ∈ C, presDepth w = d := by
  obtain ⟨r0, _, hr0⟩ := mem_image.mp hC
  have hreach : reachA A u v := by
    rw [← hr0] at hu hv
    exact (reachA_symm (mem_compOf_iff.mp hu)).trans (mem_compOf_iff.mp hv)
  unfold reachA at hreach
  induction hreach with
  | refl => exact ⟨u, hu, by omega⟩
  | @tail x y hrx hxy ih =>
    have hxC : x ∈ C := by
      rw [← hr0] at hu ⊢; exact mem_compOf_iff.mpr ((mem_compOf_iff.mp hu).trans hrx)
    have hyC : y ∈ C := by
      rw [← hr0] at hu ⊢; exact mem_compOf_iff.mpr ((mem_compOf_iff.mp hu).trans (hrx.tail hxy))
    have hadj : (presGraph P).adj x y := by
      rcases hxy with h1 | h2
      · exact adj_of_mem_edges (presGraph P) (hA h1)
      · exact (presGraph P).symm (adj_of_mem_edges (presGraph P) (hA h2))
    have hdiff := presAdj_depth_diff hadj
    by_cases hxd : d ≤ presDepth x
    · exact ih hxC hxd
    · exact ⟨y, hyC, by omega⟩

/-- Any component `C ∈ comps A` with `C.card ≤ 5` containing a tip vertex has `compN = q`
(for EVERY action `ρ` of `P`, with no hypothesis on `ρ none`!). -/
lemma compN_eq_q_of_tip_and_card_le_five (P : MarkedPres) {q : ℕ}
    {ρ : GenSym P.numLong → Equiv.Perm (Lab q)} (hρ : IsAction P ρ)
    {A : Finset (PresV P × PresV P)} (hA : A ⊆ edges (presGraph P))
    {C : Finset (PresV P)} (hC : C ∈ comps A) (hcard : C.card ≤ 5)
    {r : Fin P.numRels} (htip : .tip r ∈ C) :
    compN (presGraph P) (coverOfAction P ρ) A C = q := by
  by_cases hbouq : ∃ b, .bouq b ∈ C
  · -- `C` has depth 0 AND depth 4, hence at least 1 vertex at each depth `0,1,2,3,4`.
    -- Since `C.card ≤ 5`, `C` has EXACTLY 1 vertex at each depth `0,1,2,3,4` ⇒ `C` is a tree (`|E_C| ≤ 4`)!
    obtain ⟨b0, hb0⟩ := hbouq
    have hex_d : ∀ d ∈ Finset.range 5, ∃ w ∈ C, presDepth w = d := by
      intro d hd
      have hd5 : d ≤ 4 := by have := Finset.mem_range.mp hd; omega
      exact comp_exists_depth_between hA hC hb0 htip d (by simp [presDepth]) (by simp [presDepth]; exact hd5)
    -- Every vertex of `C` has `presDepth < 5`
    have hdep_lt5 : ∀ w ∈ C, presDepth w ∈ Finset.range 5 := by
      intro w _
      rw [Finset.mem_range]
      cases w with
      | bouq _ => simp [presDepth]
      | ring _ l _ => simp [presDepth]; omega
      | tip _ => simp [presDepth]
    -- `presDepth` maps `C` onto `range 5` (`card = 5`), and `C.card ≤ 5`, so `presDepth` is INJECTIVE on `C`!
    have himg : C.image presDepth = Finset.range 5 := by
      ext d; simp only [mem_image]
      constructor
      · rintro ⟨w, hw, rfl⟩; exact hdep_lt5 w hw
      · intro hd; exact hex_d d hd
    have hC5 : C.card = 5 := by
      have h1 : 5 = (Finset.range 5).card := by simp
      have h2 : (C.image presDepth).card ≤ C.card := Finset.card_image_le
      rw [himg] at h2; omega
    have hinj : Set.InjOn presDepth (C : Set (PresV P)) := by
      apply Finset.injOn_of_card_image_eq
      rw [himg, Finset.card_range, hC5]
    -- Map each `e ∈ compEdges A C` to `min (presDepth e.1) (presDepth e.2) ∈ range 4` injectively!
    have hmap_in : ∀ e ∈ compEdges A C, min (presDepth e.1) (presDepth e.2) ∈ Finset.range 4 := by
      intro e he
      obtain ⟨h1, h2⟩ := compEdges_both_mem hC he
      have hadj := adj_of_mem_edges (presGraph P) (hA (mem_filter.mp he).1)
      have hne_v : e.1 ≠ e.2 := ne_of_lt (lt_of_mem_edges (presGraph P) (hA (mem_filter.mp he).1))
      have hne_d : presDepth e.1 ≠ presDepth e.2 := fun h => hne_v (hinj h1 h2 h)
      have hdiff := presAdj_depth_diff hadj
      have h1lt : presDepth e.1 < 5 := Finset.mem_range.mp (hdep_lt5 e.1 h1)
      have h2lt : presDepth e.2 < 5 := Finset.mem_range.mp (hdep_lt5 e.2 h2)
      rw [Finset.mem_range]; omega
    have hmap_inj : Set.InjOn (fun e : PresV P × PresV P => min (presDepth e.1) (presDepth e.2))
        (compEdges A C : Set (PresV P × PresV P)) := by
      intro e1 he1 e2 he2 hmin
      obtain ⟨h1a, h1b⟩ := compEdges_both_mem hC he1
      obtain ⟨h2a, h2b⟩ := compEdges_both_mem hC he2
      have hne1 : presDepth e1.1 ≠ presDepth e1.2 :=
        fun h => ne_of_lt (lt_of_mem_edges (presGraph P) (hA (mem_filter.mp he1).1)) (hinj h1a h1b h)
      have hne2 : presDepth e2.1 ≠ presDepth e2.2 :=
        fun h => ne_of_lt (lt_of_mem_edges (presGraph P) (hA (mem_filter.mp he2).1)) (hinj h2a h2b h)
      have hd1 := presAdj_depth_diff (adj_of_mem_edges (presGraph P) (hA (mem_filter.mp he1).1))
      have hd2 := presAdj_depth_diff (adj_of_mem_edges (presGraph P) (hA (mem_filter.mp he2).1))
      have hlt1 := lt_of_mem_edges (presGraph P) (hA (mem_filter.mp he1).1)
      have hlt2 := lt_of_mem_edges (presGraph P) (hA (mem_filter.mp he2).1)
      -- Both `e1` and `e2` connect the unique vertex of depth `m` to the unique vertex of depth `m + 1`!
      dsimp only at hmin
      have heq_set : (e1.1 = e2.1 ∧ e1.2 = e2.2) ∨ (e1.1 = e2.2 ∧ e1.2 = e2.1) := by
        by_cases c1 : presDepth e1.1 < presDepth e1.2 <;> by_cases c2 : presDepth e2.1 < presDepth e2.2
        · left; exact ⟨hinj h1a h2a (by omega), hinj h1b h2b (by omega)⟩
        · right; exact ⟨hinj h1a h2b (by omega), hinj h1b h2a (by omega)⟩
        · right; exact ⟨hinj h1a h2b (by omega), hinj h1b h2a (by omega)⟩
        · left; exact ⟨hinj h1a h2a (by omega), hinj h1b h2b (by omega)⟩
      rcases heq_set with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Prod.ext ha hb
      · exfalso; rw [ha, hb] at hlt1; exact lt_asymm hlt1 hlt2
    have hce_le4 : (compEdges A C).card ≤ 4 := by
      have := Finset.card_le_card_of_injOn (fun e : PresV P × PresV P => min (presDepth e.1) (presDepth e.2))
        (fun e he => hmap_in e he) hmap_inj
      simpa using this
    obtain ⟨root, hroot⟩ := Finset.card_pos.mp (comps_nonempty hC)
    obtain ⟨φ, _, _, Tspan, hTsub, hTcard, hTtriv⟩ :=
      exists_tree_potential (presGraph P) (coverOfAction P ρ) hA hC root hroot
    have hTeq : Tspan = compEdges A C :=
      Finset.eq_of_subset_of_card_le hTsub (by omega)
    exact compN_eq_of_potential (presGraph P) (coverOfAction P ρ) hA hC φ
      (fun e he h => hTtriv e (hTeq ▸ he) h)
  · push Not at hbouq
    exact compN_eq_q_of_disjoint_bouq P hρ hA hC hbouq

/-- The 7 vertices of long generator `g`'s 7-cycle in `BouquetV k`. -/
def longCycleVerts {k : ℕ} (g : Fin k) : Finset (BouquetV k) :=
  {.base, .longNode g ⟨0, by omega⟩, .longNode g ⟨1, by omega⟩, .longNode g ⟨2, by omega⟩,
   .longNode g ⟨3, by omega⟩, .longNode g ⟨4, by omega⟩, .longNode g ⟨5, by omega⟩}

lemma card_longCycleVerts {k : ℕ} (g : Fin k) : (longCycleVerts g).card = 7 := by
  unfold longCycleVerts
  rw [card_insert_of_notMem (by simp), card_insert_of_notMem (by simp),
      card_insert_of_notMem (by simp), card_insert_of_notMem (by simp),
      card_insert_of_notMem (by simp), card_insert_of_notMem (by simp), card_singleton]

/-- Long-cycle trivialization potential on any `S ⊆ BouquetV k` that does NOT contain all 7
vertices of any long generator's 7-cycle (`∀ g, ¬ longCycleVerts g ⊆ S`): trivializes EVERY
long-cycle edge inside `S`, leaving ONLY the `z`-closing edge `(zNode 2, base)` carrying `ρ none`! -/
lemma exists_long_trivial_pot {k q : ℕ} (ρ : GenSym k → Equiv.Perm (Lab q))
    (S : Finset (BouquetV k)) (hmiss : ∀ g : Fin k, ¬ longCycleVerts g ⊆ S) :
    ∃ ψ : BouquetV k → Equiv.Perm (Lab q),
      ∀ u ∈ S, ∀ v ∈ S, bouquetAdj u v →
        (ψ v).symm * (bouquetTrans ρ u v * ψ u) =
          if u = .zNode ⟨2, by omega⟩ ∧ v = .base then ρ none
          else if u = .base ∧ v = .zNode ⟨2, by omega⟩ then (ρ none).symm
          else 1 := by
  -- For each `g : Fin k`, if `.base ∈ S`, pick `m_g : Fin 6` with `.longNode g m_g ∉ S`.
  have hpick : ∀ g : Fin k, .base ∈ S → ∃ m : Fin 6, BouquetV.longNode g m ∉ S := by
    intro g hbase
    by_contra hall
    push Not at hall
    apply hmiss g
    intro x hx
    simp only [longCycleVerts, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hbase
    · exact hall ⟨0, by omega⟩
    · exact hall ⟨1, by omega⟩
    · exact hall ⟨2, by omega⟩
    · exact hall ⟨3, by omega⟩
    · exact hall ⟨4, by omega⟩
    · exact hall ⟨5, by omega⟩
  let cutIdx (g : Fin k) : ℕ :=
    if hb : .base ∈ S then (Classical.choose (hpick g hb)).val else 0
  let ψ : BouquetV k → Equiv.Perm (Lab q) := fun b =>
    match b with
    | .base => 1
    | .zNode _ => 1
    | .longNode g m => if m.val < cutIdx g then 1 else (ρ (some g)).symm
  refine ⟨ψ, fun u hu v hv hadj => ?_⟩
  have hcut_not : ∀ (g : Fin k) (m : Fin 6), .base ∈ S → m.val = cutIdx g →
      BouquetV.longNode g m ∉ S := by
    intro g m hb hm
    dsimp only [cutIdx] at hm
    simp only [hb, ↓reduceDIte] at hm
    have hmeq : m = Classical.choose (hpick g hb) := Fin.ext hm
    rw [hmeq]
    exact Classical.choose_spec (hpick g hb)
  -- Helper: check directed edges `bouquetDir u v`, then handle reverse via symmetry!
  have hdir : ∀ x ∈ S, ∀ y ∈ S, bouquetDir x y →
      (ψ y).symm * (bouquetTrans ρ x y * ψ x) =
        if x = .zNode ⟨2, by omega⟩ ∧ y = .base then ρ none else 1 := by
    intro x hx y hy hd
    cases x with
    | base =>
      cases y with
      | base => simp [bouquetDir] at hd
      | zNode iy =>
        have hiy : iy = ⟨0, by decide⟩ := Fin.ext hd; subst hiy
        simp [ψ, bouquetTrans, ← Equiv.Perm.inv_def]
      | longNode g j =>
        have hj : j = ⟨0, by decide⟩ := Fin.ext hd; subst hj
        have hne0 : (0 : ℕ) ≠ cutIdx g := fun h => hcut_not g ⟨0, by decide⟩ hx h hy
        have hpos : 0 < cutIdx g := Nat.pos_of_ne_zero hne0.symm
        simp [ψ, bouquetTrans, hpos, ← Equiv.Perm.inv_def]
    | zNode ix =>
      cases y with
      | base =>
        have hix : ix = ⟨2, by decide⟩ := Fin.ext hd; subst hix
        simp [ψ, bouquetTrans, ← Equiv.Perm.inv_def]
      | zNode iy =>
        simp [ψ, bouquetTrans, ← Equiv.Perm.inv_def]
      | longNode _ _ => simp [bouquetDir] at hd
    | longNode gx jx =>
      cases y with
      | base =>
        have hjx : jx = ⟨5, by decide⟩ := Fin.ext hd; subst hjx
        have hne5 : (5 : ℕ) ≠ cutIdx gx := fun h => hcut_not gx ⟨5, by decide⟩ hy h hx
        have hlt6 : cutIdx gx < 6 := by
          by_cases hb : .base ∈ S
          · simp only [cutIdx, hb, ↓reduceDIte]; exact (Classical.choose (hpick gx hb)).isLt
          · simp only [cutIdx, hb, ↓reduceDIte]; omega
        have hnot5 : ¬ (5 < cutIdx gx) := by omega
        simp [ψ, bouquetTrans, hnot5, ← Equiv.Perm.inv_def]
      | zNode _ => simp [bouquetDir] at hd
      | longNode gy jy =>
        obtain ⟨rfl, hj⟩ := hd
        have hxy_same : ∀ (g : Fin k) (m : ℕ) (hm : m + 1 < 6),
            BouquetV.longNode g ⟨m, by omega⟩ ∈ S → BouquetV.longNode g ⟨m + 1, hm⟩ ∈ S →
            (ψ (.longNode g ⟨m + 1, hm⟩)).symm * (1 * ψ (.longNode g ⟨m, by omega⟩)) = 1 := by
          intro g m hm h1 h2
          by_cases hb : .base ∈ S
          · have hne1 : m ≠ cutIdx g := fun h => hcut_not g ⟨m, by omega⟩ hb h h1
            have hne2 : m + 1 ≠ cutIdx g := fun h => hcut_not g ⟨m + 1, hm⟩ hb h h2
            by_cases hlt : m < cutIdx g
            · have hlt' : m + 1 < cutIdx g := by omega
              simp [ψ, hlt, hlt', ← Equiv.Perm.inv_def]
            · have hlt' : ¬ (m + 1 < cutIdx g) := by omega
              simp [ψ, hlt, hlt', ← Equiv.Perm.inv_def]
          · have h0 : cutIdx g = 0 := by simp [cutIdx, hb]
            simp [ψ, h0, ← Equiv.Perm.inv_def]
        have hm : jx.val + 1 < 6 := by have := jy.isLt; omega
        have hjy : jy = ⟨jx.val + 1, hm⟩ := Fin.ext hj
        rw [hjy] at hy ⊢
        simp only [bouquetTrans, reduceCtorEq, false_and, ↓reduceIte]
        exact hxy_same gx jx.val hm hx hy
  rcases hadj with hd | hd
  · have h := hdir u hu v hv hd
    have hnot_rev : ¬ (u = .base ∧ v = .zNode ⟨2, by omega⟩) := by
      rintro ⟨rfl, rfl⟩; simp [bouquetDir] at hd
    rw [h]
    by_cases h1 : u = .zNode ⟨2, by omega⟩ ∧ v = .base
    · simp [h1]
    · simp only [h1, hnot_rev, ↓reduceIte]
  · have h := hdir v hv u hu hd
    have hnot_fwd : ¬ (u = .zNode ⟨2, by omega⟩ ∧ v = .base) := by
      rintro ⟨rfl, rfl⟩; simp [bouquetDir] at hd
    have hsym : (ψ v).symm * (bouquetTrans ρ u v * ψ u) =
        ((ψ u).symm * (bouquetTrans ρ v u * ψ v)).symm := by
      rw [bouquetTrans_symm ρ v u]
      simp only [← Equiv.Perm.inv_def, mul_inv_rev, inv_inv, mul_assoc]
    rw [hsym, h]
    by_cases hrev : u = .base ∧ v = .zNode ⟨2, by omega⟩
    · rcases hrev with ⟨rfl, rfl⟩; simp
    · have hrev' : ¬ (v = .zNode ⟨2, by omega⟩ ∧ u = .base) := fun ⟨h1, h2⟩ => hrev ⟨h2, h1⟩
      simp only [hnot_fwd, hrev, hrev', ↓reduceIte, ← Equiv.Perm.inv_def, inv_one]

/-- Graph-theoretic `z`-closing edge predicate (independent of `q` and `σ`). -/
def isZEdge (P : MarkedPres) (u v : PresV P) : Prop :=
  (∀ r, u ≠ .tip r) ∧ (∀ r, v ≠ .tip r) ∧
  ((presRetract u = .zNode ⟨2, by omega⟩ ∧ presRetract v = .base) ∨
   (presRetract u = .base ∧ presRetract v = .zNode ⟨2, by omega⟩))

lemma isZEdge_symm {P : MarkedPres} {u v : PresV P} (h : isZEdge P u v) : isZEdge P v u := by
  obtain ⟨hu, hv, h1 | h2⟩ := h
  · exact ⟨hv, hu, Or.inr ⟨h1.2, h1.1⟩⟩
  · exact ⟨hv, hu, Or.inl ⟨h2.2, h2.1⟩⟩

/-- Component-level `z`-triviality predicate (purely graph-theoretic): either `C` contains a tip,
or `isZEdge` is a `ℤ/2`-coboundary on `compEdges A C`. -/
def isZTrivComp (P : MarkedPres) (A : Finset (PresV P × PresV P)) (C : Finset (PresV P)) : Prop :=
  (∃ r, .tip r ∈ C) ∨
  ∃ b : PresV P → Bool, ∀ e ∈ compEdges A C, (b e.1 ≠ b e.2) ↔ isZEdge P e.1 e.2

/-- Edge-subset `z`-triviality predicate (purely graph-theoretic, used in `basePoly`). -/
def isZTriv (P : MarkedPres) (A : Finset (PresV P × PresV P)) : Prop :=
  ∀ C ∈ comps A, isZTrivComp P A C

/-- Constructive `Bool`-potential along a spanning tree of any connected component `C ∈ comps A`. -/
lemma exists_bool_tree_potential {V : Type*} [Fintype V] [LinearOrder V] (G : FinGraph V)
    {A : Finset (V × V)} (hA : A ⊆ edges G) {C : Finset V} (hC : C ∈ comps A)
    (r : V) (hr : r ∈ C) (w : V → V → Prop) (_hw_symm : ∀ u v, w u v → w v u) :
    ∃ (b : V → Bool) (T : Finset (V × V)),
      b r = false ∧ T ⊆ compEdges A C ∧ T.card + 1 = C.card ∧
      (∀ e ∈ T, (b e.1 ≠ b e.2) ↔ w e.1 e.2) ∧
      (∀ {q : ℕ} (τ : Cover G q) (z : Equiv.Perm (Lab q)),
        z * z = 1 →
        (∀ e ∈ compEdges A C, ∀ h : G.adj e.1 e.2, τ.trans h = if w e.1 e.2 then z else 1) →
        ∀ x : {v : V // v ∈ C} → Lab q, compMatch G τ A C x →
        ∀ v : {v : V // v ∈ C}, x v = (if b v.val then z else 1) (x ⟨r, hr⟩)) := by
  have hz_symm : ∀ {q : ℕ} (z : Equiv.Perm (Lab q)), z * z = 1 → z.symm = z := by
    intro q z hz
    have h1 := congrArg (fun p => z.symm * p) hz
    simpa only [← Equiv.Perm.inv_def, mul_assoc, inv_mul_cancel_left, mul_one] using h1.symm
  have hgrow : ∀ k : ℕ, k ≤ C.card → 1 ≤ k →
      ∃ (S : Finset V) (T : Finset (V × V)) (b : V → Bool),
        S ⊆ C ∧ r ∈ S ∧ S.card = k ∧ T ⊆ compEdges A C ∧
        (∀ d ∈ T, d.1 ∈ S ∧ d.2 ∈ S) ∧ T.card + 1 = k ∧ b r = false ∧
        (∀ e ∈ T, (b e.1 ≠ b e.2) ↔ w e.1 e.2) ∧
        (∀ {q : ℕ} (τ : Cover G q) (z : Equiv.Perm (Lab q)),
          z * z = 1 →
          (∀ e ∈ compEdges A C, ∀ h : G.adj e.1 e.2, τ.trans h = if w e.1 e.2 then z else 1) →
          ∀ x : {v : V // v ∈ C} → Lab q, compMatch G τ A C x →
          ∀ v : {v : V // v ∈ C}, v.val ∈ S → x v = (if b v.val then z else 1) (x ⟨r, hr⟩)) := by
    intro k hk h1
    induction k with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0
        refine ⟨{r}, ∅, fun _ => false, Finset.singleton_subset_iff.mpr hr, mem_singleton_self r,
          card_singleton r, empty_subset _, by simp, rfl, rfl, by simp, ?_⟩
        intro _ _ _ _ _ x _ v hv
        rw [mem_singleton] at hv
        have : v = ⟨r, hr⟩ := Subtype.ext hv
        rw [this]; simp
      · obtain ⟨S, T, b, hSC, hrS, hScard, hTA, hTS, hTcard, hbr, hTb, hdet⟩ :=
          ih (by omega) (by omega)
        have hcross : ∃ e ∈ compEdges A C, (e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.2 ∈ S ∧ e.1 ∉ S) := by
          have hne : (C \ S).Nonempty := Finset.card_pos.mp (by
            rw [card_sdiff, inter_eq_left.mpr hSC]; omega)
          obtain ⟨v0, hv0⟩ := hne
          obtain ⟨hv0C, hv0S⟩ := mem_sdiff.mp hv0
          clear hv0
          obtain ⟨u0, _, rfl⟩ := mem_image.mp hC
          have hreach : reachA A r v0 :=
            (reachA_symm (mem_compOf_iff.mp hr)).trans (mem_compOf_iff.mp hv0C)
          have haux : ∀ y, Relation.ReflTransGen (adjA A) r y → y ∈ compOf A u0 → y ∉ S →
              ∃ e ∈ compEdges A (compOf A u0), (e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.2 ∈ S ∧ e.1 ∉ S) := by
            intro y hy
            induction hy with
            | refl => intro _ hnr; exact False.elim (hnr hrS)
            | @tail a b hab hstep ih_r =>
              intro hbC hbnS
              have haC : a ∈ compOf A u0 :=
                mem_compOf_iff.mpr ((mem_compOf_iff.mp hr).trans hab)
              by_cases haS : a ∈ S
              · rcases hstep with h1' | h2'
                · exact ⟨(a, b), mem_filter.mpr ⟨h1', haC⟩, Or.inl ⟨haS, hbnS⟩⟩
                · exact ⟨(b, a), mem_filter.mpr ⟨h2', hbC⟩, Or.inr ⟨haS, hbnS⟩⟩
              · exact ih_r haC haS
          exact haux v0 hreach hv0C hv0S
        obtain ⟨e, he, hdir⟩ := hcross
        obtain ⟨he1C, he2C⟩ := compEdges_both_mem hC he
        have hadj := adj_of_mem_edges G (hA (mem_filter.mp he).1)
        rcases hdir with ⟨h1S, h2nS⟩ | ⟨h2S, h1nS⟩
        · let b' : V → Bool := fun v =>
            if v = e.2 then xor (b e.1) (decide (w e.1 e.2)) else b v
          have hne_r : r ≠ e.2 := fun h => h2nS (h ▸ hrS)
          have hne_12 : e.1 ≠ e.2 := fun h => h2nS (h ▸ h1S)
          have he_nT : e ∉ T := fun hm => h2nS (hTS e hm).2
          refine ⟨insert e.2 S, insert e T, b',
            insert_subset_iff.mpr ⟨he2C, hSC⟩, mem_insert_of_mem hrS,
            by rw [card_insert_of_notMem h2nS, hScard],
            insert_subset_iff.mpr ⟨he, hTA⟩,
            fun d hd => ?_,
            by rw [card_insert_of_notMem he_nT, hTcard],
            by simp [b', hne_r, hbr],
            fun d hd => ?_,
            fun τ z hz hτ x hx v hv => ?_⟩
          · rcases mem_insert.mp hd with heq | hdT
            · rw [heq]; exact ⟨mem_insert_of_mem h1S, mem_insert_self e.2 S⟩
            · exact ⟨mem_insert_of_mem (hTS d hdT).1, mem_insert_of_mem (hTS d hdT).2⟩
          · rcases mem_insert.mp hd with heq | hdT
            · rw [heq]; simp only [b', hne_12, ↓reduceIte]
              by_cases hw : w e.1 e.2 <;> cases hbe : b e.1 <;> simp [hw]
            · have h1ne : d.1 ≠ e.2 := fun h => h2nS (h ▸ (hTS d hdT).1)
              have h2ne : d.2 ≠ e.2 := fun h => h2nS (h ▸ (hTS d hdT).2)
              simp only [b', h1ne, h2ne, ↓reduceIte]
              exact hTb d hdT
          · rcases mem_insert.mp hv with hv_eq | hvS
            · have hve : v = ⟨e.2, he2C⟩ := Subtype.ext hv_eq
              rw [hve]
              have hm := hx e he hadj he1C he2C
              rw [hτ e he hadj, hdet τ z hz hτ x hx ⟨e.1, he1C⟩ h1S] at hm
              simp only [b', ↓reduceIte]
              by_cases hw : w e.1 e.2 <;> cases hbe : b e.1 <;>
                simp only [hw, hbe, ↓reduceIte, Bool.false_xor, Bool.true_xor, Bool.false_eq_true,
                  decide_true, decide_false, Bool.not_true, Bool.not_false, Equiv.Perm.one_apply] at hm ⊢
              · exact hm.symm
              · have hzz : z (z (x ⟨r, hr⟩)) = x ⟨r, hr⟩ := by
                  have := Equiv.Perm.ext_iff.mp hz (x ⟨r, hr⟩); simpa using this
                rw [hzz] at hm; exact hm.symm
              · exact hm.symm
              · exact hm.symm
            · have hne : v.val ≠ e.2 := fun h => h2nS (h ▸ hvS)
              simp only [b', hne, ↓reduceIte]
              exact hdet τ z hz hτ x hx v hvS
        · let b' : V → Bool := fun v =>
            if v = e.1 then xor (b e.2) (decide (w e.1 e.2)) else b v
          have hne_r : r ≠ e.1 := fun h => h1nS (h ▸ hrS)
          have hne_21 : e.2 ≠ e.1 := fun h => h1nS (h ▸ h2S)
          have he_nT : e ∉ T := fun hm => h1nS (hTS e hm).1
          refine ⟨insert e.1 S, insert e T, b',
            insert_subset_iff.mpr ⟨he1C, hSC⟩, mem_insert_of_mem hrS,
            by rw [card_insert_of_notMem h1nS, hScard],
            insert_subset_iff.mpr ⟨he, hTA⟩,
            fun d hd => ?_,
            by rw [card_insert_of_notMem he_nT, hTcard],
            by simp [b', hne_r, hbr],
            fun d hd => ?_,
            fun τ z hz hτ x hx v hv => ?_⟩
          · rcases mem_insert.mp hd with heq | hdT
            · rw [heq]; exact ⟨mem_insert_self e.1 S, mem_insert_of_mem h2S⟩
            · exact ⟨mem_insert_of_mem (hTS d hdT).1, mem_insert_of_mem (hTS d hdT).2⟩
          · rcases mem_insert.mp hd with heq | hdT
            · rw [heq]; simp only [b', hne_21, ↓reduceIte]
              by_cases hw : w e.1 e.2 <;> cases hbe : b e.2 <;> simp [hw]
            · have h1ne : d.1 ≠ e.1 := fun h => h1nS (h ▸ (hTS d hdT).1)
              have h2ne : d.2 ≠ e.1 := fun h => h1nS (h ▸ (hTS d hdT).2)
              simp only [b', h1ne, h2ne, ↓reduceIte]
              exact hTb d hdT
          · rcases mem_insert.mp hv with hv_eq | hvS
            · have hve : v = ⟨e.1, he1C⟩ := Subtype.ext hv_eq
              rw [hve]
              have hm := hx e he hadj he1C he2C
              rw [hτ e he hadj, hdet τ z hz hτ x hx ⟨e.2, he2C⟩ h2S] at hm
              simp only [b', ↓reduceIte]
              have hzz : ∀ c, z (z c) = c := fun c => by
                have := Equiv.Perm.ext_iff.mp hz c; simpa using this
              by_cases hw : w e.1 e.2 <;> cases hbe : b e.2 <;>
                simp only [hw, hbe, ↓reduceIte, Bool.false_xor, Bool.true_xor, Bool.false_eq_true,
                  decide_true, decide_false, Bool.not_true, Bool.not_false, Equiv.Perm.one_apply] at hm ⊢
              · have := congrArg z hm; rwa [hzz] at this
              · exact z.injective hm
              · exact hm
              · exact hm
            · have hne : v.val ≠ e.1 := fun h => h1nS (h ▸ hvS)
              simp only [b', hne, ↓reduceIte]
              exact hdet τ z hz hτ x hx v hvS
  obtain ⟨S, T, b, hSC, _, hScard, hTA, _, hTcard, hbr, hTb, hdet⟩ :=
    hgrow C.card le_rfl (comps_nonempty hC)
  have hSeq : S = C := Finset.eq_of_subset_of_card_le hSC (by omega)
  exact ⟨b, T, hbr, hTA, hTcard, hTb, fun τ z hz hτ x hx v => hdet τ z hz hτ x hx v (hSeq ▸ v.property)⟩

/-- Exact evaluation of `compN` on any component `C` of size `≤ 5` under an involution action
(`(ρ none) * (ρ none) = 1`): `compN = q` if `isZTrivComp P A C`, and `compN = q - moved (ρ none)`
otherwise! -/
theorem compN_le5_of_involution (P : MarkedPres) {q : ℕ}
    {ρ : GenSym P.numLong → Equiv.Perm (Lab q)} (hρ : IsAction P ρ)
    (hinv : ρ none * ρ none = 1)
    {A : Finset (PresV P × PresV P)} (hA : A ⊆ edges (presGraph P))
    {C : Finset (PresV P)} (hC : C ∈ comps A) (hcard : C.card ≤ 5) :
    (isZTrivComp P A C → compN (presGraph P) (coverOfAction P ρ) A C = q) ∧
    (¬ isZTrivComp P A C → compN (presGraph P) (coverOfAction P ρ) A C = q - moved (ρ none)) := by
  have hz_symm : (ρ none).symm = ρ none := by
    have h1 := congrArg (fun p => (ρ none).symm * p) hinv
    simpa only [← Equiv.Perm.inv_def, mul_assoc, inv_mul_cancel_left, mul_one] using h1.symm
  by_cases htip : ∃ r, PresV.tip r ∈ C
  · obtain ⟨r, hr⟩ := htip
    constructor
    · intro _; exact compN_eq_q_of_tip_and_card_le_five P hρ hA hC hcard hr
    · intro hnt; exact False.elim (hnt (Or.inl ⟨r, hr⟩))
  · push Not at htip
    -- `C` avoids all tips, and `S := C.image presRetract` has card `≤ 5 < 7`, so `S` misses every long 7-cycle!
    let S := C.image presRetract
    have hmiss : ∀ g : Fin P.numLong, ¬ longCycleVerts g ⊆ S := by
      intro g hsub
      have h7 := card_longCycleVerts g
      have hle : (longCycleVerts g).card ≤ C.card := (card_le_card hsub).trans Finset.card_image_le
      omega
    obtain ⟨ψ, hψ⟩ := exists_long_trivial_pot ρ S hmiss
    let g_pot : PresV P → Equiv.Perm (Lab q) := fun v => ψ (presRetract v)
    let τ := gaugeTransform (coverOfAction P ρ) g_pot
    have hcomp_eq : compN (presGraph P) (coverOfAction P ρ) A C = compN (presGraph P) τ A C :=
      (compN_gaugeTransform (presGraph P) (coverOfAction P ρ) g_pot).symm
    rw [hcomp_eq]
    have hτ_edge : ∀ e ∈ compEdges A C, ∀ h : (presGraph P).adj e.1 e.2,
        τ.trans h = if isZEdge P e.1 e.2 then ρ none else 1 := by
      intro e he h
      obtain ⟨h1C, h2C⟩ := compEdges_both_mem hC he
      have h1nt : ∀ r, e.1 ≠ .tip r := fun r hEq => htip r (hEq ▸ h1C)
      have h2nt : ∀ r, e.2 ≠ .tip r := fun r hEq => htip r (hEq ▸ h2C)
      have hmap : (coverOfAction P ρ).trans h = bouquetTrans ρ (presRetract e.1) (presRetract e.2) := by
        change coverOfActionMap P ρ e.1 e.2 = _
        cases he1 : e.1 with
        | tip r => exact False.elim (h1nt r he1)
        | bouq _ => cases he2 : e.2 with | tip r => exact False.elim (h2nt r he2) | _ => rfl
        | ring _ _ _ => cases he2 : e.2 with | tip r => exact False.elim (h2nt r he2) | _ => rfl
      change (ψ (presRetract e.2)).symm * ((coverOfAction P ρ).trans h * ψ (presRetract e.1)) = _
      rw [hmap]
      rcases presAdj_retract h h1nt h2nt with heq | hadj
      · rw [heq, bouquetTrans_self, one_mul, ← Equiv.Perm.inv_def, inv_mul_cancel]
        have hnotz : ¬ isZEdge P e.1 e.2 := by
          rintro ⟨_, _, ⟨a, b⟩ | ⟨a, b⟩⟩
          · rw [heq] at a; rw [a] at b; cases b
          · rw [heq] at a; rw [a] at b; cases b
        simp [hnotz]
      · rw [hψ (presRetract e.1) (mem_image_of_mem _ h1C) (presRetract e.2) (mem_image_of_mem _ h2C) hadj, hz_symm]
        by_cases hz : isZEdge P e.1 e.2
        · simp only [hz, ↓reduceIte]
          obtain ⟨_, _, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hz
          · simp [h1, h2]
          · simp [h1, h2]
        · have hnot1 : ¬ (presRetract e.1 = .zNode ⟨2, by omega⟩ ∧ presRetract e.2 = .base) :=
            fun h' => hz ⟨h1nt, h2nt, Or.inl h'⟩
          have hnot2 : ¬ (presRetract e.1 = .base ∧ presRetract e.2 = .zNode ⟨2, by omega⟩) :=
            fun h' => hz ⟨h1nt, h2nt, Or.inr h'⟩
          simp only [hz, hnot1, hnot2, ↓reduceIte]
    constructor
    · rintro (⟨r, hr⟩ | ⟨b, hb⟩)
      · exact False.elim (htip r hr)
      · exact compN_eq_of_potential (presGraph P) τ hA hC (fun v => if b v then ρ none else 1)
          (fun e he h => by
            rw [hτ_edge e he h]
            have hbe := hb e he
            by_cases hze : isZEdge P e.1 e.2 <;> cases hb1 : b e.1 <;> cases hb2 : b e.2 <;>
              simp [hze, hb1, hb2] at hbe ⊢
            all_goals simp [hz_symm, hinv, ← Equiv.Perm.inv_def])
    · intro hnt
      obtain ⟨root, hroot⟩ := Finset.card_pos.mp (comps_nonempty hC)
      obtain ⟨b, T, hbr, _, _, _, hdet⟩ :=
        exists_bool_tree_potential (presGraph P) hA hC root hroot (isZEdge P) (fun _ _ => isZEdge_symm)
      let φ : PresV P → Equiv.Perm (Lab q) := fun v => if b v then ρ none else 1
      have hφr : φ root = 1 := by simp [φ, hbr]
      have hloop : ∀ e ∈ compEdges A C, ∀ h : (presGraph P).adj e.1 e.2,
          (φ e.2).symm * (τ.trans h * φ e.1) = 1 ∨ (φ e.2).symm * (τ.trans h * φ e.1) = ρ none := by
        intro e he h
        rw [hτ_edge e he h]
        by_cases hze : isZEdge P e.1 e.2 <;> cases hb1 : b e.1 <;> cases hb2 : b e.2 <;>
          simp [φ, hze, hb1, hb2, hz_symm, hinv, ← Equiv.Perm.inv_def]
      have hex : ∃ e ∈ compEdges A C, ∃ h : (presGraph P).adj e.1 e.2,
          (φ e.2).symm * (τ.trans h * φ e.1) = ρ none := by
        have hnot_all : ¬ ∀ e ∈ compEdges A C, (b e.1 ≠ b e.2) ↔ isZEdge P e.1 e.2 :=
          fun hall => hnt (Or.inr ⟨b, hall⟩)
        push Not at hnot_all
        obtain ⟨e, he, hfail⟩ := hnot_all
        have hadj := adj_of_mem_edges (presGraph P) (hA (mem_filter.mp he).1)
        refine ⟨e, he, hadj, ?_⟩
        rw [hτ_edge e he hadj]
        by_cases hze : isZEdge P e.1 e.2 <;> cases hb1 : b e.1 <;> cases hb2 : b e.2 <;>
          simp [φ, hze, hb1, hb2, hz_symm, hinv, ← Equiv.Perm.inv_def] at hfail ⊢
      exact compN_unicyclic (presGraph P) τ hA hC root hroot φ hφr
        (fun x hx v => hdet τ (ρ none) hinv hτ_edge x hx v) (ρ none) hloop hex

/-- Parity of `isZEdge` on every non-tip triangle is EVEN: any `b : PresV P → Bool` matching two
edges of a non-tip triangle automatically matches the third edge! -/
lemma isZEdge_triangle_even (P : MarkedPres) {u v w : PresV P}
    (h1 : (presGraph P).adj u v) (h2 : (presGraph P).adj v w) (h3 : (presGraph P).adj w u)
    (hu : ∀ r, u ≠ .tip r) (hv : ∀ r, v ≠ .tip r) (hw : ∀ r, w ≠ .tip r)
    (b : PresV P → Bool)
    (hb1 : (b u ≠ b v) ↔ isZEdge P u v) (hb2 : (b v ≠ b w) ↔ isZEdge P v w) :
    (b w ≠ b u) ↔ isZEdge P w u := by
  have heq_two : presRetract u = presRetract v ∨ presRetract v = presRetract w ∨ presRetract w = presRetract u := by
    rcases presAdj_retract h1 hu hv with hab | hab
    · exact Or.inl hab
    · rcases presAdj_retract h2 hv hw with hbc | hbc
      · exact Or.inr (Or.inl hbc)
      · rcases presAdj_retract h3 hw hu with hca | hca
        · exact Or.inr (Or.inr hca)
        · exact False.elim (bouquet_triangle_free _ _ _ hab hbc hca)
  have hsame_z : ∀ x y : PresV P, (∀ r, x ≠ .tip r) → (∀ r, y ≠ .tip r) →
      presRetract x = presRetract y → ¬ isZEdge P x y := by
    rintro x y _ _ hxy ⟨_, _, ⟨a, b⟩ | ⟨a, b⟩⟩ <;> rw [hxy] at a <;> rw [a] at b <;> cases b
  have hcong_z : ∀ x y z : PresV P, (∀ r, x ≠ .tip r) → (∀ r, y ≠ .tip r) → (∀ r, z ≠ .tip r) →
      presRetract x = presRetract y → (isZEdge P x z ↔ isZEdge P y z) := by
    intro x y z hx hy hz hxy
    constructor <;> rintro ⟨_, _, h⟩ <;> refine ⟨by assumption, by assumption, ?_⟩
    · rwa [← hxy]
    · rwa [hxy]
  rcases heq_two with hab | hbc | hca
  · have hnz := hsame_z u v hu hv hab
    have hbuv : b u = b v := by by_contra hne; exact hnz (hb1.mp hne)
    have hvw_wu : isZEdge P v w ↔ isZEdge P w u :=
      (hcong_z v u w hv hu hw hab.symm).trans ⟨isZEdge_symm, isZEdge_symm⟩
    rw [← hbuv] at hb2
    rw [← hvw_wu, ← hb2, ne_comm]
  · have hnz := hsame_z v w hv hw hbc
    have hbvw : b v = b w := by by_contra hne; exact hnz (hb2.mp hne)
    have huv_wu : isZEdge P u v ↔ isZEdge P w u := by
      have := hcong_z v w u hv hw hu hbc
      exact ⟨fun h => this.mp (isZEdge_symm h),
             fun h => isZEdge_symm (this.mpr h)⟩
    rw [hbvw] at hb1
    rw [← huv_wu, ← hb1, ne_comm]
  · have hnz := hsame_z w u hw hu hca
    have huv_vw : isZEdge P u v ↔ isZEdge P v w := by
      have := hcong_z u w v hu hw hv hca.symm
      exact this.trans ⟨isZEdge_symm, isZEdge_symm⟩
    have hbuw : b u = b w := by
      rw [huv_vw] at hb1
      cases hbu : b u <;> cases hbv : b v <;> cases hbw : b w <;>
        simp [hbu, hbv, hbw] at hb1 hb2 ⊢
      all_goals tauto
    simp [hbuw, hnz]

/-- Every edge subset `A ⊆ edges (presGraph P)` with `rank A ≤ 3` and `¬ isZTriv P A` equals `zSquare P`! -/
lemma rank_le3_not_isZTriv_eq_zSquare (P : MarkedPres) {A : Finset (PresV P × PresV P)}
    (hA : A ⊆ edges (presGraph P)) (hr3 : rank A ≤ 3) (hnt : ¬ isZTriv P A) :
    A = zSquare P := by
  unfold isZTriv at hnt; push Not at hnt
  obtain ⟨C₀, hC₀, hntC₀⟩ := hnt
  have hnotip : ∀ r, PresV.tip r ∉ C₀ := fun r hr => hntC₀ (Or.inl ⟨r, hr⟩)
  have hnot_cob : ¬ ∃ b : PresV P → Bool, ∀ e ∈ compEdges A C₀, (b e.1 ≠ b e.2) ↔ isZEdge P e.1 e.2 :=
    fun h => hntC₀ (Or.inr h)
  -- Cannot be a tree (since `exists_bool_tree_potential` gives a coboundary on any tree!):
  have hnot_tree : C₀.card - 1 < (compEdges A C₀).card := by
    have hge := comp_card_sub_one_le_edges (presGraph P) hA hC₀
    by_contra hle
    have heq : (compEdges A C₀).card = C₀.card - 1 := by omega
    obtain ⟨root, hroot⟩ := Finset.card_pos.mp (comps_nonempty hC₀)
    obtain ⟨b, T, _, hTsub, hTcard, hTb, _⟩ :=
      exists_bool_tree_potential (presGraph P) hA hC₀ root hroot (isZEdge P) (fun _ _ => isZEdge_symm)
    have hTeq : T = compEdges A C₀ := Finset.eq_of_subset_of_card_le hTsub (by omega)
    exact hnot_cob ⟨b, fun e he => hTb e (hTeq ▸ he)⟩
  -- `C₀.card ≤ 4` (from `rank A ≤ 3`) and `C₀.card ≥ 3` (since not a tree)
  have hC₀_le4 : C₀.card ≤ 4 := by
    have h1 : C₀.card - 1 ≤ rank A := by
      rw [rank_eq_sum]
      exact Finset.single_le_sum (f := fun X : Finset (PresV P) => X.card - 1) (fun _ _ => Nat.zero_le _) hC₀
    omega
  have hC₀_ge3 : 3 ≤ C₀.card := by
    have h2 := two_mul_compEdges_le (presGraph P) hA hC₀
    have h1 := comps_nonempty hC₀
    by_contra hlt
    have : C₀.card = 1 ∨ C₀.card = 2 := by omega
    rcases this with h | h <;> rw [h] at h2 hnot_tree <;> omega
  -- Helper: any non-tip triangle on `C₀` has a coboundary, AND any 4-vertex diamond on `C₀` has a coboundary!
  have hdiamond_cob : ∀ (S : Finset (PresV P × PresV P)), S ⊆ edges (presGraph P) →
      (∀ e ∈ S, e.1 ∈ C₀ ∧ e.2 ∈ C₀) → S.card = 5 → C₀.card = 4 →
      ∃ b : PresV P → Bool, ∀ e ∈ S, (b e.1 ≠ b e.2) ↔ isZEdge P e.1 e.2 := by
    intro S hS hSC hS5 hC4
    obtain ⟨v0, v1, v2, v3, h01, h12, h23, hC0eq⟩ := finset_card_four_ordered hC4
    have h02 := lt_trans h01 h12; have h03 := lt_trans h02 h23; have h13 := lt_trans h12 h23
    -- A 5-edge subgraph on `{v0, v1, v2, v3}` has a vertex `u` adjacent in `S` to all other 3 vertices `w, x, y`
    -- (and `w` adjacent to `x, y`)! Wait: construct `b` from ANY star center `u` adjacent to all 3 others!
    have hstar : ∃ u w x y : PresV P,
        u ≠ w ∧ u ≠ x ∧ u ≠ y ∧ w ≠ x ∧ w ≠ y ∧ x ≠ y ∧
        C₀ = {u, w, x, y} ∧
        (presGraph P).adj u w ∧ (presGraph P).adj u x ∧ (presGraph P).adj u y ∧
        (presGraph P).adj w x ∧ (presGraph P).adj w y ∧
        ∀ e ∈ S, (e.1 ∈ ({u, w, x, y} : Finset _) ∧ e.2 ∈ ({u, w, x, y} : Finset _)) ∧
          ¬ ((e.1 = x ∧ e.2 = y) ∨ (e.1 = y ∧ e.2 = x)) := by
      let K : Finset (PresV P × PresV P) := {(v0, v1), (v0, v2), (v0, v3), (v1, v2), (v1, v3), (v2, v3)}
      have hSsubK : S ⊆ K := by
        intro e he
        obtain ⟨h1, h2⟩ := hSC e he; rw [hC0eq] at h1 h2
        have hlt := lt_of_mem_edges (presGraph P) (hS he)
        simp only [mem_insert, mem_singleton] at h1 h2; simp only [K, mem_insert, mem_singleton]
        rcases e with ⟨a, b⟩; dsimp only at h1 h2 hlt
        rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl | rfl
        · exact False.elim (lt_irrefl _ hlt)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact False.elim (lt_asymm h01 hlt)
        · exact False.elim (lt_irrefl _ hlt)
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact False.elim (lt_asymm h02 hlt)
        · exact False.elim (lt_asymm h12 hlt)
        · exact False.elim (lt_irrefl _ hlt)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
        · exact False.elim (lt_asymm h03 hlt)
        · exact False.elim (lt_asymm h13 hlt)
        · exact False.elim (lt_asymm h23 hlt)
        · exact False.elim (lt_irrefl _ hlt)
      have hKcard : K.card = 6 := by
        unfold K
        rw [card_insert_of_notMem (by simp [ne_of_lt h01, ne_of_lt h12, ne_of_lt h13]),
            card_insert_of_notMem (by simp [ne_of_lt h01, ne_of_lt h02, ne_of_lt h23]),
            card_insert_of_notMem (by simp [ne_of_lt h01, ne_of_lt h02]),
            card_insert_of_notMem (by simp [ne_of_lt h12, ne_of_lt h23]),
            card_insert_of_notMem (by simp [ne_of_lt h12]), card_singleton]
      have hsdiff : (K \ S).card = 1 := by rw [card_sdiff, inter_eq_left.mpr hSsubK, hKcard, hS5]
      obtain ⟨em, hem_eq⟩ := Finset.card_eq_one.mp hsdiff
      have hem_in : em ∈ K \ S := hem_eq ▸ mem_singleton_self em
      obtain ⟨hemK, hemnS⟩ := mem_sdiff.mp hem_in
      have hmem_of_ne : ∀ p ∈ K, p ≠ em → p ∈ S := by
        intro p hpK hne; by_contra hnp
        have : p ∈ K \ S := mem_sdiff.mpr ⟨hpK, hnp⟩
        rw [hem_eq, mem_singleton] at this; exact hne this
      have h01' := ne_of_lt h01; have h02' := ne_of_lt h02; have h03' := ne_of_lt h03
      have h12' := ne_of_lt h12; have h13' := ne_of_lt h13; have h23' := ne_of_lt h23
      have h4eq : ∀ (a b c d : PresV P),
          a ∈ ({v0, v1, v2, v3} : Finset _) → b ∈ ({v0, v1, v2, v3} : Finset _) →
          c ∈ ({v0, v1, v2, v3} : Finset _) → d ∈ ({v0, v1, v2, v3} : Finset _) →
          v0 ∈ ({a, b, c, d} : Finset _) → v1 ∈ ({a, b, c, d} : Finset _) →
          v2 ∈ ({a, b, c, d} : Finset _) → v3 ∈ ({a, b, c, d} : Finset _) → C₀ = {a, b, c, d} := by
        intro a b c d ha hb hc hd h0 h1 h2 h3
        rw [hC0eq]; apply Finset.Subset.antisymm
        · intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl | rfl <;> assumption
        · intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl | rfl <;> assumption
      have hneP : ∀ {a b c d : PresV P}, (a ≠ c ∨ b ≠ d) → (a, b) ≠ (c, d) := by
        rintro a b c d (h | h) heq; exact h (Prod.mk.inj heq).1; exact h (Prod.mk.inj heq).2
      have hno_em : ∀ (x y : PresV P), x < y → em = (x, y) → ∀ e ∈ S, ¬ ((e.1 = x ∧ e.2 = y) ∨ (e.1 = y ∧ e.2 = x)) := by
        intro x y hxy hem e he hxy'
        rcases hxy' with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have : e = em := by rw [hem]; exact Prod.ext h1 h2
          exact hemnS (this ▸ he)
        · have hlt := lt_of_mem_edges (presGraph P) (hS he)
          rw [h1, h2] at hlt; exact lt_asymm hxy hlt
      simp only [K, mem_insert, mem_singleton] at hemK
      rcases hemK with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨v2, v3, v0, v1, h23', h02'.symm, h12'.symm, h03'.symm, h13'.symm, h01',
          h4eq _ _ _ _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
          adj_of_mem_edges _ (hS (hmem_of_ne _ (by simp [K]) (hneP (Or.inl h02'.symm)))),
          (presGraph P).symm (adj_of_mem_edges _ (hS (hmem_of_ne _ (by simp [K]) (hneP (Or.inr h12'.symm))))),
          (presGraph P).symm (adj_of_mem_edges _ (hS (hmem_of_ne _ (by simp [K]) (hneP (Or.inl h01'.symm))))),
          (presGraph P).symm (adj_of_mem_edges _ (hS (hmem_of_ne _ (by simp [K]) (hneP (Or.inr h13'.symm))))),
          (presGraph P).symm (adj_of_mem_edges _ (hS (hmem_of_ne _ (by simp [K]) (hneP (Or.inl h01'.symm))))),
          fun e he => ⟨by have := hSC e he; rw [h4eq v2 v3 v0 v1 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)] at this; exact this,
            hno_em v0 v1 h01 rfl e he⟩⟩
      · exact ⟨v1, v3, v0, v2, h13', h01'.symm, h12', h03'.symm, h23'.symm, h02',
          h4eq _ _ _ _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
          adj_of_mem_edges _ (hS (hmem_of_ne _ (by simp [K]) (hneP (Or.inl h01'.symm)))),
          (presGraph P).symm (adj_of_mem_edges _ (hS (hmem_of_ne _ (by simp [K]) (hneP (Or.inr h12'))))),
          adj_of_mem_edges _ (hS (hmem_of_ne _ (by simp [K]) (hneP (Or.inl h01'.symm)))),
          (presGraph P).symm (adj_of_mem_edges _ (hS (hmem_of_ne _ (by simp [K]) (hneP (Or.inr h23'.symm))))),
          (presGraph P).symm (adj_of_mem_edges _ (hS (hmem_of_ne _ (by simp [K]) (hneP (Or.inl h02'.symm))))),
          fun e he => ⟨by have := hSC e he; rw [h4eq v1 v3 v0 v2 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)] at this; exact this,
            hno_em v0 v2 h02 rfl e he⟩⟩
      · exact ⟨v1, v2, v0, v3, h12', h01'.symm, h13', h02'.symm, h23', h03',
          h4eq _ _ _ _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
          adj_of_mem_edges _ (hS (hmem_of_ne _ (by simp [K]) (hneP (Or.inl h01'.symm)))),
          (presGraph P).symm (adj_of_mem_edges _ (hS (hmem_of_ne _ (by simp [K]) (hneP (Or.inr h13'))))),
          adj_of_mem_edges _ (hS (hmem_of_ne _ (by simp [K]) (hneP (Or.inl h01'.symm)))),
          (presGraph P).symm (adj_of_mem_edges _ (hS (hmem_of_ne _ (by simp [K]) (hneP (Or.inr h23'))))),
          adj_of_mem_edges _ (hS (hmem_of_ne _ (by simp [K]) (hneP (Or.inl h02'.symm)))),
          fun e he => ⟨by have := hSC e he; rw [h4eq v1 v2 v0 v3 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)] at this; exact this,
            hno_em v0 v3 h03 rfl e he⟩⟩
      · exact ⟨v0, v3, v1, v2, h03', h01', h02', h13'.symm, h23'.symm, h12',
          h4eq _ _ _ _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
          adj_of_mem_edges _ (hS (hmem_of_ne _ (by simp [K]) (hneP (Or.inl h01')))),
          adj_of_mem_edges _ (hS (hmem_of_ne _ (by simp [K]) (hneP (Or.inl h01')))),
          adj_of_mem_edges _ (hS (hmem_of_ne _ (by simp [K]) (hneP (Or.inl h01')))),
          (presGraph P).symm (adj_of_mem_edges _ (hS (hmem_of_ne _ (by simp [K]) (hneP (Or.inr h23'.symm))))),
          (presGraph P).symm (adj_of_mem_edges _ (hS (hmem_of_ne _ (by simp [K]) (hneP (Or.inl h12'.symm))))),
          fun e he => ⟨by have := hSC e he; rw [h4eq v0 v3 v1 v2 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)] at this; exact this,
            hno_em v1 v2 h12 rfl e he⟩⟩
      · exact ⟨v0, v2, v1, v3, h02', h01', h03', h12'.symm, h23', h13',
          h4eq _ _ _ _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
          adj_of_mem_edges _ (hS (hmem_of_ne _ (by simp [K]) (hneP (Or.inl h01')))),
          adj_of_mem_edges _ (hS (hmem_of_ne _ (by simp [K]) (hneP (Or.inl h01')))),
          adj_of_mem_edges _ (hS (hmem_of_ne _ (by simp [K]) (hneP (Or.inl h01')))),
          (presGraph P).symm (adj_of_mem_edges _ (hS (hmem_of_ne _ (by simp [K]) (hneP (Or.inr h23'))))),
          adj_of_mem_edges _ (hS (hmem_of_ne _ (by simp [K]) (hneP (Or.inl h12'.symm)))),
          fun e he => ⟨by have := hSC e he; rw [h4eq v0 v2 v1 v3 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)] at this; exact this,
            hno_em v1 v3 h13 rfl e he⟩⟩
      · exact ⟨v0, v1, v2, v3, h01', h02', h03', h12', h13', h23',
          h4eq _ _ _ _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
          adj_of_mem_edges _ (hS (hmem_of_ne _ (by simp [K]) (hneP (Or.inl h02')))),
          adj_of_mem_edges _ (hS (hmem_of_ne _ (by simp [K]) (hneP (Or.inl h02')))),
          adj_of_mem_edges _ (hS (hmem_of_ne _ (by simp [K]) (hneP (Or.inl h02')))),
          adj_of_mem_edges _ (hS (hmem_of_ne _ (by simp [K]) (hneP (Or.inl h12')))),
          adj_of_mem_edges _ (hS (hmem_of_ne _ (by simp [K]) (hneP (Or.inl h12')))),
          fun e he => ⟨by have := hSC e he; rw [h4eq v0 v1 v2 v3 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)] at this; exact this,
            hno_em v2 v3 h23 rfl e he⟩⟩
    obtain ⟨u, w, x, y, huw, hux, huy, hwx, hwy, hxy, hC4eq, euw, eux, euy, ewx, ewy, hSprop⟩ := hstar
    let b : PresV P → Bool := fun v =>
      if v = w then decide (isZEdge P u w)
      else if v = x then decide (isZEdge P u x)
      else if v = y then decide (isZEdge P u y)
      else false
    have hbu : b u = false := by simp [b, huw, hux, huy]
    have hbw : b w = decide (isZEdge P u w) := by simp [b]
    have hbx : b x = decide (isZEdge P u x) := by simp [b, hwx.symm]
    have hby : b y = decide (isZEdge P u y) := by simp [b, hwy.symm, hxy.symm]
    have hu_nt : ∀ r, u ≠ .tip r := fun r h => hnotip r (hC4eq ▸ h ▸ by simp)
    have hw_nt : ∀ r, w ≠ .tip r := fun r h => hnotip r (hC4eq ▸ h ▸ by simp)
    have hx_nt : ∀ r, x ≠ .tip r := fun r h => hnotip r (hC4eq ▸ h ▸ by simp)
    have hy_nt : ∀ r, y ≠ .tip r := fun r h => hnotip r (hC4eq ▸ h ▸ by simp)
    have hb_uw : (b u ≠ b w) ↔ isZEdge P u w := by rw [hbu, hbw]; by_cases h : isZEdge P u w <;> simp [h]
    have hb_ux : (b u ≠ b x) ↔ isZEdge P u x := by rw [hbu, hbx]; by_cases h : isZEdge P u x <;> simp [h]
    have hb_uy : (b u ≠ b y) ↔ isZEdge P u y := by rw [hbu, hby]; by_cases h : isZEdge P u y <;> simp [h]
    have hb_wx : (b w ≠ b x) ↔ isZEdge P w x := by
      have := isZEdge_triangle_even P ((presGraph P).symm eux) euw ewx hx_nt hu_nt hw_nt b
        (by rw [ne_comm]; exact hb_ux.trans ⟨isZEdge_symm, isZEdge_symm⟩) hb_uw
      exact this
    have hb_wy : (b w ≠ b y) ↔ isZEdge P w y := by
      have := isZEdge_triangle_even P ((presGraph P).symm euy) euw ewy hy_nt hu_nt hw_nt b
        (by rw [ne_comm]; exact hb_uy.trans ⟨isZEdge_symm, isZEdge_symm⟩) hb_uw
      exact this
    refine ⟨b, fun e he => ?_⟩
    obtain ⟨⟨h1, h2⟩, hnoxy⟩ := hSprop e he
    have hne : e.1 ≠ e.2 := ne_of_lt (lt_of_mem_edges (presGraph P) (hS he))
    simp only [mem_insert, mem_singleton] at h1 h2
    rcases e with ⟨p, q'⟩; dsimp only at h1 h2 hne hnoxy ⊢
    rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl | rfl
    all_goals try exact False.elim (hne rfl)
    all_goals try exact False.elim (hnoxy (Or.inl ⟨rfl, rfl⟩))
    all_goals try exact False.elim (hnoxy (Or.inr ⟨rfl, rfl⟩))
    · exact hb_uw
    · exact hb_ux
    · exact hb_uy
    · rw [ne_comm]; exact hb_uw.trans ⟨isZEdge_symm, isZEdge_symm⟩
    · exact hb_wx
    · exact hb_wy
    · rw [ne_comm]; exact hb_ux.trans ⟨isZEdge_symm, isZEdge_symm⟩
    · rw [ne_comm]; exact hb_wx.trans ⟨isZEdge_symm, isZEdge_symm⟩
    · rw [ne_comm]; exact hb_uy.trans ⟨isZEdge_symm, isZEdge_symm⟩
    · rw [ne_comm]; exact hb_wy.trans ⟨isZEdge_symm, isZEdge_symm⟩
  -- Rule out `C₀.card = 3` (a single non-tip triangle has a coboundary!)
  by_cases hC3 : C₀.card = 3
  · exfalso
    have h2 := two_mul_compEdges_le (presGraph P) hA hC₀
    rw [hC3] at h2
    have hce3 : (compEdges A C₀).card = 3 := by omega
    obtain ⟨u, v, w, huv, hvw, hC3eq⟩ := finset_card_three_ordered hC3
    have hsub_tri : compEdges A C₀ ⊆ triOf u v w := by
      intro e he
      obtain ⟨h1, h2'⟩ := compEdges_both_mem hC₀ he; rw [hC3eq] at h1 h2'
      have hlt := lt_of_mem_edges (presGraph P) (hA (mem_filter.mp he).1)
      simp only [mem_insert, mem_singleton] at h1 h2'; simp only [triOf, mem_insert, mem_singleton]
      rcases e with ⟨a, b⟩; dsimp only at h1 h2' hlt
      rcases h1 with rfl | rfl | rfl <;> rcases h2' with rfl | rfl | rfl
      · exact False.elim (lt_irrefl _ hlt)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr rfl)
      · exact False.elim (lt_asymm huv hlt)
      · exact False.elim (lt_irrefl _ hlt)
      · exact Or.inr (Or.inl rfl)
      · exact False.elim (lt_asymm (lt_trans huv hvw) hlt)
      · exact False.elim (lt_asymm hvw hlt)
      · exact False.elim (lt_irrefl _ hlt)
    have hne1 : (u, v) ≠ (v, w) := fun h => ne_of_lt huv (Prod.mk.inj h).1
    have hne2 : (u, v) ≠ (u, w) := fun h => ne_of_lt hvw (Prod.mk.inj h).2
    have hne3 : (v, w) ≠ (u, w) := fun h => ne_of_lt huv (Prod.mk.inj h).1.symm
    have htri_c : (triOf u v w).card = 3 := by
      unfold triOf; rw [card_insert_of_notMem (by simp [hne1, hne2]), card_insert_of_notMem (by simp [hne3]), card_singleton]
    have hce_eq : compEdges A C₀ = triOf u v w := Finset.eq_of_subset_of_card_le hsub_tri (by omega)
    have hm1 : (u, v) ∈ compEdges A C₀ := hce_eq.symm ▸ by simp [triOf]
    have hm2 : (v, w) ∈ compEdges A C₀ := hce_eq.symm ▸ by simp [triOf]
    have hm3 : (u, w) ∈ compEdges A C₀ := hce_eq.symm ▸ by simp [triOf]
    have e1 : (presGraph P).adj u v := adj_of_mem_edges _ (hA (mem_filter.mp hm1).1)
    have e2 : (presGraph P).adj v w := adj_of_mem_edges _ (hA (mem_filter.mp hm2).1)
    have e3 : (presGraph P).adj w u := (presGraph P).symm (adj_of_mem_edges _ (hA (mem_filter.mp hm3).1))
    let b : PresV P → Bool := fun x =>
      if x = v then decide (isZEdge P u v) else if x = w then xor (decide (isZEdge P u v)) (decide (isZEdge P v w)) else false
    have hbu : b u = false := by simp [b, ne_of_lt huv, ne_of_lt (lt_trans huv hvw)]
    have hbv : b v = decide (isZEdge P u v) := by simp [b]
    have hbw : b w = xor (decide (isZEdge P u v)) (decide (isZEdge P v w)) := by simp [b, ne_of_gt hvw]
    have hb1 : (b u ≠ b v) ↔ isZEdge P u v := by rw [hbu, hbv]; by_cases h : isZEdge P u v <;> simp [h]
    have hb2 : (b v ≠ b w) ↔ isZEdge P v w := by
      rw [hbv, hbw]; by_cases h1' : isZEdge P u v <;> by_cases h2' : isZEdge P v w <;> simp [h1', h2']
    have hb3 : (b u ≠ b w) ↔ isZEdge P u w := by
      have := isZEdge_triangle_even P e1 e2 e3
        (fun r h => hnotip r (hC3eq ▸ h ▸ by simp))
        (fun r h => hnotip r (hC3eq ▸ h ▸ by simp))
        (fun r h => hnotip r (hC3eq ▸ h ▸ by simp)) b hb1 hb2
      rw [ne_comm]; exact this.trans ⟨isZEdge_symm, isZEdge_symm⟩
    apply hnot_cob
    refine ⟨b, fun e he => ?_⟩
    rw [hce_eq] at he; simp only [triOf, mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact hb1
    · exact hb2
    · exact hb3
  -- Hence `C₀.card = 4`, `rank A = 3`, every other component has card 1, and `compEdges A C₀ = A`!
  have hC4 : C₀.card = 4 := by omega
  have hrk_eq3 : rank A = 3 := by
    have h1 : C₀.card - 1 ≤ rank A := by
      rw [rank_eq_sum]
      exact Finset.single_le_sum (f := fun X : Finset (PresV P) => X.card - 1) (fun _ _ => Nat.zero_le _) hC₀
    omega
  have hother : ∀ C ∈ comps A, C ≠ C₀ → C.card = 1 := by
    intro C hC hne
    have hsum : (C₀.card - 1) + ∑ X ∈ (comps A).erase C₀, (X.card - 1) = 3 := by
      rw [Finset.add_sum_erase (comps A) (fun X : Finset (PresV P) => X.card - 1) hC₀, ← rank_eq_sum, hrk_eq3]
    have hle : C.card - 1 ≤ ∑ X ∈ (comps A).erase C₀, (X.card - 1) :=
      Finset.single_le_sum (f := fun X : Finset (PresV P) => X.card - 1) (fun _ _ => Nat.zero_le _)
        (mem_erase.mpr ⟨hne, hC⟩)
    have h1 := comps_nonempty hC; omega
  have hce_eq_A : compEdges A C₀ = A := by
    apply Finset.Subset.antisymm (filter_subset _ _)
    intro e he; refine mem_filter.mpr ⟨he, ?_⟩
    have hC1 : compOf A e.1 ∈ comps A := mem_image_of_mem _ (mem_univ e.1)
    by_cases heq : compOf A e.1 = C₀
    · exact heq ▸ mem_compOf_self A e.1
    · exfalso
      have hc1 := hother _ hC1 heq
      have h1 : e.1 ∈ compOf A e.1 := mem_compOf_self A e.1
      have h2 : e.2 ∈ compOf A e.1 := mem_compOf_iff.mpr (.single (Or.inl he))
      have hne : e.1 ≠ e.2 := ne_of_lt (lt_of_mem_edges (presGraph P) (hA he))
      have hs : ({e.1, e.2} : Finset (PresV P)) ⊆ compOf A e.1 := by
        intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
      have := (card_pair hne) ▸ card_le_card hs; omega
  -- `A.card` cannot be `≥ 5` (if `A.card = 5`, diamond coboundary; `≥ 6` impossible by `K₄`-free)!
  have hAcard4 : A.card = 4 := by
    by_contra hne4
    have hge5 : 5 ≤ A.card := by rw [hce_eq_A] at hnot_tree; omega
    have ⟨hA5, _⟩ := rank3_ge5_k4free (presGraph P) (canonicalCover (presGraph P) 1) (presGraph_isK4Free P) hA hrk_eq3 hge5
    obtain ⟨b, hb⟩ := hdiamond_cob A hA (fun e he => compEdges_both_mem hC₀ (hce_eq_A.symm ▸ he)) hA5 hC4
    exact hnot_cob ⟨b, fun e he => hb e (hce_eq_A ▸ he)⟩
  -- `A` cannot contain a triangle `T` (else `A = insert e T`, triangle coboundary extends along pendant `e`!)
  have hno_tri : ∀ T ∈ triangles (presGraph P), ¬ T ⊆ A := by
    intro T hT hTA
    obtain ⟨a, b, c, hab, hbc, e1, e2, e3, rfl, _, _, _⟩ := triangle_structure (presGraph P) (canonicalCover (presGraph P) 1) hT
    have hTcard : (triOf a b c).card = 3 := (mem_filter.mp hT).2.1
    have hsdiff : (A \ triOf a b c).card = 1 := by rw [card_sdiff, inter_eq_left.mpr hTA, hAcard4, hTcard]
    obtain ⟨ep, hep_eq⟩ := Finset.card_eq_one.mp hsdiff
    obtain ⟨hepA, hepnT⟩ := mem_sdiff.mp (hep_eq ▸ mem_singleton_self ep)
    have hAeq : A = insert ep (triOf a b c) := by
      ext x; simp only [mem_insert]
      constructor
      · intro hx; by_cases ht : x ∈ triOf a b c
        · exact Or.inr ht
        · left; exact mem_singleton.mp (hep_eq ▸ mem_sdiff.mpr ⟨hx, ht⟩)
      · rintro (rfl | hx); exact hepA; exact hTA hx
    have hsubC : ({a, b, c} : Finset (PresV P)) ⊆ C₀ := by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      have h1 := compEdges_both_mem hC₀ (hce_eq_A.symm ▸ hTA (by simp [triOf] : (a, b) ∈ triOf a b c))
      have h2 := compEdges_both_mem hC₀ (hce_eq_A.symm ▸ hTA (by simp [triOf] : (b, c) ∈ triOf a b c))
      rcases hz with rfl | rfl | rfl; exact h1.1; exact h1.2; exact h2.2
    -- `ep` cannot have both endpoints in `{a, b, c}` (else `ep ∈ triOf a b c` since ordered!)
    have hnot_both : ¬ (ep.1 ∈ ({a, b, c} : Finset (PresV P)) ∧ ep.2 ∈ ({a, b, c} : Finset (PresV P))) := by
      rintro ⟨h1, h2⟩
      have hlt := lt_of_mem_edges (presGraph P) (hA hepA)
      simp only [mem_insert, mem_singleton] at h1 h2
      rcases ep with ⟨p, q'⟩; dsimp only at h1 h2 hlt
      apply hepnT; simp only [triOf, mem_insert, mem_singleton]
      rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl
      · exact False.elim (lt_irrefl _ hlt)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr rfl)
      · exact False.elim (lt_asymm hab hlt)
      · exact False.elim (lt_irrefl _ hlt)
      · exact Or.inr (Or.inl rfl)
      · exact False.elim (lt_asymm (lt_trans hab hbc) hlt)
      · exact False.elim (lt_asymm hbc hlt)
      · exact False.elim (lt_irrefl _ hlt)
    let b0 : PresV P → Bool := fun x =>
      if x = b then decide (isZEdge P a b) else if x = c then xor (decide (isZEdge P a b)) (decide (isZEdge P b c)) else false
    have hba : b0 a = false := by simp [b0, ne_of_lt hab, ne_of_lt (lt_trans hab hbc)]
    have hbb : b0 b = decide (isZEdge P a b) := by simp [b0]
    have hbc' : b0 c = xor (decide (isZEdge P a b)) (decide (isZEdge P b c)) := by simp [b0, ne_of_gt hbc]
    have hb1 : (b0 a ≠ b0 b) ↔ isZEdge P a b := by rw [hba, hbb]; by_cases h : isZEdge P a b <;> simp [h]
    have hb2 : (b0 b ≠ b0 c) ↔ isZEdge P b c := by
      rw [hbb, hbc']; by_cases h1' : isZEdge P a b <;> by_cases h2' : isZEdge P b c <;> simp [h1', h2']
    have hb3 : (b0 a ≠ b0 c) ↔ isZEdge P a c := by
      have := isZEdge_triangle_even P e1 e2 ((presGraph P).symm e3)
        (fun r h => hnotip r (hsubC (by simp) |> fun hm => h ▸ hm))
        (fun r h => hnotip r (hsubC (by simp) |> fun hm => h ▸ hm))
        (fun r h => hnotip r (hsubC (by simp) |> fun hm => h ▸ hm)) b0 hb1 hb2
      rw [ne_comm]; exact this.trans ⟨isZEdge_symm, isZEdge_symm⟩
    -- Modify `b0` at whichever endpoint of `ep` is NOT in `{a, b, c}`!
    by_cases hp1 : ep.1 ∈ ({a, b, c} : Finset (PresV P))
    · have hp2 : ep.2 ∉ ({a, b, c} : Finset (PresV P)) := fun h => hnot_both ⟨hp1, h⟩
      let b1 : PresV P → Bool := fun x => if x = ep.2 then xor (b0 ep.1) (decide (isZEdge P ep.1 ep.2)) else b0 x
      have hb1_on : ∀ x ∈ ({a, b, c} : Finset (PresV P)), b1 x = b0 x := fun x hx => by
        have hne : x ≠ ep.2 := fun h => hp2 (h ▸ hx); simp [b1, hne]
      apply hnot_cob; refine ⟨b1, fun e he => ?_⟩
      rw [hce_eq_A, hAeq] at he; rcases mem_insert.mp he with heq | heT
      · rw [heq]
        have hne12 : ep.1 ≠ ep.2 := ne_of_lt (lt_of_mem_edges (presGraph P) (hA hepA))
        rw [hb1_on ep.1 hp1]; simp only [b1, ↓reduceIte]
        by_cases hz : isZEdge P ep.1 ep.2 <;> cases h : b0 ep.1 <;> simp [hz]
      · simp only [triOf, mem_insert, mem_singleton] at heT
        rcases heT with rfl | rfl | rfl
        · rw [hb1_on a (by simp), hb1_on b (by simp)]; exact hb1
        · rw [hb1_on b (by simp), hb1_on c (by simp)]; exact hb2
        · rw [hb1_on a (by simp), hb1_on c (by simp)]; exact hb3
    · let b1 : PresV P → Bool := fun x => if x = ep.1 then xor (b0 ep.2) (decide (isZEdge P ep.1 ep.2)) else b0 x
      have hb1_on : ∀ x ∈ ({a, b, c} : Finset (PresV P)), b1 x = b0 x := fun x hx => by
        have hne : x ≠ ep.1 := fun h => hp1 (h ▸ hx); simp [b1, hne]
      apply hnot_cob; refine ⟨b1, fun e he => ?_⟩
      rw [hce_eq_A, hAeq] at he; rcases mem_insert.mp he with heq | heT
      · rw [heq]
        have hne12 : ep.2 ≠ ep.1 := (ne_of_lt (lt_of_mem_edges (presGraph P) (hA hepA))).symm
        simp only [b1, hne12, ↓reduceIte]
        by_cases hz : isZEdge P ep.1 ep.2 <;> cases h : b0 ep.2 <;> simp [hz]
      · simp only [triOf, mem_insert, mem_singleton] at heT
        rcases heT with rfl | rfl | rfl
        · rw [hb1_on a (by simp), hb1_on b (by simp)]; exact hb1
        · rw [hb1_on b (by simp), hb1_on c (by simp)]; exact hb2
        · rw [hb1_on a (by simp), hb1_on c (by simp)]; exact hb3
  -- `A` cannot have a chord `ec` in `presGraph P` (else `insert ec A` is a 5-edge diamond on `C₀`!)
  have hno_ch : ¬ hasChord (presGraph P) A := by
    rintro ⟨ec, hecE, hecnA, hreach⟩
    have hsub' : insert ec A ⊆ edges (presGraph P) := insert_subset_iff.mpr ⟨hecE, hA⟩
    have hcard' : (insert ec A).card = 5 := by rw [card_insert_of_notMem hecnA, hAcard4]
    have hboth : ec.1 ∈ C₀ ∧ ec.2 ∈ C₀ := by
      have hC1 : compOf A ec.1 ∈ comps A := mem_image_of_mem _ (mem_univ ec.1)
      by_cases heq : compOf A ec.1 = C₀
      · exact ⟨heq ▸ mem_compOf_self A ec.1, heq ▸ mem_compOf_iff.mpr hreach⟩
      · exfalso
        have hc1 := hother _ hC1 heq
        have h1 : ec.1 ∈ compOf A ec.1 := mem_compOf_self A ec.1
        have h2 : ec.2 ∈ compOf A ec.1 := mem_compOf_iff.mpr hreach
        have hne : ec.1 ≠ ec.2 := ne_of_lt (lt_of_mem_edges (presGraph P) hecE)
        have hs : ({ec.1, ec.2} : Finset (PresV P)) ⊆ compOf A ec.1 := by
          intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
        have := (card_pair hne) ▸ card_le_card hs; omega
    obtain ⟨b, hb⟩ := hdiamond_cob (insert ec A) hsub' (fun e he => by
      rcases mem_insert.mp he with rfl | heA
      · exact hboth
      · exact compEdges_both_mem hC₀ (hce_eq_A.symm ▸ heA)) hcard' hC4
    exact hnot_cob ⟨b, fun e he => hb e (mem_insert_of_mem (hce_eq_A ▸ he))⟩
  have hsq : A ∈ chordlessSquares (presGraph P) :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr hA, hAcard4, hrk_eq3, hno_tri⟩, hno_ch⟩
  exact mem_singleton.mp (presGraph_chordlessSquares_subset P hsq)

/-- `zSquare P` has `rank = 3`, `¬ isZTriv P (zSquare P)`, and exact count `N = (q - moved (ρ none)) * q^(n-4)`! -/
lemma zSquare_props (P : MarkedPres) {q : ℕ}
    {ρ : GenSym P.numLong → Equiv.Perm (Lab q)} (hρ : IsAction P ρ)
    (hinv : ρ none * ρ none = 1) :
    rank (zSquare P) = 3 ∧
    ¬ isZTriv P (zSquare P) ∧
    N (presGraph P) (coverOfAction P ρ) (zSquare P) =
      (q - moved (ρ none)) * q ^ (Fintype.card (PresV P) - 4) := by
  let v0 : PresV P := .bouq .base
  let v1 : PresV P := .bouq (.zNode ⟨0, by omega⟩)
  let v2 : PresV P := .bouq (.zNode ⟨1, by omega⟩)
  let v3 : PresV P := .bouq (.zNode ⟨2, by omega⟩)
  have hcomp : ∀ v : PresV P, compOf (zSquare P) v =
      if v = v0 ∨ v = v1 ∨ v = v2 ∨ v = v3 then {v0, v1, v2, v3} else {v} := by
    have hadj_ord : ∀ a b : PresV P, ordEdge a b ∈ zSquare P → adjA (zSquare P) a b := by
      intro a b h; unfold ordEdge at h; split_ifs at h
      · exact Or.inl h
      · exact Or.inr h
    have r01 : reachA (zSquare P) v0 v1 := .single (hadj_ord v0 v1 (by simp [zSquare, v0, v1]))
    have r12 : reachA (zSquare P) v1 v2 := .single (hadj_ord v1 v2 (by simp [zSquare, v1, v2]))
    have r23 : reachA (zSquare P) v2 v3 := .single (hadj_ord v2 v3 (by simp [zSquare, v2, v3]))
    have r02 := r01.trans r12; have r03 := r02.trans r23; have r13 := r12.trans r23
    have hstep : ∀ x y, adjA (zSquare P) x y →
        (x = v0 ∨ x = v1 ∨ x = v2 ∨ x = v3) ∧ (y = v0 ∨ y = v1 ∨ y = v2 ∨ y = v3) := by
      intro x y hxy
      have hpair : ∀ a b, (a, b) ∈ zSquare P →
          (a = v0 ∨ a = v1 ∨ a = v2 ∨ a = v3) ∧ (b = v0 ∨ b = v1 ∨ b = v2 ∨ b = v3) := by
        intro a b h; simp only [zSquare, mem_insert, mem_singleton] at h
        rcases h with h | h | h | h <;> unfold ordEdge at h <;> split_ifs at h <;>
          rcases Prod.mk.inj h with ⟨rfl, rfl⟩ <;> simp [v0, v1, v2, v3]
      rcases hxy with h | h
      · exact hpair x y h
      · exact (hpair y x h).symm
    intro v
    by_cases hv : v = v0 ∨ v = v1 ∨ v = v2 ∨ v = v3
    · simp only [hv, ↓reduceIte]
      ext w; simp only [mem_compOf_iff, mem_insert, mem_singleton]
      constructor
      · intro hr; unfold reachA at hr; induction hr with
        | refl => exact hv
        | tail _ hs _ => exact (hstep _ _ hs).2
      · intro hw
        rcases hv with rfl | rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl | rfl
        · exact .refl
        · exact r01
        · exact r02
        · exact r03
        · exact reachA_symm r01
        · exact .refl
        · exact r12
        · exact r13
        · exact reachA_symm r02
        · exact reachA_symm r12
        · exact .refl
        · exact r23
        · exact reachA_symm r03
        · exact reachA_symm r13
        · exact reachA_symm r23
        · exact .refl
    · simp only [hv, ↓reduceIte]
      ext w; simp only [mem_compOf_iff, mem_singleton]
      constructor
      · intro hr; unfold reachA at hr; rcases Relation.ReflTransGen.cases_head hr with rfl | ⟨_, hs, _⟩
        · rfl
        · exact False.elim (hv (hstep _ _ hs).1)
      · rintro rfl; exact .refl
  have hC0_mem : ({v0, v1, v2, v3} : Finset (PresV P)) ∈ comps (zSquare P) :=
    mem_image.mpr ⟨v0, mem_univ v0, by simp [hcomp]⟩
  have hC0_card : ({v0, v1, v2, v3} : Finset (PresV P)).card = 4 := by
    rw [card_insert_of_notMem (by simp [v0, v1, v2, v3]),
        card_insert_of_notMem (by simp [v1, v2, v3]),
        card_insert_of_notMem (by simp [v2, v3]), card_singleton]
  have hother : ∀ C ∈ comps (zSquare P), C ≠ {v0, v1, v2, v3} → C.card = 1 := by
    intro C hC hne
    obtain ⟨v, _, rfl⟩ := mem_image.mp hC
    rw [hcomp] at hne ⊢
    by_cases hv : v = v0 ∨ v = v1 ∨ v = v2 ∨ v = v3
    · simp [hv] at hne
    · simp [hv]
  have hrk3 : rank (zSquare P) = 3 := by
    rw [rank_eq_sum, ← Finset.add_sum_erase (comps (zSquare P)) (fun X => X.card - 1) hC0_mem, hC0_card]
    have hzero : ∑ C ∈ (comps (zSquare P)).erase {v0, v1, v2, v3}, (C.card - 1) = 0 :=
      Finset.sum_eq_zero (fun C hC => by have := hother C (mem_of_mem_erase hC) (ne_of_mem_erase hC); omega)
    omega
  have hnot_triv_C0 : ¬ isZTrivComp P (zSquare P) {v0, v1, v2, v3} := by
    rintro (⟨r, hr⟩ | ⟨b, hb⟩)
    · simp [v0, v1, v2, v3] at hr
    · have hmem : ∀ a b' : PresV P, a ∈ ({v0, v1, v2, v3} : Finset _) → b' ∈ ({v0, v1, v2, v3} : Finset _) →
          ordEdge a b' ∈ zSquare P → ((b a ≠ b b') ↔ isZEdge P a b') := by
        intro a b' ha hb' hord
        unfold ordEdge at hord
        split_ifs at hord
        · exact hb (a, b') (mem_filter.mpr ⟨hord, ha⟩)
        · have := hb (b', a) (mem_filter.mpr ⟨hord, hb'⟩)
          rw [ne_comm] at this
          exact this.trans ⟨isZEdge_symm, isZEdge_symm⟩
      have h01 := hmem v0 v1 (by simp) (by simp) (by simp [zSquare, v0, v1])
      have h12 := hmem v1 v2 (by simp) (by simp) (by simp [zSquare, v1, v2])
      have h23 := hmem v2 v3 (by simp) (by simp) (by simp [zSquare, v2, v3])
      have h30 := hmem v3 v0 (by simp) (by simp) (by simp [zSquare, v3, v0])
      have nz01 : ¬ isZEdge P v0 v1 := by rintro ⟨_, _, ⟨h, _⟩ | ⟨_, h⟩⟩ <;> simp [v0, v1, presRetract] at h
      have nz12 : ¬ isZEdge P v1 v2 := by rintro ⟨_, _, ⟨h, _⟩ | ⟨h, _⟩⟩ <;> simp [v1, presRetract] at h
      have nz23 : ¬ isZEdge P v2 v3 := by rintro ⟨_, _, ⟨h, _⟩ | ⟨h, _⟩⟩ <;> simp [v2, presRetract] at h
      have yz30 : isZEdge P v3 v0 := ⟨by simp [v3], by simp [v0], Or.inl ⟨rfl, rfl⟩⟩
      have e01 : b v0 = b v1 := by by_contra h; exact nz01 (h01.mp h)
      have e12 : b v1 = b v2 := by by_contra h; exact nz12 (h12.mp h)
      have e23 : b v2 = b v3 := by by_contra h; exact nz23 (h23.mp h)
      have n30 : b v3 ≠ b v0 := h30.mpr yz30
      exact n30 (e23.symm.trans (e12.symm.trans e01.symm))
  refine ⟨hrk3, fun h => hnot_triv_C0 (h {v0, v1, v2, v3} hC0_mem), ?_⟩
  rw [N_eq_prod_compN, ← Finset.mul_prod_erase _ _ hC0_mem,
      (compN_le5_of_involution P hρ hinv (zSquare_sub_edges P) hC0_mem (by omega)).2 hnot_triv_C0]
  have hprod : ∏ C ∈ (comps (zSquare P)).erase {v0, v1, v2, v3},
      compN (presGraph P) (coverOfAction P ρ) (zSquare P) C = q ^ (Fintype.card (PresV P) - 4) := by
    have hcongr : ∏ C ∈ (comps (zSquare P)).erase {v0, v1, v2, v3},
        compN (presGraph P) (coverOfAction P ρ) (zSquare P) C =
        ∏ _C ∈ (comps (zSquare P)).erase {v0, v1, v2, v3}, q := by
      apply Finset.prod_congr rfl
      intro C hC
      exact compN_card_one (presGraph P) (coverOfAction P ρ) (zSquare_sub_edges P)
        (mem_of_mem_erase hC) (hother C (mem_of_mem_erase hC) (ne_of_mem_erase hC))
    rw [hcongr, Finset.prod_const, card_erase_of_mem hC0_mem]
    have hle := comps_card_le (zSquare P)
    have hpos : 1 ≤ (comps (zSquare P)).card := Finset.card_pos.mpr ⟨_, hC0_mem⟩
    unfold rank at hrk3
    congr 1; omega
  rw [hprod]

/-- **Main Theorem of Section 3 (Eq. (3) for ANY `MarkedPres`):**
Whenever `5 ≤ Fintype.card (PresV P)`, `1 ≤ q`, `σ = coverOfAction P ρ` with `IsAction P ρ` and
`ρ none * ρ none = 1`, setting `f := q - moved (ρ none)` gives:
  `|(dpCount σ : ℝ) - ((basePoly (presGraph P) (isZTriv P)).eval q + f * q^(n-4))| ≤ 2^|E| * (f + 1) * q^(n-5)`. -/
theorem flat_rank4_of_involution (P : MarkedPres) (hn5 : 5 ≤ Fintype.card (PresV P))
    {q : ℕ} (hq1 : 1 ≤ q) {ρ : GenSym P.numLong → Equiv.Perm (Lab q)}
    (hρ : IsAction P ρ) (hinv : ρ none * ρ none = 1) :
    |(dpCount (coverOfAction P ρ) : ℝ) -
      ((basePoly (presGraph P) (isZTriv P)).eval (q : ℝ) +
       ((q - moved (ρ none) : ℕ) : ℝ) * (q : ℝ) ^ (Fintype.card (PresV P) - 4))| ≤
      (2 ^ (edges (presGraph P)).card : ℝ) * (((q - moved (ρ none) : ℕ) : ℝ) + 1) *
        (q : ℝ) ^ (Fintype.card (PresV P) - 5) := by
  obtain ⟨hz_rk, hz_nt, hz_N⟩ := zSquare_props P hρ hinv
  refine flat_rank4_estimate (presGraph P) hn5 hq1 (isZTriv P) (zSquare P)
    (zSquare_sub_edges P) (zSquare_card P) hz_rk hz_nt (coverOfAction P ρ) (q - moved (ρ none))
    ?_ ?_ hz_N ?_
  · -- `rank A ≤ 4` and `isZTriv P A` ⇒ `N = q ^ (n - rank A)`
    intro A hA hr4 htriv
    rw [N_eq_prod_compN]
    have hcongr : ∏ C ∈ comps A, compN (presGraph P) (coverOfAction P ρ) A C = ∏ _C ∈ comps A, q := by
      apply Finset.prod_congr rfl
      intro C hC
      have hC5 : C.card ≤ 5 := by
        have h1 : C.card - 1 ≤ rank A := by
          rw [rank_eq_sum]
          exact Finset.single_le_sum (f := fun X : Finset (PresV P) => X.card - 1) (fun _ _ => Nat.zero_le _) hC
        omega
      exact (compN_le5_of_involution P hρ hinv hA hC hC5).1 (htriv C hC)
    rw [hcongr, Finset.prod_const]
    have := comps_card_le A; unfold rank; congr 1; omega
  · -- `rank A ≤ 3` and `¬ isZTriv P A` ⇒ `A = zSquare P`
    intro A hA hr3 hnt
    exact rank_le3_not_isZTriv_eq_zSquare P hA hr3 hnt
  · -- `rank A = 4` and `¬ isZTriv P A` ⇒ `N ≤ f * q ^ (n - 5)`
    intro A hA hr4 hnt
    unfold isZTriv at hnt; push Not at hnt
    obtain ⟨C₀, hC₀, hntC₀⟩ := hnt
    have hC5 : C₀.card ≤ 5 := by
      have h1 : C₀.card - 1 ≤ rank A := by
        rw [rank_eq_sum]
        exact Finset.single_le_sum (f := fun X : Finset (PresV P) => X.card - 1) (fun _ _ => Nat.zero_le _) hC₀
      omega
    rw [N_eq_prod_compN, ← Finset.mul_prod_erase _ _ hC₀,
        (compN_le5_of_involution P hρ hinv hA hC₀ hC5).2 hntC₀]
    apply Nat.mul_le_mul_left
    have hle : ∀ C ∈ (comps A).erase C₀, compN (presGraph P) (coverOfAction P ρ) A C ≤ q := by
      intro C hC
      have hCm := mem_of_mem_erase hC
      obtain ⟨r, hr⟩ := Finset.card_pos.mp (comps_nonempty hCm)
      obtain ⟨φ, hφr, hdet, _, _, _, _⟩ := exists_tree_potential (presGraph P) (coverOfAction P ρ) hA hCm r hr
      rw [compN_eq_fixSet_of_tree (presGraph P) (coverOfAction P ρ) hA hCm r hr φ hφr hdet]
      exact fixSet_card_le _
    calc ∏ C ∈ (comps A).erase C₀, compN (presGraph P) (coverOfAction P ρ) A C
        ≤ ∏ _C ∈ (comps A).erase C₀, q := Finset.prod_le_prod hle
      _ = q ^ ((comps A).erase C₀).card := Finset.prod_const q
      _ = q ^ (Fintype.card (PresV P) - 5) := by
          rw [card_erase_of_mem hC₀]
          have := comps_card_le A; have hpos : 1 ≤ (comps A).card := Finset.card_pos.mpr ⟨_, hC₀⟩
          unfold rank at hr4; congr 1; omega

/-! ## Section 4: Branch 2 — `ρ none = 1` implies every non-canonical flat cover exceeds `chromCount` -/

/-- The 7-edge bouquet 7-cycle for long generator `g : Fin P.numLong`. -/
def longCycleEdges (P : MarkedPres) (g : Fin P.numLong) : Finset (PresV P × PresV P) :=
  {ordEdge (.bouq .base) (.bouq (.longNode g ⟨0, by omega⟩)),
   ordEdge (.bouq (.longNode g ⟨0, by omega⟩)) (.bouq (.longNode g ⟨1, by omega⟩)),
   ordEdge (.bouq (.longNode g ⟨1, by omega⟩)) (.bouq (.longNode g ⟨2, by omega⟩)),
   ordEdge (.bouq (.longNode g ⟨2, by omega⟩)) (.bouq (.longNode g ⟨3, by omega⟩)),
   ordEdge (.bouq (.longNode g ⟨3, by omega⟩)) (.bouq (.longNode g ⟨4, by omega⟩)),
   ordEdge (.bouq (.longNode g ⟨4, by omega⟩)) (.bouq (.longNode g ⟨5, by omega⟩)),
   ordEdge (.bouq (.longNode g ⟨5, by omega⟩)) (.bouq .base)}

/-- Any component `C ∈ comps A` with `C.card ≤ 7` containing a tip vertex has `compN = q`
whenever `ρ none = 1` (by the cut-vertex glued-potential theorem!). -/
lemma compN_eq_q_of_tip_le7_rho_z_one (P : MarkedPres) {q : ℕ}
    {ρ : GenSym P.numLong → Equiv.Perm (Lab q)} (hρ : IsAction P ρ) (hz1 : ρ none = 1)
    {A : Finset (PresV P × PresV P)} (hA : A ⊆ edges (presGraph P))
    {C : Finset (PresV P)} (hC : C ∈ comps A) (hcard : C.card ≤ 7)
    {r0 : Fin P.numRels} (htip : .tip r0 ∈ C) :
    compN (presGraph P) (coverOfAction P ρ) A C = q := by
  by_cases hbouq : ∃ b, .bouq b ∈ C
  · obtain ⟨b0, hb0⟩ := hbouq
    -- Partition `C` by depth `0, 1, 2, 3, 4`: each depth is nonempty, so some `d* ∈ {1, 2, 3}` has card 1!
    let Cd (d : ℕ) : Finset (PresV P) := C.filter (fun v => presDepth v = d)
    have hpos_d : ∀ d ≤ 4, 1 ≤ (Cd d).card := by
      intro d hd
      obtain ⟨w, hwC, hwd⟩ := comp_exists_depth_between hA hC hb0 htip d (by simp [presDepth]) (by simp [presDepth]; exact hd)
      exact Finset.card_pos.mpr ⟨w, mem_filter.mpr ⟨hwC, hwd⟩⟩
    have hsum_d : (Cd 0).card + (Cd 1).card + (Cd 2).card + (Cd 3).card + (Cd 4).card = C.card := by
      have hbi : (Finset.range 5).biUnion Cd = C := by
        ext v; simp only [mem_biUnion, Finset.mem_range, Cd, mem_filter]
        constructor
        · rintro ⟨_, _, hv, _⟩; exact hv
        · intro hv; refine ⟨presDepth v, ?_, hv, rfl⟩
          cases v with | bouq _ => simp [presDepth] | ring _ l _ => simp [presDepth]; omega | tip _ => simp [presDepth]
      have hdisj : Set.PairwiseDisjoint (Finset.range 5 : Set ℕ) Cd := by
        intro d1 _ d2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
        intro v h1 h2; exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
      have hc := Finset.card_biUnion hdisj
      rw [hbi] at hc
      have hr5 : ∑ d ∈ Finset.range 5, (Cd d).card =
          (Cd 0).card + (Cd 1).card + (Cd 2).card + (Cd 3).card + (Cd 4).card := by
        simp [Finset.sum_range_succ]
      omega
    have h0p := hpos_d 0 (by omega); have h1p := hpos_d 1 (by omega)
    have h2p := hpos_d 2 (by omega); have h3p := hpos_d 3 (by omega); have h4p := hpos_d 4 (by omega)
    have hex_cut : ∃ d_star : ℕ, 1 ≤ d_star ∧ d_star ≤ 3 ∧ (Cd d_star).card = 1 := by
      by_cases h1 : (Cd 1).card = 1
      · exact ⟨1, by omega, by omega, h1⟩
      · by_cases h2 : (Cd 2).card = 1
        · exact ⟨2, by omega, by omega, h2⟩
        · exact ⟨3, by omega, by omega, by omega⟩
    obtain ⟨d_star, hd1, hd3, hcut_card⟩ := hex_cut
    obtain ⟨v_star, hv_star_eq⟩ := Finset.card_eq_one.mp hcut_card
    have hv_star_in : v_star ∈ Cd d_star := hv_star_eq ▸ mem_singleton_self v_star
    have hv_star_C : v_star ∈ C := (mem_filter.mp hv_star_in).1
    have hv_star_d : presDepth v_star = d_star := (mem_filter.mp hv_star_in).2
    have hcut_uniq : ∀ v ∈ C, presDepth v = d_star → v = v_star := fun v hv hd =>
      mem_singleton.mp (hv_star_eq ▸ mem_filter.mpr ⟨hv, hd⟩)
    -- `v_star` has depth `d_star ∈ {1, 2, 3}`, so `v_star = .ring r_star l_star j_star`!
    have hv_star_rel : ∃ r_star : Fin P.numRels, ∃ l j, v_star = .ring r_star l j := by
      cases hv : v_star with
      | bouq _ => rw [hv] at hv_star_d; simp [presDepth] at hv_star_d; omega
      | tip _ => rw [hv] at hv_star_d; simp [presDepth] at hv_star_d; omega
      | ring r l j => exact ⟨r, l, j, rfl⟩
    obtain ⟨r_star, l_star, j_star, hv_star_ring⟩ := hv_star_rel
    -- Every vertex `v ∈ C` with `presDepth v ≥ d_star` belongs to relator `r_star` (since every path
    -- from `v` to `v_star` in `C` last visits depth `d_star` at `v_star` without touching `bouq`!)
    have hhi_rel : ∀ v ∈ C, d_star ≤ presDepth v → v = .tip r_star ∨ ∃ l j, v = .ring r_star l j := by
      intro v hv hdv
      -- Induct along a walk from `v` to `v_star`? Better: consider the reachability relation restricted to
      -- `{w ∈ C | d_star ≤ presDepth w}`! Any path from `v` to `v_star` in `C` has a LAST vertex of depth `≤ d_star`
      -- (starting from `v`, going toward `v_star`, or reverse: from `v_star` to `v`, take the LAST vertex of depth `d_star`!).
      obtain ⟨u0, _, hu0⟩ := mem_image.mp hC
      have hreach : reachA A v_star v := by
        rw [← hu0] at hv_star_C hv
        exact (reachA_symm (mem_compOf_iff.mp hv_star_C)).trans (mem_compOf_iff.mp hv)
      -- Strong induction on `hreach` showing: if `d_star ≤ presDepth y`, then `y` belongs to `r_star`!
      have hwalk : ∀ y, Relation.ReflTransGen (adjA A) v_star y → d_star ≤ presDepth y →
          y = .tip r_star ∨ ∃ l j, y = .ring r_star l j := by
        intro y hy
        induction hy with
        | refl => intro _; exact Or.inr ⟨l_star, j_star, hv_star_ring⟩
        | @tail x z hrx hxz ih =>
          intro hdz
          have hzC : z ∈ C := by
            rw [← hu0] at hv_star_C ⊢; exact mem_compOf_iff.mpr ((mem_compOf_iff.mp hv_star_C).trans (hrx.tail hxz))
          by_cases hzeq : presDepth z = d_star
          · rw [hcut_uniq z hzC hzeq]; exact Or.inr ⟨l_star, j_star, hv_star_ring⟩
          · have hzgt : d_star < presDepth z := by omega
            have hxC : x ∈ C := by
              rw [← hu0] at hv_star_C ⊢; exact mem_compOf_iff.mpr ((mem_compOf_iff.mp hv_star_C).trans hrx)
            have hadj : (presGraph P).adj x z := by
              rcases hxz with h1 | h2
              · exact adj_of_mem_edges _ (hA h1)
              · exact (presGraph P).symm (adj_of_mem_edges _ (hA h2))
            have hdiff := presAdj_depth_diff hadj
            have hdx : d_star ≤ presDepth x := by omega
            have hnob_x : ∀ b, x ≠ .bouq b := by intro b h; rw [h] at hdx; simp [presDepth] at hdx; omega
            have hnob_z : ∀ b, z ≠ .bouq b := by intro b h; rw [h] at hdz; simp [presDepth] at hdz; omega
            exact (presAdj_same_rel_of_no_bouq hadj hnob_x hnob_z r_star).mp (ih hdx)
      exact hwalk v hreach hdv
    -- Lower half `C_lo := C.filter (fun v => presDepth v ≤ d_star)` avoids all tips AND has card `≤ 6`!
    let C_lo := C.filter (fun v => presDepth v ≤ d_star)
    have hClo_le6 : C_lo.card ≤ 6 := by
      have hdisj : Disjoint C_lo (Cd 4) := by
        rw [Finset.disjoint_left]; intro v h1 h2
        have a1 := (mem_filter.mp h1).2; have a2 := (mem_filter.mp h2).2; omega
      have hsub : C_lo ∪ Cd 4 ⊆ C := Finset.union_subset (filter_subset _ _) (filter_subset _ _)
      have hc := card_le_card hsub
      rw [card_union_of_disjoint hdisj] at hc
      omega
    let S_lo := C_lo.image presRetract
    have hmiss_lo : ∀ g : Fin P.numLong, ¬ longCycleVerts g ⊆ S_lo := by
      intro g hsub
      have h7 := card_longCycleVerts g
      have hle : (longCycleVerts g).card ≤ C_lo.card := (card_le_card hsub).trans Finset.card_image_le
      omega
    obtain ⟨ψ, hψ⟩ := exists_long_trivial_pot ρ S_lo hmiss_lo
    -- Glued potential `Φ`: `ψ ∘ presRetract` on `depth ≤ d_star`, `diskPot r_star` glued at `v_star` on `depth > d_star`!
    let cGlue : Equiv.Perm (Lab q) := (diskPot P ρ r_star v_star).symm * ψ (presRetract v_star)
    let Φ : PresV P → Equiv.Perm (Lab q) := fun v =>
      if presDepth v ≤ d_star then ψ (presRetract v) else diskPot P ρ r_star v * cGlue
    have hΦ_hi : ∀ v ∈ C, d_star ≤ presDepth v → Φ v = diskPot P ρ r_star v * cGlue := by
      intro v hv hdv
      by_cases hle : presDepth v ≤ d_star
      · have hveq : v = v_star := hcut_uniq v hv (by omega)
        subst hveq
        simp only [Φ, hle, ↓reduceIte, cGlue, ← Equiv.Perm.inv_def, mul_inv_cancel_left]
      · simp [Φ, hle]
    refine compN_eq_of_potential (presGraph P) (coverOfAction P ρ) hA hC Φ (fun e he hadj => ?_)
    obtain ⟨h1C, h2C⟩ := compEdges_both_mem hC he
    have hdiff := presAdj_depth_diff hadj
    by_cases hboth_lo : presDepth e.1 ≤ d_star ∧ presDepth e.2 ≤ d_star
    · -- Both endpoints in `C_lo`: trivialized by `ψ ∘ presRetract` (since `ρ none = 1`!)
      simp only [Φ, hboth_lo.1, hboth_lo.2, ↓reduceIte]
      have h1nt : ∀ r, e.1 ≠ .tip r := fun r h => by rw [h] at hboth_lo; simp [presDepth] at hboth_lo; omega
      have h2nt : ∀ r, e.2 ≠ .tip r := fun r h => by rw [h] at hboth_lo; simp [presDepth] at hboth_lo; omega
      have hmap : (coverOfAction P ρ).trans hadj = bouquetTrans ρ (presRetract e.1) (presRetract e.2) := by
        change coverOfActionMap P ρ e.1 e.2 = _
        cases he1 : e.1 with
        | tip r => exact False.elim (h1nt r he1)
        | bouq _ => cases he2 : e.2 with | tip r => exact False.elim (h2nt r he2) | _ => rfl
        | ring _ _ _ => cases he2 : e.2 with | tip r => exact False.elim (h2nt r he2) | _ => rfl
      rw [hmap]
      rcases presAdj_retract hadj h1nt h2nt with heq | hbadj
      · rw [heq, bouquetTrans_self, one_mul, ← Equiv.Perm.inv_def, inv_mul_cancel]
      · have h1S : presRetract e.1 ∈ S_lo := mem_image_of_mem _ (mem_filter.mpr ⟨h1C, hboth_lo.1⟩)
        have h2S : presRetract e.2 ∈ S_lo := mem_image_of_mem _ (mem_filter.mpr ⟨h2C, hboth_lo.2⟩)
        rw [hψ _ h1S _ h2S hbadj, hz1]
        split_ifs <;> rfl
    · -- At least one endpoint has depth `> d_star`, so BOTH have depth `≥ d_star`!
      have h1hi : d_star ≤ presDepth e.1 := by omega
      have h2hi : d_star ≤ presDepth e.2 := by omega
      rw [hΦ_hi e.1 h1C h1hi, hΦ_hi e.2 h2C h2hi]
      have hdisk := diskPot_trivializes_edge P hρ r_star hadj (hhi_rel e.1 h1C h1hi) (hhi_rel e.2 h2C h2hi)
      calc (diskPot P ρ r_star e.2 * cGlue).symm * ((coverOfAction P ρ).trans hadj * (diskPot P ρ r_star e.1 * cGlue))
          = cGlue.symm * (((diskPot P ρ r_star e.2).symm * ((coverOfAction P ρ).trans hadj * diskPot P ρ r_star e.1)) * cGlue) := by
            simp only [← Equiv.Perm.inv_def, mul_inv_rev, mul_assoc]
        _ = 1 := by rw [hdisk, one_mul, ← Equiv.Perm.inv_def, inv_mul_cancel]
  · push Not at hbouq
    exact compN_eq_q_of_disjoint_bouq P hρ hA hC hbouq

/-- When `ρ none = 1`, EVERY component `C` of size `≤ 6` has `compN = q`! -/
lemma compN_eq_q_of_card_le6_rho_z_one (P : MarkedPres) {q : ℕ}
    {ρ : GenSym P.numLong → Equiv.Perm (Lab q)} (hρ : IsAction P ρ) (hz1 : ρ none = 1)
    {A : Finset (PresV P × PresV P)} (hA : A ⊆ edges (presGraph P))
    {C : Finset (PresV P)} (hC : C ∈ comps A) (hcard : C.card ≤ 6) :
    compN (presGraph P) (coverOfAction P ρ) A C = q := by
  by_cases htip : ∃ r, PresV.tip r ∈ C
  · obtain ⟨r, hr⟩ := htip
    exact compN_eq_q_of_tip_le7_rho_z_one P hρ hz1 hA hC (by omega) hr
  · push Not at htip
    let S := C.image presRetract
    have hmiss : ∀ g : Fin P.numLong, ¬ longCycleVerts g ⊆ S := by
      intro g hsub
      have h7 := card_longCycleVerts g
      have hle : (longCycleVerts g).card ≤ C.card := (card_le_card hsub).trans Finset.card_image_le
      omega
    obtain ⟨ψ, hψ⟩ := exists_long_trivial_pot ρ S hmiss
    refine compN_eq_of_potential (presGraph P) (coverOfAction P ρ) hA hC (fun v => ψ (presRetract v))
      (fun e he hadj => ?_)
    obtain ⟨h1C, h2C⟩ := compEdges_both_mem hC he
    have h1nt : ∀ r, e.1 ≠ .tip r := fun r h => htip r (h ▸ h1C)
    have h2nt : ∀ r, e.2 ≠ .tip r := fun r h => htip r (h ▸ h2C)
    have hmap : (coverOfAction P ρ).trans hadj = bouquetTrans ρ (presRetract e.1) (presRetract e.2) := by
      change coverOfActionMap P ρ e.1 e.2 = _
      cases he1 : e.1 with
      | tip r => exact False.elim (h1nt r he1)
      | bouq _ => cases he2 : e.2 with | tip r => exact False.elim (h2nt r he2) | _ => rfl
      | ring _ _ _ => cases he2 : e.2 with | tip r => exact False.elim (h2nt r he2) | _ => rfl
    rw [hmap]
    rcases presAdj_retract hadj h1nt h2nt with heq | hbadj
    · rw [heq, bouquetTrans_self, one_mul, ← Equiv.Perm.inv_def, inv_mul_cancel]
    · rw [hψ _ (mem_image_of_mem _ h1C) _ (mem_image_of_mem _ h2C) hbadj, hz1]
      split_ifs <;> rfl

/-- The finset of 7-edge rank-6 subsets projecting bijectively onto some long generator 7-cycle. -/
def long7Cycles (P : MarkedPres) : Finset (Finset (PresV P × PresV P)) :=
  (edges (presGraph P)).powerset.filter (fun A =>
    A.card = 7 ∧ rank A = 6 ∧
    ∃ C ∈ comps A, C.card = 7 ∧ (∀ r, PresV.tip r ∉ C) ∧
      ∃ g : Fin P.numLong, C.image presRetract = longCycleVerts g)

/-- Helper: if `longCycleVerts g₁ = longCycleVerts g₂`, then `g₁ = g₂`. -/
lemma longCycleVerts_injective {k : ℕ} : Function.Injective (@longCycleVerts k) := by
  intro g1 g2 heq
  have hmem : BouquetV.longNode g1 ⟨0, by omega⟩ ∈ longCycleVerts g2 := heq ▸ by simp [longCycleVerts]
  simp only [longCycleVerts, mem_insert, mem_singleton] at hmem
  rcases hmem with h | h | h | h | h | h | h <;> cases h; rfl

/-- The unique long generator `g` associated to `A ∈ long7Cycles P`. -/
def long7Gen (P : MarkedPres) (A : Finset (PresV P × PresV P)) : Option (Fin P.numLong) :=
  if h : ∃ g : Fin P.numLong, ∃ C ∈ comps A, C.image presRetract = longCycleVerts g then
    some (Classical.choose h)
  else none

/-- Exact rank-6 classification when `ρ none = 1`:
1. Every `A ∈ long7Cycles P` has a unique generator `g` (`long7Gen P A = some g`) and
   `N (presGraph P) (coverOfAction P ρ) A = (q - moved (ρ (some g))) * q ^ (n - 7)`.
2. Every `A ⊆ edges (presGraph P)` with `rank A = 6` and `A ∉ long7Cycles P` has
   `N (presGraph P) (coverOfAction P ρ) A = q ^ (n - 6)`. -/
lemma rank6_branch2_classify (P : MarkedPres) {q : ℕ}
    {ρ : GenSym P.numLong → Equiv.Perm (Lab q)} (hρ : IsAction P ρ) (hz1 : ρ none = 1) :
    (∀ A ∈ long7Cycles P, ∃ g : Fin P.numLong,
      long7Gen P A = some g ∧ A.card = 7 ∧ rank A = 6 ∧
      N (presGraph P) (coverOfAction P ρ) A = (q - moved (ρ (some g))) * q ^ (Fintype.card (PresV P) - 7)) ∧
    (∀ A ⊆ edges (presGraph P), rank A = 6 → A ∉ long7Cycles P →
      N (presGraph P) (coverOfAction P ρ) A = q ^ (Fintype.card (PresV P) - 6)) := by
  -- Helper: on any 7-vertex tip-free component `C` with `C.image presRetract = longCycleVerts g`:
  -- `presRetract` is a bijection `C ≃ longCycleVerts g`, so `(compEdges A C).card ≤ 7`;
  -- if `= 6` then `compN = q`; if `= 7` then `compN = q - moved (ρ (some g))`!
  have hcomp7_long : ∀ (A : Finset (PresV P × PresV P)) (hA : A ⊆ edges (presGraph P))
      (C : Finset (PresV P)) (hC : C ∈ comps A) (hC7 : C.card = 7) (hnotip : ∀ r, PresV.tip r ∉ C)
      (g : Fin P.numLong) (himg : C.image presRetract = longCycleVerts g),
      (compEdges A C).card ≤ 7 ∧
      ((compEdges A C).card = 6 → compN (presGraph P) (coverOfAction P ρ) A C = q) ∧
      ((compEdges A C).card = 7 → compN (presGraph P) (coverOfAction P ρ) A C = q - moved (ρ (some g))) := by
    intro A hA C hC hC7 hnotip g himg
    have hinj : Set.InjOn presRetract (C : Set (PresV P)) := by
      apply Finset.injOn_of_card_image_eq
      rw [himg, card_longCycleVerts, hC7]
    -- Find the unique preimages `v_base, v_0, ..., v_5 ∈ C` of `.base, .longNode g 0, ..., .longNode g 5`!
    have hpre : ∀ b ∈ longCycleVerts g, ∃ v ∈ C, presRetract v = b := fun b hb =>
      mem_image.mp (himg.symm ▸ hb)
    obtain ⟨vb, hvbC, hvbR⟩ := hpre .base (by simp [longCycleVerts])
    obtain ⟨v0, hv0C, hv0R⟩ := hpre (.longNode g ⟨0, by omega⟩) (by simp [longCycleVerts])
    obtain ⟨v1, hv1C, hv1R⟩ := hpre (.longNode g ⟨1, by omega⟩) (by simp [longCycleVerts])
    obtain ⟨v2, hv2C, hv2R⟩ := hpre (.longNode g ⟨2, by omega⟩) (by simp [longCycleVerts])
    obtain ⟨v3, hv3C, hv3R⟩ := hpre (.longNode g ⟨3, by omega⟩) (by simp [longCycleVerts])
    obtain ⟨v4, hv4C, hv4R⟩ := hpre (.longNode g ⟨4, by omega⟩) (by simp [longCycleVerts])
    obtain ⟨v5, hv5C, hv5R⟩ := hpre (.longNode g ⟨5, by omega⟩) (by simp [longCycleVerts])
    let cycle7 : Finset (PresV P × PresV P) :=
      {ordEdge vb v0, ordEdge v0 v1, ordEdge v1 v2, ordEdge v2 v3, ordEdge v3 v4, ordEdge v4 v5, ordEdge v5 vb}
    have hce_sub : compEdges A C ⊆ cycle7 := by
      intro e he
      obtain ⟨h1C, h2C⟩ := compEdges_both_mem hC he
      have hadj := adj_of_mem_edges (presGraph P) (hA (mem_filter.mp he).1)
      have hne : e.1 ≠ e.2 := ne_of_lt (lt_of_mem_edges (presGraph P) (hA (mem_filter.mp he).1))
      have hneR : presRetract e.1 ≠ presRetract e.2 := fun h => hne (hinj h1C h2C h)
      have hbadj : bouquetAdj (presRetract e.1) (presRetract e.2) :=
        (presAdj_retract hadj (fun r h => hnotip r (h ▸ h1C)) (fun r h => hnotip r (h ▸ h2C))).resolve_left hneR
      have h1L : presRetract e.1 ∈ longCycleVerts g := himg ▸ mem_image_of_mem _ h1C
      have h2L : presRetract e.2 ∈ longCycleVerts g := himg ▸ mem_image_of_mem _ h2C
      have he_eq : e = ordEdge e.1 e.2 := by
        unfold ordEdge; simp [lt_of_mem_edges (presGraph P) (hA (mem_filter.mp he).1)]
      rw [he_eq]
      simp only [longCycleVerts, mem_insert, mem_singleton] at h1L h2L
      have hpair : ∀ x y : PresV P, x ∈ C → y ∈ C →
          bouquetAdj (presRetract x) (presRetract y) →
          (presRetract x = .base ∨ presRetract x = .longNode g ⟨0, by omega⟩ ∨
           presRetract x = .longNode g ⟨1, by omega⟩ ∨ presRetract x = .longNode g ⟨2, by omega⟩ ∨
           presRetract x = .longNode g ⟨3, by omega⟩ ∨ presRetract x = .longNode g ⟨4, by omega⟩ ∨
           presRetract x = .longNode g ⟨5, by omega⟩) →
          (presRetract y = .base ∨ presRetract y = .longNode g ⟨0, by omega⟩ ∨
           presRetract y = .longNode g ⟨1, by omega⟩ ∨ presRetract y = .longNode g ⟨2, by omega⟩ ∨
           presRetract y = .longNode g ⟨3, by omega⟩ ∨ presRetract y = .longNode g ⟨4, by omega⟩ ∨
           presRetract y = .longNode g ⟨5, by omega⟩) →
          ordEdge x y ∈ cycle7 := by
        intro x y hxC hyC ha hxR hyR
        have hx_eq : x = vb ∨ x = v0 ∨ x = v1 ∨ x = v2 ∨ x = v3 ∨ x = v4 ∨ x = v5 := by
          rcases hxR with h | h | h | h | h | h | h
          · exact Or.inl (hinj hxC hvbC (h.trans hvbR.symm))
          · exact Or.inr (Or.inl (hinj hxC hv0C (h.trans hv0R.symm)))
          · exact Or.inr (Or.inr (Or.inl (hinj hxC hv1C (h.trans hv1R.symm))))
          · exact Or.inr (Or.inr (Or.inr (Or.inl (hinj hxC hv2C (h.trans hv2R.symm)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hinj hxC hv3C (h.trans hv3R.symm))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hinj hxC hv4C (h.trans hv4R.symm)))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hinj hxC hv5C (h.trans hv5R.symm)))))))
        have hy_eq : y = vb ∨ y = v0 ∨ y = v1 ∨ y = v2 ∨ y = v3 ∨ y = v4 ∨ y = v5 := by
          rcases hyR with h | h | h | h | h | h | h
          · exact Or.inl (hinj hyC hvbC (h.trans hvbR.symm))
          · exact Or.inr (Or.inl (hinj hyC hv0C (h.trans hv0R.symm)))
          · exact Or.inr (Or.inr (Or.inl (hinj hyC hv1C (h.trans hv1R.symm))))
          · exact Or.inr (Or.inr (Or.inr (Or.inl (hinj hyC hv2C (h.trans hv2R.symm)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hinj hyC hv3C (h.trans hv3R.symm))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hinj hyC hv4C (h.trans hv4R.symm)))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hinj hyC hv5C (h.trans hv5R.symm)))))))
        rcases hx_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          rcases hy_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals try (rw [hvbR] at ha)
        all_goals try (rw [hv0R] at ha)
        all_goals try (rw [hv1R] at ha)
        all_goals try (rw [hv2R] at ha)
        all_goals try (rw [hv3R] at ha)
        all_goals try (rw [hv4R] at ha)
        all_goals try (rw [hv5R] at ha)
        all_goals try (simp [bouquetAdj, bouquetDir] at ha; done)
        all_goals try (simp [cycle7]; done)
        all_goals (rw [ordEdge_symm]; simp [cycle7])
      exact hpair e.1 e.2 h1C h2C hbadj h1L h2L
    have hcyc_le7 : cycle7.card ≤ 7 := by
      unfold cycle7
      exact (card_insert_le _ _).trans (Nat.add_le_add_right
        ((card_insert_le _ _).trans (Nat.add_le_add_right
          ((card_insert_le _ _).trans (Nat.add_le_add_right
            ((card_insert_le _ _).trans (Nat.add_le_add_right
              ((card_insert_le _ _).trans (Nat.add_le_add_right
                ((card_insert_le _ _).trans (by simp)) 1)) 1)) 1)) 1)) 1)
    refine ⟨(card_le_card hce_sub).trans hcyc_le7, ?_, ?_⟩
    · intro h6
      obtain ⟨root, hroot⟩ := Finset.card_pos.mp (comps_nonempty hC)
      obtain ⟨φ, _, _, Tspan, hTsub, hTcard, hTtriv⟩ :=
        exists_tree_potential (presGraph P) (coverOfAction P ρ) hA hC root hroot
      have hTeq : Tspan = compEdges A C := Finset.eq_of_subset_of_card_le hTsub (by omega)
      exact compN_eq_of_potential (presGraph P) (coverOfAction P ρ) hA hC φ (fun e he h => hTtriv e (hTeq ▸ he) h)
    · intro h7
      have hce_eq : compEdges A C = cycle7 := Finset.eq_of_subset_of_card_le hce_sub (by omega)
      -- Use constant potential `φ := 1` rooted at `vb`!
      -- Every edge of `cycle7` except `ordEdge v5 vb` has transport `1`!
      have htriv_path : ∀ (x y : PresV P) (hx : x ∈ C) (hy : y ∈ C), ordEdge x y ∈ compEdges A C →
          bouquetTrans ρ (presRetract x) (presRetract y) = 1 →
          ∀ col : {v : PresV P // v ∈ C} → Lab q, compMatch (presGraph P) (coverOfAction P ρ) A C col →
          col ⟨x, hx⟩ = col ⟨y, hy⟩ := by
        intro x y hx hy hm htr col hcol
        have hmap_xy : ∀ (h : (presGraph P).adj x y), (coverOfAction P ρ).trans h = 1 := by
          intro h; change coverOfActionMap P ρ x y = 1
          cases hx' : x with
          | tip r => exact False.elim (hnotip r (hx' ▸ hx))
          | bouq _ =>
            cases hy' : y with
            | tip r => exact False.elim (hnotip r (hy' ▸ hy))
            | bouq _ => dsimp only [coverOfActionMap]; rw [← hx', ← hy']; exact htr
            | ring _ _ _ => dsimp only [coverOfActionMap]; rw [← hx', ← hy']; exact htr
          | ring _ _ _ =>
            cases hy' : y with
            | tip r => exact False.elim (hnotip r (hy' ▸ hy))
            | bouq _ => dsimp only [coverOfActionMap]; rw [← hx', ← hy']; exact htr
            | ring _ _ _ => dsimp only [coverOfActionMap]; rw [← hx', ← hy']; exact htr
        unfold ordEdge at hm
        by_cases hlt : x < y
        · simp only [hlt, ↓reduceIte] at hm
          have hadj := adj_of_mem_edges (presGraph P) (hA (mem_filter.mp hm).1)
          have h1 := hcol (x, y) hm hadj hx hy
          rw [hmap_xy hadj] at h1; exact h1
        · simp only [hlt, ↓reduceIte] at hm
          have hadj := adj_of_mem_edges (presGraph P) (hA (mem_filter.mp hm).1)
          have h1 := hcol (y, x) hm hadj hy hx
          have h2 : (coverOfAction P ρ).trans hadj = 1 := by
            rw [(coverOfAction P ρ).rev ((presGraph P).symm hadj), hmap_xy ((presGraph P).symm hadj)]; rfl
          rw [h2] at h1; exact h1.symm
      have hdet : ∀ col : {v : PresV P // v ∈ C} → Lab q, compMatch (presGraph P) (coverOfAction P ρ) A C col →
          ∀ v : {v : PresV P // v ∈ C}, col v = (1 : Equiv.Perm (Lab q)) (col ⟨vb, hvbC⟩) := by
        intro col hcol ⟨v, hv⟩
        have e0 := htriv_path vb v0 hvbC hv0C (hce_eq.symm ▸ by simp [cycle7]) (by rw [hvbR, hv0R]; rfl) col hcol
        have e1 := htriv_path v0 v1 hv0C hv1C (hce_eq.symm ▸ by simp [cycle7]) (by rw [hv0R, hv1R]; rfl) col hcol
        have e2 := htriv_path v1 v2 hv1C hv2C (hce_eq.symm ▸ by simp [cycle7]) (by rw [hv1R, hv2R]; rfl) col hcol
        have e3 := htriv_path v2 v3 hv2C hv3C (hce_eq.symm ▸ by simp [cycle7]) (by rw [hv2R, hv3R]; rfl) col hcol
        have e4 := htriv_path v3 v4 hv3C hv4C (hce_eq.symm ▸ by simp [cycle7]) (by rw [hv3R, hv4R]; rfl) col hcol
        have e5 := htriv_path v4 v5 hv4C hv5C (hce_eq.symm ▸ by simp [cycle7]) (by rw [hv4R, hv5R]; rfl) col hcol
        have hvL : presRetract v ∈ longCycleVerts g := himg ▸ mem_image_of_mem _ hv
        simp only [longCycleVerts, mem_insert, mem_singleton] at hvL
        simp only [Equiv.Perm.one_apply]
        rcases hvL with h | h | h | h | h | h | h
        · have : v = vb := hinj hv hvbC (h.trans hvbR.symm); subst this; rfl
        · have : v = v0 := hinj hv hv0C (h.trans hv0R.symm); subst this; exact e0.symm
        · have : v = v1 := hinj hv hv1C (h.trans hv1R.symm); subst this; exact (e0.trans e1).symm
        · have : v = v2 := hinj hv hv2C (h.trans hv2R.symm); subst this; exact (e0.trans (e1.trans e2)).symm
        · have : v = v3 := hinj hv hv3C (h.trans hv3R.symm); subst this; exact (e0.trans (e1.trans (e2.trans e3))).symm
        · have : v = v4 := hinj hv hv4C (h.trans hv4R.symm); subst this; exact (e0.trans (e1.trans (e2.trans (e3.trans e4)))).symm
        · have : v = v5 := hinj hv hv5C (h.trans hv5R.symm); subst this; exact (e0.trans (e1.trans (e2.trans (e3.trans (e4.trans e5))))).symm
      let γ : Equiv.Perm (Lab q) := if v5 < vb then ρ (some g) else (ρ (some g)).symm
      have hmoved_γ : moved γ = moved (ρ (some g)) := by
        dsimp only [γ]; split_ifs
        · rfl
        · exact moved_symm _
      have hloop : ∀ e ∈ compEdges A C, ∀ h : (presGraph P).adj e.1 e.2,
          (1 : Equiv.Perm (Lab q)).symm * ((coverOfAction P ρ).trans h * 1) = 1 ∨
          (1 : Equiv.Perm (Lab q)).symm * ((coverOfAction P ρ).trans h * 1) = γ := by
        intro e he h
        obtain ⟨h1C, h2C⟩ := compEdges_both_mem hC he
        have hmap : (coverOfAction P ρ).trans h = bouquetTrans ρ (presRetract e.1) (presRetract e.2) := by
          change coverOfActionMap P ρ e.1 e.2 = _
          cases he1 : e.1 with
          | tip r => exact False.elim (hnotip r (he1 ▸ h1C))
          | bouq _ => cases he2 : e.2 with | tip r => exact False.elim (hnotip r (he2 ▸ h2C)) | _ => rfl
          | ring _ _ _ => cases he2 : e.2 with | tip r => exact False.elim (hnotip r (he2 ▸ h2C)) | _ => rfl
        simp only [← Equiv.Perm.inv_def, inv_one, one_mul, mul_one, hmap]
        rw [hce_eq] at he; simp only [cycle7, mem_insert, mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · left; unfold ordEdge; split_ifs <;> simp [hvbR, hv0R, bouquetTrans]
        · left; unfold ordEdge; split_ifs <;> simp [hv0R, hv1R, bouquetTrans]
        · left; unfold ordEdge; split_ifs <;> simp [hv1R, hv2R, bouquetTrans]
        · left; unfold ordEdge; split_ifs <;> simp [hv2R, hv3R, bouquetTrans]
        · left; unfold ordEdge; split_ifs <;> simp [hv3R, hv4R, bouquetTrans]
        · left; unfold ordEdge; split_ifs <;> simp [hv4R, hv5R, bouquetTrans]
        · right; unfold ordEdge γ; split_ifs <;> simp [hv5R, hvbR, bouquetTrans]
      have hex : ∃ e ∈ compEdges A C, ∃ h : (presGraph P).adj e.1 e.2,
          (1 : Equiv.Perm (Lab q)).symm * ((coverOfAction P ρ).trans h * 1) = γ := by
        have hm5b : ordEdge v5 vb ∈ compEdges A C := hce_eq.symm ▸ by simp [cycle7]
        have hadj := adj_of_mem_edges (presGraph P) (hA (mem_filter.mp hm5b).1)
        refine ⟨ordEdge v5 vb, hm5b, hadj, ?_⟩
        obtain ⟨h1C, h2C⟩ := compEdges_both_mem hC hm5b
        have hmap : (coverOfAction P ρ).trans hadj = bouquetTrans ρ (presRetract (ordEdge v5 vb).1) (presRetract (ordEdge v5 vb).2) := by
          change coverOfActionMap P ρ _ _ = _
          cases he1 : (ordEdge v5 vb).1 with
          | tip r => exact False.elim (hnotip r (he1 ▸ h1C))
          | bouq _ => cases he2 : (ordEdge v5 vb).2 with | tip r => exact False.elim (hnotip r (he2 ▸ h2C)) | _ => rfl
          | ring _ _ _ => cases he2 : (ordEdge v5 vb).2 with | tip r => exact False.elim (hnotip r (he2 ▸ h2C)) | _ => rfl
        simp only [← Equiv.Perm.inv_def, inv_one, one_mul, mul_one, hmap]
        unfold ordEdge γ; split_ifs <;> simp [hv5R, hvbR, bouquetTrans]
      rw [compN_unicyclic (presGraph P) (coverOfAction P ρ) hA hC vb hvbC (fun _ => 1) rfl hdet γ hloop hex, hmoved_γ]
  -- Now prove both parts of `rank6_branch2_classify`!
  constructor
  · intro A hA
    obtain ⟨hApow, hA7, hAr6, C₀, hC₀, hC₀7, hnotip, g, himg⟩ := mem_filter.mp hA
    have hAsub : A ⊆ edges (presGraph P) := mem_powerset.mp hApow
    have hother : ∀ C ∈ comps A, C ≠ C₀ → C.card = 1 := by
      intro C hC hne
      have hsum : (C₀.card - 1) + ∑ X ∈ (comps A).erase C₀, (X.card - 1) = 6 := by
        rw [Finset.add_sum_erase (comps A) (fun X : Finset (PresV P) => X.card - 1) hC₀, ← rank_eq_sum, hAr6]
      have hle : C.card - 1 ≤ ∑ X ∈ (comps A).erase C₀, (X.card - 1) :=
        Finset.single_le_sum (f := fun X : Finset (PresV P) => X.card - 1) (fun _ _ => Nat.zero_le _)
          (mem_erase.mpr ⟨hne, hC⟩)
      have h1 := comps_nonempty hC; omega
    have hce_eq : compEdges A C₀ = A := by
      apply Finset.Subset.antisymm (filter_subset _ _)
      intro e he; refine mem_filter.mpr ⟨he, ?_⟩
      have hC1 : compOf A e.1 ∈ comps A := mem_image_of_mem _ (mem_univ e.1)
      by_cases heq : compOf A e.1 = C₀
      · exact heq ▸ mem_compOf_self A e.1
      · exfalso
        have hc1 := hother _ hC1 heq
        have h1 : e.1 ∈ compOf A e.1 := mem_compOf_self A e.1
        have h2 : e.2 ∈ compOf A e.1 := mem_compOf_iff.mpr (.single (Or.inl he))
        have hne : e.1 ≠ e.2 := ne_of_lt (lt_of_mem_edges (presGraph P) (hAsub he))
        have hs : ({e.1, e.2} : Finset (PresV P)) ⊆ compOf A e.1 := by
          intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
        have := (card_pair hne) ▸ card_le_card hs; omega
    -- Identify `long7Gen P A = some g`
    have hgen_eq : long7Gen P A = some g := by
      have hex : ∃ g' : Fin P.numLong, ∃ C ∈ comps A, C.image presRetract = longCycleVerts g' :=
        ⟨g, C₀, hC₀, himg⟩
      unfold long7Gen; simp only [hex, ↓reduceDIte]
      congr 1
      obtain ⟨C', hC', himg'⟩ := Classical.choose_spec hex
      have hC'eq : C' = C₀ := by
        by_contra hne
        have hc1 := hother C' hC' hne
        have hle : (C'.image presRetract).card ≤ 1 := Finset.card_image_le.trans (by omega)
        rw [himg', card_longCycleVerts] at hle; omega
      rw [hC'eq, himg] at himg'
      exact longCycleVerts_injective himg'.symm
    refine ⟨g, hgen_eq, hA7, hAr6, ?_⟩
    rw [N_eq_prod_compN, ← Finset.mul_prod_erase _ _ hC₀,
        (hcomp7_long A hAsub C₀ hC₀ hC₀7 hnotip g himg).2.2 (by rw [hce_eq, hA7])]
    have hprod : ∏ C ∈ (comps A).erase C₀, compN (presGraph P) (coverOfAction P ρ) A C =
        q ^ (Fintype.card (PresV P) - 7) := by
      have hcongr : ∏ C ∈ (comps A).erase C₀, compN (presGraph P) (coverOfAction P ρ) A C =
          ∏ _C ∈ (comps A).erase C₀, q := by
        apply Finset.prod_congr rfl
        intro C hC
        exact compN_card_one (presGraph P) (coverOfAction P ρ) hAsub (mem_of_mem_erase hC)
          (hother C (mem_of_mem_erase hC) (ne_of_mem_erase hC))
      rw [hcongr, Finset.prod_const, card_erase_of_mem hC₀]
      have hle := comps_card_le A; have hpos : 1 ≤ (comps A).card := Finset.card_pos.mpr ⟨_, hC₀⟩
      unfold rank at hAr6; congr 1; omega
    rw [hprod]
  · intro A hA hAr6 hnot7
    rw [N_eq_prod_compN]
    have hcongr : ∏ C ∈ comps A, compN (presGraph P) (coverOfAction P ρ) A C = ∏ _C ∈ comps A, q := by
      apply Finset.prod_congr rfl
      intro C hC
      have hC_le7 : C.card ≤ 7 := by
        have h1 : C.card - 1 ≤ rank A := by
          rw [rank_eq_sum]
          exact Finset.single_le_sum (f := fun X : Finset (PresV P) => X.card - 1) (fun _ _ => Nat.zero_le _) hC
        omega
      by_cases hC6 : C.card ≤ 6
      · exact compN_eq_q_of_card_le6_rho_z_one P hρ hz1 hA hC hC6
      · have hC7 : C.card = 7 := by omega
        by_cases htip : ∃ r, PresV.tip r ∈ C
        · obtain ⟨r, hr⟩ := htip
          exact compN_eq_q_of_tip_le7_rho_z_one P hρ hz1 hA hC hC_le7 hr
        · push Not at htip
          by_cases hlong : ∃ g : Fin P.numLong, longCycleVerts g ⊆ C.image presRetract
          · obtain ⟨g, hg_sub⟩ := hlong
            have himg : C.image presRetract = longCycleVerts g := by
              have hle : (C.image presRetract).card ≤ 7 := Finset.card_image_le.trans (by omega)
              exact (Finset.eq_of_subset_of_card_le hg_sub (by rw [card_longCycleVerts]; exact hle)).symm
            have ⟨hle7, h6_eq, _⟩ := hcomp7_long A hA C hC hC7 htip g himg
            have hge6 := comp_card_sub_one_le_edges (presGraph P) hA hC
            -- Since `C.card = 7` and `rank A = 6`, all other comps have card 1, so `compEdges A C = A`!
            have hother : ∀ X ∈ comps A, X ≠ C → X.card = 1 := by
              intro X hX hne
              have hsum : (C.card - 1) + ∑ Y ∈ (comps A).erase C, (Y.card - 1) = 6 := by
                rw [Finset.add_sum_erase (comps A) (fun Y : Finset (PresV P) => Y.card - 1) hC, ← rank_eq_sum, hAr6]
              have hle : X.card - 1 ≤ ∑ Y ∈ (comps A).erase C, (Y.card - 1) :=
                Finset.single_le_sum (f := fun Y : Finset (PresV P) => Y.card - 1) (fun _ _ => Nat.zero_le _)
                  (mem_erase.mpr ⟨hne, hX⟩)
              have h1 := comps_nonempty hX; omega
            have hce_eq : compEdges A C = A := by
              apply Finset.Subset.antisymm (filter_subset _ _)
              intro e he; refine mem_filter.mpr ⟨he, ?_⟩
              have hC1 : compOf A e.1 ∈ comps A := mem_image_of_mem _ (mem_univ e.1)
              by_cases heq : compOf A e.1 = C
              · exact heq ▸ mem_compOf_self A e.1
              · exfalso
                have hc1 := hother _ hC1 heq
                have h1 : e.1 ∈ compOf A e.1 := mem_compOf_self A e.1
                have h2 : e.2 ∈ compOf A e.1 := mem_compOf_iff.mpr (.single (Or.inl he))
                have hne : e.1 ≠ e.2 := ne_of_lt (lt_of_mem_edges (presGraph P) (hA he))
                have hs : ({e.1, e.2} : Finset (PresV P)) ⊆ compOf A e.1 := by
                  intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
                have := (card_pair hne) ▸ card_le_card hs; omega
            have hne7 : (compEdges A C).card ≠ 7 := by
              intro h7
              apply hnot7
              exact mem_filter.mpr ⟨mem_powerset.mpr hA, hce_eq ▸ h7, hAr6, C, hC, hC7, htip, g, himg⟩
            exact h6_eq (by omega)
          · push Not at hlong
            obtain ⟨ψ, hψ⟩ := exists_long_trivial_pot ρ (C.image presRetract) hlong
            refine compN_eq_of_potential (presGraph P) (coverOfAction P ρ) hA hC (fun v => ψ (presRetract v))
              (fun e he hadj => ?_)
            obtain ⟨h1C, h2C⟩ := compEdges_both_mem hC he
            have h1nt : ∀ r, e.1 ≠ .tip r := fun r h => htip r (h ▸ h1C)
            have h2nt : ∀ r, e.2 ≠ .tip r := fun r h => htip r (h ▸ h2C)
            have hmap : (coverOfAction P ρ).trans hadj = bouquetTrans ρ (presRetract e.1) (presRetract e.2) := by
              change coverOfActionMap P ρ e.1 e.2 = _
              cases he1 : e.1 with
              | tip r => exact False.elim (h1nt r he1)
              | bouq _ => cases he2 : e.2 with | tip r => exact False.elim (h2nt r he2) | _ => rfl
              | ring _ _ _ => cases he2 : e.2 with | tip r => exact False.elim (h2nt r he2) | _ => rfl
            rw [hmap]
            rcases presAdj_retract hadj h1nt h2nt with heq | hbadj
            · rw [heq, bouquetTrans_self, one_mul, ← Equiv.Perm.inv_def, inv_mul_cancel]
            · rw [hψ _ (mem_image_of_mem _ h1C) _ (mem_image_of_mem _ h2C) hbadj, hz1]
              split_ifs <;> rfl
    rw [hcongr, Finset.prod_const]
    have := comps_card_le A; unfold rank at hAr6; congr 1; omega

/-- Every long bouquet 7-cycle `longCycleEdges P g` belongs to `long7Cycles P` with `long7Gen = some g`! -/
lemma longCycleEdges_mem_long7Cycles (P : MarkedPres) (g : Fin P.numLong) :
    longCycleEdges P g ∈ long7Cycles P ∧ long7Gen P (longCycleEdges P g) = some g := by
  let v0 : PresV P := .bouq .base
  let v1 : PresV P := .bouq (.longNode g ⟨0, by omega⟩)
  let v2 : PresV P := .bouq (.longNode g ⟨1, by omega⟩)
  let v3 : PresV P := .bouq (.longNode g ⟨2, by omega⟩)
  let v4 : PresV P := .bouq (.longNode g ⟨3, by omega⟩)
  let v5 : PresV P := .bouq (.longNode g ⟨4, by omega⟩)
  let v6 : PresV P := .bouq (.longNode g ⟨5, by omega⟩)
  let C0 : Finset (PresV P) := {v0, v1, v2, v3, v4, v5, v6}
  have hsub : longCycleEdges P g ⊆ edges (presGraph P) := by
    intro p hp; simp only [longCycleEdges, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ordEdge_mem_edges (presGraph P) (Or.inl (by simp [presDir, bouquetDir]))
  have hcard7 : (longCycleEdges P g).card = 7 := by
    have hne : ∀ {a b c d : PresV P}, ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c)) → ordEdge a b ≠ ordEdge c d :=
      ordEdge_ne_of_ne
    unfold longCycleEdges
    rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem,
        card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    all_goals simp only [mem_insert, mem_singleton, not_or]
    · exact hne (by simp)
    · exact ⟨hne (by simp), hne (by simp)⟩
    · exact ⟨hne (by simp), hne (by simp), hne (by simp)⟩
    · exact ⟨hne (by simp), hne (by simp), hne (by simp), hne (by simp)⟩
    · exact ⟨hne (by simp), hne (by simp), hne (by simp), hne (by simp), hne (by simp)⟩
    · exact ⟨hne (by simp), hne (by simp), hne (by simp), hne (by simp), hne (by simp), hne (by simp)⟩
  have hcomp : ∀ v : PresV P, compOf (longCycleEdges P g) v = if v ∈ C0 then C0 else {v} := by
    have hadj_ord : ∀ a b : PresV P, ordEdge a b ∈ longCycleEdges P g → adjA (longCycleEdges P g) a b := by
      intro a b h; unfold ordEdge at h; split_ifs at h
      · exact Or.inl h
      · exact Or.inr h
    have r01 : reachA (longCycleEdges P g) v0 v1 := .single (hadj_ord v0 v1 (by simp [longCycleEdges, v0, v1]))
    have r12 : reachA (longCycleEdges P g) v1 v2 := .single (hadj_ord v1 v2 (by simp [longCycleEdges, v1, v2]))
    have r23 : reachA (longCycleEdges P g) v2 v3 := .single (hadj_ord v2 v3 (by simp [longCycleEdges, v2, v3]))
    have r34 : reachA (longCycleEdges P g) v3 v4 := .single (hadj_ord v3 v4 (by simp [longCycleEdges, v3, v4]))
    have r45 : reachA (longCycleEdges P g) v4 v5 := .single (hadj_ord v4 v5 (by simp [longCycleEdges, v4, v5]))
    have r56 : reachA (longCycleEdges P g) v5 v6 := .single (hadj_ord v5 v6 (by simp [longCycleEdges, v5, v6]))
    have hreach_v0 : ∀ w ∈ C0, reachA (longCycleEdges P g) v0 w := by
      intro w hw; simp only [C0, mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact .refl
      · exact r01
      · exact r01.trans r12
      · exact (r01.trans r12).trans r23
      · exact ((r01.trans r12).trans r23).trans r34
      · exact (((r01.trans r12).trans r23).trans r34).trans r45
      · exact ((((r01.trans r12).trans r23).trans r34).trans r45).trans r56
    have hstep : ∀ x y, adjA (longCycleEdges P g) x y → x ∈ C0 ∧ y ∈ C0 := by
      have hord_in : ∀ {a b x y : PresV P}, a ∈ C0 → b ∈ C0 → (x, y) = ordEdge a b → x ∈ C0 ∧ y ∈ C0 := by
        intro a b x y ha hb h
        unfold ordEdge at h; split_ifs at h <;> rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        · exact ⟨ha, hb⟩
        · exact ⟨hb, ha⟩
      have hv0 : v0 ∈ C0 := by simp [C0]
      have hv1 : v1 ∈ C0 := by simp [C0]
      have hv2 : v2 ∈ C0 := by simp [C0]
      have hv3 : v3 ∈ C0 := by simp [C0]
      have hv4 : v4 ∈ C0 := by simp [C0]
      have hv5 : v5 ∈ C0 := by simp [C0]
      have hv6 : v6 ∈ C0 := by simp [C0]
      have hpair : ∀ a b, (a, b) ∈ longCycleEdges P g → a ∈ C0 ∧ b ∈ C0 := by
        intro a b h; simp only [longCycleEdges, mem_insert, mem_singleton] at h
        rcases h with h | h | h | h | h | h | h
        · exact hord_in hv0 hv1 h
        · exact hord_in hv1 hv2 h
        · exact hord_in hv2 hv3 h
        · exact hord_in hv3 hv4 h
        · exact hord_in hv4 hv5 h
        · exact hord_in hv5 hv6 h
        · exact hord_in hv6 hv0 h
      intro x y hxy
      rcases hxy with h | h; exact hpair x y h; exact (hpair y x h).symm
    intro v
    by_cases hv : v ∈ C0
    · simp only [hv, ↓reduceIte]; ext w; simp only [mem_compOf_iff]
      constructor
      · intro hr; unfold reachA at hr; induction hr with
        | refl => exact hv
        | tail _ hs _ => exact (hstep _ _ hs).2
      · intro hw; exact (reachA_symm (hreach_v0 v hv)).trans (hreach_v0 w hw)
    · simp only [hv, ↓reduceIte]; ext w; simp only [mem_compOf_iff, mem_singleton]
      constructor
      · intro hr; unfold reachA at hr; rcases Relation.ReflTransGen.cases_head hr with rfl | ⟨_, hs, _⟩
        · rfl
        · exact False.elim (hv (hstep _ _ hs).1)
      · rintro rfl; exact .refl
  have hC0_mem : C0 ∈ comps (longCycleEdges P g) := mem_image.mpr ⟨v0, mem_univ v0, by simp [hcomp, C0]⟩
  have hC0_card : C0.card = 7 := by
    unfold C0
    rw [card_insert_of_notMem (by simp [v0, v1, v2, v3, v4, v5, v6]),
        card_insert_of_notMem (by simp [v1, v2, v3, v4, v5, v6]),
        card_insert_of_notMem (by simp [v2, v3, v4, v5, v6]),
        card_insert_of_notMem (by simp [v3, v4, v5, v6]),
        card_insert_of_notMem (by simp [v4, v5, v6]),
        card_insert_of_notMem (by simp [v5, v6]), card_singleton]
  have hother : ∀ C ∈ comps (longCycleEdges P g), C ≠ C0 → C.card = 1 := by
    intro C hC hne; obtain ⟨v, _, rfl⟩ := mem_image.mp hC
    rw [hcomp] at hne ⊢
    by_cases hv : v ∈ C0
    · simp only [hv, ↓reduceIte] at hne; exact False.elim (hne rfl)
    · simp [hv]
  have hrk6 : rank (longCycleEdges P g) = 6 := by
    rw [rank_eq_sum, ← Finset.add_sum_erase (comps (longCycleEdges P g)) (fun X => X.card - 1) hC0_mem, hC0_card]
    have hz : ∑ C ∈ (comps (longCycleEdges P g)).erase C0, (C.card - 1) = 0 :=
      Finset.sum_eq_zero (fun C hC => by have := hother C (mem_of_mem_erase hC) (ne_of_mem_erase hC); omega)
    omega
  have hnotip : ∀ r, PresV.tip r ∉ C0 := by intro r h; simp [C0, v0, v1, v2, v3, v4, v5, v6] at h
  have himg : C0.image presRetract = longCycleVerts g := by
    simp [C0, longCycleVerts, v0, v1, v2, v3, v4, v5, v6, presRetract]
  have hmem : longCycleEdges P g ∈ long7Cycles P :=
    mem_filter.mpr ⟨mem_powerset.mpr hsub, hcard7, hrk6, C0, hC0_mem, hC0_card, hnotip, g, himg⟩
  refine ⟨hmem, ?_⟩
  have hex : ∃ g' : Fin P.numLong, ∃ C ∈ comps (longCycleEdges P g), C.image presRetract = longCycleVerts g' :=
    ⟨g, C0, hC0_mem, himg⟩
  unfold long7Gen; simp only [hex, ↓reduceDIte]
  congr 1
  obtain ⟨C', hC', himg'⟩ := Classical.choose_spec hex
  have hC'eq : C' = C0 := by
    by_contra hne
    have hc1 := hother C' hC' hne
    have hle : (C'.image presRetract).card ≤ 1 := Finset.card_image_le.trans (by omega)
    rw [himg', card_longCycleVerts] at hle; omega
  rw [hC'eq, himg] at himg'
  exact longCycleVerts_injective himg'.symm

/-- General bounded-moved tree potential: if every edge in `compEdges A C` moves at most `B`
colors, then `q - compN G σ A C ≤ (compEdges A C).card * (2 * C.card + 1) * B`. -/
lemma compN_sub_le_of_edge_moved_bound {V : Type*} [Fintype V] [LinearOrder V] (G : FinGraph V)
    {q : ℕ} (σ : Cover G q) {A : Finset (V × V)} (hA : A ⊆ edges G) {C : Finset V} (hC : C ∈ comps A)
    (B : ℕ) (hB : ∀ e ∈ compEdges A C, ∀ h : G.adj e.1 e.2, moved (σ.trans h) ≤ B) :
    q - compN G σ A C ≤ (compEdges A C).card * (2 * C.card + 1) * B := by
  obtain ⟨r, hr⟩ := Finset.card_pos.mp (comps_nonempty hC)
  have hgrow : ∀ k : ℕ, k ≤ C.card → 1 ≤ k →
      ∃ (S : Finset V) (φ : V → Equiv.Perm (Lab q)),
        S ⊆ C ∧ r ∈ S ∧ S.card = k ∧ φ r = 1 ∧
        (∀ v ∈ S, moved (φ v) ≤ (k - 1) * B) ∧
        (∀ x : {v : V // v ∈ C} → Lab q, compMatch G σ A C x →
          ∀ v : {v : V // v ∈ C}, v.val ∈ S → x v = φ v.val (x ⟨r, hr⟩)) := by
    intro k hk h1
    induction k with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0
        refine ⟨{r}, fun _ => 1, Finset.singleton_subset_iff.mpr hr, mem_singleton_self r,
          card_singleton r, rfl, fun _ _ => by simp [moved_one], ?_⟩
        intro x _ v hv; rw [mem_singleton] at hv
        have : v = ⟨r, hr⟩ := Subtype.ext hv; rw [this]; simp
      · obtain ⟨S, φ, hSC, hrS, hScard, hφr, hmov, hdet⟩ := ih (by omega) (by omega)
        have hcross : ∃ e ∈ compEdges A C, (e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.2 ∈ S ∧ e.1 ∉ S) := by
          have hne : (C \ S).Nonempty := Finset.card_pos.mp (by rw [card_sdiff, inter_eq_left.mpr hSC]; omega)
          obtain ⟨w, hw⟩ := hne; obtain ⟨hwC, hwS⟩ := mem_sdiff.mp hw; clear hw
          obtain ⟨u0, _, rfl⟩ := mem_image.mp hC
          have hreach : reachA A r w := (reachA_symm (mem_compOf_iff.mp hr)).trans (mem_compOf_iff.mp hwC)
          have haux : ∀ y, Relation.ReflTransGen (adjA A) r y → y ∈ compOf A u0 → y ∉ S →
              ∃ e ∈ compEdges A (compOf A u0), (e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.2 ∈ S ∧ e.1 ∉ S) := by
            intro y hy
            induction hy with
            | refl => intro _ hnr; exact False.elim (hnr hrS)
            | @tail a b hab hstep ih_r =>
              intro hbC hbnS
              have haC : a ∈ compOf A u0 := mem_compOf_iff.mpr ((mem_compOf_iff.mp hr).trans hab)
              by_cases haS : a ∈ S
              · rcases hstep with h1' | h2'
                · exact ⟨(a, b), mem_filter.mpr ⟨h1', haC⟩, Or.inl ⟨haS, hbnS⟩⟩
                · exact ⟨(b, a), mem_filter.mpr ⟨h2', hbC⟩, Or.inr ⟨haS, hbnS⟩⟩
              · exact ih_r haC haS
          exact haux w hreach hwC hwS
        obtain ⟨e, he, hdir⟩ := hcross
        obtain ⟨he1C, he2C⟩ := compEdges_both_mem hC he
        have hadj := adj_of_mem_edges G (hA (mem_filter.mp he).1)
        have heB := hB e he hadj
        rcases hdir with ⟨h1S, h2nS⟩ | ⟨h2S, h1nS⟩
        · let φ' : V → Equiv.Perm (Lab q) := fun v => if v = e.2 then σ.trans hadj * φ e.1 else φ v
          have hne_r : r ≠ e.2 := fun h => h2nS (h ▸ hrS)
          refine ⟨insert e.2 S, φ', insert_subset_iff.mpr ⟨he2C, hSC⟩, mem_insert_of_mem hrS,
            by rw [card_insert_of_notMem h2nS, hScard], by simp [φ', hne_r, hφr], ?_, ?_⟩
          · intro v hv; rcases mem_insert.mp hv with rfl | hvS
            · simp only [φ', ↓reduceIte, Nat.add_sub_cancel]
              have h1 := moved_mul_le (σ.trans hadj) (φ e.1)
              have h2 := hmov e.1 h1S
              have hmul : (m - 1) * B + B = m * B := by
                cases m with | zero => omega | succ m' => simp [Nat.succ_mul]
              omega
            · have hne : v ≠ e.2 := fun h => h2nS (h ▸ hvS)
              simp only [φ', hne, ↓reduceIte]
              exact (hmov v hvS).trans (Nat.mul_le_mul_right B (by omega))
          · intro x hx v hv; rcases mem_insert.mp hv with hveq | hvS
            · have hve : v = ⟨e.2, he2C⟩ := Subtype.ext hveq
              rw [hve]; simp only [φ', ↓reduceIte, Equiv.Perm.mul_apply]
              rw [← hdet x hx ⟨e.1, he1C⟩ h1S, hx e he hadj he1C he2C]
            · have hne : v.val ≠ e.2 := fun h => h2nS (h ▸ hvS)
              simp only [φ', hne, ↓reduceIte]; exact hdet x hx v hvS
        · let φ' : V → Equiv.Perm (Lab q) := fun v => if v = e.1 then (σ.trans hadj).symm * φ e.2 else φ v
          have hne_r : r ≠ e.1 := fun h => h1nS (h ▸ hrS)
          refine ⟨insert e.1 S, φ', insert_subset_iff.mpr ⟨he1C, hSC⟩, mem_insert_of_mem hrS,
            by rw [card_insert_of_notMem h1nS, hScard], by simp [φ', hne_r, hφr], ?_, ?_⟩
          · intro v hv; rcases mem_insert.mp hv with rfl | hvS
            · simp only [φ', ↓reduceIte, Nat.add_sub_cancel]
              have h1 := moved_mul_le (σ.trans hadj).symm (φ e.2)
              rw [moved_symm] at h1
              have h2 := hmov e.2 h2S
              have hmul : (m - 1) * B + B = m * B := by
                cases m with | zero => omega | succ m' => simp [Nat.succ_mul]
              omega
            · have hne : v ≠ e.1 := fun h => h1nS (h ▸ hvS)
              simp only [φ', hne, ↓reduceIte]
              exact (hmov v hvS).trans (Nat.mul_le_mul_right B (by omega))
          · intro x hx v hv; rcases mem_insert.mp hv with hveq | hvS
            · have hve : v = ⟨e.1, he1C⟩ := Subtype.ext hveq
              rw [hve]; simp only [φ', ↓reduceIte, Equiv.Perm.mul_apply]
              rw [← hdet x hx ⟨e.2, he2C⟩ h2S, ← hx e he hadj he1C he2C, (σ.trans hadj).symm_apply_apply]
            · have hne : v.val ≠ e.1 := fun h => h1nS (h ▸ hvS)
              simp only [φ', hne, ↓reduceIte]; exact hdet x hx v hvS
  obtain ⟨S, φ, hSC, _, hScard, hφr, hmov, hdet⟩ := hgrow C.card le_rfl (comps_nonempty hC)
  have hSeq : S = C := Finset.eq_of_subset_of_card_le hSC (by omega)
  rw [compN_eq_fixSet_of_tree G σ hA hC r hr φ hφr (fun x hx v => hdet x hx v (hSeq ▸ v.property))]
  let F := (compEdges A C).attach.image fun e =>
    (φ e.val.2).symm * (σ.trans (adj_of_mem_edges G (hA (mem_filter.mp e.property).1)) * φ e.val.1)
  have h1 := card_sub_fixSet_le_sum_moved F
  have h2 : ∑ π ∈ F, moved π ≤ F.card * ((2 * C.card + 1) * B) := by
    calc ∑ π ∈ F, moved π ≤ ∑ _π ∈ F, (2 * C.card + 1) * B := by
          apply Finset.sum_le_sum
          intro π hπ
          obtain ⟨⟨e, he⟩, _, rfl⟩ := mem_image.mp hπ
          obtain ⟨h1C, h2C⟩ := compEdges_both_mem hC he
          have hadj := adj_of_mem_edges G (hA (mem_filter.mp he).1)
          have hm1 : moved (φ e.1) ≤ C.card * B :=
            (hmov e.1 (hSeq ▸ h1C)).trans (Nat.mul_le_mul_right B (by omega))
          have hm2 : moved (φ e.2) ≤ C.card * B :=
            (hmov e.2 (hSeq ▸ h2C)).trans (Nat.mul_le_mul_right B (by omega))
          have hme : moved (σ.trans hadj) ≤ B := hB e he hadj
          have ha := moved_mul_le (φ e.2).symm (σ.trans hadj * φ e.1)
          have hb := moved_mul_le (σ.trans hadj) (φ e.1)
          rw [moved_symm] at ha
          have hmul : (2 * C.card + 1) * B = C.card * B + B + C.card * B := by ring
          dsimp only
          omega
      _ = F.card * ((2 * C.card + 1) * B) := by rw [Finset.sum_const, smul_eq_mul]
  have hFcard : F.card ≤ (compEdges A C).card := Finset.card_image_le.trans (by simp)
  calc q - (fixSet F).card ≤ F.card * ((2 * C.card + 1) * B) := h1.trans h2
    _ ≤ (compEdges A C).card * ((2 * C.card + 1) * B) := Nat.mul_le_mul_right _ hFcard
    _ = (compEdges A C).card * (2 * C.card + 1) * B := by ring

/-- **Main Theorem of Section 4 (Branch 2 for ANY `MarkedPres`):**
Suppose `8 ≤ Fintype.card (PresV P)`, `IsAction P ρ`, `ρ none = 1`, and some long generator acts
nontrivially (`∃ g, ρ (some g) ≠ 1`). Then for all sufficiently large `q` (explicit graph-only
threshold), `chromCount (presGraph P) q < dpCount (coverOfAction P ρ)`! -/
theorem branch2_of_rho_z_one (P : MarkedPres) (hn8 : 8 ≤ Fintype.card (PresV P))
    {q : ℕ} {ρ : GenSym P.numLong → Equiv.Perm (Lab q)}
    (hρ : IsAction P ρ) (hz1 : ρ none = 1) (hnontriv : ∃ g : Fin P.numLong, ρ (some g) ≠ 1)
    (hq : 2 ^ (edges (presGraph P)).card *
      ((edges (presGraph P)).card * (2 * Fintype.card (PresV P) + 1) *
        (1 + ∑ r : Fin P.numRels, P.walkLen r)) < q) :
    chromCount (presGraph P) q < dpCount (coverOfAction P ρ) := by
  let m : Finset (PresV P × PresV P) → ℕ := fun A =>
    match long7Gen P A with
    | some g => moved (ρ (some g))
    | none => 0
  let M : ℕ := ∑ A ∈ long7Cycles P, m A
  have hg_le_M : ∀ g : Fin P.numLong, moved (ρ (some g)) ≤ M := by
    intro g
    obtain ⟨hmem, hgen⟩ := longCycleEdges_mem_long7Cycles P g
    have hval : m (longCycleEdges P g) = moved (ρ (some g)) := by simp [m, hgen]
    rw [← hval]
    exact Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) hmem
  have hMpos : 1 ≤ M := by
    obtain ⟨g0, hg0⟩ := hnontriv
    have h2 := moved_ge_two_of_ne_one hg0
    have hle := hg_le_M g0
    omega
  let W_max : ℕ := 1 + ∑ r : Fin P.numRels, P.walkLen r
  have hbouq_M : ∀ a b : BouquetV P.numLong, moved (bouquetTrans ρ a b) ≤ M := by
    intro a b
    cases a with
    | base =>
      cases b with
      | base => simp [bouquetTrans, moved_one]
      | zNode j =>
        rcases j with ⟨_ | _ | _ | _, hj⟩
        · simp [bouquetTrans, moved_one]
        · simp [bouquetTrans, moved_one]
        · simp [bouquetTrans, hz1, moved_symm, moved_one]
        · omega
      | longNode g j =>
        rcases j with ⟨_ | _ | _ | _ | _ | _ | _, hj⟩
        · simp [bouquetTrans, moved_one]
        · simp [bouquetTrans, moved_one]
        · simp [bouquetTrans, moved_one]
        · simp [bouquetTrans, moved_one]
        · simp [bouquetTrans, moved_one]
        · simp [bouquetTrans, moved_symm, hg_le_M g]
        · omega
    | zNode j =>
      cases b with
      | base =>
        rcases j with ⟨_ | _ | _ | _, hj⟩
        · simp [bouquetTrans, moved_one]
        · simp [bouquetTrans, moved_one]
        · simp [bouquetTrans, hz1, moved_one]
        · omega
      | _ => simp [bouquetTrans, moved_one]
    | longNode g j =>
      cases b with
      | base =>
        rcases j with ⟨_ | _ | _ | _ | _ | _ | _, hj⟩
        · simp [bouquetTrans, moved_one]
        · simp [bouquetTrans, moved_one]
        · simp [bouquetTrans, moved_one]
        · simp [bouquetTrans, moved_one]
        · simp [bouquetTrans, moved_one]
        · simp [bouquetTrans, hg_le_M g]
        · omega
      | _ => simp [bouquetTrans, moved_one]
  have hpre_M : ∀ (r : Fin P.numRels) (k : ℕ), moved (prefixTrans P ρ r k) ≤ k * M := by
    intro r k
    induction k with
    | zero => simp [prefixTrans, moved_one]
    | succ k ih =>
      unfold prefixTrans
      split_ifs with hk
      · have h1 := moved_mul_le (stepTrans P ρ r ⟨k, hk⟩) (prefixTrans P ρ r k)
        have h2 : moved (stepTrans P ρ r ⟨k, hk⟩) ≤ M := hbouq_M _ _
        have hmul : (k + 1) * M = M + k * M := by ring
        omega
      · exact ih.trans (Nat.mul_le_mul_right M (by omega))
  have hedge_M : ∀ (u v : PresV P) (h : (presGraph P).adj u v),
      moved ((coverOfAction P ρ).trans h) ≤ W_max * M := by
    intro u v h
    have hW1 : 1 ≤ W_max := by omega
    change moved (coverOfActionMap P ρ u v) ≤ W_max * M
    cases u with
    | bouq a =>
      cases v with
      | tip r => rcases h with hd | hd <;> simp [presDir] at hd
      | bouq b => exact (hbouq_M a b).trans (by nlinarith)
      | ring r l j => exact (hbouq_M a (P.walkVert r j)).trans (by nlinarith)
    | ring r l j =>
      cases v with
      | bouq b => exact (hbouq_M (P.walkVert r j) b).trans (by nlinarith)
      | ring r' l' j' => exact (hbouq_M (P.walkVert r j) (P.walkVert r' j')).trans (by nlinarith)
      | tip r' =>
        simp only [coverOfActionMap, moved_symm]
        have hj_le : j.val ≤ W_max := by
          have h1 : P.walkLen r ≤ ∑ r1 : Fin P.numRels, P.walkLen r1 :=
            Finset.single_le_sum (f := P.walkLen) (fun _ _ => Nat.zero_le _) (mem_univ r)
          have h2 := j.isLt; omega
        exact (hpre_M r j.val).trans (Nat.mul_le_mul_right M hj_le)
    | tip r =>
      cases v with
      | bouq _ => rcases h with hd | hd <;> simp [presDir] at hd
      | tip _ => rcases h with hd | hd <;> simp [presDir] at hd
      | ring r' l' j' =>
        have hr : r = r' := by rcases h with hd | hd <;> simp [presDir] at hd; exact hd.1
        subst hr
        simp only [coverOfActionMap]
        have hj_le : j'.val ≤ W_max := by
          have h1 : P.walkLen r ≤ ∑ r1 : Fin P.numRels, P.walkLen r1 :=
            Finset.single_le_sum (f := P.walkLen) (fun _ _ => Nat.zero_le _) (mem_univ r)
          have h2 := j'.isLt; omega
        exact (hpre_M r j'.val).trans (Nat.mul_le_mul_right M hj_le)
  obtain ⟨hC7_cls, hrk6_cls⟩ := rank6_branch2_classify P hρ hz1
  let K : ℕ := (edges (presGraph P)).card * (2 * Fintype.card (PresV P) + 1) * W_max
  refine flat_branch2_exclusion (presGraph P) hn8 (coverOfAction P ρ) (long7Cycles P)
    (filter_subset _ _) m M K hMpos rfl ?_ ?_ hrk6_cls ?_ hq
  · intro A hA
    obtain ⟨g, hgen, hcard, hrk, hN⟩ := hC7_cls A hA
    have hm_eq : m A = moved (ρ (some g)) := by simp [m, hgen]
    exact ⟨hcard, hrk, hm_eq ▸ moved_le _, hm_eq ▸ hN⟩
  · intro A hA hr5
    rw [N_eq_prod_compN]
    have hcongr : ∏ C ∈ comps A, compN (presGraph P) (coverOfAction P ρ) A C = ∏ _C ∈ comps A, q := by
      apply Finset.prod_congr rfl
      intro C hC
      have hC6 : C.card ≤ 6 := by
        have h1 : C.card - 1 ≤ rank A := by
          rw [rank_eq_sum]
          exact Finset.single_le_sum (f := fun X : Finset (PresV P) => X.card - 1) (fun _ _ => Nat.zero_le _) hC
        omega
      exact compN_eq_q_of_card_le6_rho_z_one P hρ hz1 hA hC hC6
    rw [hcongr, Finset.prod_const]
    have := comps_card_le A; unfold rank; congr 1; omega
  · intro A hA hr7
    have hq1 : 1 ≤ q := by omega
    let a : Finset (PresV P) → ℕ := fun C => compN (presGraph P) (coverOfAction P ρ) A C
    let d : Finset (PresV P) → ℕ := fun C => (compEdges A C).card * (2 * Fintype.card (PresV P) + 1) * (W_max * M)
    have hale : ∀ C ∈ comps A, a C ≤ q := by
      intro C hC
      obtain ⟨r, hr⟩ := Finset.card_pos.mp (comps_nonempty hC)
      obtain ⟨φ, hφr, hdet, _, _, _, _⟩ := exists_tree_potential (presGraph P) (coverOfAction P ρ) hA hC r hr
      rw [show a C = compN (presGraph P) (coverOfAction P ρ) A C from rfl,
          compN_eq_fixSet_of_tree (presGraph P) (coverOfAction P ρ) hA hC r hr φ hφr hdet]
      exact fixSet_card_le _
    have hdiff : ∀ C ∈ comps A, q - a C ≤ d C := by
      intro C hC
      have h1 := compN_sub_le_of_edge_moved_bound (presGraph P) (coverOfAction P ρ) hA hC (W_max * M)
        (fun e _ h => hedge_M e.1 e.2 h)
      have hC_le : C.card ≤ Fintype.card (PresV P) := Finset.card_le_univ C
      have h2 : (compEdges A C).card * (2 * C.card + 1) ≤ (compEdges A C).card * (2 * Fintype.card (PresV P) + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      exact h1.trans (Nat.mul_le_mul_right _ h2)
    have ⟨_, hprod_sub⟩ := prod_pow_sub_prod_le (comps A) q a d hale hdiff
    rw [← N_eq_prod_compN] at hprod_sub
    have hcc : (comps A).card = Fintype.card (PresV P) - rank A := by
      have := comps_card_le A; unfold rank; omega
    rw [hcc] at hprod_sub
    have hsum_d : ∑ C ∈ comps A, d C ≤ K * M := by
      calc ∑ C ∈ comps A, d C
          = (∑ C ∈ comps A, (compEdges A C).card) * ((2 * Fintype.card (PresV P) + 1) * (W_max * M)) := by
            simp only [d, mul_assoc, ← Finset.sum_mul]
        _ = A.card * ((2 * Fintype.card (PresV P) + 1) * (W_max * M)) := by rw [sum_compEdges_card]
        _ ≤ (edges (presGraph P)).card * ((2 * Fintype.card (PresV P) + 1) * (W_max * M)) :=
            Nat.mul_le_mul_right _ (card_le_card hA)
        _ = K * M := by simp only [K]; ring
    have hpow_le : q ^ (Fintype.card (PresV P) - rank A - 1) ≤ q ^ (Fintype.card (PresV P) - 8) :=
      Nat.pow_le_pow_right hq1 (by omega)
    calc q ^ (Fintype.card (PresV P) - rank A) - N (presGraph P) (coverOfAction P ρ) A
        ≤ q ^ (Fintype.card (PresV P) - rank A - 1) * ∑ C ∈ comps A, d C := hprod_sub
      _ ≤ q ^ (Fintype.card (PresV P) - 8) * (K * M) := Nat.mul_le_mul hpow_le hsum_d
      _ = K * M * q ^ (Fintype.card (PresV P) - 8) := by ring

end
end DPUndecidability
