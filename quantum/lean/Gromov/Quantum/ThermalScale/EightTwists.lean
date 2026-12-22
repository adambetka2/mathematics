module

public import Gromov.Quantum.ThermalScale.Wilson

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open YMMassGap YMMassGap.SU2 MeasureTheory Filter Topology Set Real
namespace Gromov.Quantum.ThermalScale

abbrev Mask := Fin 3 → Bool

variable {n : ℕ}

def twistMask (m : Mask) (x : Space n) : Space n :=
  (if m 0 then twist 0 else id)
    ((if m 1 then twist 1 else id)
      ((if m 2 then twist 2 else id) x))

theorem twist_comm (a b : Fin 3) (x : Space n) :
    twist a (twist b x) = twist b (twist a x) := by
  funext e
  simp only [twist, ← mul_assoc]
  congr 1
  exact sign_comm a e (sign b e)

theorem twist_invol (a : Fin 3) (x : Space n) :
    twist a (twist a x) = x := by
  funext e
  simp only [twist, ← mul_assoc]
  have hs : sign a e * sign a e = 1 := by
    unfold sign
    split_ifs
    · exact negOne_mul_negOne
    · exact one_mul 1
  rw [hs, one_mul]

theorem twistMask_eq (m : Mask) (x : Space n) (e : Edge n) :
    twistMask m x e =
      ((if m 0 then sign 0 e else 1) *
       (if m 1 then sign 1 e else 1) *
       (if m 2 then sign 2 e else 1)) * x e := by
  unfold twistMask
  cases m 0 <;> cases m 1 <;> cases m 2 <;> simp [twist, mul_assoc]

theorem twistMask_false (x : Space n) : twistMask (fun _ => false) x = x := by
  simp [twistMask]

theorem twistMask_xor (m₁ m₂ : Mask) (x : Space n) :
    twistMask m₁ (twistMask m₂ x) = twistMask (fun i => xor (m₁ i) (m₂ i)) x := by
  funext e
  rw [twistMask_eq, twistMask_eq, twistMask_eq]
  have h0 : (if m₁ 0 then sign 0 e else 1) * (if m₂ 0 then sign 0 e else 1) =
      (if xor (m₁ 0) (m₂ 0) then sign 0 e else 1) := by
    cases m₁ 0 <;> cases m₂ 0 <;> simp [sign]
    split_ifs <;> simp [negOne_mul_negOne]
  have h1 : (if m₁ 1 then sign 1 e else 1) * (if m₂ 1 then sign 1 e else 1) =
      (if xor (m₁ 1) (m₂ 1) then sign 1 e else 1) := by
    cases m₁ 1 <;> cases m₂ 1 <;> simp [sign]
    split_ifs <;> simp [negOne_mul_negOne]
  have h2 : (if m₁ 2 then sign 2 e else 1) * (if m₂ 2 then sign 2 e else 1) =
      (if xor (m₁ 2) (m₂ 2) then sign 2 e else 1) := by
    cases m₁ 2 <;> cases m₂ 2 <;> simp [sign]
    split_ifs <;> simp [negOne_mul_negOne]
  have sc (a : Fin 3) (b : Bool) (u : SU2) :
      (if b then sign a e else 1) * u = u * (if b then sign a e else 1) := by
    cases b
    · simp
    · exact sign_comm a e u
  rw [← mul_assoc, ← h0, ← h1, ← h2]
  congr 1
  calc
    (if m₁ 0 then sign 0 e else 1) * (if m₁ 1 then sign 1 e else 1) *
        (if m₁ 2 then sign 2 e else 1) *
        ((if m₂ 0 then sign 0 e else 1) * (if m₂ 1 then sign 1 e else 1) *
        (if m₂ 2 then sign 2 e else 1))
      = (if m₁ 0 then sign 0 e else 1) * ((if m₁ 1 then sign 1 e else 1) *
          ((if m₁ 2 then sign 2 e else 1) * (if m₂ 0 then sign 0 e else 1)) *
          (if m₂ 1 then sign 1 e else 1)) * (if m₂ 2 then sign 2 e else 1) := by group
    _ = (if m₁ 0 then sign 0 e else 1) * ((if m₁ 1 then sign 1 e else 1) *
          ((if m₂ 0 then sign 0 e else 1) * (if m₁ 2 then sign 2 e else 1)) *
          (if m₂ 1 then sign 1 e else 1)) * (if m₂ 2 then sign 2 e else 1) := by
            rw [sc 2 (m₁ 2)]
    _ = (if m₁ 0 then sign 0 e else 1) * (((if m₁ 1 then sign 1 e else 1) *
          (if m₂ 0 then sign 0 e else 1)) * ((if m₁ 2 then sign 2 e else 1) *
          (if m₂ 1 then sign 1 e else 1))) * (if m₂ 2 then sign 2 e else 1) := by group
    _ = (if m₁ 0 then sign 0 e else 1) * (((if m₂ 0 then sign 0 e else 1) *
          (if m₁ 1 then sign 1 e else 1)) * ((if m₂ 1 then sign 1 e else 1) *
          (if m₁ 2 then sign 2 e else 1))) * (if m₂ 2 then sign 2 e else 1) := by
            rw [sc 1 (m₁ 1), sc 2 (m₁ 2)]
    _ = _ := by group

theorem twistMask_cont (m : Mask) : Continuous (twistMask (n := n) m) := by
  unfold twistMask
  have h0 : Continuous (if m 0 then twist (n := n) 0 else id) := by
    cases m 0 <;> [exact continuous_id; exact twist_cont 0]
  have h1 : Continuous (if m 1 then twist (n := n) 1 else id) := by
    cases m 1 <;> [exact continuous_id; exact twist_cont 1]
  have h2 : Continuous (if m 2 then twist (n := n) 2 else id) := by
    cases m 2 <;> [exact continuous_id; exact twist_cont 2]
  exact h0.comp (h1.comp h2)

theorem twistMask_loop [NeZero n] (m : Mask) (i : Fin 3) (x : Space n) :
    loop (twistMask m x) i = (if m i then negOne else 1) * loop x i := by
  unfold twistMask
  fin_cases i <;> cases h0 : m 0 <;> cases h1 : m 1 <;> cases h2 : m 2 <;>
    simp [twist_loop, h0, h1, h2]

theorem incompatible_masks [NeZero n] {x : Space n} (hx : Flat x)
    {d₁ d₂ : Mask} (h1 : d₁ ≠ fun _ => false) (h2 : d₂ ≠ fun _ => false) (hne : d₁ ≠ d₂)
    (hr1 : Rel (twistMask d₁ x) x) (hr2 : Rel (twistMask d₂ x) x) : False := by
  have tr_zero (d : Mask) (hd : Rel (twistMask d x) x) (k : Fin 3) (hk : d k = true) :
      normTrace (loop x k) = 0 := by
    obtain ⟨a, ha⟩ := rel_loops hd
    have he := congrArg normTrace (ha k)
    simp only [twistMask_loop, hk, ↓reduceIte, normTrace_negOne_mul, normTrace_conj] at he
    linarith
  have tr_prod_zero (d : Mask) (hd : Rel (twistMask d x) x) (i j : Fin 3)
      (hi : d i = false) (hj : d j = true) :
      normTrace (loop x i * loop x j) = 0 := by
    obtain ⟨a, ha⟩ := rel_loops hd
    have hmul : loop (twistMask d x) i * loop (twistMask d x) j =
        a * (loop x i * loop x j) * a⁻¹ := by
      rw [ha i, ha j]
      group
    have he := congrArg normTrace hmul
    simp only [twistMask_loop, hi, hj, Bool.false_eq_true, ↓reduceIte, one_mul,
      normTrace_conj] at he
    rw [← mul_assoc, ← negOne_mul_comm, mul_assoc, normTrace_negOne_mul] at he
    linarith
  have core (u v : Mask) (hu : Rel (twistMask u x) x) (hv : Rel (twistMask v x) x)
      (hv0 : v ≠ fun _ => false) (i : Fin 3) (hui : u i = true) (hvi : v i = false) : False := by
    have hj_ex : ∃ j : Fin 3, v j = true := by
      by_contra! h
      apply hv0
      funext k
      cases hk : v k
      · rfl
      · exact absurd hk (h k)
    obtain ⟨j, hvj⟩ := hj_ex
    exact flat_traces (flat_loop hx i j)
      (tr_zero u hu i hui) (tr_zero v hv j hvj) (tr_prod_zero v hv i j hvi hvj)
  have hex : ∃ i : Fin 3, d₁ i ≠ d₂ i := by
    by_contra! h
    exact hne (funext h)
  obtain ⟨i, hi⟩ := hex
  cases h1i : d₁ i <;> cases h2i : d₂ i
  · exact absurd (h1i.trans h2i.symm) hi
  · exact core d₂ d₁ hr2 hr1 h1 i h2i h1i
  · exact core d₁ d₂ hr1 hr2 h2 i h1i h2i
  · exact absurd (h1i.trans h2i.symm) hi

theorem no_three_masks [NeZero n] (r : ℕ) (x y : Space n)
    {m₁ m₂ m₃ : Mask} (h12 : m₁ ≠ m₂) (h13 : m₁ ≠ m₃) (h23 : m₂ ≠ m₃)
    (j₁ : Joined (action r) (twistMask m₁ x) y)
    (j₂ : Joined (action r) (twistMask m₂ x) y)
    (j₃ : Joined (action r) (twistMask m₃ x) y) : False := by
  obtain ⟨hx1, hr1⟩ := joined_rel r j₁
  have rel12 : Rel (twistMask m₂ x) (twistMask m₁ x) :=
    rel_trans (joined_rel r j₂).2 (rel_reverse hr1)
  have rel13 : Rel (twistMask m₃ x) (twistMask m₁ x) :=
    rel_trans (joined_rel r j₃).2 (rel_reverse hr1)
  let d₁ : Mask := fun i => xor (m₂ i) (m₁ i)
  let d₂ : Mask := fun i => xor (m₃ i) (m₁ i)
  have eq1 : twistMask d₁ (twistMask m₁ x) = twistMask m₂ x := by
    rw [twistMask_xor]
    congr 1; funext i; dsimp only [d₁]; cases m₁ i <;> cases m₂ i <;> rfl
  have eq2 : twistMask d₂ (twistMask m₁ x) = twistMask m₃ x := by
    rw [twistMask_xor]
    congr 1; funext i; dsimp only [d₂]; cases m₁ i <;> cases m₃ i <;> rfl
  rw [← eq1] at rel12
  rw [← eq2] at rel13
  have hd1 : d₁ ≠ fun _ => false := by
    intro h
    apply h12
    funext i
    have hi := congrFun h i
    dsimp only [d₁] at hi
    cases h1 : m₁ i <;> cases h2 : m₂ i <;> simp_all
  have hd2 : d₂ ≠ fun _ => false := by
    intro h
    apply h13
    funext i
    have hi := congrFun h i
    dsimp only [d₂] at hi
    cases h1 : m₁ i <;> cases h3 : m₃ i <;> simp_all
  have hd12 : d₁ ≠ d₂ := by
    intro h
    apply h23
    funext i
    have hi := congrFun h i
    dsimp only [d₁, d₂] at hi
    cases h1 : m₁ i <;> cases h2 : m₂ i <;> cases h3 : m₃ i <;> simp_all
  exact incompatible_masks hx1 hd1 hd2 hd12 rel12 rel13

def qI : SU2 := ⟨![0, 1, 0, 0], by norm_num⟩

def qJ : SU2 := ⟨![0, 0, 1, 0], by norm_num⟩

private theorem qI_mul_qJ : negOne * qI * qJ = qJ * qI := by
  apply Subtype.ext
  funext k
  fin_cases k <;>
    simp [qI, qJ, negOne, show ∀ a b : SU2, (a * b).val = qmul a.val b.val from fun _ _ => rfl,
      qmul]

def sharpSpace (n : ℕ) : Space n :=
  fun e => if e.1 e.2 = 0 then qI else 1

theorem sharpSpace_flat (n : ℕ) : Flat (sharpSpace n) := by
  intro p i j
  by_cases hij : i = j
  · subst hij; rfl
  · have hi : move p i j = p j := by simp [move, axis, hij]
    have hj : move p j i = p i := by simp [move, axis, Ne.symm hij]
    simp only [sharpSpace, hi, hj]
    split_ifs <;> simp

theorem sharpSpace_spatial_zero [NeZero n] : spatial (sharpSpace n) = 0 := by
  unfold spatial
  have h := sharpSpace_flat n
  have hsum : ∑ p : Vertex n, ∑ i : Fin 3, ∑ j : Fin 3,
      face (sharpSpace n (p, i) * sharpSpace n (move p i, j))
           (sharpSpace n (p, j) * sharpSpace n (move p j, i)) = 0 := by
    refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun i _ =>
      Finset.sum_eq_zero fun j _ => ?_
    rw [h p i j, face, mul_inv_cancel, normTrace_one, sub_self]
  rw [hsum, zero_div]

theorem sharpSpace_rel_all (n : ℕ) :
    Rel (twistMask (fun _ => true) (sharpSpace n)) (sharpSpace n) := by
  refine ⟨fun _ => qJ, fun p k => ?_⟩
  have htw : twistMask (fun _ => true) (sharpSpace n) (p, k) =
      if p k = 0 then negOne * qI else 1 := by
    rw [twistMask_eq]
    by_cases hp : p k = 0
    · fin_cases k <;> simp_all [sign, sharpSpace]
    · fin_cases k <;> simp_all [sign, sharpSpace]
  rw [htw]
  by_cases hp : p k = 0
  · simp only [hp, ↓reduceIte, sharpSpace]
    exact qI_mul_qJ
  · simp only [hp, ↓reduceIte, sharpSpace, one_mul, mul_one]

private theorem action_sharp_zero [NeZero n] (r : ℕ) {x : Space n} {g : Gauge n}
    (hflat : spatial x = 0)
    (hrel : ∀ p i, x (p, i) * g (move p i) = g p * sharpSpace n (p, i)) :
    ∃ u : Interior n r, action r x (sharpSpace n) u = 0 := by
  induction r generalizing x g with
  | zero =>
    have hstep_g : step x (sharpSpace n) g = 0 := by
      have ht : temporal x (sharpSpace n) g = 0 := by
        unfold temporal
        refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun i _ => ?_
        rw [hrel p i, face, mul_inv_cancel, normTrace_one, sub_self]
      rw [step, hflat, ht, sharpSpace_spatial_zero, add_zero, add_zero]
    refine ⟨(fun e => Fin.elim0 e.1, fun e => g e.2), ?_⟩
    have htl : timeLink (n := n) (r := 0) (fun e => Fin.elim0 e.1, fun e => g e.2) = g := by
      funext p; rfl
    rw [action, htl, hstep_g]
  | succ r ih =>
    have hstep_g : step x (sharpSpace n) g = 0 := by
      have ht : temporal x (sharpSpace n) g = 0 := by
        unfold temporal
        refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun i _ => ?_
        rw [hrel p i, face, mul_inv_cancel, normTrace_one, sub_self]
      rw [step, hflat, ht, sharpSpace_spatial_zero, add_zero, add_zero]
    obtain ⟨u', hu'⟩ := ih (x := sharpSpace n) (g := 1) sharpSpace_spatial_zero
      (fun p i => by simp)
    refine ⟨(fun e => Fin.cases (sharpSpace n e.2) (fun j => u'.1 (j, e.2)) e.1,
      fun e => Fin.cases (g e.2) (fun j => u'.2 (j, e.2)) e.1), ?_⟩
    rw [action]
    have hm : middle (n := n) (r := r)
        (fun e => Fin.cases (sharpSpace n e.2) (fun j => u'.1 (j, e.2)) e.1,
         fun e => Fin.cases (g e.2) (fun j => u'.2 (j, e.2)) e.1) = sharpSpace n := by
      funext e; rfl
    have ht : timeLink (n := n) (r := r + 1)
        (fun e => Fin.cases (sharpSpace n e.2) (fun j => u'.1 (j, e.2)) e.1,
         fun e => Fin.cases (g e.2) (fun j => u'.2 (j, e.2)) e.1) = g := by
      funext p; rfl
    have hr : rest (n := n) (r := r)
        (fun e => Fin.cases (sharpSpace n e.2) (fun j => u'.1 (j, e.2)) e.1,
         fun e => Fin.cases (g e.2) (fun j => u'.2 (j, e.2)) e.1) = u' := by
      ext e <;> rfl
    rw [hm, ht, hr, hstep_g, hu', add_zero]

theorem two_of_eight_joined [NeZero n] (r : ℕ) :
    ∃ x : Space n, ∃ m₁ m₂ : Mask, m₁ ≠ m₂ ∧
      Joined (action r) (twistMask m₁ x) x ∧
      Joined (action r) (twistMask m₂ x) x := by
  refine ⟨sharpSpace n, (fun _ => false), (fun _ => true), ?_, ?_, ?_⟩
  · intro h
    exact Bool.false_ne_true (congrFun h 0)
  · obtain ⟨u, hu⟩ := action_sharp_zero (n := n) r sharpSpace_spatial_zero (g := 1)
      (fun p i => by simp)
    rw [twistMask_false]
    exact ⟨sharpSpace n, u, u, hu, hu⟩
  · obtain ⟨g, hg⟩ := sharpSpace_rel_all n
    have hsp : spatial (twistMask (fun _ => true) (sharpSpace n)) = 0 := by
      unfold twistMask
      simp only [↓reduceIte, spatial_twist]
      exact sharpSpace_spatial_zero
    obtain ⟨u, hu⟩ := action_sharp_zero (n := n) r hsp hg
    obtain ⟨v, hv⟩ := action_sharp_zero (n := n) r sharpSpace_spatial_zero (g := 1)
      (fun p i => by simp)
    exact ⟨sharpSpace n, u, v, hu, hv⟩

section ManyTwists

variable {X U ι : Type} [TopologicalSpace X] [TopologicalSpace U]
  [CompactSpace X] [CompactSpace U] [Nonempty X] [Nonempty U]
  [Fintype ι] [DecidableEq ι]
  {E : X → X → U → ℝ} {F : ι → X → X}

theorem separation_at_most_two (h : Regular E) (hn : ∀ x y u, 0 ≤ E x y u)
    (hF : ∀ a, Continuous (F a))
    (no : ∀ x y (a b c : ι), a ≠ b → a ≠ c → b ≠ c →
      Joined E (F a x) y → Joined E (F b x) y → Joined E (F c x) y → False) :
    ∃ δ > 0, ∀ x y (a b c : ι), a ≠ b → a ≠ c → b ≠ c →
      Separated E δ (F a x) y ∨ Separated E δ (F b x) y ∨ Separated E δ (F c x) y := by
  let R (x y : X) (p : X × U × U) := E x p.1 p.2.1 + E y p.1 p.2.2
  have hr (x y p) : 0 ≤ R x y p := add_nonneg (hn _ _ _) (hn _ _ _)
  have he (x y p) (e : R x y p ≤ 0) : Joined E x y := by
    unfold R at e
    have ha := hn x p.1 p.2.1
    have hb := hn y p.1 p.2.2
    exact ⟨p.1, p.2.1, p.2.2, by linarith, by linarith⟩
  have triple_gap (a b c : ι) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
      ∃ δ > 0, ∀ x y, Separated E δ (F a x) y ∨ Separated E δ (F b x) y ∨ Separated E δ (F c x) y := by
    let L (w : X × X × (X × U × U) × (X × U × U) × (X × U × U)) :=
      R (F a w.1) w.2.1 w.2.2.1 + R (F b w.1) w.2.1 w.2.2.2.1 + R (F c w.1) w.2.1 w.2.2.2.2
    have hc : Continuous L := by
      unfold L R
      have hFa := hF a
      have hFb := hF b
      have hFc := hF c
      repeat' first | apply Continuous.add | apply h.cost
      all_goals fun_prop
    have pos (w) : 0 < L w := by
      obtain ⟨x, y, p, q, s⟩ := w
      change 0 < R (F a x) y p + R (F b x) y q + R (F c x) y s
      have h0 := hr (F a x) y p
      have h1 := hr (F b x) y q
      have h2 := hr (F c x) y s
      by_contra! hle
      exact no x y a b c hab hac hbc
        (he _ _ p (by linarith)) (he _ _ q (by linarith)) (he _ _ s (by linarith))
    obtain ⟨p, _, hp⟩ := isCompact_univ.exists_isMinOn univ_nonempty hc.continuousOn
    refine ⟨L p / 3, by linarith [pos p], fun x y => ?_⟩
    unfold Separated
    by_contra! bad
    obtain ⟨⟨p1, u1, v1, h0⟩, ⟨p2, u2, v2, h1⟩, ⟨p3, u3, v3, h2⟩⟩ := bad
    have low : L p ≤ L (x, y, (p1, u1, v1), (p2, u2, v2), (p3, u3, v3)) := hp (mem_univ _)
    dsimp only [L, R] at *
    linarith
  let T : Finset (ι × ι × ι) :=
    Finset.univ.filter (fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)
  have hchoice : ∀ t : {t // t ∈ T}, ∃ δ > 0, ∀ x y,
      Separated E δ (F t.1.1 x) y ∨ Separated E δ (F t.1.2.1 x) y ∨ Separated E δ (F t.1.2.2 x) y := by
    rintro ⟨⟨a, b, c⟩, ht⟩
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    exact triple_gap a b c ht.1 ht.2.1 ht.2.2
  choose d hd_pos hd_sep using hchoice
  by_cases hT : T.Nonempty
  · let δ : ℝ := (T.attach).inf' (Finset.attach_nonempty_iff.mpr hT) d
    have hδ : 0 < δ := (Finset.lt_inf'_iff _).mpr (fun t _ => hd_pos t)
    refine ⟨δ, hδ, fun x y a b c hab hac hbc => ?_⟩
    have ht : (a, b, c) ∈ T := by simp [T, hab, hac, hbc]
    have hle : δ ≤ d ⟨(a, b, c), ht⟩ := Finset.inf'_le d (Finset.mem_attach _ _)
    have sep_mono {u v : X} {δ₁ δ₂ : ℝ} (hle : δ₁ ≤ δ₂) (hs : Separated E δ₂ u v) :
        Separated E δ₁ u v := fun z p q => hle.trans (hs z p q)
    rcases hd_sep ⟨(a, b, c), ht⟩ x y with h1 | h2 | h3
    · exact Or.inl (sep_mono hle h1)
    · exact Or.inr (Or.inl (sep_mono hle h2))
    · exact Or.inr (Or.inr (sep_mono hle h3))
  · refine ⟨1, zero_lt_one, fun x y a b c hab hac hbc => ?_⟩
    exact absurd ⟨(a, b, c), by simp [T, hab, hac, hbc]⟩ hT

variable [MeasurableSpace X] [MeasurableSpace U]
  [OpensMeasurableSpace X] [OpensMeasurableSpace U]
  {μ : Measure X} {ν : Measure U} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [μ.IsOpenPosMeasure] [ν.IsOpenPosMeasure]

omit [Nonempty X] [μ.IsOpenPosMeasure] [DecidableEq ι] in
theorem integrate_many {K : X → X → ℝ} {c e : ℝ}
    (hF : ∀ a, Continuous (F a))
    (mF : ∀ a, MeasurePreserving (F a) μ μ)
    (hk : Continuous (fun p : X × X => K p.1 p.2))
    (ineq : ∀ x y, ∑ a : ι, K (F a x) y ^ 2 ≤ c * K x x * K y y + e) :
    (Fintype.card ι : ℝ) * (∫ x, ∫ y, K x y ^ 2 ∂μ ∂μ) ≤ c * (∫ x, K x x ∂μ) ^ 2 + e := by
  classical
  have cont_sum : ∀ (s : Finset ι) (g : ι → X → ℝ),
      (∀ a ∈ s, Continuous (g a)) → Continuous (fun x => ∑ a ∈ s, g a x) := by
    intro s g hg
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert a s ha ih =>
      have h' : (fun x => ∑ b ∈ insert a s, g b x) = fun x => g a x + ∑ b ∈ s, g b x := by
        funext x; exact Finset.sum_insert ha
      rw [h']
      exact (hg a (Finset.mem_insert_self _ _)).add
        (ih fun b hb => hg b (Finset.mem_insert_of_mem hb))
  have int_sum : ∀ (s : Finset ι) (g : ι → X → ℝ),
      (∀ a ∈ s, Continuous (g a)) →
      (∫ x, (∑ a ∈ s, g a x) ∂μ) = ∑ a ∈ s, ∫ x, g a x ∂μ := by
    intro s g hg
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [integral_add (ci (hg a (Finset.mem_insert_self _ _)))
        (ci (cont_sum s g fun b hb => hg b (Finset.mem_insert_of_mem hb))),
        ih fun b hb => hg b (Finset.mem_insert_of_mem hb)]
  let f x := ∫ y, K x y ^ 2 ∂μ
  let d x := K x x
  have cf : Continuous f := cp (hk.pow 2)
  have cd : Continuous d := hk.comp (continuous_id.prodMk continuous_id)
  have row x : ∑ a : ι, f (F a x) ≤ c * d x * (∫ y, d y ∂μ) + e := by
    have hc (z : X) : Continuous (fun y => K z y ^ 2) :=
      (hk.comp (continuous_const.prodMk continuous_id)).pow 2
    have hsum_c : Continuous (fun y => ∑ a : ι, K (F a x) y ^ 2) :=
      cont_sum Finset.univ (fun a y => K (F a x) y ^ 2) fun a _ => hc (F a x)
    have h := integral_mono (μ := μ) (ci hsum_c)
      (ci ((continuous_const.mul cd).add continuous_const)) (ineq x)
    rw [int_sum Finset.univ (fun a y => K (F a x) y ^ 2) (fun a _ => hc (F a x))] at h
    erw [integral_add (ci (continuous_const.mul cd)) (integrable_const _),
      integral_const_mul, integral_const, probReal_univ, one_smul] at h
    exact h
  have c_sum : Continuous (fun x => ∑ a : ι, f (F a x)) :=
    cont_sum Finset.univ (fun a x => f (F a x)) fun a _ => cf.comp (hF a)
  have c_rhs : Continuous (fun x => c * d x * (∫ y, d y ∂μ)) := by fun_prop
  have h := integral_mono (μ := μ) (ci c_sum) (ci (c_rhs.add continuous_const)) row
  rw [int_sum Finset.univ (fun a x => f (F a x)) (fun a _ => cf.comp (hF a))] at h
  have hsubst : ∑ a : ι, ∫ x, f (F a x) ∂μ = (Fintype.card ι : ℝ) * ∫ x, f x ∂μ := by
    simp_rw [subst_integral (mF _) cf, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hsubst] at h
  erw [integral_add (ci c_rhs) (integrable_const _), integral_const, probReal_univ, one_smul,
    integral_mul_const, integral_const_mul] at h
  change (Fintype.card ι : ℝ) * (∫ x, f x ∂μ) ≤ c * (∫ y, d y ∂μ) ^ 2 + e
  linarith only [h]

omit [Nonempty X] in
theorem purity_bound_at_most_two (h : Regular E)
    (hF : ∀ a, Continuous (F a))
    (mF : ∀ a, MeasurePreserving (F a) μ μ)
    {b δ : ℝ} (hb : 0 ≤ b)
    (dF : ∀ a x, gram μ ν E b (F a x) (F a x) = gram μ ν E b x x)
    (sep : ∀ x y (a b c : ι), a ≠ b → a ≠ c → b ≠ c →
      Separated E δ (F a x) y ∨ Separated E δ (F b x) y ∨ Separated E δ (F c x) y) :
    (Fintype.card ι : ℝ) * long μ ν E b ≤
      2 * short μ ν E b ^ 2 + (Fintype.card ι : ℝ) * exp (-b * δ) ^ 2 := by
  apply integrate_many hF mF (h.gram_cont continuous_const continuous_fst continuous_snd)
  intro x y
  classical
  let S : Finset ι := Finset.univ.filter (fun a => ¬ Separated E δ (F a x) y)
  have hScard : S.card ≤ 2 := by
    by_contra! hlt
    obtain ⟨a, ha, b', hb', hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    have hne : (S.erase a |>.erase b').Nonempty := by
      have : 0 < (S.erase a |>.erase b').card := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hb'⟩),
          Finset.card_erase_of_mem ha]
        omega
      exact Finset.card_pos.mp this
    obtain ⟨c, hc⟩ := hne
    have hcb : c ≠ b' := (Finset.mem_erase.mp hc).1
    have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
    have hcS : c ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).2
    have hna : ¬ Separated E δ (F a x) y := (Finset.mem_filter.mp ha).2
    have hnb : ¬ Separated E δ (F b' x) y := (Finset.mem_filter.mp hb').2
    have hnc : ¬ Separated E δ (F c x) y := (Finset.mem_filter.mp hcS).2
    rcases sep x y a b' c hab hca.symm hcb.symm with h1 | h2 | h3
    · exact hna h1
    · exact hnb h2
    · exact hnc h3
  have hsplit : ∑ a : ι, gram μ ν E b (F a x) y ^ 2 =
      ∑ a ∈ S, gram μ ν E b (F a x) y ^ 2 + ∑ a ∈ Sᶜ, gram μ ν E b (F a x) y ^ 2 := by
    rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
  rw [hsplit]
  have h1 : ∑ a ∈ S, gram μ ν E b (F a x) y ^ 2 ≤
      2 * gram μ ν E b x x * gram μ ν E b y y := by
    have hle : ∑ a ∈ S, gram μ ν E b (F a x) y ^ 2 ≤
        ∑ _a ∈ S, gram μ ν E b x x * gram μ ν E b y y := by
      refine Finset.sum_le_sum fun a _ => ?_
      have c := h.cs (μ := μ) (ν := ν) b (F a x) y
      rwa [dF a x] at c
    rw [Finset.sum_const, nsmul_eq_mul] at hle
    have hnn : 0 ≤ gram μ ν E b x x * gram μ ν E b y y :=
      mul_nonneg (h.gram_pos _ _ _).le (h.gram_pos _ _ _).le
    have hcard : (S.card : ℝ) ≤ 2 := by exact_mod_cast hScard
    calc
      ∑ a ∈ S, gram μ ν E b (F a x) y ^ 2 ≤ (S.card : ℝ) * (gram μ ν E b x x * gram μ ν E b y y) := hle
      _ ≤ 2 * (gram μ ν E b x x * gram μ ν E b y y) := mul_le_mul_of_nonneg_right hcard hnn
      _ = 2 * gram μ ν E b x x * gram μ ν E b y y := by ring
  have h2 : ∑ a ∈ Sᶜ, gram μ ν E b (F a x) y ^ 2 ≤
      (Fintype.card ι : ℝ) * exp (-b * δ) ^ 2 := by
    have hle : ∑ a ∈ Sᶜ, gram μ ν E b (F a x) y ^ 2 ≤ ∑ _a ∈ Sᶜ, exp (-b * δ) ^ 2 := by
      refine Finset.sum_le_sum fun a ha => ?_
      have hsep : Separated E δ (F a x) y := by
        simpa [S] using ha
      exact pow_le_pow_left₀ (h.gram_pos _ _ _).le (h.decay hb _ _ hsep) 2
    rw [Finset.sum_const, nsmul_eq_mul] at hle
    have hcard : ((Sᶜ).card : ℝ) ≤ Fintype.card ι := by
      exact_mod_cast Finset.card_le_univ Sᶜ
    exact hle.trans (mul_le_mul_of_nonneg_right hcard (sq_nonneg _))
  linarith only [h1, h2]

theorem crossing_at_most_two (h : Regular E) (hn : ∀ x y u, 0 ≤ E x y u)
    {x₀ z₀ : X} {u₀ : U} (base : E x₀ z₀ u₀ = 0)
    (hF : ∀ a, Continuous (F a))
    (mF : ∀ a, MeasurePreserving (F a) μ μ)
    (dF : ∀ b a x, gram μ ν E b (F a x) (F a x) = gram μ ν E b x x)
    (no : ∀ x y (a b c : ι), a ≠ b → a ≠ c → b ≠ c →
      Joined E (F a x) y → Joined E (F b x) y → Joined E (F c x) y → False)
    (hcard : 2 < Fintype.card ι)
    {q : ℝ} (low : 2 / (Fintype.card ι : ℝ) < q) (high : q < 1) :
    ∃ b > 0, long μ ν E b = q * short μ ν E b ^ 2 := by
  obtain ⟨δ, hd, sep⟩ := separation_at_most_two h hn hF no
  obtain ⟨C, hC, lower⟩ := short_lower (μ := μ) (ν := ν) h hn base (a := δ / 4) (by positivity)
  have hNpos : (0 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast (show 0 < Fintype.card ι by omega)
  have hNq : 0 < (Fintype.card ι : ℝ) * q - 2 := by
    have := (div_lt_iff₀ hNpos).mp low
    linarith
  have cq : 0 < ((Fintype.card ι : ℝ) * q - 2) * C ^ 2 / (Fintype.card ι : ℝ) := by positivity
  have small : Tendsto (fun b : ℝ => exp (-b * δ)) atTop (𝓝 0) := by
    simp only [mul_comm _ δ, mul_neg]
    exact tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hd)
  obtain ⟨b, hb, hb'⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (small.eventually (gt_mem_nhds cq))).exists
  have hsq : (Fintype.card ι : ℝ) * exp (-b * δ) ^ 2 <
      ((Fintype.card ι : ℝ) * q - 2) * short μ ν E b ^ 2 := by
    have e : exp (-b * (δ / 4)) ^ 2 ^ (2 : ℕ) = exp (-b * δ) := by
      rw [show (2 : ℕ) ^ 2 = 4 by decide, ← Real.exp_natCast_mul]
      congr 1; push_cast; ring
    have hb'' : (Fintype.card ι : ℝ) * exp (-b * δ) < ((Fintype.card ι : ℝ) * q - 2) * C ^ 2 := by
      rwa [lt_div_iff₀ hNpos, mul_comm] at hb'
    have he := mul_lt_mul_of_pos_right hb'' (exp_pos (-b * δ))
    have hc := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (lower b hb) 2) hNq.le
    rw [mul_pow, ← pow_mul, show (2 : ℕ) * 2 = 2 ^ 2 by decide, e] at hc
    linarith only [he, hc]
  let f b := long μ ν E b - q * short μ ν E b ^ 2
  have cont : Continuous f := h.long_cont.sub (continuous_const.mul (h.short_cont.pow 2))
  have start : 0 < f 0 := by
    simp [f, long, short, gram, half]
    linarith
  have finish : f b < 0 := by
    have hpb := purity_bound_at_most_two h hF mF hb (dF b) sep
    unfold f
    nlinarith only [hpb, hsq, hNpos]
  obtain ⟨a, ha, eq⟩ := intermediate_value_Icc' hb cont.continuousOn
    (show (0 : ℝ) ∈ Icc (f b) (f 0) from ⟨finish.le, start.le⟩)
  have pos : 0 < a := ha.1.lt_of_ne (by intro eq'; rw [← eq'] at eq; exact start.ne' eq)
  exact ⟨a, pos, sub_eq_zero.mp eq⟩

end ManyTwists

section WilsonEight

variable [NeZero n]

theorem preserve_twistMask (m : Mask) :
    MeasurePreserving (twistMask (n := n) m) (outside n) (outside n) := by
  unfold twistMask
  have h0 : MeasurePreserving (if m 0 then twist (n := n) 0 else id) (outside n) (outside n) := by
    cases m 0 <;> [exact MeasurePreserving.id _; exact preserve_twist 0]
  have h1 : MeasurePreserving (if m 1 then twist (n := n) 1 else id) (outside n) (outside n) := by
    cases m 1 <;> [exact MeasurePreserving.id _; exact preserve_twist 1]
  have h2 : MeasurePreserving (if m 2 then twist (n := n) 2 else id) (outside n) (outside n) := by
    cases m 2 <;> [exact MeasurePreserving.id _; exact preserve_twist 2]
  exact h0.comp (h1.comp h2)

theorem diag_twistMask (r : ℕ) (b : ℝ) (m : Mask) (x : Space n) :
    gram (outside n) (inside n r) (action r) b (twistMask m x) (twistMask m x) =
      gram (outside n) (inside n r) (action r) b x x := by
  unfold twistMask
  cases m 0 <;> cases m 1 <;> cases m 2 <;> simp [diag]

local instance haar_open_eight (ι : Type) [Fintype ι] : (piHaar ι).IsOpenPosMeasure := by
  unfold piHaar
  infer_instance

theorem wilson_tune_sharp (n r : ℕ) [NeZero n] {q : ℝ}
    (low : 1 / 4 < q) (high : q < 1) :
    ∃ b > 0, Z₂ n r b = q * Z n r b ^ 2 := by
  have hcard : Fintype.card Mask = 8 := by simp [Mask]
  exact crossing_at_most_two (ι := Mask) (F := twistMask (n := n))
    (action_cont r) (action_nn r) (action_id (n := n) r)
    twistMask_cont preserve_twistMask (diag_twistMask r)
    (fun x y a b c hab hac hbc => no_three_masks r x y hab hac hbc)
    (by omega)
    (by rw [hcard]; norm_num; linarith) high

theorem wilson_defect_sharp (n r : ℕ) [NeZero n] {d : ℝ} (hd : 0 < d) (hu : d < Real.log 4) :
    ∃ b > 0, 2 * Real.log (Z n r b) - Real.log (Z₂ n r b) = d := by
  have hq_low : 1 / 4 < Real.exp (-d) := by
    have h1 : Real.exp (-Real.log 4) < Real.exp (-d) := Real.exp_lt_exp.mpr (by linarith)
    rw [Real.exp_neg, Real.exp_log (by norm_num)] at h1
    linarith
  obtain ⟨b, hb, hq⟩ := wilson_tune_sharp n r hq_low (Real.exp_lt_one_iff.mpr (by linarith))
  have hz := partition_pos n r b
  refine ⟨b, hb, ?_⟩
  rw [hq, Real.log_mul (Real.exp_pos _).ne' (pow_pos hz _).ne', Real.log_exp, Real.log_pow]
  push_cast
  ring

end WilsonEight

end Gromov.Quantum.ThermalScale
