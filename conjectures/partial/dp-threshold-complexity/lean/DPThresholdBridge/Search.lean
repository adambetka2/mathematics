import DPThresholdBridge
import Mathlib.Computability.Primrec.List
import Mathlib.Computability.RE

namespace DPThresholdBridge

open DPUndecidability
noncomputable section

abbrev Code := ℕ × ℕ × List (List (ℕ × Bool))

def letter (k : ℕ) (l : ℕ × Bool) : Fin (k + 1) × Bool := (Fin.ofNat (k + 1) l.1, l.2)

def Code.pres (c : Code) : RawPres where
  numGens := c.1 + 1
  numRels := c.2.2.length
  rels r := (c.2.2[r.val]'r.isLt).map (letter c.1)

def Code.mark (c : Code) : Fin c.pres.numGens := Fin.ofNat (c.1 + 1) c.2.1

def Visible (c : Code) : Prop := HasFinActionSeeingGen c.pres c.mark

theorem coded (R : RawPres) (g : Fin R.numGens) :
    ∃ c : Code, (⟨c.pres, c.mark⟩ : Σ P : RawPres, Fin P.numGens) = ⟨R, g⟩ := by
  obtain ⟨n, m, rels⟩ := R
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by have := g.pos; simp only at this; omega⟩
  refine ⟨(k, g.val, List.ofFn fun r => (rels r).map fun l => (l.1.val, l.2)), ?_⟩
  have hm : (List.ofFn fun r => (rels r).map fun l => (l.1.val, l.2)).length = m :=
    List.length_ofFn
  have hl : letter k ∘ (fun l : Fin (k + 1) × Bool => (l.1.val, l.2)) = id := by
    funext l
    simp [letter]
  have hp : Code.pres (k, g.val, List.ofFn fun r => (rels r).map fun l => (l.1.val, l.2)) =
      ⟨k + 1, m, rels⟩ := by
    unfold Code.pres
    congr 1
    refine Function.hfunext (congrArg Fin hm) ?_
    intro a b hab
    have hv : a.val = b.val := (Fin.heq_ext_iff hm).mp hab
    apply heq_of_eq
    simp only [List.getElem_ofFn, List.map_map, hl, List.map_id_fun, id]
    exact congrArg rels (Fin.ext hv)
  refine Sigma.ext hp ?_
  have hn : (Code.pres (k, g.val, List.ofFn fun r => (rels r).map fun l => (l.1.val, l.2))).numGens =
      k + 1 := rfl
  apply heq_of_eq
  exact Fin.ofNat_val_eq_self g

def digit (q m j : ℕ) : ℕ := m / q ^ j % q

def cell (k q m : ℕ) (l : ℕ × Bool) (x : ℕ) : ℕ :=
  digit q m ((2 * (l.1 % (k + 1)) + l.2.toNat) * q + x)

def run (k q m : ℕ) (w : List (ℕ × Bool)) (x : ℕ) : ℕ := w.foldl (fun y l => cell k q m l y) x

def Good (c : Code) (q m : ℕ) : Prop :=
  (∀ i ∈ List.range (c.1 + 1), ∀ x ∈ List.range q,
    cell c.1 q m (i, true) (cell c.1 q m (i, false) x) = x ∧
      cell c.1 q m (i, false) (cell c.1 q m (i, true) x) = x) ∧
  (∀ w ∈ c.2.2, ∀ x ∈ List.range q, run c.1 q m w x = x) ∧
  ∃ x ∈ List.range q, cell c.1 q m (c.2.1, true) x ≠ x

def Found (c : Code) (q : ℕ) : Prop :=
  ∃ m ∈ List.range (q ^ (2 * (c.1 + 1) * q)), Good c q m

section Recursive
variable {α β : Type*} [Primcodable α] [Primcodable β]
open Primrec

lemma pow_primrec : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := by
  refine Primrec₂.unpaired'.mp ((Nat.Primrec.pow).of_eq fun n => ?_)
  rfl

lemma all_range {f : α → ℕ} {p : ℕ → α → Prop} (hf : Primrec f) (hp : PrimrecRel p) :
    PrimrecPred fun a => ∀ x ∈ List.range (f a), p x a :=
  hp.forall_mem_list.comp (list_range.comp hf) Primrec.id

lemma some_range {f : α → ℕ} {p : ℕ → α → Prop} (hf : Primrec f) (hp : PrimrecRel p) :
    PrimrecPred fun a => ∃ x ∈ List.range (f a), p x a :=
  hp.exists_mem_list.comp (list_range.comp hf) Primrec.id

lemma all_list {f : α → List β} {p : β → α → Prop} (hf : Primrec f) (hp : PrimrecRel p) :
    PrimrecPred fun a => ∀ x ∈ f a, p x a :=
  hp.forall_mem_list.comp hf Primrec.id

lemma digit_primrec {q m j : α → ℕ} (hq : Primrec q) (hm : Primrec m) (hj : Primrec j) :
    Primrec fun a => digit (q a) (m a) (j a) :=
  nat_mod.comp (nat_div.comp hm (pow_primrec.comp hq hj)) hq

lemma cell_primrec {k q m x : α → ℕ} {l : α → ℕ × Bool} (hk : Primrec k) (hq : Primrec q)
    (hm : Primrec m) (hl : Primrec l) (hx : Primrec x) :
    Primrec fun a => cell (k a) (q a) (m a) (l a) (x a) := by
  refine digit_primrec hq hm (nat_add.comp (nat_mul.comp (nat_add.comp
    (nat_mul.comp (const 2) (nat_mod.comp (fst.comp hl) (succ.comp hk))) ?_) hq) hx)
  exact (dom_finite Bool.toNat).comp (snd.comp hl)

lemma run_primrec {k q m x : α → ℕ} {w : α → List (ℕ × Bool)} (hk : Primrec k) (hq : Primrec q)
    (hm : Primrec m) (hw : Primrec w) (hx : Primrec x) :
    Primrec fun a => run (k a) (q a) (m a) (w a) (x a) := by
  refine list_foldl (h := fun a s => cell (k a) (q a) (m a) s.2 s.1) hw hx ?_
  exact cell_primrec (hk.comp fst) (hq.comp fst) (hm.comp fst) (snd.comp snd) (fst.comp snd)

lemma good_primrec {c : α → Code} {q m : α → ℕ} (hc : Primrec c) (hq : Primrec q)
    (hm : Primrec m) : PrimrecPred fun a => Good (c a) (q a) (m a) := by
  have hk : Primrec fun a => (c a).1 := fst.comp hc
  refine PrimrecPred.and ?_ (PrimrecPred.and ?_ ?_)
  · refine all_range (succ.comp hk) (p := fun i a => ∀ x ∈ List.range (q a),
      cell (c a).1 (q a) (m a) (i, true) (cell (c a).1 (q a) (m a) (i, false) x) = x ∧
      cell (c a).1 (q a) (m a) (i, false) (cell (c a).1 (q a) (m a) (i, true) x) = x) ?_
    refine all_range (α := ℕ × α) (hq.comp snd) (p := fun x a =>
      cell (c a.2).1 (q a.2) (m a.2) (a.1, true) (cell (c a.2).1 (q a.2) (m a.2) (a.1, false) x) = x ∧
      cell (c a.2).1 (q a.2) (m a.2) (a.1, false) (cell (c a.2).1 (q a.2) (m a.2) (a.1, true) x) = x) ?_
    have h (b b' : Bool) : Primrec fun y : ℕ × ℕ × α =>
        cell (c y.2.2).1 (q y.2.2) (m y.2.2) (y.2.1, b)
          (cell (c y.2.2).1 (q y.2.2) (m y.2.2) (y.2.1, b') y.1) := by
      have s : Primrec fun y : ℕ × ℕ × α => y.2.2 := snd.comp snd
      have i : Primrec fun y : ℕ × ℕ × α => y.2.1 := fst.comp snd
      exact cell_primrec (hk.comp s) (hq.comp s) (hm.comp s) (i.pair (const b))
        (cell_primrec (hk.comp s) (hq.comp s) (hm.comp s) (i.pair (const b')) fst)
    exact PrimrecPred.and (Primrec.eq.comp (h true false) fst) (Primrec.eq.comp (h false true) fst)
  · refine all_list (snd.comp (snd.comp hc)) (p := fun w a => ∀ x ∈ List.range (q a),
      run (c a).1 (q a) (m a) w x = x) ?_
    refine all_range (α := List (ℕ × Bool) × α) (hq.comp snd) (p := fun x a =>
      run (c a.2).1 (q a.2) (m a.2) a.1 x = x) ?_
    have s : Primrec fun y : ℕ × List (ℕ × Bool) × α => y.2.2 := snd.comp snd
    exact Primrec.eq.comp (run_primrec (hk.comp s) (hq.comp s) (hm.comp s) (fst.comp snd) fst) fst
  · refine some_range hq (p := fun x a => cell (c a).1 (q a) (m a) ((c a).2.1, true) x ≠ x) ?_
    have s : Primrec fun y : ℕ × α => y.2 := snd
    exact PrimrecPred.not (Primrec.eq.comp (cell_primrec (hk.comp s) (hq.comp s) (hm.comp s)
      ((fst.comp (snd.comp (hc.comp s))).pair (const true)) fst) fst)

theorem found_primrec : PrimrecRel Found := by
  refine some_range (α := Code × ℕ) (p := fun m a => Good a.1 a.2 m) ?_ ?_
  · exact pow_primrec.comp snd (nat_mul.comp (nat_mul.comp (const 2)
      (succ.comp (fst.comp fst))) snd)
  · exact good_primrec (fst.comp snd) (snd.comp snd) fst

end Recursive

section Meaning
variable {q : ℕ}

lemma cell_lt (hq : 0 < q) (k m : ℕ) (l : ℕ × Bool) (x : ℕ) : cell k q m l x < q :=
  Nat.mod_lt _ hq

def table (k m : ℕ) (hq : 0 < q)
    (h : ∀ i ∈ List.range (k + 1), ∀ x ∈ List.range q,
      cell k q m (i, true) (cell k q m (i, false) x) = x ∧
        cell k q m (i, false) (cell k q m (i, true) x) = x) (i : Fin (k + 1)) :
    Equiv.Perm (Lab q) where
  toFun x := ⟨cell k q m (i, true) x, cell_lt hq _ _ _ _⟩
  invFun x := ⟨cell k q m (i, false) x, cell_lt hq _ _ _ _⟩
  left_inv x := Fin.ext (h i (List.mem_range.mpr i.isLt) x (List.mem_range.mpr x.isLt)).2
  right_inv x := Fin.ext (h i (List.mem_range.mpr i.isLt) x (List.mem_range.mpr x.isLt)).1

def Reads (k m : ℕ) (ρ : Fin (k + 1) → Equiv.Perm (Lab q)) : Prop :=
  ∀ (l : ℕ × Bool) (x : Lab q), cell k q m l x = (evalRawLitG ρ (letter k l) x).val

lemma cell_mod (k m : ℕ) (l : ℕ × Bool) (x : ℕ) :
    cell k q m (l.1 % (k + 1), l.2) x = cell k q m l x := by
  simp [cell]

lemma table_reads (k m : ℕ) (hq : 0 < q) (h) : Reads k m (table (q := q) k m hq h) := by
  rintro ⟨i, b⟩ x
  rw [← cell_mod]
  cases b <;> rfl

lemma run_reads {k m : ℕ} {ρ : Fin (k + 1) → Equiv.Perm (Lab q)} (h : Reads k m ρ) :
    ∀ (w : List (ℕ × Bool)) (x : Lab q),
      run k q m w x = (evalRawWordG ρ (w.map (letter k)) x).val
  | [], x => rfl
  | l :: w, x => by
    change run k q m w (cell k q m l x) = _
    rw [h l x, run_reads h w]
    rfl

lemma digit_exists {n : ℕ} (f : Fin n → Lab q) :
    ∃ m < q ^ n, ∀ j : Fin n, digit q m j = (f j).val :=
  ⟨finFunctionFinEquiv f, (finFunctionFinEquiv f).isLt, fun j => by
    have := finFunctionFinEquiv_symm_apply_val (finFunctionFinEquiv f) j
    rw [Equiv.symm_apply_apply] at this
    exact this.symm⟩

lemma table_exists (hq : 0 < q) (k : ℕ) (ρ : Fin (k + 1) → Equiv.Perm (Lab q)) :
    ∃ m < q ^ (2 * (k + 1) * q), Reads k m ρ := by
  obtain ⟨m, hm, h⟩ := digit_exists (q := q) (n := 2 * (k + 1) * q) fun j =>
    evalRawLitG ρ (Fin.ofNat (k + 1) (j.val / q / 2), decide (j.val / q % 2 = 1))
      ⟨j.val % q, Nat.mod_lt _ hq⟩
  refine ⟨m, hm, fun l x => ?_⟩
  have hi : l.1 % (k + 1) < k + 1 := Nat.mod_lt _ (Nat.succ_pos k)
  have hb : l.2.toNat ≤ 1 := l.2.toNat_le
  set b := 2 * (l.1 % (k + 1)) + l.2.toNat with hbdef
  have hj : b * q + x.val < 2 * (k + 1) * q := by
    have h1 : b + 1 ≤ 2 * (k + 1) := by omega
    have h2 := Nat.mul_le_mul_right q h1
    have h3 := x.isLt
    rw [add_mul, one_mul] at h2
    omega
  have e := h ⟨b * q + x.val, hj⟩
  change digit q m (b * q + x.val) = _
  rw [e]
  have h1 : (b * q + x.val) / q = b := by
    rw [mul_comm, Nat.mul_add_div hq, Nat.div_eq_of_lt x.isLt, add_zero]
  have h2 : (b * q + x.val) % q = x.val := by
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt x.isLt]
  have h3 : b / 2 = l.1 % (k + 1) := by omega
  have h4 : decide (b % 2 = 1) = l.2 := by
    rcases hl : l.2 with _ | _ <;> simp only [hbdef, hl, Bool.toNat_false, Bool.toNat_true] <;>
      simp only [decide_eq_false_iff_not, decide_eq_true_eq] <;> omega
  simp only [h1, h2, h3, h4]
  have h5 : Fin.ofNat (k + 1) (l.1 % (k + 1)) = Fin.ofNat (k + 1) l.1 := by
    apply Fin.ext
    simp [Fin.ofNat]
  rw [h5]
  rfl

theorem found_iff (c : Code) (q : ℕ) : Found c q ↔
    ∃ ρ : Fin c.pres.numGens → Equiv.Perm (Lab q), IsRawAction c.pres ρ ∧ ρ c.mark ≠ 1 := by
  constructor
  · rintro ⟨m, _, h1, h2, x, hx, h3⟩
    have hxq := List.mem_range.mp hx
    have hq : 0 < q := by omega
    let ρ := table (q := q) c.1 m hq h1
    have hr : Reads c.1 m ρ := table_reads c.1 m hq h1
    refine ⟨ρ, fun r => Equiv.ext fun y => Fin.ext ?_, fun he => h3 ?_⟩
    · exact (run_reads hr _ y).symm.trans
        (h2 _ (List.getElem_mem r.isLt) y (List.mem_range.mpr y.isLt))
    · have := hr (c.2.1, true) ⟨x, hxq⟩
      rw [this]
      change (ρ c.mark ⟨x, hxq⟩).val = x
      rw [he]
      rfl
  · rintro ⟨ρ, h1, h2⟩
    obtain ⟨x, hx⟩ : ∃ x, ρ c.mark x ≠ x := by
      by_contra h
      push Not at h
      exact h2 (Equiv.ext h)
    have hq : 0 < q := x.pos
    obtain ⟨m, hm, hr⟩ := table_exists hq c.1 ρ
    refine ⟨m, List.mem_range.mpr hm, ?_, ?_, x, List.mem_range.mpr x.isLt, ?_⟩
    · intro i _ y hy
      let y' : Lab q := ⟨y, List.mem_range.mp hy⟩
      constructor
      · have e := hr (i, false) y'
        change cell c.1 q m (i, false) y = _ at e
        rw [e, hr (i, true)]
        simp [evalRawLitG, letter, y']
      · have e := hr (i, true) y'
        change cell c.1 q m (i, true) y = _ at e
        rw [e, hr (i, false)]
        simp [evalRawLitG, letter, y']
    · intro w hw y hy
      obtain ⟨r, hr', rfl⟩ := List.getElem_of_mem hw
      have e := run_reads hr c.2.2[r] ⟨y, List.mem_range.mp hy⟩
      exact e.trans (congrArg (fun p : Equiv.Perm (Lab q) => (p ⟨y, List.mem_range.mp hy⟩).val)
        (h1 ⟨r, hr'⟩))
    · have e := hr (c.2.1, true) x
      rw [e]
      exact fun h => hx (Fin.ext h)

theorem visible_iff_found (c : Code) : Visible c ↔ ∃ q, Found c q :=
  exists_congr fun q => (found_iff c q).symm

end Meaning
end
end DPThresholdBridge
