module

public import Gromov.CurvedNonlinear.Remaining.DeterminantForm
public import Mathlib.RingTheory.Nakayama

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Frontier

open Module Weights

variable {n : ℕ} {A : Type} [CommRing A] [Algebra ℚ A] {K : Type} [Field K]

namespace StarData

variable (S : StarData n A) {p : A →+* K} {I : Ideal A}

lemma square_zero (h : I ≤ RingHom.ker p) {x : A} (hx : x ∈ I^2) (z : A) :
    p (S.star1 x z) = 0 ∧ p (S.star1 z x) = 0 := by
  rw [sq] at hx
  refine Submodule.mul_induction_on (C := fun x => p (S.star1 x z) = 0 ∧
    p (S.star1 z x) = 0) hx ?_ ?_
  · intro a ha b hb
    have ea : p a = 0 := h ha
    have eb : p b = 0 := h hb
    simp [S.star1_mul_left, S.star1_mul_right, ea, eb]
  · intro a b ha hb
    simp [S.star1_add_left, S.star1_add_right, ha, hb]

lemma congr_square (h : I ≤ RingHom.ker p) {x y u v : A}
    (hx : x-u ∈ I^2) (hy : y-v ∈ I^2) : p (S.star1 x y) = p (S.star1 u v) := by
  have ha := (S.square_zero h hx y).1
  have hb := (S.square_zero h hy u).2
  simp only [sub_eq_add_neg, star1_add_left, star1_add_right, star1_neg_left, star1_neg_right,
    map_add, map_neg] at ha hb
  rw [← sub_eq_add_neg, sub_eq_zero] at ha hb
  exact ha.trans hb

end StarData

namespace Minor

variable (F : Minor A) (S : StarData n A) (p : A →+* K) (m : ℕ)

abbrev weight := Pure (F.operator S) (sub (F.tangent S ^ m))

inductive Ordered : A → K → K → Prop
  | small {r : A} : r ∈ F.tangent S ^ m → Ordered r 0 0
  | pair {x y : A} {k l : ℤ} : k < 0 → 0 < l → F.weight S m k x → F.weight S m l y →
      Ordered (x*y) (p (S.star1 x y)) (p (S.star1 y x))
  | add {a b : A} {u v w t : K} : Ordered a u v → Ordered b w t → Ordered (a+b) (u+w) (v+t)
  | neg {a : A} {u v : K} : Ordered a u v → Ordered (-a) (-u) (-v)

def Part (z : A) : Prop :=
  ∃ x y, z = x + y ∧ F.Ordered S p m x 0 0 ∧ F.weight S m 0 x ∧
    Sum (F.operator S) (sub (F.tangent S ^ m)) ⊤ (fun i => i ≠ 0) y

variable {F S p m} {z z' : A}

lemma Part.add (h : F.Part S p m z) (g : F.Part S p m z') : F.Part S p m (z+z') := by
  obtain ⟨x, y, rfl, hx, hp, hy⟩ := h
  obtain ⟨x', y', rfl, hx', hp', hy'⟩ := g
  exact ⟨x+x', y+y', add_add_add_comm .., by simpa using hx.add hx',
    hp.add hp' ((F.filtration S).power m), hy.add hy'⟩

lemma Part.ordered (h : F.Part S p m z) (hz : F.weight S m 0 z) : F.Ordered S p m z 0 0 := by
  obtain ⟨x, y, rfl, hx, hp, hy⟩ := h
  have hs := (F.filtration S).power m
  have hw := hz.sub hp hs
  rw [add_sub_cancel_left] at hw
  have h0 := hw.disjoint hy hs (fun _ i => i)
  simpa using hx.add (.small h0)

lemma part_zero : F.Part S p m 0 :=
  ⟨0, 0, (zero_add _).symm, .small (Ideal.zero_mem _), pure_of_mem (Submodule.zero_mem _), .zero⟩

lemma part_pair (hn : F.Normal S p) (hm : 2 ≤ m)
    {x y : A} {k : ℤ} (hk : k ≠ 0) (hx : F.weight S m k x) (hy : y ∈ (F.tangent S)^2) :
    F.Part S p m (x*y) := by
  let T := F.tangent S
  have hs := (F.filtration S).power m
  obtain ⟨a, b, rfl, _, ha, hb⟩ := ((F.filtration S).split m y).split hs (-k)
  have he : sub (T^m) ≤ sub (T^2) := Ideal.pow_le_pow_right hm
  have ha' : a ∈ T^2 := by
    have hs' := (F.filtration S).power 2
    have h₀ := (pure_of_mem (k := -k) hy).sub (ha.enlarge he) hs'
    rw [add_sub_cancel_left] at h₀
    have h₁ := h₀.disjoint (hb.enlarge he) hs' (fun _ i => i.2)
    simpa using (T^2).sub_mem hy h₁
  obtain ⟨h₁, h₂⟩ := S.square_zero hn.tangent_le ha' x
  refine ⟨x*a, x*b, mul_add .., ?_, ?_, ?_⟩
  · rcases lt_or_gt_of_ne hk with h | h
    · simpa only [h₁, h₂] using Ordered.pair (p := p) h (neg_pos.mpr h) hx ha
    · simpa only [h₁, h₂, mul_comm a x] using Ordered.pair (p := p) (neg_neg_of_pos h) h ha hx
  · simpa using hx.times ha (F.product S) hs
  · clear hy ha'
    induction hb with
    | zero => rw [mul_zero]; exact .zero
    | @one z l _ hl hz =>
      exact .one Submodule.mem_top (by have := hl.2; omega : k+l ≠ 0) (hx.times hz (F.product S) hs)
    | add _ _ h₁ h₂ => rw [mul_add]; exact h₁.add h₂


def generators (F : Minor A) (S : StarData n A) (m : ℕ) : Set A :=
  {z | ∃ k, k ≠ 0 ∧ F.weight S m k z}

lemma lifted_entries (hn : F.Normal S p) (hu : ∀ a, p a ≠ 0 → IsUnit a) :
    F.entries ≤ Ideal.span (F.generators S m) := by
  let P := Ideal.span (F.generators S m)
  let T := F.tangent S
  have lift : ∀ {x : A} {k : ℤ}, k ≠ 0 →
      Pure (F.operator S) (sub (F.entries * T)) k x → x ∈ P ⊔ T * F.entries := by
    intro x k hk hx
    obtain ⟨a, ha, he⟩ := (F.filtration S).lift (F.stable_error S) hx m
    rw [mul_comm] at he
    exact Submodule.mem_sup.mpr ⟨a, Ideal.subset_span ⟨k, hk, ha⟩, x-a, he, add_sub_cancel ..⟩
  have h : F.entries ≤ P ⊔ T * F.entries := by
    rw [entries, Ideal.span_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact lift (by decide) (F.pure_a S)
    · exact lift (by decide) (F.pure_b S)
    · exact lift (by decide) (F.pure_c S)
    · exact lift (by decide) (F.pure_d S)
  have he : F.entries.FG := Submodule.fg_span (by simp)
  obtain ⟨r, hr, hP⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    (I := T) (N := P) he le_rfl h
  have hr' : p (r-1) = 0 := hn.tangent_le hr
  rw [map_sub, map_one, sub_eq_zero] at hr'
  intro x hx
  exact (P.unit_mul_mem_iff_mem (hu r (hr' ▸ one_ne_zero))).mp
    (hP (Submodule.smul_mem_pointwise_smul x r F.entries hx))

lemma part_error (hn : F.Normal S p) (hu : ∀ a, p a ≠ 0 → IsUnit a) (hm : 2 ≤ m)
    (hz : z ∈ F.entries * (F.tangent S)^2) : F.Part S p m z := by
  let I := F.tangent S ^ 2
  refine Submodule.mul_induction_on (C := F.Part S p m) hz ?_ (fun _ _ => Part.add)
  intro x hx
  have hx' := lifted_entries (m := m) hn hu hx
  refine Submodule.span_induction (p := fun x _ => ∀ y ∈ I, F.Part S p m (x*y))
    ?_ ?_ ?_ ?_ hx'
  · rintro a ⟨k, hk, ha⟩ y hy
    exact part_pair hn hm hk ha hy
  · intro y _
    rw [zero_mul]
    exact part_zero
  · intro a b _ _ ha hb y hy
    rw [add_mul]
    exact (ha y hy).add (hb y hy)
  · intro r a _ ha y hy
    rw [smul_eq_mul, mul_comm r a, mul_assoc]
    exact ha _ (I.mul_mem_left r hy)


lemma lift_pair (hn : F.Normal S p)
    {x y : A} (hx : x ∈ F.entries) (hy : y ∈ F.entries)
    (h₁ : Pure (F.operator S) (sub (F.entries * F.tangent S)) (-1) x)
    (h₂ : Pure (F.operator S) (sub (F.entries * F.tangent S)) 1 y) (m : ℕ) :
    ∃ r, F.Ordered S p m r (p (S.star1 x y)) (p (S.star1 y x)) ∧ F.weight S m 0 r ∧
      x*y - r ∈ F.entries * (F.tangent S)^2 := by
  obtain ⟨a, ha, he⟩ := (F.filtration S).lift (F.stable_error S) h₁ m
  obtain ⟨b, hb, hf⟩ := (F.filtration S).lift (F.stable_error S) h₂ m
  have ht : F.entries * F.tangent S ≤ (F.tangent S)^2 := by
    rw [sq]; exact mul_le_mul_left (F.entries_le S) _
  refine ⟨a*b, ?_, ?_, ?_⟩
  · rw [S.congr_square hn.tangent_le (ht he) (ht hf),
      S.congr_square hn.tangent_le (ht hf) (ht he)]
    exact .pair (by decide) (by decide) ha hb
  · exact ha.times hb (F.product S) ((F.filtration S).power m)
  · have hb' : b ∈ F.entries := by
      simpa using F.entries.sub_mem hy (Ideal.mul_le_left hf)
    rw [show x*y - a*b = x*(y-b) + b*(x-a) by ring]
    exact (F.entries * (F.tangent S)^2).add_mem (Ideal.mul_mem_mul hx (ht hf))
      (Ideal.mul_mem_mul hb' (ht he))

theorem ordered_det (hn : F.Normal S p) (hu : ∀ a, p a ≠ 0 → IsUnit a) (hm : 2 ≤ m) :
    F.Ordered S p m F.det (p (F.correction S)) (p (F.correction S) - 2) := by
  obtain ⟨r, hr, wr, er⟩ := lift_pair hn F.mem_a F.mem_d (F.pure_a S) (F.pure_d S) m
  obtain ⟨s, hs, ws, es⟩ := lift_pair hn F.mem_c F.mem_b (F.pure_c S) (F.pure_b S) m
  have h : F.Ordered S p m (r - s) (p (F.correction S)) (p (F.correction S) - 2) := by
    have e₁ := hn.ad
    have e₂ := hn.bc
    simp only [StarData.bracket, map_sub] at e₁ e₂
    have et : p (F.correction S) - 2 = p (S.star1 F.d F.a) - p (S.star1 F.b F.c) := by
      rw [correction, map_sub]
      linear_combination e₁ + e₂
    rw [et, correction, map_sub, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg]
    exact hr.add hs.neg
  have he : F.det - (r-s) ∈ F.entries * (F.tangent S)^2 := by
    rw [det, sub_sub_sub_comm]
    exact (F.entries * (F.tangent S)^2).sub_mem er es
  have ht := (F.filtration S).power m
  have g := (part_error hn hu hm he).ordered ((F.pure_det S).sub (wr.sub ws ht) ht)
  simpa only [add_sub_cancel, add_zero] using h.add g

end Minor

end Gromov.CurvedNonlinear.Frontier
end
