module
public import wave3.minimum_width.general_jets
@[expose] public section
noncomputable section
namespace Wave3.Width.General
open HigherOrderPDE.Waring.Cone (Plane e v)
open scoped ContDiff
open Filter Topology Finset

lemma inactive {a b c : V} {i j : Fin 5}
    (hs : ∀ i, b i = 0 → c i = 0)
    (h : ∀ t s : ℝ, ∑ i, b i * (a i + t*c i + s*b i)^2 = 0)
    (hp : ∀ r s : ℝ, P (r • b + s • c) = 0)
    (hn : b i * c j - c i * b j ≠ 0) :
    P a = ∑ i, (if b i = 0 then (1:ℝ) else 0) * (a i)^3 := by
  obtain ⟨⟨u,w',k⟩,he,hne⟩ := dependence a b c h
  have rel (l : Fin 5) (hl : b l ≠ 0) : u*a l + w'*c l + k*b l = 0 := by
    simpa [col,hl] using congrFun he l
  have hu : u ≠ 0 := by
    intro hz
    have e' (l : Fin 5) : w'*c l + k*b l = 0 := by
      by_cases hl : b l = 0
      · simp [hl,hs l hl]
      simpa [hz] using rel l hl
    have hw : w' = 0 := by
      apply (mul_eq_zero.mp (show w'*(b i * c j - c i * b j) = 0 by
        linear_combination b i * e' j - b j * e' i)).resolve_right hn
    have hk : k = 0 := by
      apply (mul_eq_zero.mp (show k*(b i * c j - c i * b j) = 0 by
        linear_combination c j * e' i - c i * e' j)).resolve_right hn
    exact hne (by simp [hz,hw,hk])
  conv_rhs => rw [←add_zero (∑ l, _)] ; rhs ; rw [←hp (-k/u) (-w'/u)]
  unfold P
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro l _
  by_cases hl : b l = 0
  · simp [hl,hs l hl]
  have ha : a l = -k/u*b l + -w'/u*c l := by
    field_simp
    linear_combination rel l hl
  simp [hl,ha]

lemma stable {f : Plane → V} (hf : Continuous f) {g : Plane → ℝ}
    (hg : Continuous g) {p : Plane} (hp : g p ≠ 0) :
    ∃ x, ∀ᶠ y in 𝓝 x, g y ≠ 0 ∧ ∀ i, f x i = 0 ↔ f y i = 0 := by
  classical
  let S (x : Plane) := univ.filter fun i => f x i ≠ 0
  let Q (k : ℕ) := ∃ x, g x ≠ 0 ∧ (S x).card = k
  have hb (x : Plane) : (S x).card ≤ Fintype.card (Fin 5) := card_le_univ _
  obtain ⟨x,hg',hx⟩ := Nat.findGreatest_spec (P := Q) (hb p) ⟨p,hp,rfl⟩
  have hmax (y : Plane) (hy : g y ≠ 0) : (S y).card ≤ (S x).card := by
    rw [hx]
    by_contra! h
    exact Nat.findGreatest_is_greatest h (hb y) ⟨y,hy,rfl⟩
  have hev : ∀ᶠ y in 𝓝 x, ∀ i, f x i ≠ 0 → f y i ≠ 0 := by
    rw [eventually_all]
    intro i
    by_cases h : f x i = 0
    · simp [h]
    have hc : ContinuousAt (fun y => f y i) x := (continuous_apply i).continuousAt.comp
      hf.continuousAt
    exact (hc.eventually_ne h).mono (fun y hy _ => hy)
  refine ⟨x,?_⟩
  filter_upwards [hev,hg.continuousAt.eventually_ne hg'] with y hy hgy
  refine ⟨hgy,fun i => ?_⟩
  have hs : S x ⊆ S y := fun j hj => mem_filter.mpr
    ⟨mem_univ _,hy _ (mem_filter.mp hj).2⟩
  have he := eq_of_subset_of_card_le hs (hmax y hgy)
  have he' : i ∉ S x ↔ i ∉ S y := by rw [he]
  simpa [S] using he'

variable {H : Plane → V}
lemma vanish (hs : ContDiff ℝ ∞ H) {p : Plane} {i : Fin 5}
    (h : ∀ᶠ z in 𝓝 p, B H z i = 0) : C H p i = 0 ∧ A (B H) p i = 0 := by
  obtain ⟨x,y⟩ := p
  have cy : ContinuousAt (fun t : ℝ => (x,t)) y := by fun_prop
  have cx : ContinuousAt (fun t : ℝ => (t,y)) x := by fun_prop
  exact ⟨(hasDerivAt_pi.mp (dy (smoothB hs) x y) i).unique
      ((hasDerivAt_const _ _).congr_of_eventuallyEq (cy.eventually h)),
    (hasDerivAt_pi.mp (dx (smoothB hs) x y) i).unique
      ((hasDerivAt_const _ _).congr_of_eventuallyEq (cx.eventually h))⟩

lemma nullform (hs : ContDiff ℝ ∞ H) (h : Realizes H) (hp : NullPlane H)
    (z : Plane) (t s : ℝ) :
    ∑ i, B H z i * (A H z i + t*C H z i + s*B H z i)^2 = 0 := by
  obtain ⟨_,h1,h2,h3⟩ := jets h z
  have h4 := (nonvanish hs h z).2
  obtain ⟨_,h5,h6,_⟩ := mix (a:=B H z) (b:=C H z) (y:=0) (fun u => by
    simpa using hp z 1 u)
  calc
    _ = T (A H z) (A H z) (B H z) + (2*t)*T (A H z) (B H z) (C H z) +
        (2*s)*T (A H z) (B H z) (B H z) + t^2*T (B H z) (C H z) (C H z) +
        (2*t*s)*T (B H z) (B H z) (C H z) + s^2*P (B H z) := by
      simp only [T,P,mul_sum,←sum_add_distrib]
      apply sum_congr rfl
      intros
      ring
    _ = 0 := by rw [h1,h2,h3,h4,h5,h6]; ring

lemma parallel (hs : ContDiff ℝ ∞ H) (h : Realizes H) (hp : NullPlane H)
    (z : Plane) (i j : Fin 5) : B H z i * C H z j - C H z i * B H z j = 0 := by
  by_contra hn
  have hb := (smoothB hs).continuous
  have hc : Continuous (C H) := (smoothB (smoothB hs)).continuous
  have hg : Continuous (fun t => B H t i * C H t j - C H t i * B H t j) := by fun_prop
  obtain ⟨⟨x,y⟩,he⟩ := stable hb hg hn
  let w' (l : Fin 5) : ℝ := if B H (x,y) l = 0 then 1 else 0
  have hz : ∀ᶠ p in 𝓝 (x,y), ∑ l, w' l * (A H p l)^3 = p.2 := by
    filter_upwards [he,he.eventually_nhds] with p h₁ h₂
    have supp (l : Fin 5) (hl : B H p l = 0) : C H p l = 0 :=
      (vanish hs (h₂.mono fun _ hr => (hr.2 l).mp ((h₁.2 l).mpr hl))).1
    rw [←(jets h p).1, inactive supp (nullform hs h hp p) (hp p) h₁.1]
    apply sum_congr rfl
    intro l _
    simp only [w',h₁.2 l]
  have cy : ContinuousAt (fun t : ℝ => (x,t)) y := by fun_prop
  have d := HasDerivAt.fun_sum (u:=univ) fun l _ =>
    ((hasDerivAt_pi.mp (mixed hs x y) l).pow 3).const_mul (w' l)
  have ex := d.unique ((hasDerivAt_id' y).congr_of_eventuallyEq (cy.eventually hz))
  have ev (l : Fin 5) : w' l * (↑(3:ℕ) * A H (x,y) l ^ (3-1) * A (B H) (x,y) l) = 0 := by
    by_cases hl : B H (x,y) l = 0
    · have dd := (vanish hs (he.mono fun _ hr => (hr.2 l).mp hl)).2
      simp [dd]
    · simp [w',hl]
  rw [sum_eq_zero (fun l _ => ev l)] at ex
  exact zero_ne_one ex
end Wave3.Width.General
