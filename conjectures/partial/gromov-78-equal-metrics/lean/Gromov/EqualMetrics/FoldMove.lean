module

public import Gromov.EqualMetrics.FoldRays

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Topology

namespace Gromov.EqualMetrics.Folding

variable {n q k : ℕ}
open Set AffineMap
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {f : E → F} {K : Set E}
    {a x y z : E} {b : F} {t r : ℝ}
variable {W : Set E}


open Classical in
def adjust (f : E → F) (a : E) (b : F) (W : Set E) (x : E) : F :=
  if x ∈ W then
    if x = a then b else
    if dist b (f x) ≤ dist a x then f x else
    if h : ∃ v, ∃ y t, Ray f a b x y t ∧ v = lineMap b (f y) t then h.choose else f x
  else f x

lemma adjust_out (h : x ∉ W) : adjust f a b W x = f x := by simp [adjust,h]

lemma adjust_at (h : a ∈ W) : adjust f a b W a = b := by simp [adjust,h]

lemma adjust_stay (h : dist b (f x) ≤ dist a x) : adjust f a b W x = f x := by
  by_cases ha : x = a
  · subst x
    have e : b = f a := dist_eq_zero.mp (le_antisymm (by simpa using h) dist_nonneg)
    simp [adjust,e]
  · simp [adjust,ha,h]

def Guard (f : E → F) (K : Set E) (a : E) (b : F) (W : Set E) : Prop :=
  ∀ x ∈ K, x ∉ W → dist b (f x) ≤ dist a x

def Exit (K : Set E) (a : E) (W : Set E) : Prop :=
  ∀ x ∈ K, x ≠ a → ∃ t : ℝ, 1 ≤ t ∧ lineMap a x t ∈ K ∧ lineMap a x t ∉ W

lemma Ray.update (h : Ray f a b x y t) (hg : Guard f K a b W) (hx : x ∈ K) :
    adjust f a b W x = lineMap b (f y) t := by
  by_cases hs : dist b (f x) ≤ dist a x
  · exact (adjust_stay hs).trans (h.eq_old hs)
  have hw : x ∈ W := by_contra fun hh => hs (hg x hx hh)
  by_cases ha : x = a
  · subst x
    exact (adjust_at hw).trans h.at_base.symm
  have he : ∃ v, ∃ y t, Ray f a b x y t ∧ v = lineMap b (f y) t := ⟨_,_,_,h,rfl⟩
  rw [adjust,ite_eq_left hw,ite_eq_right ha,ite_eq_right hs,dite_eq_left he]
  obtain ⟨z,r,hr,he'⟩ := he.choose_spec
  exact he'.trans (hr.unique h ha)

omit [InnerProductSpace ℝ F] in
lemma meet_boundary (h : Tiled f K) (hk : Convex ℝ K) (ha : a ∈ K)
    (hg : Guard f K a b W) (he : Exit K a W) (hx : x ∈ K)
    (hn : x ≠ a) (hs : dist a x < dist b (f x)) :
    ∃ y ∈ K, dist b (f y) = dist a y ∧
      ∃ t ∈ Icc (0:ℝ) 1, lineMap a y t = x := by
  obtain ⟨r,hr,hy,hw⟩ := he x hx hn
  let L : ℝ → E := lineMap a x
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hL : MapsTo L (Icc 1 r) K := by
    intro u hu
    have hu' : u/r ∈ Icc (0:ℝ) 1 := ⟨div_nonneg (zero_le_one.trans hu.1) hr0.le,
      (div_le_one hr0).mpr hu.2⟩
    simpa [lineMap_lineMap_right,div_mul_cancel₀ _ hr0.ne'] using hk.lineMap_mem ha hy hu'
  have hc : ContinuousOn (fun s => dist b (f (L s)) - dist a (L s)) (Icc 1 r) := by
    have hf := h.cont.comp (line_cont a x).continuousOn hL
    exact (continuous_dist.comp_continuousOn (continuousOn_const.prodMk hf)).sub
      (continuous_dist.comp_continuousOn (continuousOn_const.prodMk (line_cont a x).continuousOn))
  obtain ⟨s,hu,hu'⟩ := intermediate_value_Icc' hr hc
    (show (0:ℝ) ∈ Icc _ _ from ⟨sub_nonpos.mpr (hg _ hy hw),
      sub_nonneg.mpr (by simpa [L] using hs.le)⟩)
  have hu0 : 0 < s := zero_lt_one.trans_le hu.1
  refine ⟨L s,hL hu,sub_eq_zero.mp hu',s⁻¹,⟨by positivity,inv_le_one_of_one_le₀ hu.1⟩,?_⟩
  simp [L,lineMap_lineMap_right,hu0.ne']


def keepPart (f : E → F) (a : E) (b : F) (A : Set E) : Set E :=
  {x | x ∈ A ∧ dist b (f x) ≤ dist a x}

def conePart (f : E → F) (a : E) (b : F) (A : Set E) : Set E :=
  (fun p : E × ℝ => lineMap a p.1 p.2) ''
    ({y | y ∈ A ∧ dist b (f y) = dist a y} ×ˢ Icc (0:ℝ) 1)

lemma Tiled.keep (h : Tiled f K) {A : Set E} (hA : A ⊆ K) (hp : Piece f A) :
    keepPart f a b A ⊆ K ∧ Piece (adjust f a b W) (keepPart f a b A) := by
  refine ⟨fun _ hx => hA hx.1,hp.1.of_isClosed_subset ?_ (fun _ hx => hx.1),?_⟩
  · exact hp.1.isClosed.isClosed_le
      (continuous_dist.comp_continuousOn (continuousOn_const.prodMk (h.cont.mono hA)))
      (continuous_const.dist continuous_id).continuousOn
  · rintro x ⟨hx,hs⟩ y ⟨hy,ht⟩
    rw [adjust_stay hs,adjust_stay ht]
    exact hp.2 x hx y hy

lemma Tiled.cone (h : Tiled f K) (hk : Convex ℝ K) (ha : a ∈ K) (hg : Guard f K a b W)
    {A : Set E} (hA : A ⊆ K) (hp : Piece f A) :
    conePart f a b A ⊆ K ∧ Piece (adjust f a b W) (conePart f a b A) := by
  refine ⟨?_,?_,?_⟩
  · rintro _ ⟨⟨y,t⟩,⟨⟨hy,_⟩,ht⟩,rfl⟩
    exact hk.lineMap_mem ha (hA hy) ht
  · have hc : IsCompact {y | y ∈ A ∧ dist b (f y) = dist a y} :=
      hp.1.of_isClosed_subset (hp.1.isClosed.isClosed_eq
        (continuous_dist.comp_continuousOn (continuousOn_const.prodMk (h.cont.mono hA)))
        (continuous_const.dist continuous_id).continuousOn) (fun _ hx => hx.1)
    refine (hc.prod isCompact_Icc).image ?_
    simp only [lineMap_apply_module]
    fun_prop
  · rintro _ ⟨⟨y,t⟩,⟨⟨hy,hey⟩,ht⟩,rfl⟩ _ ⟨⟨z,r⟩,⟨⟨hz,hez⟩,hr⟩,rfl⟩
    have ry := Ray.from_cell h hk ha (hA hy) hey ht
    have rz := Ray.from_cell h hk ha (hA hz) hez hr
    change dist (adjust f a b W (lineMap a y t)) (adjust f a b W (lineMap a z r)) = _
    rw [ry.update hg (hk.lineMap_mem ha (hA hy) ht),rz.update hg (hk.lineMap_mem ha (hA hz) hr)]
    exact radial_dist hey hez (hp.2 y hy z hz) t r

lemma Tiled.move (h : Tiled f K) (hk : Convex ℝ K) (ha : a ∈ K)
    (hg : Guard f K a b W) (he : Exit K a W) : Tiled (adjust f a b W) K := by
  obtain ⟨S,hs,hp,hc⟩ := h
  have H : Tiled f K := ⟨S,hs,hp,hc⟩
  refine ⟨insert {a} ((keepPart f a b '' S) ∪ (conePart f a b '' S)),
    ((hs.image _).union (hs.image _)).insert _,?_,?_⟩
  · rintro A (rfl | (⟨A,hA,rfl⟩ | ⟨A,hA,rfl⟩))
    · exact ⟨singleton_subset_iff.mpr ha,isCompact_singleton,by simp⟩
    · exact H.keep (hp A hA).1 (hp A hA).2
    · exact H.cone hk ha hg (hp A hA).1 (hp A hA).2
  · intro x hx
    by_cases hn : x = a
    · exact ⟨{a},Or.inl rfl,hn⟩
    rcases le_or_gt (dist b (f x)) (dist a x) with hs | hs
    · obtain ⟨A,hA,hxA⟩ := hc x hx
      exact ⟨_,Or.inr (Or.inl ⟨A,hA,rfl⟩),hxA,hs⟩
    · obtain ⟨y,hy,hy',t,ht,ht'⟩ := meet_boundary H hk ha hg he hx hn hs
      obtain ⟨A,hA,hyA⟩ := hc y hy
      exact ⟨_,Or.inr (Or.inr ⟨A,hA,rfl⟩),(y,t),⟨⟨hyA,hy'⟩,ht⟩,ht'⟩

omit [InnerProductSpace ℝ E] [InnerProductSpace ℝ F] in
lemma Tiled.congr {g : E → F} (h : Tiled f K) (hfg : EqOn f g K) : Tiled g K := by
  obtain ⟨S,hs,hp,hc⟩ := h
  refine ⟨S,hs,?_,hc⟩
  intro A hA
  obtain ⟨hsub,hc,hd⟩ := hp A hA
  refine ⟨hsub,hc,fun x hx y hy => ?_⟩
  rw [← hfg (hsub hx),← hfg (hsub hy),hd x hx y hy]
end Gromov.EqualMetrics.Folding
end
