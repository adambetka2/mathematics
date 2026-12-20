module

public import gromov.lifting.time
public import gromov.lifting.holder

@[expose] public section

/-! One compactly supported parametric inverse with a common clock, starting at an exact solution. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets Gromov.Nash

namespace Gromov.Lifting

variable {n q k j : ℕ} {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q]
  [CompactSpace P] {K L : Set (R n)}
  {X : Time × P → R n → R q} {g : Time × P → R n → Mat n}

open Metric

lemma Family.spatial {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Q → R n → F} {p : Q} {x : R n} (h : Family f p x) : Reg (f p) x :=
  (continuousAt_const (y := p) |>.prodMk_nhds (continuousAt_id (x := x))).eventually h.reg

lemma uniform_guard (S : Machine n q k) (hL : IsCompact L) (hx : On L X)
    (hi : ∀ a, ∀ x ∈ L, jet k (X (0,a)) x ∈ S.domain) :
    ∃ (W : S.Region) (δ : ℝ), 0 < δ ∧
      ∀ᶠ t in 𝓝 (0 : Time), ∀ p, ∀ x ∈ L, ∀ v : R n → R q, ContDiffAt ℝ ∞ v x →
        Control k v x δ → jet k (X (t,p)+v) x ∈ W.carrier := by
  let : ProperSpace (Tower n k (R q)) := FiniteDimensional.proper ℝ _
  let f := fun z : P × R n => jet k (X (0,z.1)) z.2
  have hc : IsCompact (f '' (univ ×ˢ L)) := by
    refine (isCompact_univ.prod hL).image_of_continuousOn (fun z hz => ?_)
    have hu : Continuous (fun w : P × R n => (((0 : Time),w.1),w.2)) :=
      (continuous_const.prodMk continuous_fst).prodMk continuous_snd
    exact (show ContinuousAt f z from
      ((hx (0,z.1) z.2 hz.2).jets k).tendsto.comp hu.continuousAt.tendsto).continuousWithinAt
  obtain ⟨η,hη,hh⟩ := hc.exists_cthickening_subset_open S.isOpen
    (image_subset_iff.mpr fun z hz => hi _ _ hz.2)
  have he : ∀ᶠ t in 𝓝 (0 : Time), ∀ p, ∀ x ∈ L, dist (jet k (X (t,p)) x) (f (p,x)) < η/2 := by
    refine over_set (B := fun z => dist (jet k (X z.1) z.2) (f (z.1.2,z.2)) < η/2) hL ?_
    intro p x hy
    have hu : Continuous (fun w : (Time × P) × R n => (((0 : Time),w.1.2),w.2)) :=
      (continuous_const.prodMk continuous_fst.snd).prodMk continuous_snd
    have h := (hx (0,p) x hy).jets k
    have hv : ContinuousAt (fun w : (Time × P) × R n => f (w.1.2,w.2)) ((0,p),x) :=
      h.tendsto.comp (hu.continuousAt (x := ((0,p),x))).tendsto
    exact (h.dist hv).eventually (gt_mem_nhds (by simp [f]; positivity))
  refine ⟨⟨_,hc.cthickening,hh⟩,η/2,by positivity,?_⟩
  filter_upwards [he] with t ht
  intro p x hy v hv hb
  apply closedBall_subset_cthickening (mem_image_of_mem f (show (p,x) ∈ univ ×ˢ L from ⟨trivial,hy⟩)) η
  rw [mem_closedBall,dist_eq_norm_sub,jet_add (hx _ _ hy).atPt hv,add_sub_right_comm]
  exact (norm_add_le _ _).trans ((add_le_add (show ‖jet k (X (t,p)) x - f (p,x)‖ ≤ η/2 by
    rw [← dist_eq_norm_sub]; exact (ht p x hy).le) (control_iff.mp hb)).trans (by linarith))

lemma uniform_error (hK : IsCompact K) (hKL : K ⊆ L) (hx : On L X) (hg : On L g)
    (ho : ∀ a, ∀ x ∉ K, g a x = phi (X a) x) (he : ∀ p, g (0,p) = phi (X (0,p)))
    (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 (0 : Time), ∀ p, Small k (g (t,p) - phi (X (t,p))) ε := by
  let e := fun a => g a - phi (X a)
  have H : ∀ᶠ t in 𝓝 (0 : Time), ∀ p, ∀ x ∈ K, ‖jet k (e (t,p)) x‖ < ε := by
    refine over_set (B := fun z => ‖jet k (e z.1) z.2‖ < ε) hK ?_
    intro p x hy
    have hu := ((hg (0,p) x (hKL hy)).sub (hx _ _ (hKL hy)).metric).jets k
    exact hu.norm.eventually (gt_mem_nhds (by
      change ‖jet k (g (0,p) - phi (X (0,p))) x‖ < ε
      rw [he,sub_self,jet_zero (EventuallyEq.refl _ _),norm_zero]
      exact hε))
  filter_upwards [H] with t ht
  intro p x
  apply control_iff.mpr
  by_cases hy : x ∈ K
  · exact (ht p x hy).le
  have h : Off K (e (t,p)) := fun y h => sub_eq_zero.mpr (ho _ y h)
  change ‖jet k (e (t,p)) x‖ ≤ ε
  rw [jet_zero (h.near hK.isClosed hy),norm_zero]
  exact hε.le

theorem local_estimate (S : Machine n q k) (hK : IsCompact K) (hL : IsCompact L)
    (hKL : K ⊆ interior L) (hx : On L X) (hg : On L g)
    (hi : ∀ p, ∀ x ∈ L, jet k (X (0,p)) x ∈ S.domain)
    (hs : ∀ a, ∀ x ∈ L, ∀ᶠ y in 𝓝 x, ∀ i j, g a y i j = g a y j i)
    (ho : ∀ a, ∀ x ∉ K, g a x = phi (X a) x) (he : ∀ p, g (0,p) = phi (X (0,p))) :
    ∃ (r : Clip) (u : Time × P → R n → R q), (∀ a x, Family u a x) ∧
      (∀ a, Off L (u a)) ∧ (∀ a, phi (X (r.re a) + u a) = g (r.re a)) ∧
      (∀ a, g (r.re a) = phi (X (r.re a)) → u a = 0) ∧
      ∀ j, ∃ C : ℝ, 0 ≤ C ∧ ∀ a z, 0 ≤ z →
        Small k (g (r.re a) - phi (X (r.re a))) (z^4) → Bound j (u a) (C*z^3) := by
  obtain ⟨W,η,hη,hW⟩ := uniform_guard S hL hx hi
  obtain ⟨d,hd,hL'⟩ := hK.exists_cthickening_subset_open isOpen_interior hKL
  obtain ⟨D,hD⟩ := W.compact.exists_bound_of_continuousOn
    (S.regular.continuousOn.mono W.inside)
  obtain ⟨B,hB,h⟩ := uniform_bounds hL hx hg (order (k+1))
  let δ := min (d/2) η
  have hp : 0 < δ := by unfold δ; positivity
  have hδd : δ ≤ d/2 := min_le_left _ _
  let Z : Setup S (k+1) := ⟨le_rfl,K,hK,δ,hp,W,max 0 D,le_max_left _ _,
    fun z hz => (hD z hz).trans (le_max_right _ _),B,hB⟩
  have hw : Z.outer ⊆ L := (cthickening_mono (show δ*2 ≤ d by linarith) K).trans
    (hL'.trans interior_subset)
  obtain ⟨c,H⟩ := Z.run
  have ha := uniform_error hK (hKL.trans interior_subset) hx hg ho he k
    (one_div_pos.mpr (pow_pos (c.pos 0) (power (k+1))))
  obtain ⟨r,hr⟩ := clip (hW.and ha)
  have hu : Batch Z c (X ∘ r.re) (g ∘ r.re) := by
    refine ⟨?_,fun a x h' => (hx (r.re a) x (hw h')).reparam r.continuous.continuousAt rfl,
      fun a x h' => (hg (r.re a) x (hw h')).reparam r.continuous.continuousAt rfl⟩
    rintro ⟨t,p⟩
    refine H ⟨fun x hy => (hx _ x (hw hy)).spatial,fun x hy => (hg _ x (hw hy)).spatial,
      fun x hy => hs _ x (hw hy),ho _,fun x hy => h _ x (hw hy),?_⟩ ((hr t).2 p)
    exact fun x hy v hv hb => (hr t).1 p x (hw hy) v hv
      (hb.mono (Nat.le_succ _) (min_le_right _ _))
  refine ⟨r,fun a => solution S c (X (r.re a)) (g (r.re a)),hu.limit,
    fun a x hy => (hu.run a).off_outer x (fun h => hy (hw h)),fun a => (hu.run a).exact,?_,hu.holder⟩
  intro a he'
  dsimp only
  rw [he']
  exact stationary S c _

theorem local_inverse (S : Machine n q k) (hK : IsCompact K) (hL : IsCompact L)
    (hKL : K ⊆ interior L) (hx : On L X) (hg : On L g)
    (hi : ∀ p, ∀ x ∈ L, jet k (X (0,p)) x ∈ S.domain)
    (hs : ∀ a, ∀ x ∈ L, ∀ᶠ y in 𝓝 x, ∀ i j, g a y i j = g a y j i)
    (ho : ∀ a, ∀ x ∉ K, g a x = phi (X a) x) (he : ∀ p, g (0,p) = phi (X (0,p))) :
    ∃ (r : Clip) (u : Time × P → R n → R q), (∀ a x, Family u a x) ∧
      (∀ a, Off L (u a)) ∧ (∀ a, phi (X (r.re a) + u a) = g (r.re a)) ∧
      (∀ a, g (r.re a) = phi (X (r.re a)) → u a = 0) := by
  obtain ⟨r,u,h,h₁,h₂,h₃,_⟩ := local_estimate S hK hL hKL hx hg hi hs ho he
  exact ⟨r,u,h,h₁,h₂,h₃⟩

end Gromov.Lifting
end
