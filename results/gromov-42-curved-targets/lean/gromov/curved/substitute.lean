module

public import gromov.curved.jet

@[expose] public section

/-! The jet of a(x,f(φ(x)),g(φ(x))) evaluated smoothly on arbitrary, possibly nonsymmetric towers. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Substitute

variable {n q : ℕ}

variable {k : ℕ} {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {φ : R n → R n} {a : R n × E × F → G} {f : R n → E} {g : R n → F} {x : R n}

abbrev Args (n k : ℕ) (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] := R n × PairJet n k E F

def base (z : Args n k E F) : R n × E × F :=
  (z.1,value n k E z.2.1,value n k F z.2.2)

def cut {m : ℕ} (hm : m ≤ k) : Args n k E F →L[ℝ] Args n m E F :=
  (ContinuousLinearMap.id ℝ _).prodMap (trim m hm)

lemma base_cut {m : ℕ} (hm : m ≤ k) (z : Args n k E F) : base (cut hm z) = base z := by
  simp only [base,value,probe,dite_eq_left (show ([] : List (Fin n)).length ≤ m from Nat.zero_le _),
    dite_eq_left (show ([] : List (Fin n)).length ≤ k from Nat.zero_le _)]
  rfl

def step (φ : R n → R n) (z : Args n (k+1) E F) : R n →L[ℝ] Args n k E F :=
  (ContinuousLinearMap.id ℝ _).prod ((diff n k E F z.2).comp (fderiv ℝ φ z.1))

def atMap (k : ℕ) (φ : R n → R n) (f : R n → E) (g : R n → F) (x : R n) : Args n k E F :=
  (x,both k f g (φ x))

lemma step_eq (hp : ContDiffAt ℝ ∞ φ x) (hf : ContDiffAt ℝ ∞ f (φ x))
    (hg : ContDiffAt ℝ ∞ g (φ x)) (k : ℕ) :
    HasFDerivAt (atMap k φ f g) (step φ (atMap (k+1) φ f g x)) x := by
  have hd : DifferentiableAt ℝ (both k f g) (φ x) :=
    ((jet_smooth hf k).prodMk (jet_smooth hg k)).differentiableAt (by simp)
  have he := (hasFDerivAt_id (𝕜 := ℝ) x).prodMk
    (hd.hasFDerivAt.comp _ (hp.differentiableAt (by simp)).hasFDerivAt)
  rw [diff_jet hf hg] at he
  exact he

lemma step_smooth {z : Args n (k+1) E F} (hp : ContDiffAt ℝ ∞ φ z.1) :
    ContDiffAt ℝ ∞ (step (E := E) (F := F) φ) z := by
  let L := (ContinuousLinearMap.prodₗᵢ (𝕜 := ℝ) (E := R n)
    (F := R n) (G := PairJet n k E F) ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  have hD : ContDiff ℝ ∞ (fun w => diff n k E F w) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := PairJet n (k+1) E F)
      (F := R n →L[ℝ] PairJet n k E F) (diff n k E F)
  have hd := (hD.comp contDiff_snd).contDiffAt (x := z)
  have he := ((hp.fderiv_right (m := ∞) (by simp)).comp (f := Prod.fst) z contDiffAt_fst)
  have hl : ContDiff ℝ ∞ (fun w => L w) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ)
      (E := (R n →L[ℝ] R n) × (R n →L[ℝ] PairJet n k E F))
      (F := R n →L[ℝ] Args n k E F) L
  exact hl.contDiffAt.comp z
    ((contDiffAt_const (c := ContinuousLinearMap.id ℝ (R n))).prodMk (hd.clm_comp he))

def layer (φ : R n → R n) (a : R n × E × F → G) :
    (k : ℕ) → Args n k E F → Layer n G k
  | 0 => fun z => (continuousMultilinearCurryFin0 ℝ (R n) G).symm (a (base z))
  | k+1 => fun z => (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => R n)
      G).symm ((fderiv ℝ (layer φ a k) (cut (Nat.le_succ k) z)).comp (step φ z))

lemma base_smooth : ContDiff ℝ ∞ (@base n k E F _ _ _ _) :=
  contDiff_fst.prodMk (((value n k E).contDiff.comp (contDiff_fst.comp contDiff_snd)).prodMk
    ((value n k F).contDiff.comp (contDiff_snd.comp contDiff_snd)))

lemma smooth_layer (k : ℕ) {z : Args n k E F} (hp : ContDiffAt ℝ ∞ φ z.1)
    (ha : ContDiffAt ℝ ∞ a (base z)) :
    ContDiffAt ℝ ∞ (layer φ a k) z := by
  induction k with
  | zero =>
    let C := (continuousMultilinearCurryFin0 ℝ (R n) G).symm.toContinuousLinearEquiv
    rw [layer]
    exact C.contDiff.contDiffAt.comp z (ha.comp (f := base) z base_smooth.contDiffAt)
  | succ k ih =>
    let C := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => R n)
      G).symm.toContinuousLinearEquiv
    let T : Args n (k+1) E F →L[ℝ] Args n k E F := cut (Nat.le_succ k)
    have hb := ih (z := T z) hp (by rw [show base (T z) = _ from base_cut _ z]; exact ha)
    have hc := (hb.fderiv_right (m := ∞) (by simp)).comp (f := T) z T.contDiff.contDiffAt
    rw [layer]
    exact C.contDiff.contDiffAt.comp z (hc.clm_comp (step_smooth hp))


lemma base_at (k : ℕ) (φ : R n → R n) (f : R n → E) (g : R n → F) (x : R n) :
    base (atMap k φ f g x) = (x,f (φ x),g (φ x)) := by
  simp only [base,atMap,both,value_jet]

lemma read_layer (hp : Nash.Reg φ x) (hf : Nash.Reg f (φ x)) (hg : Nash.Reg g (φ x))
    (ha : Nash.Reg a (x,f (φ x),g (φ x))) (k : ℕ) :
    layer φ a k (atMap k φ f g x) =
      iteratedFDeriv ℝ k (fun y => a (y,f (φ y),g (φ y))) x := by
  induction k generalizing x with
  | zero =>
    simp only [layer,base_at,iteratedFDeriv_zero_eq_comp]
    rfl
  | succ k ih =>
    have ht := step_eq hp.atPt hf.atPt hg.atPt k
    have hc : ContinuousAt (fun y => (y,f (φ y),g (φ y))) x :=
      continuousAt_id.prodMk ((hf.atPt.continuousAt.comp hp.atPt.continuousAt).prodMk
        (hg.atPt.continuousAt.comp hp.atPt.continuousAt))
    have he : layer φ a k ∘ atMap k φ f g =ᶠ[𝓝 x]
        iteratedFDeriv ℝ k (fun y => a (y,f (φ y),g (φ y))) := by
      filter_upwards [eventually_eventually_nhds.mpr hp,hp.atPt.continuousAt.eventually
        (eventually_eventually_nhds.mpr hf),hp.atPt.continuousAt.eventually
        (eventually_eventually_nhds.mpr hg),hc.eventually (eventually_eventually_nhds.mpr ha)]
        with y hy hyf hyg hya
      exact ih hy hyf hyg hya
    have hb := smooth_layer (z := atMap k φ f g x) (a := a) k hp.atPt
      (by rw [base_at]; exact ha.atPt)
    rw [iteratedFDeriv_succ_eq_comp_left,Function.comp_apply,← he.fderiv_eq,
      fderiv_comp _ (hb.differentiableAt (by simp)) ht.differentiableAt,ht.fderiv,layer]
    rfl

lemma zero_layer (φ : R n → R n) (k : ℕ) {z : Args n k E F}
    (ha : a =ᶠ[𝓝 (base z)] 0) : layer φ a k z = 0 := by
  induction k with
  | zero =>
    simp only [layer,ha.eq_of_nhds]
    exact map_zero _
  | succ k ih =>
    let T : Args n (k+1) E F →L[ℝ] Args n k E F := cut (Nat.le_succ k)
    have he : layer φ a k =ᶠ[𝓝 (T z)] 0 := by
      have hh : a =ᶠ[𝓝 (base (T z))] 0 := by
        rw [show base (T z) = _ from base_cut _ z]
        exact ha
      filter_upwards [base_smooth.continuous.continuousAt.eventually
        (eventually_eventually_nhds.mpr hh)] with y hy
      exact ih hy
    simp only [layer]
    rw [he.fderiv_eq]
    simp
    exact map_zero (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => R n) G).symm.toContinuousLinearEquiv

def lift (φ : R n → R n) (a : R n × E × F → G) (k : ℕ) (z : Args n k E F) :
    Tower n k G := fun i =>
  layer φ a i.val (cut (Nat.le_of_lt_succ i.isLt) z)

lemma smooth {z : Args n k E F} (hp : ContDiffAt ℝ ∞ φ z.1)
    (ha : ContDiffAt ℝ ∞ a (base z)) :
    ContDiffAt ℝ ∞ (lift φ a k) z := by
  apply contDiffAt_pi.mpr
  intro i
  let T : Args n k E F →L[ℝ] Args n i.val E F := cut (Nat.le_of_lt_succ i.isLt)
  exact (smooth_layer i.val (z := T z) hp (a := a)
    (by rw [show base (T z) = _ from base_cut _ z]; exact ha)).comp (f := T) z T.contDiff.contDiffAt

lemma read (hp : Nash.Reg φ x) (hf : Nash.Reg f (φ x)) (hg : Nash.Reg g (φ x))
    (ha : Nash.Reg a (x,f (φ x),g (φ x))) (k : ℕ) :
    lift φ a k (atMap k φ f g x) = jet k (fun y => a (y,f (φ y),g (φ y))) x :=
  funext fun _ => read_layer hp hf hg ha _

lemma zero (φ : R n → R n) {z : Args n k E F}
    (ha : a =ᶠ[𝓝 (base z)] 0) : lift φ a k z = 0 := by
  funext i
  exact zero_layer φ _ (z := cut (Nat.le_of_lt_succ i.isLt) z) (by rwa [base_cut])

end Gromov.Curved.Substitute
end
