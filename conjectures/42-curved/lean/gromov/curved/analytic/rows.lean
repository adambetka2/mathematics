module

public import gromov.curved.analytic.denominator

@[expose] public section

/-! Lift each row over the germ ring to a finite combination of actual
prolonged rows. Finite support makes every required coefficient identity
valid on one common neighborhood. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Conormal.Analytic
open Gromov.Jets Gromov.Jets.RealChart Gromov.Curved.FreeMap

variable {n q k : ℕ} {x : R q} {m : R q → Mat q} {O : Set (R n)} {F : R n → R q}

open Gromov.Curved.Conormal.Extension MvPolynomial
open Ambient (Stream Same stream same_jet)
open Ambient (Pol Model valueRow)

variable {S T : Type} [CommRing S] [CommRing T] {π : S →+* T}
  {ρ : Pol n q →+* S} {τ : Pol n q →+* T}

theorem lift_row (he : π.comp ρ = τ) (hs : Function.Surjective π)
    {w : Extension.Rows n T} (hw : w ∈ systemRows τ) :
    ∃ v ∈ systemRows ρ, ∀ j, π (v j) = w j := by
  induction hw using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨v,hv,rfl⟩ := hz
    exact ⟨readRow ρ v,Submodule.subset_span ⟨v,hv,rfl⟩,fun j => DFunLike.congr_fun he _⟩
  | zero => exact ⟨0,Submodule.zero_mem _,fun _ => map_zero π⟩
  | add v w _ _ hv hw =>
    obtain ⟨a,ha,ea⟩ := hv
    obtain ⟨b,hb,eb⟩ := hw
    exact ⟨a+b,Submodule.add_mem _ ha hb,fun j => by
      rw [add_apply,add_apply,map_add,ea,eb]⟩
  | smul b w _ hw =>
    obtain ⟨a,rfl⟩ := hs b
    obtain ⟨v,hv,ev⟩ := hw
    exact ⟨a • v,Submodule.smul_mem _ a hv,fun j => by simp [ev]⟩

theorem dual_congr [Algebra ℝ T] (P : Model n q T) (χ : S →+* T)
    (s : SymSlot n) (h : T) {v w : Extension.Rows n S} (e : ∀ j, χ (v j) = χ (w j)) :
    Extension.dual P χ s h v = Extension.dual P χ s h w := by
  let L : Extension.Rows n S →+ Extension.Rows n T :=
    Finsupp.mapRange.addMonoidHom χ.toAddMonoidHom
  have hh (u : Extension.Rows n S) :
      Extension.dual P χ s h u = Extension.dual P (RingHom.id _) s h (L u) := by
    induction u using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add,map_add,map_add,ha,hb]
    | single t a =>
      have he : L (Finsupp.single t a) = Finsupp.single t (χ a) :=
        Finsupp.mapRange_single (f := χ) (hf := map_zero χ)
      rw [he,dual_single,dual_single]; rfl
  rw [hh,hh,show L v = L w from Finsupp.ext e]

theorem near_row {v w : Extension.Rows n (Poly n x)}
    (e : ∀ j, MvPolynomial.map (project x) (v j) = MvPolynomial.map (project x) (w j)) :
    ∀ᶠ y in 𝓝 x, ∀ j, MvPolynomial.map (atPoint x y) ((v-w) j) = 0 := by
  let u := v-w
  have h (j) : MvPolynomial.map (project x) (u j) = 0 := by
    simp [u,e]
  filter_upwards [(eventually_all_finite u.support.finite_toSet).mpr
    (fun j _ => vanish_near (h j))] with y hy
  intro j
  change MvPolynomial.map _ (u j) = 0
  by_cases hj : j ∈ u.support
  · exact hy j hj
  · rw [Finsupp.notMem_support_iff.mp hj,map_zero]

variable (hm : Metric m) (ha : AnalyticAt ℝ m x)
  {b : Poly n x}

theorem representatives (hb : MvPolynomial.map (project x) b ∈
    Extension.ideal (Extension.read (localData hm ha) n)) :
    ∃ v : SymSlot n → Extension.Rows n (Poly n x),
      (∀ s, v s ∈ systemRows (Extension.read (ambient hm ha) n)) ∧
      ∀ᶠ y in 𝓝 x, ∀ s j, MvPolynomial.map (atPoint x y)
        ((v s - b • readRow (Extension.read (ambient hm ha) n) (valueRow q s)) j) = 0 := by
  choose v hv he using fun s => lift_row (read_project hm ha) (maps_onto n x) (hb s)
  refine ⟨v,hv,eventually_all.mpr fun s => near_row ?_⟩
  intro j
  rw [he]
  simp only [Function.comp_apply,smul_apply,smul_eq_mul,read_apply,map_mul]
  exact congrArg (_ * ·) (DFunLike.congr_fun (read_project (n := n) hm ha) _).symm

end Gromov.Curved.Conormal.Analytic
