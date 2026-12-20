module
public import wave3.multiplicity.series
@[expose] public section
noncomputable section
namespace Wave3.Multiplicity
open scoped ContDiff Manifold
open Set Filter Topology Gromov Gromov.Targets Gromov.Lifting Gromov.Freedom
open Gromov.Nash Gromov.Patching
variable {n q k : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
  {C : Cover n M} {S : Machine n q k} {X : M → R q} {d : Chart n M}

structure Patch (d : Chart n M) (X : M → R q) (a : M) (D : Set M) where
  f : Time → R n → R q
  E : Set M
  cp : IsCompact E
  sub : E ⊆ D
  family : ∀ t x, Family f t x
  start : f 0 = 0
  off : ∀ t, EqOn (f t) 0 (d.val '' E)ᶜ
  solves : ∀ t x, x ∈ d.val.target →
    metric (X + place d (f t)) d x = metric X d x
  p : M
  inside : p ∈ D
  ε : Time
  pos : 0 < ε
  at_p : ∀ t : Time, f t (d.val p) = (ε.val * t.val) • radial (X p - X a)

theorem patch [T2Space M] (hl : Lifts C S) (hx : X ∈ ClassOf C S)
    {D : Set M} (hd : IsOpen D) (hne : D.Nonempty) (hs : D ⊆ d.val.source) (a : M) :
    Nonempty (Patch d X a D) := by
  classical
  obtain ⟨p,hp⟩ := hne
  obtain ⟨Y,W,E,ε,hw,hc,he,hε,hy,h0,_,hr,hf,ht⟩ :=
    moves hl hx hd (fun _ : Unit => p) (fun _ _ _ => Subsingleton.elim _ _) (fun _ => hp)
      (fun _ => radial (X p - X a))
  let Z := fun t : Time => Y (fun _ => t)
  have hz : Maps n univ Z := hy.reparam (r := fun t : Time => fun _ : Unit => t)
    (continuous_pi fun _ => continuous_id)
  let f := fun (t : Time) (x : R n) =>
    if x ∈ d.val.target then localMap (Z t) d x - localMap X d x else 0
  have hoff (t) : EqOn (f t) 0 (d.val '' E)ᶜ := by
    intro x h
    change f t x = 0
    by_cases hxt : x ∈ d.val.target
    · have hnot : d.val.symm x ∉ E := fun h' => h ⟨_,h',d.val.right_inv hxt⟩
      simp [f,hxt,localMap,Z,hf _ hnot]
    · simp [f,hxt]
  have eq (t) : X + place d (f t) = Z t := by
    funext y
    by_cases hy' : y ∈ d.val.source
    · simp [place,hy',f,d.val.map_source hy',localMap,d.val.left_inv hy']
    · have hnot : y ∉ E := fun h' => hy' (hs (he h'))
      simp [place,hy',Z,hf _ hnot]
  refine ⟨⟨f,E,hc,he,?_,?_,hoff,?_,p,hp,ε,hε,?_⟩⟩
  · intro t x
    by_cases h : x ∈ d.val.target
    · refine ((hz d x h trivial t).sub (Family.const (reg_map hx.1 h))).congr ?_
      filter_upwards [d.val.open_target.eventually_mem h] with y hy'
      intro u
      simp [f,hy']
    · have hcl := (hc.image_of_continuousOn (d.val.continuousOn.mono (he.trans hs))).isClosed
      have hn : x ∉ d.val '' E := by
        rintro ⟨y,hy',rfl⟩
        exact h (d.val.map_source (hs (he hy')))
      refine (Family.const (v := (0 : R n → R q)) (Reg.of_global contDiff_const)).congr ?_
      filter_upwards [hcl.isOpen_compl.eventually_mem hn] with y hy'
      exact fun u => (hoff u hy').symm
  · have hz0 : Z 0 = X := h0
    funext x
    simp [f,hz0]
  · intro t x h
    rw [eq]
    exact (hr _ d x h trivial).2
  · intro t
    have e : Z t p = X p + (ε.val * t.val) • radial (X p - X a) :=
      ht _ () p (hw ()).2.1
    simp [f,d.val.map_source (hs hp),localMap,d.val.left_inv (hs hp),e]
end Wave3.Multiplicity
