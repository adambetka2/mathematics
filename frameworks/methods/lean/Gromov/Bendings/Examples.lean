module

public import Gromov.Bendings.Conclusion

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Bendings.Examples
open scoped ContDiff Manifold
open Set Targets Rigidity Unification

variable {n q : ℕ}

theorem inclusion (h : n ≤ q) : ∃ X : R n → R q, Immersion n X := by
  let L : R n →L[ℝ] R q := ContinuousLinearMap.pi fun i =>
    if hi : i.val < n then ContinuousLinearMap.proj (⟨i.val,hi⟩ : Fin n) else 0
  have left (u : R n) (i : Fin n) : L u (Fin.castLE h i) = u i := by
    simp [L,i.isLt]
  refine ⟨L,fun c => ?_,fun c x _ => ?_⟩
  · rw [Compare.only c]
    exact L.contDiff.contDiffOn
  rw [Compare.only c]
  change Function.Injective (fderiv ℝ L x)
  rw [L.fderiv]
  intro u v e
  funext i
  exact (left u i).symm.trans ((congrFun e (Fin.castLE h i)).trans (left v i))

theorem below (hn : 0 < n) (h : n ≤ q) (hq : q < slots n) :
    ∃ X : R n → R q, Immersion n X ∧ Rigid n X ∧ Full X ∧ Global n X ∧ KernelRigid n X := by
  obtain ⟨L,hl⟩ := inclusion h
  obtain ⟨U,hu,H⟩ := strong76 (M := R n) hn hq
  obtain ⟨C⟩ := Cover.exists_cover n (R n)
  obtain ⟨X,hx,_⟩ := hu.2.2 L hl (C.window 0 (fun _ => 1) (fun _ => one_pos))
  exact ⟨X,hu.1 X hx,H X hx⟩

theorem above (hn : 0 < n) (hq : slots n < q) :
    ∃ (U : Set (R n → R q)) (X : R n → R q), GoodSet n U ∧ X ∈ U ∧
      Immersion n X ∧ Infinitesimal n U ∧ Paths.Prescribes n U ∧ Paths.Germs n U X := by
  obtain ⟨U,hu,hi,_,hp,_,H⟩ := Paths.local_paths (M := R n) hn hq
  obtain ⟨C⟩ := Cover.exists_cover n (R n)
  obtain ⟨X,hx,_⟩ := hu.2.2 (fun _ => 0) (fun _ => contDiffOn_const)
    (C.window 0 (fun _ => 1) (fun _ => one_pos))
  exact ⟨U,X,hu,hx,hu.1 X hx,hi,hp,H X hx⟩

theorem three :
    (∃ X : R 3 → R 5, Immersion 3 X ∧ KernelRigid 3 X) ∧
    (∃ (U : Set (R 3 → R 7)) (X : R 3 → R 7), Immersion 3 X ∧ Paths.Germs 3 U X) := by
  obtain ⟨X,hx,_,_,_,hr⟩ := below (n := 3) (q := 5) (by decide) (by decide) (by decide)
  obtain ⟨U,Y,_,_,hy,_,_,hg⟩ := above (n := 3) (q := 7) (by decide) (by decide)
  exact ⟨⟨X,hx,hr⟩,⟨U,Y,hy,hg⟩⟩

end Gromov.Bendings.Examples
end
