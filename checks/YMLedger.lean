import CubeGap
import PlaquetteGap
import StrongCouplingGap
import SU2U1Separation
import Decimation3D
import Beta10235
import MassGap.ScaleAnomaly
import MassGap.ScaleAnomaly.CoarseFlux
import MassGap.WeakCoupling.ColourRotation

open Lean Meta Elab Command

namespace YMLedger

def latticeNames : List String :=
  ["ConditionalGap", "CoarseGap", "wilsonVar4", "wilsonAction4", "wilsonWeight4", "wilsonExpect4", "wilsonCov4", "condWilsonExpect4",
   "condWilsonVar4", "condWilsonCov4", "wilsonPartitionRect", "wilsonPhysTransfer",
   "wilsonTwoBoxDefect", "rectDefect", "wilson4DInfiniteOS"]

def isLattice (c : Name) : Bool :=
  latticeNames.any fun s => c.componentsRev.head?.map toString == some s

def certNames : List Name :=
  [`Beta102ExternalNumericalCert, `Beta1026ExternalNumericalCert, `Beta1045ExternalNumericalCert,
   `Slab2x2ExternalNumericalCert_114, `Beta10235ExternalNumericalCert, `Decimation3DExternalCert,
   `Beta2CoarseKPMarginalCert, `Stride3PolymerRep]

def isCert (c : Name) : Bool := certNames.any fun s => c.componentsRev.head? == some s.componentsRev.head!

def rangeRoots : List Name :=
  [`Real, `Nat, `Int, `Rat, `OfNat, `LT, `LE, `HAdd, `HMul, `HSub, `HDiv, `HPow, `Neg, `Eq, `Ne, `NeZero,
   `And, `Or, `Not, `Zero, `One, `Monoid, `DivInvMonoid, `Fin, `Bool, `False, `True]

def isRangeOnly (env : Environment) (t : Expr) : Bool :=
  t.getUsedConstants.all fun c =>
    rangeRoots.contains c.getRoot || (`inst).isPrefixOf c || c.toString.startsWith "inst" ||
      (match env.getModuleIdxFor? c with
       | some i => let m := env.header.moduleNames[i.toNat]!.getRoot
                   m == `Mathlib || m == `Init || m == `Std || m == `Lean || m == `Batteries
       | none => false)

def disclose (type : Expr) : MetaM (Array String × Bool × Bool) := do
  let env ← getEnv
  forallTelescope type fun xs body => do
    let mut out : Array String := #[]
    for x in xs do
      let d ← x.fvarId!.getDecl
      if d.binderInfo.isInstImplicit then continue
      let shown := s!"{d.userName}"
      if ← isProp d.type then
        let deps := d.type.getUsedConstants
        let fv := (collectFVars {} d.type).fvarIds

        let mut numeric := true
        for f in fv do
          let ft ← whnfR (← f.getType)
          unless ft.isConstOf ``Real || ft.isConstOf ``Nat do numeric := false
        unless isRangeOnly env d.type && numeric && deps.size > 0 do out := out.push shown
      else
        let ty ← whnfR d.type
        if let .const c _ := ty.getAppFn then
          if isStructure env c then
            if let some i := env.getModuleIdxFor? c then
              let m := env.header.moduleNames[i.toNat]!.getRoot
              unless m == `Mathlib || m == `Init || m == `Std do out := out.push s!"{shown} : {c}"

    let inner := (body.find? fun e => e.isForall &&
      e.bindingDomain!.getUsedConstants.any fun c => isLattice c || isCert c).isSome
    pure (out, body.getUsedConstants.any isLattice, inner)

def report (n : Name) : CommandElabM Unit := do
  let env ← getEnv
  let some ci := env.find? n | logInfo m!"MISSING  {n}"; return
  let (hyps, literal, inner) ← liftTermElabM <| disclose ci.type
  let ax ← liftCoreM <| collectAxioms n
  let extra := ax.filter fun a => !([``propext, ``Classical.choice, ``Quot.sound].contains a)
  let nested := ci.type.getUsedConstants.filter isCert
  let kind :=
    if !literal then "NOT ABOUT THE LATTICE"
    else if hyps.isEmpty && nested.isEmpty && !inner then "NO ASSUMPTIONS FOUND"
    else "CONDITIONAL"
  logInfo m!"{kind}  {n}\n    assumes: {hyps}  inside the conclusion: {inner}  certificates: {nested}  extra axioms: {extra}"

def builders : CommandElabM Unit := do
  let env ← getEnv
  let found := env.constants.fold (init := (#[] : Array (Name × Name))) fun acc n ci =>
    match ci.type.getForallBody.getAppFn with
    | .const c _ =>
      if isCert c && !n.isInternal && n != c ++ `mk && !(env.isProjectionFn n) then acc.push (c, n)
      else acc
    | _ => acc
  for s in certNames do
    let hits := (found.filter fun p => p.1.componentsRev.head? == some s.componentsRev.head!).map (·.2)
    let hits := hits.filter fun n => n.componentsRev.head? != some `mk
    logInfo m!"{s} is constructed by: {hits}"

end YMLedger

open YMLedger

#eval report `Results.YMLiteralCube12.wilson_volume_gap_17_50
#eval report `Results.YMLiteralCube12.wilson_fluxSector_gap_17_50
#eval report `YMMassGap.ScaleAnomaly.condWilson4D_centered_dual_thomson_bound
#eval report `YMMassGap.ScaleAnomaly.coupled_4d_step2_finite_beta_af_beat_cert
#eval report `YMMassGap.ScaleAnomaly.condWilson4D_local_cutoff_large_field_dual_thomson
#eval report `YMMassGap.ScaleAnomaly.step3_untruncated_local_cutoff_peierls_beats_af
#eval report `YMMassGap.ScaleAnomaly.coupled_4d_step2_step3
#eval report `YMMassGap.ScaleAnomaly.bare_wilson
#eval report `YMMassGap.ScaleAnomaly.top_bound
#eval report `YMMassGap.WeakCoupling.coarse_gradient_le
#eval report `YMMassGap.WeakCoupling.scale_step
#eval report `YMMassGap.WeakCoupling.colour_rigidity
#eval report `YMMassGap.ScaleAnomaly.CoarseFlux.cond_full_gradient_bound
#eval report `YMMassGap.ScaleAnomaly.CoarseFlux.cond_flux_bound_exact

#eval show CommandElabM Unit from do
  let env ← getEnv
  let gaps := env.constants.fold (init := (#[] : Array Name)) fun acc n ci =>
    if ci matches .thmInfo _ then
      let cs := ci.type.getUsedConstants
      if !n.isInternal && cs.any (fun c => c.componentsRev.head? == some `TransferGap)
        && cs.any (fun c => c.componentsRev.head? == some `wilsonPhysTransfer) then acc.push n else acc
    else acc
  logInfo m!"{gaps.size} theorems mention a transfer gap of the Wilson operator"
  for n in gaps.qsort (fun a b => a.toString < b.toString) do report n

#eval builders
