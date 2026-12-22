from pathlib import Path
import argparse

import sympy as sp

from projected_uniform import blocks
from projected_moments import data
from constraint_cost import x, y, z, t

root = Path(__file__).resolve().parents[3] / "frameworks/constraints/lean/Gromov/Physics"
header = """set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Frames
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Einstein.Augmented Gromov.Targets Gromov.Nash
open scoped Matrix Topology
open Einstein.SharpCost Shrinking Projected.Measurements Sensors"""


def module(imports, body, folder="Frames"):
    imports = "\n".join(f"public import Gromov.Physics.{s}" for s in imports)
    return f"""module

{imports}

@[expose] public section

{header.replace("namespace Gromov.Physics.Frames", "namespace Gromov.Physics."+folder)}

set_option maxHeartbeats 4800000
set_option maxRecDepth 4096

{body.strip()}

end Gromov.Physics.{folder}
"""


def expr(v):
    return str(sp.expand(v)).replace("**","^").replace("x","(x 0)").replace("y","(x 1)").replace("z","(x 2)")


def vec(v):
    return "![" + ", ".join(v) + "]"


def fun(v, d=True):
    return "fun " + ("t" if "t" in v else "_") + ((" x" if "x" in v else " _") if d else "") + " => " + v


def field(i, F, tags):
    parts = []
    regular = []
    for j,M in enumerate(F):
        v = [expr(s) for s in M[:,i]]
        parts.extend([f"  n{j} := {fun(v[0],j)}",f"  v{j} := {fun(vec(v[1:]),j)}"])
        ss = "" if j == 0 else "unfold Smooth; "
        regular.append(f"  · {ss}simp only [f{i}]; fun_prop")
        regular.append(f"  · {ss}refine contDiff_pi.mpr fun k => ?_\n    fin_cases k <;> simp [f{i}] <;> fun_prop")
    ids = ", ".join(str(l) for l,a in enumerate(tags) if a[0]==i)
    body = f"""def f{i} : Expansion where
{chr(10).join(parts)}

theorem regular{i} : Regular f{i} := by
  constructor
{chr(10).join(regular)}

private theorem rows{i} :
    Finset.univ.filter (fun l : Fin 82 => (addr l).mode = {i}) = {{{ids}}} := by
  ext l
  fin_cases l <;> decide

theorem represents{i} : Represents f{i} {i} := by
  intro s t x a b
  rw [Projected.Dipole.polynomial, Projected.MomentTable.evaluation, ← Finset.sum_filter, rows{i}]
  norm_num [N, V, f{i}, euclInner, Fin.sum_univ_three, addr, raw, Moments.atPoint_eq,
    Moments.mon, Moments.exponents]
  ring"""
    return module(["Frames.Fields"],body)


def combine():
    arms = lambda tag:"\n".join(f"  · exact {tag}{i}" for i in range(10))
    body = f"""open Projected.Bridge Projected.Channels

def frame : Fin 10 → Expansion := {vec(f'f{i}' for i in range(10))}

theorem regular (i : Fin 10) : Regular (frame i) := by
  fin_cases i
{arms('regular')}

theorem represents (i : Fin 10) : Represents (frame i) i := by
  fin_cases i
{arms('represents')}

def system (t r : ℝ) : Y →L[ℝ] State :=
  ContinuousLinearMap.pi fun i => pairing (frame i) t r

theorem matches_all (ε : ℝ) : Matches system Moments.table ε :=
  fun s _ _ t _ z i => matches_field (regular i) (represents i) s t z"""
    return module([f"Frames.Mode{i}" for i in range(10)],body)


def generate():
    F = blocks()
    tags = data()[0]
    for i in range(10):
        yield f"Frames/Mode{i}.lean", field(i,F,tags)
    yield "Frames/System.lean", combine()


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write", action="store_true")
    write = p.parse_args().write
    for name, body in generate():
        out = root/name
        if write:
            out.write_text(body,encoding="utf-8")
        elif out.read_text(encoding="utf-8") != body:
            raise ValueError(f"{name} has changed")
        print("wrote" if write else "matched",name)
