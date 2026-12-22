from pathlib import Path
import subprocess
import tempfile

import sympy as sp

from constraint_cost import vacuum_data
from vacuum_witness import connection, curvature_on_axis, t, x


def row_text(row):
    terms = []
    for j, entry in enumerate(row):
        for (degree,), coeff in sp.Poly(entry, t, domain=sp.QQ).terms():
            if coeff:
                a, b = sp.fraction(coeff)
                terms.append(f"(({a})/{b}) * t^{degree} * w {j}")
    return " + ".join(terms) or "0"


def check():
    H, J, M = connection(vacuum_data())
    if H != 0 or J != sp.zeros(3, 1):
        raise ValueError("vacuum calculation failed")
    F, Mx = curvature_on_axis(M)
    C = F.col_join(F.diff(x) + F * Mx).subs(x, 0)
    cases = {
        "sample": [1, 2, 3, 7, 8, 9, 11, 12, 18, 19],
        "augmented": [1, 2, 3, 9, 11, 19, 32, 33, 39, 41],
    }
    text = [
        "import Gromov.Physics.Einstein.SharpCost.Pencil",
        "open Gromov.Physics.Einstein.SharpCost",
        "set_option autoImplicit false",
    ]
    for name, rows in cases.items():
        for i, index in enumerate(rows):
            expr = row_text(C[index, :])
            text.append(f"example (t : ℝ) (w : State) : {name} t w {i} = {expr} := by")
            defs = "augmented, sample" if name == "augmented" else "sample"
            text.append(f"  conv_lhs => simp [{defs}]")
            text.append("  ring")
    root = Path(__file__).resolve().parents[2]
    (root / ".scratch").mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=root / ".scratch") as d:
        path = Path(d) / "Rows.lean"
        path.write_text("\n".join(text) + "\n")
        subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", str(path)],
                       cwd=root, check=True)
    print("Both sets of ten Lean rows agree identically with the SymPy polynomials.")


if __name__ == "__main__":
    check()
