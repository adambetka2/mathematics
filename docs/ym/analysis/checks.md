# Verification record

18 December 2026 · [Assessment](assessment.md)

Run from the math directory with its pinned Lean nightly. The existing project produced some linter and deprecation warnings during the builds. The checks below completed successfully.

| Check | Result | Scope |
|---|---|---|
| `./verify.sh ym-final` | 65 roots, 59,276 exported declarations accepted by con-leche and con-ron, all four kernels passed | Combined conditional statements |
| `./verify.sh wightman` | Four roots, 47,347 exported declarations accepted by con-leche and con-ron, all four kernels passed | Two hash-checked external interface files and local spectral comparison |
| vacuum | 92 of 92 printed roots | Statement checks and Lean axiom audit |
| thermal | 34 of 34 printed roots | Statement checks and Lean axiom audit |
| torus | 70 of 70 printed roots | Statement checks and Lean axiom audit |
| [tail.lean](../../../ym/analysis/tail.lean) | Four declarations | Standalone Lean elaboration, warnings as errors, axiom prints |
| [transport.lean](../../../ym/analysis/transport.lean) | Three declarations | Standalone Lean elaboration, warnings as errors, axiom prints |
| [q8.py](../../../ym/analysis/q8.py) | [16 rows and independent small-system checks](../../../ym/analysis/q8-results.txt) | Deterministic Decimal arithmetic, not an interval proof |

The two full replays ran Lean paranoid, con-leche, con-ron and Lean default. For the three component audits I checked the list of printed names against the requested names and inspected the axiom lists. Only `propext`, `Classical.choice`, and `Quot.sound` appeared. The checks overlap in their dependencies. The counts should not be added as independent mathematical results. The component and standalone checks were not separately exported for four-kernel replay.

```sh
./verify.sh ym-final
./verify.sh wightman
for route in vacuum thermal torus; do
  for source in statement_audit audit; do
    lake env lean --root=ym/lean -DwarningAsError=true "ym/lean/ym_mass_gap/$route/$source.lean"
  done
done
lake env lean -DwarningAsError=true ym/analysis/tail.lean
lake env lean -DwarningAsError=true ym/analysis/transport.lean
uv run python ym/analysis/q8.py
uv run python ym/analysis/inventory.py
```

[Inventory](../../../ym/analysis/inventory.tsv) flags are 1 for a file in the corresponding syntactic local import closure, including the root. The script treats module paths below each subject's lean directory as local. It does not parse Lean syntax or follow dependencies between individual constants. Hashes refer to the working tree at scan time. Re-running the inventory replaces the table with the current snapshot.
