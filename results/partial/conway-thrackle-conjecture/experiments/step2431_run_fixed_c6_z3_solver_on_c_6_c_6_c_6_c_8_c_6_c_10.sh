# Step 2431: Run fixed-C6 Z3 solver on C_6·C_6, C_6·C_8, C_6·C_10
python3 - <<'EOF'
import sys, time
sys.path.insert(0, '.scratch/thrackle57')
from test_frontier17 import solve_AC, fig8

# First: check ALL 8 labeled C_6 drawings on C_6 · C_6 (should be instant!)
print("=== C_6 · C_6 (n=11) across ALL 8 labeled C_6 drawings ===")
for idx in range(8):
    solve_AC(f"C_6·C_6 [c6#{idx}]", *fig8(6, 6), fix_c6_idx=idx, timeout_ms=20000)

print("\n=== C_6 · C_8 (n=13) across Type I(#0), II(#1), III(#5) ===")
for idx in [0, 1, 5]:
    solve_AC(f"C_6·C_8 [c6#{idx}]", *fig8(6, 8), fix_c6_idx=idx, timeout_ms=30000)

print("\n=== C_6 · C_10 (n=15) across Type I(#0), II(#1), III(#5) ===")
for idx in [0, 1, 5]:
    solve_AC(f"C_6·C_10 [c6#{idx}]", *fig8(6, 10), fix_c6_idx=idx, timeout_ms=45000)
EOF
