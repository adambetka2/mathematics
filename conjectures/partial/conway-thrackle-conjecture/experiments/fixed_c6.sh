python3 - <<'EOF'
import sys, time
sys.path.insert(0, 'conjectures/partial/conway-thrackle-conjecture/experiments')
from two_cycles import solve_AC, fig8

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
