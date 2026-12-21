# Step 2411: Verify Jordan-3 Z3 solver on large positive-control thrackles
python3 - <<'EOF'
# POSITIVE CONTROL CHECK: verify jordan4_fixed.py returns SAT on large known thrackles!
# AND check C_6 · C_10 and C_6 · C_12!!
import sys
sys.path.insert(0, '.scratch/thrackle57')
from jordan4_fixed import solve_thrackle_jordan, fig8

# 1. C_7 (thrackleable!)
solve_thrackle_jordan("C_7 (pos)", 7, [(i,(i+1)%7) for i in range(7)], timeout_ms=20000)
# 2. C_8 (thrackleable!)
solve_thrackle_jordan("C_8 (pos)", 8, [(i,(i+1)%8) for i in range(8)], timeout_ms=20000)
# 3. C_6 + 4 pendant edges at v_0 (10v, 10e, thrackleable!)
e_c6_star = [(i,(i+1)%6) for i in range(6)] + [(0,6),(0,7),(0,8),(0,9)]
solve_thrackle_jordan("C_6+4star", 10, e_c6_star, timeout_ms=20000)
# 4. C_6 + path of length 5 attached at v_0 (11v, 11e, thrackleable! Note: C_6·C_6 minus 1 edge!!)
e_c6_p5 = [(i,(i+1)%6) for i in range(6)] + [(0,6),(6,7),(7,8),(8,9),(9,10)]
solve_thrackle_jordan("C_6+P5 (pos!)", 11, e_c6_p5, timeout_ms=20000)
# 5. C_6 + P5 + pendant (12v, 12e — STILL thrackleable, EVERY tree+C_6 is thrackleable!)
e_c6_t6 = [(i,(i+1)%6) for i in range(6)] + [(0,6),(6,7),(7,8),(8,9),(9,10),(0,11)]
solve_thrackle_jordan("C_6+P5+e(pos)", 12, e_c6_t6, timeout_ms=20000)
EOF
