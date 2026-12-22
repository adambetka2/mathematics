python3 - <<'EOF'
import sys
sys.path.insert(0, 'conjectures/partial/conway-thrackle-conjecture/experiments')
from jordan_fixed import solve_thrackle_jordan, fig8

solve_thrackle_jordan("C_7 (pos)", 7, [(i,(i+1)%7) for i in range(7)], timeout_ms=20000)
solve_thrackle_jordan("C_8 (pos)", 8, [(i,(i+1)%8) for i in range(8)], timeout_ms=20000)
e_c6_star = [(i,(i+1)%6) for i in range(6)] + [(0,6),(0,7),(0,8),(0,9)]
solve_thrackle_jordan("C_6+4star", 10, e_c6_star, timeout_ms=20000)
e_c6_p5 = [(i,(i+1)%6) for i in range(6)] + [(0,6),(6,7),(7,8),(8,9),(9,10)]
solve_thrackle_jordan("C_6+P5 (pos!)", 11, e_c6_p5, timeout_ms=20000)
e_c6_t6 = [(i,(i+1)%6) for i in range(6)] + [(0,6),(6,7),(7,8),(8,9),(9,10),(0,11)]
solve_thrackle_jordan("C_6+P5+e(pos)", 12, e_c6_t6, timeout_ms=20000)
EOF
