# Step 2544: Check Boij-Soderberg / Hilbert feasibility of c=5 Gorenstein Betti < C(5,2)
python3 - <<'EOF'
# Check if a Gorenstein Artinian algebra S/I in 5 variables (c=5) can even have
# Betti numbers (1, 6, 9, 9, 6, 1) or (1, 7, 9, 9, 7, 1) with a valid nonnegative Hilbert polynomial!
# Wait: for a pure/mixed graded resolution with shifts a_1..a_b1, b_1..b_b2, socle degree s:
# P(t) = 1 - sum t^{a_k} + sum t^{b_k} - sum t^{s+5 - b_k} + sum t^{s+5 - a_k} - t^{s+5}
# Must be divisible by (1-t)^5, i.e., P(1)=P'(1)=P''(1)=P'''(1)=P''''(1)=0!
# Check the 4th derivative / Herzog-Kuhl condition!!
# For a PURE resolution with degrees (0, d1, d2, d3, d4, d5):
#   b_i = prod_{j != i} |d_j| / prod_{j != i, j != 0} |d_j - d_i| ...
#   Wait: Herzog-Kuhl (1984) proved that for ANY pure resolution of codim c:
#   b_i >= C(c, i) ALWAYS (actually equality iff d_k = k * m, i.e., linear pure resolution = Koszul!).
# What about NON-PURE Gorenstein resolutions with b1=6, b2=9?!
# Let's check by Z3 if ANY integer degree shifts 2 <= a_1<=...<=a_6, a_1 < b_1<=...<=b_9,
# with a_k < b_j (minimal resolution!) satisfy (1-t)^5 | P(t) AND H(t) = P(t)/(1-t)^5 >= 0!
from z3 import *
for b1 in [6, 7]:
    for b2 in [8, 9]:
        for soc in range(4, 15):
            D = soc + 5 # top shift d5 = soc + 5
            # Using polynomial identity: sum_{k} (-a_k)^r + ... = 0 for r = 1, 2, 3, 4!
            # Actually check r = 2 and r = 4 (odd r cancel automatically by Gorenstein symmetry x <-> D - x around D/2!!):
            # Shift x_k = a_k - D/2, y_j = b_j - D/2, and 0 -> -D/2!
            # Check: f(u) = (1 - u)^5 divides P(u) <=> sum c_m * (deg_m - D/2)^r = 0 for r = 0,1,2,3,4!
            # By Gorenstein symmetry (c_{D-m} = -c_m), ALL EVEN r = 0, 2, 4 CANCEL AUTOMATICALLY?!
            # NO! c_{D-m} = (-1)^5 c_m = -c_m (for c=5 ODD!), so:
            #   (-u)^r * (-1) = -(-1)^r u^r => EVEN r cancel automatically, ODD r = 1, 3 DO NOT CANCEL!!
            # Wait: check r=0: 1 - b1 + b2 - b2 + b1 - 1 = 0 (always!)
            # Check r=1 (with u_m = 2*deg_m - D, integer!):
            #   2 * [ (-D)^1 - sum (2 a_k - D)^1 + sum (2 b_j - D)^1 ] = 0!
            #   WAIT A SECOND!!
            #   For r=1: sum (2 b_j - D) - sum (2 a_k - D) = D!
            #   For r=3: sum (2 b_j - D)^3 - sum (2 a_k - D)^3 = D^3!
            #   AND note: 2 a_k < D? Not necessarily, a_k can be up to D-2, wait: minimal resolution requires
            #   a_k >= 2, b_j >= a_1 + 1, and in fact for Gorenstein, D - b_j >= b_1 + 1? No, shifts can overlap!
            #   Check simple range 2 <= a_k <= D-2, 3 <= b_j <= D-3!
            s = Solver()
            a = [Int(f"a_{i}") for i in range(b1)]
            b = [Int(f"b_{i}") for i in range(b2)]
            for i in range(b1): s.add(a[i] >= 2, a[i] <= D - 3)
            for i in range(b1-1): s.add(a[i] <= a[i+1])
            for j in range(b2): s.add(b[j] >= a[0] + 1, b[j] <= D - 2)
            for j in range(b2-1): s.add(b[j] <= b[j+1])
            # r=1 and r=3 equations!
            ua = [2*x - D for x in a]
            ub = [2*y - D for y in b]
            s.add(Sum(ub) - Sum(ua) == D)
            s.add(Sum([y*y*y for y in ub]) - Sum([x*x*x for x in ua]) == D*D*D)
            # Also require H_0 = 1, H_1 = 5 (no linear gens, already a_i >= 2), H_k >= 1 for 0 <= k <= soc!
            # Wait: H_k = C(k+4,4) - sum C(k-a_i+4,4) + sum C(k-b_j+4,4) - sum C(k-(D-b_j)+4,4) + sum C(k-(D-a_i)+4,4)
            def bin4(n): return If(n >= 4, n*(n-1)*(n-2)*(n-3)/24, 0) # Wait, use integer 24*H_k!
            def bin4_24(n): return If(n >= 4, n*(n-1)*(n-2)*(n-3), 0)
            for k in range(2, soc):
                hk24 = (bin4_24(k+4)
                        - Sum([bin4_24(k - x + 4) for x in a])
                        + Sum([bin4_24(k - y + 4) for y in b])
                        - Sum([bin4_24(k - (D - y) + 4) for y in b])
                        + Sum([bin4_24(k - (D - x) + 4) for x in a]))
                s.add(hk24 >= 24)
            if s.check() == sat:
                m = s.model()
                av = [m.evaluate(x).as_long() for x in a]
                bv = [m.evaluate(y).as_long() for y in b]
                print(f"FEASIBLE Gorenstein Betti (1,{b1},{b2},{b2},{b1},1) soc={soc}: a={av}, b={bv}")
                break
EOF
