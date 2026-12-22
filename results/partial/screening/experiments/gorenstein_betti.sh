python3 - <<'EOF'
from z3 import *
for b1 in [6, 7]:
    for b2 in [8, 9]:
        for soc in range(4, 15):
            D = soc + 5
            s = Solver()
            a = [Int(f"a_{i}") for i in range(b1)]
            b = [Int(f"b_{i}") for i in range(b2)]
            for i in range(b1): s.add(a[i] >= 2, a[i] <= D - 3)
            for i in range(b1-1): s.add(a[i] <= a[i+1])
            for j in range(b2): s.add(b[j] >= a[0] + 1, b[j] <= D - 2)
            for j in range(b2-1): s.add(b[j] <= b[j+1])
            ua = [2*x - D for x in a]
            ub = [2*y - D for y in b]
            s.add(Sum(ub) - Sum(ua) == D)
            s.add(Sum([y*y*y for y in ub]) - Sum([x*x*x for x in ua]) == D*D*D)
            def bin4(n): return If(n >= 4, n*(n-1)*(n-2)*(n-3)/24, 0)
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
