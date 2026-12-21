import time
from z3 import *

# === EXACT THRACKLE PLANAR-EMBEDDING SAT ENCODING ===
# Wait: instead of brute-forcing planar maps, recall the 2026 SAT encoding of thrackles!
# In ANY spherical thrackle drawing of a graph G = (V, E) with |E| = m edges:
#   - Every non-adjacent pair of edges (e, f) crosses EXACTLY ONCE at a point x_{e,f}.
#   - Along each edge e = (u, v) (oriented u -> v), the crossings {x_{e,f} : f non-adj to e}
#     occur in a STRICT LINEAR ORDER!
#   - At each crossing x_{e,f} (e < f), there is a crossing orientation sign s(e,f) in {+1, -1}
#     (whether oriented f crosses oriented e from right-to-left or left-to-right).
#   - At each vertex v of degree d, the incident edges have a cyclic rotation order!
#   - NECESSARY & SUFFICIENT PLANARITY CONDITION (Sphere embedding of the planarized crossing graph H):
#     Wait: the crossing graph H has:
#       V_H = V + (# non-adj edge pairs)
#       E_H = sum_{e in E} (1 + deg_cross(e))
#     And its rotation system rho is 100% determined by:
#       (1) linear order of crossings along each edge e,
#       (2) crossing sign s(e,f) at each crossing,
#       (3) cyclic rotation at each original vertex v!
#     It embeds on the SPHERE S^2 iff Euler characteristic V_H - E_H + F_H = 2!
#     Even better: BEFORE full Euler characteristic, check the JORDAN CURVE / WINDING constraints
#     on EVERY 3-edge Jordan curve and EVERY odd/even cycle!
#
# First, let's test the EXACT C_6·C_6 obstruction in our fast C planar-map engine by:
#   1. Restricting f_last to SAME sector at v_0 (proved by checkerboard parity!)
#   2. Restricting by symmetry f_0 < f_last (cuts factor 2!)
#   3. Checking how many C_6·C_6 states survive at each step AND printing the EXACT reason
#      each surviving branch dies!

print("Z3 version:", get_version_string())
