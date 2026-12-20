# Spectral controls

Use the notation of the [main note](readme.md), with L the ordinary Laplacian, T=tr L=2m, μ and ν its two largest eigenvalues, and Δ the maximum degree. These 18 further corpus inequalities are controls, excluded from the GTG count. The table gives the exact normalized forms.

| ID | Inequality |
|---|---|
| 79107 | R ≤ ρ^(r/2) |
| 465723 | R ≤ ρ^(2 log r) |
| 465030 | R ≤ ρ^(r^a), a=log 2 |
| 465563 | R ≤ ρ^√(2r) |
| 438821 | R ≤ r^(ρ^a) |
| 442149 | R ≤ r^(aρ) |
| 468264 | R ≤ r^(√T/2) |
| 443648 | R ≤ r^(T^(1/4)) |
| 495459 | R ≤ T^(√r/2) |
| 508536 | R ≤ T^(r/4) |
| 18224 | n−1 ≤ ρ^r |
| 127429 | ν ≤ ρ^r |
| 127243 | ν ≤ r^ρ |
| 634812 | n−1 ≤ (r+1)^ρ |
| 636141 | n−1 ≤ μ^√r |
| 638684 | n−1 ≤ μ^(r/2) |
| 633353 | n−1 ≤ r^(μ/2) |
| 504714 | R ≤ (μ/2)^r |

### Starting estimates

With D the degree matrix and B=D^(−1/2) A D^(−1/2), the spectrum of B lies in [−1,1] by similarity to a stochastic matrix. Thus

$$2R=\operatorname{tr}(AB)\le\sum|\lambda_i(A)|\le\sqrt{rT}\le r\rho.$$

The first inequality follows in an eigenbasis of A. See also [Arizmendi and Arizmendi](https://arxiv.org/abs/2009.08041). Alternatively insert the orthogonal range projector P of A, then apply the grouped contraction in Trace.lean to A and BP using ‖BP‖F ≤ √r. We also have 2R≤n by endpoint AM–GM on reciprocal degrees, and n−1,ν≤m=T/2 by connectivity and μ+ν≤T. Everywhere r≥2, by a single edge.

### Rows 1–4

For ρ≥2, row 1 follows from r/2≤2^(r/2−1) for r=2 or r≥4 (differentiate). For r=3 the trace is zero, so the sum of absolute eigenvalues is at most 2ρ. For the other three rows it suffices that the exponent p satisfies p≥1 and a p≥log r. For p=2 log r this follows from 2a>1. For the next two use the maximum 1/(be) of (log t)/t^b over t≥1, with b=a or 1/2, and e a²>1, e a√2>2.

If ρ<2 there is no cycle, since any cycle has spectral radius two. Tree spectra are symmetric by the bipartition sign change, so r is even. Row 1 for r=2 is immediate. For r=4 let u>v>0 be the two positive eigenvalues squared. They are distinct by Perron simplicity. Their sum is n−1 and their product is integral by the characteristic polynomial. Thus (u−v)² is a positive integer and ρ²=u≥n/2≥R. For r≥6,

$$\rho^2\ge\sum d_i^2/n\ge 4-6/n\ge3,$$

using the all-ones vector and d²≥3d−2 for positive integers. Hence ρ^(r/2−1)≥r/2 by induction from r=6 in steps of two. This proves row 1.

For even r≤8 the other three exponents are at least r/2 by substitution. For r≥10 all three exponents p satisfy p≥2 log r / log 3, giving ρ^p≥r>R. Indeed the inequality holds at 10 and the ratios r^b/log r increase there and beyond for b=a or 1/2.

### Rows 5–10

For row 5 use a(ρ^a−1)≥log(ρ/2), equivalent to a ρ^a≥log ρ, already shown. Thus r^(ρ^a−1)≥ρ/2. For row 6, if ρ≥1/a then r^(aρ−1)≥2^(aρ−1)≥ρ/2 since e a²>1. Below 1/a the only possibilities are K₂ and the three-vertex path, checked directly as in the main note.

For rows 7–10 divide the proposed upper bound by √(rT)/2. In row 7 with t=√T the ratio is at least 2·2^((t−1)/2)/t. In row 8 with t=T^(1/4) it is at least 2·2^(t−1/2)/t². Both lower bounds have minimum at t=2/a, with values greater than one. In row 9 the same lower bound as row 7 applies with t=√r and T≥2. In row 10 use r/2≥√r−1.

### Rows 11–14

We have m≤rρ²/2. To show m≤ρ^r it suffices that r/2≤ρ^(r−2). This holds for r=2, for r=3 by the tree parity argument giving ρ≥2, and for r≥4 by ρ≥√2 and 2^((r−2)/2)≥r/2.

For z≥1 we have 3^(z−1)≥z²/2 by minimizing the ratio at 2/log 3. Thus m≤r^ρ for r≥3 and m≤(r+1)^ρ for all r. For row 13 when r=2 the graph is complete bipartite as justified below. With part sizes p≤q its Laplacian eigenvalues are n, q repeated p−1 times, p repeated q−1 times and zero, by separating part constants from zero sums. If p=1 then ν≤1. Otherwise ν=q≤ρ²/2≤2^ρ, the last inequality by minimizing 2^z/z² at 2/a.

### Rows 15–18

The r independent rows spanning the row space must meet all n columns, so n≤rΔ. This estimate also appears in the [rank literature](https://scienceasia.org/2021.47.n6/scias47_779.pdf). Also μ≥Δ+1 by the star subgraph and Laplacian quadratic forms.

If r≤3 then the graph is complete multipartite. Otherwise some edge has a vertex adjacent to neither end (nonadjacency including equality would otherwise be an equivalence relation). Take a shortest path from that vertex to the edge. The final two steps and the other endpoint induce a four-vertex path or a triangle with a pendant edge. Both have determinant one. In a complete multipartite graph the constant-on-parts adjacency action has full rank on the parts, since its matrix is (J−I) times an invertible diagonal. Also μ=n by taking part constants with total sum zero and using the complete graph upper bound. This proves rows 15, 16 and 18 in these cases. Row 17 follows from n−1≤2^(n/2), checked through n=4 and then by induction.

For r≥4 put z=√r≥2 and Δ≥2. For row 15 use (Δ+1)^z/Δ≥3^z/2≥z², by monotonicity in Δ and then of 3^z/z². Row 16 follows from r/2≥√r. For row 17 use Δ≤2^(Δ−1)≤r^((Δ−1)/2). For row 18, ((Δ+1)/2)^r≥rΔ/2 at r=4, Δ=2, and the ratio increases separately in both variables. Now use 2R≤n≤rΔ.
