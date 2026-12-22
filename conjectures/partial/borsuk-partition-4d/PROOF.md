# Borsuk partitions in dimension four

[Borsuk's partition problem in dimension 4](https://www.proofatlas.ai/open-problems/#problem-borsuk-partition-conjecture-in-dimension-4) asks whether every bounded set in $\mathbb R^4$ can be divided into five pieces of smaller diameter. Five are needed for the regular simplex. A bound of six pieces has been reported in arXiv:2611.17375.

**Proved.** That the simplex cones of item 2 below cannot be improved at first order by any perturbation of their boundaries, and a planar obstruction for a cylinder cut; both in Lean, see the next section. The following standard reduction organizes the rest. Scale the set $W$ to diameter $1$ and let $R$ be its circumradius.

1. By Jung's theorem $R\le\sqrt{2/5}\approx0.6325$.
2. Let $v_1,\dots,v_5$ be the vertices of a regular simplex inscribed in $S^3$. The Voronoi cones of the $v_i$ cut $S^3$ into five spherical tetrahedra with vertices $-v_j$. The largest distance inside one of them is attained at the midpoints of opposite edges, which have inner product $-2/3$, so it equals $\sqrt{10/3}$. There are 15 such pairs. Hence if $R<\sqrt{3/10}\approx0.5477$, the cones cut the ball $B(0,R)\supseteq W$ into five pieces of diameter $`\sqrt{10/3}\,R<1`$.
3. Otherwise, the circumcentre lies in the convex hull of points $p_1,\dots,p_k$ of the closure of $W$ on the circumsphere, with $2\le k\le5$ and $|p_i-p_j|\le1$. Every point of $W$ is within distance $1$ of each $p_i$, so

   $`\displaystyle W\subseteq K(p_1,\dots,p_k)=B(0,R)\cap\bigcap_{i}B(p_i,1).`$

   It suffices to cut every such $K$ with $\sqrt{3/10}\le R\le\sqrt{2/5}$ into five pieces of diameter below $1$.
4. For a finite set, a division into pieces of smaller diameter is a proper colouring of its diameter graph, the graph of pairs at maximal distance.

**Open.** The problem itself: no partition of the sets $K$ into five pieces of diameter below $1$ is known for all $R$ in $[\sqrt{3/10},\sqrt{2/5}]$ and all contact configurations.

## Lean: the simplex cones are rigid at first order

Work in the hyperplane $`\{x\in\mathbb R^5:\sum_k x_k=0\}\cong\mathbb R^4`$ with the unit simplex vertices $v_i=\tfrac{\sqrt5}{2}(e_i-\tfrac15\mathbf 1)$, and for $a\ne b$ let $`m_{ab}=-\sqrt{2/3}\,(v_a+v_b)`$.

**Theorem 1.** $|m_{ab}|=1$, and $m_{ab}$ lies in the cones $V_i$ of all three $`i\notin\{a,b\}`$ (`edgeMidpoint_normSq`, `edgeMidpoint_in_voronoi`). If $`\{a,b\}`$ and $`\{c,d\}`$ are disjoint then $|m_{ab}-m_{cd}|^2=10/3$ (`edgeMidpoint_disjoint_diamSq`).

*Proof.* $|v_a+v_b|^2=3/2$ and $\langle v_a+v_b,v_k\rangle=-1/2$ for $`k\notin\{a,b\}`$, $3/4$ for $`k\in\{a,b\}`$; for disjoint pairs $\langle v_a+v_b,v_c+v_d\rangle=-1$, so $\langle m_{ab},m_{cd}\rangle=-2/3$.

**Theorem 2.** For $`\{i\}\sqcup\{a,b\}\sqcup\{c,d\}=\{0,\dots,4\}`$,
```math
m_{cd}+\tfrac23 m_{ab}=\tfrac{\sqrt6}{9}\bigl((v_i-v_c)+(v_i-v_d)\bigr)
```
(`simplex_kkt_gradient_identity`). So the tangential gradient of the distance to $m_{cd}$ at $m_{ab}$ is a positive combination of the two face normals of $V_i$ active there.

**Theorem 3.** Perturb the five cones by arbitrary functions $f_0,\dots,f_4$ on the sphere. The first-order change of the squared distance for the 15 critical pairs is a linear form in the values $f_j(m_{ab})$, and these 15 forms sum to zero (`sum_linearShift_eq_zero`). Hence no perturbation decreases all 15 critical distances at first order (`no_strict_first_order_improvement`).

*Proof.* By Theorem 2 each change is $-\tfrac{\sqrt6}{9}$ times a sum of differences $f_i(m_{ab})-f_j(m_{ab})$ over active faces; in the sum over the 15 pairs every difference occurs with both signs.

**Theorem 4.** In $\mathbb R^4$ with the contact points at an equilateral triangle of side $1$ in the plane $x_3=x_4=0$, two points $p_\pm$ within $\sqrt{1/3}$ of the centre, within $1/2$ of that plane, and within $1$ of all three contact points, are at distance $\sqrt{4/3}>1$ (`cylinder_orth_cut_diam_sq`). So a cut by the orthogonal cylinder of radius $1/2$ alone does not reduce diameters below $1$.

These facts concern one partition and one cut; they do not decide the problem.

## Computer experiments

The diameters below are maxima of local optimizations (SLSQP or hill climbing) over pairs of points in a piece, started from many seeds. They are lower bounds for the true diameters. A value above $1$ shows that the given partition fails; a value below $1$ is evidence, not proof, that it works. Random sampling is not enough: on $S^3$, samples of up to 30000 points underestimate diameters by $0.006$ to $0.08$.

Configurations are named by the contact points: "simplex" for $k=5$ at the vertices of a regular simplex, "tetrahedron" for $k=4$ at the vertices of a regular tetrahedron.

### Rotated cones

Rotating the five simplex cones by an optimized $U\in SO(4)$ relative to the contact points lowers the computed piece diameter of $K$ at $R=0.548$ from $1.0005$ to $0.9973$ in the simplex and tetrahedron configurations tested. So for these configurations the threshold of item 2 moves slightly beyond $\sqrt{3/10}$.

### Convex cuts

Power diagrams and cutting-plane partitions of $K$ into five convex cells did not reach diameter below $1$ for the simplex configuration with $R\in[0.552,0.568]$ (worst $1.0110$ at $R=0.560$), nor for $k=3,4$ with $R\in[0.548,0.612]$ (values $1.036$ to $1.059$). Splitting one of the 15 critical midpoint pairs leaves the other 14 at $1.010972$ for $R=0.560$.

### Balls

For the simplex configuration, five balls covering $K$ need radius $0.5078$ at $R=0.555$ and $0.5066$ at $R=0.560$, but only $0.4977$ at $R=0.570$ and $0.4933$ at $R=0.575$, which gives pieces of diameter below $1$ there. Four balls of radius $0.495$ leave a remainder of diameter $0.8103$ at $R=0.580$, $0.7324$ at $R=0.600$ and $0.5661$ at $R=0.632$. With a single contact point, $K=B(0,R)\cap B((0,0,0,R),1)$, four balls of radius $0.499$ leave a remainder of diameter $1.068$ to $1.265$ for $R\in[0.555,0.6324]$, so more than one contact point must be used.

### Slab cut for the tetrahedron

The width of $W$ in the direction $e_4$ normal to the tetrahedron is at most $1$, so $h_++h_-\le1$ where $h_\pm=\max_W(\pm z_4)$. A cap $`\{z_4\ge c_0\}`$ and four tetrahedral wedges below it give worst diameter $0.97596$ over all $h_+\in[0,R]$ at $R=\sqrt{3/8}\approx0.6124$, the largest circumradius of this configuration. At intermediate radii the same cut gives $1.0061$ ($R=0.550$), $1.0323$ ($R=0.570$) and $1.0094$ ($R=0.590$).

### Partitions of $S^3$

A cap $`\{z_4\ge h\}`$ has diameter $2\sqrt{1-h^2}$, and the four tetrahedral wedges in $`\{z_4\le h\}`$ have diameter $\sqrt{2\big(1+\sqrt{(1+2h^2)/3}\big)}$, as computed in `scalloped_s3.c`. Both equal $\sqrt{10/3}$ at $h=1/\sqrt6$, the same value as the simplex cones. Shaved cones with $\mathbb Z_5$ symmetry gave $1.8394$, scalloped caps with tetrahedral symmetry $1.8258$, and groupings of the 120 Voronoi cells of the 600-cell were also tried; none went below $\sqrt{10/3}\approx1.8257$. The analogous four-piece test on $S^2$ stayed at $1.7761$. On $K$ for the simplex configuration, the shaved cones gave $1.0115$ to $1.0201$ for $R\in[0.550,0.565]$ and $0.9996$ at $R=0.570$.

### Six-chromatic diameter graphs

By item 4, a finite set in $\mathbb R^4$ whose diameter graph needs six colours would need six pieces. Eighteen graphs with chromatic number six and no $K_6$, from joins of small graphs up to the Mycielski graph $M_6$ on 47 vertices, were fitted in $\mathbb R^4$ with edges of length $1$ and all other distances at most $1$. None fitted; the smallest residual loss was $0.6167$. As controls, $K_5$, $C_5$ and the Petersen graph fit and $K_6$ does not. A separate search over finite point sets found no diameter graph that needs six colours.

### Lean

| File | Content |
|---|---|
| [SimplexShaving.lean](lean/BorsukR4/SimplexShaving.lean) | Theorems 1 to 4 |
| [Audit.lean](lean/BorsukR4/Audit.lean) | The statements in full, with axiom reports; run [verify.sh](verify.sh) |

### Scripts

| Script | What it computes |
|---|---|
| [explore.py](experiments/explore.py) | Controls, subsets of regular polytopes, diameters of the simplex cones on $S^3$ and $B^4$ |
| [adversarial.py](experiments/adversarial.py) | Shaved partitions of $S^3$ and a search for hard diameter-one sets |
| [adversarial_minimax.c](experiments/adversarial_minimax.c) | Search for finite sets whose diameter graph is not 5-colourable |
| [embed_k6.py](experiments/embed_k6.py) | Fitting six-chromatic graphs as diameter graphs in $\mathbb R^4$ |
| [k_cover.py](experiments/k_cover.py) | Power-diagram and minimax covers of $K(p_1,\dots,p_k)$ |
| [k_cover.c](experiments/k_cover.c) | Faster power-diagram cover test |
| [continuum_diameter.py](experiments/continuum_diameter.py) | Local maximization of cell diameters for five-piece covers |
| [cutting_plane.py](experiments/cutting_plane.py) | Rotated simplex cones and cutting-plane partitions |
| [critical_gap.py](experiments/critical_gap.py) | Cutting planes for the simplex configuration, $R\in[0.552,0.570]$ |
| [hs_test.py](experiments/hs_test.py) | Splitting one critical midpoint pair at $R=0.560$ |
| [five_balls.py](experiments/five_balls.py) | Covering radius of $K$ by five balls |
| [chromatic.py](experiments/chromatic.py) | Clique numbers of the distance-one graph on $K$, five-ball and four-ball covers |
| [lens_k4.c](experiments/lens_k4.c) | Single contact point with four balls, and the slab cut for the tetrahedron |
| [s3_cover.py](experiments/s3_cover.py) | Colourings of the midpoint graph and groupings of 600-cell cells on $S^3$ |
| [s3_cover.c](experiments/s3_cover.c) | Shaved partitions of $S^2$ and $S^3$ |
| [smooth_s3.py](experiments/smooth_s3.py) | Smooth non-convex five-piece partitions of $S^3$ and of $K$ |
| [shaved_partition.py](experiments/shaved_partition.py) | Cones shaved with $\mathbb Z_5$ symmetry on $S^3$ |
| [scalloped_s3.c](experiments/scalloped_s3.c) | Scalloped caps with four tetrahedral wedges on $S^3$ |
