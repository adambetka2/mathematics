# A direct Wilson bound at every dyadic radius

20 December 2026 · [Direct approach](../rigidity/gtg-direct.md) · [Marked slab](gtg-marked-slab.md) · [Numerical GTG clause](../../../ym/lean/ym_mass_gap/quantum_rigidity/gtg_projected_scale.lean#L323) · [Finite checks](../../../ym/lean/ym_mass_gap/quantum_rigidity/gtg_marked_slab.lean)

**Paper theorem.** On the original four-dimensional Wilson torus two thin square loops in a normalized positive-time state obey
$$
      \boxed{\quad \Phi_+(C_\ell)\ge
          c_G\min\left(1,\frac{\ell}{1+b}\right)^2 .\quad}              \tag{1}
$$
This holds simultaneously for all integer side lengths $1\le\ell\le RD/4$ and base points on the near pin, on the ordered tail specified below. Here $R$ is the physical period, $D$ the number of links per physical unit and $b$ the Wilson coefficient. The constant depends only on the group and its trace metric. The bound supplies a lower comparison for the scale clauses in the [original GTG implication](../../../ym/lean/ym_mass_gap/quantum_rigidity/gtg_convexity_bridge.lean#L545). It makes no energy assertion. In fact section 5 proves that these particular loops can yield a large reading at a vanishing physical radius, in the vacuum and the normalized excited state alike.

## 1. The two loops and the state

Use a compact matrix group in a fixed faithful unitary representation with [nonabelian Lie algebra](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/Geometry.lean#L25-L45). The argument up to section 5 needs no connectedness assumption. Write $\tau$ for normalized real trace and $\|\cdot\|$ for the normalized Hilbert–Schmidt norm. Take the positive coordinate squares $P,Q$ based at the same vertex on the time-zero slice $X$ in the ordered planes $12,32$, respectively. They can share the last side. Each has a private outgoing side. Define
$$
 C_\ell=1-\tau(PQP^{-1}Q^{-1})=\tfrac12\|PQ-QP\|^2 .
$$
Let $U$ be the opposite slice. In the notation of the [slab calculation](gtg-marked-slab.md#1-which-expectations-are-being-measured) take
$$
 F=\mathbb E[M\mid X,U],\qquad B=\mathbb E|F|^2,\qquad
             \Phi_+(W)=\mathbb E[|F|^2 W]/B.
$$
The theorem includes the vacuum $M=1$, the centered stress difference and any fixed finite linear combination of words of fixed lattice tokens at converging locations with **distinct strictly interior physical times within each word** in the positive half. Coefficients may be bounded functions of the cutoff and period at fixed period. Require $\liminf_N B>0$ at the fixed period. This holds eventually in the period for marks with positive ordered limiting reflection norm. Each placement, however late, and period are fixed before the mesh limit. The start of the mesh tail may depend on both and on the mark.

We use the pinned realizing data, including [divisibility and the bare interval](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/CutoffTrajectory.lean#L25-L36), [local support](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/CorrelationHierarchy.lean#L12-L24), [translation and reflected token identities](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/LatticeFields.lean#L50-L70) and [fixed-period moments of arbitrary finite order](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/FiniteVolume.lean#L28-L40). No multiscale effective action, pressure bound, bare insertion norm estimate or assumption of spatial mixing enters (1). For the vacuum, section 2 by itself gives (1) at every cutoff on which the loops fit.

## 2. A rotation spread along one side

Choose unit Lie algebra elements $A,B_0$ with nonzero bracket. For some $\kappa,t_0>0$ depending only on the representation,
$$
        a=\exp(t A),\quad c=\exp(t B_0),\qquad
        \|ac-ca\|\ge\kappa t^2\qquad(0<t\le t_0).
$$
This follows from the quadratic Taylor coefficient. For $SU(2)$ one may take perpendicular imaginary quaternion units, $t_0=1/5$ and $\kappa=1$ since the left side is $2\sin^2 t$.

For arbitrary background holonomies set $P_0=P$, $P_1=aP$, $Q_0=Q$, $Q_1=cQ$. The matrix commutator product rule and unitary invariance give
$$
      \|ac-ca\|\le\sum_{i,j=0}^1\|P_i Q_j-Q_j P_i\| .                  \tag{2}
$$
Indeed expand $a=P_1 P_0^{-1}$ and $c=Q_1 Q_0^{-1}$ and use $\|[V^{-1},W]\|=\|[V,W]\|$. Thus at least one of the four prices is at least $\kappa^2t^4/32$.

Condition on all links outside the two private sides. For the first side write $V_i$ for its successive links and $L_i=V_0\cdots V_{i-1}$, with $L_0=1$. Act by
$$
       (T_t V)_i=L_i^{-1}\exp((t/\ell) A)L_i V_i
            \qquad (0\le i<\ell).
$$
The transformed prefixes are $\exp(i t A/\ell)L_i$, where $i$ is the integer index. Thus the product on that side acquires the factor $a$ on the left. The map is triangular and preserves product Haar by iterated integration. Its velocities are unchanged along the flow since the additional prefix commutes with $A$, hence $T_s T_t=T_{s+t}$. The second side uses $B_0$ independently. For each binary choice of active sides denote the resulting simultaneous map again by $T_t$.

Let $w$ be the normalized conditional density with respect to the remaining product Haar. Along this flow
$$
        \left|\frac{d^2}{ds^2}\log w(T_s V)\right|
                \le 24 b\sum_e |v_e|^2\le 48 b/\ell .
$$
Indeed the normalized trace of a face has second derivative in absolute value at most $(\sum_{e\in p}|v_e|)^2$ by trace Cauchy, also for inverse links. There are four edges per face, six faces per edge, and at most $2\ell$ velocities each of norm $1/\ell$. For a single face repeated differentiation of one factor uses its squared generator, whose normalized trace norm is $|v_e|^2$. A centered second difference and invariance of Haar give the conditional bound
$$
 \int \left(\frac{w(T_{-t}V)}{w(V)}\right)^2 w(V)\,dV
 \le e^{48bt^2/\ell}\int w(T_{-2t}V)\,dV=e^{48bt^2/\ell}.
$$
Choose $t=t_0\sqrt{\min(1,\ell/(1+b))}$ and let $I$ be the event $C_\ell\ge\kappa^2t^4/32$. By (2) the four preimages cover the space. If the unrotated conditional probability is $q$, each preimage has probability at most $e^{24t_0^2}\sqrt q$ by Cauchy. Therefore, for **every** exterior,
$$
             \mathbb P(I\mid\text{exterior})\ge
             p_0:=e^{-48t_0^2}/16 .                                \tag{3}
$$
The gain of a factor $\ell$ in the rotation cost is essential. A single rotated edge would have cost of order $b$ at every radius.


## 3. Passing to the normalized excitation

Two consequences of the fixed-period data suffice. At each fixed $R,M$ there is an even integer $p$ and a finite $K_{R,M}$ such that for every pin event $E$ measurable with respect to $X$,
$$
  \Phi_+(1_E)\le K_{R,M}\mathbb P(E)^{1/p},\qquad
  \sup_{\substack{|W|\le1\\ W=W(X)}}|\Phi_+(\tau_z W)-\Phi_+(W)|
                     \longrightarrow0                              \tag{4}
$$
for each fixed spatial displacement $z$ in lattice units. The event or test may depend on the cutoff.

Here are details extending the [single-insertion argument](gtg-marked-slab.md#2-a-slab-estimate-which-does-not-use-a-bare-stress-norm). Expand $\overline{M\circ\theta} M$ word by word. Choose a fixed earlier denominator $d=D_h$ so $1/d$ is strictly smaller than every time gap in each resulting circular product including the mark at zero. Put $p=Rd$, $w=D/d$, eventually an integer. Assign a strip of width $w$ to each token and one to $W$. Write $P_{\rm tr}$ for the positive symmetric transfer, $Z=\operatorname{Tr} P_{\rm tr}^{RD}$. For a token $L$ supported within $r$ layers of its center let
$$
 A_L=P_{\rm tr}^{w/2-r}M_L P_{\rm tr}^{w/2-r},\qquad
       s_p(L)=(\operatorname{Tr}|A_L|^p/Z)^{1/p},
$$
where $M_L$ marks the central $2r$ steps. Use multiplication for a slice observable. With $n$ assigned strips, insert the remaining gaps $P_{\rm tr}^{g_i}$ of lengths $g_i$ summing to $RD-nw$. Schatten Hölder uses exponent $p$ on each strip and $RD/g_i$ on each nonempty gap. The normalized gap factors are one. Fractional exterior powers combine to integer lengths under the trace.

As $p$ is even, $s_p(L)^p$ is the alternating reflected moment with centers spaced $1/d$ apart. Shift the array away from the seam before taking limits. Its centers are distinct in physical time so the fixed-period estimates bound this moment. The same expansion gives $s_p(\tau_z L-L)\to0$ since $z/D\to0$. For a slice mark $W$ the ordinary Hölder bound is $s_p(W)\le\|W\|_p$. On that slice $\Phi_+(W)=\mathbb E[\overline{M\circ\theta} M W]/B$ by reflection and the product decomposition. Combining the bounds gives the first assertion of (4). Moving the translation onto all the tokens and telescoping gives the second. In particular constants in (4) are independent of the loop length and spatial location. The high-order moment bound on $L$ is a bound at **separated** centers.

Now take $J$ translates by $z_j=4j(e_1+e_3)$, $1\le j\le J$. For fixed $J$ the translated first sides have distinct third coordinates and the translated second sides distinct first coordinates on sufficiently large tori. No other translated pair uses either private side of a given pair. Thus each success indicator $I_j$ has conditional expectation at least $p_0$ given all preceding indicators, by (3). No independence of adjacent plaquettes is needed. Iterated conditioning gives
$$
 \mathbb E\exp(-\textstyle\sum_j I_j)
       \le(1-p_0(1-e^{-1}))^J,\qquad
 \mathbb P\!\left(\textstyle\sum_j I_j<Jp_0/2\right)
       \le e^{-(1/2-e^{-1})p_0 J}.
$$
By (4) choose a fixed $J$ at that period and placement so the exceptional event has $\Phi_+$ probability at most $1/4$. The marked average success probability is then at least $3p_0/8$. The second assertion of (4) makes the original success probability at least $p_0/4$ on a common mesh tail. We applied translation continuity to **indicators** before multiplying by the possibly small price. This proves (1) with
$$
                    c_G=\kappa^2 t_0^4 p_0/128 .
$$

## 4. The scale inequalities

Take $A_0\ge1$ independent of period such that $1+b\le A_0(1+\log D)$, available from the bare interval. For $1\le\ell\le D$,
$$
       \ell(1+\log(D/\ell))\ge 1+\log D
$$
by monotonicity in $\ell$. Therefore with $c=c_G/A_0^2$,
$$
                \Phi_+(C_\ell)\ge\frac{c}{(1+\log(D/\ell))^2}.       \tag{5}
$$
Fix $0<R_0<1/2$, and let $K$ be the first $k$ with $R_k=2^k/D\ge R_0$. Put
$$
 \mathcal C_k=\frac{c}{(1+\log(D/2^{\min(k,K)}))^2},\qquad
 C_*=\frac{c}{(1+\log(1/R_0))^2}.
$$
This positive comparison lies below the actual reading through $K$. With $c_N>0$, set $\beta_{\rm mesh}=\log D/c_N$, $\alpha=c_N/\sqrt c$, $B_0'=1/\sqrt c$. Then
$$
 \mathcal C_0^{-1/2}=\alpha\beta_{\rm mesh}+B_0',\qquad
 \mathcal C_{k+1}^{-1/2}=\mathcal C_k^{-1/2}-\alpha\log 2/c_N
                      \quad(k<K).
$$
Here $K$ is precisely the first crossing of $C_*$ by the comparison, $R_K\in[R_0,2R_0)$ and $e^{-c_N\beta_{\rm mesh}}=1/D$. The measured price itself need not obey that difference equation. The spacing parameter differs in meaning from the coefficient $b$ in the action. The scalar implication from (5) is formalized in [`dyadic_comparison`](../../../ym/lean/ym_mass_gap/quantum_rigidity/gtg_projected_scale.lean#L323).

To apply [`gtg_instance`](../../../ym/lean/ym_mass_gap/quantum_rigidity/gtg_projected_scale.lean#L378) the original cost of the excitation still has to be at least $\mu_*/R_K$ per squared norm. It is enough to do this at the first crossing since the right hand side is decreasing thereafter. Equation (5) contains no bound on that cost. Moreover the point words in section 1 must be matched to any proposed continuum detector family. No such matching is implicit in this calculation.

