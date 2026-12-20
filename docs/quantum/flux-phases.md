# Two possible flux patterns and stability under a change of period

[Paired transfer](flux-pair.md) · [Local comparison](twist-limit.md) · [Thermal iteration](thermal.md)

**Paper argument.** A small overlap of electric and magnetic sectors on a symmetric torus forces one of two patterns. A uniform thermal estimate on nearby rectangles prevents switching between them on successive large cubes at the **same coupling**. This does not select which pattern occurs.

## 1. The symmetric cube

Use four axes, time and three spatial directions. Write $m,e,k\in\mathbb F_2^3$ for magnetic twist, electric flux and temporal twist. Magnetic bit $i$ labels the spatial pair complementary to $i$. Use the normalization
$$
 A_{me}=Z_m^e/Z_0^0,\qquad
 B_{mk}=\sum_e(-1)^{e\cdot k} A_{me},\qquad q=B_{00}.
$$
Thus $B$ gives twisted partition functions in units of the **neutral** trace. Assume $A,B\ge0$, $A_{00}=1$, and invariance of $B$ under permutations of the four axes, acting on its six twist bits as edges of a graph. Define
$$
 \epsilon=\frac{\sum_{m,e} Z_m^e Z_e^m}{(Z_0^0)^2}-1
 =\sum_{(m,e)\ne(0,0)} A_{me} A_{em}.
$$

Fourier inversion gives $A_{me}\le A_{m0}$ and $B_{mk}\le B_{m0}\le8A_{m0}$. In particular $1\le q\le8$. By spatial permutations let $a,b,c$ be $A_{0e}$ for Hamming weights one, two, three. The corresponding values of $B_{0k}$ are
$$
 u=1+a-b-c,\qquad v=1-a-b+c,\qquad w=1-3a+3b-c .
$$
For one or two spatial edges $B_{m0}$ equals $u$ or $v$ by changing the time axis. A two-edge star becomes one spatial and one temporal edge by choosing a leaf as time, hence $v\le u$. A three-edge star similarly gives $w\le v$. Thus $0\le c\le a$ and $0\le b\le(a+c)/2\le a\le1$. In particular $u\ge1-a$. For a unit bit $i$,
$$
 \epsilon\ge 6a A_{i0}\ge\tfrac34 a u\ge \tfrac34 a(1-a).
 \tag{1}
$$

* **Electric branch** $a\ge1/2$. Then $u\le8\epsilon/3$. Every nonempty twist has $B_{mk}\le u$. Indeed the remaining spatial graph is either empty, one edge, a path of length two, or a triangle. In the last case $B_{m0}$ is a triangle and changing time to a triangle vertex leaves just one spatial edge. The first three cases use $w\le v\le u$ and $B_{mk}\le B_{m0}$. Thus $A_{me}\le u$ for $m\ne0$, while $1-A_{0e}\le u$ by inversion, since a nontrivial character has four minus signs.
* **Magnetic branch** $a\le1/2$. Then $a\le8\epsilon/3$. Every nonzero electric sector at $m=0$ has $A_{0e}\le a$. For a single twist $1-B_{mk}/q\le 8a\le64\epsilon/3$. For **all** twists the bound is
$$
 \boxed{0\le 1-B_{mk}/q\le48\epsilon+2\sqrt{3\epsilon}.}
 \tag{2}
$$

To prove (2), put $D_{mk}=q-B_{mk}$ and $d_1=q-u$, $d_2=q-v$, $d_3=q-w$. These are $2a+4b+2c$, $4a+4b$, $6a+2c$, each at most $8a$. Every row satisfies
$$
 D_{mk}-D_{m0}=2\sum_{e:\,e\cdot k=1} A_{me},\qquad
 D_{mk}\le\sum_{j=1}^3 D_{m,i_j}-2D_{m0}
 \tag{3}
$$
where $i_j$ is a unit bit. The inequality is a union bound.

1. For a single spatial edge with normal $i$, either adjacent temporal edge gives a two-edge star. Thus for each of the two bits $j\ne i$, the mass with electric bit $j$ set is $(u-v)/2=a-c$. Outside those two events only $e=0,i$ remain. Set $h=A_{ii}$, so $3h^2\le\epsilon$. The whole row has $D_{ik}\le R=d_1+2h+4(a-c)$.
2. For two spatial edges, adding one temporal edge gives a three-edge star in one case. In the two other cases it gives a path with a degree-two vertex. Making that vertex time leaves one spatial edge. By (3) the row has $D_{mk}\le2R+d_3-2d_2\le10a+4h$.
3. For the spatial triangle alone $D_{m0}\ge d_1$ by choosing time at a triangle vertex. With one temporal edge take its triangle endpoint as time, leaving a single spatial edge. Hence $D_{mk}\le3R-2d_1\le18a+6h$.

Together these estimates give (2) since $q\ge1$. They also give $|A_{m0}-1|\le18a+6h$ and $A_{me}\le(18a+6h)/2$ for $e\ne0$, by averaging the row and using (3).

**Sharpness for these algebraic inputs.** Set $B_{mk}=1-\delta\,\mathbf1_{\{m\cdot k=1\}}$ for $0<\delta<1$. The bit $m\cdot k$ counts the parity of occupied opposite-edge pairs and is invariant under every permutation. Row zero of $A$ has only $A_{00}=1$. Every other row has $A_{m0}=1-\delta/2$, $A_{mm}=\delta/2$ and zeros elsewhere. Then $\epsilon=7\delta^2/4$, so the square root in the all-twist estimate is necessary. For linear errors take $A_{me}=(1-p)\mathbf1_{\{m=0\}}+p\mathbf1_{\{e=0\}}$. This gives $\epsilon=14p(1-p)$ and $B_{mk}=p$ on every nonempty graph. The two endpoints show the linear scales on either branch. These are arrays satisfying the stated identities. No Wilson realization is assumed.

## 2. Interpolating between cubes

Fix the same pair of axes $12$ throughout. On any rectangle write $r=Z_{\{12\}}/Z_\varnothing$ for its single-twist ratio and $d=1-r$. In varying one length $t$, use that axis as transfer time. Let $\lambda$ be the periodic top eigenvalue for the other three lengths and $W(t)=Z_\varnothing(t)/\lambda^t$. Suppose $1\le W\le C$ on the rectangles specified below. The following two sequences are traces of powers of nonnegative contractions, allowing multiplicity factors.

* If the varying axis is incident to $12$, then $d(t)W(t)$ is twice the normalized trace in the negative parity sector of the center involution.
* On either other axis $r(t)W(t)$ is the normalized trace with fixed spatial twist $12$. The twisted top eigenvalue is at most $\lambda$, since $Z_{\{12\}}\le Z_\varnothing$ for every time length by using an incident axis as time and then taking large powers.

Consequently, for $y=d$ in the first case and $y=r$ in the second, $yW$ is decreasing and log-convex. So is $W$. For $s\ge1$, Hölder interpolation between $n-s$ and $n+1$ gives
$$
 y(n+1)\le C y(n),\qquad
 y(n+1)\ge y(n)^{1+1/s} C^{-1/s}.
 \tag{4}
$$
Indeed $(yW)(n)^{s+1}\le(yW)(n-s)(yW)(n+1)^s$, with $(yW)(n-s)\le C$ and $W(n+1)\le W(n)$. In particular
$$
 1-y(n+1)\le (1+1/s)(1-y(n))+\log(C)/s .
 \tag{5}
$$
The choices $s=1$ and $s=\lfloor n/2\rfloor$ give a coarse uniform comparison and a loss of order $1/n$, respectively.

To go from side $n$ to $n+1$, increase each axis once. On a magnetic cube grow the incident axes first, keeping $d$ small by (4), then the other axes, keeping $r$ large. On an electric cube grow the other axes first and interchange $r,d$ in the argument. Write $x=d$ for an initially magnetic cube and $x=r$ for an initially electric cube. In either case
$$
 x_n\le64\epsilon_n/3,\qquad
 1-x_{n+1}\ge (1-C^2 x_n)^4/C^3
 \quad\text{if } C^2x_n\le1 ,
$$
using $s=1$ on the final two steps. The symbol $x_{n+1}$ retains its initial meaning. For $C\le16$ and both $\epsilon_n,\epsilon_{n+1}\le 2^{-22}$ this lower bound is at least $1/(16C^3)>64\epsilon_{n+1}/3$, ruling out either switch. Alternatively, with the longer interpolation, (5) gives
$$
 x_{n+1}\le(1+1/s)^2 C^2 x_n +(2+1/s)\log(C)/s.
$$

Only $W$ at times $n,n-s$ with other lengths in $\{n,n+1\}$ is needed. A [paired thermal bound](flux-pair.md) supplies it since $W\le8Z_0^0/\lambda^t\le8\sqrt{\sum_{m,e} Z_m^e Z_e^m}/\lambda^t$ on each rectangle. In the [one-side extension argument](thermal.md#extending-one-side), choose $3t_j\le n-1<6t_j$ with $t_j$ the doubled test scale. Each extension to the other lengths costs at most $7/2$ on the paired log trace, and $n-\lfloor n/2\rfloor\ge t_j$. Thus decay on the doubled test scales gives $C\le16$ eventually. On cubes the paired normalized trace excess also bounds $\epsilon$ since $Z_0^0\ge\lambda^n$ for the neutral Wilson vacuum.

This proves eventual constancy of the branch under those thermal hypotheses at a fixed coupling. Applying the same reasoning across different bare couplings would require estimates connecting the couplings. Local correlations under a neutral projection can instead be compared by [transverse reflection positivity](twist-limit.md) on either branch.
