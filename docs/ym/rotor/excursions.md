# Can we cut out large regions of rough field?

[Self-rotation](../self-rotor.md) · [Reflection argument for Wilson averages](../../quantum/plaquettes.md) · [Weak-coupling patch calculation](../bending/patch-cost.md) · [Lean energy bounds](../../../ym/lean/ym_mass_gap/self_rotor/defect.lean) · [Lean heat comparison](../../../ym/lean/ym_mass_gap/self_rotor/heat.lean)

**Proposed paper theorem, 16 December 2026.** The spatial reflection, differential identities and their application to the gauge Hamiltonian below require review. The Lean files prove implications from specified reflection and heat identities. They do not construct the gauge measure.

### Statement

Take a dyadic cubic spatial torus with $M=N^3$ vertices, $N\ge8$, continuous time and radius-two $SU(2)$ links. Use one plaquette per unoriented square, $w_p=\tfrac12\operatorname{Tr}U_p$. Either $v_p=1-w_p$ (Wilson) or $v_p=1-w_p^2$ (a control). Set

$$
H_0=-\Delta+G^2\sum_p v_p,\quad G=\sqrt b\ge1,\quad
K=H_0-E_0,\qquad E_0=\inf\operatorname{spec}H_0 .
$$

Write $S(t)=\exp(-tK)$ in electric time. The physical time $\tau$ corresponds to $t=\kappa\tau$. Fix a bounded-degree adjacency on the faces, for example sharing an edge. Take $n=\lceil G^2\rceil$ and a sufficiently large **constant** $B$. Delete configurations on which some connected set of $n$ faces has mean $v_p\ge B/G$. On the remaining open set impose Dirichlet conditions and write $D(t)$ for that heat operator, extended by zero. Use the **same** shift $E_0$. Under $\log M=O(G)$ and $\log(1+\kappa)=O(G)$, at every fixed $\tau>0$ with $\kappa\tau\ge2/G$ eventually,

$$
\boxed{\displaystyle
\|S(\kappa\tau)-D(\kappa\tau)\| \le
6(1+\kappa\tau/2)\exp(-cG^2)}
\tag{1}
$$

for some $c>0$ and all sufficiently large $G$. This applies on the original Hilbert space, hence on singlets too. The deleted-set error beats every fixed power of the cutoff when $G$ is comparable to $\log(1/a)$. The estimate concerns an entire transfer operator. There is no assumption that the first two eigenvalues are separated. Changing the ground projection can still matter when interpreting vacuum expectations.

The threshold bounds an **average**. A single very bad face can survive. For a fixed small threshold $d>0$ the same argument gives a different result. Large enough **fixed** connected clusters of mean defect $\ge d$ can be excluded to any preassigned polynomial accuracy. The required cluster size depends on that accuracy and on the growth rates of the volume and $\kappa$.

### 1. Removing magnetic terms costs little ground energy

Let $A$ be any set of faces of **one orientation**, $m=|A|$, $V_A=\sum_{p\in A}v_p$. Write $E_A$ for the lowest eigenvalue of $H_0-G^2 V_A$. The useful reflection inequality is

$$
0\le E_0-E_A\le \frac{m}{M}(E_0-E_{\rm all})\le C Gm .
\tag{2}
$$

Here “all” means all faces of that orientation. The final estimate follows from $E_{\rm all}\ge0$ and $E_0\le CGM$. For the latter, use a product of translates of a fixed smooth bump in exponential coordinates on each link, of radius $G^{-1/2}$. The normalized gradient cost is $O(G)$ per link. The plaquette distance from the identity is $O(G^{-1/2})$ on the support, hence $G^2 v_p=O(G)$. The positive elliptic ground state is unique and gauge invariant, so an unrestricted trial suffices.

To see (2), first work at finite inverse temperature $T$ in electric units with a periodic time mesh $h=T/k$. Use the symmetric Trotter product of the potential factors and the product link heat kernel, with gauge averaging at each step. The projection commutes with the kinetic term and each potential separately. The inserted factor is the product over $p\in A$ of $\exp(h G^2\sum_{j=1}^k v_p(j))$. It cancels just those plaquettes at every time slice.

Reflect the **spatial columns**, keeping the whole time circle. In either direction along a marked face, cut on sites. Condition on tangential links in the two cut planes. The two halves are reflected copies and Cauchy–Schwarz applies. Perpendicular to the marked face, cut between sites. The crossing spatial face kernels are constants times $\exp(\lambda u\cdot v)$ or $\exp(\lambda(u\cdot v)^2)$ for unit quaternions $u,v$ and $\lambda\ge0$. Both are positive definite by the tensor power series. The crossing temporal faces use the positive-definite group heat kernel (nonnegative representation coefficients). Multiplying these kernels and integrating over crossing links projects one side onto gauge invariants on the cut. The kernel commutes with the simultaneous action since its factors depend only on relative group elements through class functions. This yields a positive kernel on each seam. All marks lie entirely on one side or the other. The [earlier reflection proof](../../quantum/plaquettes.md) uses the same geometry, with a different temporal kernel. See also [Fröhlich, Israel, Lieb and Simon on chessboard estimates](https://www.math.caltech.edu/SimonPapers/93.pdf).

For the resulting log partition ratio divided by $T$, twice the value on any pattern is bounded by the sum of the values on the two mirrored patterns. The mark counts add exactly. First pass $k\to\infty$ at fixed $T,N,G$, then $T\to\infty$. At fixed volume the Trotter trace convergence follows by dominated convergence on the compact group heat bridges, including the end gauge rotation. The potential is bounded at this step. The ground energy in each projected trace equals the unrestricted one by positivity and uniqueness. Thus the same inequality holds for the losses $E_0-E_A$. To check dissemination, maximize the loss minus $m(E_0-E_{\rm all})/M$ over patterns. Both reflections of a maximizer are maximizers. Double a run of identical layers by reflecting across its boundary until it fills the period, then proceed in the two other directions. The final constant pattern has value zero. The [finite argument](../../../ym/lean/ym_mass_gap/self_rotor/defect.lean) starts at the two reflection properties.

By the variational principle, (2) gives the volume-independent **form inequality**

$$
G^2 V_A \le K + CGm I . \tag{3}
$$

It still holds on any Dirichlet subdomain by zero extension. This step upgrades a vacuum estimate to an estimate for arbitrary wavefunctions.

### 2. A short time controls tails for every packet

Let $U(s)$ be either heat operator and $f_s=U(s)f$. For $0\le s\le1/G$ set $\alpha=G^2s/4$ and $y_s=e^{\alpha V_A}f_s$. Product differentiation and integration by parts give

$$
\frac12\partial_s\|y_s\|^2
= -\langle y_s,K y_s\rangle_{\rm form}
+\int (\alpha' V_A+\alpha^2|\nabla V_A|^2)|y_s|^2.
$$

Use the restricted form for killed heat. Multiplication by the smooth weight preserves the form domain. On each of the four links, $|\nabla_e w_p|^2=(1-w_p^2)/4$ and $|\nabla_e v_p|^2\le v_p$ for both potentials. At most two faces of one orientation share a link. Consequently $|\nabla V_A|^2\le8 V_A$ and $\alpha'+8\alpha^2\le3G^2/4$. From (3),

$$
\|e^{G V_A/4}U(1/G)\|\le e^{Cm},\qquad
\|\mathbf1_{\{V_A\ge l\}}U(s)\|^2\le e^{2Cm-Gl/2}\quad(s\ge1/G).
\tag{4}
$$

The second estimate uses contraction for the extra time. Replacing the evolved input by an arbitrary unit packet with spectral support below $E$ costs a factor $e^{2E/G}$ in the squared bound. No mean energy argument is needed.

Now allow arbitrary orientations. Let $Z$ be the maximum of $\sum_{p\in A}v_p/n$ over connected sets of exactly $n$ faces, or zero when no such set exists. Write $D_*$ for a constant such that at most $3M\exp(D_* n)$ such sets occur. A depth-first traversal of a rooted spanning tree uses $2(n-1)$ bounded-degree steps, giving such a constant. If $Z\ge d/4$, one orientation within a witnessing set carries at least $nd/12$. The sum of squared norms over these events bounds the squared norm on their union. Thus

$$
\|\mathbf1_{\{Z\ge d/4\}}U(s)\|^2
\le q^2:=9M\exp\{(D_*+2C-Gd/24)n\}
\quad(s\ge1/G). \tag{5}
$$

Take $d=B/G$ with $B/24>D_*+2C+2$. Then $q\le e^{-cG^2}$ as claimed. At fixed $d$ take $n$ large enough to beat $\log(9M)$, the time prefactor and the desired accuracy.

### 3. Comparing evolution even between observation times

An instantaneous probability bound alone could miss many short visits to the deleted set. Here is a way to control their effect. Work in $L^2(\Psi^2\,dU)$ after multiplication by the original positive normalized vacuum $\Psi$. Both forms are now $\int |\nabla u|^2\Psi^2\,dU$ on their respective domains. All the multiplication and heat norm bounds above are unchanged.

Take $\chi=1$ below $Z=d/2$, zero above $3d/4$, linear in between. Let $\zeta=0$ below $d/4$, one above $d/2$, also with a linear transition. For unrestricted orientations each link meets at most four marked faces, so $|\nabla Z|^2\le16 Z/n$ almost everywhere, using the bound on each competing mean. Thus the two cutoff gradients are at most $16/\sqrt{nd}$, hence at most one for the stated scaling and for sufficiently large fixed $n$ in the second version. These Lipschitz cutoffs are valid form multipliers. The support of $\chi$ lies inside the retained domain. Also $\zeta=1$ on the support of $\nabla\chi$ up to null sets.

Put $r=\kappa\tau/2\ge1/G$. Use either order $(U,V)=(S,D)$ or $(D,S)$. For unit inputs $x,y$ and $0\le s\le r$ define

$$
u(s)=U(r+s)x,\quad v(s)=V(r-s)y,\quad
J(s)=\operatorname{Re}\langle v(s),\chi u(s)\rangle,\quad
A(s)=\|\zeta u(s)\|^2,\quad L(s)=\|v(s)\|^2 .
$$

At time zero the extended Dirichlet evolution is the projection onto functions supported in the domain. Write $a=\|\zeta\nabla u\|$ and $b'=\|\nabla v\|$. By (5), $\|(1-\chi)u\|,\|\zeta u\|,\|\mathbf1_{\{Z\ge d/4\}}u\|\le q$. Differentiating on the open interval gives

$$
|J'|\le a+qb',\qquad A'\le-2a^2+4qa,\qquad L'=2(b')^2.
$$

Indeed the two copies of $\chi\nabla u\cdot\nabla\bar v$ cancel. The two remaining terms have a derivative on the cutoff. The coefficients in the next estimate follow by completing three squares,

$$
2q|J'|+A'-\frac{q^2}{2} L'\le 6 q^2 .
$$

Since $A(0)\le q^2$, $A(r)\ge0$ and $L(r)-L(0)\le1$, we obtain $|J(r)-J(0)|\le(1+3r)q$. Removing $\chi$ at either endpoint costs at most $q$. The projection at the killed endpoint fixes $\chi u$. Each full matrix element is within $3(1+r)q$ of the mixed middle element. Swap $x,y$ for the second order to compare $\langle y,S(2r)x\rangle$ and $\langle y,D(2r)x\rangle$ through the common real part of $\langle D(r)y,S(r)x\rangle$. This proves (1). Working with real parts loses nothing by the choice of test vector. [Lean proof from the differential inequalities](../../../ym/lean/ym_mass_gap/self_rotor/heat.lean).

### 4. What this reduction buys

Eigenvalues of two positive compact operators differ by at most their norm distance at each common index by min–max. In a common symmetry sector containing the vacuum, let $\lambda_0,\lambda_1$ be the two largest eigenvalues of $D(\kappa\tau)$, and $\epsilon$ the error in (1). Then $1-\epsilon\le\lambda_0\le1$ and

$$
|\lambda_1/\lambda_0 - e^{-\tau\Delta_{\rm full}}|\le 2\epsilon
\quad(\epsilon<1).
$$

The upper bound uses $\lambda_1\le\lambda_0$ when removing the normalization. Thus a physical transfer gap on either family transfers to the other up to vanishing error. For sectors without the vacuum, keep the same absolute subtraction and compare the individual eigenvalues. In particular a continuum construction can still require separating winding sectors and proving convergence of local states. An unconstrained periodic gap can be stronger than the desired physical gap.

The surviving problem is collective. There may be smooth variations on scales much larger than these connected sets, or a sparse population of isolated defects. The cutoff controls neither the holonomy of a macroscopic loop nor the Poincaré constant on the retained domain. The [control with a second plaquette minimum](control.md) tests exactly that limitation.
