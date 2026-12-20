# A one-axis mass-gap test from a dyadic mean

[Lean theorem](../../ym/lean/ym_mass_gap/axis.lean) · [Statement checks](../../ym/lean/ym_mass_gap/axis/statement_audit.lean) · [Verification targets](../../checks/targets.tsv) · [Construction](construction.md) · [Periodic shear](shear.md)

**Conditional result.** For a supplied continuum Osterwalder–Schrader system, the total translation current in one direction suffices under the hypotheses below. At a passing scale $s$, Lean proves a rate of $s/2$ on the entire centered OS space. The proof uses the action of the charge on a cyclic family of local words. It has no detector edge or analytic packet hypothesis.

**The new test allows individual scales to fail.** Fix $L_j=2^j L_0$, $s_j=1/L_j$ and let $K_j$ denote the self-adjoint point insertion for the translation-normalized shear at the center of the slab of width $L_j$, with the Wick phase restored and the factor $L_j^4$ included. Write $u_j=\|K_j\|$. For arbitrarily large positive integers $n$, require

$$
\frac1n\sum_{j=0}^{n-1}u_j\le10^{-25}.
$$

With the [family of operator identities](../../ym/lean/ym_mass_gap/axis.lean) this implies a positive gap. One can replace $u_j$ by the signed row bounds below. The threshold is a conservative proof constant. The conclusion at a selected scale gives $m\ge 1/(2L_j)$. The asymptotic test alone gives no numerical value for $j$.

The missing Yang–Mills estimate is precisely where this becomes a dynamical question. The formal proof does not construct the continuum system, identify its insertions or prove the dyadic bound from the Wilson action.

## Why the whole sector is tested

At one fixed physical scale let $P_i$ be the nested cuts at dimensionless energies $e_i=(1+(3/4)^i)/2$. Use the [existing translation identity](../../ym/lean/ym_mass_gap/descent/channel.lean) for the second spatial difference of the current $J$. Given
$\|P_0JP_0\|\le B$, $\|JP_0\|\le M$ and the [descent budget](../../ym/lean/ym_mass_gap/descent/iteration.lean), its iteration bounds the compressed second difference by $4B/32^{2i}$.

Keep the actual charge $Q_i$ with the right input cut $P_{i+1}$. Its low output costs at most $4C_*B/32^i$. The time filter puts $2^N32^{4i}$ in the denominator of the high output while the spatial cost grows as $C_*32^i$. [Charge](../../ym/lean/ym_mass_gap/axis/charge.lean) therefore proves

$$
\|Q_i\|\le 4 C_*(B+M)32^{-i}.
$$

For $x$ fixed by all the cuts, assume the same charges give the [Ward identity](../../ym/lean/ym_mass_gap/axis/ward.lean) in the limit against $v=O\Omega$ in a dense family,

$$
\langle px,v\rangle=\lim_i\big(\langle Q_i x,v\rangle-\langle O^*x,Q_i\Omega\rangle\big).
$$

Each fixed pairing vanishes. Density yields $px=0$. Now write $h=H/s$ and use a boost $B_v$ of velocity $0<v<1$ in the tested direction. The weak identity is

$$
\sqrt{1-v^2}\,\langle px,B_vx\rangle=\langle x,B_v(px+vhx)\rangle.
$$

Divide by $v$ and take $v\downarrow0$. This gives $\langle x,hx\rangle=0$ without placing the boosted vector in any cut. In particular it works at the endpoint $1/2$.

[Window](../../ym/lean/ym_mass_gap/axis/window.lean) proves strong convergence of $P_i y$ using the difference of the squared norms. The first moments of those vectors tend to zero. [Spectral](../../ym/lean/ym_mass_gap/axis/spectrum.lean) requires one scalar measure per centered OS vector. It must give both the first moments on the actual cuts and the Laplace transform for the same OS semigroup. The measure can approach zero arbitrarily closely but has no vacuum atom. Its weight on $(0,1/2]$ vanishes. The continuum can still have a spectral edge at $1/2$ approached from above.

The transfer estimate holds on the supplied real OS space. An isometry embeds this space into the Hilbert space used for the current. For a complex physical realization one can take real parts of pairings, including both $O$ and $iO$ as probes. Simply treating the entire complex space as the tested real OS space would make $i\Omega$ a centered zero-energy state. To transfer a result from a real form to the complex theory one must identify its complexification with the desired vacuum sector. A nonzero centered witness remains an explicit input to [the finite upper bound and survival result](../../ym/lean/ym_mass_gap/axis.lean).

## How one average pays for two estimates

Use a real-time test made from a smooth even probability bump supported in $[-1/6,1/6]$ convolved with five uniform probability boxes on that interval. The support stays within $[-1,1]$. This changes the real-time smearing in [the paper construction](construction.md). The Euclidean test uses the centered **point** slab of [the shear calculation](shear.md). Its identification with the real-time field is required.

Here is the intended realization of the [slab hypotheses](../../ym/lean/ym_mass_gap/axis/slab.lean). On energies through one, undoing the two half-slab heat factors costs at most $e<3$. Through two it costs at most $e^2<8$. For output energies in $(2^i,2^{i+1}]$ with $1\le i\le j$, use the shorter slab $K_{j-i}$. Undoing its padding costs at most eight, and rescaling costs $16^i$. Each time box gives a factor at most $6/(2^i-1)\le12/2^i$ by the separated-band commutator identity. Five boxes leave $16^i(12/2^i)^5=12^5/2^i$.

Put $a_j=\sum_{r<j}2^{r-j}u_r$. Lean proves the two bounds

$$
\|P_0J_j P_0\|\le3u_j,\qquad
\|J_jP_0\|\le 8u_j+8\cdot12^5a_j+\varepsilon_j .
$$

For the remaining shells $i>j$, [Ultraviolet](../../ym/lean/ym_mass_gap/axis/ultraviolet.lean) takes a polynomial estimate $C2^{ip}$ on a derivative block, $p+1$ bounded-band identities and convergence of the shell sum. It gives $\varepsilon_j\le 12^{p+1}C2^{-j}$. These identities can be sought by integration by parts on the smooth smearing. The proof does not assume any gap to discard high energies.

The [scale selection](../../ym/lean/ym_mass_gap/axis/mean.lean) rests on an exact cancellation,

$$
2a_{j+1}=a_j+u_j,\qquad
\sum_{j<n}a_j+2a_n=\sum_{j<n}u_j.
$$

Use $k=22$, $N=44$, $B=2^{-54}42^{-5}$ and $M=2^{22}B$. The combined cost $(3\cdot2^{22}+8)u_j+8\cdot12^5 a_j$ has prefix sum at most $14\,573\,576\sum_{j<n}u_j$. The mean test forces arbitrarily late scales with cost at most $1.5\cdot10^{-18}$. Once $\varepsilon_j\le10^{-19}$, this fits below $M>1.78\cdot10^{-18}$ and pays for both estimates at the **same** scale.

## Where the gauge dynamics must enter

Let $Z_{j,n}$ be a signed moment of two rows with $2n$ marks each. For a dense family of vectors require the transverse reflection estimate $\|K_j^n x\|^4\le c_{j,x} Z_{j,n}$ with finite costs independent of $n$. Given $d_j\ge0$, it suffices to have $Z_{j,n}\le d_j^{4n}$ for arbitrarily large $n$ at each $j$. [Rows](../../ym/lean/ym_mass_gap/axis/rows.lean) proves $u_j\le d_j$ by Cauchy–Schwarz and density. A vector expanding faster than $d_j$ would keep doing so under iteration and overwhelm any fixed endpoint cost.

[Shear, equations (9)–(17)](shear.md) proposes $d_j=D(L_j)$ from a signed sixteen-point function and a partition-function ratio. That step is on paper. It requires the same normalized insertion, frozen bare parameters on both boxes, mesh limit before volume limit, and passage to the same phase. Under those identifications the remaining target is a mean of the $D(L_j)$ at most $10^{-25}$ along arbitrarily long prefixes. The fixed-spacing strong-coupling bound cannot be substituted along a weak-coupling refinement.

## One periodic row on the original box

[The single-row argument](row.md) gives a second route to the same mean. For an even number $M=R/L_j$ of sites let $t_j(R,N)$ be the real nonnegative $M$th root of the signed full-row expectation $(-1)^{M/2}\omega_{N,R}(\prod_i F_i)$. Here $F_i$ is the matched, time-odd shear with its $L_j^4$ factor. The proof in [Periodic](../../ym/lean/ym_mass_gap/axis/periodic.lean) starts at the following input for a symmetric continuum insertion $V_j$ before selection of a phase.

For each vector $x$ in a dense family, take one finite $c_x\ge0$. For every fixed $k>0$, require matrix elements $a_{x,k}(R,N)$ converging to $\|V_j^k x\|^2$ with the mesh limit first. Require eventually

$$
a_{x,k}(R,N)\le c_x\,t_j(R,N)^{2k}.
$$

Equation (27) and trace Hölder in the paper are the proposed source of this bound. The formal theorem also requires $\|K_j\|\le\|V_j\|$ for the selected phase. It proves that for any $\epsilon>0$, eventually $t_j(R,N)>\|V_j\|-\epsilon$. Only finitely many of those eventual statements need to hold together at any fixed prefix length.

[The resulting sufficient test](../../ym/lean/ym_mass_gap/axis.lean) uses one common cutoff pair for all lengths in each sum. In this order, for arbitrarily large $n$, for arbitrarily large selected periods $R$, for arbitrarily fine meshes $N$ at that period, require

$$
\sum_{j=0}^{n-1} t_j(R,N)\le n\,10^{-25}.
$$

The quantifiers are expanded in the [last two statement checks](../../ym/lean/ym_mass_gap/axis/statement_audit.lean). The mesh threshold may depend on the period, and the period threshold on the prefix. One favorable diagonal sequence of pairs need not suffice. The row costs need no individual limits. The missing dynamical step is to bound this sum on the actual Wilson trajectory.

Conversely, gaplessness under these hypotheses forces every sufficiently long prefix mean above $10^{-25}$ for all sufficiently large selected periods and then all sufficiently fine meshes. No Yang–Mills group is instantiated in the proof. The [Clay statement, §4](https://www.claymath.org/wp-content/uploads/2022/06/yangmills.pdf#page=6) additionally requires a nontrivial four-dimensional theory for every compact simple gauge group with the specified axiomatic properties.

## Reproduction

From the math directory run `./verify.sh ym-axis`. This builds the separate `YMMassGap.Axis` module, checks [eleven statements](../../ym/lean/ym_mass_gap/axis/statement_audit.lean), checks the [axiom lists](../../ym/lean/ym_mass_gap/axis/audit.lean) and replays the proof export. The checks concern the stated implications. They leave the field construction and dynamical bounds open.
