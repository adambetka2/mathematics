# What finite boxes decide

[Lattice theorems](../../ym/lean/ym_mass_gap/torus.lean) · [Unfolded statements](../../ym/lean/ym_mass_gap/torus/statement_audit.lean) · [Continuum endpoints](../../ym/lean/ym_mass_gap/final/boxes.lean) · [Thermal route](thermal.md) · [Target](final.md)

**The lattice theorems below hold for every compact gauge group, at every coupling and in every large volume.** They turn the infrared question into one of several bounds. None of these bounds is proved for a weakly coupled non-abelian theory, and no continuum theory is constructed.

Write $F(n)=\log Z$ for the symmetric four-torus with $2n$ links per side. The action consists of a plaquette term and, optionally, a term on single links, which describes a Higgs field with values in the group. Call a theory **rigid** if for some $t\ge3$

$$
2\log Z\big((6t)^3\times2t\big)-\log Z\big((6t)^3\times4t\big)\le10^{-3}.
$$

## What is proved

1. **One box suffices.** Reversal, gluing, exchange of axes and the trace expansion are now [theorems for the Haar integrals](../../ym/lean/ym_mass_gap/torus/grid.lean). A rigid theory has a transfer gap on [every larger even cube](../../ym/lean/ym_mass_gap/torus/box.lean), at least $\log(125/98)$ per $2t$ links.
2. **Rigid or flexible.** A theory is rigid [if and only if](../../ym/lean/ym_mass_gap/torus/bulk.lean) $F(n)-fn^4\to0$ for some constant $f$. The difference is then at most $14\,e^{-cn/t}$ with $c=\log(125/98)/6$. A slow decay to zero never occurs. Any gap that is uniform in the volume also implies rigidity, provided the number above stays bounded along a sequence of boxes.
3. **Rigidity belongs to the phase.** Follow a straight path of actions. If the partition functions of large tori have [no zeros near the path](../../ym/lean/ym_mass_gap/torus/zeros.lean), all theories on it are rigid or none is. It is enough that the vacuum energy $f$ of the rigid start [continues analytically](../../ym/lean/ym_mass_gap/torus/continuation.lean) and that $|Z_n|\le Cn^d\,|e^{fn^4}|$ at complex parameters. This asks only for upper bounds.
4. **A strip gives one physical size for all meshes.** Let $x=\log(1/a)$ be the logarithmic mesh along any running coupling. A torus has the physical size $R=n\,e^{-x}$, and complex $x$ with $|\operatorname{Im}x|<\pi/2$ give sizes with $\operatorname{Re}R>0$. Suppose the bound of item 3 holds there with a power of $|R|$ in place of $n^d$, wherever $\operatorname{Re}R$ is at least a multiple of $\log|R|$. Then [one physical size passes at every mesh](../../ym/lean/ym_mass_gap/torus/strip.lean), so the gap stays positive in physical units. If the coupling $b$ itself is the parameter and the strip is $|\operatorname{Im}b|<w$, the gap in lattice units is at least a constant times $e^{-\pi b/2w}$. For $SU(2)$ with $b=4/g^2$ the one-loop rate $3\pi^2b/11$ corresponds to $w=11/(6\pi)\approx0.58$.
5. **Critical element.** If some coupling is not rigid, there are couplings $b_0<b_1<\dots$ below it which carry [exactly the same pressure](../../ym/lean/ym_mass_gap/torus/ladder.lean) $81F(t)-F(3t)=3/2000$ at $t=3^{k+1}$. Their steps are summable. An upper bound on the response of the pressure to $b$ excludes this. Any constant is allowed, and so is growth like $\log t$.
6. **A second starting point.** At every gauge coupling a strong enough [link term](../../ym/lean/ym_mass_gap/torus/higgs.lean) makes the theory rigid. The pure gauge theory lies on the same straight path.

7. **Calibrated couplings for every gauge group.** [Every fixed box fails at weak coupling](../../ym/lean/ym_mass_gap/torus/weak.lean), because its thermal excess grows like the logarithm of the coupling. So each block length $3^{k+1}$ has a first coupling $b_k$ with pressure exactly $3/2000$. The $b_k$ increase, and $b_k\to\infty$ if and only if every coupling is rigid. This holds for [every compact simple group of the target](../../ym/lean/ym_mass_gap/torus/gauge.lean) with the adjoint Wilson action, or any class function comparable to the squared distance from one.
8. **One zero-free disc for all volumes.** For every compact group the partition functions of all symmetric tori have [no zeros at couplings $|z|\le2^{-77}/M$](../../ym/lean/ym_mass_gap/torus/factors.lean), where $M$ bounds the energy of a square or a link. The constant is crude.

With `from_calibration` the meshes tend to zero at one physical size of the passed box, with no infrared input. What is missing then is $b_k\to\infty$ and the matching with a continuum theory. For the adjoint action $b_k\to\infty$ may well fail, since it does not see the centre of the group. A faithful action is the natural choice there.

## What would finish the infrared part

Each row would suffice for a given continuum theory, together with the matching of two correlation differences required by [`from_boxes`](../../ym/lean/ym_mass_gap/final/boxes.lean). [`from_cubes`](../../ym/lean/ym_mass_gap/final/boxes.lean) states that matching with normalized correlations on symmetric tori only.

| Input | Endpoint | Remark |
|---|---|---|
| One value below $10^{-3}$ at one mesh, and summable comparisons of it between meshes | `from_one_box` | Finite, but far beyond evaluation. A gas of the lightest glueball would pass near $0.45\,T_c$. This is an estimate. |
| The bound of item 4 along the running coupling, with a rigid start | `from_strip` | One bound on partition functions, uniform in the cutoff. `from_scaling` is a version with a general region. |
| Blocked theories joined to a rigid one by paths with common constants | `from_paths` | No phase transition, uniformly in the cutoff |
| Bounded response $486L^4(\langle p\rangle_L-\langle p\rangle_{3L})\le C\log L$ where the pressure is at most $3/2000$ | [`su2_no_soft`](../../ym/lean/ym_mass_gap/torus/ladder.lean) | Lattice gap at each coupling, no physical rate |

## A test where everything can be computed

The $O(N)$ model on the square lattice is asymptotically free. At $N=\infty$ its vacuum energy continues to a strip whose half width tends to $1/4$, and $\pi/(2\cdot\frac14)=2\pi$ is the exact exponent of its mass. On a torus of side 54 the finite-size part of $\log Z$ is of order $e^{-\operatorname{Re}R}$ with $R=m(b)L$ throughout the strip. So the bound in item 4 is consistent with an exact solution, and the rate it gives cannot be improved. Run [large_n.py](../../ym/experiments/strip/large_n.py).

## Where the inputs fail

- **$U(1)$.** Its Coulomb phase is not rigid, so zeros must approach the real axis ([Fröhlich and Spencer](https://repo-archives.ihes.fr/FONDS_IHES/I_Prepublications/FROHLICH/1981-2002/P_81_40/P_81_40.pdf)). A proof has to use the non-abelian group.
- **$SU(2)$ Wilson action.** The lowest zeros on $4^4$ and $6^4$ lattices stay [more than 0.15](https://arxiv.org/abs/1005.1993) from the real axis. This supports item 3 on very small lattices. It also places zeros inside the strip $w\approx0.58$, so item 4 can only start at larger $b$, where the theory would first have to be shown rigid.
- **$SU(N)$ with $N\ge5$.** The Wilson action has a [first-order bulk transition](https://arxiv.org/abs/2306.14319). The path must use another action.
- **Higgs path.** With one fixed-length field and $SU(2)$, simulations find a [first-order line with an endpoint](https://arxiv.org/abs/0911.1721). At weak coupling the straight path in item 6 is expected to cross it.

The step from absent zeros to decay through subharmonic functions goes back to Penrose and Lebowitz (Commun. Math. Phys. 39, 165, 1974). A [status report of 30 November 2026](https://ncatlab.org/nlab/files/YM-Mass-Gap-Status_2026-11-30.pdf) lists the mass gap as not claimed by the recent continuum constructions.

## Replay

From the math directory run `./verify.sh ym-torus` and `./verify.sh ym-final`.
