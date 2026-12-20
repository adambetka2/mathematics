# Can a gauge field exhaust its capacity to soften?

**A literature check on the finite-volume self-energy derivative**
16 December 2026 · [Research question](../ym/rigidity.md) · [Our derivation, equations 14–18](softening.md#5-a-target-for-the-continuum-theory-in-physical-units) · [Consequences for the calculation](response-comparison.md)

## Finding

**Evidence rule.** The references document where related expressions appear. No paper is a premise of the [Lean calculation](response-comparison.md). The November preprint is excluded from the proof.

I found counterparts of the operator, its differentiation rule, the normalization of a level derivative and the finite-volume trace identity. A relevant lattice example is a glueball mixing with a pair of flux tubes that wind around the box.

The part I could not locate in the literature searched is a derivation, **for four-dimensional continuum pure Yang–Mills**, of a finite upper bound on the cumulative downward variation of the lowest excitation's logarithmic energy as the physical box grows. Our strong-coupling calculation concerns fixed spatial spacing. Searches for a matching statement or power of the coupling do not establish priority.

The [checked two-level example](response-comparison.md#2-why-measuring-the-self-energy-alone-can-mislead) shows how the choice of subspaces can give a large change in self-energy while every physical level stays fixed. The invariant target is the slope of the lowest physical energy. To estimate it, keep the direct term, the virtual transitions, the spectral normalization and the change in momentum together.

### Notation and three distinct derivatives

For a fixed identification of spaces and a fixed split of the vacuum complement, write
$$
H(L,p)-E_0(L)=\begin{pmatrix}D&V^\dagger\\ V&K\end{pmatrix},
\quad G=(K-zI)^{-1},\quad
\Sigma=V^\dagger G V,\quad F=D-zI-\Sigma .
$$
Here $L$ is box size, $p$ physical momentum and $z$ an energy parameter. For the minimization interpretation assume $K>zI$ with a bounded inverse of $K-zI$. Many papers put $(zI-K)^{-1}$ in their self-energy, reversing the sign of $\Sigma$. Check which convention multiplies the subtracted term.

| Operation | Meaning | Where it enters |
|---|---|---|
| $\partial_z\Sigma$ | Squared norm of the eliminated component in a quadratic test | $-\partial_zF=I+V^\dagger G^2V$ |
| $\partial_L\Sigma$ at fixed $z,p$ | Response of virtual rearrangement in that split | $V'^\dagger GV+V^\dagger GV'-V^\dagger GK'GV$ |
| $d/d\log L$ of a physical energy | Response of a level in a family of boxes at fixed renormalized theory | Includes $p=2\pi n/L$ and motion of the root $z=m(L)$ |

A coupling derivative, an RG cutoff derivative, the pressure of the thermal ensemble and a spatial size derivative are different operations. One needs a matching or Ward identity before exchanging them.

## 1. Direct matches in Yang–Mills

### Excluded from the proof

[Aleksandar Mihajlovic, *SU(2) Yang–Mills*, section 26.4](https://arxiv.org/pdf/2611.11534#page=172) is a November 2026 preprint. Theorem 26.7 and Corollary 26.8 discuss a compression on the vacuum complement. The notation in equation (26.14) matches our equation (14) with $A,B,C,m$ corresponding to $D,V,K,z$. That is a bibliographic observation. Searches of the manuscript and public code for the author, arXiv identifier and theorem did not locate a Lean verification of the full statement. This leaves its correctness undecided. No conclusion in the calculation depends on this work, including any claim about domains, the vacuum, or the discarded spectrum.

### The closest physical implementation

[Harvey Meyer, *The spectrum of SU(N) gauge theories in finite volume*, section 2, eqs. (4)–(17)](https://arxiv.org/pdf/hep-lat/0412021#page=6) models a glueball and two oppositely winding flux tubes, called torelons. A single winding tube can have nontrivial electric flux. The pair can have the same conserved quantum numbers as a glueball and mix with it. He studies $SU(3),SU(4),SU(6)$. Here $N$ counts colors, unlike the lattice side in our notes.

With the glueball first, the model has diagonal entries $d(L),k(L)$ and mixing $h(L)$. Eliminating the second state gives
$$
F(L,z)=d(L)-z-\frac{|h(L)|^2}{k(L)-z}.
$$
This is the scalar version of our operator. The two measured energies determine the trace and the splitting of the matrix. They leave three unknown functions. In the exact two-state model, [our Lean calculation](response-comparison.md#2-why-measuring-the-self-energy-alone-can-mislead) gives $|h|\le(m_1-m_0)/2$, with equality precisely when the diagonal energies coincide. Zero mixing yields the same two energies for a different choice of diagonals. [Meyer discusses the failure of a simple extraction in one channel](https://arxiv.org/pdf/hep-lat/0412021#page=10). This models one channel of mixing. Other channels remain open.

**An illustration using reported data.** For the $SU(3)$ scalar cubic channel at $L/a=10$, [Table 4](https://arxiv.org/pdf/hep-lat/0412021#page=17) reports $a(m_1-m_0)=0.22(2)$. Under the two-state model the estimated upper limit on $a|h|$ is $0.110(10)$. The uncertainty describes the reported splitting and supplies no confidence guarantee for $h$. The splitting alone determines neither the derivative of $h$ nor the gap above the vacuum. In particular $m_1-m_0$ here separates two excited states, whereas our $m$ is measured from the vacuum.

[Misumi, *Glueball bound state and mass gap at weak coupling in SU(2) lattice gauge theory on* $\mathbb R^2\times T^2$, eq. (121)](https://arxiv.org/pdf/2612.00849#page=41) gives a second direct example. This **December 2026 preprint** uses a Schur complement of an inverse propagator to isolate eight low modes. The [stated result](https://arxiv.org/abs/2612.00849) distinguishes the free gap imposed by magnetic twist from dynamical binding of two torelons. The compact lattice size is fixed. Neither ordinary periodic boundary conditions nor the removal of both compact directions follows from that result. Its constructive claims have no role in the Lean argument.

### Where the trace enters

[Meyer, *Finite Volume Effects in Thermal Field Theory*, eq. (2.6)](https://arxiv.org/pdf/0905.1663#page=4) states the identity used as a physical hypothesis in our notes. Take differences between normalized states and scale all three side lengths together. For a differentiable branch the integrated trace difference is
$$
\mathcal A=m+\partial_{\log L}m .
$$
Vacuum subtraction removes the identity ambiguity. A level can obey this diagonal identity even when a vacuum-to-level scalar matrix element vanishes. [Meyer, eq. (2.1) on gluonic matrix elements](https://arxiv.org/pdf/0808.3151#page=3) gives the pure-gauge trace convention $\Theta=\beta(g)[F^2]_R/(2g)$ for canonical $F$.

[Meyer, *Sum Rules and Cutoff Effects in Wilson Lattice QCD*, section 2.2](https://arxiv.org/pdf/hep-lat/0609007#page=5) deals explicitly with states depending on a length that is discrete at a cutoff. [Del Debbio and Zwicky](https://arxiv.org/abs/1306.4274) relate gauge-coupling derivatives of hadron masses to gluonic matrix elements through Feynman–Hellmann and the trace anomaly. These are complementary identities. The beta function alone supplies no sign or lower bound for the vacuum-subtracted matrix element of the lightest state.

### The geometry hypothesis has ancestors too

[Moncrief, Marini and Maitra](https://arxiv.org/abs/1809.06318) develop Singer's proposal relating curvature of the non-Abelian orbit space to mass. [Mondal](https://arxiv.org/abs/2301.06996) uses regularized Bakry–Émery curvature, and [his companion paper](https://arxiv.org/abs/2308.09304) describes the geometry weighted by the vacuum. These are close conceptual precedents for the idea that the field's own quantum distribution can restrict deformations. Their curvature bounds require hypotheses on quantization, regularization and positivity. The curvature tensor and $V^\dagger G V$ are different operators.

The [official problem statement by Jaffe and Witten](https://www.claymath.org/wp-content/uploads/2022/06/yangmills.pdf#page=6) requires constructing a nontrivial continuum theory and a positive gap on $\mathbb R^4$ for each compact simple group. The [Clay status page](https://www.claymath.org/millennium/yang-mills-the-maths-gap/) still lists the problem as open.

## 2. What can we actually use in Lean?

There is already a [mathlib theorem for a positive definite lower-right block](https://leanprover-community.github.io/mathlib4_docs/Mathlib/LinearAlgebra/Matrix/PosDef.html#Matrix.PosDef.fromBlocks₂₂). In our notation its complex specialization tests positivity of the whole shifted matrix by testing $D-zI-V^\dagger(K-zI)^{-1}V$. I instantiated it in `complex_matrix` and replayed the proof. In [`reduction`](../../quantum/lean/gromov/quantum/response_comparison.lean) the inverse for a bounded operator on a complete real Hilbert space is constructed from a strict floor. The form-space version starts with a complete shifted norm and a continuous cross functional. None of these steps certifies that a proposed Yang–Mills Hamiltonian has those properties.

The [independent derivation](response-comparison.md) also checks the size and spectral derivatives, what changes between two boxes without differentiating, a counterexample to identifying the change in $\Sigma$ with physical softening, and a bound on the cumulative loss. The [axiom audit](../../quantum/lean/gromov/quantum/response_comparison/audit.lean) lists the exact roots checked. The physical identifications in the papers remain separate assumptions.

## 3. Where the operator and its derivatives have appeared

**Projection in quantum mechanics.** [Löwdin (1951)](https://doi.org/10.1063/1.1748067) partitions a quantum problem into a selected subspace and its complement. [Feshbach (1958)](https://doi.org/10.1016/0003-4916%2858%2990007-1) describes nuclear reactions using an effective interaction in the observed channel. [Dusson, Sigal and Stamm, equations (1.15)–(1.16) and Proposition 1.4](https://arxiv.org/pdf/2105.02058#page=5) give a modern self-adjoint formulation. One looks for an eigenvalue of the reduced Hamiltonian at energy $z$ that equals $z$ itself. This distinction matters whenever the correction depends on energy.

**The closest formula for differentiation.** [Bach, Chen, Fröhlich and Sigal, Theorem 4.4, equation (4.12)](https://arxiv.org/pdf/math-ph/0507043#page=21) write the differential of a smooth Feshbach map as a full variation evaluated between two reconstruction maps when the cutoffs and reference operator are fixed. Their general expression also has terms from the auxiliary choices. Their application concerns the renormalized electron mass in nonrelativistic QED. The derivative of interest there concerns momentum dependence. Here it concerns the box size.

For orientation, in the sharp, self-adjoint split above, put $Xv=(v,-GVv)$. The real quadratic expression behind the fixed-vector formula in [section 4 of our proof notes](response-comparison.md#4-infinitesimal-and-finite-changes) is
$$
\langle v,F'v\rangle
=\langle v,D'v\rangle-2\operatorname{Re}\langle V'v,GVv\rangle
+\langle GVv,K'GVv\rangle
$$
at fixed $z$. Its spectral normalization is $\|v\|^2+\|GVv\|^2$. The two derivative terms answer different questions. One measures the change in energy, the other measures how much of the state was omitted. The smooth-cutoff theorem and operator domain arguments are outside the Lean result.

**Nuclear normalization and basis dependence.** [Jennings, discussion of Wegmann's theorem](https://arxiv.org/pdf/1102.3721#page=6) relates the derivative in energy of a reduced interaction to spectroscopic strength. [The same article](https://arxiv.org/abs/1102.3721) examines how that strength changes under unitary transformations. Our [two-dimensional test](response-comparison.md#2-why-measuring-the-self-energy-alone-can-mislead) isolates the issue exactly. The self-energy at the lower root can change by a full unit while both roots stay fixed.

**Convex optimization and matrix analysis.** The function $(b,A)\mapsto b^\dagger A^{-1}b$ for positive $A$ is called the matrix fractional function. See [Boyd and Vandenberghe, example 3.4](https://www.stanford.edu/~boyd/cvxbook/bv_cvxbook.pdf) and [Beard et al. on the principal pivot transform](https://arxiv.org/abs/2302.04293). In our finite-change equality the first-order expression at the new point exceeds the actual increase by the old quadratic energy of the change in the optimizer. This supplies a precise sign even for a finite step. The relevant Lean statement is `finite_change`.

## 4. Size dependence, the anomaly and the lowest level

| Search direction | Closest object found | Scope of comparison |
|---|---|---|
| Resonance physics in a finite box | [Hall et al., equations (15)–(16)](https://arxiv.org/pdf/1303.4157#page=3) give a discrete bare level mixing with $N\pi$ levels. The eigenvalue appears again inside the sum over denominators. | A scalar version with the box entering through allowed momenta and couplings. It is a model of the $\Delta$ resonance. |
| Finite-volume compositeness | [Tsuchida and Hyodo, equations (28)–(29) and appendix B](https://arxiv.org/pdf/1703.02675#page=3) relate an energy derivative of a loop to the composition of a state. | The loop has an $L$ argument too. The normalization derivative keeps it fixed. |
| Finite-volume Feynman–Hellmann relations | [Consistency checks for two-body finite-volume matrix elements II](https://arxiv.org/pdf/2002.00023#page=7) use a derivative with respect to a mass parameter. | Response to an inserted operator requires specifying what is varied. It cannot be substituted directly for a spatial dilation. |
| Stable-particle finite-size effects | [Lüscher (1986)](https://doi.org/10.1007/BF01211589) analyzes the size shift of a stable massive particle. | Using a massive large-$L$ asymptotic to establish the first positive scale would need independent justification. |
| Strong-coupling series | [Irving, Preece and Hamer](https://www.sciencedirect.com/science/article/abs/pii/0550321386905675) study Hamiltonian lattice gauge theory using linked clusters. | A close method for identifying processes that can sense a boundary. A series for the infinite-volume gap alone does not bound successive losses. |
| Perturbative spin systems | [Datta and Kennedy, Theorem 2 and equations (45)–(48)](https://arxiv.org/pdf/cond-mat/0104199#page=13) study the dispersion of a low excitation. [Yarotsky](https://arxiv.org/abs/math-ph/0411042) treats weak perturbations of gapped lattice Hamiltonians. | The spatial decay of excitation amplitudes is relevant to the momentum-grid term in our estimate. The unperturbed scale is available at the start. |
| Finite-size gap criteria | [Lemm and Lucia](https://arxiv.org/abs/2409.09685) study the relation between small boxes and global gaps for frustration-free systems. | A distinct way of using the spectrum at one length. Applying such a criterion would require establishing the corresponding local assumptions. |

Our proposed quantity is the **positive part before integration**,
$$
\int_{L_0}^{\infty}\left[1-\mathcal A(L)/m(L)\right]_+\,d\log L .
$$
A net energy difference discards drops that were later recovered. The [original note, section 1](softening.md#1-the-target-is-a-variation) explains why bounding this quantity is a stronger proposal than a positive lower bound alone. The Lean result `box_budget` concerns the positive log drops on a specified sequence of boxes. Moving from such sequences to the integral above requires additional analysis.

## 5. The same calculation outside particle physics

I used three tests in comparing fields. What variable is allowed to readjust? Does eliminating it produce the inverse of a positive operator? What changes when the external parameter moves? Similar vocabulary alone gives little evidence of a match.

### The closest mechanical models

**A spring network has the energy-dependent operator itself.** In [Guevara Vasquez, Milton and Onofrei, Lemma 3, equation (6)](https://arxiv.org/pdf/0911.1501#page=6), boundary terminals $B$ are observed and interior masses $J$ are eliminated. After handling massless nodes the boundary response is of the form
$$
W(\omega)=K_{BB}-\omega^2 M_{BB}
-K_{BJ}(K_{JJ}-\omega^2 M_{JJ})^{-1}K_{JB}.
$$
With unit masses this has exactly the structure of $F$ with $z=\omega^2$. Internal resonances mark the failure of inversion. The positive minimization interpretation also requires the interior shifted stiffness to stay positive. For our problem this is a reason to track modes that approach the retained levels.

**A disordered solid has the static flexibility correction.** Under strain, particles can move beyond the displacement imposed by the macroscopic strain. [Karmakar, Lerner and Procaccia, equations (14)–(15) and (23)](https://arxiv.org/pdf/1004.2198#page=3) describe this extra motion via the inverse Hessian after excluding translations. The relaxed elastic coefficient contains a direct term minus a quadratic correction in the force response. The paper goes on to higher derivatives. [Hentschel et al.](https://arxiv.org/abs/1101.0101) study how nonlinear elastic response depends on size. Low Hessian modes and their overlap with forcing are separate issues, exactly the distinction between $K$ and $V$.

**Crystals and proteins use the same elimination.** [Wu, Vanderbilt and Hamann](https://arxiv.org/abs/cond-mat/0501548) distinguish clamped-ion and relaxed-ion responses in crystals. [Vibrational subsystem analysis for membrane proteins](https://pmc.ncbi.nlm.nih.gov/articles/PMC8131107/) eliminates the surrounding membrane to obtain an effective protein Hessian and discusses doing so in successive domains. [Woodcock et al.](https://www.acsu.buffalo.edu/~wjzheng/Woodcock2008.pdf) also examine environmental inertia. These are useful places to look for what has to be kept when one eliminates successive spatial regions. A zero mode can invalidate a naive inversion.

**Rigidity in jammed matter requires a separate comparison.** [Sussman, Goodrich and Liu](https://arxiv.org/abs/1601.03416) study states of self stress in disordered networks. This is close to the original geometric question of which imposed strains survive internal relaxation. A constraint count by itself gives no value for the lowest quantum energy.

### Boundaries, moving domains and inverse problems

| Field | Relevant computation | Limit of the analogy |
|---|---|---|
| Electrical networks | [Dörfler and Bullo, Theorem 3.15](https://arxiv.org/pdf/1102.2950#page=24) analyze how changing an interior edge affects the network seen from its terminals after Kron reduction. | A controlled local change in the interior is a useful finite comparison. A change of lattice volume generally also changes the space. |
| Electrical impedance tomography | [Harrach and Ullrich](https://arxiv.org/pdf/1812.05300#page=4) express the boundary derivative through the conductivity perturbation paired with the two interior solution gradients. | It resembles a variation evaluated between reconstructed states. Its sign comes from conductivity order and boundary conditions. |
| Surface waves | [Alazard and Baldi, equation (3.2)](https://talazard.perso.math.cnrs.fr/AB.pdf#page=11) use the shape derivative of a Dirichlet-to-Neumann operator as a fluid boundary moves. | Geometry changes the equation and the identification of traces. Holding coordinate components fixed is not automatically a comparison of the same physical data. |
| Seismic inversion | [van Leeuwen and Herrmann](https://slim.gatech.edu/Publications/Public/TechReport/2013/vanLeeuwen2013Penalty2/vanLeeuwen2013Penalty2.pdf#page=4) eliminate the wave field in an optimization problem and relate the reduced Hessian to block elimination. | A stationary auxiliary variable drops out of a first derivative. Its response reappears in the curvature. |
| Statistical inference | [Fewster and Jupp](https://www.stat.auckland.ac.nz/~fewster/Fewster_Jupp_Infgain.pdf#page=3) use the Schur complement of a nuisance information block. | A static quadratic metric on parameter space has no Hamiltonian spectral parameter. |

### Other dynamical systems

* **Electronic structure.** [Holzer, equations (29)–(30)](https://arxiv.org/pdf/2611.12617#page=3) discusses quasiparticle energy derivatives under nuclear displacement and the normalization from the energy dependence of the self-energy. The analogy involves two derivatives of the same expression. This is a recent preprint and supplies no assumed result.
* **Quantum transport.** [Watanabe and Oshikawa](https://arxiv.org/abs/2003.10390) discuss generalized Kohn formulas relating response to energy derivatives under a twist. A twist probes a particular transport channel. The original size derivative scales every side of the physical box.
* **Stellar oscillations, optics and plasma waves.** [Ong and Basu](https://arxiv.org/abs/2006.13313) model coupling of mixed stellar modes. [Sankey et al.](https://arxiv.org/abs/1002.4158) tune avoided crossings in an optical cavity. [Dodin et al.](https://arxiv.org/pdf/1901.00268#page=11) separate active and passive modes in wave propagation. These systems show why following the identity of a particular mode through a crossing can give a different diagnostic from following the lowest level.
* **Spin relaxation.** [Rousochatzakis](https://arxiv.org/pdf/0709.0914#page=4) uses a projected resolvent for the dynamics of nanomagnets. Such a frequency-dependent memory term can have a dissipative part. A positive energy minimization requires additional self-adjointness and positivity.
* **Neural circuits.** [Brinkman, Rieke, Shea-Brown and Buice, equation (2)](https://arxiv.org/pdf/1702.00865#page=5) write observed interactions as direct interactions plus paths through the hidden neural response. This parallels the two couplings on either side of $G$. No definite energy sign follows for a directed dynamical network.
* **Chemical kinetics.** [Hoessly and Wiuf](https://arxiv.org/abs/2110.13235) study removal of fast non-interacting species in stochastic reaction networks. They use a time-scale limit. Our fixed-energy elimination retains the full dependence on $z$.
* **Economics.** [Milgrom and Roberts on the Le Chatelier principle](https://web.stanford.edu/~milgrom/publishedarticles/The%20LeChatelier%20Principle.pdf) analyze when releasing constraints changes a comparative response in a definite direction. The parallel here is a question about signs and hypotheses, with no transfer of a gap estimate.

## 6. What to try to falsify next

1. **Keep the pair of winding flux tubes explicit near the crossing.** In the two-channel model the energy separation alone leaves the mixing angle undetermined. Test a fixed set of operators across sizes and record how the overlaps and the two energies change together. Use the same physical normalization in every box. This is an empirical diagnostic.
2. **Measure the direct change and the auxiliary change on the same state.** The [two-box theorem](response-comparison.md#1-test-the-actual-energy-in-two-boxes) singles out $\Delta d$, $\Delta b$ and $\Delta k$ on a common comparison. A rise in auxiliary energy gives a quadratic bound in $\|\Delta b\|$. If that rise vanishes or changes sign, the formula for $R$ still applies. A divergence of the bound could reflect an inefficient comparison.
3. **Look for a missing cheaper sector.** Test almost decoupled low states, new momenta and changes of flux sector. A missed state can invalidate the comparison even if the estimates on $R$ hold for every retained mode. The local vacuum sector and the entire periodic finite-box spectrum need a justified relation.
4. **Demand the same margin in physical units.** Even perfect control of changes at one cutoff leaves open whether the starting energy and the margin survive refinement. The needed input is a bound from the Yang–Mills interaction uniform enough to carry the discrete result through that limit.

### Search scope and confidence

I checked arXiv abstracts and full texts, publisher and author copies, public code searches including GitHub and `openai/math`, and the local Lean library. Search terms included Schur complement, Feshbach map, Löwdin partitioning, spectral projection, energy-dependent self-energy, finite-volume Hamiltonian, glueball–torelon mixing, dilation sum rules, finite-size gap criteria, cumulative log variation, nonaffine elasticity, dynamic condensation, Kron reduction, shape derivatives and profile information. For Lean I also searched the author and identifier of the November preprint, inspected the analogous matrix statement locally and replayed the theorems actually used.

This is a targeted interdisciplinary search. I could not certify exhaustiveness or priority. A formula match records the content of a source. The only mathematical results adopted here are the ones with a [Lean statement and audited proof](response-comparison.md#5-reproduction).
