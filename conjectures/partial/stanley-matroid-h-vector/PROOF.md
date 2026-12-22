# Stanley's conjecture on matroid h-vectors in ranks 6 to 8

[Stanley's conjecture](https://www.proofatlas.ai/open-problems/#problem-stanley-s-conjecture-on-matroid-h-vectors) asserts that the $h$-vector of the independence complex of every matroid is a pure $O$-sequence.

Statement. Let $M$ be a matroid of rank $r$ with $h$-vector $(h_0,\dots,h_r)$. Then there is a finite set of monomials, closed under taking divisors, whose maximal elements all have degree $r$ and which contains exactly $h_i$ monomials of degree $i$ for each $i$.

**Proved.**

1. Removing a basis. Let $B$ be a basis of a matroid $M$ on a ground set $E\ne B$, and suppose that $`(B\setminus\{x\})\cup\{y\}`$ is a basis for all $x\in B$ and $y\notin B$. Then $`\mathcal B(M)\setminus\{B\}`$ is the set of bases of a matroid $M'$, and $h_r(M')=h_r(M)-1$ while $h_i(M')=h_i(M)$ for $i<r$.
2. Nothing else is proved here; the rest of the folder is computation.

**Open.** The conjecture in general, in particular in ranks $6$ to $8$, the ranks searched here.

## Proof

**Step 1. Exchange.** Let $`B_1,B_2\in\mathcal B(M)\setminus\{B\}`$ and $x\in B_1\setminus B_2$. Basis exchange in $M$ gives $y\in B_2\setminus B_1$ with $B_1-x+y\in\mathcal B(M)$. If this set is not $B$, it is the required exchange. Otherwise $B_1=B-y+x$ with $y\in B$, $x\notin B$. If every element of $B_2\setminus B_1$ lay in $B$, then $`B_2\subseteq B\cup\{x\}`$ and $x\notin B_2$, so $B_2=B$, which is excluded. Pick $y'\in B_2\setminus B_1$ with $y'\notin B$. Then $B_1-x+y'=B-y+y'$ is a basis by hypothesis and differs from $B$. So $`\mathcal B(M)\setminus\{B\}`$ satisfies the exchange axiom, and it is nonempty because $E\ne B$.

**Step 2. The h-vector.** Every proper subset of $B$ lies in some $B-x+y$ with $y\notin B$, which is still a basis, so the independence complex loses exactly the face $B$. The number of faces of size $r$ drops by one and all smaller face numbers stay the same. Since $h_i$ depends only on the face numbers of size at most $i$, and the face number of size $r$ enters $h_r$ with coefficient $1$, only $h_r$ changes, by $-1$. $\qquad\blacksquare$

The hypothesis of item 1 cannot be dropped: in $U_{1,2}\oplus U_{1,2}$ with bases $`\{a,c\},\{a,d\},\{b,c\},\{b,d\}`$, removing $`\{a,c\}`$ leaves no exchange for $d$ from $`\{a,d\}`$ into $`\{b,c\}`$. It is not necessary either: in $U_{1,2}\oplus U_{1,1}$ with bases $`\{a,e\},\{b,e\}`$, removing $`\{a,e\}`$ leaves a matroid although $`\{a,b\}`$ is not a basis.

Since removal lowers $h_r$ with the rest fixed, it moves $h$-vectors toward the boundary of purity, where $h_{r-1}$ and $h_{r-2}$ are large compared with $h_r$; the searches below use it this way.

## Experiments

| File | Content |
|---|---|
| [search.c](experiments/search.c) | Evolutionary search over linear and graphic matroids of ranks $6$ to $8$ that maximizes $h_{r-1}/h_r$ and $h_{r-2}/h_r$ |
| [witnesses.c](experiments/witnesses.c) | Controls for the purity witness search, and non-representable matroids of ranks $6$ and $7$ (Vámos, non-Pappus, and basis removals) |
| [unsolved_vectors.c](experiments/unsolved_vectors.c) | Simulated annealing for order ideals realizing the hardest vectors |
| [annealing_5.c](experiments/annealing_5.c) | Incremental annealing for order ideals in up to seven variables |
| [pure_o.py](experiments/pure_o.py) | An exact purity checker with an SMT solver, with pure and non-pure controls, and a scan for flawless log-concave $O$-sequences that are not pure |
| [verify_z3.py](experiments/verify_z3.py) | Re-checks a list of $h$-vectors with the SMT solver; the input list is not in the repository |
| [steiner_paving.sh](experiments/steiner_paving.sh) | The necessary condition $`h_{r-1}\le\min(h_1,r)\,h_r`$ for sparse paving matroids from Steiner systems |

Observations:

* $188{,}209$ matroids of ranks $6$ to $8$ were evaluated, including the Vámos matroid, non-Pappus, $2$-sums with $R_{10}$, duals, truncations and basis removals. All $4{,}096$ extremal linear or graphic $h$-vectors and all $72$ extremal vectors from the non-representable families were found to be pure, with explicit order ideals.
* For the Steiner systems listed in the script, $`h_{r-1}/(\min(h_1,r)\,h_r)`$ lies between $0.02$ and $0.26$, far from violating the necessary condition.

These searches cover small families and prove nothing in general.
