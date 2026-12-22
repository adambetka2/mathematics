# The Eisenbud–Green–Harris conjecture in small cases

The [Eisenbud–Green–Harris conjecture](https://www.proofatlas.ai/open-problems/#problem-eisenbud-green-harris-conjecture) compares an ideal containing a regular sequence with the lex-plus-powers ideal of the same degrees.

Statement. Let $S=K[x_1,\dots,x_n]$ and let $f_1,\dots,f_n$ be a homogeneous regular sequence of degrees $a_1\le\dots\le a_n$. For every homogeneous ideal $I\supseteq(f_1,\dots,f_n)$ there is a lex-plus-powers ideal $L\supseteq(x_1^{a_1},\dots,x_n^{a_n})$ with the same Hilbert function as $I$. Equivalently, in $R=S/(f_1,\dots,f_n)$, for every degree $d$ and every subspace $V\subseteq R_d$ of dimension $r$,
```math
\dim R_1V\ \ge\ \dim R'_1\,\Lambda_r ,
```
where $R'=S/(x_1^{a_1},\dots,x_n^{a_n})$ and $\Lambda_r$ is the span of the first $r$ monomials of $R'_d$ in lex order.

**Proved.** Nothing new is proved here. The monomial case $f_i=x_i^{a_i}$ is the Clements–Lindström theorem; it and the case $n=4$, degrees $(2,2,2,2)$, treated by Chen, serve as controls for the programs below.

**Open.** The conjecture in general, in particular over $\mathbb F_2$ and $\mathbb F_3$ for $n=4,5,6$, the cases searched here.

## Experiments

The forward searches build $R$ for random regular sequences, check regularity by comparing the Hilbert function of $R$ with $\prod_i(1+t+\dots+t^{a_i-1})$, and look for subspaces $V$ that violate the inequality: colon ideals, kernels of linear forms, and simulated annealing over subspaces. A subspace with equality is counted as a tight case. The backward searches go the other way: they generate ideals whose Hilbert function is below the lex-plus-powers bound and test whether they contain a regular sequence of the target degrees.

| File | Content |
|---|---|
| [search.c](experiments/search.c) | Controls (the monomial case for $(2,2,3)$, rejection of a non-regular sequence, $n=4$ with four quadrics) and the forward search over $\mathbb F_2$ for $n=4,5,6$ |
| [forward_search.c](experiments/forward_search.c) | The forward search over $\mathbb F_3$ for $n=4,5$, and a backward search over monomial ideals |
| [gorenstein_f2.c](experiments/gorenstein_f2.c) | Backward search over Artinian Gorenstein ideals over $\mathbb F_2$ given by random inverse systems, $n=4,5$ |
| [gorenstein_n6.c](experiments/gorenstein_n6.c) | Backward search over Artinian Gorenstein ideals for six quadrics, and over ideals of $\mathbb F_2$-rational points |

Observations:

* Over $\mathbb F_2$, $2{,}250$ regular sequences for $n=4,5,6$ gave about $880{,}000$ tight cases and no violation.
* Over $\mathbb F_3$, $400$ regular sequences for $n=4,5$ gave about $10{,}000$ tight cases and no violation.
* $22{,}351$ monomial ideals and $9{,}922$ Artinian Gorenstein ideals over $\mathbb F_2$ have Hilbert functions below the lex-plus-powers bound; none of them contains a regular sequence of the target degrees, as the conjecture predicts.

These searches cover small random families and prove nothing in general.
