# Strong edge colouring of graphs with maximum degree four

The Erdős–Nešetřil conjecture states that the strong chromatic index of a graph with maximum degree $\Delta$ is at most $\frac54\Delta^2$ for even $\Delta$. For $\Delta=4$ this is $\chi'_s(G)\le20$, while the best known bound is $21$. This folder records a computer search for a 4-regular counterexample. There is no Lean formalization.

**Proved.** By exact computation, the blow-up $C_5[2]$ (each vertex of the 5-cycle replaced by two independent vertices, consecutive pairs fully joined) is 4-regular with $20$ edges, any two of which are at distance at most one; so its strong matching number is $\nu_s=1$, it has no strong $19$-colouring, and $\chi'_s(C_5[2])=20$. The conjectured bound is attained.

**Open.** The conjecture for $\Delta=4$. The search found no 4-regular graph that needs $21$ colours.

## Search

Two edges conflict if they share a vertex or are joined by an edge. A strong colouring colours the conflict graph of the edges, and $\chi'_s\ge m/\nu_s$, where $\nu_s$ is the size of the largest induced matching.

[circulants.c](experiments/circulants.c) builds the conflict graph as bitmasks, computes $\nu_s$ exactly by branch and bound, gives an upper bound on $\chi'_s$ by DSATUR, and decides $k$-colourability by backtracking with a limit of $2\cdot10^5$ nodes. It examines:

1. the control $C_5[2]$;
2. all 4-regular circulants $C_n(s_1,s_2)$ with $10\le n\le31$;
3. for $11\le n\le22$, $200$ annealing runs of $800$ edge switches each, started from circulants and steered towards small $\nu_s$ and large DSATUR bounds.

A graph whose DSATUR bound reaches $21$ is tested for a strong $20$-colouring. A run gives:

| Family | Result |
|---|---|
| Circulants, $10\le n\le31$ | $C_{10}(1,4)\cong C_5[2]$ attains $m/\nu_s=20$ and no circulant exceeds it; every circulant tested has a strong $20$-colouring |
| Annealing, $11\le n\le16$ | Smallest $\nu_s$ found $2$; largest DSATUR bound $20$, at $n=16$ |
| Annealing, $17\le n\le22$ | Smallest $\nu_s$ found $3$ for $n\le20$ and $4$ for $n=21,22$; largest DSATUR bound $19$ |

In the annealing runs no DSATUR bound reached $21$.
