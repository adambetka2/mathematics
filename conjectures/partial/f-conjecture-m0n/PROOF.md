# The F-conjecture for $\overline M_{0,n}$

The [F-conjecture](https://www.proofatlas.ai/open-problems/#problem-f-conjecture) asks whether a divisor on $\overline M_{0,n}$ is nef as soon as it meets every F-curve nonnegatively.

For an $S_n$-symmetric divisor $D=\sum_{k\ge2}b_kB_k$, with $B_k$ the sum of the boundary divisors $\Delta_S$, $|S|=k$, and the conventions $b_1=0$, $b_k=b_{n-k}$, the intersection with the F-curve of a partition $n=a+b+c+d$ into positive parts is
```math
D\cdot F(a,b,c,d)=b_{a+b}+b_{a+c}+b_{a+d}-b_a-b_b-b_c-b_d .
```
$D$ is F-nef if all these numbers are nonnegative.

**Proved.** If $D=\sum b_kB_k$ is $S_n$-symmetric and F-nef, then
```math
\frac{b_k}{k(k-1)}\ \ge\ \frac{b_r}{r(r-1)}\qquad\text{for }2\le k\le r\le n-1 ,
```
and in particular $b_k\ge0$ for all $k$.

**Open.** The F-conjecture itself; nothing here proves it for a new $n$. Everything below the proof is numerical.

## Proof

**Step 1. One family of F-curves.** Let $3\le r\le n-1$ and $1\le j\le r-2$. The partition $(1,j,r-1-j,n-r)$ has positive parts, and with $b_1=0$, $b_{n-r+1}=b_{r-1}$, $b_{n-r}=b_r$ its F-inequality reads
```math
b_{j+1}-b_j+b_{r-j}-b_{r-1-j}+b_{r-1}-b_r\ \ge\ 0 .
```

**Step 2. Telescoping.** Summing over $j=1,\dots,r-2$, both differences telescope to $b_{r-1}-b_1=b_{r-1}$, so
```math
2b_{r-1}+(r-2)(b_{r-1}-b_r)\ge0,\qquad\text{that is}\qquad r\,b_{r-1}\ge(r-2)\,b_r .
```
Dividing by $r(r-1)(r-2)$ gives $b_{r-1}/((r-1)(r-2))\ge b_r/(r(r-1))$, and chaining these inequalities gives the claim. Taking $r=n-1$, where $b_{n-1}=b_1=0$, gives $b_k\ge0$. $\qquad\blacksquare$

## Computations

The scripts in [experiments](experiments/) use floating point linear programming (SciPy) and are not proofs.

- [f_cone.py](experiments/f_cone.py) minimizes $b_k$ and $b_k-\frac{k(k-1)}{r(r-1)}b_r$ (which the script calls the restriction coefficient of $D$ on $\Delta_r$) over symmetric F-nef divisors with $b_2=1$, for $`n\in\{6,8,10,12,15,20,25,30,44,45,74,75,76\}`$ and $2\le k<r\le n-2$. All minima are $0$ up to rounding, as the theorem predicts.
- [f_cone_codim2.py](experiments/f_cone_codim2.py) tests the analogous inequalities for codimension-two strata for $`n\in\{7,8,9,10,12,14,16,20\}`$; all margins are nonnegative up to rounding, with margin $1/6$ at $n=7$. [m09_check.py](experiments/m09_check.py) finds nonnegative integer combinations of F-inequalities for several of these inequalities, for example $6F(1,1,2,4)+3F(2,2,2,2)$ at $n=8$, and computes the Keel relations on the codimension-three symmetric strata for $s=2,\dots,5$.
- [m09_strong_f.py](experiments/m09_strong_f.py) builds all $7770$ F-curves on $\overline M_{0,9}$ against the $246$ boundary divisors; the F-matrix has rank $219=\dim\mathop{\mathrm{Pic}}$, leaving $27$ linear relations. For $25$ extremal F-nef rays chosen by random objectives, each is a nonnegative combination of boundary divisors modulo these relations. The same check passes for $10$ rays on $\overline M_{0,6}$.
- [m09_curves.py](experiments/m09_curves.py) computes, through valuations of cross-ratios, the boundary intersection numbers of eight explicit one-parameter families of rational curves in $\overline M_{0,9}$ and of a linear control family; each lies in the cone spanned by F-curves.
