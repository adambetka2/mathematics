# Fourier entropy and influence

The Fourier entropy–influence conjecture of Friedgut and Kalai ([problem statement](https://www.proofatlas.ai/open-problems/#problem-fourier-entropy-influence-conjecture)) asks for a universal $C$ with $`H(\hat f^2)\le C\,I(f)`$ for every Boolean function $`f\colon\{-1,1\}^n\to\{-1,1\}`$, where $H(\hat f^2)=\sum_S\hat f(S)^2\log_2\hat f(S)^{-2}$ and $I(f)=\sum_i\mathop{\mathrm{Inf}}\nolimits_i(f)$.

There is no Lean proof in this folder. The three statements under Proved have the short proofs below; the rest are computations with the scripts named.

**Proved.**

1. $\displaystyle\sup_{h}\frac{H(\hat h^2)}{I(h)}=\sup_{f\text{ balanced},\ I(f)>1}\frac{H(\hat f^2)}{I(f)-1}$, both suprema over Boolean functions in any number of variables.
2. For every Boolean $f$, with $h_2$ the binary entropy,

   $`\displaystyle H(\hat f^2)\le 4\,I(f)+\sum_i h_2\big(\mathop{\mathrm{Inf}}\nolimits_i(f)\big).`$
3. For no $\alpha<1$ is there a constant $C$ with $`H_\alpha(\hat f^2)\le C\,I(f)`$ for all Boolean $f$, where $H_\alpha$ is the Rényi entropy of order $\alpha$.

**Open.** The conjecture itself. The best ratio found is the value $H/(I-1)=6.27895$ of O'Donnell and Tan for a balanced function of $6$ variables.

## Proof

**Step 1. Balanced reformulation.** If $h$ is Boolean on $n$ variables, then $`f(x,y)=y\,h(x)`$ is balanced, $`\hat f(S\cup\{y\})=\hat h(S)`$, so $H(\hat f^2)=H(\hat h^2)$ and $I(f)=I(h)+1$. This gives $\le$. Conversely let $g$ be balanced on $m$ variables with $I(g)>1$. For Boolean $f$ on $k$ variables, the composition $F=f(g(x^1),\dots,g(x^k))$ on disjoint blocks satisfies
```math
F=\sum_S\hat f(S)\prod_{i\in S}g(x^i),
```
and since $\hat g(\emptyset)=0$ the terms with different $S$ have disjoint Fourier supports. Hence $`H(\hat F^2)=H(\hat f^2)+I(f)\,H(\hat g^2)`$, and $`I(F)=I(f)\,I(g)`$ because the inputs $g(x^i)$ are uniform. Iterating $F_1=g$, $F_{k+1}=g\circ F_k$ gives
```math
\frac{H(\hat F_k^2)}{I(F_k)}=\frac{H(\hat g^2)\,(I(g)^k-1)}{(I(g)-1)\,I(g)^k}\longrightarrow\frac{H(\hat g^2)}{I(g)-1},
```
which gives $\ge$. This is the composition argument of O'Donnell and Tan. $\qquad\blacksquare$

**Step 2. One restriction step.** Fix a coordinate $i$ and write $f=g+x_ik$ with $g=\tfrac12(f_++f_-)$, $k=\tfrac12(f_+-f_-)$, where $f_\pm$ are the restrictions $x_i=\pm1$. For $S\not\ni i$ put $m_S=\hat g(S)^2+\hat k(S)^2$, $\hat g(S)=\sqrt{m_S}\cos\theta_S$, $\hat k(S)=\sqrt{m_S}\sin\theta_S$. Then $\hat f_\pm(S)^2=m_S(1\pm\sin2\theta_S)$ and a direct computation gives
```math
H(\hat f^2)-\tfrac12\big(H(\hat f_+^2)+H(\hat f_-^2)\big)=\sum_{S\not\ni i}m_S\Big(1+h_2(\cos^2\theta_S)-h_2\big(\tfrac{1+\sin2\theta_S}{2}\big)\Big).
```
Using $1-h_2(\tfrac{1+s}{2})\le s^2$ with $s^2=4\sin^2\theta_S\cos^2\theta_S\le4\sin^2\theta_S$, and concavity of $h_2$ with $\sum_Sm_S=1$ and $\sum_Sm_S\sin^2\theta_S=\mathop{\mathrm{Inf}}\nolimits_i(f)$, the right side is at most $h_2(\mathop{\mathrm{Inf}}\nolimits_i(f))+4\mathop{\mathrm{Inf}}\nolimits_i(f)$.

**Step 3. Induction.** Apply Step 2 to the coordinates one at a time, to all restrictions of the earlier coordinates. The average over restrictions of $\mathop{\mathrm{Inf}}\nolimits_i$ is $\mathop{\mathrm{Inf}}\nolimits_i(f)$, and by concavity the average of $h_2(\mathop{\mathrm{Inf}}\nolimits_i)$ is at most $h_2(\mathop{\mathrm{Inf}}\nolimits_i(f))$. Constants have zero entropy, so item 2 follows. $\qquad\blacksquare$

**Step 4. Rényi entropies.** For $`\mathrm{AND}_n`$ in $`\pm1`$ notation, $`\hat f(\emptyset)^2=(1-2^{1-n})^2`$ and $`\hat f(S)^2=4^{1-n}`$ for each of the $`2^n-1`$ nonempty $`S`$, while $`I(\mathrm{AND}_n)=n\,2^{1-n}`$. Hence $`\sum_S\hat f(S)^{2\alpha}\ge1-O(2^{-n})+c\,2^{\,n(1-2\alpha)}`$, so for $`\tfrac12<\alpha<1`$ one gets $`H_\alpha(\hat f^2)\ge c_\alpha2^{-(2\alpha-1)n}`$, and for $\alpha\le\tfrac12$ it does not tend to zero. In both cases $H_\alpha/I\to\infty$. $\qquad\blacksquare$

## Computations

- The bound of Step 2 is sharp in its logarithmic term. For the bent inner-product function $b$ on $m$ variables, let $f$ equal $b$ when a new coordinate is $+1$ and $b$ with one value flipped when it is $-1$. The gain of Step 2 at the new coordinate divided by its influence $2^{-m}$ grows like $m+O(1)$, for example $14.32$ at $m=10$. So no bound $H(\hat f^2)-\tfrac12(H(\hat f_+^2)+H(\hat f_-^2))\le C\mathop{\mathrm{Inf}}\nolimits_i(f)$ holds, and a coordinate-by-coordinate induction with a constant cannot prove the conjecture. ([entropy_influence.py](experiments/entropy_influence.py), [families.py](experiments/families.py))
- For $[-1,1]$-valued functions the $L^2$ influence is too small: there are examples with entropy of order $\log m$ and bounded $L^2$ influence. The $L^1$ influence $`I^{(1)}(g)=\tfrac12\int_{-1}^1I(\mathop{\mathrm{sign}}(g-t))\,dt`$ behaves differently: projected gradient ascent of the ratio of entropy to $I^{(1)}$ ends at Boolean functions in $99.2$–$`100\%`$ of runs for $3\le n\le10$. ([l1_bound.py](experiments/l1_bound.py))
- Searches over lexicographic functions and their balanced versions, tribes, addressing functions, bent functions, overlapping DNFs, symmetric functions, alternating read-once AND–OR formulas and simulated annealing on balanced functions of up to $8$ variables find no family with unbounded $H/I$, and recover the value $6.27895$ at $n=6$. ([entropy_influence.py](experiments/entropy_influence.py), [extremal.py](experiments/extremal.py), [families.py](experiments/families.py))

## Files

| File | Content |
|---|---|
| [entropy_influence.py](experiments/entropy_influence.py) | Lexicographic, tribes, addressing and bent families; the flip example; annealing |
| [extremal.py](experiments/extremal.py) | Read-once formulas, the composition record at $n=6$, lexicographic functions |
| [families.py](experiments/families.py) | Overlapping DNFs, symmetric functions and step ratios |
| [l1_bound.py](experiments/l1_bound.py) | The $L^1$-influence relaxation for $[-1,1]$-valued functions |
