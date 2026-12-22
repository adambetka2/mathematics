# Order-zero formulas for split-signature immersions

[Gromov, question 38](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=38) discusses universal formulas producing isometric immersions into pseudo-Euclidean spaces; this folder proves the dimension bound for formulas of order zero, shows it is attained, and gives a formula with derivatives that goes below it.

Let $E$ be the tangent space, of dimension $n\ge1$, and $G$ the space of metric coefficients, of dimension $s$. A family $Q_v\colon G\to\mathbb R$, $v\in E$, of linear evaluations separates $G$ if $Q_v(u)=0$ for all $v\ne0$ forces $u=0$; the model is $Q_v(g)=g(v,v)$. An order-zero rule on an open set $U\subseteq E\times G$ is a pair of $C^2$ maps $A\colon U\to\mathbb R^{q_+}$, $C\colon U\to\mathbb R^{q_-}$ with $Q_v(g)>0$ for $(x,g)\in U$, $v\ne0$, and
```math
|dA_{(x,g)}(v,u)|^2-|dC_{(x,g)}(v,u)|^2=Q_v(g)\qquad\text{for all }(x,g)\in U,\ v\ne0,\ u\in G
```
(`Rule`). Since any velocity $u$ of the metric along $v$ is realized by some local metric field, this is exactly the condition that $x\mapsto(A,C)(x,g(x))$ pulls back the split metric to $g$ for every positive metric field $g$ with values in $U$.

**Theorem.**

1. Every order-zero rule on a nonempty open set satisfies $q_-\ge s$ and $q_+\ge n+s$. (`obstruction`)
2. The bound $q_+\ge n+s$ is attained: an explicit quadratic polynomial rule into $\mathbb R^{n+s}\times\mathbb R^{n+s}$ works on all positive definite metrics. (`orderZero_poly_sharp_pos`)
3. The bound $q_-\ge s$ is attained: an explicit real-analytic rule into $\mathbb R^{2s}\times\mathbb R^{s}$ works on a nonempty open cone of positive metrics. For $n=1$ it attains both bounds at once, $q_+=2$ and $q_-=1$. (`orderZero_lightCone_sharp_neg`, `orderZero_dim1_tight`)
4. Allowing finitely many derivatives, there is a smooth immersion $X$ of any nonempty second-countable Hausdorff smooth $n$-manifold $M$ into $\mathbb R^{s+1}$ and a smooth linear differential operator $L$ of finite order such that, for every smooth symmetric $2$-tensor $h$ on $M$, the maps $A=X+\tfrac12L(h)$ and $C=X-\tfrac12L(h)$ into $\mathbb R^{s+1}$ satisfy $A^*e-C^*e=h$ and $(A,C)$ is an immersion. For $n\ge2$ this is below the order-zero bound $q_+\ge n+s$. (`finite_derivative_split_immersion`)

## Proof

**Step 1. Polarization.** Applying the identity to $(v,u)$, $(v,-u)$ and $(v,0)$ shows that the vertical image $(dA(0,u),dC(0,u))$ is orthogonal to $(dA(v,0),dC(v,0))$ and null for the split form. (`Rule.parts`)

**Step 2. The vertical differential is injective.** Suppose $dA(0,u)=0$ and $dC(0,u)=0$, and put $V=(v,0)$, $W=(0,u)$. Differentiating $`|dA\,V|^2-|dC\,V|^2=Q_v(g)`$ in the direction $W$ gives
```math
Q_v(u)=2\langle dA\,V,D^2A(W,V)\rangle-2\langle dC\,V,D^2C(W,V)\rangle .
```
Differentiating the orthogonality of Step 1 in the direction $V$, and using $`dA\,W=dC\,W=0`$, gives $`\langle dA\,V,D^2A(V,W)\rangle-\langle dC\,V,D^2C(V,W)\rangle=0`$. Second derivatives are symmetric because $A$ and $C$ are $C^2$, so $Q_v(u)=0$ for every $v\ne0$, and $u=0$ by separation. (`gram`, `diff`, `Rule.vertical`)

**Step 3. The bound on $q_-$.** If $dC(0,u)=0$, nullity in Step 1 gives $|dA(0,u)|^2=0$, so $u=0$ by Step 2. Hence $u\mapsto dC(0,u)$ is injective and $s\le q_-$.

**Step 4. The bound on $q_+$.** If $dA(w,u)=0$ with $w\ne0$, the identity gives $Q_w(g)=-|dC(w,u)|^2\le0$, against positivity. If $w=0$, Step 3 gives $u=0$. Hence $dA$ is injective on $E\times G$ and $n+s\le q_+$. $\qquad\blacksquare$ (`obstruction`)

**Step 5. The quadratic rule.** Write $q(x)$ for the vector of quadratic monomials $x_i^2/2$ and $x_ix_j$, $i<j$, and put
```math
A(x,g)=\tfrac12\big(x+gx,\ q(x)-g\big),\qquad C(x,g)=\tfrac12\big(x-gx,\ q(x)+g\big).
```
Then $|dA(v,u)|^2-|dC(v,u)|^2=\langle v,gv\rangle+\langle v,ux\rangle-\langle dq_x(v),u\rangle=g(v,v)$, because the two middle terms cancel. This holds for every $g$, and the rule condition holds on the positive definite cone. (`A_poly`, `C_poly`, `poly_split_metric_eq`, `orderZero_poly_sharp_pos`)

**Step 6. The light-cone rule.** The squares of the $s$ linear forms $`\ell_p\in\{x_i,\ x_i+x_j\}`$ form a basis of quadratic forms. Use coordinates $c_p$ in this basis, so $`Q_v(c)=\sum_pc_p\,\ell_p(v)^2`$, and put
```math
A=\big(\sqrt{c_p}\cos\ell_p(x),\ \sqrt{c_p}\sin\ell_p(x)\big)_p\in\mathbb R^{2s},\qquad C=\big(\sqrt{c_p}\big)_p\in\mathbb R^{s}.
```
The radial terms cancel between $A$ and $C$ and leave $`\sum_pc_p\,\ell_p(v)^2`$ on the open cone $`\{c_p>0\}`$. (`Q_cone_separates`, `A_cone`, `C_cone`, `orderZero_lightCone_sharp_neg`)

**Step 7. A rule with derivatives.** For $q=s+1$ the [microflexibility](../gromov-77-microflexibility/) result gives an immersion $X$ into $\mathbb R^{s+1}$ at which the linearized induced-metric operator $`y\mapsto 2\,\mathrm{sym}\langle dX,dy\rangle`$ has a right inverse $L$, a smooth linear differential operator of finite order. By polarization, $A=X+\tfrac12L(h)$ and $C=X-\tfrac12L(h)$ satisfy $`A^*e-C^*e=2\,\mathrm{sym}\langle dX,d\,L(h)\rangle=h`$, and $(A,C)$ is an immersion because $`dA+dC=2\,dX`$. (`finite_derivative_split_immersion`)

The obstruction concerns only formulas of order zero in the metric; formulas with derivatives are not covered by item 1, and the polynomial or algebraic version of item 4 is not treated.

## Lean

| File | Content |
|---|---|
| [Statement.lean](lean/SplitSignature/Statement.lean) | Order-zero rules and the bound |
| [Proof.lean](lean/SplitSignature/Proof.lean) | Polarization, vertical injectivity and the bound |
| [Constructions.lean](lean/SplitSignature/Constructions.lean) | The rule with derivatives, the quadratic rule and the light-cone rule |
| [Audit.lean](lean/SplitSignature/Audit.lean) | The statements, with axiom reports |
