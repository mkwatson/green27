# Stability for Green's Problem 27

Let $p$ be an odd prime and put $T=\log_3 p$. Call $A\subseteq\mathbb F_p$ admissible if $|A|\ge 2$ and each element of $A+A$ has at least two distinct unordered representations. A double counts as one representation. Write $m(p)$ for the least size of an admissible set.

## Stability

**[Theorem](Stability.lean#L56) (proved in Lean).** Fix $\varepsilon>0$ and put $\delta=\min(\varepsilon/3200,1/1000)$. Let $p$ be sufficiently large in terms of $\varepsilon$. If $A$ is admissible and $|A|\le (1/2+\delta)T^2$, one can choose a progression-free set $C\subseteq A$ and $t\in\mathbb F_p$ such that

$$
\begin{aligned}
(1-\varepsilon)T &\le |C|\le (1+\varepsilon)T,\\
|A\triangle(t+C+C)| &\le \varepsilon T^2,\\
|C+C| &\ge (1/2-\varepsilon)T^2.
\end{aligned}
$$

Here $t+C+C=\{t+u+v:u,v\in C\}$ and $\triangle$ denotes symmetric difference. A set is progression-free if $2x=u+v$ among its elements implies $x=u=v$.

**Consequence.** Suppose $A$ is admissible and $|A|/m(p)\to 1$ as $p\to\infty$. Then $|A|=(1/2+o(1))T^2$ by the [asymptotic formula](README.md). We can therefore choose $C$ and $t$ with $|C|\sim T$ and $|A\triangle(t+C+C)|=o(|A|)$.

Almost every unordered pair in $C$ gives a unique sum in $C$, although no sum is unique in $A$. The number of unordered pairs exceeds the number of distinct sums by

$$
\binom{|C|+1}{2}-|C+C|=o(T^2).
$$

A sum with $r\ge 2$ representations contributes $r-1$ to the excess and accounts for at most $2(r-1)$ pairs.

## Ternary relations

**[Theorem](Stability/Ternary.lean#L171) (proved in Lean).** Fix $0<\delta\le 1/1000$ and let $p$ be sufficiently large in terms of $\delta$. Suppose $A$ is admissible and $|A|\le (1/2+\delta)T^2$. This includes [every minimizer](Stability.lean#L42).

There are sets $X\subseteq W\subseteq\mathbb F_p$ and an element $t\in\mathbb F_p$ such that $X\subseteq A$ and

$$
\begin{aligned}
(1-520\delta)T &\le |X|\le |W|\le (1+3\delta)T,\\
|A\triangle(t+X+X)| &\le 2080\delta T^2,\\
|A\triangle(t+W+W)| &\le 3200\delta T^2.
\end{aligned}
$$

For each $x\in X$ there are $u,v,w\in W$ with $u\ne x$ and

$$
3x-u-v-w\in 7E.
$$

The same error set $E$ works for every $x$. Write $rF$ for the sum of $r$ copies of $F$, with $0F=\{0\}$. For some $B\subseteq\mathbb F_p$ and integers $L\ge 0$ and $k\ge T/2$,

$$
E=L(\{0\}\cup B\cup(-B)),\qquad |kE|\le p^{2\delta}.
$$

At most $12\delta T$ points of $W$ are midpoints of nonconstant three-term progressions in $W$. [Deleting these points from $X$](Stability/Ternary.lean#L140) leaves a set $C$ of size at least $(1-532\delta)T$ with $|A\triangle(t+C+C)|\le 2104\delta T^2$. For $x\in C$, the equation $2x=u+v$ forces $u=v=x$ even when $u,v$ range over all of $W$.

**Open question.** Can one choose a single approximating base $C$ with exact ternary balance? This would require every $x\in C$ to satisfy $3x=u+v+w$ for some $u,v,w\in C$ with $u\ne x$.

**[Obstruction](SECOND.md#the-rigid-core) (proved in Lean).** A particular core can satisfy all the approximate conditions with $X=W=C$ even though no point of $C$ has an exact replacement. The example leaves open the choice of another core.

## Effective bounds

**[Upper bounds](SECOND.md#upper-bounds) (proved in Lean).** Put $D=m(p)-T^2/2$. The [two-gap construction](Second/Upper.lean#L111) gives $D\le\sqrt 2\,T^{3/2}+70T$ for $T\ge256$. The [cyclic construction](Second/One.lean#L100) gives

$$
D\le T^{3/2}+3T^{5/4}+163T
\qquad (\lfloor T\rfloor\ge160003).
$$

**[Lower bound and inverse theorem](Second/Lower/Remainder.lean#L112-L138) (proved in Lean).** Let $\ell(n)=\lfloor\log_2 n\rfloor$ for $n>0$ and $\ell(0)=0$. Put

$$
\begin{aligned}
H &= \left\lfloor\frac{\ell(\lfloor(\ln p/875966)^2\rfloor)}{400}\right\rfloor,\\
b &= \max(0,\ell(\ell(H))-1552),\\
\rho(p) &= 600000b/2^b.
\end{aligned}
$$

For $b\ge5000$ we have $D\ge-\rho(p)T^2$. Under the same hypothesis, if $\rho(p)\le\delta\le 1/1000$, the [ternary relations](Stability/Ternary.lean#L118) hold for every admissible $A$ of size at most $(1/2+\delta)T^2$. The rate $\rho(p)$ [tends to zero](Second/Lower/Remainder.lean#L146). See [the argument with a common denominator](SECOND.md#effective-lower-bound) for the improvement over the [earlier estimate](Stability/Remainder.lean).

**Open question.** What is the order of $D$ for the unrestricted minimum? Even its eventual sign is unknown.

## Small primes

**Numerical check.** For small primes the structure is rarely exact. Among the minimizers we checked, an exhaustive search over $C\subseteq A$ and $t\in\mathbb F_p$ found $A=t+C+C$ with $C$ progression-free only at $p=3$ and $p=61$, with $t=0$ and bases $\{0,1\}$ and $\{0,1,3,21,55\}$. No small minimizer meets the size cutoff even at $\delta=1/1000$, so the theorem says nothing about them.

**Counterexample for small primes.** The conclusion for minimizers fails at $p=3$. The full field is minimal. In a two-element set the sum of the two distinct elements has only one unordered representation. In the full field each residue has two. With $\delta=1/1000$ the size bounds force $|X|=|W|=1$, so no $u\in W$ can differ from $x\in X$.

## Earlier work

[Li](https://doi.org/10.5281/zenodo.25440649) proved quadratic order and the asymptotic formula for a restricted family. [Cao and Yuan](https://arxiv.org/abs/2608.06728) proved the upper bound with leading coefficient $1/2$. A review of the literature through 24 December 2026 found no earlier stability theorem of this form.
