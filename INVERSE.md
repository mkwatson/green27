# Stability for Green's Problem 27

As $p$ grows, every asymptotically minimal set $A$ with no unique sums differs from a translated sumset $t+C+C$ in only $o(|A|)$ elements. The base $C$ lies in $A$ and contains no nonconstant three-term arithmetic progression.

Let $p$ be an odd prime and put $T=\log_3 p$. Call $A\subseteq\mathbb F_p$ admissible if $|A|\ge 2$ and every sum in $A+A$ has at least two distinct unordered representations. A double counts once. Write $m(p)$ for the least admissible size. We measure distance by symmetric difference, $d(A,S)=|A\triangle S|$, and write

$$
S_t(C)=t+C+C=\{t+u+v:u,v\in C\}.
$$

## Stability for near-minimizers

For every $\varepsilon>0$ take $\delta=\min(\varepsilon/3200,1/1000)$. For all sufficiently large primes, every admissible $A$ with $|A|\le(1/2+\delta)T^2$ admits $C\subseteq A$ and $t\in\mathbb F_p$ such that

$$
(1-\varepsilon)T\le |C|\le(1+\varepsilon)T,\qquad
d(A,S_t(C))\le\varepsilon T^2,\qquad
|C+C|\ge(1/2-\varepsilon)T^2.
$$

Moreover, $2x=u+v$ in $C$ forces $x=u=v$.

When $|A|=(1/2+o(1))T^2$, this leaves only $o(T^2)$ more unordered pairs in $C$ than distinct sums. Thus almost every pair in $C$ gives a unique sum, although no pair in $A$ does. See [stability](Stability.lean#L40).

## Ternary relations

Fix $0<\delta\le 1/1000$. For all sufficiently large primes, [minimum_inverse](Stability.lean#L27) gives the following conclusion for every minimizer. [The same conclusion](Stability/Ternary.lean#L159) holds for every admissible $A$ with $|A|\le(1/2+\delta)T^2$.

There exist $X,W\subseteq\mathbb F_p$ with $X\subseteq W\cap A$ and a common translation $t$ such that

$$
\begin{aligned}
(1-520\delta)T &\le |X|\le |W|\le(1+3\delta)T,\\
d(A,S_t(X)) &\le 2080\delta T^2,\\
d(A,S_t(W)) &\le 3200\delta T^2.
\end{aligned}
$$

At most $12\delta T$ points of $W$ are midpoints of nonconstant three-term progressions in $W$. For every $x\in X$ there are $u,v,w\in W$ with $u\ne x$ and

$$
3x-u-v-w\in 7E.
$$

The same error set $E$ works for all $x$. Here $rF$ denotes a sum of $r$ copies of $F$, with $0F=\{0\}$. For some $B\subseteq\mathbb F_p$ and integers $L\ge 0$, $k\ge T/2$,

$$
E=L(\{0\}\cup B\cup(-B)),\qquad |kE|\le p^{2\delta}.
$$

[Removing those midpoints](Stability/Ternary.lean#L127) from $X$ leaves a progression-free base of size at least $(1-532\delta)T$. It remains open whether one can obtain exact ternary balance, with a nontrivial identity $3x=u+v+w$ for every point of a single base and all three summands in that base.

## Effective estimates

[The effective bounds](Stability/Remainder.lean) give

$$
-\rho(p)T^2\le m(p)-T^2/2\le 2T^{3/2}+70T.
$$

The upper bound holds for $T\ge256$. For the lower bound let $\ell(n)=\lfloor\log_2 n\rfloor$ for $n>0$, with $\ell(0)=0$. Put

$$
H=\left\lfloor\frac{\ell(\lfloor(\ln p/875966)^2\rfloor)}{400}\right\rfloor,\qquad
a=\max\left(0,\left\lfloor\frac{\ell(\ell(H))-10}{90}\right\rfloor\right),\qquad
\rho(p)=\frac{600000a}{2^a}.
$$

For $a\ge5000$ the [lower bound](Stability/Remainder.lean#L122) holds, and the [inverse theorem](Stability/Remainder.lean#L135) gives the [ternary conclusion](Stability/Ternary.lean#L106) for every admissible $A$ under the size cutoff whenever $\rho(p)\le\delta\le1/1000$. The rate [tends to zero](Stability.lean#L17). A matching second-order lower bound remains open.

## Small primes

An exhaustive search over $C\subseteq A$ and $t$ for each of the 286 affine classes in the [census through 103](https://github.com/mkwatson/green27-census) found only two exact fits with a progression-free base, at 3 and 61. None of the 286 sets meets the stability size cutoff above.

Only 12 classes satisfy the ternary conclusion even at $\delta=1/1000$. The statement for minimizers cannot hold at every odd prime. At $p=3$ the full field is minimal. With $\delta=1/1000$ the bounds force $|X|=|W|=1$, leaving no choice of $u\ne x$.

## Earlier work

[Li](https://doi.org/10.5281/zenodo.25440649) proved quadratic order and the asymptotic for a restricted family. [Cao and Yuan](https://arxiv.org/abs/2608.06728) obtained the upper bound with leading coefficient $1/2$. A review of the literature through 24 December 2026 found no earlier stability theorem of this form.
