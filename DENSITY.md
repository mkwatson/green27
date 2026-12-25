# The second term for almost all primes

Let $p$ be an odd prime. Write $m(p)$ for the least size of a set $A\subseteq\mathbb F_p$ with at least two elements in which every sum in $A+A$ has at least two distinct unordered representations. I allow doubles. Put

$$
T=\log_3 p,\qquad L=\lfloor T\rfloor,\qquad D=m(p)-T^2/2.
$$

**[Theorem](Density.lean#L274) (proved in Lean).** For every fixed real $C$, the primes with $D\le CT$ have relative density zero. In other words, $D/T$ tends to infinity along almost all primes.

[Li](https://doi.org/10.5281/zenodo.25440649) proved that $m(p)$ has order $T^2$. [Cao and Yuan](https://arxiv.org/abs/2608.06728) proved the upper bound with leading constant $1/2$. The [matching lower bound](GREEN27.md) gives $m(p)\sim T^2/2$. The density theorem rules out a uniform upper bound of order $T$ on the error.

## What Lean counts

A [balanced seed](SECOND.md#the-minimum-seed) is a set of at least two residues in which each $x$ has a rule $3x=u+v+w$ with $u,v,w$ in the set and at least one of them different from $x$. Let $b(p)$ be the minimum size of a seed. Write $\pi(X)$ for the number of primes up to $X$.

For every fixed real $C$, I get the following limit. A prime satisfying both inequalities counts once.

$$
\lim_{X\to\infty}
\frac{\#\{p\le X\mid p\text{ prime},\ b(p)-T\le C\ \text{or}\ D\le CT\}}{\pi(X)}=0.
$$

The union has density zero exactly when each set does. As $C$ ranges over all fixed constants, either family of density bounds implies the other by the [seed theorem](Sign.lean#L222).

$$
D/T\sim b(p)-T+1/2.
$$

At a given cutoff the two sets can differ. Take $p=3$ and $C=1$. The seed $\{0,1\}$ works since $3\cdot0=3\cdot1$ in the field. A two-element set has three distinct sums from three unordered pairs. The full field represents each sum twice. Thus $b(3)=2$ and $m(3)=3$. The seed excess is $1$ while $D/T=5/2$.

[`Green27.Term.exceptional`](Density.lean#L134) filters the primes up to a natural number $n$ by the two inequalities above. Testing $2$ as well changes the count by at most one. [`Green27.Term.density`](Density.lean#L274) bounds the count by $\varepsilon\pi(n)$ for every $\varepsilon>0$ and all sufficiently large $n$. For a real cutoff take $n=\lfloor X\rfloor$.

[`Green27.Term.every_level`](Density.lean#L281) gives a prime with both $D>CT$ and $b(p)>T+C$ in every sufficiently high interval $(3^L,3^{L+1}]$. [`Green27.Term.no_linear`](Density.lean#L278) rules out uniform bounds of the two proposed forms.

## Proof idea

The seed theorem gives a [fixed integer $j$](Density.lean#L42) such that every sufficiently large prime counted above has $b(p)\le L+j$. I show that the ratios $p/3^L$ for these primes all lie in one compact countable set. The set depends only on $j$.

### Cutting the cycles

Choose a smallest seed of size $s$. Draw three arrows from each $x$ to the summands in one rule for $3x$. Follow one of the three arrows at random, giving each probability $1/3$. Write $P$ for the transition matrix. The graph is [strongly connected](Density/Graph.lean#L92) since any nonempty set closed under the arrows is itself a seed.

Delete row and column $x$ from $I-P$ and call the determinant $q_x$. The same deletion in $3(I-P)$ gives an integer divisible by $p$. Indeed, subtract the label of $x$ from every seed label. The remaining labels give a [nonzero null vector](Density/Graph.lean#L49) modulo $p$. Hence

$$
q_x=\frac{p}{3^{s-1}}n_x,\qquad 1\le n_x\le 3^j,\qquad q_x\ge 3^{-j}.
$$

Here $n_x$ is an [integer](Density/Weights.lean#L45). The bounds use $0<q_x\le1$ and $s\le L+j$.

The main graph lemma, [`Green27.Term.Walk.feedback`](Density/Feedback.lean#L21), gives a set $B$ of bounded size meeting every directed cycle. Only the lower bound on the $q_x$ matters. Here is how I find it.

* Start with one marked vertex. Mark another whenever the walk from it has a large chance of returning before it hits a mark. Each addition [raises a determinant](Density/Trace.lean#L168) by at least a fixed positive amount. The determinant is at most one.
* Group vertices by the distribution of the first mark the walk hits. Within a small ball of similar distributions, [hitting probabilities give a rank](Density/Order.lean#L147) that increases along every arrow. A cycle would have to leave the ball.
* An [energy estimate](Density/Energy.lean#L57) bounds the total squared change in these distributions, weighted by the stationary flow. It bounds the number of balls needed and the number of large jumps. For paths that drift out in small steps, I [cut across ranks](Density/Block.lean#L44). The same estimate applied to visits to the path endpoints bounds the number of cuts. After the cuts, each surviving path stays in a ball where its rank increases.

### Recovering the prime

The integers $n_x$ are stationary weights. Make $n_x$ copies of each arrow leaving $x$. Now $3n_x$ arrows enter $x$ and the same number leave it.

Start with one slot for each arrow copy entering $B$. Put a unit mass at its destination. Work backwards through the acyclic part of the graph. At $x$, [average the distributions](Density/Sweep.lean#L73) on the outgoing copies. Reuse those slots for the incoming copies. Finally average the slots leaving each vertex in $B$. This gives the distribution of the next visit to $B$.

The number of slots is bounded in terms of $j$. Each averaging step is an orthogonal projection from a fixed finite list. A [determinant on $B$](Density/Weights.lean#L124) recovers $q_x$ for a root $x\in B$. Hence

$$
\frac{p}{3^L}=3^{s-1-L}\frac{q_x}{n_x}.
$$

Since $p\le 3^{s-1}$, the exponent lies between $0$ and $j$. The divisor and the assignments of slots to boundary vertices also have only finitely many choices. This is [`Green27.Term.graphCompression`](Density/Compress.lean#L81).

### Counting primes

The products of the projections can have arbitrary length. Their closure is [compact](Density/Projections.lean#L58) since averaging never increases the sum of squares of the entries. Why is the closure still [countable](Density/Projections.lean#L79)?

I [induct on the number of projections](Density/Products.lean#L125). Allow each factor to be either a projection or a limit of products from a smaller list. This gives only countably many finite products. At most one more matrix can occur in the closure.

Suppose some matrices remain. In the closure of this remainder choose $X$ maximizing the sum of squares of the entries. For each projection $P$, split products at the first occurrence of $P$ and pass to limits. Each remaining matrix factors as $UPV$, where $U$ comes from the smaller list omitting $P$ and $V$ must still be uncounted. Otherwise the whole matrix would already be counted. Compactness gives the same factorization for $X$ with $V$ in the closure of the remainder.

Averaging rows or columns strictly decreases the sum of squares whenever it changes the matrix. [This property passes to limits of products](Density/Products.lean#L33). Since $X=UPV$ maximizes the sum, neither factor on the left can change $V$. Thus $PX=X$ for every $P$. Every remaining matrix $Y$ then satisfies $YX=X$. By maximality and the same strict decrease on the right, $Y=X$.

The determinant formulas are continuous, so their images give the required [compact countable set](Density/Projections.lean#L94).

Put $N=3^L$. Give each prime in $(N,3N]$ weight $\log p$. For fixed $0<t\le1$ and large $N$, the primes whose ratios lie in an interval of radius $t^2/4$ have [total weight at most $4tN$](Density/Windows.lean#L70). To see why, let $a$ and $b$ be the smallest and largest such primes. Every prime between them, including the endpoints, divides $\binom{b}{b-a+1}$. Put $k=b-a+1\le t^2N$. The binomial expansion gives $t^k\binom{b}{k}\le(1+t)^b$. Taking logs bounds the weight by $bt+k/t\le4tN$.

Choose one such interval per point of the countable set, with the sum of the $t$'s as small as desired. Compactness gives a [finite subcover](Density/Windows.lean#L108). The exceptional primes therefore have weight $o(N)$, while the [whole interval](Density/Windows.lean#L173) has weight at least $N/4$. The weights are comparable, so the proportion of exceptional primes tends to zero. Sum over the levels and use [$\pi(3n)\le40\pi(n)$](Density.lean#L145) for the last incomplete level.

## Bounds on paper only

I have two further estimates on paper. Neither estimate is proved in Lean here. Unsubscripted logarithms are natural.

**Lower bound.** For each fixed $0<\eta<1$ and almost all primes,

$$
\min\{b(p)-T,D/T\}\ge (1-\eta)\log_3\log H(T).
$$

The function $H$ grows very slowly. For integers $s\ge4$ put $F_0(s)=s^3$. To get $F_{d+1}(s)$, start at $x=s$ and replace $x$ by $F_d(x^3)$ exactly $s+1$ times. Put

$$
H(u)=\max\bigl(\{3\}\cup\{j\ge4\mid F_j(j)\le u\}\bigr).
$$

The rate comes from approximating the products of averages by rational matrices. A sufficiently close approximation with a small denominator forces the leading ternary digits of $p$ into a small collection of intervals. The hierarchy bounds how many digits I need to inspect.

**Upper bound.** For every sufficiently large prime,

$$
D\le T\log_3 T+O\left(\frac{T\log T}{\log\log T}\right)
=(1+o(1))T\log_3 T.
$$

I use a seed with several columns. Most steps triple the row index and give a choice of three next rows. Two doubling steps with swaps join the cycles. The resulting seed has size at most $T+\log_3 T+O(\log T/\log\log T)$. The [pairing lemma](Second/Seed.lean#L55) gives the bound on $D$.

It remains open whether $D\sim T\log_3 T$ for almost all primes.

## Verification

```sh
lake build Density
lake env leanchecker -v Density
```
