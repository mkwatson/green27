# Second-order bounds for Green's Problem 27

**Definitions.** Let $p$ be an odd prime. A set $A\subseteq\mathbb F_p$ is admissible if $|A|\ge2$ and every element of $A+A$ has at least two distinct unordered representations. We count a double as one representation. Write $m(p)$ for the minimum size of such a set and put

$$
T=\log_3 p,\qquad D=m(p)-T^2/2.
$$

## Upper bounds

**[Theorem](Beat.lean#L118) (proved in Lean).** For $T\ge20$,

$$
m(p)-T^2/2\le (2\lfloor\log_2 T\rfloor+56)T.
$$

Put $L=\lfloor T\rfloor$ and $k=\lfloor\log_2 T\rfloor=\lfloor\log_2 L\rfloor$. The [integer bound](Beat.lean#L98) is

$$
2m(p)\le (L+2k+23)(L+2k+24).
$$

We construct $A=S+S$ from a seed of size at most $L+2k+23$. Each extra seed element adds at most $|S|$ sums, so $O(\log T)$ extra elements cost $O(T\log T)$ sums. For each $\varepsilon>0$, the [upper bound](Beat.lean#L81) gives $D<\varepsilon T^{3/2}$ for all sufficiently large primes.

**Definition.** Call $S$ weakly ternary-balanced if for each $x\in S$ there are $u,v,w\in S$ with $3x=u+v+w$ and $(u,v,w)\ne(x,x,x)$.

**[Pairing lemma](Second/Seed.lean#L55) (proved in Lean).** For $p>3$, if $S$ is weakly ternary-balanced then $S+S$ has no uniquely represented sum. In particular, $S+S$ is admissible whenever the seed is also **nonempty**.

**Proof.** The size condition follows because a singleton has no alternative triple. Write a sum of two elements of $S+S$ as a sum of four elements of $S$. If all three pairings give the same unordered pair, cancellation forces at least three of the four terms to coincide. Write the pair as $\{2x,x+y\}$. In an alternative triple for $3x$, some summand $u$ lies outside $\{x,2x-y\}$. Otherwise, if $r$ of the summands differ from $x$, then $r(x-y)=0$ with $1\le r\le3$, which is impossible. Pair $u$ with $y$. The sum $u+y$ differs from both original sums.

### The two-column seed

Write $q_i=\lfloor p/3^i\rfloor$. Tripling a difference shifts both indices back one place, up to a small error. We can split the shifted difference in two and still have room for the error. For any intermediate index $u$,

$$
3(q_i-q_j)=(q_{i-1}-q_u)+(q_u-q_{j-1})+e,\qquad |e|\le2.
$$

If the two gaps on the right are equal, the gap on the left is twice as long. The construction uses this freedom to double the step size.

Take $b=\lfloor(L-4)/4\rfloor$ and $N=4b+2$. Use two columns of $2b+1$ rows. To [order the rows](Beat/Orbit.lean#L258), start with doubling modulo $2b+1$. For the least row $s$ of each cycle other than $\{0\}$, swap the outputs $s-1$ and $s$. The swaps join the cycles into one.

Starting at row zero, follow the cycle backwards. Fill the front column with $q_1,q_3,\ldots,q_{N-1}$ and the back column with $q_N,q_2,q_4,\ldots,q_{N-2}$.

Now take differences between consecutive rows in numerical order, including the last and first. Up to rounding, three times a [back difference](Beat/Letters.lean#L145) is a sum of [one, two or three](Beat/Columns.lean#L96) consecutive front differences. When all three summands are needed, we [correct the middle difference](Beat/Columns.lean#L148) to absorb the error. A [tripled front difference](Beat/Letters.lean#L98) uses a back difference, a term from $\{0,\pm q_N\}$ and a digit from $[-9,9]$.

To give $q_N$ a replacement triple, start at the back entry of row $z=b+1$. Each [step](Beat/Links.lean#L94) adds a front entry and the back entry at row $x=\lfloor(z-1)/2\rfloor$. The front entry links the two back entries using at most one difference in each column. Replace $z$ by $x$. Since $x+1=\lfloor(z+1)/2\rfloor$, we reach row zero in $\lfloor\log_2(b+2)\rfloor$ steps. The substitution for $-q_N$ needs only $-q_1$, the first front difference and a digit.

With $r=L-N-2\in\{0,1,2,3\}$, the [seed](Beat/Short.lean#L118) consists of the differences, the interval, both signs of $q_N,\ldots,q_{N+r}$, $\pm q_1$, the back entry of row $b+1$ and the path. It is weakly ternary-balanced and [has size](Beat/Short.lean#L206)

$$
|S|\le N+19+2(r+1)+3+2\lfloor\log_2(b+2)\rfloor\le L+2k+23.
$$

Counting unordered pairs gives the integer bound. Since $k\ge4$, we have $(2k+24)^2\le64\cdot2^k\le64T$. Expanding $(T+2k+24)^2/2$ gives the stated coefficient.

### Why the logarithm is necessary in this family

**[Theorem](Beat.lean#L230) (proved in Lean).** For all sufficiently large primes, every weakly ternary-balanced [two-column layout](Beat/Short.lean#L181) with at least two elements satisfies

$$
|S+S|-T^2/2\ge T\log_3(L/57).
$$

Let $J$ be the set of distinct front differences after correction. Each has a replacement triple drawing on the same set of 19 digits. The [rotor count](Beat/Rotors.lean#L285) gives

$$
|J|p\le19\cdot3^{|S|}.
$$

Balance alone gives $|S|\ge T$. At most $L/2$ elements come from the back column. The layout allows at most $11+2k$ elements outside the columns and interval. That leaves at least $L/3$ distinct front differences for large $L$. Taking logarithms gives $|S|\ge T+\log_3(L/57)$.

How much can repeated sums save? For large $p$, the [collision count](Beat/Savings.lean#L207) loses at most $|S|/2$ of the $|S|(|S|+1)/2$ unordered pairs. Hence [the sumset](Beat/Savings.lean#L386) has size at least $|S|^2/2$. Squaring the seed estimate gives the lower bound. The two bounds agree in order within this family.

## Earlier upper bounds

[Li, Corollary 8.2](https://doi.org/10.5281/zenodo.25440649) gives $D\le 2T^{3/2}+O(T)$. The [two-gap seed](Second/Upper.lean#L111) gives $D\le\sqrt2\,T^{3/2}+70T$ for $T\ge256$. The [cyclic seed](Second/One.lean#L100) gives, for $\lfloor T\rfloor\ge160003$,

$$
D\le T^{3/2}+3T^{5/4}+163T.
$$

### The cyclic seed

**Construction.** Assume $\lfloor T\rfloor\ge160003$. Put $N=\lfloor T\rfloor-3$, $q_i=\lfloor p/3^i\rfloor$ and $D_i=q_i-3q_{i+1}$. Then $27\le q_N\le80$ and $D_i\in\{0,1,2\}$. Let $[j]$ denote the representative of $j\bmod N$ in $\{1,\ldots,N\}$. In particular $[0]=N$.

A [plan](Second/Winding.lean) consists of positive integers $a,k,l,d,e$ satisfying

$$
\begin{aligned}
a&\ge5,\qquad 2a+1<N,\qquad k+l=a,\\
(k+d)a+k&=N=(l+e)a-l,\\
d&\le k,\qquad e\le l,\qquad d+e\le a.
\end{aligned}
$$

The two paths have indices $y_i=(i+\min(i,d))a+i$ for $0\le i\le k$ and $w_i=(i+\min(i,e))a-i$ for $0\le i\le l$. Both run from $0$ to $N$. The [seed](Second/Cyclic.lean) consists of the following integers reduced modulo $p$.

* Take $X_i=q_i-q_{[i+a]}+\beta_i$ for $1\le i\le N$.
* Add $-q_{y_i}$ for $1\le i\le k$ and $q_{w_i}$ for $1\le i\le l$.
* Include the integer interval $[-q_N,q_N]$.

The [corrections](Second/Paths.lean) vanish for $i>N-a$. For $1\le i\le N-a$ put

$$
\beta_i=
\begin{cases}
D_{i+a} & i\bmod a<d,\quad i\bmod(2a+1)=a,\\
-D_{[i-a]} & i\bmod a\ge d,\quad i\bmod(2a-1)=a-1,\\
0 & \text{otherwise}.
\end{cases}
$$

**[Choice of parameters](Second/Winding.lean#L80) (proved in Lean).** If $N\ge160000$ and $n=\lfloor\sqrt N\rfloor$, there is a plan with $a\le n+3\lfloor\sqrt n\rfloor+2$. Take the first $h\ge0$ for which $2ua+u\le2N$, where $a=n+h$ and $u=n+4-h$. The test fails at zero and succeeds by $3\lfloor\sqrt n\rfloor+2$. Failure at $h-1$ gives $2N+u+1\le2(u+1)a$. Put

$$
k=N-ua,\qquad l=a-k,\qquad d=u-k,\qquad e=u+1-l.
$$

The two tests give $u\le2k$ and $u+1\le2l$. The bounds $5a\le6n$ and $5u\ge4n$ ensure that $d,e>0$.

**[Balance and size](Second/Cyclic.lean#L242) (proved in Lean).** The paths supply substitutions at opposite ends of the interval. For $j=y_i$ with $0\le i<d$ and $j'=w_s$ with $0\le s<e$, respectively, the double steps give

$$
\begin{aligned}
-q_{[j]}+X_{[j]}+X_{j+a}&=3(-q_{y_{i+1}}),\\
q_{w_{s+1}}+X_{[j'-1]}+X_{j'+a-1}&=3q_{[j']}.
\end{aligned}
$$

The second $X$ in each identity absorbs the discarded digit. Away from the wrap, the two $X$ indices on a negative double step have residue $i\bmod a$. On a positive double step the residue is $a-1-s$. These ranges are disjoint because $d+e\le a$. The indices $N$ and $N-1$ at the wrap carry no correction. Each single step uses one $X$ and an interval point. For the main terms, $3X_i-X_{[i-1]}$ has a representative of absolute value at most $q_N+11$. Split it into two integers differing by at most one. Both lie in the interior of the interval, where each point has a substitution using itself and its two neighbors.

The seed is therefore balanced. [Counting](Second/Cyclic.lean#L271) the main terms, paths and interval gives

$$
|S|\le N+a+161\le T+\sqrt T+3T^{1/4}+160
$$

for the chosen plan. The upper bound follows from $2|S+S|\le |S|(|S|+1)$.

## Sharpness within the cyclic family

**[Theorem](Second/Sharp.lean#L102) (proved in Lean).** For every plan at $N=\lfloor T\rfloor-3$, the actual sumset satisfies

$$
|S+S|-T^2/2\ge T^{3/2}-18T.
$$

**Proof.** Represent a main term by the directed edge $i\to[i+a]$, a negative term by $0\to y_i$ and a positive term by $w_i\to0$. Here $q_0=p$. These are $N+a$ distinct edges. Ignore the interval and count ordered pairs of edges with four distinct vertices.

Place digit $+1$ at the two sources and $-1$ at the two targets, with weight $3^{N-i}$ at vertex $i$. For a pair of integer value $v$ and signed code $c$, the [rounding estimate](Second/Digits.lean#L173) gives $|3^Nv-pc|\le6\cdot3^N$. For two pairs with $v-v'=zp$ we have

$$
p\,|3^Nz-(c-c')|\le12\cdot3^N<p.
$$

Thus $c\equiv c'\pmod{3^N}$. Reading from the units recovers the signs at every positive index. The numbers of sources and targets determine the sign at zero. Two different matchings of the same sources and targets would require all four edges of a rectangle. The [edge argument](Second/Edges.lean#L159) excludes this since the edges away from zero form a permutation. Each counted sum thus comes from at most two ordered pairs.

At most four edges meet any nonzero vertex. At most $8(N+a)$ ordered pairs share such a vertex and at most $a^2$ share zero. Consequently

$$
2|S+S|\ge (N+a)^2-8(N+a)-a^2=N^2+2Na-8(N+a).
$$

[Multiplying the two path equations](Second/One.lean#L31) by $l$ and $k$ respectively and adding gives $(k+l)N\le4kla$. Hence $N\le4kl\le a^2$. Thus $\sqrt T\le a+1$ since $T<N+4$ and $a\ge5$. Substitution into the count gives the result.

**Consequence.** Let $M(p)$ be the minimum of $|S+S|$ over these plans. For $\lfloor T\rfloor\ge160003$,

$$
1-\frac{18}{\sqrt T}\le\frac{M(p)-T^2/2}{T^{3/2}}
\le 1+3T^{-1/4}+163T^{-1/2}.
$$

Both ends tend to one. This proves sharpness within the family even after accounting for repeated sums. The unrestricted minimum can be smaller.

## Effective lower bound

**[Theorem](Second/Lower/Remainder.lean#L112) (proved in Lean).** For $n>0$ put $\ell(n)=\lfloor\log_2 n\rfloor$ and set $\ell(0)=0$. Define

$$
H=\left\lfloor\frac{\ell(\lfloor(\ln p/875966)^2\rfloor)}{400}\right\rfloor,
\qquad K=\ell(\ell(H)),\qquad b=\max(0,K-1552).
$$

If $b\ge5000$, then

$$
D\ge-600000\,\frac{b}{2^b}T^2.
$$

The same rate works in the [effective inverse theorem](INVERSE.md#effective-bounds). The index tends to infinity and the rate tends to zero. The [joint statement](Second.lean#L39) pairs this lower bound with the earlier cyclic upper bound for all sufficiently large primes.

**Proof idea.** The descent in the inverse theorem tests multiples up to $6^h$ at depth $h$. After packing nearby points it must represent errors using marks of the form $x/j$ for $1\le j\le6^h$. Keeping a copy of the alphabet for each divisor costs a factor of up to $6^h$ in the bound for its size at each restart.

Instead set $F=(6^h)!$. Since $6^h<p$, every factor is a unit modulo $p$. Write $x/j$ as a sum of $F/j$ copies of $x/F$. Padding with zeros converts a signed word of length $r$ to one of length $rF$ over a [single rescaled alphabet](Second/Lower/Clearing.lean#L69). The number of marks does not increase. The cost in the base-two logarithm of one plus the word length is at most $\log_2 F\le3h6^h$.

The [descent](Second/Lower/Descent.lean#L131) applies this change to the entire cover. For an input of size $n$, put $t=\lfloor\ell(n)/400\rfloor$. The [parameters](Second/Lower/Powers.lean) use $h=2^{b+1024}$ and at most $2^{b+1536}$ reductions. At step $i$ the [reserve](Second/Lower/Reserves.lean) bounds the number of marks by $M_i2^{200t}/t^5$ and the base-two logarithm of one plus the radius by $M_it^4$, where

$$
M_i=2^{500(i+1)+10h}.
$$

The initial allowance covers the common denominator. The growth factor per step is independent of $h$. The [preliminary compression](Second/Lower/Compression.lean) can use precision 64 in the unbalanced case while the [final count](Second/Lower/Accounting.lean) retains precision $b$.

**Comparison.** The [earlier index](Stability/Remainder.lean) was $\lfloor\max(0,K-10)/90\rfloor$. The threshold on $K$ drops from $450010$ to $6552$, still requiring $H\ge2^{2^{6552}}$. Since $H\asymp\log T$ and $2^K\asymp\log\log T$, the relative error allowance improves from order $\log\log\log T/(\log\log T)^{1/90}$ to order $\log\log\log T/\log\log T$. The absolute allowance still exceeds $T^{2-\varepsilon}$ eventually for each fixed $\varepsilon>0$.

## The rigid core

**[Theorem](Second/Barrier.lean#L68) (proved in Lean).** Suppose $p\ge243$, $T\ge256$ and $\delta T\ge64\sqrt T$. There is an admissible $A=S+S$ with a weakly ternary-balanced seed $S$ and a subset $C\subseteq A$ such that

$$
\begin{aligned}
|A|&\le(1/2+\delta)T^2,\qquad T-4\le |C|\le T,\qquad C+C\subseteq A,\\
\sqrt2\,T^{3/2}-41T&\le |A\setminus(C+C)|\le12T^{3/2}.
\end{aligned}
$$

The [approximate ternary relations](INVERSE.md#ternary-relations) hold [with $X=W=C$ and translation zero](Second/Barrier.lean#L141). Yet every solution of $3x=u+v+w$ in $C$ has $x=u=v=w$.

**Construction and proof.** Put $M=\lfloor T\rfloor-2$. For the [two-gap seed](Second/Jump.lean) choose $a\ge1$ by the [stride bound](Second/Upper.lean#L66), set $s=2a+1$ and $r=M\bmod s$, and take

$$
R_i=q_i-q_{i+a}+\mathbf1_{i\equiv r+a\pmod s}D_{i+a}.
$$

Use all $R_i$ for $0\le i\le M$, the terms $-q_j$ for $0\le j\le a$ or $j=r+us$ with $0\le u\le\lfloor M/s\rfloor$, and the interval $[-q_M,R_M]$. The key identity is $-q_j+R_j+R_{j+a}=3(-q_{j+s})$ when $j\equiv r\pmod s$. Take $C=\{R_2,\ldots,R_M\}$. Since $0\in S$ and $C\subseteq S$, both $C$ and $C+C$ lie in $A$. The [family lower bound](Second/Counting.lean#L288) gives $|A|-T^2/2\ge\sqrt2\,T^{3/2}-40T$ by recovering both terms of sums with separated indices. Subtracting the upper bound $T(T+1)/2$ for $|C+C|$ gives the stated lower estimate. The upper estimate counts pairs using at least one element of $S\setminus C$.

**[Rigidity](Second/Rigid.lean#L95).** The integers $R_2,\ldots,R_M$ decrease strictly and lie in $[6,p/3)$, so triple equalities lift to the integers. If a summand exceeds $R_i$, it is at least $R_{i-1}\ge3R_i-8$. The other two contribute at least 12. Thus all three summands must equal $R_i$. Appending $x$ to $2x=u+v$ also rules out nonconstant three-term progressions.

**[Approximate balance](Second/Rigid.lean#L153).** Use three copies of $R_M$ at index 2 and $R_{i-1},R_M,R_M$ at every later index. With $B=\{1,3R_2-3R_M\}$, every discrepancy belongs to the 70-fold sum of $\{0\}\cup B\cup(-B)$. These two generators satisfy the required volume estimate with $L=10$ and $k=M+3$.

**Scope.** Taking $\delta=64/\sqrt T$ gives near-minimizers as $T$ grows. Charging a fixed positive multiple of $T$ outside points for each failed substitution on this core would require order $T^2$ points, contradicting the upper estimate. The [incidence bound](Second/Charge.lean#L82) requires additional hypotheses on the available representations and their multiplicities. It remains possible that $A$ has a different core with exact balance. We make no claim that $A$ is minimal.

## Finite constructions

**[Upper bounds](Second/Finite.lean) (proved in Lean).** In each row $S$ is weakly ternary-balanced and $A=S+S$ is admissible. The last column gives an upper bound on $m(p)$.

| $p$ | $S$ | Size of $A$ |
|---:|---|---:|
| 421 | 0, 1, 4, 10, 31, 94, 281, 416 | 35 |
| 463 | 0, 1, 4, 12, 36, 103, 309, 458 | 36 |
| 467 | 0, 1, 4, 12, 36, 104, 312, 462 | 36 |
| 491 | 0, 4, 12, 36, 109, 328, 485, 490 | 35 |

**[Finite counterexample](Second/Finite.lean#L55) (proved in Lean).** At $p=7$ the square of $\{0,1,2\}$ attains $m(7)=5$. No weakly ternary-balanced seed has a square of size five.

## Open question

Is $m(p)$ eventually above $T^2/2$, eventually below it, or neither? The lower bound of order $T\log T$ uses the two-column layout. For the unrestricted minimum, both the order and the eventual sign of $D$ remain open.
