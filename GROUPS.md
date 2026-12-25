# Sets with no unique sums in finite groups

Let $G$ be a finite abelian group of order $N$. Write $m(G)$ for the least size of a set $A\subseteq G$ with at least two elements in which every sum in $A+A$ has at least two distinct unordered representations. I allow doubles. Swapping the two summands gives the same representation.

I assume $N\ge 3$. Then [the whole group works](Groups/Basic.lean#L43). In orders one and two [no set works](Groups/Local.lean#L164), and the [natural infimum in Lean](SpotProgram/Statement.lean#L23) is zero.

**Theorem (proved in Lean).** Write $p=p(G)$ for the least odd prime divisor of $N$ when one exists. As $p$ tends to infinity,

$$
\begin{aligned}
m(G)&\sim \tfrac12(\log_3 p)^2 &&\text{if }N\text{ is odd},\\
m(G)&\sim 2\log_2 p &&\text{if }N\equiv 2\pmod 4.
\end{aligned}
$$

If $4\mid N$, the answer is exactly four unless $3\mid N$, when it is three. In fact $m(G)=3$ if and only if $3\mid N$, whatever the parity of $N$.

Both limits are [uniform](Groups/Statements.lean#L17). Given $\varepsilon>0$, one threshold on $p$ puts the two ratios $m(G)/(\log_3 p)^2$ and $m(G)/\log_2 p$ within $\varepsilon$ of $1/2$ and $2$ in their respective cases. The rank, exponent and other prime factors are unrestricted.

Write $C_t=\mathbb Z/t\mathbb Z$ and $E=\exp G$. A largest cyclic subgroup of $G$ has order $E$. In both limits, for all sufficiently large $p$, I get the exact equality

$$
m(G)=m(C_E).
$$

For example, $m(C_p^r)=m(C_p)$ for every sufficiently large prime $p$, at once for all $r\ge 1$. For $1\le a\le b$ the same threshold gives $m(C_{p^a}\times C_{p^b})=m(C_{p^b})$.

The Lean names below are in `Green27.Groups` unless I give the full name. The proofs are [`abelian`](Groups/Abelian.lean#L38), [`twice_odd`](Groups/TwiceOdd.lean#L101), [`small_orders`](Groups/DoubleCover.lean#L148) and [`cyclic_form`](Groups/Cyclic.lean#L233).

In odd order [Bedert](https://doi.org/10.1007/s00493-023-00069-w) proved $m(G)\ll(\log p(G))^2$. His argument passes to a subgroup of order $p(G)$ and applies whenever $N$ has an odd prime divisor. For $m(p)=m(C_p)$, [Cao and Yuan](https://arxiv.org/abs/2608.06728) proved the upper bound with leading constant $1/2$ in base three. [Li](https://doi.org/10.5281/zenodo.25440649) proved quadratic order in the logarithm for odd abelian groups and found the leading constant for sumsets of weakly ternary-balanced sets. The [prime case](GREEN27.md) gives the matching lower bound for all sets with no unique sums in $C_p$.

## Odd order

A copy of $C_p$ in $G$ gives $m(G)\le m(p)$ by [`subgroup_upper`](Groups/Abelian.lean#L15). I can use the [prime construction](GREEN27.md#the-upper-bound) inside it. The construction takes all sums of two elements of a set of size $(1+o(1))\log_3 p$. Counting unordered pairs gives the factor $1/2$.

For the lower bound I work in $G$. A map to $C_p$ can send two different pairs to the same pair. For instance, every homomorphism from $C_{p^2}$ to $C_p$ kills the subgroup of order $p$.

Here are the two places where the group matters in the [lower bound](GREEN27.md#the-lower-bound).

* Suppose $U,V$ are nonempty and every sum from $U\times V$ has a second representation in that rectangle with a different left entry. Write $aU$ for the $a$-fold sumset. If $a>0$ and $|aU|<\binom{a+b}{a}$, the [Hankel argument](SpotProgram/HankelBound.lean#L23) puts a translate of a nontrivial cyclic subgroup in $aU+bV$. Its size is at least $p$. In the [initial cover](Staircase/BitCover.lean#L45) I bound the number of possible error sums strictly below $p$ before using this fact. A set of size $p$ need not fill $G$.
* To [separate the letters](HFold/Separate.lean#L31) in the cover I divide by small positive integers $j<p$. Each is coprime to $N$, so multiplication by $j$ is a permutation of $G$.

The rest of the count follows the prime proof. The cover writes each of the $n=|A|$ points as a pair of letters up to a small error. The occupied pairs form a graph. In the dense case I need at most $\sqrt{2n}+o(\sqrt n)$ letters and can use ternary digits apart from a small exceptional set. In the sparse case I keep the neighbors of a vertex of minimum degree. A letter that needs more digits forces more occupied pairs. The [degree count](HFold/Certificate.lean#L125) bounds the total digit cost. In either case the [count of sums](HFold/Certificate.lean#L69) gives

$$
\log p\le (\sqrt{2n}+o(\sqrt n))\log 3.
$$

[`lower_all`](Groups/Abelian.lean#L24) gives the bound for each $A$ before I take the minimum.

## One factor of two

Suppose $N=2s$ with $s$ odd. Divide out the subgroup $\{0,t\}$ of order two and call the quotient $H$. Write $f$ for the quotient map. Call a nonempty set $S$ balanced if each $x\in S$ has a rule $2x=y+z$ with $y,z\in S$ and $y\ne x$.

If $A$ has no unique sums then $S=f(A)$ is balanced. In a fiber with just one point of $A$, take its double. In a fiber with two points, take their mixed sum. Either sum has only one unordered representation inside the fiber. The other representation gives the rule in $H$. This is [`TwoSheet.project`](Groups/DoubleCover.lean#L55).

Conversely, the full inverse image of a balanced set works. For $f(a)\ne f(b)$ use $(a+t)+(b-t)$. For equal images lift a different midpoint pair, choosing the second lift to give the required sum. This is [`TwoSheet.lift`](Groups/DoubleCover.lean#L78).

### The upper bound

[Nedev](https://doi.org/10.1090/S0025-5718-09-02237-6) gives balanced sets of size $(1+o(1))\log_2 p$ in $C_p$. I give a binary construction in Lean, put the set in a copy of $C_p$ in $H$ and take both lifts of each point.

Put $L=\lfloor\log_2 p\rfloor-4$, choose $k\ge 2$ and write $Q_i=\lfloor p/2^i\rfloor$. The main list consists of the residues

$$
X_i=Q_i-2Q_{i+k},\qquad 0\le i\le L.
$$

Twice a term minus the preceding term lies between $-2$ and $2$. I include a short interval around zero for these corrections. The point of the offset is that for $Y_i=-Q_i$ I have $2Y_{i+k}=Y_i+X_i$ exactly. So after the first $k$ terms of the $Y$ list I need only every $k$th term ending at $Y_L$. The list $-2Q_0,\ldots,-2Q_k$ joins zero to $X_0$ modulo $p$. The interval from $Y_L$ to $X_L$ closes the lists. Its interior points use their two neighbors.

[`Binary.seed_balanced`](Groups/Binary.lean#L169) checks the rules. The [size bound](Groups/Binary.lean#L156) is $L+2k+\lfloor L/k\rfloor+66$. Take $k$ of order $\sqrt L$. Lifting gives [the upper bound](Groups/Asymptotic.lean#L81) with coefficient two.

### Why the lower bound also has a factor of two

By [Bedert's bound](https://arxiv.org/abs/2303.15134) for balanced sets, $|S|\ge 1+\log_2 p$. I give a [proof below](#ordered-products). A set could have many fibers with just one point. I count points in slightly larger pieces.

Translate $A$ to contain zero. Fix a positive integer $d$ and put $b=\lfloor n/d\rfloor+1$. I [cover](Groups/Packing.lean#L28) $S$ by translates $x+F$ with centers $x\in V\subseteq S$. The errors in $F$ are short signed sums of $O_d(\sqrt n)$ marked elements. If too many centers are close after adding more marks, I can pack the translates more tightly and save at least $b$ centers. This can happen fewer than $d$ times.

At the end, take the centers $x$ for which $x-y\notin 4F$ for every other center $y$. Their translates are disjoint. Suppose two of these translates each account for just one original point of $A$. A second representation of the sum of those points [must leave the two pieces](Groups/Packing.lean#L123), even allowing a swap. This gives a relation between their centers and two other centers, up to an error in $4F$.

The [selection lemma](SpotProgram/Readiness.lean#L19) uses $O(\sqrt n)$ more marks to give at least seven eighths of the singleton centers a close neighbor. The stopping condition bounds these and the centers already close to others. Each remaining isolated piece accounts for at least two points. This gives the bound in [`Packing.half`](Groups/Packing.lean#L142).

$$
2|V|\le n+10b.
$$

Balance gives $|(n+1)S|\ge p$ by the [orbit bound](Groups/Nilpotent.lean#L38). Unless the errors alone already give the required bound, no single piece of $S$ can be balanced. Its long sumset would be too small. A midpoint rule leaving the piece gives a [rule for its center](Groups/Count.lean#L20) up to an error in $4F$. I use these rules to reduce sums to one binary digit per center, with extra terms for errors and for the places where I stop the substitutions.

[`Packing.count`](Groups/Count.lean#L99) counts those terms. For $d=2^a$ with $a\ge 1$ fixed and $p$ sufficiently large, [`Packing.bit_estimate`](Groups/TwiceOdd.lean#L32) gives

$$
\log_2 p\le \frac n2+\frac{140a}{2^a}n.
$$

I choose $a$ for the desired accuracy, then take $p$ large. This gives [`binary_lower_all`](Groups/TwiceOdd.lean#L73).

## Three or four points

By cancellation a different pair for $a+b$ avoids both $a$ and $b$. Two points cannot work. With three points each mixed sum must be twice the remaining point. Subtract two such equations. A nonzero difference is killed by three. Conversely a subgroup of order three works whenever one exists.

If $4\mid N$, the quotient by a subgroup of order two still has even order. It contains a subgroup of order two, which is balanced. Its full inverse image has four points. This [proof](Groups/DoubleCover.lean#L148) also covers $C_2\times C_2$.

## A largest cyclic subgroup

Let $K\subseteq G$ be cyclic of order $E$. I show that $m(G)=m(K)$ as soon as $m(G)^2<p$ in either growing case. The prime upper bound makes this true for all sufficiently large $p$.

Take a smallest $A$ and put $D=A-A$. I want a homomorphism to $C_E$ which kills no nonzero difference in $D$. Each individual difference can be [separated from zero](Groups/Cyclic.lean#L32) by projection onto a cyclic factor followed by an embedding into $C_E$.

Write $N=es$ with $e=1$ or $2$ and $s$ odd. Start with $f(x)=sx$ in $K$, identified with $C_E$. This works because the index of $K$ divides $s$. It keeps every nonzero point killed by $e$ away from zero.

For the next difference $x$ with $ex\ne 0$, choose $u$ with $u(ex)\ne 0$. Put $g=eu$ and try the maps

$$
f+jg,\qquad 0\le j<p.
$$

Each nonzero value of $g$ has order dividing $s$, hence at least $p$. Each difference already separated, and the new one, rules out at most one $j$. Since $|D|\le m(G)^2<p$, some choice works. This is [`separate_many`](Groups/Cyclic.lean#L129).

The resulting map is injective on $A$. Both pairs for every sum survive and stay distinct. This gives $m(K)\le m(G)$. Inclusion gives the reverse inequality. [`cyclic_small`](Groups/Cyclic.lean#L164) allows any coprime factorization $N=es$ with $e\mid E$ and $m(G)^2$ smaller than the least prime divisor of $s$.

### A finite test for small primes

For $k\ge 1$ put $t=2^{k-1}$. Then $m(G)\le k$ if and only if some subgroup $H$ satisfies

$$
3\le |H|\le\binom{k+t}{t},\qquad m(H)\le k.
$$

Take a smallest $A$ of size at most $k$ and translate it to contain zero. For any sum of $2^j$ terms of $A$, [the possible first terms](Groups/Local.lean#L38) either exhaust $A$ or number at least $j+1$. To see this, split the sum in half. If the number fails to grow, the two halves and the whole sum have the same proper set of first terms. Any two of them can start the two halves. Replacing their sum gives another pair in that same set. This contradicts minimality.

Thus every sum in $tA$ can start with zero. Replacing zero by any element of $A$ shows that $A$ lies in the translation stabilizer of $tA$. Since $0\in tA$, the stabilizer has size at most $|tA|$. Counting multisets gives the bound in [`local_law`](Groups/Local.lean#L145).

## Ordered products

Now let $G$ be any nontrivial finite group. Write $q$ for the least prime divisor of $|G|$. Thus $q=2$ in even order. Let $M(G)$ be the minimum size of a set $A$ of at least two elements such that each product in $AA$ occurs at least twice among the **ordered** pairs in $A\times A$. I use [`orderedMin` and `Repeated`](Groups/Statements.lean#L31).

I get $M(G)=2$ exactly in even order. For every nontrivial finite group the bounds are

$$
\tfrac12\log_2 q\le M(G)\le 2\lfloor\log_2 q\rfloor+1.
$$

Uniformly as $q\to\infty$, the upper bound improves to $(1+o(1))\log_2 q$. For nilpotent groups $M(G)\sim\log_2 q$. The general lower bound uses Feit–Thompson. The nilpotent case and both upper bounds are independent of it.

**Two points.** An involution $t$ gives $\{1,t\}$. Conversely, two distinct points $a,b$ would need $a^2=b^2$. In odd order the squaring map is bijective. This proves [`involution`](Groups/Products.lean#L40). In particular the answer is two for dihedral groups of order $2n$ and for symmetric groups on at least two letters.

**Upper bounds.** Inside a cyclic subgroup of order $q$, swapping distinct entries gives another ordered pair. Only the squares need a rule. Zero and the signed residues $\pm\lfloor q/2^i\rfloor$ for $1\le i\le\lfloor\log_2 q\rfloor$ give [`product_upper`](Groups/Binary.lean#L261). The longer binary construction gives [`ordered_upper_asymptotic`](Groups/Asymptotic.lean#L58).

**Solvable groups.** Allow two nonempty sets $A,B$ and suppose every product in $AB$ repeats. Project to the abelianization. If all products still repeat, keep the images. Otherwise take the two fibers over a uniquely represented product. Every alternative stays in those fibers in that order. Write the factors as $ax$ and $yb$. Cancelling $a$ and $b$ gives a smaller problem in the commutator subgroup, which is proper by solvability.

By induction [`rectangle_reduction`](Groups/Products.lean#L134) gives two sets $U,V$ in an abelian group of order dividing $|G|$. Neither size increased. Put $a=|A|$ and $b=|B|$. Shrink the rectangle so its left side is minimal subject to repetition. In additive notation the orbit bound gives $q\le |U+aV|$. By [saturation](SpotProgram/Hankel.lean#L168) every sum there can start with the same fixed element of $U$. Counting multisets gives the bound in [`solvable_binomial`](Groups/Products.lean#L187).

$$
q\le\binom{a+b}{a}.
$$

**Where Feit–Thompson enters.** Taking $A=B$ gives $q\le 2^{2M(G)}$ for solvable groups. Even order is immediate since $q=2$. For arbitrary odd order I use the [odd order theorem](https://msp.org/pjm/1963/13-3/pjm-v13-n3-p01-s.pdf) to get solvability. In Lean [`ordered_lower`](Groups/Products.lean#L206) takes this implication as an [explicit hypothesis](Groups/Statements.lean#L64). So does [`simple`](Groups/Products.lean#L81), which gives $M(G)=2$ for nonabelian finite simple groups. I do not prove Feit–Thompson here.

**Nilpotent groups.** For a nonempty $A$, [`nilpotent_squares`](Groups/Nilpotent.lean#L119) needs only a second representation of each square. It gives

$$
q\le 2^{|A|-1}.
$$

Pass to the quotient by the center. If the square condition survives, use induction. Otherwise all replacements for squares in one fiber stay there. Translate that fiber into the center. This works because $(ax)(ay)=a^2xy$ for central $x,y$.

In the abelian case take a smallest nonempty balanced set $V$ and translate it to contain zero. Draw arrows from each point to the outputs of its midpoint rules. Every point can reach zero, since the points that cannot would form a smaller balanced set. Choose a rule at each nonzero point with one output a step closer to zero. Give a point at distance $j$ weight $7^{-j}$. Replacing two copies by the outputs increases total weight. At fixed length there are only finitely many words, so the process stops. Each nonzero point now occurs at most once. The orbit bound and this count give

$$
q\le |(1+|V|)V|\le 2^{|V|-1}.
$$

This proves [`binary_lower`](Groups/Nilpotent.lean#L45) and gives [`nilpotent_law`](Groups/Asymptotic.lean#L69) together with the upper bound. These bounds leave the leading constant undetermined for general odd order.

## Verification

```sh
lake build Groups
lake env leanchecker -v Groups
```
