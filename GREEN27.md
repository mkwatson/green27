# The minimum size of a set with no unique sums

Mark Watson

24 December 2026

**Abstract.** Let $p$ run through the primes. The smallest nonempty subset of $\mathbb F_p$ in which every sum has two different unordered representations has size asymptotic to $\tfrac12(\log_3 p)^2$. The upper bound was known. For the lower bound we cover the set by sums of two letters, allowing errors of small total cost. A rank argument permits exchanges between whole fibres of the cover. The graph of occupied pairs then determines how many copies of a letter suffice for a substitution. Counting the resulting sums gives the leading constant.

## 1. Introduction

A representation of $z$ in $A+A$ is an unordered pair $\{a,b\}$ with $a,b\in A$ and $a+b=z$. We allow $a=b$. Say that $A$ has *no unique sums* if each $z\in A+A$ has at least two representations. For an odd prime $p$, write $m(p)$ for the least size of such an $A\subseteq\mathbb F_p$ with at least two elements.

**Theorem 1.** As $p$ tends to infinity through primes,
$$
                 m(p)\sim\frac12(\log_3 p)^2.
$$
In particular, for every $\delta>0$ and all sufficiently large primes, every qualifying set has at least $(1/2-\delta)(\log_3 p)^2$ elements.

The minimum exists. In the whole field, given $a+b$, choose $c$ different from both and use $c+(a+b-c)$. At $p=2$ the only candidate has a unique representation of $1$. The real infimum used in the formal statement is then zero by convention. This one value has no bearing on the limit.

### Earlier results

Straus [1] studied the corresponding question for differences. Bedert [2] traces the question for sums to Kopparty in 2017. It appears as Problem 27 in Green's list [3]. Bedert proved $m(p)/\log p\to\infty$ and $m(p)\ll (\log p)^2$. Cao and Yuan [4, Theorems 1.1 and 1.3] obtained a lower bound of order $\log p\log\log p$ and the upper bound $(1/2+o(1))(\log_3 p)^2$.

He [5] obtained a lower bound of order $(\log p/\log\log p)^2$. The first version of Hou and Yang [6] gives a bound of this order and sharpens the error term in the upper estimate. The authors withdrew that preprint in December 2026. Li [7, Theorem 1.1] proved $m(p)\asymp(\log p)^2$. See also [8, 9] for proofs of the order of growth. Li's Corollary 8.2 gives the leading coefficient $1/2$ for the restricted minimum over sums $B+B$ with $B$ weakly ternary-balanced.

The question on Green's list admits an answer up to absolute factors. The electronic formulation [10] asks for an asymptotic equivalent. We are not aware of an earlier proof of the matching lower bound with coefficient $1/2$ for arbitrary sets. Our upper bound uses Li's construction. In the lower bound the problem is to recover enough of the structure of a sumset starting with no hypothesis on the shape of $A$.

Here is why the graph in the proof matters. If all unordered pairs from a set of $d$ letters occurred and gave distinct points, we would have $d\le\sqrt{2|A|}$. A rule replacing three copies of any letter by another triple would suggest at most $3^d$ sums after reduction. In a sparse graph there may be more letters. We retain essentially the neighbours of a single vertex, and use shorter rules for many of them. We count the edges forced by the letters that need longer rules. The same bound on the number of sums survives.

There are two difficulties with this outline. A single point of $A$ may be close to many pair sums, and different points may be close to the same pair sum. Sections 2 to 5 construct a cover in which one can control both kinds of multiplicity. Section 6 removes letters that occur too seldom. Section 7 assigns a substitution to almost every remaining letter we need. Finally, a substitution can put back a letter that has already been removed. Section 8 shows how to stop these cycles at a negligible cost and how to count differences without paying twice for the substitutions.

### The upper bound

**Lemma 2.** For $T=\log_3 p$ there is a set $C$ of size at most $T+O(\sqrt T)$ such that $C+C$ has no unique sums.

Take $N=\lfloor T\rfloor-2$ and $k=1+\lfloor\sqrt N\rfloor$, with $p$ sufficiently large. Write
$$
 q_i=\lfloor p/3^i\rfloor,\qquad Y_i=-q_i,\qquad R_i=q_i-q_{i+k-1}.
$$
Reduce the following integers modulo $p$ to form $C$.

* Take $R_0,\ldots,R_N$.
* Take $Y_i$ for $0\le i<k$ and for $0\le i\le N$ with $i\equiv N\pmod k$.
* Take the integer interval $[Y_N,R_N]$.

Since $9\le q_N\le26$, the interval contains $[-9,6]$ and has bounded size. The asserted count follows.

For every $x\in C$ we can write $3x=u+v+w$ in $C$ with $u$ avoiding $x$ and any one prescribed residue. An interior point of the interval uses $x-1,x,x+1$. For the initial $Y_i$ start with $Y_0=0$ in the field. For the $R_i$ start with $R_0=Y_{k-1}$. Each subsequent term in either string has three times its value equal to the preceding term plus an integer $e$ with $|e|\le2$, since $q_i-3q_{i+1}\in\{0,1,2\}$. Split $e$ as $u+(e-u)$ with $u$ chosen from $-1,0,1$.

For a jump use $3Y_{j+k}=Y_j+R_j+e$ with $0\le e\le2$. The letters $Y_j$ and $e$ both differ from $Y_{j+k}$, since $9\le q_{j+k}<q_j\le p$ and $q_{j+k}\le p/9$. If they coincide modulo $p$, replace both by $e-1,e+1$. Thus we again have two choices. The strings include both endpoints of the interval.

Given $(a+b)+(c+d)$ with letters in $C$, try both other pairings. If neither changes the unordered pair of sums then both $b=c\text{ or }a=d$ and $b=d\text{ or }a=c$ hold, so three letters agree. Write the sum as $2x+(x+y)$. Choose the triple above with $u\ne x,2x-y$. Then $(u+y)+(v+w)$ gives a different representation. This proves the lemma and
$$
             m(p)\le |C+C|\le\binom{|C|+1}{2}
                    \le \tfrac12 T^2+O(T^{3/2}).
$$

### The lower bound

Throughout the proof $\log$ denotes the natural logarithm. Suppose that the lower bound fails. We can then find sets $A$ with no unique sums along a sequence of increasing primes such that, for $n=|A|$, $s=\sqrt n$ and $c=\sqrt2\log 3$,
$$
                 \log p\ge (c+\epsilon)s,\qquad \epsilon>0.
\tag{1}
$$
Here $s\to\infty$. Indeed, if $p>4^n$, two of the $p$ multiples of the vector listing $A$ land in the same box when each coordinate of $[0,p)$ is divided into four equal parts. Their difference dilates $A$ into $(-p/4,p/4)$, where the double of the largest element is unique. We pass to subsequences as needed. In particular, when a nonnegative quantity is $O(s)$ we may take its ratio to $s$ to have a limit.

## 2. Covers and the Hankel argument

For a set $P$ of *marks* put $B_r(P)=r(\{0\}\cup P\cup(-P))$, where $rD$ means the $r$-fold sumset, with $0D=\{0\}$. Call such an error ball cheap if
$$
 |P|\le s/(\log s)^{5-o(1)},\qquad \log(2+r)=O((\log s)^4).
$$
Every polynomial dilate has logarithmic size $o(s)$, by bounding each coefficient separately. We can combine finitely many cheap errors by taking the union of the marks and adding the radii. Section 3 will give the initial cover
$$
       A\subseteq V+V+E,\quad 0\in V,\quad |V|=O(s\log^{100}s)
\tag{2}
$$
with cheap $E$. More generally, if $A\subseteq R+F$, call $u\in R$ a name and $A\cap(u+F)$ its fibre. An occupied name has nonempty fibre. Fibres need not be disjoint.

### Why an exchange must leave a pair of fibres

Call a nonempty rectangle $U\times T$ closed if for each $(a,b)$ in it there is $(a',b')$ in it with $a+b=a'+b'$ and $a'\ne a$.

**Lemma 3 (Hankel bound).** If $U\times T$ is closed in $\mathbb F_p$ and $k\ge1$, then
$$
          |kU|\ge\binom{2k}{k}\quad\text{or}\quad kU+kT=\mathbb F_p .
$$

*Proof.* Shrink the rectangle, preserving closure and minimizing the size of the first side. It suffices to work with this smaller rectangle, still denoted $U\times T$. Fix $u\in U$. For nonnegative $i,j$ take a function $f$ on the field, nonzero somewhere on $iU+jT$ and zero on $u+(i-1)U+jT$ if $i>0$. The matrix
$$
                (f(x+y))_{x\in iU,\ y\in jT}
$$
has a nonsingular minor of order $\binom{i+j}{i}$. We prove this by induction. On the axes one nonzero entry suffices.

For $i,j>0$ let $X$ and $Y$ be the possible first letters on the two sides of a sum where $f$ is nonzero. Both are nonempty and $u\notin X$. By minimality some $(a,b)\in X\times Y$ has no changed representation there. Hence $f$ vanishes throughout
$$
                   a+b+(i-1)U+(j-1)T.
$$
Indeed a nonzero value would make the alternative for $(a,b)$ in the closed rectangle a pair of possible first letters. Apply induction to $f(a+\cdot)$ at $(i-1,j)$ and $f(b+\cdot)$ at $(i,j-1)$. Both inherit the vanishing condition at $u$. Translate the rows of the first minor by $a$ and the columns of the second by $b$. The block joining those rows to those columns is zero. Thus the combined determinant is the product of the two nonzero determinants, and Pascal's identity gives the order claimed. This also precludes any repeated rows or columns in the combination.

If $|kU|<\binom{2k}{k}$, the indicator of any point of $kU+kT$ missing from $u+(k-1)U+kT$ would give too many independent rows. So every point can be written with the first letter $u$. Replace it by some $u'\in U\setminus\{u\}$, which exists by closure. The sumset is stable under translation by $u'-u$, which generates the field additively. This proves the lemma.

For $U,T\subseteq A$ an *exit* is a sum in $U+T$ with a representation in $A$ outside $U\times T$ in both orders. Without an exit the rectangle is closed, since we can orient a different unordered representation inside it. Take $k=\lceil8s\rceil$. Since $\binom{2k}{k}\ge4^k/(2k+1)$, Lemma 3 and (1) exclude a closed rectangle whose sides are in translates of a common symmetric $F\ni0$ whenever
$$
              \log|2kF|\le(c+\epsilon')s,\qquad
              0\le\epsilon'<\min(\epsilon,1).
\tag{3}
$$
In particular this excludes $A\subseteq a+F$ by taking both sides equal to $A$.

**Lemma 4 (projection).** In a cover with cheap error $E$ the following two exchanges are available.

* Given occupied $u,v$, there are occupied $a,b$ with $u+v-a-b\in4E$ and $\{a,b\}\ne\{u,v\}$.
* Given $x\in A$ and occupied $t$, there are occupied $a,b$, both different from $t$, with $x+t-a-b\in(2n+3)E$.

*Proof.* Use an exit from the two fibres in the first assertion and project its outputs to any covering names. Reproducing the input pair would leave the outputs inside the rectangle in some order. For the second assertion take $T$ to be the fibre of $t$ and take $U=A\cap(x+jE)$ unchanged on replacing $j$ by $j+2$. Some even $0\le j\le2n$ works by counting strict increases. These sides have an exit by (3) with $F=(2n+2)E$. An output in $T$ would put its companion in $U$ by stability. Projecting both outputs proves the bound. In both assertions the outputs are occupied at the original radius.

### Packing and compression

A name is paired at $F$ if some different name differs from it by an element of $F$. A maximal family separated at $2F$ covers the names with error $2F$. If $b$ names were paired it saves at least $b/2$ names. Indeed the $F$-neighbourhoods of retained names are disjoint and each retained paired name accounts for at least one discarded name.

**Lemma 5 (relative compression).** Suppose $A\subseteq R+E+B_1(W)$ with cheap $E$ and $M=|R|\le s^{1.95}$. Each of the following is impossible under (1).

1. $W=\varnothing$.
2. $w=|W|=o(s)$ and $Mw=O(s^2)$.
3. $M=O(s)$ and for every fixed $K>0$,
$$
       \log |B_{\lceil Ks\rceil}(W)|\le (c+o(1))s .
\tag{4}
$$

*Proof.* At a given stage write $F$ for the current error and discard unoccupied names. If two fibres have no exit, stop. Otherwise the first projection in Lemma 4 works with $F$ by the same argument. Let $B$ consist of the names isolated at $4F$. For $i,j\in B$ orient the two outputs as $a,b$ with $a\notin\{i,j\}$. A changed pair using only those names would give $i-j\in4F$ for $i\ne j$. Say a name is paid by $D$ if paired at $4F+B_2(D)$. Marking $b,i$ pays $j$ via $a$, and marking $b,j$ pays $i$.

Here is the selection argument. Let $m$ be the current number of names, $r=\lceil\sqrt m\rceil$ and $q=|B|$. If $q=0$ take no marks. Otherwise let $L_i(D)$ be the names whose addition to $D$ pays $i$. Choose a subset $D$ of the names maximizing
$$
 \sum_{i\in B}\left(\min(r,|L_i(D)|)+r\,\mathbf1_{\{i\text{ paid}\}}\right)
       -q|D|/1024 .
$$
Then $|D|\le2048r$. Adding $t$ names pays at most $qt/(1024r)$ previously unpaid members of $B$. Summing for single additions shows that among the unpaid members at most $q/1024$ have $|L_i|\ge r$.

If more than $q/8$ are unpaid, there are more than $q/16$ unpaid $i$ with $|L_i|<r$. For each such $i$, adding $\{i\}\cup L_i$ leaves more than $q/16$ unpaid $j$ in $B$. For these $j$ the mark $b$ above is outside $L_i$, but enters it on adding $j$ alone. Thus adding $j$ increases the summand for $i$ by at least one. Summing over all additions $j\in B$ gives a gain greater than $q^2/256$, contradicting the upper bound $q^2/1024$ from maximality.

Since names outside $B$ are already paid, packing now leaves at most $9m/16$ names and updates the error to $9F+B_4(D)$. Stop at $\eta s$ names for fixed small $\eta>0$, or at a closed rectangle. There are $O(1+\log^+(M/(\eta s)))$ steps with $O(\sqrt M)$ marks altogether. The error lies in a cheap ball plus $B_L(W)$ with
$$
             L\le C(1+M/(\eta s))^C
$$
for an absolute $C$, by iterating the update. At the size threshold include the remaining names as letters of length one. For $b$ letters a signed ball of length $t$ has size at most $\binom{t+2b}{2b}$ by counting multiplicities. At length $2k$ these last names therefore cost $O(\eta\log(2/\eta))s$ in the logarithm. In case 2, if $w>0$, the $W$ cost at length $2kL$ is $O_\eta(w\log(2+s/w))=o(s)$ since $M/s=O(s/w)$. In case 3 use (4) with $K$ fixed after $\eta$. Taking $\eta$ small gives (3) at either stopping event, a contradiction.

## 3. The initial square cover

**Lemma 6.** The cover (2) exists.

We give the proof since even a small fixed power of $s$ lost in the number of marks would affect the argument. Put $t=\lceil\log_2(n+1)\rceil$. Two elementary selection arguments will be useful.

### Selecting pairs

Suppose each of at most $2^t$ rows is a simple bipartite graph on common sides of sizes $L,R$, with at least $m$ edges and maximum degrees $D_L,D_R$ on the respective sides. We can select $O(ta)$ and $O(tb)$ vertices on the two sides so that each row has an edge between the selections, provided
$$
      am\ge LD_L,\qquad bm\ge RD_R,\qquad abm\ge LR .
$$
Indeed draw $a,b$ independent uniform samples with replacement. In a row of edge density $\theta$, the number of hits among the $ab$ pairs has mean $ab\theta$. Its second moment divided by the square of its mean is at most
$$
     1+\frac{LD_L}{am}+\frac{RD_R}{bm}+\frac{LR}{abm}.
$$
For the middle two terms condition on the sample shared by two pairs. Cauchy-Schwarz gives success probability at least $1/4$. Repeat independently $4t$ times and use the union bound. We also use the fact that a list of at most $hM$ values can be thinned to $M$ values retaining at least a $1/h$ fraction of indexed occurrences, by taking the most frequent values.

### Preparing a family of equations

Begin with centres $V=A$, marks $P=\varnothing$ and radius $l=1$. Maintain $V\subseteq A$ and $A\subseteq V+B_l(P)$. Write
$$
       k=\left\lceil\sqrt{|V|}/t^{100}\right\rceil,\qquad r=(2n+3)l .
$$
Stop with the trivial square $V\cup\{0\}$ if $|V|\le t^{200}$. Otherwise
$2k^2t^{199}\le |V|\le k^2t^{200}$ for large $t$.

If adjoining at most $kt^{92}$ marks can pair more than $k^2t^{198}$ centres at radius $12r+10$, do so and pack as in Section 2. Each step saves at least $|V|/(2t^2)$ centres and multiplies $l$ by at most $200(n+1)$. There are $O(t^3)$ steps, using $O(s/t^5)$ marks and giving $\log(2+l)=O(t^4)$. These bounds hold at every intermediate stage since $k\le2s/t^{100}$. Henceforth suppose no such step is possible. Write $a\simeq b$ for $a-b\in B_{4r}(P)$ in this section.

For any shift $d$, consider the centres $y$ with $y-v-d\in B_{8r}(P)$ for some $v\ne y$ in $V$. Greedily choose shifts while each covers more than $kt^{108}$ new centres. At most $kt^{92}$ shifts are chosen. Used as marks, they pair all the covered centres, as well as any originally paired ones at radius $8r$. Discard these paired centres from the partner set only. The remaining partners $Y$ satisfy
$$
   |Y|\ge k^2t^{199},\qquad
   |\{y\in Y:y-v-d\in B_{8r}(P)\text{ for some }v\in V\setminus\{y\}\}|
       \le kt^{108}
$$
for every $d$. They are isolated at radius $8r$ in $V$. The shifts used to select $Y$ need not be added to $P$.

For each $x\in V$ fix a row
$$
          x+y\simeq u(y)+v(y),\qquad u(y),v(y)\in V\setminus\{y\}
                  \quad(y\in Y)
$$
by Lemma 4. In either output position each value occurs at most $kt^{108}$ times by the shift bound. The two outputs determine $y$ by isolation.

Call a subset of $Y$ a pool if it has at least $k^2t^{115}$ members, all in $B_{4r+3}(P\cup Q)$ for some $|Q|\le kt^{95}$. If a pool exists, restrict all rows to it. Apply the pair selection argument to $(u,v)$ with $a=b=kt^{194}$, $L,R\le k^2t^{200}$ and $D_L,D_R\le kt^{108}$. The union of the selections has size $O(kt^{195})$. Subtracting the chosen partner in each row gives a square cover of $V$ up to radius $8r+3$ on $P\cup Q$. This gives (2) on including the old error.

### Two successive exchanges

Suppose there is no pool. Fix $x$. On a set $Z$ of at least $10k^2t^{198}$ partners we can choose one orientation for the whole first row so that each $v$ occurs at most $kt^{74}$ times. Otherwise fewer than $10k^2t^{198}$ partners have a rare value in either specified slot. Removing both exceptional sets leaves at least $k^2t^{198}$ partners that have both outputs in the respective lists of values occurring at least $kt^{74}$ times. Each list has size at most $kt^{126}$. Thin them successively to $kt^{94}$, retaining at least $k^2t^{134}$ partners. Mark the two lists and $x$ to obtain a pool.

For $y\in Z,z\in Y$ use the row of $u(y)$ to write
$$
        u(y)+z\simeq w(y,z)+b(y,z),\qquad w,b\ne z.
$$
With $z$ fixed, a given $(w,b)$ occurs at most $kt^{108}$ times. Indeed $y-v(y)$ differs from $w+b-x-z$ by an element of $B_{8r}(P)$.

Let $H$ be the values of $w$ occurring at least $k^3t^{289}$ times overall, so $|H|\le kt^{111}$. We claim that at most $2k^2t^{198}$ values of $z$ have at least $k^2t^{198}$ choices of $y$ with $w\in H$.

* First consider $z$ for which some fixed $b=b_z$ occurs on at least $kt^{131}$ such choices. In these rows, indexed by $z$, select pairs $(y,w)$ with $a=b_{\rm sel}=kt^{90}$ samples on each side. The sides have sizes at most $k^2t^{200},kt^{111}$ and the degrees are at most $1,kt^{108}$. Mark the selected $u(y)$ and $w$ values. This uses $O(kt^{91})$ marks and pairs each such $z$ with $b_z$ at radius $4r+2$. Stability bounds their number by $k^2t^{198}$.
* In the remaining rows under consideration select $(y,b)$ with sample sizes $kt^{69},kt^{134}$. The sizes of the sides are at most $k^2t^{200}$ and the degrees at most $1,kt^{131}$. Thus we have a witness for each row with $y$ on a list of size at most $kt^{70}$ and $b$ on a list of size at most $kt^{136}$. If there were at least $k^2t^{198}$ rows, thin the latter list and $H$ to $kt^{94}$ each. At least $k^2t^{198-42-17}$ rows retain their witness. Mark both thinned lists and the selected $u(y)$ values. Since $z\simeq w+b-u(y)$, this gives a pool.

This proves the claim. Apply it also with the two outputs interchanged. Outside at most $4k^2t^{198}$ values of $z$, at least $8k^2t^{198}$ choices of $y$ avoid both frequent lists. For each such $z$, at most $t^{18}$ values in each slot occur at least $k^2t^{182}$ times in that row. Both slots are in these short lists on at most $t^{36}kt^{108}$ choices. Keep one orientation, the same throughout, that puts an infrequent value in the last position on at least half the remaining pairs. Denote the selected pairs by $E_0$, of size at least $k^4t^{396}$, and the oriented outputs again by $w,b$.

For the two words
$$
               (v,w,0),\qquad (y,z,-b)
$$
the difference of the sums equals $x$ up to $B_{8r}(P)$. Use an alphabet of size $M=3|V|$ consisting of three copies of $V$, read as positive, negative and zero. The zero slot has an independent uniform index. Choose $(y,z)$ uniformly on $E_0$. In either word, prescribing any $i$ slots has probability at most $27(h/M)^i$ for $h=kt^{94}$. Here are the counts before the independent padding.

* A single value occurs at most $k^3t^{289}$ times, by the exclusions and the bounds on $v,y,z$.
* A pair of slots occurs at most $k^2t^{182}$ times. For $(v,w)$ use the $kt^{74}$ choices of $y$ and the $kt^{108}$ choices of $z$ in the row of $u(y)$. For $(z,b)$ use the last orientation, for $(y,b)$ the row bound, and for $(y,z)$ injectivity.
* The second triple determines the sample. The first uses the additional independent factor $1/|V|$.

Dividing by $|E_0|$ gives the assertions since $h/|V|\ge1/(kt^{106})$.

### A common set of marks from the two words

We finish the proof of Lemma 6. Let $\Omega$ be the set of three lists of $h$ letters, with the uniform measure. Let $S$ sum all their values. For a given $x$ take the two words just constructed. Insert the first word by overwriting one independent uniform position in each list, and insert the second word in the same positions of the same original lists. The resulting states have sums differing by $x$ up to $F=B_{8r}(P)$.

Each marginal density relative to uniform has second moment at most $8\cdot27$. Indeed square the density by using two independent insertions. If the positions coincide in a set of $i$ lists, the inner product of the two conditional densities is zero unless the inserted letters agree there, in which case it is $M^i$. Agreement has probability at most $27(h/M)^i$ and that pattern of coincidences has probability at most $h^{-i}$. Sum over the eight patterns. Consequently any vertex set meeting every such edge for $x$ has size at least $\rho|\Omega|$ for an absolute $\rho>0$, by Cauchy-Schwarz applied to its two marginal probabilities.

Choose $B\subseteq V$ maximal such that different subsets have sums differing outside $2|V|F$. For $x\in V\setminus B$, a failed test after adjoining $x$ uses $x$ on exactly one side. Solving for $x$ shows that every centre lies in $B_{2|V|}(B)+2|V|F$. We show $|B|=O(\log(2|\Omega|))$.

Colour the elements of $B$ arbitrarily with four colours and take a largest class $U$. Regard each $x\in U$ as a separate edge label on the states. Repeatedly delete vertices incident with at most $\rho|U|/2$ remaining labels. If all vertices disappear, for each label the vertices charged with it at deletion meet every edge of that label. This would require at least $\rho|U||\Omega|$ charges. Thus for $B$ nonempty we can walk for more than $\rho|U|/2$ steps using fresh labels, since a vertex of the remaining graph always offers that many labels. Orient the walk so at least half its steps have positive sign. For the disjoint sets of positive and negative labels $P_+,P_-$ and endpoints $a,b$ we have
$$
 \sum_{x\in P_+}x-\sum_{x\in P_-}x-(S(b)-S(a))\in |B|F,
 \qquad |P_+|\ge\rho|B|/16 .
$$

Encode the colouring by recording $a,b$, the colour of $U$, and a modified colouring. Write the colours as pairs of bits. On $P_+$ write $(1,*)$ with an arbitrary bit in each position, on $P_-$ write $(0,0)$, and leave the rest unchanged. Two identical records cannot use a label with opposite signs. Subtracting their displayed relations gives two subset sums within $2|V|F$, hence identical subsets. The positive and negative sets therefore coincide separately. Restoring their common original colour recovers the input. Counting records gives
$$
                 4^{|B|}2^{\rho|B|/16}\le4|\Omega|^2\,4^{|B|}.
$$
Thus $|B|=O(ht)=O(kt^{95})$. Include $B$ among the marks and take the singleton alphabet $\{0\}$. The additional polynomial factor in the radius preserves cheapness. This finishes all cases of the initial cover.

## 4. Matching the entries of a short sum

**Lemma 7 (short sums).** Let $V$ be a nonempty alphabet of at most $s^{1.001}$ letters. All letter sets in these tests satisfy this eventually. A test consists of a prescribed shift $h$, an integer $1\le q\le4$ and an error ball $F$. Consider
$$
                  h+y-\sum_{i=1}^q a_i\in F
\tag{5}
$$
where $y,a_i$ are letters. One can enlarge $F$ to $F'$ by adding at most $s^{.997}$ marks and multiplying the radius by 100 (start at radius at least one), simultaneously for any polynomial number of tests with common $F$. Outside at most $s^{.2}$ translates of $F'$ for $y$ per test, every solution satisfies at least one of the following.

* $y-a_i\in F'$ for an actual entry.
* $h$ differs by $F'$ from the sum of at most $q-2$ actual entries, possibly the empty sum. This option is absent for $q=1$.

*Proof.* Put $d=\lfloor s^{.005}\rfloor$, $C=\lceil |V|/d\rceil$ and choose $u=O(\log s)$ so $4^u$ exceeds the number of rows times $d^5$. Here $V$ is the alphabet. A row is a residual shift, the original shift minus up to four fixed letters, together with the number of remaining slots. The supports in that row are the sets consisting of $y$ and all the remaining output entries of a solution. For each row either a set of at most $5d^5$ letters meets every support, or one can greedily choose $d^5$ disjoint supports.

For all rows in the second case one can simultaneously mark one whole support in each row at cost at most $5u(4C)$. In a row divide the supports into blocks of $d$ and select one letter from their union in each block. If a support is already empty in a block, allow any letter of the alphabet there. Otherwise disjointness gives at least $d$ choices. One common set of at most $4Cu$ letters meets all the choice sets. Indeed $4Cu$ uniform draws miss any one with probability at most $e^{-4u}$, and there are fewer than $4^u$ sets. Retain a support containing the chosen letter, or an empty support, and erase that letter from it. The retained supports are disjoint and their maximum size has dropped by one. Repeat for five rounds. This costs $O(s^{.996}\log s)$ marks in total.

In a row with a fully marked support, the residual shift is near zero. With at least two free entries this gives the second conclusion above. With one free entry, subtract the residual shift from the relation to obtain the first conclusion. With no free entries exclude the one translate determined by the residual shift. In a row with a small hitting set, discard its choices for $y$ and branch by fixing one free entry to a value in that set. Induction gives at most $(10d^5+1)^q$ translates in all. The error is at most twice the input radius plus five in the enlarged marks.

We also use a list for the representations $h\in a+b+F$. Either $h\in F'$ or a list of at most $2s^{.04}$ letters meets every such pair. Use the same disjoint collection and marking argument on the two entries alone, with the same bound of five on support size. All marks in a bounded number of applications can be combined.

We write $a\simeq b$ and say that $a$ is near $b$ when their difference belongs to the specified enlargement. At consecutive uses of the test take the previous output error, enlarged by a factor 100 to allow additions and subtractions, as the next input error. One may also start by multiplying the original radius by $10n$ to allow Lemma 4, second assertion. Only a bounded number of tests in succession is needed between packings. All shifts used are sums and differences of a bounded number of letters and actual points, so can be included before choosing which letters to keep.

**Corollary 8.** Assume $0\in V$. In
$$
                x+y+z\simeq a+b+c+d
\tag{6}
$$
suppose $x$ is not near any letter, including zero. Then both $y,z$ must occur up to errors, except for the exceptional pairs counted below. To see this, test $z$ at shift $x+y$. If $z$ does not occur, then $x+y$ is near a sum of at most two output entries. Pad with zeros to two and test $y$ with shift $x$. The second option would give $x$ near zero, and the first gives $x$ near the other entry. Interchange $y,z$ for the other direction. Exclude $y$ near $z$ as well so the positions are distinct. For each direction the exceptions consist of at most $s^{.2}$ balls for one variable, followed by at most $s^{.2}$ balls for the other variable for each fixed first variable. The same counting applies to the diagonal exclusion.

There are $O(|V|s^{.2})$ exceptional ordered pairs on a separated subset of $V$, and the same bound holds on a family of pairs whose sums are separated. Indeed, at fixed value of either coordinate each exceptional ball in the other contains at most one test in such a family. Separation at ten times all the output radii suffices. For separated subsets of sizes $u,v$ the more precise rectangle bound is $O((u+v)s^{.2})$.

### Arranging separation

To arrange that at most a quarter of $M$ names have a neighbour at an anticipated enlarged error, try all enlargements with up to $s^{.998}$ new marks and a prescribed polynomial radius factor, say $n^{1000}$. If any violates the requirement, incorporate it and pack as in Section 2. Include the old covering errors in the new radius. This reduces $M$ by a fixed proportion, so takes $O(\log s)$ steps. Here the polynomial factor covers the bounded number of operations in the tests, including the initial factor $10n$. At termination, isolation is required only for the particular enlargement subsequently made. No union bound on the possible enlargements is needed.

## 5. Reduction to a bounded multiple of the square root

**Lemma 9 (single letters).** Suppose
$$
             A\subseteq ((W+Z)\cup U)+E,\qquad 0\in W\subseteq Z,
$$
where all alphabets together have size $O(s\log^{100}s)$. One can absorb $U$ into $W+Z$ after adjoining at most $s^{.9}$ further names to $Z$ and enlarging the cheap error.

*Proof.* Replace occupied single names by actual points $S\subseteq A$, doubling the radius. While $|S|>s^{.9}$, arrange isolation of at least three quarters of $S$ as above, or stop at the size threshold. For $x\in S$ and isolated $y\in S$, use Lemma 4, second assertion with test $y$. The outputs are names in $S$ or $W+Z$, both different from $y$. Expand each double name and apply (5) with $q=2,3,4$, including all three tests for each $x$ before selecting the isolated names. Outside $3s^{.2}$ exceptions per $x$, either $y$ is near an output entry or $x$ is near a sum of at most $q-2$ output entries.

* An entry near $y$ cannot be an output single by isolation. A letter of $Z$ absorbs $y$ since $0\in W$.
* With two singles the second option absorbs $x$ at zero. With one single it absorbs $x$ in $Z$ or at zero, or places $x$ near that single, in which case subtraction absorbs $y$ in $W+Z$.
* With two double names the only remaining possibility is that $x$ is near the sum of the two $Z$ entries. Then $y$ is near the sum of the two $W$ entries.

Thus if any $x$ is unabsorbed at the enlarged error, all but at most $3s^{.2}$ isolated $y$'s are absorbed. Remove absorbed names and repeat. Each packing or removal saves a fixed proportion. Even allowing $O(\log^2 s)$ operations, the added marks and the $O(\log^3 s)$ increase in log radius preserve cheapness. The last singles can be included in $Z$.

**Lemma 10.** Every cover by a cheap error ball has $\Omega(n)$ names and there is a cover (2) with $O(s)$ letters.

*Proof.* Start with any such cover having at most $n$ names, including the trivial cover by $A$. Replace occupied names by actual points $X\subseteq A$, combine the error with that of (2), and pack $X$ to relative isolation as in Section 4. Write $M=|X|$. By Lemma 5, $M>s^{1.95}$. Assign to each $t\in X$ a pair $y_t,z_t\in V$ from (2). For each $x\in A$ and test $t\in X$, Lemma 4 gives $u,v\in X$, both different from $t$, with
$$
               x+y_t+z_t\simeq y_u+z_u+y_v+z_v .
$$
Use (6) simultaneously for all $x$. Isolation of the tests separates their assigned sums, since the assignments change them by at most the covering error. Retain the isolated tests $T$, at least $3M/4$ of them. For every $x$ not near a single letter of $V$, at most $s^{1.3}$ retained tests fail. In a successful test $y_t,z_t$ must occur in different output pairs, since otherwise that output name is near $t$, contradicting isolation in $X$.

For a letter $y$, take the positions $(u,i)$, $u\in X,\ i=1,2$, at which the assigned entry is near $y$ at the output radius of (6). Let $P(y)$ consist of the opposite entries at these positions and write $D(y)=|P(y)|$. Then $x$ is near $P(y_t)+P(z_t)$.

For each ordered $u,v\in X$, fixing one of two positions in each determines the sum of the test entries up to errors, so determines at most one isolated test. The corresponding products of position sets are therefore disjoint in a square of side $2M$. Taking images under the opposite-entry map gives
$$
                  \sum_{t\in T}D(y_t)D(z_t)\le4M^2 .
$$
At least $M/2$ tests have product at most $16M$. Orient each with smaller degree first, and take a dyadic bin of the smaller degree, say $[D,2D)$, with $\gg M/\log s$ tests. Degrees are positive. Six tests in this bin suffice to cover all the required $x$'s by successes. At each step some test misses at most an $O(s^{1.3}\log s/M)$ fraction of the points still uncovered, by averaging over the bin. After six choices the number missed is at most $n(O(s^{1.3}\log s/M))^6=o(1)$.

Take $W$ to be the union of their first sets $P$ and zero, and $Z$ the union of their second sets and $W$. Then $|W|=O(D)$, $|Z|=O(M/D)$, and both are contained in $V$. The cover has only $V$ left as singles. Absorb them as above. The added $s^{.9}$ letters keep $|W||Z|=O(M)$, since $D\le4\sqrt M$. Now apply Lemma 5, case 2 with $R=Z$. Since $|Z|\le |V|+s^{.9}\le s^{1.95}$, we must have $|W|=\Omega(s)$, whence $M=\Omega(n)$ and $|Z|=O(s)$. This proves both assertions. All packing and marking operations here add $O(s^{.998}\log^2 s)$ marks and $O(\log^3 s)$ to the log radius. The necessity assertion also applies to any later cheap cover, by starting this argument with that cover.

## 6. The graph of occupied pairs and descent

**Lemma 11.** We may arrange a square cover as in Lemma 10 with $|V|=O(s)$ in which all but $o(s)$ letters have degree $\Omega(s)$ among the retained letters and satisfy the separation conditions below. The ordered edge count on those letters is at most $2n+o(n)$.

*Proof.* Start with the reduced cover. At the current error $E$, join $a,b\in V$ when $a+b$ is occupied, that is, when $(a+b+E)\cap A\ne\varnothing$. Loops count as one neighbour. Project exchanges to the names $V+V$ and choose any decomposition of each output name into letters. The two properties in Lemma 4 concern the names themselves, even when a name has several decompositions.

### The order of the tests

Prepare the following enlargements on the current alphabet. All shifts range over polynomially many possibilities. They can be included before we choose any good vertices. We denote the resulting nested error balls by $F_1,F_2,F_3$.

* Run (5) for four entries at radius $10n$ times the covering radius, including shifts $x+y,2w+y,3w$, with $x$ an actual point or a pair sum and $w,y$ letters. Run the two-entry follow-up in (6). Allow the residual two-entry error and all single-letter comparisons by a factor 100. Denote this last radius and marks by $F_1$, writing a ball in place of its parameters.
* Run the uniqueness and list tests at $100F_1$, including all letter and point shifts. Run (5) also for two entries and shift $2w$, to handle the missing-entry case below. Enlarge again by 100, giving $F_2$. In classifying $2w$ as near a single we may use $F_1$, since that is all (6) needs. In particular if the two-entry follow-up gives a letter near $2w$ within $F_2$, it must coincide with a previously identified good letter within $F_1$.
* Run one-entry tests at $100F_2$ for shifts $-i$ for every letter $i$, giving $F_3$ after a factor 100. Take the reducibility comparison in Section 7 at $F_3$. Substitutions and resulting covers need at most $100F_3$. For separation, the denominator comparison and packing allow much larger factors as specified below.

Write $F_3=B_L(P)$, enlarging $L$ if necessary so that it is positive. Let $h=\lfloor\log\log\log s\rfloor$, eventually at least two. For separation use the larger ball
$$
  D_* = B_{10^5\,42^h L}
       \left(\bigcup_{j=1}^{6^h} j^{-1}P\right).
$$
Here $j^{-1}P$ means division in the field, possible by (1). If more than $s/h$ letters are paired at $D_*$, pack the letters, include the errors of both letters in the cover, restore zero and start the tests again. This saves at least $s/(2h)-1$ letters. Otherwise retain as good vertices $Y$ the nonzero letters isolated from every other letter at $D_*$. Thus proximity to a good vertex identifies a letter exactly. The larger ball is used for deductions only. Edges still refer to $E$.

There are $\Omega(n)$ ordered edges among good vertices. Otherwise along a subsequence the occupied pairs would give $o(n)$ names, including the $O((1+s/h)|V|)$ pairs touching discarded letters, contrary to Lemma 10. We record three consequences with all neighbourhoods taken among good vertices.

**Unique pairs.** For each good $a$, for all but $O(s^{.2})$ good $b$, any representation $a+b\simeq i+j$ by letters has $\{i,j\}=\{a,b\}$. Apply (5) with shift $a$, varying $b$, and $q=2$. Here the tolerance for the representation is $100F_1$. The shift cannot be near zero. The two entries are identified in turn by isolation. This test is run at an input radius containing the residual errors of (6), including the single-letter comparison there. Call such a pair admissible. In particular $a+b$ is not near a single letter by padding with zero. The number of ordered good edges is at most $2n+o(n)$. Indeed two admissible unordered edges meeting the same point of $A$ coincide, and only $O(s^{1.2})$ ordered pairs were excluded.

**Nonedges.** For an admissible nonedge $a,b$, take $y\in N(a)$, $z\in N(b)$. Exchange the occupied pairs $a+y,b+z$ by Lemma 4. For typical $y,z$, (6) forces both to occur, and the remaining pair must be $a,b$. The grouping $a+b,y+z$ is impossible by the nonedge. The original grouping is excluded by the exchange. Thus $a+z,b+y$ are occupied. If both degrees are at least $s^{.7}$, we have
$$
                       |N(a)\mathbin{\triangle}N(b)|\le s^{.4}.
\tag{7}
$$
Indeed the rectangle $(N(a)\setminus N(b))\times N(b)$ consists entirely of exceptions, so its first side has size $O(s^{.2})$ by the rectangle bound of Section 4. Reverse the roles for the other side.

**Testing an actual point.** For $x\in A$ outside $V+F_2$, use the second assertion of Lemma 4 with any good edge $y+z$. Except for $O(s^{1.2})$ tests, (6) forces $y,z$ in different output pairs, since neither output name is $y+z$. Thus
$$
                 x\simeq i+j,\qquad y+i,\ z+j\text{ occupied}.
\tag{8}
$$
At this error radius apply the list bound of Section 4 to $x$. The list meets every possible $i,j$, as $x$ is far from zero. In particular, for any set $L$ of good letters, the members of $L$ that could occur as $i$ or $j$ number at most $4s^{.04}$. Each is on the list or is the unique good letter near $x$ minus a specified list member.

### Removing weak vertices

Let $U$ consist of the good vertices of degree below $s^{.7}$. Every vertex in $Y\setminus U$ has degree $\Omega(s)$ uniformly. Indeed, for such a vertex of degree $d$ there are at most $d+O(s^{.2})$ neighbours or inadmissible partners. Every other vertex has degree at most $d+s^{.4}$ by (7) or the weak degree bound. Summing gives at most $|Y|(2d+s^{.4}+O(s^{.2}))$ ordered edges. Compare this with the lower count above.

If $|U|\le s/h$, drop $U$ from the good vertices only. Otherwise, for each $x$ outside $V+F_2$ the tests in (8) with a remaining entry in $U$ number $O(s^{.04}s^{.7}|V|)=o(n)$, by the list and the degree bound. Hence some test succeeds with both remaining entries outside $U$. This gives a square cover on $V\setminus U$ with $V$ as extra singles. Apply Lemma 9 with both alphabets equal to $V\setminus U$, enlarge the square by the at most $s^{.9}$ extra letters and restart. The saving exceeds $s/(2h)$.

Both kinds of restart together occur $O(h)$ times. In one round the tests and absorption add $O(s^{.998}\log^2 s)$ marks and increase the logarithm of the radius by $O(\log^3 s+h)$. Dividing the marks multiplies their number by at most $6^h$ per round. The total multiplier $\exp(O(h^2))=(\log s)^{o(1)}$ preserves cheapness. These estimates also hold for any intermediate round, so Lemma 10 applies throughout. More explicitly, failure of a uniform lower edge count would give a sequence of intermediate covers with $o(n)$ names to which that lemma applies.

In the final round write $G=Y\setminus U$ and $D=V\setminus G$. Each remaining degree has lost at most $s/h$. We have

$$
 V=G\sqcup D,\quad 0\in D,\quad |D|=o(s),\quad
 \min_{a\in G}|N(a)|=\Omega(s),\quad
 \sum_{a\in G}|N(a)|\le 2n+o(n).
\tag{9}
$$

All subsequent exchanges use this final graph. The bounds (7) and (8) continue to hold on restriction to $G$, with (8) tested on edges of $G$.

## 7. The cost at a vertex of minimum degree

**Lemma 12.** There is a set $W\subseteq V$ with $A\subseteq W+V+100F_3$. Except at $o(s)$ letters, called roots, every $w\in W$ has a rule replacing $r_w$ copies of $w$ by $r_w$ letters of $W$, at least one different from $w$, up to an error in $100F_3$. We can choose $r_w\in\{2,3,4,6\}$ so that the total logarithmic cost $\sum_{w\in W}\log r_w$ is at most $cs+o(s)$.

*Proof.* Let $v$ have minimum good degree $d$, and let $N=N(v)$. Since $d^2\le d|G|$, (9) gives $d\le\sqrt{2n}+o(s)$. First record a general fact about any good letter $u$.

* If $2u$ is near a single letter at $F_1$, then $2u$ has a changed pair of letters by padding with zero. Here and below a changed $r$-tuple means that at least one letter differs from the input $u$.
* Otherwise exchange $u+y,u+z$ for neighbours $y,z$ of $u$. On all but $O(s^{1.2})$ ordered tests both $y,z$ occur by (6). If separated between outputs, the remaining pair gives a changed pair for $2u$, since $u,u$ would reproduce the input. If grouped together, the other pair again gives a change unless it is $u,u$. In that last case $u+u$ and $y+z$ are occupied.
* In particular if no changed pair is available by these tests, then $u+u$ is occupied and all but $o(n)$ ordered neighbour pairs are edges. Exchange $u+u,u+y$ with a neighbour $y$ outside the at most $s^{.2}$ exceptional balls for the shift $3u$. By (5) either $3u$ is near a sum of at most two output entries, or $y$ occurs as an entry. In the first case pad with zeros. In the second the remaining three cannot all be $u$, by the exchange. Hence there is always a changed triple for $3u$ in $V$, padding a changed pair with $u$ when needed.

If $|G|-d=o(s)$, use $W=V$. There are at most $\sqrt{2n}+o(s)$ letters and all but $o(s)$ have changed triples. The original square cover suffices in this case.

Otherwise let $I$ consist of the good nonneighbours $b\ne v$ for which $v,b$ is admissible. Put $W=V\setminus I$, so $N\subseteq W$ and $|W\setminus N|=o(s)$. Then $|I|=\Omega(s)$. By (7) each $b\in I$ has at most $s^{.4}$ neighbours in $I$ and misses at most $s^{.4}$ vertices of $N$. Except for $o(s)$ vertices of $N$, each misses only $o(s)$ members of $I$, uniformly, by counting missing incidences (there are $O(s^{1.4})$ missing incidences, so at most $O(s^{.6})$ vertices miss more than $s^{.8}$ partners).

**One letter in $W$ suffices.** For $x\notin V+F_2$ test (8) on the $\Omega(n)$ edges $y\in I,z\in N$. If $i,j\in I$, then $y$ is one of at most $s^{.4}$ neighbours in $I$ of one of $4s^{.04}$ possible $i$'s. This costs $o(n)$ tests. Points in $V+F_2$ are covered since $0\in W$. Hence
$$
                         A\subseteq W+V+100F_3 .
\tag{10}
$$

Consider $w\in N$ missing at most $s^{.8}$ members of $I$. When $2w$ is not near a single at $F_1$, test $w+y,w+z$ for $y,z\in I$ adjacent to $w$. We may insist $y,z$ are nonadjacent, since only $O(s^{1.4})$ choices violate that requirement. There are $\Omega(n)$ choices, and the two entries occur separately on all but $O(s^{1.2})$ tests by (6). If $2w$ is near zero at $F_2$, we already have the changed pair $0,0$. Otherwise the list argument following (8), now at shift $2w$, gives at most $4s^{.04}$ possibilities in $I$ for a remaining entry. Such an entry must be adjacent to $y$ or $z$. It has at most $s^{.4}$ neighbours in $I$, so this excludes only $O(s^{.04}s^{.4}|V|)=o(n)$ tests. Thus a test remains with a changed pair in $W$. When $2w$ is near a member of $W$, pad with zero. This leaves precisely the case
$$
                        2w\simeq l\in I\quad\text{at }F_1 .
\tag{11}
$$
The map $w\mapsto l$ is injective by separation with denominator two.

Let $J\subseteq I$ consist of the letters outside $W+W+F_3$. There are two cases.

**Many letters in $J$.** If $|J|=\Omega(s)$, in (11) test $w+y,w+z$ with $y,z\in J$ adjacent to $w$. Discard $y,z$ equal to $l$ or adjacent to $l$, adjacent to each other, or equal to each other. This leaves $\Omega(n)$ choices. If both entries occur, the preceding list argument again gives the desired change, except for $o(n)$ choices, since $2w$ cannot be near zero by isolation of $l$.

If $z$ is missing, (5) implies $2w+y$ is near the sum of at most two actual entries on all but $O(s^{1.2})$ choices. Pad to two and apply the two-entry test at shift $2w$. Except for $O(s^{1.2})$ more choices, the two entries are $y,l$, by isolation and (11). In detail, the short-shift alternative would put $2w$ near zero. The other alternative identifies $y$ in the padded pair, and subtraction identifies the other letter as $l$. Both are nonzero, so neither came from padding.

They lie in different outputs because $y,l$ are nonadjacent. The remaining entries $i,j$ satisfy $z\simeq i+j$ within $100F_2$, and are paired respectively with $y,l$. For fixed $y$, at most $2s^{.4}$ letters of $I$ could play either role by (7). For each such letter $i$ the possible $z$'s number at most $s^{.2}$, by the one-entry test for $z-i\simeq j$. Indeed proximity of $z$ to $j$ would put $i$ near zero. Thus only $O(s^{1.6})$ choices use an entry in $I$. Otherwise $z\in W+W+F_3$, contradicting $z\in J$. Interchanging $y,z$ covers the other missing-entry case. This proves the changed pair assertion for all the required $w$'s.

**Few letters in $J$.** If $|J|=o(s)$, add $J$ to $W$ as exceptional letters. Every letter of $V$ can now be expanded to two letters in $W$ up to $F_3$, using zero padding for members of $W$. For the $b$ letters $w$ in (11), apply the general fact at the start of this section to $l$. A changed pair for $2l$ expands to a changed quadruple for $4w$. Indeed only $l$ can expand to $w,w$, by isolation of $l$. Similarly a changed triple gives a changed sextuple for $6w$. If any sextuple is needed, then all but $o(n)$ ordered pairs within $N$ are edges, since the neighbours of that $l$ contain all but $s^{.4}$ members of $N$. This conclusion uses the uniform exceptional bound for a single $l$. In this case allow sextuples for all $b$ letters, padding the quadruples with $w,w$.

### The minimum-degree tariff

In both cases we have substitutions in $W$ with errors within $100F_3$, except for $o(s)$ roots. Set the radix $r_w$ equal to the input length. Take radix two for roots, which include the exceptional letters and the vertices excluded by the missing-incidence bound. The radix cost satisfies
$$
                         \sum_{w\in W}\log r_w\le cs+o(s).
\tag{12}
$$
For the dense case $W=V$ with ternary rules this was immediate. For the other cases put $b=0$ if all rules are binary. By injectivity $b\le d$ and $b\le |I|$. Since $N$ and $I$ are disjoint, (9) gives $d(d+b)\le d|G|\le2n+o(n)$. With quadruples the cost is $(d+b)\log2+o(s)$, at most $\sqrt{d(d+b)}\log3+o(s)$ since $b\le d$ and $\sqrt2\log2<\log3$. With sextuples we have the stronger $d^2+2db\le 2n+o(n)$, by counting almost all pairs in $N$ and both orientations between $N$ and the $b$ distinct letters $l$. The cost is $d\log2+b\log3+o(s)$. To obtain (12), take $t=b/d$ in the following inequality for $0\le t\le1$.
$$
                     \log2+t\log3\le\sqrt{1+2t}\log3 .
$$

The difference is concave. At zero the bound is immediate. At $t=1$ use
$$
           2^3\le3^2,\qquad
           1+\frac{\log2}{\log3}\le\frac53<\sqrt3 .
$$

## 8. Counting signed sums

**Lemma 13.** For every fixed $K>0$, the set $W$ of Lemma 12 satisfies (4).

*Proof.* Counting positive and negative words independently would lose the sharp coefficient. There is one chosen substitution per nonroot. Draw arrows to all its output letters. Each rule preserves length and changes at least one letter.

Start with the exceptional roots of Lemma 12, including all of $W\setminus G$. Denote this initial set by $R_0$. A nonempty set of nonroots closed under these arrows has size at least $h$. Otherwise take a minimal such set $U$, choose $a\in U$, and observe that every vertex reaches $a$ within $h$ steps by minimality. $U$ has at least two members by the change condition. Temporarily make $a$ a root. A letter at distance $j$ is given weight $7^h-7^{h-j}$. A rewrite decreases the total weight by at least one, because at least one output is one step closer to the root and there are at most six outputs. Indeed the subtracted powers of seven have sum at least $7^{h-j+1}$ after the rewrite and at most $6\cdot7^{h-j}$ before it.

Thus a word of length $T$ normalises in at most $T7^h$ steps, leaving fewer than $r_w$ copies of each nonroot letter. For $x\ne a$ in $U$ normalise the $6^h+1$ words with $i$ copies of $x$ and $6^h-i$ copies of $a$, $0\le i\le6^h$. There are at most $6^{|U|-1}$ outcomes up to order, since the length determines the root count. Subtracting equal outcomes puts $j(x-a)$ for some $1\le j\le6^h$ in $2\cdot6^h7^h$ times the rule error. Divide the marks by $j$. This contradicts the separation of $x$ at $D_*$, since $2\cdot 6^h7^h\cdot100L\le 10^5\,42^h L$ and all nonroots were good.

Add one root from each minimal closed set of nonroots, at most $|W|/h$ in total by disjointness. Two intersecting closed sets have closed intersection. Every letter can now reach a root, since the set of letters reachable from a counterexample would contain a minimal closed set without a root. Use shortest distances to these roots. Add as roots a least populated residue class of distances modulo $h$, at most $|W|/h$ further letters. Along a shortest path distances drop by one, so all new distances are at most $h$. The same weights now normalise every positive word on $W$. The total root count is $o(s)$.

For a signed sum of length at most $\lceil Ks\rceil$, normalise its negative part. Move its root letters aside. For the nonroot counts $e_w<r_w$, add the same translate $\sum_{w\text{ nonroot}}(r_w-1)w$ to every signed sum. The remaining negative digits become positive digits $r_w-1-e_w$. Combine these with the original positive part and normalise once more. The word lengths are $O_K(s)$, since $|W|=O(s)$. Thus the translated signed ball is covered by at most $\prod r_w$ digit sums plus a signed ball of length $O_K(s)$ on $o(s)$ root letters and a ball of $O_K(s7^h)$ rule errors. For $b=o(s)$ roots and $T=O_K(s)$, the binomial estimate of Section 2 gives $\log\binom{T+2b}{2b}\le 2b(1+\log(1+T/(2b)))=o(s)$ for $b>0$. The root ball thus has logarithmic size $o(s)$, also when $b=0$. The error ball does too by cheapness, since $7^h$ is polynomially bounded. This proves (4) by (12).

### The finite count

We give the combined estimate to make the order of choices explicit. Keep the radices of Lemma 12 and write $L'=100L$. Run at most $j$ packing steps of Lemma 5, starting from $V$ with error $B_1(W)+B_{L'}(P)$. Stop earlier if two fibres have no exit. Put
$$
\begin{aligned}
 N&=2k\,10^j, & T&=2N+6|W|,\\
 u&=|R_0|+2+\lfloor 2|W|/h\rfloor,
 & v&=2048j\lceil\sqrt{|V|}\rceil+\lceil(9/16)^j|V|\rceil .
\end{aligned}
$$
With $H(b,t)=\binom{2b+1+t}{t}$ we have
$$
 \min\left(p,\binom{2k}{k}\right)
 \le \left(\prod_{w\in W}r_w\right)
 H(u,T)H(|P|,T7^h L')H(|P|,NL')H(v,N).
$$
Indeed, at an early stop use the sides of the closed rectangle in Lemma 3. Otherwise take both sides equal to $A$ and include the surviving names among the marks of the packing steps. In either case the sum of $k$ copies of each side lies, up to translation, in the sum of three balls. Their radii are $N$ on $W$, $NL'$ on $P$ and $N$ on at most $v$ new marks, by the update $F\mapsto9F+B_4(D)$. For the first ball the two normalisations use total length at most $T$ and at most $u$ roots. This gives the first two factors after the product, and the remaining balls give the last two.

For fixed $j$ the root and both $P$ terms have logarithms $o(s)$. Since $|V|=O(s)$, the limsup of $s^{-1}\log H(v,N)$ is $O((j+1)(9/16)^j)$ by the binomial bound. Thus one can choose $j$ before taking $s$ large. The product contributes at most $(c+o(1))s$ to the logarithm, by (12).

### Completion of the proof

Apply case 3 of Lemma 5 to (10) with $R=V$, or to the original square cover in the dense case. This contradicts (1). Hence for every fixed $\epsilon>0$ and all sufficiently large primes,
$$
                   |A|\ \ge\ \frac{\log^2 p}{(\sqrt2\log3+\epsilon)^2}.
$$

Taking the minimum, then letting $\epsilon$ decrease to zero and using Lemma 2, proves Theorem 1.

## 9. Correspondence with Lean

The Lean proof uses finite inequalities throughout. In particular, it fixes an accuracy parameter before the size parameter. The powers of $s$ used for exceptional sets in Sections 4 to 7 are convenient slack bounds for the argument here. They need not coincide with the dyadic thresholds in the code. The selections by sampling in Sections 3 and 4 are made by finite averaging in Lean. For growth of the input size Lean uses the stronger preliminary bound in `Color.prime_lower_explicit`.

Here are the principal declarations, omitting the initial `Green27.` except in the last line. Names starting with `HFold.` are in a separate namespace.

* **Lemma 2.** `HFold.good_seed` proves the ternary rule. `HFold.pairing_transfer_rel` regroups the four summands and `Half.square_upper` counts the square.
* **Lemma 3.** `Hankel.large_minor` and `Hankel.saturate` give the minor and the predecessor assertion. `Hankel.orbit_order` works in a finite abelian group, with the least prime divisor of its order in place of $p$.
* **Lemma 4.** `Cover.sum_exit` and `Cover.exchanges` handle two names. `Net.closed`, `Net.row` and `Referee.rows` handle an actual point.
* **Lemma 5.** `score_pins` gives the selection. `Relative.shrink` and `Relative.compress` give the iteration. The finite count is `Mixed.Data.count`.
* **Lemma 6.** `Catch.Board.of_quiet` supplies the rows. `Catch.Board.cover` treats a pool. `Catch.Board.first`, `Catch.Board.packed_small` and `Catch.Board.heavy_small` control repeated entries. `Catch.Board.sample` and `Catch.Sample.rows` give the two words. The encoding is `M4.Trail.trail_separated_count`. The common marks and final cover are `M4.Trail.basis3` and `Catch.bit_cover`.
* **Lemma 7 and Corollary 8.** `Slots.supports`, `Slots.prepare` and `Slots.tree` handle the branching. `Slots.force_both` treats the two free letters.
* **Lemma 9.** `Referee.shrink_singles` gives one reduction. `Referee.Parameters.Fits.remove` iterates it.
* **Lemma 10.** `Referee.Positions.Chart.volume` bounds the position count. `Stars.cover` selects the tests. `Referee.two_sets` and `Referee.Parameters.Fits.reduce` give the reduction.
* **Lemma 11.** `Referee.packing_far` handles divided marks. In `Referee.Tests` the declarations `upper`, `diff`, `trim` and `prune` give the graph estimates. `Referee.Parameters.Fits.step` and `Referee.Parameters.Fits.profile` implement descent.
* **Lemma 12.** In `Referee.Tests` see `diagonal`, `triple`, `density`, `cut`, `one_side`, `missing` and `sparse`. The expansion is `Mixed.expand_double`. The two edge counts are `Referee.Cut.charge4` and `Referee.Cut.charge6`. The logarithmic comparison and assignment are `Mixed.radix_cost` and `Referee.Tests.allocate`.
* **Lemma 13.** `Mixed.denominator` and `Mixed.trap_size` exclude small closed sets. `Half.cut_levels_base` bounds the distances. `Mixed.complement` and `Mixed.signed_growth` count both signs together.
* **Theorem 1.** `Mixed.Data.lower` compares the count with the central binomial coefficient. Under `Referee.Dyadic`, see `Scale.spending`, `Scale.cost`, `Scale.cost_binom`, `Scale.fits` and `parameters_exist` for the error estimates and the choice of parameters. `Referee.unrestricted_lower` quantifies over every admissible set. `Fidelity.same_pairs` and `Fidelity.same_minimum` identify the definitions. `Referee.minimum_lower`, `Referee.minimum_upper` and `Referee.green27` give the equivalent. The declaration in `Solution.lean` is `Green27.green_27.equivalent`.

### Acknowledgements

Mark Watson directed the project. OpenAI Codex contributed to the argument, the Lean proofs and the preparation of this paper.

## References

[1] E. G. Straus. Differences of residues (mod $p$). *Journal of Number Theory* **8** (1976), 40–42.

[2] B. Bedert. [On unique sums in Abelian groups](https://doi.org/10.1007/s00493-023-00069-w). *Combinatorica* **44** (2024), 269–298.

[3] B. Green. [100 open problems](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#problem.27), Problem 27 (2024).

[4] J.-L. Cao and Y. Yuan. A second-logarithm lower bound for sets with no unique sums. [arXiv:2608.06728](https://arxiv.org/abs/2608.06728) (2026).

[5] X. He. [A near-quadratic lower bound for sets with no unique sums](https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUS_edited.tex). Working draft, 21 July 2026. [Registered proof](https://palomar-registry.org/entry.html?id=PALOMAR-2026-08-18-000003&version=1).

[6] J. Hou and K. Yang. A near-quadratic lower bound for sets with no unique sums. [arXiv:2610.09349v1](https://arxiv.org/abs/2610.09349v1) (2026), [withdrawn in version 2](https://arxiv.org/abs/2610.09349v2).

[7] Z. Li. [The minimum size of sets with no unique sums](https://doi.org/10.5281/zenodo.25440649). Zenodo, 20 December 2026. [Lean formalization](https://github.com/lang1lang1/Green-Problem-27).

[8] YangKai0011. [Green27](https://github.com/YangKai0011/Green27/blob/54bd64feab4f545c771da3fed7fbef2b4b8edadf/Green27/FinalStatement.lean). Lean formalization of the order of growth (2026).

[9] M. Watson. [A short proof of the quadratic lower bound](https://github.com/mkwatson/green27-short-proof/tree/5d62379ad401a3ed2854c895eccb30aefffa9b7e) (2026).

[10] The Formal Conjectures authors. [Green's Open Problem 27](https://github.com/google-deepmind/formal-conjectures/blob/5f2098d5aa4410777edbbc2d49b5b8671eec7835/FormalConjectures/GreensOpenProblems/27.lean), revision `5f2098d` (2026).
