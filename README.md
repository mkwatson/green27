# The minimum size of a set with no unique sums

Let $p$ be an odd prime. How small can a set $A\subseteq\mathbb F_p$ be if every sum in $A+A$ has at least two distinct unordered representations? We require $|A|\ge 2$ and allow doubles. Write $m(p)$ for the minimum and $T=\log_3 p$.

[Cao and Yuan](https://arxiv.org/abs/2608.06728) proved the upper bound $m(p)\le (1/2+o(1))T^2$. [Li](https://doi.org/10.5281/zenodo.25440649) proved that $m(p)$ has order $T^2$ and found the leading constant for sumsets of weakly ternary-balanced sets. [Our paper](https://doi.org/10.5281/zenodo.25604343) proves the matching lower bound for every set with no unique sums. Thus, as $p$ tends to infinity through primes,

$$
m(p)\sim \frac12 T^2.
$$

The proof and a guide to the Lean declarations are available in [PDF](GREEN27.pdf), [Markdown](GREEN27.md) and [LaTeX](GREEN27.tex).

**[Inverse theorem](INVERSE.md).** If $A$ has no unique sums and $|A|\sim m(p)$, there is a progression-free set $C\subseteq A$ such that $A$ differs from a translate of $C+C$ in $o(|A|)$ elements.

**[Second term](SECOND.md).** Put $D=m(p)-T^2/2$. For every $\varepsilon>0$ and all sufficiently large primes,

$$
(3/2-\varepsilon)T\le D\le (2\lfloor\log_2 T\rfloor+56)T.
$$

Let $b(p)$ be the least size of a [weakly ternary-balanced seed](SECOND.md#the-minimum-seed) with at least two elements. We prove $D\sim (b(p)-T+1/2)T$. For primes with $4p=3^n+1$, the [linear term](SECOND.md#primes-with-a-linear-second-term) is $D=(1/2+\log_3 4+o(1))T$.

Within the two-column family, the optimal error has order $T\log T$.

**[Density theorem](DENSITY.md).** For every fixed real $C$, the primes with $D\le CT$ have relative density zero. Thus $D/T$ tends to infinity along almost all primes.

**[Finite groups](GROUPS.md).** Let $G$ be abelian of order $N\ge 3$. As the least odd prime divisor $p$ of $N$ grows, I get $m(G)\sim \tfrac12(\log_3 p)^2$ for odd $N$ and $m(G)\sim 2\log_2 p$ for $N\equiv 2\pmod 4$. If $4\mid N$, the answer is four, or three if $3\mid N$.

## Verification

With Lean and Mathlib 4.35.0, run

```sh
lake exe cache get
lake build
lake env leanchecker --fresh -v Solution
lake env leanchecker --fresh -v Sign
```

[Solution](Solution.lean) proves `Green27.green_27.equivalent`. The default build also checks [Stability](Stability.lean), [Second](Second.lean), [Beat](Beat.lean), [Sign](Sign.lean) and [Density](Density.lean). The separate [Challenge](Challenge.lean) contains the only `sorry` and can be built with `lake build Challenge`.

An independent agent checked the statement against [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/5f2098d5aa4410777edbbc2d49b5b8671eec7835/FormalConjectures/GreensOpenProblems/27.lean) and replayed the proof before pruning. See the [formalization record](formalization.yaml). No human review is claimed.

## Credits and license

Mark Watson directed the project. OpenAI Codex contributed to the argument, Lean proofs and paper.

Original material is [MIT licensed](LICENSE). Definitions adapted from Formal Conjectures retain their [Apache 2.0 license](FormalConjecturesForMathlib/LICENSE). See [NOTICE](NOTICE).
