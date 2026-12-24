# The minimum size of a set with no unique sums

Let $m(p)$ be the least size of a set $A\subseteq\mathbb F_p$ with at least two elements such that each sum in $A+A$ has at least two distinct unordered representations. We allow doubles. As $p$ tends to infinity through primes, we prove
$$
m(p)\sim \frac12(\log_3 p)^2.
$$

[Cao and Yuan](https://arxiv.org/abs/2608.06728) obtained the upper bound with this constant. [Li](https://doi.org/10.5281/zenodo.25440649) proved quadratic order and the asymptotic for a restricted family. Our lower bound applies to every such $A$.

The [paper](GREEN27.pdf) gives the proof and a guide to the Lean declarations. It is also available in [Markdown](GREEN27.md) and [LaTeX](GREEN27.tex).

If $A$ has no unique sums and $|A|\sim m(p)$, the [inverse theorem](INVERSE.md) gives a progression-free subset $C\subseteq A$ such that $A$ differs from a translate of $C+C$ in $o(|A|)$ elements.

**[Second-order bounds](SECOND.md).** Write $T=\log_3 p$. For $\lfloor T\rfloor\ge160003$ we prove

$$
m(p)-T^2/2\le T^{3/2}+3T^{5/4}+163T.
$$

The coefficient $1$ is sharp within the cyclic construction. We also improve the effective lower bound. The sign of the unrestricted second term remains open.

## Verification

With Lean and Mathlib 4.35.0, run

```sh
lake exe cache get
lake build
lake env leanchecker --fresh -v Solution
```

[Solution](Solution.lean) proves `Green27.green_27.equivalent`. The default build also checks [Stability](Stability.lean) and [Second](Second.lean). The separate [Challenge](Challenge.lean) contains the only `sorry` and can be built with `lake build Challenge`.

An independent agent checked the statement against [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/5f2098d5aa4410777edbbc2d49b5b8671eec7835/FormalConjectures/GreensOpenProblems/27.lean) and replayed the proof before pruning. See the [formalization record](formalization.yaml). No human review is claimed.

## Credits and license

Mark Watson directed the project. OpenAI Codex contributed to the argument, Lean proofs and paper.

Original material is [MIT licensed](LICENSE). Definitions adapted from Formal Conjectures retain their [Apache 2.0 license](FormalConjecturesForMathlib/LICENSE). See [NOTICE](NOTICE).
