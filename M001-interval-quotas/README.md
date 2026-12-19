# Ultra-log-concavity for circular arc quotas

[中文](README-zh.md)

Place $n$ points on a circle. Each of finitely many arcs prescribes lower and upper bounds on the number of selected points it contains. Arcs may overlap. Among all $k$-subsets, let $p_k$ be the fraction meeting every bound. Can this fraction dip below the geometric mean of its neighbors?

No. For $1 \le k < n$ we have $p_k^2 \ge p_{k-1}p_{k+1}$, and the positive terms have no gaps. This includes intervals on a line. More generally, replace each quota indicator by a nonnegative log-concave function of the arc count with no internal zeros. The same conclusions hold for the average product of these factors. When $p_k>0$, equality holds exactly when weights are constant within each of the three layers and the three constants form a positive geometric progression.

## Proof idea

Keep the points shared by two sets in both outputs and deal the remaining points alternately around the circle. For inputs of sizes $k-1$ and $k+1$, this balances every arc and cannot decrease the product of weights. A summation lemma handles collisions. Marking one point and inducting gives the binomial normalization and the equality criterion. Rounding interpolated prefix counts fills gaps in the support.

## Lean 4

In namespace `InterestingMath.M001`, see [quota_ulc and arc_ulc](InterestingMath/M001/Arcs.lean), [quota_support and arc_support](InterestingMath/M001/Support.lean), and [arc_equality_iff](InterestingMath/M001/Equality.lean). Run from this directory with Elan installed.

```sh
lake exe cache get
lake build
lake env lean Check.lean
```

## References

These are related results and questions. Priority for the general statement is unverified.

- [Galvin and Zhang, Conjecture 1.8](https://arxiv.org/pdf/2408.12731#page=4) on dominating sets in powers of paths and cycles.
- [Halikias, Klartag and Slomka, Theorem 1.2](https://arxiv.org/pdf/1911.04392#page=1) on discrete midpoint inequalities.
