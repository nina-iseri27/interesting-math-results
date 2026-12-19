# How many maximal connected zero forcing polynomials can trees have?

[中文](README-zh.md) · [Mukherjee and Ray, arXiv:2611.10985v4, Conjecture 6.5](https://arxiv.org/pdf/2611.10985v4#page=23)

For trees with $n$ vertices and $p$ leaves, order the connected zero forcing polynomials coefficientwise. Let $m(n,p)$ count distinct maximal polynomials. This is the largest size of a pairwise incomparable family of maximal trees. We prove

$$m(n,p)\ge \left\lfloor\frac{p+1}{3}\right\rfloor
\qquad(p\ge5,\ n\ge 2p).$$

This quantifies the divergence interpretation of Conjecture 6.5. It makes no monotonicity assertion for consecutive leaf counts. The periodicity question in Conjecture 6.4 is separate.

## Coordinates

We use the stem and leg description in [§3 of the paper](https://arxiv.org/pdf/2611.10985v4#page=7). The stem is the smallest subtree containing every vertex of degree at least three. Its vertices index groups of pendant paths called legs. Keep empty groups. A single group is realizable. For multiple groups, at least two must have at least two legs, since both ends of any longest stem path are branching vertices. Conversely put two such groups at the ends of a path and all others inside. This realizes the prescribed stem.

A connected zero forcing set must contain every branching vertex. Otherwise at least two components beyond that vertex start entirely uncolored, and neither can receive the first force. Connectivity then forces the whole stem and a prefix of each leg. At most one prefix per group can be empty for the same reason. Conversely, extend all nonempty prefixes first. Each stem vertex then has at most one uncolored neighbor, so the remaining legs can be forced.

These graph reductions are on paper. Lean starts with the resulting list of groups, recording leg lengths minus one. It counts individual tuples of omitted suffixes by their total length $j$ in [Count.lean](InterestingMath/M002/Count.lean). Reversing coefficient order preserves comparisons for common $n$.

## Proof

Fix $1\le g\le\lfloor(p+1)/3\rfloor$. Maximize the product of at most $g$ nonnegative parts summing to $p$. A maximizer has no zero or one. If it has $h<g$ parts, then $p\ge3h+2$. Split a part $a\ge5$ into $2,a-2$, or replace two fours by $3,3,2$. Either increases the product. Thus every maximizer uses $g$ parts.

Use such a partition as group sizes. Distribute the $n-g$ leg vertices as evenly as possible among the $p$ legs. If unit legs occur, their number is at most $g$ because $n\ge2p$. Put them in separate groups. Any tree dominating this one must have at least $g$ stem vertices since the number of sets of size $p$ equals the product of its group sizes.

A competitor with more than $g$ stem vertices has smaller total leg length. Let its shortest length be $a$. Our tree has minimum length at least $a$ and strictly fewer legs of length $a$. Among weak compositions of $a+1$ omissions into $p$ parts, each leg of length $a$ rules out one composition. Our tree loses nothing else since two legs of one group cannot both be omitted within this budget. Hence the competitor loses strictly at this coefficient.

Choose a maximal tree above our tree in the finite order. Every representative of its polynomial has exactly $g$ stem vertices. Distinct choices of $g$ give distinct maximal polynomials.

## Lean 4

With Elan installed, run from this directory using the pinned Lean and Mathlib v4.33.0.

~~~sh
lake exe cache get
lake build
lake env lean Check.lean
~~~

The main declarations are [InterestingMath.M003.forced_stem, growth and unbounded](InterestingMath/M003/Growth.lean). The [finite order](InterestingMath/M003/Maximal.lean), [partition lemma](InterestingMath/M003/Parts.lean) and [uniform construction](InterestingMath/M003/Front.lean) are included. The M002 modules used here are bundled locally.
