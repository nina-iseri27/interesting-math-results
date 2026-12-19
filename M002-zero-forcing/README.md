# When does a greatest connected zero forcing polynomial exist?

[中文](README-zh.md) · [Lean theorems](InterestingMath/M002/Threshold.lean)

For a tree with $n$ vertices and $p$ leaves, let $z_k$ count the connected zero forcing sets of size $k$. A greatest tree must maximize all the $z_k$ simultaneously among trees with the same $n,p$. Ties are allowed.

**For $p\ge 6$ and $n\ge p+1$, a greatest tree exists exactly when**

$$n < N_s(p) = p+3+\lfloor p/3\rfloor.$$

In particular, once a greatest tree ceases to exist, it never returns. This answers Conjectures 6.1 and 6.2 of Sanjay Mukherjee and Papi Ray, [*On the connected zero forcing polynomial of finite trees*, v4, §6](https://arxiv.org/pdf/2611.10985v4#page=23). Theorem 5.16 proves eventual absence, and Proposition 5.17 treats $p=5$. We make no priority claim.

For example, take six leaves. At order 10, two adjacent vertices each carrying legs of lengths $1,1,2$ give the greatest counts $(9,18,15,6,1)$ for sizes 6 through 10. At order 11 the maximal vectors for sizes 6 through 11 are $(6,21,28,18,6,1)$, $(8,24,28,17,6,1)$, and $(9,24,27,17,6,1)$. None dominates the other two.

## What Lean counts

The proof uses the stem and leg coordinates of [§3, Theorem 3.5](https://arxiv.org/pdf/2611.10985v4#page=7). The graph interpretation is given here. The Lean development starts with those coordinates.

* The stem is the minimal subtree spanning the vertices of degree at least three. Group the pendant paths (legs) by their stem vertex, keeping empty groups. A leg of length $a$ contributes $a$ vertices outside the stem. In [LongDefs.lean](InterestingMath/M002/LongDefs.lean) it is stored as $a-1$. A single group is allowed. Otherwise two groups must each have at least two legs, since both ends of any longest stem path are branching vertices. These conditions suffice. Put two such groups at the ends of a path, the others in its interior, and attach the given legs.
* A connected initial set that misses a branching vertex leaves at least two components beyond it entirely uncolored. Even after that vertex is colored, it cannot force into either component. Thus the whole stem is required. On each leg the selected vertices form an initial segment. At most one leg per group can be completely absent, for the same forcing obstruction. Conversely, extend all nonempty segments, then force along each remaining leg.
* [Count.lean](InterestingMath/M002/Count.lean) counts these choices individually by the number of missing vertices. Legs remain distinguishable even at equal lengths. The theorem `count_eq_coeff` identifies the counts with the coefficients of the reversed polynomial. Equal counts for different stem shapes justify working with one representative for each grouping.

## Proof outline

Write $d=n-p$. For $d<p$, transferring one vertex from a leg of length at least three to a unit leg never decreases a coefficient. With $s$ unit legs and $b$ length-two legs at a stem vertex, its factor after removing the global $x^p$ is

$$F(s,b)=(x+s)(1+x)^b+b(1+x)^{b-1},$$

where the second term vanishes for $b=0$. The parameters add as $p=\sum(s+b)$ and $d=\sum(1+b)$.

* If $3d-p\le6$, local splits and balancing reduce the comparison to linear factors and a short [table](InterestingMath/M002/SmallTable.lean). At $3d-p=6$ the greatest product is $F(2,1)^2(x+3)^{d-4}$.
* If $3d-p>6$ and $d<p$, the constant coefficient forces group sizes in $\{2,3,4\}$ with at most two twos after splitting fours. Local replacements improve the value at $10$ or $1/2$, contradicting simultaneous maximality.
* If $d\ge p$, a single group loses at size $p$ to a split into $2$ and $p-2$ legs. A tree with several groups loses to a balanced single group at the first omission count sensitive to its shortest leg.

## Reproduction

Use Lean and Mathlib v4.33.0 with the included manifest. From this directory, with Elan installed, run

```sh
lake exe cache get
lake build
lake env lean Check.lean
```

The main declarations are `InterestingMath.M002.maximum_iff`, `InterestingMath.M002.no_return`, and `InterestingMath.M002.exact_threshold`. [Check.lean](Check.lean) prints their types and checks dependencies. Only `propext`, `Classical.choice`, and `Quot.sound` are expected.
