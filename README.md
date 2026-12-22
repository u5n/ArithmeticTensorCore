# Simultaneous adelic rank bounds at a fixed tensor cut

**Haozun Huang** · [ORCID 0009-0001-3656-0400](https://orcid.org/0009-0001-3656-0400) · [Citation](CITATION.cff) · [MIT licence](LICENSE)

How accurately can several low-rank matrices over different completions approximate the same global matrix? A tensor cut groups its indices into rows and columns. Once that cut is fixed, one nonzero minor constrains *all* the local approximations at once. The models can have different ranks, with no compatibility condition on their entries across places.

This branch selects exactly [ATG.simultaneous](Challenge.lean#L219) and [ATG.sharedCapacity](Challenge.lean#L257) in [comparator.json](comparator.json). It uses the seven-module [0.1.0 proof base](https://github.com/u5n/ArithmeticTensorCore/tree/79eb2a767e3632ae0081e6d6879387eeb642e39c). The [broader 0.2.0 library](https://github.com/u5n/ArithmeticTensorCore/tree/b2a73b4b40cf9e72127b32ba71001918d51483c5) contains the same two results and additional work outside this submission.

## What is proved

### A rectangular matrix over a number field

Let $A$ be a matrix with finite row and column sets over a number field $K$. Write $n=\mathrm{rank}(A)$ over $K$. Choose a finite set $S$ of finite places. Use Mathlib's product-formula normalization, in which finite absolute values already incorporate local degrees. At infinity the multiplicity $m_w$ is one at a real place and two at a complex place.

* At each infinite place $w$, every entry of $A$ has absolute value at most $B_w$.
* At each finite place outside $S$, every entry has absolute value at most one.
* At each $v\in S$, bound all entries by $H_v$ and choose $0\leq\delta_v\leq 1$. Let $Z_v$ have the same shape as $A$, with entries in the completion $K_v$. Every entry of the difference between the embedded $A$ and $Z_v$ has norm at most $H_v\delta_v$.

[ATG.simultaneous](Solution.lean) bounds the combined loss of rank, computing each local rank over its own completion.

$$
1\leq
\prod_{w\mid\infty}(n!B_w^n)^{m_w}
\prod_{v\in S} H_v^n\delta_v^{\max(0,n-\mathrm{rank}(Z_v))}.
$$

Lean quantifies the local families over all finite places and tests the approximation only on $S$. The exponents use truncated subtraction of natural numbers. A local rank of at least $n$ contributes exponent zero. At zero radius the convention $0^0=1$ allows exact models, and a positive rank loss is impossible. For rank zero, including empty shapes, the bound is an equality. An empty $S$ gives an empty finite product equal to one.

### A shared label with nonzero weights

Take a finite label set $D$ of size $N$. The matrix is diagonal with coefficients $a_x\in K$ all nonzero. At each selected place the model is a product $L_v R_v$ through a space of dimension $d_v$, so its rank is at most $d_v$. Use the same finite integrality, radius and entrywise error conditions as above, with $H_v\geq 0$ bounding every coefficient at that place. The exact determinant replaces the estimate at infinity, so no $B_w$ is required. [ATG.sharedCapacity](Solution.lean) gives

$$
1\leq
\prod_{w\mid\infty}\left(\prod_{x\in D}|a_x|_w\right)^{m_w}
\prod_{v\in S} H_v^N\delta_v^{\max(0,N-d_v)}.
$$

The intermediate dimension can be zero or exceed the label count. The empty label set gives equality. Unit coefficients give the identity block of a shared index.

## Why several places matter

For a researcher studying simultaneous Diophantine approximation of matrices, an integral matrix of rank $n$ over the rationals gives a useful test. Suppose its entries have ordinary absolute value at most $B$. At primes $p$ let the error be at most the inverse of $p^{e_p}$ for nonnegative integers $e_p$, and let the local ranks be $r_p$. Taking all finite scales equal to one gives

$$
\prod_{p\in S}p^{e_p\max(0,n-r_p)}\leq n!B^n.
$$

The product can rule out a combination of precisions that passes each separate one-prime inequality. The following two calculations illustrate the statements by hand.

**A rectangular equality case.** Take the two rows $(3,3,3)$ and $(3,-3,3)$. The first two columns have determinant $-18$, so the rank is two. At 2 use the all-threes matrix of rank one. The only error is $-6$, of 2-adic norm $1/2$. At 3 use the zero matrix, of rank zero, with error norm $1/3$. The required product is $2\cdot 3^2=18$, exactly $2!\cdot 3^2$. Tightening the 2-adic radius to $1/4$ raises the product to 36, even though the separate costs 4 and 9 are each at most 18.

**Sharpness for arbitrary diagonal deficits.** Over the rationals, choose any finite collection of distinct primes. For each $p$ choose a subset $T_p$ of the labels and a positive integer $e_p$. Set

$$
a_x=\prod_{p\in S,x\in T_p}p^{e_p}.
$$

At $p$, zero out precisely the diagonal entries indexed by $T_p$. The remaining diagonal factors through its retained coordinates. The error is at most $p^{-e_p}$, and each deleted entry has exactly this norm. All finite scales are one. The archimedean determinant is $\prod_{p\in S}p^{e_p|T_p|}$, so the bound is attained for all these choices at once. Increasing any positive deficit exponent with the other factors fixed would fail on this family.

[ImportCheck.lean](ImportCheck.lean) supplies separate machine-checked examples. It realizes equality for the diagonal with coefficients 1 and 2, excludes all one-dimensional factorizations at the squared radii, and forces a full-rank local model of the two-by-two identity at those radii.

## How the Lean proofs work

1. [Cut](ArithmeticTensorCore/Cut.lean) chooses independent spanning rows, then repeats the selection on the transpose of that row submatrix. This produces one nonzero minor of order $n$ over $K$.
2. [Local](ArithmeticTensorCore/Local.lean) expands its determinant by multilinearity in the rows, writing each row as a model row plus an error row. In a nonzero term the chosen model rows must be independent. Restricting a matrix to the minor cannot increase its rank. Each remaining row contributes a factor of the radius. The ultrametric inequality bounds the model entries by the target scale and the determinant sum by its largest term.
3. [Adelic](ArithmeticTensorCore/Adelic.lean) applies the product formula to the same minor everywhere. Omitting integral places can only increase the product. At infinity the Leibniz expansion bounds the determinant by the sum of $n!$ terms.
4. [Transfer](ArithmeticTensorCore/Transfer.lean) applies the square determinant bound directly to the weighted diagonal. It uses the rank bound for a matrix product and monotonicity of powers on the unit interval to substitute the intermediate dimension.

## Scope and provenance

The minor argument and shared-index block adapt [OpenAI, *Arithmetic tensor geometry*](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf), especially Theorem 2.1 and §16. The statements here use independent local models and entry bounds at infinity. The original two-error Frobenius-norm estimate, geometric wire costs and asymptotic transfer are outside the claims. [ANCHORS.md](ANCHORS.md) maps each step and the separate radial calculation to its source. Mathematical novelty is unknown. [NOVELTY.md](NOVELTY.md) records a dated search and overlap with earlier Lean work.

Haozun Huang directed the project and is responsible for maintenance. OpenAI Codex generated the Lean proofs, tests and documentation and ran automated checks. No independent human review is claimed. The permitted axioms are `propext`, `Quot.sound` and `Classical.choice`. See [formalization.yaml](formalization.yaml) for the production record.

## Using the library

```lean
import ArithmeticTensorCore

open ArithmeticTensorCore
#check rank_budget
#check crossing_bound
#check global_defect
#check network_bound
```

The public entry point depends on Mathlib and this library. The two Comparator modules are separate from the downstream API. The following table includes supporting results outside the two compared statements.

| Module | Start here | Use |
|---|---|---|
| [Cut](ArithmeticTensorCore/Cut.lean) | `row_frame`, `maximal_minor`, `rank_directSum`, `rank_tensor`, `rank_restrict_le`, `rank_map` | Rectangular factorization, exact rank calculus and extension of scalars |
| [Local](ArithmeticTensorCore/Local.lean) | `det_rank_defect` | Row-dependent scales over an arbitrary ultrametric normed field |
| [Adelic](ArithmeticTensorCore/Adelic.lean) | `adelic_rows`, `minor_budget`, `rank_budget` | Compare local models at any chosen minor or at global rank |
| [Transfer](ArithmeticTensorCore/Transfer.lean) | `crossing_bits`, `sum_bits`, `weighted_bound` | Crossing alphabets, binary sum rule and repeated label blocks |
| [Prices](ArithmeticTensorCore/Prices.lean) | `Approximation.exists_rank_gt`, `network_bound` | Natural-log prices, rank witnesses and sums of restricted Kronecker products |
| [Size](ArithmeticTensorCore/Size.lean) | `binarySize`, `normalized_defect`, `global_defect` | Entry-derived joint denominator and degree-normalized estimate in bits |
| [Frequency](ArithmeticTensorCore/Frequency.lean) | `Window.band_capacity`, `Window.split`, `Window.join_cost`, `Approximation.capacity_bound` | Rectangles integrated against the rescaled radial density |

## Verification

Use Lean 4.36.0 with the committed manifest. A fresh checkout can fetch the Mathlib cache with `lake exe cache get`. Run these commands individually.

```sh
lake --wfail build
lake --wfail lean ImportCheck.lean
lake --wfail lean AxiomAudit.lean
lake --wfail lean ChallengeAudit.lean
```

[Challenge](Challenge.lean) is a self-contained, proved specification with Mathlib-only imports. [Solution](Solution.lean) proves the same signatures through the reusable implementation. Both modules declare the two target names and must be checked separately. On Linux with bubblewrap, run `lake comparator`. See [verification notes](VERIFICATION.md) for the actual local procedure, logs, and resource limits.
