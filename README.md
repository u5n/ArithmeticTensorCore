# ArithmeticTensorCore

**Haozun Huang** · [ORCID 0009-0001-3656-0400](https://orcid.org/0009-0001-3656-0400) · [Citation](CITATION.cff) · [Release instructions](RELEASE_V010_STEPS.md)

**How accurately can several low-rank local matrices reproduce the same global matrix?** Fix a cut of a tensor and group its indices into rows and columns. The global entries lie in a number field. The approximants can be chosen separately over its finite completions.

```lean
import ArithmeticTensorCore

open ArithmeticTensorCore
#check rank_budget
#check global_defect
#check crossing_bound
#check network_bound
```

The entry point imports Mathlib and this library's source modules. Neither the OpenAI monorepo nor the Comparator modules are dependencies of the public API. A downstream Lake project can pin a checkout of this directory as a dependency.

## What is proved

Write $n=\operatorname{rank}A$. At each selected place $v\in S$, every entry of $A$ has absolute value at most $H_v$, and the entrywise error of $Z_v$ is at most $H_v\delta_v$ with $0\leq\delta_v\leq1$. Outside $S$ the finite-place entries are integral. At each infinite place $w$ the entries are bounded by $B_w$.

The first target [ATG.simultaneous](Challenge.lean#L219) gives

$$
1\leq
\prod_{w\mid\infty}(n!B_w^n)^{m_w}
\prod_{v\in S} H_v^n\delta_v^{\max(0,n-\operatorname{rank} Z_v)}.
$$

Here $m_w$ is 1 at a real place and 2 at a complex place. Finite absolute values use Mathlib's product-formula normalization. In the proof, choose one nonzero maximal minor globally. In the row expansion over the completion, a nonzero term can use at most $\operatorname{rank} Z_v$ approximant rows. Every other row contributes an error factor. The ordinary triangle inequality at infinity and the ultrametric inequality elsewhere give the two parts of the bound.

For [ATG.sharedCapacity](Challenge.lean#L257), the target is the diagonal block of a shared label with nonzero coefficients $a_x$. Its determinant has absolute value $\prod_x |a_x|_w$. This replaces the entire $n!B_w^n$ factor. Local maps through $m_v$ coordinates incur the exponent $\max(0,n-m_v)$. The weighted version permits different nonzero amplitudes. Setting them all to one recovers the shared-label block.

For example, the diagonal matrix with entries 1 and 2 can be approximated by retaining just its first coordinate above 2. The normalized finite error product is 1/2. The archimedean determinant is 2, so the bound is tight. [ImportCheck.lean](ImportCheck.lean) also rules out all rank-one factorizations at the squared radii.

The library also derives the costs from the matrix itself. Put $d=[K:\mathbb Q]$, $H_v=\max(1,\max_{ij}|A_{ij}|_v)$, and $B=\max(1,\max_{wij}|A_{ij}|_w)$ over all infinite places. The quantity `binarySize A` equals $\log_2 B + d^{-1}\sum_{v\text{ finite}}\log_2 H_v$. The theorem `global_defect` proves

$$
\frac{1}{d}\sum_{v\in S}\max(0,n-\operatorname{rank} Z_v)\log_2(1/\delta_v)
\le \log_2(n!) + n\,\operatorname{binarySize}(A).
$$

It suffices to supply positive relative radii at most one and the entrywise errors at the sampled places. The proof finds the remaining denominator primes and charges each only once.

## Interfaces

| Module | Start here | Use |
|---|---|---|
| [Cut](ArithmeticTensorCore/Cut.lean) | `row_frame`, `maximal_minor`, `rank_directSum`, `rank_tensor`, `rank_restrict_le`, `rank_map` | Rectangular factorization, exact rank calculus and extension of scalars |
| [Local](ArithmeticTensorCore/Local.lean) | `det_rank_defect` | Row-dependent scales over an arbitrary ultrametric normed field |
| [Adelic](ArithmeticTensorCore/Adelic.lean) | `adelic_rows`, `minor_budget`, `rank_budget` | Compare local models at any chosen minor or at global rank |
| [Transfer](ArithmeticTensorCore/Transfer.lean) | `crossing_bits`, `sum_bits`, `weighted_bound` | Crossing alphabets, binary sum rule and repeated label blocks |
| [Prices](ArithmeticTensorCore/Prices.lean) | `Approximation.exists_rank_gt`, `network_bound` | Natural-log prices, rank witnesses and sums of restricted Kronecker products |
| [Size](ArithmeticTensorCore/Size.lean) | `binarySize`, `normalized_defect`, `global_defect` | Entry-derived joint denominator and degree-normalized estimate in bits |
| [Frequency](ArithmeticTensorCore/Frequency.lean) | `Window.band_capacity`, `Window.split`, `Window.join_cost`, `Approximation.capacity_bound` | Rectangles integrated against the rescaled radial density |

The algebra begins after a cut has been chosen. The two sides may undergo arbitrary linear maps. Repeated internal assignments are modeled by surjections. No geometric realization of a spectral family, full two-error theorem, asymptotic transfer, or existence of a measurement system is asserted. All radii in logarithmic statements are strictly positive on the selected places. The multiplicative statements include zero and use the natural convention $0^0=1$.

## Verification

Use Lean 4.36.0 with the committed manifest. A fresh checkout can fetch the Mathlib cache with `lake exe cache get`. Run these commands individually.

```sh
lake --wfail build
lake --wfail lean ImportCheck.lean
lake --wfail lean AxiomAudit.lean
lake --wfail lean ChallengeAudit.lean
```

[Challenge](Challenge.lean) is a self-contained, proved specification with Mathlib-only imports. [Solution](Solution.lean) proves the same signatures through the reusable implementation. Both modules declare the two target names and must be checked separately. On Linux with bubblewrap, run `lake comparator`. See [verification notes](VERIFICATION.md) for the actual local procedure, logs, and resource limits.

[Statement concordance](ANCHORS.md) gives the source locations and changes. [Search record](NOVELTY.md) identifies related formalizations. [Metadata](formalization.yaml) records the AI-assisted workflow. This local MIT-licensed development has no claimed registration or editorial approval.
