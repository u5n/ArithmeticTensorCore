# Search record and scope

## Version 0.2.0

The [source concordance](ANCHORS.md) distinguishes the new finite statements from their geometric motivation. [Upstream 382](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/docs/382.md) limits the listed Comparator targets for Hodge filtrations and monodromy. [Upstream 386](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/docs/386.md) records the higher symmetric power exclusion and the dimension bound for [TateDivisorsSurface](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/ComparatorChallenges/TateDivisorsSurface.lean#L327-L346). Scope statements do not rule out related internal lemmas, independent implementations or future extensions.

I looked for three specific features. The first was a weight-count inequality plugged into a product formula for actual completion-valued matrices. The second was the combination of a pencil, an eigenvector lift and weighted descent for divisors. The third was a two-sign estimate for a triangular prime-power sum with an explicit analytic hypothesis. I found no identical package in the screened records. The individual ingredients include standard facts, especially equivariance, rank-nullity, injective restriction between equal-dimensional spaces and the local order of a derivative. No global priority or exclusivity claim follows.

### Registry and related work

The [initial receipts](audit/initial-v2.csv) and [closing receipts](audit/closing-v2.csv) cover queries on 21 December 2026 UTC. They retain request URLs, hashes and times. The API moved from revision 3677 with 3,725 results to 3679 with 3,727. The nine result counts stayed constant. See [initial matches](audit/initial-v2-matches.csv), [closing matches](audit/closing-v2-matches.csv) and [title screen](audit/v2-screen.csv). Counts are per query and include overlap.

| Palomar query | Entries on each pass | Interpretation |
|---|---:|---|
| adelic, hodge filtration, filtered tensor, weak lefschetz | 0 each | Empty searches in these snapshots only |
| arithmetic tensor | 7 | Broad matches, including matrix and tensor results |
| monodromy | 5 | Includes fundamental group topics |
| frobenius graph | 8 | Zero occurrences of the literal phrase in the returned entry JSON |
| tate | 8 | Broad token matches |
| tate conjecture | 1 | A multi-topic record headed by Deligne's group scheme theorem |

The GitHub Lean repository searches returned two Hodge filtration and seven Tate conjecture repositories. The closing pass also found two for symmetric powers and none for Frobenius graph. [adamtopaz/tate-conjecture](https://github.com/adamtopaz/tate-conjecture) treats divisors in characteristic zero. Our input is a section argument from the positive-characteristic paper. Its abstract maps allow examples in characteristic zero. [PalomarArchive](https://github.com/PalomarArchive) returned two related repository names on the broader search, on absolute Hodge and minimal Lefschetz collections. The two new passes also located the upstream repositories listed below.

On the Zenodo prefix of DataCite, quoted phrases combined with Lean returned seven Hodge filtration records on both passes and 120 then 121 Tate conjecture records. The closing search covered both Tate pages. OpenAIRE gave 2 and 34, then 2 and 35. A [q-Hodge filtration record](https://doi.org/10.5281/zenodo.25166586) and [odd symmetric powers over CM fields](https://doi.org/10.5281/zenodo.25322319) illustrate adjacent problems. The arXiv queries returned no entries. Neither phrase appeared among the 96 Lemmata records.

Hexagon returned zero article rows with quotes around either phrase. Unquoted closing queries returned four rows for Hodge filtration, 32 for Tate conjecture and five for Frobenius graph. Adjacent records include [periods of 1-motives](https://hexagonmath.org/2612.01738v1), [Frobenius correspondences](https://hexagonmath.org/2612.04324v1) and [integral Tate classes on mirror quintics](https://hexagonmath.org/2612.03724v1). These are metadata comparisons. Counts reflect the observed search interfaces, including their tokenization and indexing delays.

## Version 0.1.0 search history

**Finding.** I found no matching Lean statement for either [compared result](Challenge.lean#L220) in the records inspected. Both quantify over finite places of an arbitrary number field and use matrices over the corresponding completions. The first bounds simultaneous rank losses of rectangular matrices. The second uses the exact archimedean determinant of a weighted label and a separate factorization dimension at each place. A principal test was whether a candidate derives the product inequality from entrywise errors and ranks.

There is definite mathematical overlap in supporting results. Block diagonal and Kronecker ranks are already formalized, as are parts of the fixed-cut rank argument. These elementary facts are proved here to support a standalone Mathlib import. Neither a zero mathematical overlap percentage nor a priority claim is justified. This search covered public metadata, file lists and selected source files. It cannot exclude unindexed code or differently phrased results.

### Registry

The two main [Palomar API](https://data.palomar-registry.org/api/v1/results) passes began on 21 December 2026 at 20:43 and 21:37 UTC, both on 22 December in UTC+8. The initial six terms saw revision 3671 with 3,719 results. Two supplementary terms saw revision 3673 with 3,721 results. All closing queries saw revision 3677 with 3,725 results.

| Query | Initial entries | Closing entries | Literal phrase in closing entry JSON |
|---|---:|---:|---:|
| [arithmetic tensor](https://data.palomar-registry.org/api/v1/results?q=arithmetic%20tensor) | 7 | 7 | 0 |
| [adelic](https://data.palomar-registry.org/api/v1/results?q=adelic) | 0 | 0 | 0 |
| [hodge filtration](https://data.palomar-registry.org/api/v1/results?q=hodge%20filtration) | 0 | 0 | 0 |
| [monodromy](https://data.palomar-registry.org/api/v1/results?q=monodromy) | 5 | 5 | 5 |
| [frobenius graph](https://data.palomar-registry.org/api/v1/results?q=frobenius%20graph) | 8 | 8 | 0 |
| [tate](https://data.palomar-registry.org/api/v1/results?q=tate) | 8 | 8 | 8 |
| [spectral height](https://data.palomar-registry.org/api/v1/results?q=spectral%20height) | 5 | 5 | 3 |
| [rank defect](https://data.palomar-registry.org/api/v1/results?q=rank%20defect) | 8 | 8 | 0 |

Counts use the returned `entries` arrays. No response had a next page. The last column uses a separate case-insensitive substring test. For example, the first query retrieved records on matrix multiplication and tensor-product additivity. The spectral-height total also illustrates why returned counts alone are unreliable measures of scope. See [entry IDs per query](audit/registry.csv) and [titles, source repositories and commits](audit/registry-candidates.csv).

### Six other channels

| Channel | Checks on both passes | Interpretation |
|---|---|---|
| GitHub REST | [Lean repositories](https://api.github.com/search/repositories?q=%22arithmetic%20tensor%22%20language%3ALean&per_page=100) returned 13, [adelic + tensor](https://api.github.com/search/repositories?q=%22adelic%22%20%22tensor%22%20language%3ALean) returned 2. The four requested projects or organizations are detailed below. | Several adjacent projects already cover the dyadic problem, ordinary rank laws or scalar comparisons. |
| DataCite | [Zenodo prefix 10.5281](https://api.datacite.org/dois?prefix=10.5281&query=%22arithmetic%20tensor%22&page%5Bsize%5D=100) gave 197 distinct DOI records over two pages per pass. | These include versions and concept DOIs for the same works. See the comparisons below. |
| OpenAIRE | [Publications search](https://api.openaire.eu/search/publications?keywords=%22arithmetic%20tensor%22&format=json&size=50) gave 81 distinct internal record IDs across two pages per pass. | Screened metadata for rank defects, adelic ranks and related names. An optional Graph endpoint returned HTTP 405. The publication results were available. |
| Hexagon | [Search](https://hexagonmath.org/search?q=arithmetic+tensor&per_page=100) returned 33 record rows per pass. | [Planar cut-rank defects](https://hexagonmath.org/2612.02431v1) concern integrating across planar cuts. [Integral restrictions](https://hexagonmath.org/2612.04054v1) concern integer restrictions of diagonal tensor powers. |
| arXiv | [Phrase query](https://export.arxiv.org/api/query?search_query=all:%22arithmetic%20tensor%22&max_results=50) returned four entries per pass. | [A discussion of sharing information](https://arxiv.org/abs/2612.21913) was relevant background. No matching Lean implementation was identified. |
| Lemmata | [Index](https://lemmata.iol.berlin/lemmata.json) returned 96 entries per pass, eight containing “tensor” in serialized metadata. | No literal “arithmetic tensor” or “adelic” match. A neighboring item concerns [asymptotic tensor rank](https://lemmata.iol.berlin/abs/2610.00005). |

The screen also checked variants of rank defect, simultaneous local rank, finite-place rank, minor budget, adelic rank, sharedCapacity and rank shortfall. These searches cover indexed descriptions and selected documentation. A term match alone did not qualify as a matching theorem.

#### Upstream source checks

* [openai/math at 25d68c0](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean) returned a truncated recursive tree with 54,906 paths. Five [additional complete subtrees](audit/subtrees.csv) covered LinearAlgebra, NumberTheory, ArithmeticGeometry, InformationTheory and ThreeFlat. The [scope statement](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/docs/382.md#scope) is about Comparator coverage. In particular, [BlockDiagRank](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/BlockDiagRank.lean) and [KroneckerRank](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/KroneckerRank.lean) have the same underlying rank laws as two library lemmas. Here both follow from rectangular rank factorizations and maximal minors. [TensorRate](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/TensorRate/Rank.lean) treats spectral evaluations, and [FiniteAdelicComparison](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Quaternion/Arithmetic/FiniteAdelicComparison.lean) concerns adelic places in a quaternion development. [385](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/docs/385.md) and [386](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/docs/386.md) document other scopes.
* [PalomarArchive](https://api.github.com/search/repositories?q=org%3APalomarArchive%20tensor) returned three repository hits on both passes, covering PLDR-LLM tensor geometry, MDS tensors and neural tensor rank. The general organization listing returned HTTP 403. Repository search can miss work whose description omits the query term.
* [anthropics/formal-math at 6bb031d](https://github.com/anthropics/formal-math/tree/6bb031d7ecd6f25331359cd20e5d4333f389da9b) returned 7,587 paths without truncation, including tensor files in the lattices development. No matching comparison was identified by the path screen.
* [mathcommunity/oai-math-revised at f0a646a](https://github.com/mathcommunity/oai-math-revised/tree/f0a646a3f3e5a4e1214f78ce7cbe647ce76b752f) returned 55,071 paths with truncation. No matching comparison appeared in the scanned subset.

On the closing pass GitHub rate-limited repeated recursive tree requests. [Repository search and Git HEAD checks](audit/github-refresh.csv) located all three repositories, including the community fork with `fork:true`. All three HEADs still matched the first trees. Raw source and project documentation remained available. No exhaustive full-text comparison of those monorepos is claimed.

#### Nearby statements

* [lean-two-error-rank](https://github.com/Hatakuwatsuki/lean-two-error-rank) already gives the dyadic fixed-cut Theorem 2.1 and a two-site supremum. There is shared mathematics in the crossing blocks and minor argument. Our estimates have separate local matrices over completions and omit the distinguished complex Frobenius error.
* [adelic_tensor_capacity](https://github.com/tonerio/adelic_tensor_capacity) includes scalar root products, Gram estimates and dyadic comparisons. Our proof extracts a nonzero minor from a rectangular matrix and derives the missing powers of the radii by multilinearity. It uses Mathlib's number-field product formula.
* [ArithmeticTensorGeometry](https://github.com/ItoMasaki/ArithmeticTensorGeometry) reports placed tensor examples and certificate checks. [Studies in Arithmetic Tensor Geometry](https://github.com/shuiyue-cmyk/arithmetic-tensor-geometry/tree/HEAD/lean) lists transfer barriers under arithmetic and spectral hypotheses. Here the two target theorems require entry and approximation bounds, with no transfer estimate assumed.
* [Polynomial readings](https://doi.org/10.5281/zenodo.25481085) use coefficient minors in a window model. [Simultaneous composite cuts](https://doi.org/10.5281/zenodo.25188614), [ordinary tensor rank and Steinitz obstructions](https://doi.org/10.5281/zenodo.25181257) and [minimum flattening rank](https://doi.org/10.5281/zenodo.25135691) use the two-error setting. [A fixed-prime criterion](https://doi.org/10.5281/zenodo.25228538) studies entropy and measured lattices. [Integral images](https://doi.org/10.5281/zenodo.25282862) studies joint realization of measured data. These distinctions come from the records, without a line-by-line audit of all supporting code.

## Exclusions

| Prior scope | Boundary in this package |
|---|---|
| Project 05, P33 §15 | No Witt jets, optimization, packing, slopes, rounding, joint mixes or §15 corollaries. The radial calculation uses only §§8 and 10. |
| Project 05, P34 | No carry, conductor, gap, length or Frobenius valuation implementation. No P34 result is claimed. |
| [Hilbert-space prices](https://github.com/abenenson/hilbert-tensor-prices) | No Hilbert limit or Gaussian-width realization. |
| [Spectral books](https://github.com/zariuq/spectral-books) | No flat law or port of the OAI development. Elementary matrix rank identities are shared mathematics. |
| [Tensor spectrum](https://github.com/kitdev-ai/tensor-spectrum-lean) | No Strassen spectrum or Euclidean realizability. Basic flattening laws recur. |
| [Shared-label prices](https://github.com/macklpgr/shared-label-prices) | No polygon geometry, residue tests or classification of geometric prices. Label costs here use finite-place errors. |
| [Hyperbolic prices](https://github.com/alirezmota-zo/tensor-prices-on-real-hyperbolic-spaces) | No hyperbolic realization or metric-space construction. |
| [Guicong Li](https://doi.org/10.5281/zenodo.25410187) | No non-submodular query-pricing cone or cutoff theorem. |
| [Eto v2](https://hexagonmath.org/2612.04265v2) | No asymptotic two-error preorder. |
| [Joint mixes](https://github.com/jaakkokulhia/mixes-lean) | No continuous or discrete mixability construction. |

No code from these projects is imported. The boundary for Project 05 follows its supplied scope description. That workspace was left untouched. The search receipts give UTC request times, URLs, HTTP statuses and SHA-256 hashes of the downloaded bodies in the [initial](audit/before.csv), [supplementary](audit/extraBefore.csv), [closing](audit/after.csv) and [closing supplementary](audit/extraAfter.csv) passes. They identify the observations without redistributing third-party archives.
