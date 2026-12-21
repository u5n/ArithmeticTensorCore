# Statement concordance

Page numbers use the printed pages of the following PDFs. The [P19 release](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf) is in the December 11 directory. Its title page says December 9. The [P33 release](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/paper.pdf) supplies the separate radial convention.

| Source | SHA-256 of PDF |
|---|---|
| P19 | `532b755b3da3966c6bcca40d8fc0ecbace19c87170c0ee0eb41456185f763a68` |
| P33 | `d400b721522aebdc2983d95606d46dbabc8948c830ad9e5718b8d01ff70caa02` |

Both public results are finite adaptations. The cited proofs supply the steps indicated below. Neither PDF states either displayed Lean claim verbatim. The individual proof steps in Theorem 2.1 and the introductory paragraph on p. 6 have no separate result numbers. All public signatures use only standard Mathlib objects. There are no definitions for Comparator to fill in.

## Public statements

| Declaration | Precise mathematical source | What the proof establishes |
|---|---|---|
| [ATG.simultaneous](Challenge.lean#L219) | P19 §2, Theorem 2.1, p. 6, minor argument. §16.2, equation (16.4), p. 78, absolute values and entry heights. §16, Theorem 16.7(ii), p. 83, and Corollary 16.8, p. 85, finite-place and fixed-cut setting. | Extract a nonzero minor of order `A.rank` from the rectangular matrix. At v each missing rank forces another factor of the relative radius. At infinity sum the permutation bounds. Apply the product formula to that same minor at all places. The result has no polynomial family, asymptotic sequence or approximation at a distinguished embedding. |
| [ATG.sharedCapacity](Challenge.lean#L257) | P19 §2, identity blocks immediately before Theorem 2.1, p. 6. §3.1, pp. 7–8, restrictions and flattening ranks. §16, proof of Theorem 16.5, p. 81, use of cut rank. | Replace each unit diagonal coefficient by a nonzero field element. A local product through `Fin (m v)` has rank at most `m v`. The exact archimedean contribution of this minor is available. The model need only approximate its entries. |

## Private verification steps in Challenge

| Declaration | Source and role |
|---|---|
| [perm_estimate](Challenge.lean#L20) | P19 §2, Theorem 2.1, p. 6, minor upper bound. An elementary entrywise replacement for the singular-value estimate. |
| [det_le_rows](Challenge.lean#L28) | Same step, p. 6. Counting permutations gives a factorial. |
| [ultra_sum](Challenge.lean#L37) | P19 §16.1, p. 75, finite-place maximum convention. An auxiliary ultrametric sum inequality used for the p. 6 divisibility step. |
| [det_le_rows_ultra](Challenge.lean#L42) | P19 §2, Theorem 2.1, p. 6. The nonarchimedean determinant uses one maximum in place of a sum of magnitudes. |
| [count_errors](Challenge.lean#L48) | Same proof, p. 6, vanishing of terms with too many approximant rows. Restrict the independent rows of an invertible mixed matrix. |
| [det_rank_defect](Challenge.lean#L65) | Same proof, p. 6, multilinearity and number of divisible factors. Real-valued radii and row scales replace dyadic exponents. |
| [selectRows](Challenge.lean#L100) | Same proof, p. 6, selection of a nonzero minor. Choose independent rows spanning the row space. |
| [maximal_minor](Challenge.lean#L113) | Same proof, p. 6. Repeat selection after transposing. |
| [finite_product_bound](Challenge.lean#L133) | P19 §16.2, p. 78, place weights and joint denominators. Mathlib's product formula supplies the identity. Dropping omitted integral places increases the product. |
| [integral_det](Challenge.lean#L152) | P19 §16.2, (16.4), p. 78. Check omitted places on entries of a matrix. |
| [square_budget](Challenge.lean#L162) | P19 §2, p. 6, and §16.2, p. 78. Combine the local row count with the global identity for a nonzero determinant. |
| [minor_budget](Challenge.lean#L187) | P19 §2, Theorem 2.1, p. 6. Restricting the approximant cannot increase its rank. The local loss exponent uses truncated natural subtraction. |

## Checks against vacuity

[ImportCheck.lean](ImportCheck.lean) imports only the public library. It constructs a nonempty set of finite places of the rationals on which 2 has absolute value different from one. Its product of absolute values is proved to be 1/2.

* The target diagonal with coefficients 1 and 2 has rank two. Explicit one-column and one-row maps retain its first coordinate. Their residual satisfies the radius bound at every selected place. The sharp product is exactly one. Squaring every radius makes that product strictly smaller than one, so every such pair of maps misses the tighter bound at some entry.
* For the two-by-two identity, the general estimate proves that some local model must have rank two at the squared radii. Even with the factorial, rank at most one everywhere would imply 1 ≤ 1/2.
* The tests also evaluate a product of two identity cuts and a radial band. Empty formats, zero matrices, and empty place sets are permitted. In those cases a bound can reduce to equality. The arithmetic examples avoid all three degeneracies.

## Other library interfaces

P19 §3.1, pp. 7–8, and §16.1, equations (16.1)–(16.2), pp. 75–76, motivate the cut operations and binary price rules. They use matrix rank at a single cut. P19 §16.2, equation (16.4), p. 78, motivates the maximum at infinity and the degree-normalized joint denominator in `sizeOn`. The library proves that the places where any entry exceeds one form a finite set. `binarySize` evaluates (16.4) on that set. `global_defect` extends the local data by a zero approximant and relative radius one at each missing denominator prime, so the sampled places can be arbitrary.

P33 §8.1, Definition 8.1 and Theorem 8.2, pp. 82–83, describe profiles. The rescaled density used in [Frequency.lean](ArithmeticTensorCore/Frequency.lean) comes from P33 §10, Definition 10.2 and Theorem 10.3, p. 97. Definition 10.5, p. 98, gives a q-band. The code integrates on a fixed sector and proves the common-interval join and directed defect formulas for rectangles. Encoding a positive relative radius as an inverse frequency ratio is an additional identity. It makes no assertion about existence of probes or residue saturation.
