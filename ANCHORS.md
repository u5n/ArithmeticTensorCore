# Statement concordance

Page numbers use the printed pages of the following PDFs. The [P19 release](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf) is in the December 11 directory. Its title page says December 9. The [P33 release](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/paper.pdf) supplies the separate radial convention.

| Source | SHA-256 of PDF |
|---|---|
| P19 | `532b755b3da3966c6bcca40d8fc0ecbace19c87170c0ee0eb41456185f763a68` |
| P33 | `d400b721522aebdc2983d95606d46dbabc8948c830ad9e5718b8d01ff70caa02` |

The original two results are finite adaptations. The cited proofs supply the steps indicated below. Neither PDF states either displayed Lean claim verbatim. The individual proof steps in Theorem 2.1 and the introductory paragraph on p. 6 have no separate result numbers. All public signatures use only standard Mathlib objects. There are no definitions for Comparator to fill in.

## Public statements for Comparator

| Declaration | Precise mathematical source | What the proof establishes |
|---|---|---|
| [ATG.simultaneous](Challenge.lean#L220) | P19 §2, Theorem 2.1, p. 6, minor argument. §16.2, equation (16.4), p. 78, absolute values and entry heights. §16, Theorem 16.7(ii), p. 83, and Corollary 16.8, p. 85, finite-place and fixed-cut setting. | Extract a nonzero minor of order `A.rank` from the rectangular matrix. At v each missing rank forces another factor of the relative radius. At infinity sum the permutation bounds. Apply the product formula to that same minor at all places. The result has no polynomial family, asymptotic sequence or approximation at a distinguished embedding. |
| [ATG.sharedCapacity](Challenge.lean#L258) | P19 §2, identity blocks immediately before Theorem 2.1, p. 6. §3.1, pp. 7–8, restrictions and flattening ranks. §16, proof of Theorem 16.5, p. 81, use of cut rank. | Replace each unit diagonal coefficient by a nonzero field element. A local product through `Fin (m v)` has rank at most `m v`. The exact archimedean contribution of this minor is available. The model need only approximate its entries. |
| [ATG.filteredCut](Challenge.lean#L334) · [solution](Solution.lean#L49) | P20 Theorem A.1(3), p. 6, and §B6, p. 41. P19 Theorem 2.1, p. 6. | A weight inequality forces a zero pattern, hence a rank loss in the product formula. [obstruction](TargetTests.lean#L35). Every approximation of the two-dimensional identity at the squared radii must violate that pattern at some selected place. |
| [ATG.orbitBound](Challenge.lean#L370) · [solution](Solution.lean#L69) | P21 Theorems 6.1 and 7.3, pp. 35 and 41. | Rank-nullity applied to a covariant family of equations bounds the orbit span. [exact_orbit](TargetTests.lean#L89). A transposition acts in dimension three. Two independent equations and a nonzero vector force the orbit dimension to equal one. |
| [ATG.tateSlice](Challenge.lean#L387) · [solution](Solution.lean#L81) | P38 Corollary 14.1, pp. 74–75. | Compare multiplicities, lift divisors of the chosen section and deduce surjectivity under a pointwise lifting criterion. [lift_seven](TargetTests.lean#L143). The sum of two rational coordinates has nonzero kernel. Restriction doubles the sum. The section class 7 lifts. |

## Private verification steps in Challenge

| Declaration | Source and role |
|---|---|
| [perm_estimate](Challenge.lean#L21) | P19 §2, Theorem 2.1, p. 6, minor upper bound. An elementary entrywise replacement for the singular-value estimate. |
| [det_le_rows](Challenge.lean#L29) | Same step, p. 6. Counting permutations gives a factorial. |
| [ultra_sum](Challenge.lean#L38) | P19 §16.1, p. 75, finite-place maximum convention. An auxiliary ultrametric sum inequality used for the p. 6 divisibility step. |
| [det_le_rows_ultra](Challenge.lean#L43) | P19 §2, Theorem 2.1, p. 6. The nonarchimedean determinant uses one maximum in place of a sum of magnitudes. |
| [count_errors](Challenge.lean#L49) | Same proof, p. 6, vanishing of terms with too many approximant rows. Restrict the independent rows of an invertible mixed matrix. |
| [det_rank_defect](Challenge.lean#L66) | Same proof, p. 6, multilinearity and number of divisible factors. Real-valued radii and row scales replace dyadic exponents. |
| [selectRows](Challenge.lean#L101) | Same proof, p. 6, selection of a nonzero minor. Choose independent rows spanning the row space. |
| [maximal_minor](Challenge.lean#L114) | Same proof, p. 6. Repeat selection after transposing. |
| [finite_product_bound](Challenge.lean#L134) | P19 §16.2, p. 78, place weights and joint denominators. Mathlib's product formula supplies the identity. Dropping omitted integral places increases the product. |
| [integral_det](Challenge.lean#L153) | P19 §16.2, (16.4), p. 78. Check omitted places on entries of a matrix. |
| [square_budget](Challenge.lean#L163) | P19 §2, p. 6, and §16.2, p. 78. Combine the local row count with the global identity for a nonzero determinant. |
| [minor_budget](Challenge.lean#L188) | P19 §2, Theorem 2.1, p. 6. Restricting the approximant cannot increase its rank. The local loss exponent uses truncated natural subtraction. |
| [supportRank](Challenge.lean#L298) | P19 Theorem 2.1, p. 6, and P20 §B6, p. 41. A nonzero permutation in a maximal minor provides distinct row or column labels. The library instead splits the matrix into a row-supported part and a column-supported remainder. |

## Checks against vacuity

[ImportCheck.lean](ImportCheck.lean) imports only the public library. It constructs a nonempty set of finite places of the rationals on which 2 has absolute value different from one. Its product of absolute values is proved to be 1/2.

* The target diagonal with coefficients 1 and 2 has rank two. Explicit one-column and one-row maps retain its first coordinate. Their residual satisfies the radius bound at every selected place. The sharp product is exactly one. Squaring every radius makes that product strictly smaller than one, so every such pair of maps misses the tighter bound at some entry.
* For the two-by-two identity, the general estimate proves that some local model must have rank two at the squared radii. Even with the factorial, rank at most one everywhere would imply 1 ≤ 1/2.
* The tests also evaluate a product of two identity cuts and a radial band. Empty formats, zero matrices, and empty place sets are permitted. In those cases a bound can reduce to equality. The arithmetic examples avoid all three degeneracies.

## Other library interfaces

P19 §3.1, pp. 7–8, and §16.1, equations (16.1)–(16.2), pp. 75–76, motivate the cut operations and binary price rules. They use matrix rank at a single cut. P19 §16.2, equation (16.4), p. 78, motivates the maximum at infinity and the degree-normalized joint denominator in `sizeOn`. The library proves that the places where any entry exceeds one form a finite set. `binarySize` evaluates (16.4) on that set. `global_defect` extends the local data by a zero approximant and relative radius one at each missing denominator prime, so the sampled places can be arbitrary.

P33 §8.1, Definition 8.1 and Theorem 8.2, pp. 82–83, describe profiles. The rescaled density used in [Frequency.lean](ArithmeticTensorCore/Frequency.lean) comes from P33 §10, Definition 10.2 and Theorem 10.3, p. 97. Definition 10.5, p. 98, gives a q-band. The code integrates on a fixed sector and proves the common-interval join and directed defect formulas for rectangles. Encoding a positive relative radius as an inverse frequency ratio is an additional identity. It makes no assertion about existence of probes or residue saturation.

## New library theorems in 0.2.0

The source links below identify the versions read. The [source receipts](audit/v2-sources.csv) give the PDF hashes. The references to sections and proofs distinguish the motivation for a Lean lemma from a claim of a verbatim formalization. Standard linear algebra steps in these arguments often have no separate theorem numbers.

| Pinned source | Scope of adaptation |
|---|---|
| [P20 · Adelic comparison for tensors and Hodge filtrations](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/paper.pdf) | Uses integer weights in an adapted basis. The local inequality is a finite rank estimate, independent of probability distributions on tensor functionals. |
| [P21 · Monodromy and algebraic relations among periods](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/paper.pdf) | Uses explicit equivariant linear equations on an orbit. It does not prove that all period relations are equivariant or determine a Galois group. |
| [P37 · The Riemann hypothesis for elliptic curves over Q and their symmetric powers](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-Riemann-hypothesis-for-elliptic-curves-over-Q-and-their-symmetric-powers-December-19-2026/paper.pdf) | A finite two-sign estimate and a conditional analytic implication. Intersection estimates and an analytic transform remain hypotheses. |
| [P38 · The Tate conjecture for divisors in positive characteristic](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-Tate-conjecture-for-divisors-in-positive-characteristic-December-19-2026/paper.pdf) | A reduction for abstract Frobenius blocks. Injective restriction, the divisor lifting criterion and a surface result are inputs. No geometric cohomology is constructed. |

The following table covers every new public library theorem. The tests use the public import. A second test file exercises the three new ATG signatures directly.

| Declaration | Source passage | Concrete test and interpretation |
|---|---|---|
| [decreasing](ArithmeticTensorCore/HodgeComparison.lean#L36), [coords](ArithmeticTensorCore/HodgeComparison.lean#L43), [dim_step](ArithmeticTensorCore/HodgeComparison.lean#L137), [jump](ArithmeticTensorCore/HodgeComparison.lean#L141) | P20 §B6, p. 41, flags before Theorem B.13. P21 §5.2b, p. 30. | [dimension_test](ImportCheck.lean#L191). The weights (1,0) give a proper one-dimensional step. The next jump counts the weight-zero slot. |
| [symbol_lift](ArithmeticTensorCore/HodgeComparison.lean#L80), [symbol_zero_iff](ArithmeticTensorCore/HodgeComparison.lean#L85) | P20 §B6, p. 41, lifting an adapted frame of graded pieces. | [graded_test](ImportCheck.lean#L197), [higher_dies](ImportCheck.lean#L201). The scalar 3 survives a graded lift. The nonzero high vector maps to zero one step lower. |
| [gr_natural](ArithmeticTensorCore/HodgeComparison.lean#L110), [gr_id](ArithmeticTensorCore/HodgeComparison.lean#L120), [gr_comp](ArithmeticTensorCore/HodgeComparison.lean#L127) | P21 Theorem 5.2(3), p. 30, maps respecting the flags. | [graded_shear](ImportCheck.lean#L218), [graded_laws](ImportCheck.lean#L232). A shear changes the chosen lift. Its degree-zero symbol is unchanged. Test the identity and the square of this shear. |
| [directSum](ArithmeticTensorCore/HodgeComparison.lean#L158), [dual_iff](ArithmeticTensorCore/HodgeComparison.lean#L169) | P21 Theorem 5.2(3), p. 30. P20 dual flags, p. 51, proof of Theorem B.13. | [paired_test](ImportCheck.lean#L238). Two high vectors survive the sum. The low coordinate functional kills the high line. |
| [tensor_span](ArithmeticTensorCore/HodgeComparison.lean#L193) | P20 §B5, pp. 37–39, and §B6, p. 41. P21 p. 50 on tensor filtrations. | [tensor_test](ImportCheck.lean#L248). A tensor with both entries in weight one is in the convolution at two. The theorem proves the converse inclusion by elementary matrices. |
| [contraction](ArithmeticTensorCore/HodgeComparison.lean#L242) | P20 §B4–B5, pp. 37–38, duality and tensor operations. | [contraction_test](ImportCheck.lean#L253). A nonzero vector has a preimage in the required step of a partial trace. A nonempty contracted index is essential. |
| [column_bound](ArithmeticTensorCore/HodgeComparison.lean#L265), [staircase](ArithmeticTensorCore/HodgeComparison.lean#L275) | P20 §B6, p. 41. P19 §2, p. 6, and §3.1, pp. 7–8. | [column_test](ImportCheck.lean#L271), [sharp_staircase](ImportCheck.lean#L264). A rank-one column and a rank-two off-diagonal matrix show the one- and two-sided estimates. The latter needs both terms at threshold one. |
| [filtered_product](ArithmeticTensorCore/HodgeComparison.lean#L295), [filtered_height](ArithmeticTensorCore/HodgeComparison.lean#L330) | P20 Theorem A.1(3), p. 6, combined with §B6, p. 41. P19 (16.4), p. 78. | [product_test](ImportCheck.lean#L324), [height_test](ImportCheck.lean#L338). At the support of 2 over the rationals, truncate diag(1,2) to its first coordinate. The budget charges one lost rank. |
| [orbit_relations](ArithmeticTensorCore/HodgeComparison.lean#L361), [orbit_bound](ArithmeticTensorCore/HodgeComparison.lean#L370), [filtered_orbit](ArithmeticTensorCore/HodgeComparison.lean#L398) | P21 Theorem 6.1, p. 35, orbit span, and Theorem 7.3, p. 41, annihilator on tensor powers. | [orbit_test](ImportCheck.lean#L300), [moved](ImportCheck.lean#L316), [filtered_orbit_test](ImportCheck.lean#L311), [proper_flag](TargetTests.lean#L113). Permutations move (1,−1) and the sum functional annihilates its orbit. Its span has dimension at most one. |
| [identify](ArithmeticTensorCore/FrobeniusTate.lean#L27), [eigen](ArithmeticTensorCore/FrobeniusTate.lean#L54), [lift_section](ArithmeticTensorCore/FrobeniusTate.lean#L60), [ascend](ArithmeticTensorCore/FrobeniusTate.lean#L68) | P38 Corollary 14.1, pp. 74–75, chosen section, absolute Frobenius and individual lifts. | [lift_test](ImportCheck.lean#L381). Over the rationals the cycle and restriction multiply by 2 and 3. Frobenius multiplies by 5. |
| [threefold](ArithmeticTensorCore/FrobeniusTate.lean#L76) | P38 Corollary 14.1, p. 74, multiplicity argument following the choice of pencil. | [pencil_test](ImportCheck.lean#L402). Two candidate sections have dimensions two and one. Only the second can identify the one-dimensional block. |
| [tower](ArithmeticTensorCore/FrobeniusTate.lean#L100), [transfer](ArithmeticTensorCore/FrobeniusTate.lean#L113) | P38 Corollary 14.1, p. 75, induction and comparison of ranks. | [dimension_five](ImportCheck.lean#L413), [cross_field](ImportCheck.lean#L416). Ascend from index 2 to 5 and transfer rank from the rational to the real field. The step and the realization maps are abstract. |
| [descend](ArithmeticTensorCore/FrobeniusTate.lean#L141), [image_eq_fixed](ArithmeticTensorCore/FrobeniusTate.lean#L156) | P38 Corollary 14.1, p. 75, norm and inseparable multiplicities. | [trace_test](ImportCheck.lean#L440), [rational_descent](ImportCheck.lean#L448). The two conjugates of a pair each have multiplicity two. The degree-four norm recovers the invariant diagonal. |
| [cancellation](ArithmeticTensorCore/SymmetricTrace.lean#L58) | P37 Lemma 11.15, p. 974, and (11.12), p. 977. Weights on p. 969. | [square_trace](ImportCheck.lean#L461), [pulse_positive](ImportCheck.lean#L494), [nonlinear_test](ImportCheck.lean#L490). At degree two, angle zero, prime 2 and exponent 1, the triangle pulse is strictly positive at its center. Both signs are bounded. |
| [regular_nonzero](ArithmeticTensorCore/SymmetricTrace.lean#L74), [critical_line](ArithmeticTensorCore/SymmetricTrace.lean#L99) | P37 Theorem 11.17, pp. 976–978, final logarithmic derivative argument. | [nonzero_test](ImportCheck.lean#L518), [reflection_test](ImportCheck.lean#L523), [centered_zero](ImportCheck.lean#L532). The factor z − 1/2 has a regular logarithmic derivative on the right and a real zero at the center. This test instantiates the analytic hypothesis directly. |
