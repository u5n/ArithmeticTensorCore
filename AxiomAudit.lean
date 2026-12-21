module

import all ArithmeticTensorCore.Cut
import all ArithmeticTensorCore.Local
import all ArithmeticTensorCore.Adelic
import all ArithmeticTensorCore.Prices
import all ArithmeticTensorCore.Transfer
import all ArithmeticTensorCore.Frequency
import all ArithmeticTensorCore.Size
import all ArithmeticTensorCore.HodgeComparison
import all ArithmeticTensorCore.FrobeniusTate
import all ArithmeticTensorCore.SymmetricTrace
import all Solution

-- Cut
#print axioms ArithmeticTensorCore.restrict
#print axioms ArithmeticTensorCore.rank_restrict_le
#print axioms ArithmeticTensorCore.row_frame
#print axioms ArithmeticTensorCore.maximal_minor
#print axioms ArithmeticTensorCore.rank_factor_le
#print axioms ArithmeticTensorCore.rank_add_le
#print axioms ArithmeticTensorCore.rank_sum_le
#print axioms ArithmeticTensorCore.rank_directSum
#print axioms ArithmeticTensorCore.rank_tensor
#print axioms ArithmeticTensorCore.rank_map
#print axioms ArithmeticTensorCore.shared
#print axioms ArithmeticTensorCore.rank_shared

-- Local
#print axioms ArithmeticTensorCore.sign_norm
#print axioms ArithmeticTensorCore.det_le_rows
#print axioms ArithmeticTensorCore.ultra_sum
#print axioms ArithmeticTensorCore.det_le_rows_ultra
#print axioms ArithmeticTensorCore.count_errors
#print axioms ArithmeticTensorCore.det_rank_defect

-- Adelic
#print axioms ArithmeticTensorCore.CompletionAt
#print axioms ArithmeticTensorCore.finite_product_bound
#print axioms ArithmeticTensorCore.integral_det
#print axioms ArithmeticTensorCore.adelic_rows
#print axioms ArithmeticTensorCore.square_budget
#print axioms ArithmeticTensorCore.minor_budget
#print axioms ArithmeticTensorCore.rank_budget

-- Prices
#print axioms ArithmeticTensorCore.Approximation
#print axioms ArithmeticTensorCore.Approximation.height
#print axioms ArithmeticTensorCore.Approximation.price
#print axioms ArithmeticTensorCore.Approximation.price_nonneg
#print axioms ArithmeticTensorCore.Approximation.price_antitone
#print axioms ArithmeticTensorCore.Approximation.sum_price_le_height
#print axioms ArithmeticTensorCore.Approximation.sum_price_le_of_rank_le
#print axioms ArithmeticTensorCore.Approximation.exists_rank_gt
#print axioms ArithmeticTensorCore.Term
#print axioms ArithmeticTensorCore.Term.eval
#print axioms ArithmeticTensorCore.Term.cost
#print axioms ArithmeticTensorCore.Term.rank_le_cost
#print axioms ArithmeticTensorCore.network_bound

-- Transfer
#print axioms ArithmeticTensorCore.weighted
#print axioms ArithmeticTensorCore.weighted_one
#print axioms ArithmeticTensorCore.crossing_minor
#print axioms ArithmeticTensorCore.rank_weighted
#print axioms ArithmeticTensorCore.crossing_bits
#print axioms ArithmeticTensorCore.sum_bits
#print axioms ArithmeticTensorCore.crossing_bound
#print axioms ArithmeticTensorCore.weighted_bound

-- Size
#print axioms ArithmeticTensorCore.ceilingOne
#print axioms ArithmeticTensorCore.one_le_ceilingOne
#print axioms ArithmeticTensorCore.le_ceilingOne
#print axioms ArithmeticTensorCore.ceilingOne_eq_one
#print axioms ArithmeticTensorCore.archScale
#print axioms ArithmeticTensorCore.finiteScale
#print axioms ArithmeticTensorCore.sizeOn
#print axioms ArithmeticTensorCore.sizeOn_union
#print axioms ArithmeticTensorCore.normalized_defect
#print axioms ArithmeticTensorCore.finite_denominators
#print axioms ArithmeticTensorCore.denominators
#print axioms ArithmeticTensorCore.integral_outside
#print axioms ArithmeticTensorCore.binarySize
#print axioms ArithmeticTensorCore.sizeOn_eq
#print axioms ArithmeticTensorCore.global_defect

-- Frequency
#print axioms ArithmeticTensorCore.Window
#print axioms ArithmeticTensorCore.Window.hi_pos
#print axioms ArithmeticTensorCore.Window.band
#print axioms ArithmeticTensorCore.Window.profile
#print axioms ArithmeticTensorCore.Window.measure
#print axioms ArithmeticTensorCore.Window.capacity
#print axioms ArithmeticTensorCore.Window.defect
#print axioms ArithmeticTensorCore.Window.measure_constant
#print axioms ArithmeticTensorCore.Window.measure_profile
#print axioms ArithmeticTensorCore.Window.capacity_eq
#print axioms ArithmeticTensorCore.Window.band_capacity
#print axioms ArithmeticTensorCore.Window.capacity_nonneg
#print axioms ArithmeticTensorCore.Window.split
#print axioms ArithmeticTensorCore.Window.defect_eq
#print axioms ArithmeticTensorCore.Window.join_cost
#print axioms ArithmeticTensorCore.Approximation.precisionWindow
#print axioms ArithmeticTensorCore.Approximation.price_eq_capacity
#print axioms ArithmeticTensorCore.Approximation.capacity_bound

-- Solution
#print axioms ATG.simultaneous
#print axioms ATG.sharedCapacity

-- HodgeComparison
#print axioms ArithmeticTensorCore.Hodge.step
#print axioms ArithmeticTensorCore.Hodge.decreasing
#print axioms ArithmeticTensorCore.Hodge.Gr
#print axioms ArithmeticTensorCore.Hodge.coords
#print axioms ArithmeticTensorCore.Hodge.symbol
#print axioms ArithmeticTensorCore.Hodge.lift
#print axioms ArithmeticTensorCore.Hodge.symbol_lift
#print axioms ArithmeticTensorCore.Hodge.symbol_zero_iff
#print axioms ArithmeticTensorCore.Hodge.Preserves
#print axioms ArithmeticTensorCore.Hodge.onStep
#print axioms ArithmeticTensorCore.Hodge.grMap
#print axioms ArithmeticTensorCore.Hodge.gr_natural
#print axioms ArithmeticTensorCore.Hodge.gr_id
#print axioms ArithmeticTensorCore.Hodge.gr_comp
#print axioms ArithmeticTensorCore.Hodge.width
#print axioms ArithmeticTensorCore.Hodge.dim_step
#print axioms ArithmeticTensorCore.Hodge.jump
#print axioms ArithmeticTensorCore.Hodge.directSum
#print axioms ArithmeticTensorCore.Hodge.dual_iff
#print axioms ArithmeticTensorCore.Hodge.tensorWeight
#print axioms ArithmeticTensorCore.Hodge.outer
#print axioms ArithmeticTensorCore.Hodge.tensor_span
#print axioms ArithmeticTensorCore.Hodge.tracePair
#print axioms ArithmeticTensorCore.Hodge.contraction
#print axioms ArithmeticTensorCore.Hodge.column_bound
#print axioms ArithmeticTensorCore.Hodge.staircase
#print axioms ArithmeticTensorCore.Hodge.filtered_product
#print axioms ArithmeticTensorCore.Hodge.filtered_height
#print axioms ArithmeticTensorCore.Hodge.orbitSpan
#print axioms ArithmeticTensorCore.Hodge.orbit_relations
#print axioms ArithmeticTensorCore.Hodge.orbit_bound
#print axioms ArithmeticTensorCore.Hodge.stepAction
#print axioms ArithmeticTensorCore.Hodge.filtered_orbit

-- FrobeniusTate
#print axioms ArithmeticTensorCore.Tate.identify
#print axioms ArithmeticTensorCore.Tate.Slice
#print axioms ArithmeticTensorCore.Tate.Slice.eigen
#print axioms ArithmeticTensorCore.Tate.Slice.lift_section
#print axioms ArithmeticTensorCore.Tate.Slice.ascend
#print axioms ArithmeticTensorCore.Tate.Slice.threefold
#print axioms ArithmeticTensorCore.Tate.tower
#print axioms ArithmeticTensorCore.Tate.transfer
#print axioms ArithmeticTensorCore.Tate.fixedSpace
#print axioms ArithmeticTensorCore.Tate.descend
#print axioms ArithmeticTensorCore.Tate.image_eq_fixed

-- SymmetricTrace
#print axioms ArithmeticTensorCore.Frobenius.character
#print axioms ArithmeticTensorCore.Frobenius.triangle
#print axioms ArithmeticTensorCore.Frobenius.traceSum
#print axioms ArithmeticTensorCore.Frobenius.Estimate
#print axioms ArithmeticTensorCore.Frobenius.cancellation
#print axioms ArithmeticTensorCore.Frobenius.regular_nonzero
#print axioms ArithmeticTensorCore.Frobenius.critical_line

#print axioms ATG.filteredCut
#print axioms ATG.orbitBound
#print axioms ATG.tateSlice
