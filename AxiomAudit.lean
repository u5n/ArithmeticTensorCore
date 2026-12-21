module

import all ArithmeticTensorCore.Cut
import all ArithmeticTensorCore.Local
import all ArithmeticTensorCore.Adelic
import all ArithmeticTensorCore.Prices
import all ArithmeticTensorCore.Transfer
import all ArithmeticTensorCore.Frequency
import all ArithmeticTensorCore.Size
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
