module

public import ArithmeticTensorCore.Transfer

public section

open Matrix NumberField Finset

namespace ATG

variable {K : Type*} [Field K] [NumberField K]
  {I J : Type*} [Fintype I] [Fintype J]

theorem simultaneous (A : Matrix I J K) (S : Finset (FinitePlace K))
    (Z : ∀ v : FinitePlace K, Matrix I J (v.maximalIdeal.adicCompletion K))
    (B : InfinitePlace K → ℝ) (H δ : FinitePlace K → ℝ)
    (ha : ∀ w : InfinitePlace K, ∀ x y, w (A x y) ≤ B w)
    (hint : ∀ v ∉ S, ∀ x y, v (A x y) ≤ 1)
    (hr : ∀ v ∈ S, δ v ∈ Set.Icc (0 : ℝ) 1)
    (hb : ∀ v ∈ S, ∀ x y, v (A x y) ≤ H v)
    (he : ∀ v ∈ S, ∀ x y,
      ‖FinitePlace.embedding v.maximalIdeal (A x y) - Z v x y‖ ≤ H v * δ v) :
    1 ≤ (∏ w : InfinitePlace K, ((A.rank.factorial : ℝ) * B w ^ A.rank) ^ w.mult) *
      ∏ v ∈ S, H v ^ A.rank * δ v ^ (A.rank - (Z v).rank) := by
  exact ArithmeticTensorCore.rank_budget A S Z B H δ ha hint hr hb he

variable {D : Type*} [Fintype D] [DecidableEq D]

theorem sharedCapacity (a : D → K) (ha : ∀ x, a x ≠ 0)
    (S : Finset (FinitePlace K)) (m : FinitePlace K → ℕ)
    (L : ∀ v : FinitePlace K, Matrix D (Fin (m v)) (v.maximalIdeal.adicCompletion K))
    (R : ∀ v : FinitePlace K, Matrix (Fin (m v)) D (v.maximalIdeal.adicCompletion K))
    (H δ : FinitePlace K → ℝ)
    (hint : ∀ v ∉ S, ∀ x, v (a x) ≤ 1)
    (hr : ∀ v ∈ S, δ v ∈ Set.Icc (0 : ℝ) 1)
    (hH : ∀ v ∈ S, 0 ≤ H v)
    (hb : ∀ v ∈ S, ∀ x, v (a x) ≤ H v)
    (he : ∀ v ∈ S, ∀ x y,
      ‖FinitePlace.embedding v.maximalIdeal (diagonal a x y) - (L v * R v) x y‖ ≤ H v * δ v) :
    1 ≤ (∏ w : InfinitePlace K, (∏ x, w (a x)) ^ w.mult) *
      ∏ v ∈ S, H v ^ Fintype.card D * δ v ^ (Fintype.card D - m v) := by
  exact ArithmeticTensorCore.crossing_bound a ha S m L R H δ hint hr hH hb he

end ATG
