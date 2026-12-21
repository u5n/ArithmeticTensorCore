module

public import ArithmeticTensorCore.Adelic

@[expose] public section

/-!
# Prices of finite-place approximations

A price is the logarithm of *relative* precision multiplied by rank shortfall.
Only actual entry estimates enter the data. The logarithmic budget, including
its archimedean multiplicities, is a consequence of the product formula.
-/

open Finset Matrix NumberField Real
open scoped Kronecker

namespace ArithmeticTensorCore

variable {K : Type*} [Field K] [NumberField K] {I J : Type*}

/-- A simultaneous approximation to a single flattening. Entries outside the
support are integral. Increasing the support to include denominator primes
with relative radius one is allowed. Positivity here permits taking logs. -/
structure Approximation (A : Matrix I J K) where
  places : Finset (FinitePlace K)
  localModel : ∀ v : FinitePlace K, Matrix I J (CompletionAt v)
  arch : InfinitePlace K → ℝ
  scale : FinitePlace K → ℝ
  radius : FinitePlace K → ℝ
  arch_pos : ∀ w, 0 < arch w
  scale_pos : ∀ v ∈ places, 0 < scale v
  precision : ∀ v ∈ places, radius v ∈ Set.Ioc (0 : ℝ) 1
  arch_bound : ∀ w : InfinitePlace K, ∀ i j, w (A i j) ≤ arch w
  integral : ∀ v ∉ places, ∀ i j, v (A i j) ≤ 1
  finite_bound : ∀ v ∈ places, ∀ i j, v (A i j) ≤ scale v
  error : ∀ v ∈ places, ∀ i j,
    ‖FinitePlace.embedding v.maximalIdeal (A i j) - localModel v i j‖ ≤ scale v * radius v

namespace Approximation

noncomputable section

variable [Fintype J] {A : Matrix I J K} (D : Approximation A)

/-- Additive height charge for a minor of order n. -/
def height (n : ℕ) : ℝ :=
  (∑ w : InfinitePlace K, w.mult * log ((n.factorial : ℝ) * D.arch w ^ n)) +
    ∑ v ∈ D.places, (n : ℝ) * log (D.scale v)

/-- Cost in natural logarithmic units for a proposed local rank. -/
def price (v : FinitePlace K) (r : ℕ) : ℝ :=
  ((A.rank - r : ℕ) : ℝ) * log (D.radius v)⁻¹

theorem price_nonneg {v : FinitePlace K} (hv : v ∈ D.places) (r : ℕ) :
    0 ≤ D.price v r :=
  mul_nonneg (Nat.cast_nonneg _) (log_nonneg
    ((one_le_inv₀ (D.precision v hv).1).mpr (D.precision v hv).2))

theorem price_antitone {v : FinitePlace K} (hv : v ∈ D.places) :
    Antitone (D.price v) := by
  intro r s hrs
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le_sub_left hrs A.rank))
    (log_nonneg ((one_le_inv₀ (D.precision v hv).1).mpr (D.precision v hv).2))

variable [Fintype I]

/-- The global height pays for all local rank deficits at once. -/
theorem sum_price_le_height :
    ∑ v ∈ D.places, D.price v (D.localModel v).rank ≤ D.height A.rank := by
  have hr (v) (hv : v ∈ D.places) : D.radius v ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(D.precision v hv).1.le, (D.precision v hv).2⟩
  have hp := rank_budget A D.places D.localModel D.arch D.scale D.radius
    D.arch_bound D.integral hr D.finite_bound D.error
  have h₁ (w : InfinitePlace K) :
      0 < ((A.rank.factorial : ℝ) * D.arch w ^ A.rank) ^ w.mult :=
    pow_pos (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (pow_pos (D.arch_pos w) _)) _
  have h₂ (v) (hv : v ∈ D.places) :
      0 < D.scale v ^ A.rank * D.radius v ^ (A.rank - (D.localModel v).rank) :=
    mul_pos (pow_pos (D.scale_pos v hv) _) (pow_pos (D.precision v hv).1 _)
  have h := log_nonneg hp
  rw [log_mul (prod_pos (fun w _ => h₁ w)).ne' (prod_pos h₂).ne',
    log_prod (fun w _ => (h₁ w).ne'), log_prod (fun v hv => (h₂ v hv).ne')] at h
  have eq (v) (hv : v ∈ D.places) :
      log (D.scale v ^ A.rank * D.radius v ^ (A.rank - (D.localModel v).rank)) =
        A.rank * log (D.scale v) - D.price v (D.localModel v).rank := by
    rw [log_mul (pow_pos (D.scale_pos v hv) _).ne' (pow_pos (D.precision v hv).1 _).ne',
      log_pow, log_pow, price, log_inv, mul_neg, sub_eq_add_neg, neg_neg]
  rw [sum_congr rfl eq, sum_sub_distrib, ← add_sub_assoc] at h
  apply sub_nonneg.mp
  simpa only [height, log_pow] using h

/-- A compositional rank certificate can replace an unknown local rank. -/
theorem sum_price_le_of_rank_le (r : FinitePlace K → ℕ)
    (h : ∀ v ∈ D.places, (D.localModel v).rank ≤ r v) :
    ∑ v ∈ D.places, D.price v (r v) ≤ D.height A.rank :=
  (sum_le_sum fun v hv => D.price_antitone hv (h v hv)).trans D.sum_price_le_height

/-- A strict excess in the proposed bill forces a rank violation somewhere. -/
theorem exists_rank_gt (r : FinitePlace K → ℕ)
    (h : D.height A.rank < ∑ v ∈ D.places, D.price v (r v)) :
    ∃ v ∈ D.places, r v < (D.localModel v).rank := by
  by_contra! hn
  exact h.not_ge (D.sum_price_le_of_rank_le r hn)

end

end Approximation

section Network

variable {F : Type*} [Field F] {U V P Q : Type*} [Fintype U] [Fintype V]
  [Fintype P] [Fintype Q] [Fintype I] [Fintype J]

/-- A summand is the image of two tensor factors under linear maps on the cut. -/
structure Term (F I J U V P Q : Type*) where
  left : Matrix U V F
  right : Matrix P Q F
  rows : Matrix I (U × P) F
  cols : Matrix (V × Q) J F

def Term.eval (t : Term F I J U V P Q) : Matrix I J F :=
  restrict (t.left ⊗ₖ t.right) t.rows t.cols

noncomputable def Term.cost (t : Term F I J U V P Q) : ℕ :=
  t.left.rank * t.right.rank

omit [Fintype I] in
theorem Term.rank_le_cost (t : Term F I J U V P Q) : t.eval.rank ≤ t.cost := by
  unfold eval cost
  exact (rank_restrict_le _ _ _).trans (rank_tensor _ _).le

/-- Multiplicative costs inside each tensor product, additive across summands,
then a simultaneous logarithmic bound across places. -/
theorem network_bound {A : Matrix I J K} (D : Approximation A)
    {T : Type*} [Fintype T]
    (t : ∀ v : FinitePlace K, T → Term (CompletionAt v) I J U V P Q)
    (he : ∀ v ∈ D.places, D.localModel v = ∑ k, (t v k).eval) :
    ∑ v ∈ D.places, D.price v (∑ k, (t v k).cost) ≤ D.height A.rank := by
  apply D.sum_price_le_of_rank_le
  intro v hv
  rw [he v hv]
  exact (rank_sum_le _ _).trans (sum_le_sum fun k _ => (t v k).rank_le_cost)

end Network

end ArithmeticTensorCore
