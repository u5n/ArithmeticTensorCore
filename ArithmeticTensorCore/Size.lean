module

public import ArithmeticTensorCore.Prices
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Binary size, normalized by field degree

We compute the entry scales from the global matrix itself. The finite sum can
be evaluated on any finite set containing the denominator primes. The formula
follows P19 (16.4), with local degrees absorbed into Mathlib's finite norms.
-/

open Finset Matrix Real NumberField
noncomputable section

namespace ArithmeticTensorCore

/-- Maximum of one and all sampled values, including an empty family. -/
def ceilingOne {T : Type*} [Fintype T] (x : T → ℝ) : ℝ :=
  (insert 1 (univ.image x)).max' (insert_nonempty _ _)

theorem one_le_ceilingOne {T : Type*} [Fintype T] (x : T → ℝ) :
    1 ≤ ceilingOne x := le_max' _ _ (mem_insert_self _ _)

theorem le_ceilingOne {T : Type*} [Fintype T] (x : T → ℝ) (i : T) :
    x i ≤ ceilingOne x :=
  le_max' _ _ (mem_insert_of_mem (mem_image_of_mem x (mem_univ i)))

theorem ceilingOne_eq_one {T : Type*} [Fintype T] (x : T → ℝ)
    (h : ∀ i, x i ≤ 1) : ceilingOne x = 1 := by
  refine le_antisymm ?_ (one_le_ceilingOne x)
  apply max'_le
  intro y hy
  rcases mem_insert.mp hy with rfl | hy
  · exact le_rfl
  obtain ⟨i, _, rfl⟩ := mem_image.mp hy
  exact h i

variable {K : Type*} [Field K] [NumberField K] {I J : Type*} [Fintype I] [Fintype J]

/-- Archimedean maximum taken over entries and places together. -/
def archScale (A : Matrix I J K) : ℝ :=
  ceilingOne (fun p : InfinitePlace K × I × J => p.1 (A p.2.1 p.2.2))

/-- A common denominator is charged only once at v. -/
def finiteScale (A : Matrix I J K) (v : FinitePlace K) : ℝ :=
  ceilingOne (fun p : I × J => v (A p.1 p.2))

/-- Binary size on S. Use a set containing all the nonintegral places. -/
def sizeOn (A : Matrix I J K) (S : Finset (FinitePlace K)) : ℝ :=
  logb 2 (archScale A) +
    (∑ v ∈ S, logb 2 (finiteScale A v)) / (Module.finrank ℚ K : ℝ)

theorem sizeOn_union (A : Matrix I J K) {S : Finset (FinitePlace K)}
    (hint : ∀ v ∉ S, ∀ x y, v (A x y) ≤ 1) (T : Finset (FinitePlace K))
    [DecidableEq (FinitePlace K)] : sizeOn A (S ∪ T) = sizeOn A S := by
  have he : ∑ v ∈ S, logb 2 (finiteScale A v) =
      ∑ v ∈ S ∪ T, logb 2 (finiteScale A v) := by
    refine sum_subset subset_union_left ?_
    intro v _ hv
    have hh : finiteScale A v = 1 := ceilingOne_eq_one _ (fun p => hint v hv p.1 p.2)
    rw [hh, logb_one]
  unfold sizeOn
  rw [he]

/-- The full binary comparison. The left side is average lost rank times
precision in bits. Only the approximation radii and models are input data. -/
theorem normalized_defect (A : Matrix I J K) (S : Finset (FinitePlace K))
    (Z : ∀ v : FinitePlace K, Matrix I J (CompletionAt v)) (δ : FinitePlace K → ℝ)
    (hint : ∀ v ∉ S, ∀ x y, v (A x y) ≤ 1)
    (hr : ∀ v ∈ S, δ v ∈ Set.Ioc (0 : ℝ) 1)
    (he : ∀ v ∈ S, ∀ x y, ‖FinitePlace.embedding v.maximalIdeal (A x y) - Z v x y‖ ≤
      finiteScale A v * δ v) :
    (∑ v ∈ S, ((A.rank - (Z v).rank : ℕ) : ℝ) * logb 2 (δ v)⁻¹) /
        (Module.finrank ℚ K : ℝ) ≤
      logb 2 (A.rank.factorial : ℝ) + A.rank * sizeOn A S := by
  have ha : 0 < archScale A := zero_lt_one.trans_le (one_le_ceilingOne _)
  let D : Approximation A := {
    places := S
    localModel := Z
    arch := fun _ => archScale A
    scale := finiteScale A
    radius := δ
    arch_pos := fun _ => ha
    scale_pos := fun _ _ => zero_lt_one.trans_le (one_le_ceilingOne _)
    precision := hr
    arch_bound := fun w i j => le_ceilingOne
      (fun p : InfinitePlace K × I × J => p.1 (A p.2.1 p.2.2)) (w, i, j)
    integral := hint
    finite_bound := fun v _ i j =>
      le_ceilingOne (fun p : I × J => v (A p.1 p.2)) (i, j)
    error := he
  }
  have hd : (0 : ℝ) < Module.finrank ℚ K := Nat.cast_pos.mpr Module.finrank_pos
  have hl : 0 < log 2 := log_pos (by norm_num)
  have h := D.sum_price_le_height
  simp only [Approximation.height, Approximation.price, D, ← sum_mul, ← Nat.cast_sum,
    InfinitePlace.sum_mult_eq, ← mul_sum, log_mul (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'
    (pow_pos ha _).ne', log_pow] at h
  simp only [sizeOn, logb, ← mul_div_assoc, ← sum_div]
  refine (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h hl.le) hd.le).trans_eq ?_
  field_simp
  ring

/-- The entries of a finite matrix have only finitely many denominator primes. -/
theorem finite_denominators (A : Matrix I J K) :
    {v : FinitePlace K | ∃ i j, 1 < v (A i j)}.Finite := by
  have hf (i : I) (j : J) : {v : FinitePlace K | 1 < v (A i j)}.Finite := by
    by_cases h : A i j = 0
    · simp [h, not_lt.mpr (zero_le_one : (0 : ℝ) ≤ 1)]
    · exact (FinitePlace.hasFiniteMulSupport h).subset fun v hv => ne_of_gt hv
  refine (Set.finite_iUnion fun i => Set.finite_iUnion fun j => hf i j).subset ?_
  rintro v ⟨i, j, h⟩
  exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, h⟩⟩

def denominators (A : Matrix I J K) : Finset (FinitePlace K) :=
  (finite_denominators A).toFinset

theorem integral_outside (A : Matrix I J K) (v : FinitePlace K)
    (hv : v ∉ denominators A) (i : I) (j : J) : v (A i j) ≤ 1 := by
  by_contra! h
  exact hv ((Set.Finite.mem_toFinset _).mpr ⟨i, j, h⟩)

/-- P19 (16.4) for the tuple of all entries. -/
def binarySize (A : Matrix I J K) : ℝ := sizeOn A (denominators A)

theorem sizeOn_eq (A : Matrix I J K) {S : Finset (FinitePlace K)}
    (hint : ∀ v ∉ S, ∀ i j, v (A i j) ≤ 1) :
    sizeOn A S = binarySize A := by
  classical
  rw [binarySize, ← sizeOn_union A hint (denominators A), union_comm,
    sizeOn_union A (integral_outside A)]

/-- No support assumption on the sampled places. At every missing denominator
prime, charge the joint denominator but impose no precision cost. -/
theorem global_defect (A : Matrix I J K) (S : Finset (FinitePlace K))
    (Z : ∀ v : FinitePlace K, Matrix I J (CompletionAt v)) (δ : FinitePlace K → ℝ)
    (hr : ∀ v ∈ S, δ v ∈ Set.Ioc (0 : ℝ) 1)
    (he : ∀ v ∈ S, ∀ x y, ‖FinitePlace.embedding v.maximalIdeal (A x y) - Z v x y‖ ≤
      finiteScale A v * δ v) :
    (∑ v ∈ S, ((A.rank - (Z v).rank : ℕ) : ℝ) * logb 2 (δ v)⁻¹) /
        (Module.finrank ℚ K : ℝ) ≤
      logb 2 (A.rank.factorial : ℝ) + A.rank * binarySize A := by
  classical
  let T := denominators A ∪ S
  let r := fun v => if v ∈ S then δ v else 1
  let Y : ∀ v : FinitePlace K, Matrix I J (CompletionAt v) :=
    fun v => if v ∈ S then Z v else 0
  have hi (v) (hv : v ∉ T) := integral_outside A v (fun h => hv (mem_union_left _ h))
  have hp (v) (_ : v ∈ T) : r v ∈ Set.Ioc (0 : ℝ) 1 := by
    by_cases h : v ∈ S
    · simpa only [r, ite_eq_left h] using hr v h
    · simp [r, h]
  have he' (v) (_ : v ∈ T) (x y) :
      ‖FinitePlace.embedding v.maximalIdeal (A x y) - Y v x y‖ ≤ finiteScale A v * r v := by
    by_cases h : v ∈ S
    · simpa only [Y, r, ite_eq_left h] using he v h x y
    · simp only [Y, r, ite_eq_right h, Matrix.zero_apply, sub_zero, mul_one, FinitePlace.norm_embedding_eq]
      exact le_ceilingOne (fun p : I × J => v (A p.1 p.2)) (x, y)
  have h := normalized_defect A T Y r hi hp he'
  rw [sizeOn_eq A hi] at h
  refine le_trans (le_of_eq ?_) h
  congr 1
  refine Eq.trans ?_ (sum_subset (show S ⊆ T from subset_union_right) ?_)
  · exact sum_congr rfl fun v hv => by simp only [Y, r, ite_eq_left hv]
  · intro v _ hv
    simp [r, hv]

end ArithmeticTensorCore
