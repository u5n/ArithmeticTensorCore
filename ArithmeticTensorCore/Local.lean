module

public import Mathlib.Algebra.Order.Ring.IsNonarchimedean
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

@[expose] public section

/-!
# The local determinant estimate

A different auxiliary matrix can be used over each completion. Expanding in the
rows counts the least possible number of small factors. No lattice or choice
of a common uniformizer is needed.
-/

open Matrix Finset

namespace ArithmeticTensorCore

variable {F : Type*} [NormedField F] {I : Type*} [Fintype I] [DecidableEq I]

private theorem sign_norm (u : ℤˣ) : ‖((u : ℤ) : F)‖ = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

/-- A Leibniz estimate allowing a separate scale for each row. -/
theorem det_le_rows (A : Matrix I I F) (b : I → ℝ)
    (h : ∀ i j, ‖A i j‖ ≤ b i) :
    ‖A.det‖ ≤ (Fintype.card I).factorial * ∏ i, b i := by
  rw [det_apply']
  refine (norm_sum_le _ _).trans ?_
  have key (σ : Equiv.Perm I) :
      ‖((Equiv.Perm.sign σ : ℤ) : F) * ∏ i, A (σ i) i‖ ≤ ∏ i, b i := by
    rw [norm_mul, sign_norm, one_mul, norm_prod, ← Equiv.prod_comp σ b]
    exact prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => h (σ i) i)
  simpa [Fintype.card_perm] using sum_le_sum (s := univ) (fun σ _ => key σ)

variable [IsUltrametricDist F]

private theorem ultra_sum {T : Type*} [Fintype T] [Nonempty T] {f : T → F} {b : ℝ}
    (h : ∀ i, ‖f i‖ ≤ b) : ‖∑ i, f i‖ ≤ b :=
  (IsNonarchimedean.apply_sum_le_sup IsUltrametricDist.isNonarchimedean_norm
    (g := f) univ_nonempty).trans (sup'_le _ _ fun i _ => h i)

/-- No factorial loss occurs in the ultrametric case. -/
theorem det_le_rows_ultra (A : Matrix I I F) (b : I → ℝ)
    (h : ∀ i j, ‖A i j‖ ≤ b i) :
    ‖A.det‖ ≤ ∏ i, b i := by
  rw [det_apply']
  apply ultra_sum
  intro σ
  rw [norm_mul, sign_norm, one_mul, norm_prod, ← Equiv.prod_comp σ b]
  exact prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => h (σ i) i)

omit [IsUltrametricDist F] in
private theorem count_errors (E Z : Matrix I I F) (s : Finset I)
    (h : (Matrix.of (s.piecewise E Z)).det ≠ 0) :
    Fintype.card I - Z.rank ≤ s.card := by
  have hi := linearIndependent_rows_of_isUnit
    ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h))
  have hsub : LinearIndependent F (Z.submatrix (Subtype.val : ↥(sᶜ) → I) id).row := by
    have hr : (Z.submatrix (Subtype.val : ↥(sᶜ) → I) id).row =
        (Matrix.of (s.piecewise E Z)).row ∘ (Subtype.val : ↥(sᶜ) → I) := by
      funext i
      exact (Finset.piecewise_eq_of_notMem s E Z (mem_compl.mp i.property)).symm
    rw [hr]
    exact hi.comp _ Subtype.val_injective
  have hle := Z.rank_submatrix_le (Subtype.val : ↥(sᶜ) → I) id
  rw [hsub.rank_matrix, Fintype.card_coe, card_compl] at hle
  omega

/-- Each missing rank costs one relative precision factor. Row scales may vanish.
The approximant has no integrality or denominator hypothesis. -/
theorem det_rank_defect (A Z : Matrix I I F) (b : I → ℝ) {δ : ℝ}
    (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hA : ∀ i j, ‖A i j‖ ≤ b i)
    (hE : ∀ i j, ‖A i j - Z i j‖ ≤ b i * δ) :
    ‖A.det‖ ≤ (∏ i, b i) * δ ^ (Fintype.card I - Z.rank) := by
  let E := A - Z
  have hb (i : I) : 0 ≤ b i := (norm_nonneg _).trans (hA i i)
  have hZ (i j : I) : ‖Z i j‖ ≤ b i := by
    have ht := IsUltrametricDist.norm_add_le_max (A i j) (-(A i j - Z i j))
    rw [norm_neg, ← sub_eq_add_neg, sub_sub_cancel] at ht
    exact ht.trans (max_le (hA i j) ((hE i j).trans (mul_le_of_le_one_right (hb i) hδ1)))
  have expand : A.det = ∑ s : Finset I, (Matrix.of (s.piecewise E Z)).det := by
    have h := (detRowAlternating (R := F) (n := I)).toMultilinearMap.map_add_univ E Z
    change (E + Z).det = _ at h
    rwa [show E + Z = A from sub_add_cancel A Z] at h
  rw [expand]
  apply ultra_sum
  intro s
  have hp := prod_nonneg (s := univ) (fun i _ => hb i)
  by_cases hz : (Matrix.of (s.piecewise E Z)).det = 0
  · rw [hz, norm_zero]
    exact mul_nonneg hp (pow_nonneg hδ _)
  let r (i : I) := b i * (if i ∈ s then δ else 1)
  have hrow (i j : I) : ‖Matrix.of (s.piecewise E Z) i j‖ ≤ r i := by
    by_cases hi : i ∈ s
    · simpa [piecewise, hi, r, E] using hE i j
    · simpa [piecewise, hi, r] using hZ i j
  refine (det_le_rows_ultra _ r hrow).trans ?_
  simp only [r, prod_mul_distrib, Fintype.prod_ite_mem, prod_const]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hδ hδ1 (count_errors E Z s hz)) hp

end ArithmeticTensorCore
