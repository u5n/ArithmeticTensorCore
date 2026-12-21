module

public import ArithmeticTensorCore.Cut
public import ArithmeticTensorCore.Local
public import Mathlib.NumberTheory.NumberField.ProductFormula
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

/-!
# Simultaneous comparison for a cut

Mathlib's absolute values at the finite places already include local degrees.
The infinite places carry multiplicity one or two. We leave the product formula
unnormalized, and use natural logs in the additive form.
-/

open NumberField Matrix Finset

namespace ArithmeticTensorCore

variable {K : Type*} [Field K] [NumberField K]

/-- The actual valued field in which the approximant may be chosen. -/
abbrev CompletionAt (v : FinitePlace K) := v.maximalIdeal.adicCompletion K

/-- A finite set of bad places may omit arbitrarily many places of strict contraction. -/
theorem finite_product_bound {x : K} (hx : x ≠ 0) (S : Finset (FinitePlace K))
    (h : ∀ v ∉ S, v x ≤ 1) :
    1 ≤ (∏ w : InfinitePlace K, w x ^ w.mult) * ∏ v ∈ S, v x := by
  classical
  let t := (FinitePlace.hasFiniteMulSupport hx).toFinset ∪ S
  have ht : Function.mulSupport (fun v : FinitePlace K => v x) ⊆ ↑t := by
    intro v hv
    exact mem_union_left _ (Set.Finite.mem_toFinset _ |>.mpr hv)
  calc
    1 = (∏ w : InfinitePlace K, w x ^ w.mult) * ∏ v ∈ t, v x := by
      rw [← finprod_eq_prod_of_mulSupport_subset _ ht, prod_abs_eq_one hx]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (prod_le_prod_of_subset_of_le_one₀ (subset_union_right (s₁ := _) (s₂ := S))
        (fun v _ => apply_nonneg v x) (fun v _ hv => h v hv))
      (prod_nonneg fun w _ => pow_nonneg (apply_nonneg w x) _)

variable {I J : Type*} [Fintype I] [Fintype J]

section Square
variable [DecidableEq I]

/-- At an omitted prime it suffices to test the entries. -/
theorem integral_det (v : FinitePlace K) (A : Matrix I I K)
    (hA : ∀ i j, v (A i j) ≤ 1) : v A.det ≤ 1 := by
  let f : K →+* CompletionAt v := FinitePlace.embedding v.maximalIdeal
  rw [← FinitePlace.norm_embedding_eq v, RingHom.map_det]
  have h : ∀ i j, ‖(f.mapMatrix A) i j‖ ≤ (1 : ℝ) := by
    intro i j
    change ‖f (A i j)‖ ≤ 1
    simpa [f] using hA i j
  simpa using det_le_rows_ultra (f.mapMatrix A) (fun _ => 1) h

/-- A row-sensitive version of the simultaneous bound. Both the scale and the
approximating matrix may depend on the finite place. -/
theorem adelic_rows (A : Matrix I I K) (hA : A.det ≠ 0)
    (S : Finset (FinitePlace K)) (Z : ∀ v : FinitePlace K, Matrix I I (CompletionAt v))
    (b : FinitePlace K → I → ℝ) (δ : FinitePlace K → ℝ)
    (hint : ∀ v ∉ S, ∀ i j, v (A i j) ≤ 1)
    (hr : ∀ v ∈ S, δ v ∈ Set.Icc (0 : ℝ) 1)
    (hb : ∀ v ∈ S, ∀ i j, v (A i j) ≤ b v i)
    (he : ∀ v ∈ S, ∀ i j,
      ‖FinitePlace.embedding v.maximalIdeal (A i j) - Z v i j‖ ≤ b v i * δ v) :
    1 ≤ (∏ w : InfinitePlace K, w A.det ^ w.mult) *
      ∏ v ∈ S, (∏ i, b v i) * δ v ^ (Fintype.card I - (Z v).rank) := by
  refine (finite_product_bound hA S (fun v hv => integral_det v A (hint v hv))).trans ?_
  refine mul_le_mul_of_nonneg_left ?_
    (prod_nonneg fun w _ => pow_nonneg (apply_nonneg w _) _)
  refine prod_le_prod₀ (fun v _ => apply_nonneg v _) ?_
  intro v hv
  rw [← FinitePlace.norm_embedding_eq v, RingHom.map_det]
  apply det_rank_defect _ (Z v) (b v) (hr v hv).1 (hr v hv).2 _ (he v hv)
  intro i j
  exact (FinitePlace.norm_embedding_eq v (A i j)).le.trans (hb v hv i j)

/-- Product-form obstruction for an invertible cut, retaining the actual archimedean
determinant. It also works at perfect precision, including a zero error radius. -/
theorem square_budget (A : Matrix I I K) (hA : A.det ≠ 0)
    (S : Finset (FinitePlace K)) (Z : ∀ v : FinitePlace K, Matrix I I (CompletionAt v))
    (H δ : FinitePlace K → ℝ)
    (hint : ∀ v ∉ S, ∀ i j, v (A i j) ≤ 1)
    (hr : ∀ v ∈ S, δ v ∈ Set.Icc (0 : ℝ) 1)
    (hb : ∀ v ∈ S, ∀ i j, v (A i j) ≤ H v)
    (he : ∀ v ∈ S, ∀ i j,
      ‖FinitePlace.embedding v.maximalIdeal (A i j) - Z v i j‖ ≤ H v * δ v) :
    1 ≤ (∏ w : InfinitePlace K, w A.det ^ w.mult) *
      ∏ v ∈ S, H v ^ Fintype.card I * δ v ^ (Fintype.card I - (Z v).rank) := by
  simpa only [prod_const, card_univ] using
    adelic_rows A hA S Z (fun v _ => H v) δ hint hr hb he

end Square

omit [Fintype I] in
/-- A nonzero minor of any specified order gives a simultaneous obstruction. -/
theorem minor_budget {n : ℕ} (A : Matrix I J K) (i : Fin n → I) (j : Fin n → J)
    (hA : (A.submatrix i j).det ≠ 0) (S : Finset (FinitePlace K))
    (Z : ∀ v : FinitePlace K, Matrix I J (CompletionAt v))
    (H δ : FinitePlace K → ℝ)
    (hint : ∀ v ∉ S, ∀ x y, v (A x y) ≤ 1)
    (hr : ∀ v ∈ S, δ v ∈ Set.Icc (0 : ℝ) 1)
    (hb : ∀ v ∈ S, ∀ x y, v (A x y) ≤ H v)
    (he : ∀ v ∈ S, ∀ x y,
      ‖FinitePlace.embedding v.maximalIdeal (A x y) - Z v x y‖ ≤ H v * δ v) :
    1 ≤ (∏ w : InfinitePlace K, w (A.submatrix i j).det ^ w.mult) *
      ∏ v ∈ S, H v ^ n * δ v ^ (n - (Z v).rank) := by
  have h := square_budget _ hA S (fun v => (Z v).submatrix i j) H δ
    (fun v hv x y => hint v hv (i x) (j y)) hr
    (fun v hv x y => hb v hv (i x) (j y)) (fun v hv x y => he v hv (i x) (j y))
  simp only [Fintype.card_fin] at h
  have hn (v) (hv : v ∈ S) : 0 ≤ H v ^ n := by
    cases n with
    | zero => simp
    | succ k => exact pow_nonneg ((apply_nonneg v _).trans (hb v hv (i 0) (j 0))) _
  refine h.trans (mul_le_mul_of_nonneg_left ?_
    (prod_nonneg fun w _ => pow_nonneg (apply_nonneg w _) _))
  refine prod_le_prod₀ (fun v hv => mul_nonneg (hn v hv) (pow_nonneg (hr v hv).1 _)) ?_
  intro v hv
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (hr v hv).1 (hr v hv).2
    (Nat.sub_le_sub_left ((Z v).rank_submatrix_le i j) n)) (hn v hv)

/-- The full rectangular cut bound uses only entrywise controls. No minor data
are required. The archimedean cost here includes the Leibniz factorial. -/
theorem rank_budget (A : Matrix I J K) (S : Finset (FinitePlace K))
    (Z : ∀ v : FinitePlace K, Matrix I J (CompletionAt v))
    (B : InfinitePlace K → ℝ) (H δ : FinitePlace K → ℝ)
    (ha : ∀ w : InfinitePlace K, ∀ x y, w (A x y) ≤ B w)
    (hint : ∀ v ∉ S, ∀ x y, v (A x y) ≤ 1)
    (hr : ∀ v ∈ S, δ v ∈ Set.Icc (0 : ℝ) 1)
    (hb : ∀ v ∈ S, ∀ x y, v (A x y) ≤ H v)
    (he : ∀ v ∈ S, ∀ x y,
      ‖FinitePlace.embedding v.maximalIdeal (A x y) - Z v x y‖ ≤ H v * δ v) :
    1 ≤ (∏ w : InfinitePlace K, ((A.rank.factorial : ℝ) * B w ^ A.rank) ^ w.mult) *
      ∏ v ∈ S, H v ^ A.rank * δ v ^ (A.rank - (Z v).rank) := by
  obtain ⟨i, j, hA⟩ := maximal_minor A
  have h := minor_budget A i j hA S Z H δ hint hr hb he
  have hp : 0 ≤ ∏ v ∈ S, H v ^ A.rank * δ v ^ (A.rank - (Z v).rank) := by
    apply prod_nonneg
    intro v hv
    refine mul_nonneg ?_ (pow_nonneg (hr v hv).1 _)
    by_cases h0 : A.rank = 0
    · simp [h0]
    let k : Fin A.rank := ⟨0, Nat.pos_of_ne_zero h0⟩
    exact pow_nonneg ((apply_nonneg v _).trans (hb v hv (i k) (j k))) _
  refine h.trans (mul_le_mul_of_nonneg_right ?_ hp)
  refine prod_le_prod₀ (fun w _ => pow_nonneg (apply_nonneg w _) _) ?_
  intro w _
  apply pow_le_pow_left₀ (apply_nonneg w _)
  rw [← InfinitePlace.norm_embedding_eq w, RingHom.map_det]
  have he' (x y : Fin A.rank) :
      ‖(w.embedding.mapMatrix (A.submatrix i j)) x y‖ ≤ B w :=
    (InfinitePlace.norm_embedding_eq w _).le.trans (ha w (i x) (j y))
  simpa only [prod_const, card_univ, Fintype.card_fin] using
    det_le_rows _ (fun _ => B w) he'

end ArithmeticTensorCore
