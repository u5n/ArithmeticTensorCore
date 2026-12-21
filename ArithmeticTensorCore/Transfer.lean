module

public import ArithmeticTensorCore.Adelic

@[expose] public section

/-!
# Weighted shared indices and local communication

At a fixed cut, repeated internal choices give repeated rows and columns.
Keeping one representative of each crossing tuple removes all factorial loss
from the determinant estimate for this family.
-/

open Finset Matrix NumberField Real

namespace ArithmeticTensorCore

section Labels

variable {K I J D : Type*} [Field K] [Fintype J] [Fintype D] [DecidableEq D]

/-- The coefficient of a crossing tuple can vary with that tuple. -/
def weighted (a : D → K) (u : I → D) (v : J → D) : Matrix I J K :=
  (diagonal a).submatrix u v

omit [Fintype J] [Fintype D] in
theorem weighted_one (u : I → D) (v : J → D) :
    weighted (fun _ => (1 : K)) u v = shared K u v := by
  simp [weighted, shared, diagonal_one]

omit [Fintype J] [Fintype D] in
theorem crossing_minor (a : D → K) {u : I → D} {v : J → D}
    (hu : Function.Surjective u) (hv : Function.Surjective v) :
    (weighted a u v).submatrix (Function.surjInv hu) (Function.surjInv hv) = diagonal a := by
  ext x y
  change diagonal a (u (Function.surjInv hu x)) (v (Function.surjInv hv y)) = _
  rw [Function.rightInverse_surjInv hu x, Function.rightInverse_surjInv hv y]

theorem rank_weighted (a : D → K) {u : I → D} {v : J → D}
    (hu : Function.Surjective u) (hv : Function.Surjective v) :
    (weighted a u v).rank = (diagonal a).rank := by
  apply le_antisymm ((diagonal a).rank_submatrix_le u v)
  have h := (weighted a u v).rank_submatrix_le (Function.surjInv hu) (Function.surjInv hv)
  rwa [crossing_minor a hu hv] at h

omit [Fintype D] [DecidableEq D] in
/-- A tuple of independent crossing labels has the product alphabet size. -/
theorem crossing_bits (K : Type*) [Field K] {T : Type*} [Fintype T] [DecidableEq T]
    (d : T → ℕ) (hd : ∀ t, 0 < d t)
    {u : I → ∀ t, Fin (d t)} {v : J → ∀ t, Fin (d t)}
    (hu : Function.Surjective u) (hv : Function.Surjective v) :
    logb 2 (shared K u v).rank = ∑ t, logb 2 (d t) := by
  rw [rank_shared K hu hv, Fintype.card_pi]
  simp only [Fintype.card_fin, Nat.cast_prod]
  exact logb_prod _ _ (fun t _ => Nat.cast_ne_zero.mpr (hd t).ne')

end Labels

/-- Sum rule on a cut, in bits. All summands may have different ranks,
including zero. The hypothesis excludes taking a logarithm of rank zero. -/
theorem sum_bits {K I J T : Type*} [Field K] [Fintype I] [Fintype J] [Fintype T]
    (A : T → Matrix I J K) {r : ℕ} (h : ∀ t, (A t).rank ≤ r)
    (hp : 0 < (∑ t, A t).rank) :
    logb 2 (∑ t, A t).rank ≤ logb 2 (Fintype.card T) + logb 2 r := by
  have hle : (∑ t, A t).rank ≤ Fintype.card T * r := by
    refine (rank_sum_le _ A).trans ?_
    simpa using sum_le_sum (s := univ) (fun t _ => h t)
  have hpos := hp.trans_le hle
  have hr := Nat.pos_of_mul_pos_left hpos
  have ht := Nat.pos_of_mul_pos_right hpos
  rw [← logb_mul (Nat.cast_ne_zero.mpr ht.ne') (Nat.cast_ne_zero.mpr hr.ne')]
  apply logb_le_logb_of_le (by norm_num) (Nat.cast_pos.mpr hp)
  exact_mod_cast hle

section Arithmetic

variable {K : Type*} [Field K] [NumberField K]
  {D I J : Type*} [Fintype D] [DecidableEq D]

/-- An alphabet of size N cannot pass through arbitrarily small intermediate
spaces at several places simultaneously. Only one row and column per crossing
tuple need to be approximated. -/
theorem crossing_bound (a : D → K) (ha : ∀ x, a x ≠ 0)
    (S : Finset (FinitePlace K)) (m : FinitePlace K → ℕ)
    (L : ∀ v : FinitePlace K, Matrix D (Fin (m v)) (CompletionAt v))
    (R : ∀ v : FinitePlace K, Matrix (Fin (m v)) D (CompletionAt v))
    (H δ : FinitePlace K → ℝ)
    (hint : ∀ v ∉ S, ∀ x, v (a x) ≤ 1)
    (hr : ∀ v ∈ S, δ v ∈ Set.Icc (0 : ℝ) 1)
    (hH : ∀ v ∈ S, 0 ≤ H v)
    (hb : ∀ v ∈ S, ∀ x, v (a x) ≤ H v)
    (he : ∀ v ∈ S, ∀ x y,
      ‖FinitePlace.embedding v.maximalIdeal (diagonal a x y) - (L v * R v) x y‖ ≤ H v * δ v) :
    1 ≤ (∏ w : InfinitePlace K, (∏ x, w (a x)) ^ w.mult) *
      ∏ v ∈ S, H v ^ Fintype.card D * δ v ^ (Fintype.card D - m v) := by
  have hd : (diagonal a).det ≠ 0 := by
    rw [det_diagonal]
    exact prod_ne_zero_iff.mpr (fun x _ => ha x)
  have hi (v) (hv : v ∉ S) (x y) : v (diagonal a x y) ≤ 1 := by
    by_cases h : x = y
    · subst y
      simpa using hint v hv x
    · simp [diagonal_apply_ne _ h]
  have hs (v) (hv : v ∈ S) (x y) : v (diagonal a x y) ≤ H v := by
    by_cases h : x = y
    · subst y
      simpa using hb v hv x
    · simpa [diagonal_apply_ne _ h] using hH v hv
  have h := square_budget _ hd S (fun v => L v * R v) H δ hi hr hs he
  simp only [det_diagonal, map_prod] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_
    (prod_nonneg fun w _ => pow_nonneg (prod_nonneg fun x _ => apply_nonneg w _) _))
  refine prod_le_prod₀ (fun v hv =>
    mul_nonneg (pow_nonneg (hH v hv) _) (pow_nonneg (hr v hv).1 _)) ?_
  intro v hv
  have hm : (L v * R v).rank ≤ m v := by simpa using rank_factor_le (L v) (R v)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (hr v hv).1 (hr v hv).2
    (Nat.sub_le_sub_left hm _)) (pow_nonneg (hH v hv) _)

/-- The same estimate on repeated rows/columns without charging for internal labels. -/
theorem weighted_bound (a : D → K) (ha : ∀ x, a x ≠ 0)
    {u : I → D} {t : J → D} (hu : Function.Surjective u) (ht : Function.Surjective t)
    (S : Finset (FinitePlace K)) (m : FinitePlace K → ℕ)
    (L : ∀ v : FinitePlace K, Matrix I (Fin (m v)) (CompletionAt v))
    (R : ∀ v : FinitePlace K, Matrix (Fin (m v)) J (CompletionAt v))
    (H δ : FinitePlace K → ℝ)
    (hint : ∀ v ∉ S, ∀ x, v (a x) ≤ 1)
    (hr : ∀ v ∈ S, δ v ∈ Set.Icc (0 : ℝ) 1)
    (hH : ∀ v ∈ S, 0 ≤ H v)
    (hb : ∀ v ∈ S, ∀ x, v (a x) ≤ H v)
    (he : ∀ v ∈ S, ∀ x y,
      ‖FinitePlace.embedding v.maximalIdeal (weighted a u t x y) - (L v * R v) x y‖ ≤ H v * δ v) :
    1 ≤ (∏ w : InfinitePlace K, (∏ x, w (a x)) ^ w.mult) *
      ∏ v ∈ S, H v ^ Fintype.card D * δ v ^ (Fintype.card D - m v) := by
  apply crossing_bound a ha S m
    (fun v => (L v).submatrix (Function.surjInv hu) (Equiv.refl _))
    (fun v => (R v).submatrix (Equiv.refl _) (Function.surjInv ht)) H δ hint hr hH hb
  intro v hv x y
  rw [submatrix_mul_equiv, ← crossing_minor a hu ht]
  exact he v hv _ _

end Arithmetic

end ArithmeticTensorCore
