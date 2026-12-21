module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Kronecker

@[expose] public section

/-!
# Exact calculus at one cut

The row and column spaces may be different, including dimension zero. A row frame
retains both coordinates for reconstruction and the actual positions of a minor.
This makes the lower bounds insensitive to extending the field.
-/

open Matrix
open scoped Kronecker

namespace ArithmeticTensorCore

variable {K : Type*} [Field K] {I J U V : Type*}
  [Fintype I] [Fintype J] [Fintype U] [Fintype V]

/-- Two independent linear maps after grouping the legs on the two sides of a cut.
The right matrix already incorporates the transpose on the column side. -/
def restrict (A : Matrix I J K) (L : Matrix U I K) (R : Matrix J V K) : Matrix U V K :=
  L * A * R

omit [Fintype U] in
theorem rank_restrict_le (A : Matrix I J K) (L : Matrix U I K) (R : Matrix J V K) :
    (restrict A L R).rank ≤ A.rank :=
  (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

/-- A choice of actual rows spanning the row space, with coordinates for all rows. -/
theorem row_frame (A : Matrix I J K) :
    ∃ (i : Fin A.rank ↪ I) (P : Matrix I (Fin A.rank) K),
      P * A.submatrix i id = A ∧ (A.submatrix i id).rank = A.rank := by
  classical
  obtain ⟨T, a, ha, hs, hi⟩ := exists_linearIndependent' K A.row
  let := Fintype.ofInjective a ha
  have hc : Fintype.card T = A.rank := by
    rw [rank_eq_finrank_span_row, ← hs, finrank_span_eq_card hi]
  let e := (Fintype.equivFinOfCardEq hc).symm
  let i : Fin A.rank ↪ I := ⟨a ∘ e, ha.comp e.injective⟩
  have hspan : Submodule.span K (Set.range (A.row ∘ i)) = Submodule.span K (Set.range A.row) := by
    change Submodule.span K (Set.range ((A.row ∘ a) ∘ e)) = _
    rw [Set.range_comp, e.surjective.range_eq, Set.image_univ, hs]
  have coord (x : I) : ∃ c : Fin A.rank → K, ∑ k, c k • A.row (i k) = A.row x := by
    apply (Submodule.mem_span_range_iff_exists_fun K (v := A.row ∘ i)).mp
    rw [hspan]
    exact Submodule.subset_span (Set.mem_range_self x)
  choose c h using coord
  refine ⟨i, Matrix.of c, ?_, ?_⟩
  · ext x y
    simpa [Matrix.mul_apply, Pi.smul_apply, Finset.sum_apply] using congrFun (h x) y
  · rw [rank_eq_finrank_span_row]
    exact hspan ▸ (rank_eq_finrank_span_row A).symm

/-- A nonzero maximal minor, including the empty minor of a zero matrix. -/
theorem maximal_minor (A : Matrix I J K) :
    ∃ (i : Fin A.rank ↪ I) (j : Fin A.rank ↪ J), (A.submatrix i j).det ≠ 0 := by
  classical
  obtain ⟨i, _, _, hi⟩ := row_frame A
  let B := (A.submatrix i id)ᵀ
  have hB : B.rank = A.rank := (rank_transpose _).trans hi
  obtain ⟨j, _, _, hj⟩ := row_frame B
  let e := finCongr hB.symm
  let k := e.toEmbedding.trans j
  refine ⟨i, k, ?_⟩
  have h : (A.submatrix i k).rank = Fintype.card (Fin A.rank) := by
    rw [Fintype.card_fin, ← rank_transpose]
    change ((B.submatrix j id).submatrix e (Equiv.refl _)).rank = _
    rw [rank_submatrix, hj, hB]
  exact ((isUnit_iff_isUnit_det _).mp
    (mulVec_surjective_iff_isUnit.mp (mulVec_surjective_iff_rank_eq_card.mpr h))).ne_zero

omit [Fintype I] in
/-- The dimension of a factorization is an upper bound for cut rank. -/
theorem rank_factor_le (L : Matrix I U K) (R : Matrix U J K) :
    (L * R).rank ≤ Fintype.card U :=
  (rank_mul_le_left _ _).trans (rank_le_card_width _)

theorem rank_add_le (A B : Matrix I J K) : (A + B).rank ≤ A.rank + B.rank := by
  obtain ⟨i, P, hP, _⟩ := row_frame A
  obtain ⟨j, Q, hQ, _⟩ := row_frame B
  let L := Matrix.of fun x => Sum.elim (P x) (Q x)
  let R := Matrix.of (Sum.elim (fun k => A (i k)) (fun k => B (j k)))
  have h : L * R = A + B := by
    ext x y
    have h1 := congrArg (fun M : Matrix I J K => M x y) hP
    have h2 := congrArg (fun M : Matrix I J K => M x y) hQ
    simpa [L, R, Matrix.mul_apply, Fintype.sum_sum_type] using congrArg₂ (· + ·) h1 h2
  simpa [h] using rank_factor_le L R

theorem rank_sum_le {T : Type*} (s : Finset T) (A : T → Matrix I J K) :
    (∑ t ∈ s, A t).rank ≤ ∑ t ∈ s, (A t).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rank_zero]
  | @insert t s ht ih =>
    rw [Finset.sum_insert ht, Finset.sum_insert ht]
    exact (rank_add_le _ _).trans (Nat.add_le_add_left ih _)

/-- Exact direct-sum law for arbitrary rectangular flattenings. -/
theorem rank_directSum (A : Matrix I J K) (B : Matrix U V K) :
    (fromBlocks A 0 0 B).rank = A.rank + B.rank := by
  classical
  apply le_antisymm
  · obtain ⟨i, P, hP, _⟩ := row_frame A
    obtain ⟨j, Q, hQ, _⟩ := row_frame B
    have h := rank_factor_le (fromBlocks P 0 0 Q)
      (fromBlocks (A.submatrix i id) 0 0 (B.submatrix j id))
    simpa [fromBlocks_multiply, hP, hQ] using h
  · obtain ⟨i, j, hA⟩ := maximal_minor A
    obtain ⟨u, v, hB⟩ := maximal_minor B
    have h := (fromBlocks A 0 0 B).rank_submatrix_le (Sum.map i u) (Sum.map j v)
    have hm : (fromBlocks A 0 0 B).submatrix (Sum.map i u) (Sum.map j v) =
        fromBlocks (A.submatrix i j) 0 0 (B.submatrix u v) := by
      ext (x|x) (y|y) <;> rfl
    rw [hm, rank_of_det_ne_zero (by rw [det_fromBlocks_zero₂₁]; exact mul_ne_zero hA hB)] at h
    simpa using h

/-- Tensoring and regrouping on each side multiplies the cut rank. -/
theorem rank_tensor (A : Matrix I J K) (B : Matrix U V K) :
    (A ⊗ₖ B).rank = A.rank * B.rank := by
  classical
  apply le_antisymm
  · obtain ⟨i, P, hP, _⟩ := row_frame A
    obtain ⟨j, Q, hQ, _⟩ := row_frame B
    have h := rank_factor_le (P ⊗ₖ Q) (A.submatrix i id ⊗ₖ B.submatrix j id)
    rw [← mul_kronecker_mul, hP, hQ] at h
    simpa using h
  · obtain ⟨i, j, hA⟩ := maximal_minor A
    obtain ⟨u, v, hB⟩ := maximal_minor B
    have h := (A ⊗ₖ B).rank_submatrix_le (Prod.map i u) (Prod.map j v)
    change (A.submatrix i j ⊗ₖ B.submatrix u v).rank ≤ _ at h
    have hd : (A.submatrix i j ⊗ₖ B.submatrix u v).det ≠ 0 := by
      rw [det_kronecker]
      exact mul_ne_zero (pow_ne_zero _ hA) (pow_ne_zero _ hB)
    rw [rank_of_det_ne_zero hd] at h
    simpa using h

/-- Scalar extension preserves the cut, even for embeddings into completions. -/
theorem rank_map {L : Type*} [Field L] (f : K →+* L) (A : Matrix I J K) :
    (A.map f).rank = A.rank := by
  classical
  apply le_antisymm
  · obtain ⟨i, P, hP, _⟩ := row_frame A
    have h := rank_factor_le (P.map f) ((A.submatrix i id).map f)
    rw [← Matrix.map_mul] at h
    simpa [hP] using h
  · obtain ⟨i, j, hA⟩ := maximal_minor A
    have h := (A.map f).rank_submatrix_le i j
    have hd : ((A.map f).submatrix i j).det ≠ 0 := by
      change (f.mapMatrix (A.submatrix i j)).det ≠ 0
      rw [← f.map_det]
      exact (map_ne_zero f).mpr hA
    simpa [rank_of_det_ne_zero hd] using h

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- Consistent internal assignments map to their tuple of crossing labels.
Arbitrary multiplicities of internal assignments are allowed on either side. -/
def shared (K : Type*) [Field K] (u : I → D) (v : J → D) : Matrix I J K :=
  (1 : Matrix D D K).submatrix u v

omit [Fintype I] in
theorem rank_shared (K : Type*) [Field K] {u : I → D} {v : J → D}
    (hu : Function.Surjective u) (hv : Function.Surjective v) :
    (shared K u v).rank = Fintype.card D := by
  apply le_antisymm
  · simpa [rank_one, shared] using (1 : Matrix D D K).rank_submatrix_le u v
  · have h := (shared K u v).rank_submatrix_le (Function.surjInv hu) (Function.surjInv hv)
    have he : (shared K u v).submatrix (Function.surjInv hu) (Function.surjInv hv) = 1 := by
      ext x y
      change (1 : Matrix D D K) (u (Function.surjInv hu x)) (v (Function.surjInv hv y)) = _
      rw [Function.rightInverse_surjInv hu x, Function.rightInverse_surjInv hv y]
    rwa [he, rank_one] at h

end ArithmeticTensorCore
