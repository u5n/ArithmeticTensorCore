module

import ArithmeticTensorCore

/-!
# Independent consumer tests

The only import is the public library. The arithmetic example realizes the
rank deficit of diag(1,2) by keeping just its first coordinate everywhere
above 2. We also show that a strictly smaller radius cannot work.
-/

open ArithmeticTensorCore Matrix NumberField Finset
open scoped Kronecker

#check ArithmeticTensorCore.rank_directSum
#check ArithmeticTensorCore.rank_tensor
#check ArithmeticTensorCore.rank_restrict_le
#check ArithmeticTensorCore.rank_map
#check ArithmeticTensorCore.rank_budget
#check ArithmeticTensorCore.normalized_defect
#check ArithmeticTensorCore.global_defect
#check ArithmeticTensorCore.network_bound
#check ArithmeticTensorCore.weighted_bound
#check ArithmeticTensorCore.Approximation.capacity_bound

namespace Consumer

private theorem tensor_identity : ((1 : Matrix (Fin 2) (Fin 2) ℚ) ⊗ₖ
    (1 : Matrix (Fin 3) (Fin 3) ℚ)).rank = 6 := by
  rw [rank_tensor, rank_one, rank_one, Fintype.card_fin, Fintype.card_fin]

private theorem band_two : (Window.band 3 2 (by norm_num) (by norm_num)).capacity 1 2 = 2 * Real.log 2 := by
  rw [Window.band_capacity _ _ (by norm_num), one_mul]

noncomputable section

private abbrev V := FinitePlace ℚ
private def S : Finset V :=
  (FinitePlace.hasFiniteMulSupport (K := ℚ) (x := 2) (by norm_num)).toFinset

private def a (i : Fin 2) : ℚ := if i = 0 then 1 else 2

private def L (v : V) : Matrix (Fin 2) (Fin 1) (CompletionAt v) :=
  Matrix.of fun i _ => if i = 0 then 1 else 0

private def R (v : V) : Matrix (Fin 1) (Fin 2) (CompletionAt v) := (L v)ᵀ

private theorem unit_bound (v : V) : v 2 ≤ 1 := by
  simpa [one_add_one_eq_two] using v.add_le 1 1

private theorem sizes (v : V) (x : Fin 2) : v (a x) ≤ 1 := by
  unfold a
  split
  · simp
  · exact unit_bound v

private theorem product_two : (∏ v ∈ S, v 2) = (2 : ℝ)⁻¹ := by
  have h : Function.mulSupport (fun v : V => v 2) ⊆ ↑S := by
    intro v hv
    exact (Set.Finite.mem_toFinset _).mpr hv
  rw [← finprod_eq_prod_of_mulSupport_subset _ h,
    FinitePlace.prod_eq_inv_abs_norm (by norm_num : (2 : ℚ) ≠ 0)]
  norm_num

private theorem support_nonempty : S.Nonempty := by
  by_contra! h
  have := product_two
  rw [h, prod_empty] at this
  norm_num at this

private theorem diag_rank : (diagonal a).rank = 2 := by
  have h : (diagonal a).det ≠ 0 := by norm_num [det_diagonal, Fin.prod_univ_two, a]
  rw [rank_of_det_ne_zero h, Fintype.card_fin]

private theorem achieved (v : V) :
    ∀ x y, ‖FinitePlace.embedding v.maximalIdeal (diagonal a x y) -
      (L v * R v) x y‖ ≤ 1 * v 2 := by
  have hh : ‖(FinitePlace.embedding v.maximalIdeal : ℚ →+* CompletionAt v) 2‖ = v 2 :=
    FinitePlace.norm_embedding_eq v 2
  have hn := apply_nonneg v (2 : ℚ)
  simp only [Fin.forall_fin_two]
  norm_num [diagonal_apply, a, Matrix.mul_apply, L, R, hh, hn] at *
  exact hh.le

private theorem arch_two : (∏ w : InfinitePlace ℚ, w 2 ^ w.mult) = 2 := by
  rw [InfinitePlace.prod_eq_abs_norm]
  norm_num

private theorem lower (δ : V → ℝ) (hr : ∀ v ∈ S, δ v ∈ Set.Icc (0 : ℝ) 1)
    (P : ∀ v : V, Matrix (Fin 2) (Fin 1) (CompletionAt v))
    (Q : ∀ v : V, Matrix (Fin 1) (Fin 2) (CompletionAt v))
    (he : ∀ v ∈ S, ∀ x y, ‖FinitePlace.embedding v.maximalIdeal (diagonal a x y) -
      (P v * Q v) x y‖ ≤ 1 * δ v) :
    1 ≤ 2 * ∏ v ∈ S, δ v := by
  have ha (x) : a x ≠ 0 := by unfold a; split <;> norm_num
  have h := crossing_bound a ha S (fun _ => 1) P Q (fun _ => 1) δ
    (fun v _ => sizes v) hr (fun _ _ => zero_le_one) (fun v _ => sizes v) he
  simp only [Fin.prod_univ_two, show a 0 = 1 by rfl, show a 1 = 2 by rfl, map_one,
    one_mul, arch_two] at h
  simpa using h

private theorem sharp : 1 ≤ 2 * (∏ v ∈ S, v 2) ∧ 2 * (∏ v ∈ S, v 2) = 1 := by
  refine ⟨lower (fun v => v 2) (fun v _ => ⟨apply_nonneg _ _, unit_bound v⟩)
    L R (fun v _ => achieved v), ?_⟩
  rw [product_two]
  norm_num

private theorem impossible (P : ∀ v : V, Matrix (Fin 2) (Fin 1) (CompletionAt v))
    (Q : ∀ v : V, Matrix (Fin 1) (Fin 2) (CompletionAt v)) :
    ∃ v ∈ S, ∃ x y, v 2 ^ 2 <
      ‖FinitePlace.embedding v.maximalIdeal (diagonal a x y) - (P v * Q v) x y‖ := by
  by_contra! h
  have hr (v : V) (_ : v ∈ S) : v 2 ^ 2 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sq_nonneg _, pow_le_one₀ (apply_nonneg v _) (unit_bound v)⟩
  have b := lower _ hr P Q (by simpa only [one_mul] using h)
  rw [prod_pow, product_two] at b
  norm_num at b

-- Even without a factorization, quarter precision on the identity forces
-- full rank at some place. The general bound pays the archimedean factor 2!.
private theorem identity_rank (Z : ∀ v : V, Matrix (Fin 2) (Fin 2) (CompletionAt v))
    (he : ∀ v ∈ S, ∀ x y, ‖FinitePlace.embedding v.maximalIdeal
      ((1 : Matrix (Fin 2) (Fin 2) ℚ) x y) - Z v x y‖ ≤ v 2 ^ 2) :
    ∃ v ∈ S, (Z v).rank = 2 := by
  let A := (1 : Matrix (Fin 2) (Fin 2) ℚ)
  have hb (v : V) (x y : Fin 2) : v (A x y) ≤ 1 := by
    by_cases h : x = y <;> simp [A, h]
  have hi (w : InfinitePlace ℚ) (x y : Fin 2) : w (A x y) ≤ 1 := by
    by_cases h : x = y <;> simp [A, h]
  have hr (v : V) (_ : v ∈ S) : v 2 ^ 2 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sq_nonneg _, pow_le_one₀ (apply_nonneg v _) (unit_bound v)⟩
  have h := rank_budget A S Z (fun _ => 1) (fun _ => 1) _ hi
    (fun v _ => hb v) hr (fun v _ => hb v) (by simpa only [one_mul] using he)
  have hw (w : InfinitePlace ℚ) : w 2 = 2 := by
    rw [← InfinitePlace.norm_embedding_eq]
    norm_num
  have hm : (∏ w : InfinitePlace ℚ, (2 : ℝ) ^ w.mult) = 2 := by
    simpa only [hw] using arch_two
  simp only [A, rank_one, Fintype.card_fin, show Nat.factorial 2 = 2 by rfl,
    Nat.cast_ofNat, one_pow, mul_one, one_mul, hm] at h
  by_contra! hn
  have hle : (∏ v ∈ S, (v 2 ^ 2) ^ (2 - (Z v).rank)) ≤ ∏ v ∈ S, v 2 ^ 2 := by
    apply prod_le_prod₀ (fun v hv => pow_nonneg (hr v hv).1 _)
    intro v hv
    have hdim : (Z v).rank ≤ 2 := (Z v).rank_le_width
    have hne := hn v hv
    simpa using pow_le_pow_of_le_one (hr v hv).1 (hr v hv).2
      (show 1 ≤ 2 - (Z v).rank by omega)
  have h' := h.trans (mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℝ) ≤ 2))
  rw [prod_pow, product_two] at h'
  norm_num at h'

end

#print axioms V
#print axioms S
#print axioms a
#print axioms L
#print axioms R
#print axioms unit_bound
#print axioms sizes
#print axioms product_two
#print axioms achieved
#print axioms arch_two
#print axioms lower
#print axioms tensor_identity
#print axioms band_two
#print axioms support_nonempty
#print axioms diag_rank
#print axioms sharp
#print axioms impossible
#print axioms identity_rank

end Consumer
