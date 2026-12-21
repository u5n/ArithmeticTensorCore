module

public import Mathlib.NumberTheory.NumberField.ProductFormula
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Algebra.Order.Ring.IsNonarchimedean

public section

/-!
# Simultaneous approximation at one cut
The five public results follow the private, Mathlib-only verification.
-/

open Matrix NumberField Finset
namespace ATG
section Local
variable {F : Type*} [NormedField F] {I : Type*} [Fintype I] [DecidableEq I]

private theorem perm_estimate (A : Matrix I I F) (b : I → ℝ)
    (h : ∀ i j, ‖A i j‖ ≤ b i) (σ : Equiv.Perm I) :
    ‖((Equiv.Perm.sign σ : ℤ) : F) * ∏ i, A (σ i) i‖ ≤ ∏ i, b i := by
  have hu : ‖((Equiv.Perm.sign σ : ℤ) : F)‖ = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [norm_mul, hu, one_mul, norm_prod, ← Equiv.prod_comp σ b]
  exact prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => h (σ i) i)

private theorem det_le_rows (A : Matrix I I F) (b : I → ℝ)
    (h : ∀ i j, ‖A i j‖ ≤ b i) :
    ‖A.det‖ ≤ (Fintype.card I).factorial * ∏ i, b i := by
  rw [det_apply']
  refine (norm_sum_le _ _).trans ?_
  simpa [Fintype.card_perm] using sum_le_sum (s := univ) (fun σ _ => perm_estimate A b h σ)

variable [IsUltrametricDist F]

private theorem ultra_sum {T : Type*} [Fintype T] [Nonempty T] {f : T → F} {b : ℝ}
    (h : ∀ i, ‖f i‖ ≤ b) : ‖∑ i, f i‖ ≤ b :=
  (IsNonarchimedean.apply_sum_le_sup IsUltrametricDist.isNonarchimedean_norm
    (g := f) univ_nonempty).trans (sup'_le _ _ fun i _ => h i)

private theorem det_le_rows_ultra (A : Matrix I I F) (b : I → ℝ)
    (h : ∀ i j, ‖A i j‖ ≤ b i) : ‖A.det‖ ≤ ∏ i, b i := by
  rw [det_apply']
  exact ultra_sum (perm_estimate A b h)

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

-- Only terms with at least n - rank(Z) error rows can contribute.
private theorem det_rank_defect (A Z : Matrix I I F) (b : I → ℝ) {δ : ℝ}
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
end Local

section Linear
variable {K : Type*} [Field K] {I J : Type*} [Fintype I] [Fintype J]

private theorem selectRows (A : Matrix I J K) :
    ∃ i : Fin A.rank ↪ I, (A.submatrix i id).rank = A.rank := by
  classical
  obtain ⟨T, a, ha, hs, hi⟩ := exists_linearIndependent' K A.row
  let := Fintype.ofInjective a ha
  have hc : Fintype.card T = A.rank := by
    rw [rank_eq_finrank_span_row, ← hs, finrank_span_eq_card hi]
  let e := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨⟨a ∘ e, ha.comp e.injective⟩, ?_⟩
  have h := hi.comp e e.injective
  rw [rank_eq_finrank_span_row]
  exact (finrank_span_eq_card h).trans (Fintype.card_fin _)

private theorem maximal_minor (A : Matrix I J K) :
    ∃ (i : Fin A.rank ↪ I) (j : Fin A.rank ↪ J), (A.submatrix i j).det ≠ 0 := by
  classical
  obtain ⟨i, hi⟩ := selectRows A
  let B := (A.submatrix i id)ᵀ
  have hB : B.rank = A.rank := (rank_transpose _).trans hi
  obtain ⟨j, hj⟩ := selectRows B
  let e := finCongr hB.symm
  let k := e.toEmbedding.trans j
  refine ⟨i, k, ?_⟩
  have h : (A.submatrix i k).rank = Fintype.card (Fin A.rank) := by
    rw [Fintype.card_fin, ← rank_transpose]
    change ((B.submatrix j id).submatrix e (Equiv.refl _)).rank = _
    rw [rank_submatrix, hj, hB]
  exact ((isUnit_iff_isUnit_det _).mp
    (mulVec_surjective_iff_isUnit.mp (mulVec_surjective_iff_rank_eq_card.mpr h))).ne_zero
end Linear

variable {K : Type*} [Field K] [NumberField K]

private theorem finite_product_bound {x : K} (hx : x ≠ 0) (S : Finset (FinitePlace K))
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

section Square
variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem integral_det (v : FinitePlace K) (A : Matrix I I K)
    (hA : ∀ i j, v (A i j) ≤ 1) : v A.det ≤ 1 := by
  let f : K →+* v.maximalIdeal.adicCompletion K := FinitePlace.embedding v.maximalIdeal
  rw [← FinitePlace.norm_embedding_eq v, RingHom.map_det]
  have h : ∀ i j, ‖(f.mapMatrix A) i j‖ ≤ (1 : ℝ) := by
    intro i j
    change ‖f (A i j)‖ ≤ 1
    simpa [f] using hA i j
  simpa using det_le_rows_ultra (f.mapMatrix A) (fun _ => 1) h

private theorem square_budget (A : Matrix I I K) (hA : A.det ≠ 0)
    (S : Finset (FinitePlace K)) (Z : ∀ v : FinitePlace K, Matrix I I (v.maximalIdeal.adicCompletion K))
    (H δ : FinitePlace K → ℝ)
    (hint : ∀ v ∉ S, ∀ i j, v (A i j) ≤ 1)
    (hr : ∀ v ∈ S, δ v ∈ Set.Icc (0 : ℝ) 1)
    (hb : ∀ v ∈ S, ∀ i j, v (A i j) ≤ H v)
    (he : ∀ v ∈ S, ∀ i j,
      ‖FinitePlace.embedding v.maximalIdeal (A i j) - Z v i j‖ ≤ H v * δ v) :
    1 ≤ (∏ w : InfinitePlace K, w A.det ^ w.mult) *
      ∏ v ∈ S, H v ^ Fintype.card I * δ v ^ (Fintype.card I - (Z v).rank) := by
  refine (finite_product_bound hA S (fun v hv => integral_det v A (hint v hv))).trans ?_
  refine mul_le_mul_of_nonneg_left ?_
    (prod_nonneg fun w _ => pow_nonneg (apply_nonneg w _) _)
  refine prod_le_prod₀ (fun v _ => apply_nonneg v _) ?_
  intro v hv
  rw [← FinitePlace.norm_embedding_eq v, RingHom.map_det]
  have h : ∀ i j, ‖((FinitePlace.embedding v.maximalIdeal : K →+* v.maximalIdeal.adicCompletion K).mapMatrix A) i j‖ ≤ H v :=
    fun i j => (FinitePlace.norm_embedding_eq v _).le.trans (hb v hv i j)
  simpa only [prod_const, card_univ] using
    det_rank_defect _ (Z v) (fun _ => H v) (hr v hv).1 (hr v hv).2 h (he v hv)
end Square

variable {I J : Type*} [Fintype I] [Fintype J]

omit [Fintype I] in
private theorem minor_budget {n : ℕ} (A : Matrix I J K) (i : Fin n → I) (j : Fin n → J)
    (hA : (A.submatrix i j).det ≠ 0) (S : Finset (FinitePlace K))
    (Z : ∀ v : FinitePlace K, Matrix I J (v.maximalIdeal.adicCompletion K))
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

/-- A simultaneous bound for a rectangular flattening A over a number field.
At each selected finite place v we approximate its entries over the completion,
with relative radius δ and entry bound H. The other finite places are integral.
The shortfall in rank contributes that many powers of δ. The archimedean
factor uses the entry bound B, the factorial of the rank and place multiplicity.
Adapted from P19 §2, Theorem 2.1 and §16.2 (16.4), at one cut. -/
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

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- The diagonal block of a shared label with nonzero coefficients a.
For approximations factoring through m v dimensions the exact archimedean
factor is the product of the coefficients' absolute values, without a factorial.
This adapts the identity block on P19 p. 6 and the one-cut rules on p. 81. -/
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
  have hm : (L v * R v).rank ≤ m v := by
    simpa using ((rank_mul_le_left (L v) (R v)).trans (rank_le_card_width _))
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (hr v hv).1 (hr v hv).2
    (Nat.sub_le_sub_left hm _)) (pow_nonneg (hH v hv) _)

/-- Counting the entries of a nonzero determinant monomial gives a
second proof of the filtered rank bound, independent of row splitting. -/
private theorem supportRank {F : Type*} [Field F] (A : Matrix I J F)
    (w : I → ℤ) (u : J → ℤ) (p k : ℤ)
    (h : ∀ i j, w i + u j < p → A i j = 0) :
    A.rank ≤ Fintype.card {i // k ≤ w i} + Fintype.card {j // p-k+1 ≤ u j} := by
  classical
  obtain ⟨i,j,hA⟩ := maximal_minor A
  have hs : ∃ σ : Equiv.Perm (Fin A.rank), ∀ l, A (i (σ l)) (j l) ≠ 0 := by
    by_contra! hn
    apply hA
    rw [det_apply']
    apply sum_eq_zero
    intro σ _
    obtain ⟨l,hl⟩ := hn σ
    have hp : (∏ t, (A.submatrix i j) (σ t) t) = 0 :=
      prod_eq_zero (mem_univ l) hl
    rw [hp,mul_zero]
  obtain ⟨σ,hσ⟩ := hs
  have hc (l) (hl : ¬ k ≤ w (i (σ l))) : p-k+1 ≤ u (j l) := by
    have ha : ¬ w (i (σ l)) + u (j l) < p := fun e => hσ l (h _ _ e)
    omega
  let b : Fin A.rank → {i // k ≤ w i} ⊕ {j // p-k+1 ≤ u j} :=
    fun l => if a : k ≤ w (i (σ l)) then .inl ⟨_,a⟩ else .inr ⟨_,hc l a⟩
  have hb : Function.Injective b := by
    intro x y he
    by_cases hx : k ≤ w (i (σ x)) <;> by_cases hy : k ≤ w (i (σ y))
    · simp only [b,dite_eq_left hx,dite_eq_left hy,Sum.inl.injEq] at he
      exact σ.injective (i.injective (congrArg Subtype.val he))
    · simp [b,hx,hy] at he
    · simp [b,hx,hy] at he
    · simp only [b,dite_eq_right hx,dite_eq_right hy,Sum.inr.injEq] at he
      exact j.injective (congrArg Subtype.val he)
  simpa using Fintype.card_le_of_injective b hb

/-- P20 §B6 adapted weights and Theorem A.1(3), finite fixed-cut variant.
Any integral threshold k splits the eligible rows from the eligible columns.
The loss in rank is inferred from the zero pattern of the local models. -/
theorem filteredCut (A : Matrix I J K) (S : Finset (FinitePlace K))
    (Z : ∀ v : FinitePlace K, Matrix I J (v.maximalIdeal.adicCompletion K))
    (w : FinitePlace K → I → ℤ) (u : FinitePlace K → J → ℤ)
    (p k : FinitePlace K → ℤ)
    (B : InfinitePlace K → ℝ) (H δ : FinitePlace K → ℝ)
    (ha : ∀ w : InfinitePlace K, ∀ x y, w (A x y) ≤ B w)
    (hint : ∀ v ∉ S, ∀ x y, v (A x y) ≤ 1)
    (hr : ∀ v ∈ S, δ v ∈ Set.Icc (0 : ℝ) 1)
    (hb : ∀ v ∈ S, ∀ x y, v (A x y) ≤ H v)
    (he : ∀ v ∈ S, ∀ x y,
      ‖FinitePlace.embedding v.maximalIdeal (A x y) - Z v x y‖ ≤ H v * δ v)
    (hf : ∀ v ∈ S, ∀ i j, w v i + u v j < p v → Z v i j = 0) :
    1 ≤ (∏ s : InfinitePlace K, ((A.rank.factorial : ℝ) * B s ^ A.rank) ^ s.mult) *
      ∏ v ∈ S, H v ^ A.rank *
        δ v ^ (A.rank - (Fintype.card {i // k v ≤ w v i} +
          Fintype.card {j // p v-k v+1 ≤ u v j})) := by
  have hn (a : ℝ) (b : ∀ (_ : I) (_ : J), 0 ≤ a) :
      0 ≤ a ^ A.rank := by
    by_cases h0 : A.rank = 0
    · simp [h0]
    obtain ⟨i,j,_⟩ := maximal_minor A
    let r : Fin A.rank := ⟨0,Nat.pos_of_ne_zero h0⟩
    exact pow_nonneg (b (i r) (j r)) _
  have hh (v) (hv : v ∈ S) : 0 ≤ H v ^ A.rank :=
    hn _ (fun i j => ((apply_nonneg v _).trans (hb v hv i j)))
  refine (simultaneous A S Z B H δ ha hint hr hb he).trans (mul_le_mul_of_nonneg_left ?_ ?_)
  · refine prod_le_prod₀ (fun v hv => mul_nonneg (hh v hv) (pow_nonneg (hr v hv).1 _)) ?_
    intro v hv
    have hz := supportRank (Z v) (w v) (u v) (p v) (k v) (hf v hv)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (hr v hv).1 (hr v hv).2
      (Nat.sub_le_sub_left hz _)) (hh v hv)
  · exact prod_nonneg fun s _ => pow_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (hn _ (fun i j => ((apply_nonneg s _).trans (ha s i j))))) _

/-- P21 §6 and Theorem 7.3, a linear consequence under an explicit
equivariance hypothesis. The representation can itself be a tensor power. -/
theorem orbitBound {F X Y G : Type*} [Field F] [AddCommGroup X] [Module F X]
    [Module.Finite F X] [AddCommGroup Y] [Module F Y] [Group G]
    (ρ : G →* Module.End F X) (σ : G →* Module.End F Y)
    (x : X) (T : X →ₗ[F] Y) (h : ∀ g y, T (ρ g y) = σ g (T y)) (hx : T x = 0) :
    Module.finrank F (LinearMap.range T) +
      Module.finrank F (Submodule.span F (Set.range fun g => ρ g x)) ≤ Module.finrank F X := by
  have ho : Submodule.span F (Set.range fun g => ρ g x) ≤ LinearMap.ker T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    exact LinearMap.mem_ker.mpr ((h g x).trans (by rw [hx, map_zero]))
  exact (Nat.add_le_add_left (Submodule.finrank_mono ho) _).trans_eq
    (LinearMap.finrank_range_add_finrank_ker T)

/-- P38, Corollary 14.1, pp. 74–75. Given a selected section, a
multiplicity sandwich and the geometric criterion for individual classes,
restriction is bijective, each section divisor lifts, and the upstairs cycle
map is onto. The spaces are the relevant Frobenius blocks. -/
theorem tateSlice {F V W U B : Type*} [Field F]
    [AddCommGroup V] [Module F V] [Module.Finite F V]
    [AddCommGroup W] [Module F W] [Module.Finite F W]
    [AddCommGroup U] [Module F U] [AddCommGroup B] [Module F B]
    (c : U →ₗ[F] V) (s : B →ₗ[F] W) (r : V →ₗ[F] W)
    (a : F) (f : V → V) (g : W → W) (m : ℕ)
    (hi : Function.Injective r) (hg : m ≤ Module.finrank F V) (hs : Module.finrank F W ≤ m)
    (comm : ∀ x, r (f x) = g (r x)) (eig : ∀ e, g (s e) = a • s e)
    (lift : ∀ x e, r x = s e → f x = a • x → ∃ d, c d = x)
    (surface : Function.Surjective s) :
    Function.Bijective r ∧ (∀ e, ∃ d, r (c d) = s e) ∧ Function.Surjective c := by
  have hdim : Module.finrank F W ≤ Module.finrank F (LinearMap.range r) := by
    rw [LinearMap.finrank_range_of_inj hi]
    exact hs.trans hg
  have hr : Function.Surjective r := LinearMap.range_eq_top.mp
    (Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) hdim))
  have hc : Function.Surjective c := by
    intro x
    obtain ⟨e,hx⟩ := surface (r x)
    refine lift x e hx.symm (hi ?_)
    rw [comm, map_smul, ← hx, eig]
  refine ⟨⟨hi,hr⟩,?_,hc⟩
  intro e
  obtain ⟨x,hx⟩ := hr (s e)
  obtain ⟨d,hd⟩ := hc x
  exact ⟨d,by rw [hd,hx]⟩

end ATG
