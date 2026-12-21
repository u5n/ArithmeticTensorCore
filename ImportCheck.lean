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

namespace FilterTests
open ArithmeticTensorCore.Hodge
noncomputable section

private abbrev I := Fin 2
private def wt (i : I) : ℤ := if i = 0 then 1 else 0
private def flat (_ : I) : ℤ := 0
private def topVec (i : I) : ℚ := if i = 0 then 1 else 0
private def lowVec (i : I) : ℚ := if i = 0 then 0 else 1

private theorem top_inside : topVec ∈ step ℚ wt 1 := by
  intro i hi
  by_cases h : i = 0
  · simp [h,wt] at hi
  · simp [topVec,h]

private theorem dimension_test : Module.finrank ℚ (step ℚ wt 1) = 1 ∧
    width wt 0 = width wt 1 + Fintype.card {i // wt i = 0} ∧ topVec ∈ step ℚ wt 0 := by
  refine ⟨?_, jump wt 0, decreasing ℚ wt (by decide : (0 : ℤ) ≤ 1) top_inside⟩
  rw [dim_step]
  decide

private theorem graded_test :
    symbol ℚ wt 1 (lift ℚ wt 1 (fun _ => 3)) = fun _ => 3 :=
  symbol_lift _ _ _

private theorem higher_dies :
    symbol ℚ wt 0 ⟨topVec,dimension_test.2.2⟩ = 0 :=
  (symbol_zero_iff wt 0 _).mpr top_inside

private def shear : (I → ℚ) →ₗ[ℚ] (I → ℚ) where
  toFun x i := if i = 0 then x 0 + x 1 else x i
  map_add' x y := by ext i; by_cases h : i = 0 <;> simp [h]; ring
  map_smul' c x := by ext i; by_cases h : i = 0 <;> simp [h,mul_add]

private theorem shear_ok : Preserves wt wt shear := by
  intro p x hx i hi
  by_cases h : i = 0
  · subst i
    have h1 : wt 1 < p := lt_of_le_of_lt (by decide : wt 1 ≤ wt 0) hi
    simp [shear,hx 0 hi,hx 1 h1]
  · simpa [shear,h] using hx i hi

private theorem graded_shear :
    grMap shear_ok 0 (symbol ℚ wt 0 ⟨lowVec, by
      intro i hi
      unfold wt at hi
      split at hi <;> omega⟩) = (fun _ => 1) := by
  rw [gr_natural]
  funext i
  have h : i.val ≠ 0 := by
    intro hz
    have he := i.property
    simp [hz,wt] at he
  change shear lowVec i.val = 1
  simp [shear,h,lowVec]

private theorem graded_laws :
    grMap (show Preserves wt wt (LinearMap.id (R := ℚ)) from fun _ _ h => h) 1 = LinearMap.id ∧
    grMap (show Preserves wt wt (shear.comp shear) from
      fun q x hx => shear_ok q _ (shear_ok q x hx)) 0 = (grMap shear_ok 0).comp (grMap shear_ok 0) :=
  ⟨gr_id ℚ wt 1, gr_comp shear_ok shear_ok 0⟩

private theorem paired_test :
    Sum.elim topVec topVec ∈ step ℚ (Sum.elim wt wt) 1 ∧
    ∀ x ∈ step ℚ wt 1, ∑ i, lowVec i * x i = 0 := by
  refine ⟨(directSum wt wt 1 topVec topVec).mpr ⟨top_inside,top_inside⟩, ?_⟩
  apply (dual_iff wt 0 lowVec).mp
  intro i hi
  by_cases hi0 : i = 0
  · simp [lowVec,hi0]
  · simp [wt,hi0] at hi

private theorem tensor_test :
    outer topVec topVec ∈ step ℚ (tensorWeight wt wt) 2 := by
  rw [tensor_span]
  exact Submodule.subset_span ⟨1,topVec,top_inside,topVec,top_inside,rfl⟩

private theorem contraction_test :
    ∃ z ∈ step ℚ (tensorWeight (tensorWeight wt (fun i => -wt i)) wt) 1,
      tracePair ℚ I I z = topVec :=
  show topVec ∈ Submodule.map (tracePair ℚ I I)
    (step ℚ (tensorWeight (tensorWeight wt (fun i => -wt i)) wt) 1) from by
      rw [contraction]
      exact top_inside

/-- Both a surviving row and a surviving column are essential. -/
private def cross : Matrix I I ℚ := Matrix.of fun i j => if i = j then 0 else 1

private theorem sharp_staircase : cross.rank = 2 ∧
    cross.rank ≤ width wt 1 + width wt 1 ∧ width wt 1 = 1 := by
  have hu : cross.det ≠ 0 := by norm_num [Matrix.det_fin_two,cross]
  refine ⟨by rw [rank_of_det_ne_zero hu]; rfl, staircase cross wt wt 1 1 ?_, by decide⟩
  rintro ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> norm_num [cross,wt,tensorWeight]

private theorem column_test :
    (Matrix.of fun i (_ : I) => topVec i).rank ≤ width wt 1 :=
  column_bound _ wt 1 (fun i _ hi => top_inside i hi)

private def permute : Equiv.Perm I →* Module.End ℚ (I → ℚ) where
  toFun g := {
    toFun := fun x i => x (g.symm i)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  map_one' := rfl
  map_mul' _ _ := rfl

private def total : (I → ℚ) →ₗ[ℚ] ℚ where
  toFun x := ∑ i, x i
  map_add' x y := by simp [sum_add_distrib]
  map_smul' c x := by simp [mul_add]

private def diff : I → ℚ := topVec - lowVec
private theorem killed : total diff = 0 := by
  norm_num [total,Fin.sum_univ_two,diff,topVec,lowVec]

private theorem invariant (g : Equiv.Perm I) (y) : total (permute g y) = total y :=
  Equiv.sum_comp g.symm y

private theorem flat_ok (g) : Preserves flat flat (permute g) :=
  fun _ _ hy i hi => hy (g.symm i) hi

private def filteredDiff : step ℚ flat 0 := ⟨diff,fun i hi => by simp [flat] at hi⟩

private theorem orbit_test :
    orbitSpan permute diff ≤ LinearMap.ker total ∧
    Module.finrank ℚ (orbitSpan permute diff) ≤ 1 := by
  have ht : Function.Surjective total := by
    intro c
    exact ⟨fun i => if i = 0 then c else 0, by simp [total,Fin.sum_univ_two]⟩
  have h := orbit_bound permute 1 diff total invariant killed
  rw [LinearMap.range_eq_top.mpr ht, finrank_top, Module.finrank_self,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
  exact ⟨orbit_relations permute 1 diff total invariant killed,by omega⟩

private theorem filtered_orbit_test :
    Module.finrank ℚ (LinearMap.range (total.comp (step ℚ flat 0).subtype)) +
    Module.finrank ℚ (orbitSpan (stepAction permute flat_ok 0) filteredDiff) ≤ width flat 0 :=
  filtered_orbit permute flat_ok 0 filteredDiff total invariant killed

private theorem moved : permute (Equiv.swap (0 : I) 1) diff 0 = -1 ∧ diff 0 = 1 := by
  change diff ((Equiv.swap (0 : I) 1).symm 0) = -1 ∧ diff 0 = 1
  simp [diff,topVec,lowVec]

private theorem band_support (v : V) (i j : I) :
    wt i + flat j < 1 → (L v * R v) i j = 0 := by
  by_cases h : i = 0 <;> simp [L,R,wt,flat,h,Matrix.mul_apply]

private theorem product_test :
    1 ≤ (∏ s : InfinitePlace ℚ, (((diagonal a).rank.factorial : ℝ) *
      archScale (diagonal a) ^ (diagonal a).rank) ^ s.mult) *
      ∏ v ∈ S, v 2 ^ ((diagonal a).rank - (width wt 1 + width flat 1)) := by
  simpa using filtered_product (diagonal a) S (fun v => L v * R v)
    (fun _ => wt) (fun _ => flat) (fun _ => 1) (fun _ => 1)
    (fun _ => archScale (diagonal a)) (fun _ => 1) (fun v => v 2)
    (fun s x y => le_ceilingOne
      (fun p : InfinitePlace ℚ × I × I => p.1 (diagonal a p.2.1 p.2.2)) (s,x,y))
    (fun v _ x y => by by_cases e : x = y <;> simp [e,sizes])
    (fun v _ => ⟨apply_nonneg _ _,unit_bound v⟩)
    (fun v _ x y => by by_cases e : x = y <;> simp [e,sizes])
    (fun v _ => achieved v) (fun v _ => band_support v)

private theorem height_test :
    (∑ v ∈ S, Real.logb 2 (v 2)⁻¹) ≤ 1 + 2 * binarySize (diagonal a) := by
  have hr (v : V) (_ : v ∈ S) : v 2 ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨v.val.pos (by norm_num),unit_bound v⟩
  have hs (v : V) : finiteScale (diagonal a) v = 1 := by
    apply ceilingOne_eq_one
    rintro ⟨i,j⟩
    by_cases h : i = j <;> simp [h,sizes]
  have h := filtered_height (diagonal a) S (fun v => L v * R v) (fun v => v 2)
    (fun _ => wt) (fun _ => flat) (fun _ => 1) (fun _ => 1) hr
    (fun v _ i j => by rw [hs]; exact achieved v i j) (fun v _ => band_support v)
  have hw : width wt 1 = 1 := by decide
  have hf : width flat 1 = 0 := by decide
  norm_num [diag_rank,hw,hf,show Nat.factorial 2 = 2 by rfl,Real.logb_self_eq_one (show (1 : ℝ) < 2 by norm_num)] at h
  simpa only [Real.logb_inv, sum_neg_distrib] using h

end
end FilterTests

namespace SliceTests
open ArithmeticTensorCore.Tate
noncomputable section

private def twice : ℚ →ₗ[ℚ] ℚ := (2 : ℚ) • LinearMap.id
private def thrice : ℚ →ₗ[ℚ] ℚ := (3 : ℚ) • LinearMap.id

private theorem two_onto : Function.Surjective twice := by
  intro y
  exact ⟨y / 2,by simp [twice]; ring⟩

private def cut : Slice twice twice where
  res := thrice
  injective := by
    intro x y he
    simp [thrice] at he
    exact he
  prime := 5
  frob x := 5*x
  sectionFrob y := 5*y
  commutes x := by simp [thrice]; ring
  cycle_frob _ := rfl
  lift x _ _ _ := two_onto x

private theorem lift_test : Function.Bijective cut.res ∧ cut.frob 2 = 5 * 2 ∧
    (∃ d, cut.res (twice d) = twice 3) ∧ Function.Surjective twice := by
  have ho := (identify cut.res cut.injective (m := 1)
    (by simp) (by simp)).2.2
  have hx : cut.res 2 = twice 3 := by norm_num [cut,twice,thrice]
  exact ⟨ho,cut.eigen hx,cut.lift_section ho.2 3,cut.ascend two_onto⟩

private abbrev Fib (b : Bool) := Fin (if b then 1 else 2)
private def pencil (b : Bool) : Slice twice (LinearMap.id : (Fib b → ℚ) →ₗ[ℚ] (Fib b → ℚ)) where
  res := {
    toFun := fun x _ => x
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  injective := fun _ _ he => congrFun he ⟨0,by cases b <;> decide⟩
  prime := 5
  frob x := (5 : ℚ) • x
  sectionFrob x := (5 : ℚ) • x
  commutes _ := rfl
  cycle_frob _ := rfl
  lift x _ _ _ := two_onto x

private theorem pencil_test :
    ∃ b, b = true ∧ Function.Bijective (pencil b).res ∧ Function.Surjective twice := by
  have h := Slice.threefold ℚ (fun _ : Bool => ℚ) (fun b => Fib b → ℚ)
    (fun _ => ℚ) (fun b => Fib b → ℚ) (fun _ => twice) (fun _ => LinearMap.id)
    1 pencil (fun _ => by simp)
    (fun h => by have := h true; simp [Fib] at this) (fun _ => Function.surjective_id)
  obtain ⟨b,_,hb,hi,_,hc⟩ := h
  cases b
  · simp [Fib] at hb
  · exact ⟨true,rfl,hi,hc⟩

private theorem dimension_five : Function.Surjective twice :=
  tower ℚ (fun _ => ℚ) (fun _ => ℚ) (fun _ => twice) two_onto (fun _ _ => cut) 5 (by decide)

private theorem cross_field : Function.Surjective (LinearMap.id : ℝ →ₗ[ℝ] ℝ) := by
  apply transfer twice _ dimension_five
  · simp
  · rw [LinearMap.range_eq_top.mpr two_onto]
    simp

open FilterTests
private def diagMap : ℚ →ₗ[ℚ] (I → ℚ) where
  toFun c _ := c
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def conjugates (j : I) : Equiv.Perm I := if j = 0 then 1 else Equiv.swap 0 1
private def normMap := (2 : ℚ) • total

private theorem trace_formula (x : I → ℚ) :
    diagMap (normMap x) = ∑ a : I, (2 : ℚ) • permute (conjugates a) x := by
  funext i
  rw [Fin.sum_univ_two]
  change 2 * (∑ j, x j) = 2 * x ((conjugates 0).symm i) + 2 * x ((conjugates 1).symm i)
  have hid : (conjugates 0).symm = Equiv.refl I := rfl
  rw [hid, Equiv.refl_apply]
  fin_cases i <;> simp [Fin.sum_univ_two,conjugates] <;> ring

private theorem trace_test :
    diagMap ((4 : ℚ)⁻¹ • normMap (diagMap 3)) = diagMap 3 := by
  have he : diagMap 3 ∈ fixedSpace permute := fun _ => rfl
  have h := descend permute diagMap LinearMap.id (diagMap 3) he
    (diagMap 3) rfl conjugates (fun _ => 2) (by norm_num [Fin.sum_univ_two]) normMap trace_formula
  norm_num [Fin.sum_univ_two] at h ⊢
  exact h

private theorem rational_descent : LinearMap.range diagMap = fixedSpace permute :=
  image_eq_fixed permute diagMap LinearMap.id (fun _ _ => rfl)
    (fun x _ => ⟨x,rfl⟩) conjugates (fun _ => 2) (by norm_num [Fin.sum_univ_two])
    normMap trace_formula

end
end SliceTests

namespace TraceTests
open ArithmeticTensorCore.Frobenius
noncomputable section

/-- At angle zero the symmetric square has trace three. -/
private theorem square_trace : character 2 0 = 3 := by norm_num [character]

private def pulse (d : ℝ) := triangle 1 d (2,1)
private def baseCost := Real.log 2 * Real.exp (-(Real.log 2)/2)

private theorem pulse_range (d : ℝ) : pulse d ∈ Set.Icc 0 baseCost := by
  have hb : 0 ≤ baseCost := mul_nonneg (Real.log_nonneg (by norm_num)) (Real.exp_pos _).le
  have e : pulse d = baseCost * max (1 - |d - Real.log 2|) 0 := by simp [pulse,triangle,baseCost]
  rw [e]
  exact ⟨mul_nonneg hb (le_max_right _ _), mul_le_of_le_one_right hb
    (max_le (sub_le_self _ (abs_nonneg _)) zero_le_one)⟩

private def channel (d : ℝ) : Estimate Unit 2 0 (fun _ => 0) {(2,1)} 1 d where
  corr _ _ := 3
  cost _ := baseCost * 3
  loss _ := 0
  degree _ _ := 0
  trace := by simp [square_trace]
  height := by simp
  localPlus := by
    intro i
    rw [sum_singleton]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right (pulse_range d).2 (by norm_num))
  localMinus := by
    intro i
    rw [sum_singleton]
    exact add_nonneg (mul_nonneg ((pulse_range d).1.trans (pulse_range d).2) (by norm_num))
      (mul_nonneg (pulse_range d).1 (by norm_num))

private theorem nonlinear_test :
    |traceSum 2 0 (fun _ => 0) {(2,1)} 1 (Real.log 2)| ≤ baseCost * 3 := by
  simpa [channel] using cancellation (channel (Real.log 2))

private theorem pulse_positive : 0 < traceSum 2 0 (fun _ => 0) {(2,1)} 1 (Real.log 2) := by
  simp [traceSum,triangle,square_trace]
  positivity

private def linearFactor (z : ℂ) := z - 1/2
private def rightSide := {z : ℂ | 1/2 < z.re}

private theorem no_pole (z) (hz : z ∈ rightSide) : linearFactor z ≠ 0 := by
  intro h
  have he := sub_eq_zero.mp h
  subst z
  norm_num [rightSide] at hz

private theorem analytic_factor : AnalyticOnNhd ℂ linearFactor rightSide :=
  fun _ _ => analyticAt_id.sub analyticAt_const

private theorem analytic_inverse : AnalyticOnNhd ℂ (fun z => (linearFactor z)⁻¹) rightSide :=
  fun z hz => (analytic_factor z hz).inv (no_pole z hz)

private theorem ode (z : ℂ) (hz : z ∈ rightSide) :
    deriv linearFactor z = linearFactor z * (linearFactor z)⁻¹ := by
  rw [mul_inv_cancel₀ (no_pole z hz)]
  exact ((hasDerivAt_id z).sub_const ((1 : ℂ)/2)).deriv

private theorem nonzero_test : linearFactor 3 ≠ 0 :=
  regular_nonzero (isOpen_lt continuous_const Complex.continuous_re)
    (convex_halfSpace_re_gt _).isPreconnected analytic_factor analytic_inverse ode
    (a := 2) (by norm_num) (by norm_num [linearFactor]) (by norm_num)

private theorem reflection_test (z : ℂ) (hz : linearFactor z = 0) : z.re = 1/2 := by
  apply critical_line 2 0 (fun _ => 0) 1 (fun _ => {(2,1)}) channel (baseCost * 3)
    (fun d _ => by simp [channel]) linearFactor analytic_factor
    (fun _ => ⟨_,analytic_inverse,ode⟩) (by norm_num [linearFactor]) _ z hz
  intro x hx
  unfold linearFactor at *
  rw [sub_eq_zero.mp hx]
  ring

private theorem centered_zero : linearFactor (1/2) = 0 := sub_self _

end
end TraceTests

#print axioms FilterTests.I
#print axioms FilterTests.wt
#print axioms FilterTests.flat
#print axioms FilterTests.topVec
#print axioms FilterTests.lowVec
#print axioms FilterTests.top_inside
#print axioms FilterTests.dimension_test
#print axioms FilterTests.graded_test
#print axioms FilterTests.higher_dies
#print axioms FilterTests.shear
#print axioms FilterTests.shear_ok
#print axioms FilterTests.graded_shear
#print axioms FilterTests.graded_laws
#print axioms FilterTests.paired_test
#print axioms FilterTests.tensor_test
#print axioms FilterTests.contraction_test
#print axioms FilterTests.cross
#print axioms FilterTests.sharp_staircase
#print axioms FilterTests.column_test
#print axioms FilterTests.permute
#print axioms FilterTests.total
#print axioms FilterTests.diff
#print axioms FilterTests.killed
#print axioms FilterTests.invariant
#print axioms FilterTests.flat_ok
#print axioms FilterTests.filteredDiff
#print axioms FilterTests.orbit_test
#print axioms FilterTests.filtered_orbit_test
#print axioms FilterTests.moved
#print axioms FilterTests.band_support
#print axioms FilterTests.product_test
#print axioms FilterTests.height_test
#print axioms SliceTests.twice
#print axioms SliceTests.thrice
#print axioms SliceTests.two_onto
#print axioms SliceTests.cut
#print axioms SliceTests.lift_test
#print axioms SliceTests.Fib
#print axioms SliceTests.pencil
#print axioms SliceTests.pencil_test
#print axioms SliceTests.dimension_five
#print axioms SliceTests.cross_field
#print axioms SliceTests.diagMap
#print axioms SliceTests.conjugates
#print axioms SliceTests.normMap
#print axioms SliceTests.trace_formula
#print axioms SliceTests.trace_test
#print axioms SliceTests.rational_descent
#print axioms TraceTests.square_trace
#print axioms TraceTests.pulse
#print axioms TraceTests.baseCost
#print axioms TraceTests.pulse_range
#print axioms TraceTests.channel
#print axioms TraceTests.nonlinear_test
#print axioms TraceTests.pulse_positive
#print axioms TraceTests.linearFactor
#print axioms TraceTests.rightSide
#print axioms TraceTests.no_pole
#print axioms TraceTests.analytic_factor
#print axioms TraceTests.analytic_inverse
#print axioms TraceTests.ode
#print axioms TraceTests.nonzero_test
#print axioms TraceTests.reflection_test
#print axioms TraceTests.centered_zero

end Consumer
