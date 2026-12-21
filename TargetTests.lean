module

import ArithmeticTensorCore
import Solution

/-!
# Concrete tests of the three new ATG signatures

This test is also checked with Challenge in place of Solution.
-/

open ArithmeticTensorCore ArithmeticTensorCore.Hodge Matrix NumberField Finset Module
noncomputable section
namespace TargetTests

private abbrev V := FinitePlace ℚ
private def S : Finset V :=
  (FinitePlace.hasFiniteMulSupport (K := ℚ) (x := 2) (by norm_num)).toFinset

private theorem unit_bound (v : V) : v 2 ≤ 1 := by
  simpa [one_add_one_eq_two] using v.add_le 1 1

private theorem product_two : (∏ v ∈ S, v 2) = (2 : ℝ)⁻¹ := by
  have h : Function.mulSupport (fun v : V => v 2) ⊆ ↑S := by
    intro v hv
    exact (Set.Finite.mem_toFinset _).mpr hv
  rw [← finprod_eq_prod_of_mulSupport_subset _ h,
    FinitePlace.prod_eq_inv_abs_norm (by norm_num : (2 : ℚ) ≠ 0)]
  norm_num

private def weight (i : Fin 2) : ℤ := if i = 0 then 1 else 0

/-- Every approximation of the identity at squared radii has a forbidden
entry somewhere. No rank assumption is imposed on the approximating family. -/
private theorem obstruction (Z : ∀ v : V, Matrix (Fin 2) (Fin 2) (CompletionAt v))
    (he : ∀ v ∈ S, ∀ x y, ‖FinitePlace.embedding v.maximalIdeal
      ((1 : Matrix (Fin 2) (Fin 2) ℚ) x y) - Z v x y‖ ≤ v 2 ^ 2) :
    ∃ v ∈ S, ∃ i j, weight i + 0 < 1 ∧ Z v i j ≠ 0 := by
  by_contra! hn
  let A := (1 : Matrix (Fin 2) (Fin 2) ℚ)
  have hb (v : V) (x y : Fin 2) : v (A x y) ≤ 1 := by
    by_cases h : x = y <;> simp [A, h]
  have hi (w : InfinitePlace ℚ) (x y : Fin 2) : w (A x y) ≤ 1 := by
    by_cases h : x = y <;> simp [A, h]
  have hr (v : V) (_ : v ∈ S) : v 2 ^ 2 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sq_nonneg _, pow_le_one₀ (apply_nonneg v _) (unit_bound v)⟩
  have h := ATG.filteredCut A S Z (fun _ => weight) (fun _ _ => 0)
    (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1) _ hi
    (fun v _ => hb v) hr (fun v _ => hb v) (by simpa only [one_mul] using he) hn
  have hw (w : InfinitePlace ℚ) : w 2 = 2 := by
    rw [← InfinitePlace.norm_embedding_eq]
    norm_num
  have hm : (∏ w : InfinitePlace ℚ, (2 : ℝ) ^ w.mult) = 2 := by
    have hh : (∏ w : InfinitePlace ℚ, w 2 ^ w.mult) = 2 := by
      rw [InfinitePlace.prod_eq_abs_norm]
      norm_num
    simpa only [hw] using hh
  have ex : 2 - (Fintype.card {i // 1 ≤ weight i} +
      Fintype.card {_j : Fin 2 // (1:ℤ)-1+1 ≤ 0}) = 1 := by decide
  simp only [A, rank_one, Fintype.card_fin, show Nat.factorial 2 = 2 by rfl,
    Nat.cast_ofNat, one_pow, mul_one, one_mul, hm, ex, pow_one] at h
  rw [prod_pow, product_two] at h
  norm_num at h

private abbrev I := Fin 2 ⊕ Unit
private def permutation : Equiv.Perm (Fin 2) →* Module.End ℚ (I → ℚ) where
  toFun g := {
    toFun := fun x i => x (Sum.map g.symm id i)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  map_one' := by ext x i; cases i <;> rfl
  map_mul' _ _ := by ext x i; cases i <;> rfl

private def relations : (I → ℚ) →ₗ[ℚ] (ℚ × ℚ) where
  toFun x := (∑ i : Fin 2, x (.inl i), x (.inr ()))
  map_add' x y := by simp [sum_add_distrib]
  map_smul' c x := by simp [mul_add]

private def vec : I → ℚ := Sum.elim (fun i => if i = 0 then 1 else -1) (fun _ => 0)

private theorem invariant (g : Equiv.Perm (Fin 2)) (x : I → ℚ) :
    relations (permutation g x) = relations x :=
  Prod.ext (Equiv.sum_comp g.symm (fun i => x (.inl i))) rfl

private theorem killed : relations vec = 0 := by
  norm_num [relations,vec,Fin.sum_univ_two,Prod.mk_zero_zero]

/-- The transposition moves vec. Two equations cut a three-space down to a line. -/
private theorem exact_orbit :
    permutation (Equiv.swap 0 1) vec (.inl 0) = -1 ∧
    finrank ℚ (orbitSpan permutation vec) = 1 := by
  constructor
  · simp [permutation,vec]
  have ht : Function.Surjective relations := by
    rintro ⟨x,y⟩
    exact ⟨Sum.elim (fun i => if i = 0 then x else 0) (fun _ => y),
      by simp [relations,Fin.sum_univ_two]⟩
  have h := ATG.orbitBound permutation 1 vec relations invariant killed
  rw [LinearMap.range_eq_top.mpr ht,finrank_top,Module.finrank_prod,
    Module.finrank_self,Module.finrank_fintype_fun_eq_card] at h
  have hmem : vec ∈ orbitSpan permutation vec := by
    apply Submodule.subset_span
    exact ⟨1,by change permutation 1 vec = vec; rw [map_one]; rfl⟩
  have hv : vec ≠ 0 := fun e => by simpa [vec] using congrFun e (.inl 0)
  have hn : 0 < finrank ℚ (orbitSpan permutation vec) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨vec,hmem⟩,fun h => hv (congrArg Subtype.val h)⟩
  change 1 + 1 + finrank ℚ (orbitSpan permutation vec) ≤ Fintype.card I at h
  rw [show Fintype.card I = 3 by decide] at h
  omega

private def flag : I → ℤ := Sum.elim (fun _ => 1) (fun _ => 0)

private theorem proper_flag :
    ∃ v : step ℚ flag 1, v.val = vec ∧
      finrank ℚ (LinearMap.range (relations.comp (step ℚ flag 1).subtype)) +
      finrank ℚ (orbitSpan (stepAction permutation (w := flag) (by
        intro g p x hx i hi
        cases i with
        | inl i => exact hx (.inl (g.symm i)) hi
        | inr j => exact hx (.inr j) hi) 1) v) ≤ 2 := by
  have stable (g) : Preserves flag flag (permutation g) := by
    intro p x hx i hi
    cases i with
    | inl i => exact hx (.inl (g.symm i)) hi
    | inr j => exact hx (.inr j) hi
  have hm : vec ∈ step ℚ flag 1 := by
    rintro (i|i) hi
    · simp [flag] at hi
    · rfl
  refine ⟨⟨vec,hm⟩, rfl, ?_⟩
  simpa only [show width flag 1 = 2 by decide] using
    filtered_orbit permutation stable 1 ⟨vec,hm⟩ relations invariant killed

private def cycle : (ℚ × ℚ) →ₗ[ℚ] ℚ where
  toFun d := d.1 + d.2
  map_add' _ _ := by simp; ring
  map_smul' _ _ := by simp [mul_add]

private def res : ℚ →ₗ[ℚ] ℚ := (2:ℚ) • LinearMap.id

/-- The cycle map has a nontrivial kernel. Lifting the class 7 along
multiplication by 2 uses a rational divisor of degree 7/2. -/
private theorem lift_seven :
    cycle (1,-1) = 0 ∧ Function.Bijective res ∧
    (∃ d, res (cycle d) = 7) ∧ Function.Surjective cycle := by
  have h := ATG.tateSlice cycle (LinearMap.id : ℚ →ₗ[ℚ] ℚ) res 5
    (fun x => 5*x) (fun y => 5*y) 1
    (by intro x y h; simpa [res] using h) (by simp) (by simp)
    (by intro x; simp [res]; ring) (fun _ => rfl)
    (by
      intro x e he _
      refine ⟨(e/2,0),?_⟩
      simp [res] at he
      simp [cycle]
      linarith) Function.surjective_id
  exact ⟨by norm_num [cycle], h.1, h.2.1 7, h.2.2⟩

#print axioms V
#print axioms S
#print axioms unit_bound
#print axioms product_two
#print axioms weight
#print axioms obstruction
#print axioms I
#print axioms permutation
#print axioms relations
#print axioms vec
#print axioms invariant
#print axioms killed
#print axioms exact_orbit
#print axioms flag
#print axioms proper_flag
#print axioms cycle
#print axioms res
#print axioms lift_seven
end TargetTests
