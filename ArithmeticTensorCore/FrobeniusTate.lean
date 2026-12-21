module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Restriction, lifting and rational descent

P38 §14, Corollary 14.1. The input spaces are the relevant Frobenius blocks
after extension of constants. Frobenius on the crystalline realization can
be semilinear. Only its compatibility with restriction is used here.
-/

open Module LinearMap Finset
noncomputable section
namespace ArithmeticTensorCore.Tate

variable {K V W D E : Type*} [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup D] [Module K D] [AddCommGroup E] [Module K E]

/-- Once a section has been chosen with small enough multiplicity, even
an injective restriction identifies the entire two Frobenius blocks. -/
theorem identify [Module.Finite K V] [Module.Finite K W]
    (r : V →ₗ[K] W) (hi : Function.Injective r)
    {m : ℕ} (hg : m ≤ finrank K V) (hs : finrank K W ≤ m) :
    finrank K V = m ∧ finrank K W = m ∧ Function.Bijective r := by
  have hb : finrank K V ≤ finrank K W := by
    rw [← LinearMap.finrank_range_of_inj hi]
    exact Submodule.finrank_le _
  refine ⟨le_antisymm (hb.trans hs) hg, le_antisymm hs (hg.trans hb), hi, ?_⟩
  exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq
    ((LinearMap.finrank_range_of_inj hi).trans (le_antisymm hb (hs.trans hg))))

/-- Separate the geometric lifting criterion from weak Lefschetz.
The local criterion only applies to preimages with the right Frobenius. -/
structure Slice (c : D →ₗ[K] V) (s : E →ₗ[K] W) where
  res : V →ₗ[K] W
  injective : Function.Injective res
  prime : K
  frob : V → V
  sectionFrob : W → W
  commutes : ∀ x, res (frob x) = sectionFrob (res x)
  cycle_frob : ∀ e, sectionFrob (s e) = prime • s e
  lift : ∀ x e, res x = s e → frob x = prime • x → ∃ d, c d = x

namespace Slice
variable {c : D →ₗ[K] V} {s : E →ₗ[K] W}

/-- Detect the eigenvalue upstairs without an inverse to restriction. -/
theorem eigen (R : Slice c s) {x : V} {e : E} (h : R.res x = s e) :
    R.frob x = R.prime • x := by
  apply R.injective
  rw [R.commutes, map_smul, h, R.cycle_frob]

/-- Every divisor of the section has a lift when restriction is onto. -/
theorem lift_section (R : Slice c s) (onto : Function.Surjective R.res) (e : E) :
    ∃ d, R.res (c d) = s e := by
  obtain ⟨x,hx⟩ := onto (s e)
  obtain ⟨d,hd⟩ := R.lift x e hx (R.eigen hx)
  exact ⟨d, by rw [hd, hx]⟩

/-- Given the criterion for each preimage, rational surjectivity itself
uses only injectivity. Identification of the full blocks is stronger. -/
theorem ascend (R : Slice c s) (h : Function.Surjective s) : Function.Surjective c := by
  intro x
  obtain ⟨e,he⟩ := h (R.res x)
  exact R.lift x e he.symm (R.eigen he.symm)

/-- A pencil supplies a member at the original multiplicity. The hypotheses
record nondecrease under extension and the consequence of the lcm estimate.
The witness includes lifting of *every* divisor of that member. -/
theorem threefold {J : Type*} (K : Type*) [Field K]
    (V W : J → Type*) [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)]
    [∀ j, AddCommGroup (W j)] [∀ j, Module K (W j)]
    [∀ j, Module.Finite K (V j)] [∀ j, Module.Finite K (W j)]
    (D E : J → Type*) [∀ j, AddCommGroup (D j)] [∀ j, Module K (D j)]
    [∀ j, AddCommGroup (E j)] [∀ j, Module K (E j)]
    (c : ∀ j, D j →ₗ[K] V j) (s : ∀ j, E j →ₗ[K] W j)
    (m : ℕ) (R : ∀ j, Slice (c j) (s j))
    (growth : ∀ j, m ≤ finrank K (V j))
    (lcm : ¬ ∀ j, m < finrank K (W j))
    (surface : ∀ j, Function.Surjective (s j)) :
    ∃ j, finrank K (V j) = m ∧ finrank K (W j) = m ∧ Function.Bijective (R j).res ∧
      (∀ e, ∃ d, (R j).res (c j d) = s j e) ∧ Function.Surjective (c j) := by
  by_contra hn
  apply lcm
  intro j
  by_contra! hm
  obtain ⟨hv,hw,hr⟩ := identify (R j).res (R j).injective (growth j) hm
  exact hn ⟨j,hv,hw,hr,(R j).lift_section hr.2,(R j).ascend (surface j)⟩

end Slice

/-- Dimension 2 is the base. At each successor dimension the divisor and
cohomology spaces may change type. -/
theorem tower (K : Type*) [Field K] (D V : ℕ → Type*)
    [∀ i, AddCommGroup (D i)] [∀ i, Module K (D i)]
    [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    (c : ∀ i, D i →ₗ[K] V i) (surface : Function.Surjective (c 2))
    (slices : ∀ i, 2 ≤ i → Slice (c (i+1)) (c i)) :
    ∀ i, 2 ≤ i → Function.Surjective (c i) := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => exact surface
  | succ n hn ih => exact (slices n hn).ascend ih

/-- Transfer surjectivity between realizations over possibly different
fields. A common numerical divisor rank and equal block dimensions suffice. -/
theorem transfer [Module.Finite K V] {L X B : Type*} [Field L]
    [AddCommGroup X] [Module L X] [Module.Finite L X] [AddCommGroup B] [Module L B]
    (c : D →ₗ[K] V) (b : B →ₗ[L] X)
    (onto : Function.Surjective c)
    (multiplicity : finrank K V = finrank L X)
    (rank : finrank K (LinearMap.range c) ≤ finrank L (LinearMap.range b)) :
    Function.Surjective b := by
  rw [LinearMap.range_eq_top.mpr onto, finrank_top, multiplicity] at rank
  exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq
    (le_antisymm (Submodule.finrank_le _) rank))

section Descent

variable {G : Type*} [Group G]

/-- Invariant classes in the target, viewed as an actual subspace. -/
def fixedSpace (ρ : G →* Module.End K V) : Submodule K V where
  carrier := {x | ∀ g, ρ g x = x}
  zero_mem' := fun _ => map_zero _
  add_mem' := by
    intro x y hx hy g
    rw [map_add, hx g, hy g]
  smul_mem' := by
    intro a x hx g
    rw [map_smul, hx g]

/-- A finite extension may depend on the invariant class. The list of
conjugates may contain repetitions from inseparability. -/
theorem descend (ρ : G →* Module.End K V) (c : D →ₗ[K] V)
    (b : E →ₗ[K] V) (x : V) (hx : x ∈ fixedSpace ρ)
    (e : E) (he : b e = x)
    {A : Type*} [Fintype A] (g : A → G) (μ : A → ℕ)
    (hd : (∑ a, (μ a : K)) ≠ 0)
    (push : E →ₗ[K] D)
    (trace : ∀ y, c (push y) = ∑ a, (μ a : K) • ρ (g a) (b y)) :
    c ((∑ a, (μ a : K))⁻¹ • push e) = x := by
  rw [map_smul, trace]
  have h (a) : ρ (g a) (b e) = x := by rw [he]; exact hx (g a)
  simp_rw [h]
  rw [← Finset.sum_smul, inv_smul_smul₀ hd]

/-- A fixed extension suffices if its geometric cycle image contains all
invariants. The trace formula only has to hold after applying the cycle map. -/
theorem image_eq_fixed (ρ : G →* Module.End K V) (c : D →ₗ[K] V)
    (b : E →ₗ[K] V)
    (stable : ∀ d g, ρ g (c d) = c d)
    (geometric : fixedSpace ρ ≤ LinearMap.range b)
    {A : Type*} [Fintype A] (g : A → G) (μ : A → ℕ)
    (hd : (∑ a, (μ a : K)) ≠ 0)
    (push : E →ₗ[K] D)
    (trace : ∀ y, c (push y) = ∑ a, (μ a : K) • ρ (g a) (b y)) :
    LinearMap.range c = fixedSpace ρ := by
  apply le_antisymm
  · rintro _ ⟨d,rfl⟩
    exact stable d
  · intro x hx
    obtain ⟨e,he⟩ := geometric hx
    exact ⟨_,descend ρ c b x hx e he g μ hd push trace⟩

end Descent
end ArithmeticTensorCore.Tate
