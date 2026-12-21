module

public import ArithmeticTensorCore.Transfer
public import ArithmeticTensorCore.HodgeComparison
public import ArithmeticTensorCore.FrobeniusTate

public section

open Matrix NumberField Finset

namespace ATG

variable {K : Type*} [Field K] [NumberField K]
  {I J : Type*} [Fintype I] [Fintype J]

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
  exact ArithmeticTensorCore.rank_budget A S Z B H δ ha hint hr hb he

variable {D : Type*} [Fintype D] [DecidableEq D]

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
  exact ArithmeticTensorCore.crossing_bound a ha S m L R H δ hint hr hH hb he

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
  exact ArithmeticTensorCore.Hodge.filtered_product A S Z w u p k B H δ ha hint hr hb he hf

/-- P21 §6 and Theorem 7.3, a linear consequence under an explicit
equivariance hypothesis. The representation can itself be a tensor power. -/
theorem orbitBound {F X Y G : Type*} [Field F] [AddCommGroup X] [Module F X]
    [Module.Finite F X] [AddCommGroup Y] [Module F Y] [Group G]
    (ρ : G →* Module.End F X) (σ : G →* Module.End F Y)
    (x : X) (T : X →ₗ[F] Y) (h : ∀ g y, T (ρ g y) = σ g (T y)) (hx : T x = 0) :
    Module.finrank F (LinearMap.range T) +
      Module.finrank F (Submodule.span F (Set.range fun g => ρ g x)) ≤ Module.finrank F X := by
  exact ArithmeticTensorCore.Hodge.orbit_bound ρ σ x T h hx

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
  let R : ArithmeticTensorCore.Tate.Slice c s := ⟨r,hi,a,f,g,comm,eig,lift⟩
  have hr := (ArithmeticTensorCore.Tate.identify r hi hg hs).2.2
  exact ⟨hr,R.lift_section hr.2,R.ascend surface⟩

end ATG
