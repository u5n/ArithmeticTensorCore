module

public import ArithmeticTensorCore.Size
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

/-!
# Split filtrations and comparison at a cut

Coordinates refer to a chosen adapted basis. An integer label is the last
step containing its basis vector. A filtered map may raise weights and need
not preserve the splitting. No rational splitting of a Hodge structure is
assumed to exist.
-/

open Finset Module Matrix NumberField Real
noncomputable section

namespace ArithmeticTensorCore.Hodge

variable {K I J L : Type*} [Field K]

/-- The decreasing filtration in an adapted frame. -/
def step (K : Type*) [Field K] (w : I → ℤ) (p : ℤ) : Submodule K (I → K) where
  carrier := {x | ∀ i, w i < p → x i = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro x y hx hy i hi
    exact (congrArg₂ (· + ·) (hx i hi) (hy i hi)).trans (add_zero _)
  smul_mem' := by
    intro a x hx i hi
    exact (congrArg (a • ·) (hx i hi)).trans (smul_zero _)

theorem decreasing (K : Type*) [Field K] (w : I → ℤ) : Antitone (step K w) :=
  fun _ _ h _ hx i hi => hx i (hi.trans_le h)

/-- The associated graded object in these coordinates. -/
abbrev Gr (K : Type*) (w : I → ℤ) (p : ℤ) := {i // w i = p} → K

/-- Restriction to the surviving coordinates. -/
def coords (K : Type*) [Field K] (w : I → ℤ) (p : ℤ) :
    step K w p ≃ₗ[K] ({i // p ≤ w i} → K) where
  toFun x i := x.val i.val
  invFun x := ⟨fun i => if h : p ≤ w i then x ⟨i,h⟩ else 0,
    fun i hi => dite_eq_right (not_le.mpr hi)⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    by_cases h : p ≤ w i
    · exact dite_eq_left h
    · exact (dite_eq_right h).trans (x.property i (lt_of_not_ge h)).symm
  right_inv x := by
    funext i
    exact dite_eq_left i.property
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def symbol (K : Type*) [Field K] (w : I → ℤ) (p : ℤ) :
    step K w p →ₗ[K] Gr K w p where
  toFun x i := x.val i.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A linear section of the symbol map in the chosen frame. -/
def lift (K : Type*) [Field K] (w : I → ℤ) (p : ℤ) :
    Gr K w p →ₗ[K] step K w p where
  toFun z := ⟨fun i => if h : w i = p then z ⟨i,h⟩ else 0,
    fun i hi => dite_eq_right hi.ne⟩
  map_add' x y := by
    apply Subtype.ext
    funext i
    by_cases h : w i = p <;> simp [h]
  map_smul' c x := by
    apply Subtype.ext
    funext i
    by_cases h : w i = p <;> simp [h]

theorem symbol_lift (w : I → ℤ) (p : ℤ) (z : Gr K w p) :
    symbol K w p (lift K w p z) = z := by
  funext i
  exact dite_eq_left i.property

theorem symbol_zero_iff (w : I → ℤ) (p : ℤ) (x : step K w p) :
    symbol K w p x = 0 ↔ x.val ∈ step K w (p+1) := by
  constructor
  · intro h i hi
    by_cases e : w i = p
    · exact congrFun h ⟨i, e⟩
    · exact x.property i (by omega)
  · intro h
    funext i
    exact h i.val (by have := i.property; omega)

/-- Exactly the usual filtered condition, imposed on every step. -/
def Preserves (w : I → ℤ) (u : J → ℤ) (f : (I → K) →ₗ[K] (J → K)) : Prop :=
  ∀ p x, x ∈ step K w p → f x ∈ step K u p

variable {w : I → ℤ} {u : J → ℤ} {t : L → ℤ}
  {f : (I → K) →ₗ[K] (J → K)} {g : (J → K) →ₗ[K] (L → K)}

def onStep (h : Preserves w u f) (p : ℤ) : step K w p →ₗ[K] step K u p :=
  f.restrict (h p)

def grMap (h : Preserves w u f) (p : ℤ) : Gr K w p →ₗ[K] Gr K u p :=
  (symbol K u p).comp ((onStep h p).comp (lift K w p))

/-- Naturality for every lift, including ones with higher weight terms. -/
theorem gr_natural (h : Preserves w u f) (p : ℤ) (x : step K w p) :
    grMap h p (symbol K w p x) = symbol K u p (onStep h p x) := by
  let y := lift K w p (symbol K w p x)
  have hy : (y - x).val ∈ step K w (p+1) := by
    apply (symbol_zero_iff w p _).mp
    rw [map_sub, show symbol K w p y = _ from symbol_lift .., sub_self]
  have hz := (symbol_zero_iff u p (onStep h p (y - x))).mpr (h _ _ hy)
  rw [map_sub, map_sub] at hz
  exact sub_eq_zero.mp hz

theorem gr_id (K : Type*) [Field K] (w : I → ℤ) (p : ℤ) :
    grMap (show Preserves w w (LinearMap.id (R := K)) from fun _ _ hx => hx) p =
      LinearMap.id := by
  apply LinearMap.ext
  intro z
  exact symbol_lift w p z

theorem gr_comp (hf : Preserves w u f) (hg : Preserves u t g) (p : ℤ) :
    grMap (show Preserves w t (g.comp f) from fun q x hx => hg q _ (hf q x hx)) p =
      (grMap hg p).comp (grMap hf p) := by
  apply LinearMap.ext
  intro z
  exact (gr_natural hg p (onStep hf p (lift K w p z))).symm

/-- Number of surviving coordinates, counting multiplicity. -/
def width [Fintype I] (w : I → ℤ) (p : ℤ) : ℕ := Fintype.card {i // p ≤ w i}

theorem dim_step (K : Type*) [Field K] [Fintype I] (w : I → ℤ) (p : ℤ) :
    finrank K (step K w p) = width w p := by
  rw [(coords K w p).finrank_eq, finrank_fintype_fun_eq_card, width]

theorem jump [Fintype I] (w : I → ℤ) (p : ℤ) :
    width w p = width w (p+1) + Fintype.card {i // w i = p} := by
  let e : {i // p ≤ w i} ≃ {i // p+1 ≤ w i} ⊕ {i // w i = p} := {
    toFun := fun i => if h : w i = p then .inr ⟨i,h⟩ else
      .inl ⟨i, by have := i.property; omega⟩
    invFun := Sum.elim (fun i => ⟨i, by have := i.property; omega⟩)
      (fun i => ⟨i, i.property.ge⟩)
    left_inv := fun i => by dsimp only; split <;> rfl
    right_inv := by
      rintro (i|i)
      · have h : w i ≠ p := by have := i.property; omega
        simp [h]
      · simp [i.property]
  }
  exact (Fintype.card_congr e).trans (Fintype.card_sum ..)

/-- Direct sums concatenate adapted frames. -/
theorem directSum (w : I → ℤ) (u : J → ℤ) (p : ℤ) (x : I → K) (y : J → K) :
    Sum.elim x y ∈ step K (Sum.elim w u) p ↔ x ∈ step K w p ∧ y ∈ step K u p := by
  constructor
  · intro h
    exact ⟨fun i => h (.inl i), fun j => h (.inr j)⟩
  · rintro ⟨hx,hy⟩ (i|j)
    · exact hx i
    · exact hy j

/-- The contragredient step is precisely the annihilator of the opposite
step. The unit vector test proves the reverse inclusion. -/
theorem dual_iff [Fintype I] (w : I → ℤ) (p : ℤ) (y : I → K) :
    y ∈ step K (fun i => -w i) p ↔
      ∀ x ∈ step K w (1-p), ∑ i, y i * x i = 0 := by
  classical
  constructor
  · intro hy x hx
    apply sum_eq_zero
    intro i _
    by_cases h : -w i < p
    · rw [hy i h, zero_mul]
    · rw [hx i (by omega), mul_zero]
  · intro h i hi
    change -w i < p at hi
    have hv : (fun j => if i = j then (1 : K) else 0) ∈ step K w (1-p) := by
      intro j hj
      exact ite_eq_right (by rintro rfl; omega)
    simpa using h _ hv

def tensorWeight (w : I → ℤ) (u : J → ℤ) (ij : I × J) : ℤ := w ij.1 + u ij.2

/-- Simple tensors in the product basis. -/
def outer (x : I → K) (y : J → K) (ij : I × J) : K := x ij.1 * y ij.2

/-- Equality with the convolution filtration, in both directions. -/
theorem tensor_span [Fintype I] [Fintype J] (K : Type*) [Field K]
    (w : I → ℤ) (u : J → ℤ) (p : ℤ) :
    step K (tensorWeight w u) p =
    Submodule.span K {a | ∃ q : ℤ, ∃ x ∈ step K w q, ∃ y ∈ step K u (p-q), outer x y = a} := by
  classical
  apply le_antisymm
  · intro z hz
    let e (i : I) (a : I) : K := if i = a then 1 else 0
    let d (j : J) (b : J) : K := if j = b then 1 else 0
    have eq : z = ∑ k : I × J, z k • outer (e k.1) (d k.2) := by
      funext k
      rw [Finset.sum_apply, sum_eq_single k]
      · simp [e,d,outer]
      · intro l _ hl
        by_cases h : l.1 = k.1
        · have h' : l.2 ≠ k.2 := fun he => hl (Prod.ext h he)
          simp [outer,d,h']
        · simp [outer,e,h]
      · simp
    rw [eq]
    apply Submodule.sum_mem
    intro k _
    by_cases h : tensorWeight w u k < p
    · rw [hz k h, zero_smul]
      exact Submodule.zero_mem _
    · apply Submodule.smul_mem
      refine Submodule.subset_span ⟨w k.1, e k.1, ?_, d k.2, ?_, rfl⟩
      · intro i hi
        exact ite_eq_right (fun h' => by rw [h'] at hi; omega)
      · intro j hj
        unfold tensorWeight at h
        exact ite_eq_right (fun h' => by rw [h'] at h; omega)
  · apply Submodule.span_le.mpr
    rintro _ ⟨q,x,hx,y,hy,rfl⟩ k h
    unfold tensorWeight at h
    unfold outer
    by_cases hi : w k.1 < q
    · rw [hx k.1 hi, zero_mul]
    · rw [hy k.2 (by omega), mul_zero]

/-- Contract the first factor against its dual. -/
def tracePair (K : Type*) [Field K] (I J : Type*) [Fintype I] :
    ((I × I) × J → K) →ₗ[K] (J → K) where
  toFun a j := ∑ i, a ((i,i),j)
  map_add' x y := by ext; simp [sum_add_distrib]
  map_smul' c x := by ext; simp [mul_sum]

/-- With at least one index the contraction maps each step onto the entire
target step. A single diagonal slot supplies a section in every degree. -/
theorem contraction [Fintype I] [Nonempty I] (K : Type*) [Field K]
    (w : I → ℤ) (u : J → ℤ) (p : ℤ) :
    Submodule.map (tracePair K I J)
      (step K (tensorWeight (tensorWeight w (fun i => -w i)) u) p) = step K u p := by
  classical
  apply le_antisymm
  · rintro _ ⟨a,ha,rfl⟩ j hj
    exact sum_eq_zero fun i _ => ha ((i,i),j) (by simpa [tensorWeight] using hj)
  · intro y hy
    let i : I := Classical.arbitrary I
    refine ⟨fun k => if k.1 = (i,i) then y k.2 else 0, ?_, ?_⟩
    · rintro ⟨k,j⟩ hk
      by_cases e : k = (i,i)
      · subst k
        exact (ite_eq_left rfl).trans (hy j (by simpa [tensorWeight] using hk))
      · exact ite_eq_right e
    · funext j
      simp [tracePair]

section Budget
variable [Fintype I] [Fintype J]

/-- A bound on the dimension of the column space from a row filtration. -/
theorem column_bound (A : Matrix I J K) (w : I → ℤ) (p : ℤ)
    (h : ∀ i j, w i < p → A i j = 0) : A.rank ≤ width w p := by
  rw [rank_eq_finrank_span_cols, ← dim_step K]
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩ i hi
  exact h i j hi

/-- A cut through the staircase of allowed tensor entries. Every term
either uses a surviving row or a surviving column. -/
theorem staircase (A : Matrix I J K) (w : I → ℤ) (u : J → ℤ) (p k : ℤ)
    (h : (fun ij : I × J => A ij.1 ij.2) ∈ step K (tensorWeight w u) p) :
    A.rank ≤ width w k + width u (p-k+1) := by
  let B : Matrix I J K := Matrix.of fun i j => if k ≤ w i then A i j else 0
  have hB : B.rank ≤ width w k := column_bound _ _ _ fun i j hi => ite_eq_right (not_le.mpr hi)
  have hC : (A - B).rank ≤ width u (p-k+1) := by
    rw [← rank_transpose]
    apply column_bound
    intro j i hj
    by_cases hi : k ≤ w i
    · simp [B,hi]
    · have hz : A i j = 0 := h (i,j) (by simp only [tensorWeight]; omega)
      simp [B,hi,hz]
  have e := (rank_add_le B (A-B)).trans (Nat.add_le_add hB hC)
  rw [add_comm B, sub_add_cancel] at e
  exact e

variable [NumberField K]

/-- Compare a filtered approximation without assuming any bound on its rank. -/
theorem filtered_product (A : Matrix I J K) (S : Finset (FinitePlace K))
    (Z : ∀ v : FinitePlace K, Matrix I J (CompletionAt v))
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
        δ v ^ (A.rank - (width (w v) (k v) + width (u v) (p v-k v+1))) := by
  have hn (a : ℝ) (b : ∀ (_ : I) (_ : J), 0 ≤ a) :
      0 ≤ a ^ A.rank := by
    by_cases h0 : A.rank = 0
    · simp [h0]
    obtain ⟨i,j,_⟩ := maximal_minor A
    let r : Fin A.rank := ⟨0,Nat.pos_of_ne_zero h0⟩
    exact pow_nonneg (b (i r) (j r)) _
  have hh (v) (hv : v ∈ S) : 0 ≤ H v ^ A.rank :=
    hn _ (fun i j => ((apply_nonneg v _).trans (hb v hv i j)))
  refine (rank_budget A S Z B H δ ha hint hr hb he).trans (mul_le_mul_of_nonneg_left ?_ ?_)
  · refine prod_le_prod₀ (fun v hv => mul_nonneg (hh v hv) (pow_nonneg (hr v hv).1 _)) ?_
    intro v hv
    have hz := staircase (Z v) (w v) (u v) (p v) (k v) (fun ij => hf v hv ij.1 ij.2)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (hr v hv).1 (hr v hv).2
      (Nat.sub_le_sub_left hz _)) (hh v hv)
  · exact prod_nonneg fun s _ => pow_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (hn _ (fun i j => ((apply_nonneg s _).trans (ha s i j))))) _

/-- Degree-normalized binary inequality for a possibly different tensor
filtration at each finite place. No extra support or local rank data. -/
theorem filtered_height (A : Matrix I J K) (S : Finset (FinitePlace K))
    (Z : ∀ v : FinitePlace K, Matrix I J (CompletionAt v)) (δ : FinitePlace K → ℝ)
    (w : FinitePlace K → I → ℤ) (u : FinitePlace K → J → ℤ)
    (p k : FinitePlace K → ℤ)
    (hr : ∀ v ∈ S, δ v ∈ Set.Ioc (0 : ℝ) 1)
    (he : ∀ v ∈ S, ∀ x y, ‖FinitePlace.embedding v.maximalIdeal (A x y) - Z v x y‖ ≤
      finiteScale A v * δ v)
    (hf : ∀ v ∈ S, ∀ i j, w v i + u v j < p v → Z v i j = 0) :
    (∑ v ∈ S, ((A.rank - (width (w v) (k v) + width (u v) (p v-k v+1)) : ℕ) : ℝ) *
      logb 2 (δ v)⁻¹) / (finrank ℚ K : ℝ) ≤
      logb 2 (A.rank.factorial : ℝ) + A.rank * binarySize A := by
  refine le_trans (div_le_div_of_nonneg_right (sum_le_sum ?_) (Nat.cast_nonneg _))
    (global_defect A S Z δ hr he)
  intro v hv
  have hz := staircase (Z v) (w v) (u v) (p v) (k v) (fun ij => hf v hv ij.1 ij.2)
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le_sub_left hz _))
    (logb_nonneg (by norm_num) ((one_le_inv₀ (hr v hv).1).mpr (hr v hv).2))

end Budget

section Periods

variable {V W G : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W]
  [Module K W] [Group G]

/-- The linear span of a group orbit in a chosen tensor representation. -/
def orbitSpan (ρ : G →* Module.End K V) (x : V) : Submodule K V :=
  Submodule.span K (Set.range fun g => ρ g x)

/-- A covariant family of linear equations on a tensor representation
vanishes on the whole orbit span if it vanishes at one point. -/
theorem orbit_relations (ρ : G →* Module.End K V) (σ : G →* Module.End K W)
    (x : V) (T : V →ₗ[K] W)
    (h : ∀ g y, T (ρ g y) = σ g (T y)) (hx : T x = 0) :
    orbitSpan ρ x ≤ LinearMap.ker T := by
  apply Submodule.span_le.mpr
  rintro _ ⟨g,rfl⟩
  exact LinearMap.mem_ker.mpr ((h g x).trans (by rw [hx, map_zero]))

/-- The number of independent covariant equations limits the period span. -/
theorem orbit_bound [Module.Finite K V] (ρ : G →* Module.End K V)
    (σ : G →* Module.End K W) (x : V) (T : V →ₗ[K] W)
    (h : ∀ g y, T (ρ g y) = σ g (T y)) (hx : T x = 0) :
    finrank K (LinearMap.range T) + finrank K (orbitSpan ρ x) ≤ finrank K V :=
  (Nat.add_le_add_left (Submodule.finrank_mono (orbit_relations ρ σ x T h hx)) _).trans_eq
    (LinearMap.finrank_range_add_finrank_ker T)

/-- A group preserving the filtration acts on each step. -/
def stepAction (ρ : G →* Module.End K (I → K))
    (h : ∀ g, Preserves w w (ρ g)) (p : ℤ) : G →* Module.End K (step K w p) where
  toFun g := onStep (h g) p
  map_one' := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change ρ 1 x.val = x.val
    rw [map_one]
    rfl
  map_mul' g k := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change ρ (g*k) x.val = ρ g (ρ k x.val)
    rw [map_mul]
    rfl

/-- Invariant tests on a filtered tensor constrain the period subspace
inside its own filtration step, even when the action raises some weights. -/
theorem filtered_orbit [Fintype I] (ρ : G →* Module.End K (I → K))
    (h : ∀ g, Preserves w w (ρ g)) (p : ℤ) (x : step K w p)
    (T : (I → K) →ₗ[K] W) (ht : ∀ g y, T (ρ g y) = T y) (hx : T x.val = 0) :
    finrank K (LinearMap.range (T.comp (step K w p).subtype)) +
      finrank K (orbitSpan (stepAction ρ h p) x) ≤ width w p := by
  rw [← dim_step K]
  exact orbit_bound (stepAction ρ h p) 1 x _ (fun g y => ht g y.val) hx

end Periods

end ArithmeticTensorCore.Hodge
