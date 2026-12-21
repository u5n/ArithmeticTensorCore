module

public import ArithmeticTensorCore.Prices
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Rectangles for the rescaled radial measure

On a fixed sector of angular mass ω the radial density is ω dr/r. The
calculus below concerns the integrals in P33 §10, Theorem 10.3. It does
not assert existence of a probe in a local limit system.
-/

open NumberField Real
noncomputable section

namespace ArithmeticTensorCore

/-- A half-open positive frequency interval. Equal endpoints encode the empty window. -/
structure Window where
  lo : ℝ
  hi : ℝ
  positive : 0 < lo
  ordered : lo ≤ hi

namespace Window

theorem hi_pos (W : Window) : 0 < W.hi := W.positive.trans_le W.ordered

/-- A q-band of P33 Definition 10.5, allowing q = 1 as a boundary case. -/
def band (l q : ℝ) (hl : 0 < l) (hq : 1 ≤ q) : Window :=
  ⟨l, q * l, hl, le_mul_of_one_le_left hl.le hq⟩

/-- A rectangular reading with nonnegative excess over a given floor. -/
def profile (W : Window) (a e r : ℝ) : ℝ :=
  if r ∈ Set.Ico W.lo W.hi then a + max e 0 else a

/-- The cost of reading a profile above floor a on W, in natural log units.
The formula is used here on bounded, piecewise constant profiles. -/
def measure (W : Window) (ω a : ℝ) (f : ℝ → ℝ) : ℝ :=
  ω * ∫ r in W.lo..W.hi, (f r - a) * r⁻¹

/-- Rectangular capacity as an integral of the actual profile. -/
def capacity (W : Window) (ω e : ℝ) : ℝ :=
  W.measure ω 0 (W.profile 0 e)

/-- Directed incremental cost of the second reading given the first. -/
def defect (W : Window) (ω e f : ℝ) : ℝ :=
  W.measure ω 0 (fun r => max (W.profile 0 f r - W.profile 0 e r) 0)

/-- The endpoints do not affect the integral. -/
theorem measure_constant {W : Window} {ω a e : ℝ} {f : ℝ → ℝ}
    (hf : ∀ r ∈ Set.Ioo W.lo W.hi, f r = a + e) :
    W.measure ω a f = ω * (e * log (W.hi / W.lo)) := by
  unfold measure
  rw [← integral_inv_of_pos W.positive W.hi_pos, ← intervalIntegral.integral_const_mul e]
  congr 1
  apply intervalIntegral.integral_congr_Ioo_of_le W.ordered
  intro r hr
  simp only [hf r hr, add_sub_cancel_left]

theorem measure_profile (W : Window) (ω a e : ℝ) :
    W.measure ω a (W.profile a e) = ω * (max e 0 * log (W.hi / W.lo)) := by
  apply measure_constant
  intro r hr
  exact ite_eq_left (show r ∈ Set.Ico W.lo W.hi from ⟨hr.1.le, hr.2⟩)

theorem capacity_eq (W : Window) (ω : ℝ) {e : ℝ} (he : 0 ≤ e) :
    W.capacity ω e = ω * (e * log (W.hi / W.lo)) := by
  rw [capacity, measure_profile, max_eq_left he]

theorem band_capacity {l q e : ℝ} (hl : 0 < l) (hq : 1 ≤ q) (he : 0 ≤ e) (ω : ℝ) :
    (band l q hl hq).capacity ω e = ω * (e * log q) := by
  rw [capacity_eq _ _ he]
  simp [band, hl.ne']

theorem capacity_nonneg (W : Window) {ω : ℝ} (hω : 0 ≤ ω) (e : ℝ) :
    0 ≤ W.capacity ω e := by
  rw [capacity, measure_profile]
  exact mul_nonneg hω (mul_nonneg (le_max_right _ _)
    (log_nonneg ((one_le_div W.positive).mpr W.ordered)))

theorem split (W : Window) (ω e : ℝ) {c : ℝ} (hc : c ∈ Set.Icc W.lo W.hi) :
    W.capacity ω e =
      (Window.mk W.lo c W.positive hc.1).capacity ω e +
      (Window.mk c W.hi (W.positive.trans_le hc.1) hc.2).capacity ω e := by
  have hc' := W.positive.trans_le hc.1
  simp only [capacity, measure_profile, log_div W.hi_pos.ne' W.positive.ne',
    log_div hc'.ne' W.positive.ne', log_div W.hi_pos.ne' hc'.ne']
  ring

theorem defect_eq (W : Window) (ω : ℝ) {e f : ℝ} (he : 0 ≤ e) (hf : 0 ≤ f) :
    W.defect ω e f = ω * (max (f - e) 0 * log (W.hi / W.lo)) := by
  apply measure_constant
  intro r hr
  have h : r ∈ Set.Ico W.lo W.hi := ⟨hr.1.le, hr.2⟩
  simp [profile, h, max_eq_left he, max_eq_left hf]

/-- On a common interval, the cost of adjoining the second reading is exactly
the increase in capacity of the pointwise maximum. -/
theorem join_cost (W : Window) (ω : ℝ) {e f : ℝ} (he : 0 ≤ e) (hf : 0 ≤ f) :
    W.capacity ω e + W.defect ω e f = W.capacity ω (max e f) := by
  rw [W.capacity_eq ω he, W.defect_eq ω he hf,
    W.capacity_eq ω (he.trans (le_max_left e f))]
  rcases le_total e f with h | h
  · rw [max_eq_right h, max_eq_left (sub_nonneg.mpr h)]
    ring
  · rw [max_eq_left h, max_eq_right (sub_nonpos.mpr h)]
    ring

end Window

namespace Approximation

variable {K : Type*} [Field K] [NumberField K] {I J : Type*} [Fintype J]
  {A : Matrix I J K} (D : Approximation A)

/-- Encode relative precision by a frequency ratio. This is a choice of units,
independent of the existence of limit probes. -/
def precisionWindow (v : FinitePlace K) (hv : v ∈ D.places) : Window :=
  Window.band 1 (D.radius v)⁻¹ one_pos
    ((one_le_inv₀ (D.precision v hv).1).mpr (D.precision v hv).2)

theorem price_eq_capacity (v : FinitePlace K) (hv : v ∈ D.places) (r : ℕ) :
    D.price v r = (D.precisionWindow v hv).capacity 1 (A.rank - r : ℕ) := by
  rw [precisionWindow, Window.band_capacity _ _ (Nat.cast_nonneg _), one_mul, price]

/-- Total area of the rank-shortfall rectangles for the selected places. -/
theorem capacity_bound [Fintype I] :
    ∑ v ∈ D.places.attach,
      (D.precisionWindow v.val v.property).capacity 1
        (A.rank - (D.localModel v.val).rank : ℕ) ≤ D.height A.rank := by
  simp_rw [← D.price_eq_capacity]
  rw [Finset.sum_attach D.places (fun v => D.price v (D.localModel v).rank)]
  exact D.sum_price_le_height

end Approximation

end ArithmeticTensorCore
