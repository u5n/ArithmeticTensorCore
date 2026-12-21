module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A two-sign trace estimate and the zero-order argument

A finite model for P37 §§11.4–11.5. The local intersection inequalities,
the character decomposition and the analytic transform are separate inputs.
The good-prime character is the sum over all monomials of the symmetric power.
-/

open Finset Filter Topology
noncomputable section

namespace ArithmeticTensorCore.Frobenius

/-- Real trace with unit-circle roots of arguments θ and -θ. -/
def character (m : ℕ) (θ : ℝ) : ℝ :=
  ∑ i ∈ range (m+1), Real.cos (((m : ℝ) - 2 * i) * θ)

/-- At lag d the prime power (p,j) contributes its von Mangoldt weight
times the overlap of two width-h intervals. -/
def triangle (h d : ℝ) (q : ℕ × ℕ) : ℝ :=
  let l := Real.log q.1
  let x := (q.2 : ℝ) * l
  l * Real.exp (-x/2) * max (h - |d-x|) 0

/-- A finite truncation of (11.12) with e invariant lines removed.
For the good-prime sum, take S to contain the active good prime powers. -/
def traceSum (m e : ℕ) (θ : ℕ → ℝ) (S : Finset (ℕ × ℕ)) (h d : ℝ) : ℝ :=
  ∑ q ∈ S, triangle h d q * (character m (q.2 * θ q.1) - e)

/-- Each channel is a real matrix-coefficient correlation. The two signs
share a cost, but have their own arithmetic degrees. -/
structure Estimate (A : Type*) [Fintype A] (m e : ℕ) (θ : ℕ → ℝ)
    (S : Finset (ℕ × ℕ)) (h d : ℝ) where
  corr : A → ℕ × ℕ → ℝ
  cost : A → ℝ
  loss : A → ℝ
  degree : A → Bool → ℝ
  trace : ∀ q ∈ S, ∑ a, corr a q = character m (q.2 * θ q.1) - e
  height : ∀ a b, -loss a ≤ degree a b
  localPlus : ∀ a, degree a true ≤ cost a - ∑ q ∈ S, triangle h d q * corr a q
  localMinus : ∀ a, degree a false ≤ cost a + ∑ q ∈ S, triangle h d q * corr a q

variable {A : Type*} [Fintype A] {m e : ℕ} {θ : ℕ → ℝ} {S : Finset (ℕ × ℕ)} {h d : ℝ}

/-- Global lower bounds and the two local upper bounds cancel the degree.
The result is uniform in the lag when the total cost and loss are uniform. -/
theorem cancellation (E : Estimate A m e θ S h d) :
    |traceSum m e θ S h d| ≤ ∑ a, (E.cost a + E.loss a) := by
  have eq : traceSum m e θ S h d = ∑ a, ∑ q ∈ S, triangle h d q * E.corr a q := by
    rw [traceSum, sum_comm (s := univ)]
    apply sum_congr rfl
    intro q hq
    rw [← mul_sum, E.trace q hq]
  rw [eq]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro a _
  have hp := (E.height a true).trans (E.localPlus a)
  have hn := (E.height a false).trans (E.localMinus a)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- A regular logarithmic derivative cannot hide a zero. The equation is
cross-multiplied so it is meaningful at a hypothetical zero. -/
theorem regular_nonzero {U : Set ℂ} (ho : IsOpen U) (hc : IsPreconnected U)
    {f g : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U)
    (eq : ∀ z ∈ U, deriv f z = f z * g z) {a : ℂ} (ha : a ∈ U) (hne : f a ≠ 0)
    {z : ℂ} (hz : z ∈ U) : f z ≠ 0 := by
  intro h
  have hfin := hf.analyticOrderAt_ne_top_of_isPreconnected hc ha hz
    (by rw [analyticOrderAt_eq_zero.mpr (.inr hne)]; exact WithTop.zero_ne_top)
  have he : deriv f =ᶠ[𝓝 z] f * g :=
    Filter.mem_of_superset (ho.mem_nhds hz) (fun y hy => eq y hy)
  have hle : analyticOrderAt f z ≤ analyticOrderAt (deriv f) z := by
    rw [analyticOrderAt_congr he, analyticOrderAt_mul (hf z hz) (hg z hz)]
    exact le_self_add
  have heq : analyticOrderAt (deriv f) z + 1 = analyticOrderAt f z := by
    simpa [h] using (hf z hz).analyticOrderAt_deriv_add_one
  have hbad : analyticOrderAt f z + 1 ≤ analyticOrderAt f z :=
    (add_le_add_left hle 1).trans_eq heq
  cases hh : analyticOrderAt f z with
  | top => exact hfin hh
  | coe n =>
    rw [hh] at hbad
    exact (Nat.not_succ_le_self n) (by exact_mod_cast hbad)

/-- Conditional final implication. The transform hypothesis must provide
an analytic factor on the full open right half-plane from a uniform bound.
Reflection concerns the normalized completed quotient. -/
theorem critical_line (m e : ℕ) (θ : ℕ → ℝ) (h : ℝ)
    (primes : ℝ → Finset (ℕ × ℕ)) (E : ∀ d, Estimate A m e θ (primes d) h d)
    (C : ℝ) (cost : ∀ d, 0 ≤ d → ∑ a, ((E d).cost a + (E d).loss a) ≤ C)
    (f : ℂ → ℂ) (hf : AnalyticOnNhd ℂ f {z | 1/2 < z.re})
    (transform : (∀ d, 0 ≤ d → |traceSum m e θ (primes d) h d| ≤ C) →
      ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g {z | 1/2 < z.re} ∧
        ∀ z : ℂ, 1/2 < z.re → deriv f z = f z * g z)
    (hne : f 2 ≠ 0) (reflection : ∀ z, f z = 0 → f (1-z) = 0)
    (z : ℂ) (hz : f z = 0) : z.re = 1/2 := by
  obtain ⟨g,hg,he⟩ := transform (fun d hd => (cancellation (E d)).trans (cost d hd))
  have ho : IsOpen {z : ℂ | 1/2 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have H (x : ℂ) (hx : 1/2 < x.re) : f x ≠ 0 :=
    regular_nonzero ho (convex_halfSpace_re_gt _).isPreconnected hf hg he (a := 2) (by norm_num) hne hx
  rcases lt_trichotomy z.re (1/2) with ht|ht|ht
  · exact False.elim (H (1-z) (by rw [Complex.sub_re,Complex.one_re]; linarith) (reflection z hz))
  · exact ht
  · exact False.elim (H z ht hz)

end ArithmeticTensorCore.Frobenius
