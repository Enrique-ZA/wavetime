import WavetimeLightspeed.Part08

namespace Wavetime
open Filter Topology
open scoped BigOperators

/-! ## 1. Riding and paddling -/
/-- Only the phase-lock value separates `κ` from `2 - κ`: the two limits differ
exactly when `κ ≠ 1` and the signal is on. -/
theorem capturePhase_limit_ne {κ ω w₀ : ℝ} (hκ : κ ≠ 1) (h : ω * w₀ ≠ 0) :
    ω * w₀ / (2 - κ) ≠ ω * w₀ / κ := by
  intro heq
  have h1 : ω * w₀ * (2 - κ)⁻¹ = ω * w₀ * κ⁻¹ := by
    rw [div_eq_mul_inv, div_eq_mul_inv] at heq
    exact heq
  have h2 : (2 - κ)⁻¹ = κ⁻¹ := mul_left_cancel₀ h h1
  have h2κ : κ ≠ 0 := by
    rintro rfl
    norm_num at h2
  have h2' : 2 - κ ≠ 0 := by
    rintro h0
    rw [h0, inv_zero] at h2
    exact (inv_ne_zero h2κ) h2.symm
  field_simp at h2
  exact hκ (by linarith)

/-! ### Even entire odd laws capture: the polynomial class is an input -/
/-- The entire odd law `w exp(-w²)`. -/
noncomputable def expCaptureLaw (w : ℝ) : ℝ := w * Real.exp (-(w ^ 2))
theorem expCaptureLaw_odd (w : ℝ) : expCaptureLaw (-w) = -expCaptureLaw w := by
  simp only [expCaptureLaw, neg_sq]
  ring
/-- `w exp(-w²)` captures from every initial speed: an entire non-polynomial
odd law in the general capture class. -/
theorem expCaptureLaw_capture (w₀ : ℝ) :
    Tendsto (fun n => expCaptureLaw^[n] w₀) atTop (𝓝 0) := by
  apply tendsto_iterate_of_sq_bound (c := 1) one_pos
  intro w
  simp only [expCaptureLaw, mul_pow]
  have hexp : (1 + w ^ 2 : ℝ) ≤ Real.exp (2 * w ^ 2) := by
    have h := Real.add_one_le_exp (2 * w ^ 2)
    nlinarith [sq_nonneg w]
  have hsq : Real.exp (-(w ^ 2)) ^ 2 = Real.exp (-(2 * w ^ 2)) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [hsq]
  simp only [one_mul]
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 1 + w ^ 2)]
  calc w ^ 2 * Real.exp (-(2 * w ^ 2)) * (1 + w ^ 2)
      ≤ w ^ 2 * Real.exp (-(2 * w ^ 2)) * Real.exp (2 * w ^ 2) := by
        apply mul_le_mul_of_nonneg_left hexp
        positivity
    _ = w ^ 2 * (Real.exp (-(2 * w ^ 2)) * Real.exp (2 * w ^ 2)) := by ring
    _ = w ^ 2 * Real.exp 0 := by rw [← Real.exp_add]; congr 1; ring
    _ = w ^ 2 := by rw [Real.exp_zero, mul_one]
/-- `w exp(-w²)` is not an odd cubic: even entire odd laws escape the
polynomial class. -/
theorem expCaptureLaw_not_polynomial :
    ¬ ∃ a b : ℝ, ∀ w, expCaptureLaw w = a * w + b * w ^ 3 := by
  rintro ⟨a, b, h⟩
  have h1' : Real.exp (-1) = a + b := by
    have := h 1
    simp only [expCaptureLaw] at this
    norm_num at this ⊢
    linarith
  have h2' : Real.exp (-4) = a + 4 * b := by
    have := h 2
    simp only [expCaptureLaw] at this
    norm_num at this
    linarith
  have hb : b < 0 := by
    have hbval : b = (Real.exp (-4) - Real.exp (-1)) / 3 := by linarith
    have hlt : Real.exp (-4) < Real.exp (-1) := Real.exp_lt_exp.mpr (by norm_num)
    rw [hbval]
    linarith
  set c : ℝ := (-a) / b with hc
  have hc1 : (1 : ℝ) ≤ max 1 (c + 1) := le_max_left _ _
  have hc2 : c < max 1 (c + 1) := by
    have : c < c + 1 := by linarith
    linarith [le_max_right 1 (c + 1)]
  have hwpos : (0 : ℝ) < max 1 (c + 1) := lt_of_lt_of_le zero_lt_one hc1
  have hw2 : c < (max 1 (c + 1)) ^ 2 := by nlinarith
  have hkey : a + b * (max 1 (c + 1)) ^ 2 < 0 := by
    have hbw : b * (max 1 (c + 1)) ^ 2 < b * c := mul_lt_mul_of_neg_left hw2 hb
    have hbne : b ≠ 0 := ne_of_lt hb
    have hbval : b * c = -a := by
      rw [hc]
      field_simp
    linarith
  have hcontra := h (max 1 (c + 1))
  simp only [expCaptureLaw] at hcontra
  have hfac : a * max 1 (c + 1) + b * (max 1 (c + 1)) ^ 3
      = max 1 (c + 1) * (a + b * (max 1 (c + 1)) ^ 2) := by ring
  rw [hfac] at hcontra
  have hwne : max 1 (c + 1) ≠ 0 := ne_of_gt hwpos
  have hE : Real.exp (-(max 1 (c + 1)) ^ 2) = a + b * (max 1 (c + 1)) ^ 2 :=
    mul_left_cancel₀ hwne hcontra
  have hpos : 0 < Real.exp (-(max 1 (c + 1)) ^ 2) := Real.exp_pos _
  linarith
/-- `w exp(-w²)` is not linear either. -/
theorem expCaptureLaw_not_linear : ¬ ∃ c : ℝ, ∀ w, expCaptureLaw w = c * w := by
  rintro ⟨c, hc⟩
  have h1 := hc 1
  have h2 := hc 2
  simp only [expCaptureLaw] at h1 h2
  norm_num at h1 h2
  have heq : Real.exp (-1) = Real.exp (-4) := by linarith
  have hlt : Real.exp (-4) < Real.exp (-1) := Real.exp_lt_exp.mpr (by norm_num)
  linarith


/-! ### The polynomial class: the truncation is not needed -/
/-- An odd polynomial law of degree at most `2n+1`, given by its odd
coefficients. This is the general polynomial class, with no truncation. -/
noncomputable def oddPolyLaw (n : ℕ) (a : ℕ → ℝ) (w : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), a i * w ^ (2 * i + 1)
theorem oddPolyLaw_odd (n : ℕ) (a : ℕ → ℝ) (w : ℝ) :
    oddPolyLaw n a (-w) = -oddPolyLaw n a w := by
  simp only [oddPolyLaw]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hodd : Odd (2 * i + 1) := ⟨i, by ring⟩
  rw [hodd.neg_pow w]
  ring
end Wavetime
