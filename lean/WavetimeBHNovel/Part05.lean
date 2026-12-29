import WavetimeBHNovel.Part04

namespace Wavetime
open Real intervalIntegral MeasureTheory Filter Topology

/-! ## 1. Healing profile and the logarithmic gradient energy -/
open Real Filter Topology

/-! ## 10. The log coefficient is `1`, so `λ = m_P` is derived

`core_energy_log_coeff` (proved in `TestDerive3.lean`) says that at the core cutoff
`a = ξ` the gradient integral is `ln(R/ξ) + ((1-u_c²)/2) ln((1+ξ²/R²)/2)`.
The coefficient of `ln(R/ξ)` is exactly `1`, independent of the floor. With the only
available mass scale `m_P`, the transferred defect energy is therefore
`E(N) = N m_P + m_P N² ln(R/ξ)`: `λ = m_P` is not free. -/
/-- The area law is the mode count: `N² · 4π = (1/(4l_P²)) · (N² · 16πl_P²)`. -/
theorem area_law_from_mode_count (lP N : ℝ) (hlP : lP ≠ 0) :
    N ^ 2 * (4 * Real.pi) = (1 / (4 * lP ^ 2)) * (N ^ 2 * horizonCellArea lP) := by
  unfold horizonCellArea
  field_simp
  ring
/-- The shear viscosity is the one remaining membrane coefficient: given the
derived entropy density, `η/s = 1/(4π)` is exactly `η = 1/(16πG)`. -/
theorem eta_over_s_iff (G η : ℝ) (hG : G ≠ 0) :
    η / horizonEntropyDensity G = 1 / (4 * Real.pi) ↔ η = 1 / (16 * Real.pi * G) := by
  unfold horizonEntropyDensity
  constructor
  · intro h
    unfold horizonEntropyDensity at h
    field_simp at h ⊢
    linarith
  · intro h
    rw [h]
    field_simp
    ring

/-! ## 14. The Kelvin spectrum is not the ringdown tower

The ringdown tower is an arithmetic progression in the mode number,
`f_n = f₀ + nd`; its second difference vanishes. In the scale-invariant
coordinate `s = log(1/k)` the Kelvin shape is `g(s) = (1/4π) s e^{-2s}`.
We show its second difference at consecutive log-spaced modes cannot vanish
twice in a row: no arithmetic tower matches the Kelvin spectrum at log-spaced
modes. -/
noncomputable def ringdownTower (f0 d n : ℝ) : ℝ := f0 + n * d
theorem ringdownTower_secondDiff (f0 d n : ℝ) :
    ringdownTower f0 d (n + 2) - 2 * ringdownTower f0 d (n + 1) + ringdownTower f0 d n = 0 := by
  unfold ringdownTower
  ring
/-- Relative gap of the ringdown tower with `d = f₀/(2N)` is `1/(2N)`. -/
theorem ringdown_relative_spacing (f0 N n : ℝ) (hN : N ≠ 0) (hf0 : f0 ≠ 0) :
    (ringdownTower f0 (f0 / (2 * N)) (n + 1) - ringdownTower f0 (f0 / (2 * N)) n) / f0
      = 1 / (2 * N) := by
  unfold ringdownTower
  field_simp
  ring
noncomputable def kelvinLogShape (s : ℝ) : ℝ := (1 / (4 * Real.pi)) * s * Real.exp (-2 * s)
theorem kelvinLogShape_eq_kelvinF (s : ℝ) :
    kelvinLogShape s = kelvinF (Real.exp (-s)) := by
  unfold kelvinLogShape kelvinF
  have h1 : (1 : ℝ) / Real.exp (-s) = Real.exp s := by
    rw [one_div, ← Real.exp_neg]; ring_nf
  rw [h1, Real.log_exp]
  have h2 : Real.exp (-2 * s) = Real.exp (-s) ^ 2 := by
    rw [pow_two, ← Real.exp_add]; ring_nf
  rw [h2]
  ring
theorem kelvinLogShape_secondDiff (s δ : ℝ) :
    kelvinLogShape (s + 2 * δ) - 2 * kelvinLogShape (s + δ) + kelvinLogShape s
      = (1 / (4 * Real.pi)) * Real.exp (-2 * s) * (Real.exp (-2 * δ) - 1)
        * (s * (Real.exp (-2 * δ) - 1) + 2 * δ * Real.exp (-2 * δ)) := by
  have h2 : Real.exp (-2 * (s + δ)) = Real.exp (-2 * s) * Real.exp (-2 * δ) := by
    rw [show -2 * (s + δ) = -2 * s + -2 * δ by ring, Real.exp_add]
  have h4 : Real.exp (-2 * (s + 2 * δ))
      = Real.exp (-2 * s) * (Real.exp (-2 * δ)) ^ 2 := by
    rw [show -2 * (s + 2 * δ) = -2 * s + -2 * δ + -2 * δ by ring,
      Real.exp_add, Real.exp_add, pow_two]
    ring
  unfold kelvinLogShape
  rw [h2, h4]
  ring
theorem exp_neg_two_ne_one (δ : ℝ) (hδ : δ ≠ 0) : Real.exp (-2 * δ) - 1 ≠ 0 := by
  intro h
  have h0 : Real.exp (-2 * δ) = Real.exp 0 := by rw [Real.exp_zero]; simpa using sub_eq_zero.mp h
  have hz := Real.exp_eq_exp.mp h0
  exact hδ (by linarith)
theorem kelvinLogShape_secondDiff_eq_zero_iff (s δ : ℝ) (hδ : δ ≠ 0) :
    kelvinLogShape (s + 2 * δ) - 2 * kelvinLogShape (s + δ) + kelvinLogShape s = 0
      ↔ s * (Real.exp (-2 * δ) - 1) + 2 * δ * Real.exp (-2 * δ) = 0 := by
  rw [kelvinLogShape_secondDiff]
  constructor
  · intro h
    have hpre : ((1 / (4 * Real.pi)) * Real.exp (-2 * s)) * (Real.exp (-2 * δ) - 1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by positivity) (Real.exp_pos _).ne')
        (exp_neg_two_ne_one δ hδ)
    exact (mul_eq_zero.mp h).resolve_left hpre
  · intro h
    rw [h, mul_zero]
/-- No arithmetic (ringdown) tower can match the Kelvin spectrum at four
consecutive log-spaced modes. -/
theorem kelvin_no_linear_tower (s δ : ℝ) (hδ : δ ≠ 0) :
    ¬ (kelvinLogShape (s + 2 * δ) - 2 * kelvinLogShape (s + δ) + kelvinLogShape s = 0 ∧
        kelvinLogShape (s + 3 * δ) - 2 * kelvinLogShape (s + 2 * δ)
          + kelvinLogShape (s + δ) = 0) := by
  rintro ⟨h1, h2⟩
  rw [kelvinLogShape_secondDiff_eq_zero_iff s δ hδ] at h1
  have h2' : (s + δ) * (Real.exp (-2 * δ) - 1) + 2 * δ * Real.exp (-2 * δ) = 0 := by
    apply (kelvinLogShape_secondDiff_eq_zero_iff (s + δ) δ hδ).mp
    convert h2 using 2 <;> ring
  have hdiff : δ * (Real.exp (-2 * δ) - 1) = 0 := by linarith
  exact mul_ne_zero hδ (exp_neg_two_ne_one δ hδ) hdiff

/-! ## 15. Vinen tangle decay as charge decay

If the tangle line density tracks the winding squared, `L = αN²`, Vinen's
`L' = -κL²` becomes `N' = -(κα/2)N³`, solved by `N(t) = N₀/√(1+κL₀t)`:
positive for all time and tending to zero only asymptotically. -/
noncomputable def tangleCharge (κ L0 α t : ℝ) : ℝ :=
  Real.sqrt (L0 / (1 + κ * L0 * t) / α)
theorem tangleCharge_sq (κ L0 α t : ℝ) (hκ : 0 < κ) (hL0 : 0 < L0) (hα : 0 < α)
    (ht : 0 ≤ t) :
    tangleCharge κ L0 α t ^ 2 = L0 / (1 + κ * L0 * t) / α := by
  unfold tangleCharge
  have hden : 0 < 1 + κ * L0 * t := by nlinarith [mul_nonneg (mul_nonneg hκ.le hL0.le) ht]
  rw [Real.sq_sqrt]
  apply div_nonneg
  · exact div_nonneg hL0.le hden.le
  · exact hα.le
theorem tangleCharge_pos (κ L0 α t : ℝ) (hα : 0 < α) (hL0 : 0 < L0) (ht : 0 ≤ t)
    (hκ : 0 < κ) : 0 < tangleCharge κ L0 α t := by
  unfold tangleCharge
  apply Real.sqrt_pos.mpr
  have : 0 < 1 + κ * L0 * t := by positivity
  positivity
theorem tangleCharge_ne_zero (κ L0 α t : ℝ) (hα : 0 < α) (hL0 : 0 < L0) (ht : 0 ≤ t)
    (hκ : 0 < κ) : tangleCharge κ L0 α t ≠ 0 :=
  (tangleCharge_pos κ L0 α t hα hL0 ht hκ).ne'
theorem tangleCharge_tendsto_zero (κ L0 α : ℝ) (hκ : 0 < κ) (hL0 : 0 < L0)
    (hα : 0 < α) :
    Tendsto (fun t => tangleCharge κ L0 α t) atTop (𝓝 0) := by
  unfold tangleCharge
  have hlin : Tendsto (fun t : ℝ => 1 + κ * L0 * t) atTop atTop := by
    have h : Tendsto (fun t : ℝ => κ * L0 * t) atTop atTop :=
      Tendsto.const_mul_atTop (by positivity) tendsto_id
    have h' := tendsto_atTop_add_const_right _ 1 h
    simpa [add_comm] using h'
  have h1 : Tendsto (fun t : ℝ => L0 / (1 + κ * L0 * t)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlin
  have h2 : Tendsto (fun t : ℝ => L0 / (1 + κ * L0 * t) / α) atTop (𝓝 0) := by
    have h := h1.div_const α
    simpa using h
  have h3 : Tendsto (fun t : ℝ => Real.sqrt (L0 / (1 + κ * L0 * t) / α)) atTop
      (𝓝 (Real.sqrt 0)) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp h2
  simpa using h3
open Real Filter Topology

/-! ## 16. Strict Kelvin maximum, Nyquist patch count, charge ODE -/
/-- The Kelvin maximum is strict away from `e^{-1/2}`. -/
theorem kelvinF_lt_max (x : ℝ) (hx : 0 < x) (hne : x ≠ Real.exp (-1 / 2)) :
    kelvinF x < 1 / (8 * Real.pi * Real.exp 1) := by
  unfold kelvinF
  set y := x ^ 2 with hy
  have hypos : 0 < y := by positivity
  have hzpos : 0 < 1 / y := by positivity
  have hne' : 1 / y ≠ Real.exp 1 := by
    intro h
    apply hne
    have hye : y = Real.exp (-1) := by
      have h2 : y = 1 / (1 / y) := by field_simp
      rw [h2, h, one_div, ← Real.exp_neg]
    have hsq : x ^ 2 = (Real.exp (-1 / 2)) ^ 2 := by
      rw [← hy, hye, show Real.exp (-1) = (Real.exp (-1 / 2)) ^ 2 by
        rw [pow_two, ← Real.exp_add]; norm_num]
    have hfac : (x - Real.exp (-1 / 2)) * (x + Real.exp (-1 / 2)) = 0 := by
      nlinarith [hsq]
    rcases mul_eq_zero.mp hfac with h' | h'
    · linarith
    · linarith [Real.exp_pos (-1 / 2)]
  have hq : 1 / y / Real.exp 1 ≠ 1 := by
    intro h
    apply hne'
    rw [div_eq_iff (Real.exp_ne_zero 1)] at h
    simpa using h
  have hlog : Real.log (1 / y) < (1 / y) / Real.exp 1 := by
    have h := Real.log_lt_sub_one_of_pos (show (0:ℝ) < (1 / y) / Real.exp 1 by positivity) hq
    rw [Real.log_div hzpos.ne' (Real.exp_ne_zero 1), Real.log_exp] at h
    linarith
  have hmul : y * Real.log (1 / y) < y * ((1 / y) / Real.exp 1) :=
    mul_lt_mul_of_pos_left hlog hypos
  have hye : y * ((1 / y) / Real.exp 1) = 1 / Real.exp 1 := by
    field_simp
  have hlogrel : Real.log (1 / x) = (1 / 2) * Real.log (1 / y) := by
    have h : 1 / y = (1 / x) ^ 2 := by rw [hy]; ring
    rw [h, Real.log_pow]
    push_cast
    ring
  rw [hlogrel]
  calc (1 / (4 * Real.pi)) * y * (1 / 2 * Real.log (1 / y))
      = (1 / (8 * Real.pi)) * (y * Real.log (1 / y)) := by ring
    _ < (1 / (8 * Real.pi)) * (y * ((1 / y) / Real.exp 1)) := by
        exact mul_lt_mul_of_pos_left hmul (by positivity)
    _ = 1 / (8 * Real.pi * Real.exp 1) := by rw [hye]; ring
/-- The horizon of winding `N` is covered by exactly `N²` patches of area
`4π(2l_P)²` (the Nyquist cell): the mode count is a geometric count. -/
theorem horizon_patch_count {G hbar c : ℝ} (hG : 0 < G) (hhbar : 0 < hbar) (hc : 0 < c)
    (N : ℝ) :
    horizonArea G (N * planckMass hbar c G) c
        / (4 * Real.pi * (2 * planckLength hbar c G) ^ 2) = N ^ 2 := by
  rw [horizonArea_winding hG hhbar hc]
  have hl : planckLength hbar c G ≠ 0 := by
    unfold planckLength
    exact (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp
  ring
end Wavetime
