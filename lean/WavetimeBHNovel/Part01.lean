import WavetimeBH
/-!
# Wavetime-native black holes from defect/fluid mathematics
Lean companion of `Wavetime-BH-Novel.md`. The black hole is a topological
defect of the tick phase on the weave; fluid and superfluid mathematics is used
as a structure donor and re-instantiated in Wavetime terms.
Status labels in the document: **Lean** (machine-checked here), **translation**
(same algebra, different ontology), **assumption** (model input), **open** (not
derived), **interpretation** (reading of a proved formula).
## The transfer rule
A fluid statement transfers iff it is dimensionless: degree-zero under every
independent rescaling of units. Theorems below are stated so that the
dimensionless cargo is explicit: ratios like `l_P/m_P = G/c²`, the combination
`η/s`, the shape function `ω ξ²/κ`, and the log coefficient.
## Contents
1. Healing profile and the logarithmic gradient energy.
2. Tick floor: the floored profile, core energy and bounded tick gradient.
3. Logarithmic correction to the mass and entropy spectra.
4. Horizon vortex lattice from rotation.
5. Horizon rotation speed and the Landau criterion.
6. Kelvin spectrum: dimensionless shape and maximum.
7. Membrane two-fluid: `η/s = 1/(4π)`.
8. Reconnection and evaporation: charge conservation and tangle kinetics.
-/

namespace Wavetime
open Real intervalIntegral MeasureTheory Filter Topology

/-! ## 1. Healing profile and the logarithmic gradient energy -/
/-- The normalized healing profile `u(r) = r/√(r²+ξ²)`. It is the profile
suggested in the task, `√(1 - ξ²/(r²+ξ²))`, written in the form used below. -/
noncomputable def healingProfile (ξ r : ℝ) : ℝ := r / Real.sqrt (r ^ 2 + ξ ^ 2)
/-- The suggested form: `r/√(r²+ξ²) = √(1 - ξ²/(r²+ξ²))` for `r ≥ 0`. -/
theorem healingProfile_eq_suggested (ξ r : ℝ) (hξ : ξ ≠ 0) (hr : 0 ≤ r) :
    healingProfile ξ r = Real.sqrt (1 - ξ ^ 2 / (r ^ 2 + ξ ^ 2)) := by
  unfold healingProfile
  have h : 0 < r ^ 2 + ξ ^ 2 := by positivity
  rw [show (1 : ℝ) - ξ ^ 2 / (r ^ 2 + ξ ^ 2) = r ^ 2 / (r ^ 2 + ξ ^ 2) by
    field_simp
    ring]
  rw [Real.sqrt_div (sq_nonneg r), Real.sqrt_sq hr]
/-- The suggested profile vanishes at the core: `u(0) = 0`. It is a vortex
amplitude, not a tick profile: a tick profile must have `u(0) = u_c > 0`
(`tickProfile_zero`). -/
theorem healingProfile_zero (ξ : ℝ) : healingProfile ξ 0 = 0 := by
  simp [healingProfile]
/-- Far from the core the profile heals to `1`. -/
theorem healingProfile_tendsto_one (ξ : ℝ) :
    Tendsto (healingProfile ξ) atTop (𝓝 1) := by
  have heq : ∀ᶠ r : ℝ in atTop, healingProfile ξ r = 1 / Real.sqrt (1 + ξ ^ 2 / r ^ 2) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    unfold healingProfile
    have hfac : r ^ 2 + ξ ^ 2 = r ^ 2 * (1 + ξ ^ 2 / r ^ 2) := by field_simp
    rw [hfac, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
    field_simp
  have hdiv : Tendsto (fun r : ℝ => ξ ^ 2 / r ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ => r ^ (2:ℝ)) atTop atTop := tendsto_rpow_atTop (by norm_num)
    have h2 : Tendsto (fun r : ℝ => r ^ 2) atTop atTop := by simpa using h1
    have h3 : Tendsto (fun r : ℝ => ξ ^ 2 / r ^ 2) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := ξ ^ 2) (f := atTop)).div_atTop h2
    exact h3
  have h1 : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hlim : Tendsto (fun r : ℝ => 1 / Real.sqrt (1 + ξ ^ 2 / r ^ 2)) atTop (𝓝 (1 / Real.sqrt 1)) := by
    apply Tendsto.div h1
    · exact (continuous_sqrt.tendsto 1).comp (by simpa using h1.add hdiv)
    · norm_num
  rw [show (1:ℝ)/Real.sqrt 1 = 1 by norm_num] at hlim
  exact (tendsto_congr' heq).mpr hlim
/-- **The logarithmic gradient energy.** The radial kinetic integral of the
healing vortex, `∫₀^R r/(r²+ξ²) dr`, equals `½ log(R²/ξ² + 1)` exactly.
This is the dimensionless structure that transfers: `∫ (healing)² dr/r`. -/
theorem healing_gradient_energy_log (ξ R : ℝ) (hξ : 0 < ξ) (hR : 0 ≤ R) :
    ∫ r in (0)..R, r / (r ^ 2 + ξ ^ 2) = (1 / 2) * Real.log (R ^ 2 / ξ ^ 2 + 1) := by
  have hderiv : ∀ r ∈ Set.uIcc (0 : ℝ) R,
      HasDerivAt (fun r => (1 / 2) * Real.log (r ^ 2 + ξ ^ 2)) (r / (r ^ 2 + ξ ^ 2)) r := by
    intro r _
    have hne : r ^ 2 + ξ ^ 2 ≠ 0 := by positivity
    have h1 : HasDerivAt (fun r : ℝ => r ^ 2 + ξ ^ 2) (2 * r) r := by
      simpa using (hasDerivAt_pow 2 r).const_add (ξ ^ 2)
    have h2 : HasDerivAt (fun r : ℝ => Real.log (r ^ 2 + ξ ^ 2)) ((2 * r) / (r ^ 2 + ξ ^ 2)) r :=
      h1.log hne
    have h3 : HasDerivAt (fun r => (1 / 2) * Real.log (r ^ 2 + ξ ^ 2))
        ((1 / 2) * ((2 * r) / (r ^ 2 + ξ ^ 2))) r := h2.const_mul (1 / 2)
    convert h3 using 1
    field_simp
  have hint : IntervalIntegrable (fun r => r / (r ^ 2 + ξ ^ 2)) volume 0 R := by
    apply Continuous.intervalIntegrable
    apply Continuous.div continuous_id ((continuous_pow 2).add continuous_const)
    intro r
    exact (by positivity : (0 : ℝ) < r ^ 2 + ξ ^ 2).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_add, sub_zero]
  have hξ2 : ξ ^ 2 ≠ 0 := by positivity
  have hR2 : R ^ 2 + ξ ^ 2 = ξ ^ 2 * (R ^ 2 / ξ ^ 2 + 1) := by
    field_simp
  rw [hR2, Real.log_mul hξ2 (by positivity : R ^ 2 / ξ ^ 2 + 1 ≠ 0)]
  ring_nf
/-- The log has the `ln(R/ξ) + O(1)` structure, with an explicit `O(1)`:
`ln(R/ξ) ≤ ½log(R²/ξ²+1) ≤ ln(R/ξ) + ξ²/(2R²)`. -/
theorem healing_log_expansion (ξ R : ℝ) (hξ : 0 < ξ) (hR : 0 < R) :
    Real.log (R / ξ) ≤ (1 / 2) * Real.log (R ^ 2 / ξ ^ 2 + 1) ∧
      (1 / 2) * Real.log (R ^ 2 / ξ ^ 2 + 1) ≤ Real.log (R / ξ) + ξ ^ 2 / (2 * R ^ 2) := by
  have hlog : (1 / 2) * Real.log (R ^ 2 / ξ ^ 2) = Real.log (R / ξ) := by
    have hsq : R ^ 2 / ξ ^ 2 = (R / ξ) ^ 2 := by field_simp
    rw [hsq, Real.log_pow]
    push_cast
    ring
  have hsplit : (1 / 2) * Real.log (R ^ 2 / ξ ^ 2 + 1)
      = Real.log (R / ξ) + (1 / 2) * Real.log (1 + ξ ^ 2 / R ^ 2) := by
    have h1 : R ^ 2 / ξ ^ 2 + 1 = (R ^ 2 / ξ ^ 2) * (1 + ξ ^ 2 / R ^ 2) := by
      field_simp
    rw [h1, Real.log_mul (by positivity) (by positivity), mul_add, hlog]
  have hlog1 : 0 ≤ Real.log (1 + ξ ^ 2 / R ^ 2) := by
    apply Real.log_nonneg
    have h : 0 ≤ ξ ^ 2 / R ^ 2 := by positivity
    linarith
  have hlog2 : Real.log (1 + ξ ^ 2 / R ^ 2) ≤ ξ ^ 2 / R ^ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1 + ξ ^ 2 / R ^ 2 by positivity)
    linarith
  constructor
  · rw [hsplit]
    linarith
  · rw [hsplit]
    have : ξ ^ 2 / (2 * R ^ 2) = (1 / 2) * (ξ ^ 2 / R ^ 2) := by ring
    linarith

/-! ## 2. Tick floor: the floored profile, core energy and bounded tick gradient -/
/-- The floored tick profile `u(r)² = (u_c² ξ² + r²)/(ξ² + r²)`: it tends to
`1` far away, has the floor `u_c` at the core, and is monotone in `r`. -/
noncomputable def tickProfile (uc ξ r : ℝ) : ℝ :=
  Real.sqrt ((uc ^ 2 * ξ ^ 2 + r ^ 2) / (ξ ^ 2 + r ^ 2))
/-- At the core the floored profile is the floor, not zero. -/
theorem tickProfile_zero (uc ξ : ℝ) (hξ : 0 < ξ) (huc : 0 ≤ uc) :
    tickProfile uc ξ 0 = uc := by
  unfold tickProfile
  rw [show (uc ^ 2 * ξ ^ 2 + 0 ^ 2) / (ξ ^ 2 + 0 ^ 2) = uc ^ 2 by
    field_simp
    ring]
  rw [Real.sqrt_sq_eq_abs, abs_of_nonneg huc]
/-- **Tick floor.** The floored profile never goes below `u_c`. -/
theorem tickProfile_floor (uc ξ r : ℝ) (hξ : 0 < ξ) (huc : 0 ≤ uc) (huc1 : uc ≤ 1)
    (_hr : 0 ≤ r) : uc ≤ tickProfile uc ξ r := by
  unfold tickProfile
  rw [Real.le_sqrt huc (by positivity)]
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg r, mul_nonneg (mul_nonneg huc huc) (sq_nonneg ξ),
    mul_le_mul_of_nonneg_right (mul_self_le_mul_self huc huc1) (sq_nonneg r)]
/-- The floored profile never exceeds `1`. -/
theorem tickProfile_le_one (uc ξ r : ℝ) (hξ : 0 < ξ) (huc : 0 ≤ uc) (huc1 : uc ≤ 1) :
    tickProfile uc ξ r ≤ 1 := by
  unfold tickProfile
  rw [← Real.sqrt_one]
  apply Real.sqrt_le_sqrt
  rw [div_le_one (by positivity)]
  nlinarith [sq_nonneg r, mul_nonneg (sq_nonneg ξ) (sub_nonneg.mpr huc1),
    mul_nonneg (mul_nonneg huc huc) (sq_nonneg ξ)]
/-- The profile is monotone outward: the tick decreases inward. -/
theorem tickProfile_monotone (uc ξ r s : ℝ) (hξ : 0 < ξ) (huc : 0 ≤ uc) (huc1 : uc ≤ 1)
    (hr : 0 ≤ r) (hrs : r ≤ s) : tickProfile uc ξ r ≤ tickProfile uc ξ s := by
  unfold tickProfile
  apply Real.sqrt_le_sqrt
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : r ^ 2 ≤ s ^ 2 := sq_le_sq' (by linarith) hrs
  nlinarith [h1, huc1, sq_nonneg ξ,
    mul_nonneg (mul_nonneg (sub_nonneg.mpr h1) (sq_nonneg ξ)) (sub_nonneg.mpr huc1)]
theorem tickProfile_pos (uc ξ r : ℝ) (hξ : 0 < ξ) (huc : 0 < uc) :
    0 < tickProfile uc ξ r := by
  unfold tickProfile
  apply Real.sqrt_pos.mpr
  positivity
/-- **Core energy from the tick floor.** The phase-gradient energy with the
floored weight, `∫_a^R u(r)²/r dr`, is at least `u_c² log(R/a)`: a nonzero
tick floor makes the core contribution logarithmically large as the core
cutoff `a → 0`. A finite cutoff `a ~ ξ` makes it finite
(`core_energy_finite_at_core`); the interface reading is conditional on
resolving the core to `a → 0`, not a consequence of the bound. -/
theorem core_energy_lower_bound (uc ξ a R : ℝ) (hξ : 0 < ξ) (huc : 0 ≤ uc) (huc1 : uc ≤ 1)
    (ha : 0 < a) (haR : a ≤ R) :
    uc ^ 2 * Real.log (R / a) ≤ ∫ r in a..R, (tickProfile uc ξ r) ^ 2 / r := by
  have hmono : ∀ r ∈ Set.Icc a R, uc ^ 2 / r ≤ (tickProfile uc ξ r) ^ 2 / r := by
    intro r hr
    have hr0 : 0 < r := lt_of_lt_of_le ha hr.1
    have h1 : uc ^ 2 ≤ (tickProfile uc ξ r) ^ 2 := by
      have h2 := tickProfile_floor uc ξ r hξ huc huc1 hr0.le
      nlinarith [huc]
    exact div_le_div_of_nonneg_right h1 hr0.le
  have hcont1 : ContinuousOn (fun r => uc ^ 2 / r) (Set.uIcc a R) := by
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro r hr
    have h0 : 0 < r := by
      have hmem : r ∈ Set.Icc a R := by rwa [Set.uIcc_of_le haR] at hr
      exact lt_of_lt_of_le ha hmem.1
    exact h0.ne'
  have hcont2 : ContinuousOn (fun r => (tickProfile uc ξ r) ^ 2 / r) (Set.uIcc a R) := by
    apply ContinuousOn.div
    · have hbase : ContinuousOn (tickProfile uc ξ) (Set.uIcc a R) := by
        unfold tickProfile
        apply ContinuousOn.sqrt
        apply ContinuousOn.div
        · exact (continuousOn_const.add (continuousOn_pow 2))
        · exact (continuousOn_const.add (continuousOn_pow 2))
        · intro r _
          exact (by positivity : (0 : ℝ) < ξ ^ 2 + r ^ 2).ne'
      exact hbase.pow 2
    · exact continuousOn_id
    · intro r hr
      have h0 : 0 < r := by
        have hmem : r ∈ Set.Icc a R := by rwa [Set.uIcc_of_le haR] at hr
        exact lt_of_lt_of_le ha hmem.1
      exact h0.ne'
  have hint1 : IntervalIntegrable (fun r => uc ^ 2 / r) volume a R := hcont1.intervalIntegrable
  have hint2 : IntervalIntegrable (fun r => (tickProfile uc ξ r) ^ 2 / r) volume a R :=
    hcont2.intervalIntegrable
  have hmono' : ∫ r in a..R, uc ^ 2 / r ≤ ∫ r in a..R, (tickProfile uc ξ r) ^ 2 / r :=
    intervalIntegral.integral_mono_on haR hint1 hint2 hmono
  have hleft : ∫ r in a..R, uc ^ 2 / r = uc ^ 2 * Real.log (R / a) := by
    have hderiv : ∀ r ∈ Set.uIcc a R, HasDerivAt (fun r => uc ^ 2 * Real.log r) (uc ^ 2 / r) r := by
      intro r hr
      have h0 : 0 < r := by
        have hmem : r ∈ Set.Icc a R := by rwa [Set.uIcc_of_le haR] at hr
        exact lt_of_lt_of_le ha hmem.1
      have h := (Real.hasDerivAt_log h0.ne').const_mul (uc ^ 2)
      simpa [div_eq_mul_inv, mul_comm] using h
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint1]
    rw [Real.log_div (ne_of_gt (lt_of_lt_of_le ha haR)) (ne_of_gt ha)]
    ring
  rwa [hleft] at hmono'
/-- Core-scale inequality `r/(ξ²+r²)² ≤ 1/ξ³`. -/
theorem r_div_sq_add_sq_le (ξ r : ℝ) (hξ : 0 < ξ) (hr : 0 ≤ r) :
    r / (ξ ^ 2 + r ^ 2) ^ 2 ≤ 1 / ξ ^ 3 := by
  have hs : ∀ s : ℝ, 0 ≤ s → s ≤ (1 + s ^ 2) ^ 2 := by
    intro s _
    nlinarith [sq_nonneg (s ^ 2 - s + 1), sq_nonneg s, sq_nonneg (s ^ 2 + 1)]
  have hkey := hs (r / ξ) (div_nonneg hr hξ.le)
  have h4 : 0 < ξ ^ 4 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hkey h4.le
  have heq : ξ ^ 4 * (1 + (r / ξ) ^ 2) ^ 2 = (ξ ^ 2 + r ^ 2) ^ 2 := by
    field_simp
  have hlhs : ξ ^ 4 * (r / ξ) = r * ξ ^ 3 := by
    field_simp
  rw [heq, hlhs] at hmul
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  simpa using hmul
end Wavetime
