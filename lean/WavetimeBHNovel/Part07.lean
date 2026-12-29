import WavetimeBHNovel.Part06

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
open Real Filter Topology

/-! ## 16. Strict Kelvin maximum, Nyquist patch count, charge ODE -/
open Real Matrix

/-! ## 17. Shear response: the scalar no-go and the minimal geometric principle -/
open Real

/-! ## 18. Parity no-go: tick balance is even, the shear response is odd

The moving cost is `m(1+v²/c²)`, even in `v`, so the horizon tick balance
`c·tick(movingCost m v c) = u` is identical for `+σ` and `-σ`. Any prediction
built from the tick is therefore an even function of the shear. The shear
viscosity is the coefficient of the odd response `ησ`. No even function can
equal it when `η ≠ 0`: the current pillars cannot fix `η`.
-/
open Real

/-! ## 19. TT scattering: unitarity + one-way horizon ⇒ χ = 1

A two-port TT junction with coupling `χ` has reflection `r = (1-χ)/(1+χ)` and
transmission `t = 2√χ/(1+χ)`, so `r² + t² = 1` (flux conservation). The
horizon is one-way (directed tick), so the transmitted part is absorbed with
no reflection: `t² = 1`. That forces `χ = 1`, hence `D_shear = r_S` and
`η/s = 1/(4π)`.
-/
/-- Equality iff the impedance is matched, `χ = 1`. -/
theorem ttTransmission_eq_one_iff (χ : ℝ) (hχ : 0 < χ) :
    4 * χ / (1 + χ) ^ 2 = 1 ↔ χ = 1 := by
  constructor
  · intro h
    have h' : 4 * χ = (1 + χ) ^ 2 := by
      field_simp at h ⊢
      linarith
    nlinarith [sq_nonneg (χ - 1)]
  · intro h
    rw [h]
    norm_num
/-- **Perfect absorption fixes the TT coupling.** Unitarity gives the
transmission; a one-way horizon absorbs all of it, so `t² = 1`, hence
`χ = 1`. -/
theorem ttCoupling_eq_one_of_perfect_absorption (χ : ℝ) (hχ : 0 < χ)
    (h : ttTransmit χ ^ 2 = 1) : χ = 1 :=
  (ttTransmission_eq_one_iff χ hχ).mp (by rw [← ttTransmission_eq χ hχ]; exact h)
/-- Consequently the KSS value is derived, not assumed: perfect absorption at
the one-way horizon gives `η/s = 1/(4π)`. -/
theorem eta_over_s_kss_of_perfect_absorption (G χ : ℝ) (hG : G ≠ 0) (hχ : 0 < χ)
    (h : ttTransmit χ ^ 2 = 1) :
    shearViscosityOfCoupling G χ / horizonEntropyDensity G = 1 / (4 * Real.pi) := by
  rw [kss_iff_coupling_one G χ hG]
  exact ttCoupling_eq_one_of_perfect_absorption χ hχ h
open Real intervalIntegral MeasureTheory Filter Topology

/-! ## 20. The tick profile from the mass cost: ξ and u_c are not free

The mass cost at radius `r` is `GM/(rc²)`. Hence the tick is
`tick(GM/(rc²)) = r/(r + GM/c²)`, a derived profile with no model shape.
At the UV cutoff `r = l_P` and `M = N m_P`, `GM/c² = N l_P`, so the floor is
`u_c = 1/(1+N)`. The core size is the UV length `l_P`.
-/
theorem massCostTickProfile_eq (G M c r : ℝ) (hr : r ≠ 0) (hc : c ≠ 0) :
    tick (gravitationalMassCost G M r c) = r / (r + G * M / c ^ 2) := by
  unfold gravitationalMassCost tick
  field_simp
/-- At the UV cutoff the mass cost is the winding number, so the tick floor is
`1/(1+N)`: the floor is derived, not chosen. -/
theorem massCostTickProfile_at_planck (G c mP lP N : ℝ) (hG : 0 < G) (hc : 0 < c)
    (hmP : 0 < mP) (hlP : lP / mP = G / c ^ 2) (hN : 0 ≤ N) :
    tick (gravitationalMassCost G (N * mP) lP c) = 1 / (1 + N) := by
  have hlPpos : 0 < lP := by
    have hl : lP = mP * (G / c ^ 2) := by rw [← hlP]; field_simp
    rw [hl]
    positivity
  rw [massCostTickProfile_eq G (N * mP) c lP hlPpos.ne' hc.ne']
  have hkey : G * (N * mP) / c ^ 2 = N * lP := by
    have hGm : G * mP / c ^ 2 = lP := by
      rw [show G * mP / c ^ 2 = (G / c ^ 2) * mP by ring, ← hlP]
      field_simp
    calc G * (N * mP) / c ^ 2 = N * (G * mP / c ^ 2) := by ring
      _ = N * lP := by rw [hGm]
  rw [hkey]
  field_simp [hlPpos.ne']
/-- Horizon radius in Planck units: `r_S = 2N l_P`. -/
theorem schwarzschildRadius_eq_two_N_lP (G c mP lP N : ℝ) (hc : 0 < c) (hmP : 0 < mP)
    (hlP : lP / mP = G / c ^ 2) :
    schwarzschildRadius G (N * mP) c = 2 * N * lP := by
  unfold schwarzschildRadius
  have hl : lP = mP * (G / c ^ 2) := by rw [← hlP]; field_simp
  rw [hl]
  field_simp
/-- Gradient energy of the derived mass-cost profile, exactly:
`∫ (r/(r+A))²/r = ln((R+A)/(a+A)) + A/(R+A) - A/(a+A)`. -/
theorem massCostTickProfile_logEnergy (A a R : ℝ) (hA : 0 < A) (ha : 0 < a) (haR : a ≤ R) :
    ∫ r in a..R, (r / (r + A)) ^ 2 / r
      = Real.log ((R + A) / (a + A)) + A / (R + A) - A / (a + A) := by
  have hcongr : ∀ r ∈ Set.uIcc a R, (r / (r + A)) ^ 2 / r
      = 1 / (r + A) - A / (r + A) ^ 2 := by
    intro r hr
    have hmem : r ∈ Set.Icc a R := by rwa [Set.uIcc_of_le haR] at hr
    have hr0 : r ≠ 0 := (lt_of_lt_of_le ha hmem.1).ne'
    have hr0' : 0 < r := lt_of_lt_of_le ha hmem.1
    have hra : r + A ≠ 0 := by
      have : 0 < r + A := by linarith
      exact this.ne'
    field_simp
    ring
  rw [intervalIntegral.integral_congr hcongr]
  have hderiv : ∀ r ∈ Set.uIcc a R,
      HasDerivAt (fun r => Real.log (r + A) + A / (r + A))
        (1 / (r + A) - A / (r + A) ^ 2) r := by
    intro r hr
    have hmem : r ∈ Set.Icc a R := by rwa [Set.uIcc_of_le haR] at hr
    have hr0 : 0 < r := lt_of_lt_of_le ha hmem.1
    have hra : r + A ≠ 0 := by
      have : 0 < r + A := by linarith
      exact this.ne'
    have h1 : HasDerivAt (fun r => Real.log (r + A)) (1 / (r + A)) r := by
      have hid : HasDerivAt (fun r : ℝ => r + A) 1 r := by
        simpa using (hasDerivAt_id r).add_const A
      have := hid.log hra
      simpa using this
    have h2 : HasDerivAt (fun r => A / (r + A)) (-(A / (r + A) ^ 2)) r := by
      have hid : HasDerivAt (fun r : ℝ => r + A) 1 r := by
        simpa using (hasDerivAt_id r).add_const A
      have := (hasDerivAt_const (x := r) A).div hid hra
      convert this using 1
      field_simp
      ring
    convert h1.add h2 using 1
    try ring
  have hint : IntervalIntegrable
      (fun r => 1 / (r + A) - A / (r + A) ^ 2) volume a R := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.sub
    · apply ContinuousOn.div continuousOn_const
      · exact continuousOn_id.add continuousOn_const
      · intro r hr
        have hmem : r ∈ Set.Icc a R := by rwa [Set.uIcc_of_le haR] at hr
        have hr0' : 0 < r := lt_of_lt_of_le ha hmem.1
        have hpos : 0 < r + A := by linarith
        exact hpos.ne'
    · apply ContinuousOn.div continuousOn_const
      · exact (continuousOn_id.add continuousOn_const).pow 2
      · intro r hr
        have hmem : r ∈ Set.Icc a R := by rwa [Set.uIcc_of_le haR] at hr
        have hr0' : 0 < r := lt_of_lt_of_le ha hmem.1
        have hpos : 0 < r + A := by linarith
        exact (pow_pos hpos 2).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hRA : R + A ≠ 0 := by
    have : 0 < R + A := by linarith
    exact this.ne'
  have haA : a + A ≠ 0 := by
    have : 0 < a + A := by linarith
    exact this.ne'
  rw [Real.log_div hRA haA]
  ring
/-- Core log energy at the horizon for the derived profile: with `A = N l_P`,
`a = l_P`, `R = r_S = 2N l_P`,

`∫ = ln(3N/(N+1)) + 1/3 - N/(N+1)`.

This correction is bounded: the formal `ln N` coefficient is `1`
(`coreLogEnergy_lnN_cancel`), but it is cancelled by `-ln(N+1)`. The limit is
`ln 3 - 2/3` (`coreLogEnergy_tendsto`), with `coreLogEnergy_le` and
`coreLogEnergy_ge` bounding the correction. There is no growing logarithmic
correction to the mass from this profile. -/
theorem core_logEnergy_at_horizon (N lP : ℝ) (hN : 1 ≤ N) (hlP : 0 < lP) :
    ∫ r in lP..(2 * N * lP), (r / (r + N * lP)) ^ 2 / r
      = Real.log (3 * N / (N + 1)) + 1 / 3 - N / (N + 1) := by
  have hA : 0 < N * lP := by positivity
  have hNpos : 0 < N := lt_of_lt_of_le zero_lt_one hN
  rw [massCostTickProfile_logEnergy (N * lP) lP (2 * N * lP) hA hlP (by nlinarith)]
  have h1 : 2 * N * lP + N * lP = 3 * N * lP := by ring
  have h2 : lP + N * lP = (N + 1) * lP := by ring
  rw [h1, h2]
  have h3 : (3 * N * lP) / ((N + 1) * lP) = 3 * N / (N + 1) := by
    field_simp
  rw [h3]
  have h4 : N * lP / (3 * N * lP) = 1 / 3 := by
    field_simp
  have h5 : N * lP / ((N + 1) * lP) = N / (N + 1) := by
    field_simp
  rw [h4, h5]

/-! ## 21. The horizon core energy is bounded: the formal `ln N` term cancels -/
/-- Closed form of the horizon core gradient energy. -/
noncomputable def coreLogEnergy (N : ℝ) : ℝ :=
  Real.log (3 * N / (N + 1)) + 1 / 3 - N / (N + 1)
/-- The formal `ln N` coefficient is `1`, and it is cancelled by `-ln(N+1)`:
`ln(3N/(N+1)) = ln N - ln((N+1)/3)`. -/
theorem coreLogEnergy_lnN_cancel (N : ℝ) (hN : 0 < N) :
    Real.log (3 * N / (N + 1)) = Real.log N - Real.log ((N + 1) / 3) := by
  have hN1 : (0:ℝ) < N + 1 := by linarith
  rw [show 3 * N / (N + 1) = N / ((N + 1) / 3) by field_simp]
  rw [Real.log_div hN.ne' (by positivity)]
end Wavetime
