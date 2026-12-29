import WavetimeBHNovel.Part07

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
open Real intervalIntegral MeasureTheory Filter Topology

/-! ## 20. The tick profile from the mass cost: ξ and u_c are not free

The mass cost at radius `r` is `GM/(rc²)`. Hence the tick is
`tick(GM/(rc²)) = r/(r + GM/c²)`, a derived profile with no model shape.
At the UV cutoff `r = l_P` and `M = N m_P`, `GM/c² = N l_P`, so the floor is
`u_c = 1/(1+N)`. The core size is the UV length `l_P`.
-/
/-- Exact decomposition around the limit: the correction is
`1/(N+1) - ln(1 + 1/N)`. -/
theorem coreLogEnergy_eq (N : ℝ) (hN : 0 < N) :
    coreLogEnergy N
      = Real.log 3 - 2 / 3 + (1 / (N + 1) - Real.log (1 + 1 / N)) := by
  unfold coreLogEnergy
  have hN1 : (0:ℝ) < N + 1 := by linarith
  have hx : (0:ℝ) < 1 + 1 / N := by positivity
  have h1 : 3 * N / (N + 1) = 3 / (1 + 1 / N) := by
    field_simp
  have h2 : N / (N + 1) = 1 - 1 / (N + 1) := by
    field_simp
    ring
  rw [h1, h2, Real.log_div (by norm_num : (3:ℝ) ≠ 0) hx.ne']
  ring
/-- The correction is nonpositive: `ln(1+x) ≥ x/(1+x)`. Hence the horizon core
energy is bounded above by its limit. -/
theorem coreLogEnergy_le (N : ℝ) (hN : 0 < N) :
    coreLogEnergy N ≤ Real.log 3 - 2 / 3 := by
  rw [coreLogEnergy_eq N hN]
  have hy : (0:ℝ) < 1 / (1 + 1 / N) := by positivity
  have hlog := Real.log_le_sub_one_of_pos hy
  have hylog : Real.log (1 + 1 / N) = - Real.log (1 / (1 + 1 / N)) := by
    have hx : (0:ℝ) < 1 + 1 / N := by positivity
    rw [one_div (1 + 1 / N), Real.log_inv]
    ring
  have hN1 : 1 / (N + 1) = 1 - 1 / (1 + 1 / N) := by
    field_simp
    ring
  rw [hylog, hN1]
  linarith
/-- For `N ≥ 1` the core energy is at least the limit minus `ln 2`. -/
theorem coreLogEnergy_ge (N : ℝ) (hN : 1 ≤ N) :
    Real.log 3 - 2 / 3 - Real.log 2 ≤ coreLogEnergy N := by
  have hNpos : (0:ℝ) < N := by linarith
  rw [coreLogEnergy_eq N hNpos]
  have hx0 : (0:ℝ) < 1 + 1 / N := by positivity
  have hx2 : 1 + 1 / N ≤ 2 := by
    have : 1 / N ≤ 1 := by
      rw [div_le_one hNpos]
      linarith
    linarith
  have hlog : Real.log (1 + 1 / N) ≤ Real.log 2 := Real.log_le_log hx0 hx2
  have hpos : (0:ℝ) ≤ 1 / (N + 1) := by positivity
  linarith
/-- The horizon core energy tends to `ln 3 - 2/3`: the correction is bounded
and the formal `ln N` growth cancels. -/
theorem coreLogEnergy_tendsto :
    Tendsto coreLogEnergy atTop (𝓝 (Real.log 3 - 2 / 3)) := by
  have hinv : Tendsto (fun N : ℝ => (N + 1)⁻¹) atTop (𝓝 0) := by
    have h := tendsto_inv_atTop_zero (𝕜 := ℝ)
    exact h.comp (tendsto_atTop_add_const_right atTop 1 tendsto_id)
  have hone : Tendsto (fun N : ℝ => 1 + 1 / N) atTop (𝓝 1) := by
    have h : Tendsto (fun N : ℝ => N⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have h' : Tendsto (fun N : ℝ => 1 + N⁻¹) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add h
    simpa [one_div] using h'
  have hlog : Tendsto (fun N : ℝ => Real.log (1 + 1 / N)) atTop (𝓝 0) := by
    have h := Real.continuousAt_log (by norm_num : (1:ℝ) ≠ 0)
    have h' := h.tendsto.comp hone
    simpa [Function.comp_def] using h'
  have h1 : Tendsto (fun N : ℝ => 1 / (N + 1)) atTop (𝓝 0) := by
    simpa [one_div] using hinv
  have hcorr : Tendsto (fun N : ℝ => 1 / (N + 1) - Real.log (1 + 1 / N))
      atTop (𝓝 0) := by
    simpa using h1.sub hlog
  have hmain : Tendsto (fun N : ℝ =>
      Real.log 3 - 2 / 3 + (1 / (N + 1) - Real.log (1 + 1 / N)))
      atTop (𝓝 (Real.log 3 - 2 / 3 + 0)) :=
    tendsto_const_nhds.add hcorr
  have hevent : (fun N : ℝ => coreLogEnergy N) =ᶠ[atTop]
      fun N : ℝ => Real.log 3 - 2 / 3 + (1 / (N + 1) - Real.log (1 + 1 / N)) := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with N hN using coreLogEnergy_eq N hN
  rw [tendsto_congr' hevent]
  simpa using hmain


/-! ## 22. The two-port junction is the wave-equation junction -/
/-- Junction of two one-dimensional media for a unit incident amplitude:
`1 + r = t` (displacement continuity) and `Z₁(1 - r) = Z₂ t` (flux
continuity). The reflected amplitude is fixed by the impedances. -/
theorem junction_reflect {Z1 Z2 r t : ℝ} (hZ : Z1 + Z2 ≠ 0)
    (h1 : 1 + r = t) (h2 : Z1 * (1 - r) = Z2 * t) :
    r = (Z1 - Z2) / (Z1 + Z2) := by
  have h : r * (Z1 + Z2) = Z1 - Z2 := by
    rw [← h1] at h2
    linarith
  field_simp [hZ]
  linarith
/-- The transmitted amplitude of the junction. -/
theorem junction_transmit {Z1 Z2 r t : ℝ} (hZ : Z1 + Z2 ≠ 0)
    (h1 : 1 + r = t) (h2 : Z1 * (1 - r) = Z2 * t) :
    t = 2 * Z1 / (Z1 + Z2) := by
  have hr := junction_reflect hZ h1 h2
  rw [hr] at h1
  field_simp [hZ] at h1 ⊢
  linarith
/-- Energy conservation of the junction: incident flux equals reflected plus
transmitted flux. -/
theorem junction_energy {Z1 Z2 r t : ℝ}
    (h1 : 1 + r = t) (h2 : Z1 * (1 - r) = Z2 * t) :
    Z1 * r ^ 2 + Z2 * t ^ 2 = Z1 := by
  have h3 : Z1 * (1 - r) * (1 + r) = Z2 * t * t := by rw [h2, h1]
  nlinarith
/-- With `χ = Z₂/Z₁`, the reflection amplitude is exactly the two-port
`ttReflect`. -/
theorem junction_ttReflect {Z1 Z2 r t : ℝ} (hZ1 : Z1 ≠ 0) (hZ : Z1 + Z2 ≠ 0)
    (h1 : 1 + r = t) (h2 : Z1 * (1 - r) = Z2 * t) :
    r = ttReflect (Z2 / Z1) := by
  rw [junction_reflect hZ h1 h2]
  unfold ttReflect
  field_simp [hZ1, hZ]
/-- The energy-normalized transmission amplitude is exactly the two-port
`ttTransmit`. -/
theorem junction_ttTransmit {Z1 Z2 t : ℝ} (hZ1 : 0 < Z1) (hZ2 : 0 < Z2)
    (ht : t = 2 * Z1 / (Z1 + Z2)) :
    Real.sqrt (Z2 / Z1) * t = ttTransmit (Z2 / Z1) := by
  rw [ht, ttTransmit, Real.sqrt_div hZ2.le]
  have h1 : Real.sqrt Z1 ≠ 0 := (Real.sqrt_pos.mpr hZ1).ne'
  have hχ : (1 : ℝ) + Z2 / Z1 ≠ 0 := by positivity
  field_simp
/-- Perfect absorption (`Z₂ t² = Z₁`: all incident energy enters the second
medium) happens exactly at impedance matching. -/
theorem junction_perfect_iff {Z1 Z2 : ℝ} (hZ1 : 0 < Z1) (hZ2 : 0 < Z2) :
    Z2 * (2 * Z1 / (Z1 + Z2)) ^ 2 = Z1 ↔ Z2 = Z1 := by
  constructor
  · intro h
    have hZ : (0:ℝ) < Z1 + Z2 := by linarith
    field_simp [hZ.ne'] at h
    nlinarith [sq_nonneg (Z2 - Z1)]
  · intro h
    subst h
    field_simp
    ring


/-! ## 23. The horizon is matched: the medium is continuous there -/
/-- At a regular horizon the impedance is continuous and nonzero, so the
two-sided impedance ratio tends to one: there is no surface layer, and the
junction is matched. -/
theorem horizon_impedance_ratio_tendsto {Z : ℝ → ℝ} {rH : ℝ}
    (hZ : ContinuousAt Z rH) (hne : Z rH ≠ 0) :
    Tendsto (fun ε : ℝ => Z (rH + ε) / Z (rH - ε)) (𝓝[>] 0) (𝓝 1) := by
  have hε : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hplus : Tendsto (fun ε : ℝ => Z (rH + ε)) (𝓝[>] 0) (𝓝 (Z rH)) := by
    have h : Tendsto (fun ε : ℝ => rH + ε) (𝓝[>] 0) (𝓝 rH) := by
      simpa using tendsto_const_nhds.add hε
    exact hZ.tendsto.comp h
  have hminus : Tendsto (fun ε : ℝ => Z (rH - ε)) (𝓝[>] 0) (𝓝 (Z rH)) := by
    have h : Tendsto (fun ε : ℝ => rH - ε) (𝓝[>] 0) (𝓝 rH) := by
      simpa using tendsto_const_nhds.sub hε
    exact hZ.tendsto.comp h
  have h := hplus.div hminus hne
  rw [div_self hne] at h
  exact h
end Wavetime
