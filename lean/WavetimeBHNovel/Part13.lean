import WavetimeBHNovel.Part12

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
open Real Filter Topology Matrix

/-! ## 26. The tensor tick equation on the weave -/
open Real Filter Topology

/-! ## 28. TT stiffness from the horizon mode count -/
open Real Filter Topology
open Real Filter Topology Matrix

/-! ## The horizon lattice: background shell and fluctuations -/
open Real Filter Topology Matrix

/-! ## Near miss: a displacement gradient carries no TT part -/
/-- The right-moving plane wave has `F = c·e`. -/
theorem tt_energy_flux_eq_density (k c x t : ℝ) :
    ttEnergyFlux c (fun x t => Real.sin (k * x - k * c * t)) x t
      = c * ttEnergyDensity c (fun x t => Real.sin (k * x - k * c * t)) x t := by
  unfold ttEnergyFlux ttEnergyDensity
  rw [deriv_tt_time, deriv_tt_space]
  ring
/-- **The per-mode stiffness is one**, read off from the energy functional:
for the lightlike mode the kinetic and gradient energies are equal
(`c²h'² = ḣ²`), so `e = ḣ²` and the stiffness is the coefficient `1` of `ḣ²`,
not an independent definition. -/
theorem tt_energy_density_eq_hdot_sq (k c x t : ℝ) :
    ttEnergyDensity c (fun x t => Real.sin (k * x - k * c * t)) x t
      = deriv (fun t => Real.sin (k * x - k * c * t)) t ^ 2 := by
  unfold ttEnergyDensity
  rw [deriv_tt_time, deriv_tt_space]
  ring
/-- The physical TT flux is the canonical wave-equation energy density spread
over one UV cell: `ttFlux = e / A_cell` at `c = 1`. -/
theorem ttFlux_eq_energyDensity_per_cell (k lP G x t : ℝ) (hlP : lP ≠ 0)
    (hl : lP ^ 2 = G) :
    ttFlux 1 G (deriv (fun t => Real.sin (k * x - k * t)) t)
      = ttEnergyDensity 1 (fun x t => Real.sin (k * x - k * t)) x t / uvCellArea lP := by
  have h1 : deriv (fun t => Real.sin (k * x - k * t)) t
      = -k * Real.cos (k * x - k * t) := by
    simpa using deriv_tt_time k 1 x t
  have h2 : deriv (fun x => Real.sin (k * x - k * t)) x
      = k * Real.cos (k * x - k * t) := by
    simpa using deriv_tt_space k 1 x t
  unfold ttFlux ttEnergyDensity uvCellArea
  rw [h1, h2]
  rw [← hl]
  field_simp
  ring

/-! ## Axiom audit -/
#print axioms healingProfile_eq_suggested
#print axioms healingProfile_zero
#print axioms healingProfile_tendsto_one
#print axioms healing_gradient_energy_log
#print axioms healing_log_expansion
#print axioms tickProfile_pos
#print axioms r_div_sq_add_sq_le
#print axioms tickProfile_hasDerivAt
#print axioms tickProfile_zero
#print axioms tickProfile_floor
#print axioms tickProfile_le_one
#print axioms tickProfile_monotone
#print axioms core_energy_lower_bound
#print axioms no_tick_gradient_divergence
#print axioms entropy_log_correction
#print axioms logCorrection_coeff
#print axioms vortex_density_eq
#print axioms vortex_density_ne_cell
#print axioms vortex_count_from_density
#print axioms landau_critical_linear
#print axioms kerr_horizon_speed_le
#print axioms extremal_horizon_speed
#print axioms kelvin_dimensionless
#print axioms kelvinF_le
#print axioms kelvinF_exp
#print axioms kelvin_spacing_not_constant
#print axioms eta_over_s
#print axioms eta_over_s_scale_invariant
#print axioms two_fluid_entropy_eq_area_law
#print axioms pair_annihilation
#print axioms reconnection_charge_conserved
#print axioms winding_never_vanishes
#print axioms merger_entropy_gain
#print axioms merger_entropy_monotone
#print axioms vinen_decay_solution
#print axioms vinen_decay_pos
#print axioms tickProfile_sq
#print axioms tickProfile_core_integrand
#print axioms tickProfile_core_integral
#print axioms core_energy_finite_at_core
#print axioms core_energy_log_coeff
#print axioms core_energy_tendsto_atTop
#print axioms derivedLambda_eq
#print axioms entropy_log_correction_derived
#print axioms entropy_log_correction_factorized
#print axioms entropy_correction_locked
#print axioms relative_correction_derived
#print axioms circulationQuantum_unique
#print axioms circulationQuantum_eq_four_pi_c_lP
#print axioms circulationQuantum_eq_two_hbar_over_mP
#print axioms vortex_density_cell_ratio
#print axioms no_constant_quantum_cell
#print axioms vortex_count_extremal
#print axioms entropy_per_cell
#print axioms horizonEntropyDensity_eq_regulator
#print axioms area_law_from_mode_count
#print axioms eta_over_s_iff
#print axioms ringdownTower_secondDiff
#print axioms ringdown_relative_spacing
#print axioms kelvinLogShape_eq_kelvinF
#print axioms kelvinLogShape_secondDiff
#print axioms exp_neg_two_ne_one
#print axioms kelvinLogShape_secondDiff_eq_zero_iff
#print axioms kelvin_no_linear_tower
#print axioms kelvinF_lt_max
#print axioms horizon_patch_count
#print axioms tangleCharge_sq
#print axioms tangleCharge_pos
#print axioms tangleCharge_ne_zero
#print axioms tangleCharge_tendsto_zero
#print axioms tangleCharge_hasDerivAt
#print axioms shearPart2_scalar
#print axioms shearViscosityOfCoupling_zero
#print axioms shearViscosityOfCoupling_over_s
#print axioms kss_iff_coupling_one
#print axioms scalar_shear_not_kss
#print axioms shearDiffusionLength_eq_horizonRadius
#print axioms kss_iff_diffusionLength_eq_radius
#print axioms movingCost_neg
#print axioms tickHorizon_neg
#print axioms tick_observable_even
#print axioms shearStress_neg
#print axioms no_tick_observable_is_shear_response
#print axioms no_even_response_fixes_shear
#print axioms no_return_across_horizon
#print axioms ttReflect_sq_add_transmit_sq
#print axioms ttTransmission_eq
#print axioms ttTransmission_le_one
#print axioms ttTransmission_eq_one_iff
#print axioms ttCoupling_eq_one_of_perfect_absorption
#print axioms eta_over_s_kss_of_perfect_absorption
#print axioms massCostTickProfile_eq
#print axioms massCostTickProfile_at_planck
#print axioms schwarzschildRadius_eq_two_N_lP
#print axioms massCostTickProfile_logEnergy
#print axioms core_logEnergy_at_horizon
#print axioms coreLogEnergy_lnN_cancel
#print axioms coreLogEnergy_eq
#print axioms coreLogEnergy_le
#print axioms coreLogEnergy_ge
#print axioms coreLogEnergy_tendsto
#print axioms junction_reflect
#print axioms junction_transmit
#print axioms junction_energy
#print axioms junction_ttReflect
#print axioms junction_ttTransmit
#print axioms junction_perfect_iff
#print axioms horizon_impedance_ratio_tendsto
#print axioms horizon_junction_matched
#print axioms continuousAt_tick
#print axioms tick_at_horizon
#print axioms horizon_impedance_continuous
#print axioms horizon_impedance_ratio_tendsto_of_tick
#print axioms eta_of_tt_absorption
#print axioms eta_over_s_of_tt_absorption
#print axioms shearDissipation_eq_shearStress_mul
#print axioms feynman_cell_eq
#print axioms cells_per_vortex
#print axioms feynman_finer
#print axioms feynman_coarser
#print axioms feynman_uv_match
#print axioms entropy_per_vortex
end Wavetime
