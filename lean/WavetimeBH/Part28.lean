import WavetimeBH.Part27

namespace Wavetime
open Filter Topology Matrix

/-!
# Black holes as topological defects in the weave

Formal core of the topological-defect picture from `Blackholes/BHMath.md`,
rewritten in Wavetime terms: the defect is a winding of the tick phase in the
weave, and the horizon is where the defect field reaches the propagation
speed `c`.

Notation: `α` is the defect-field normalization, `N` the winding number,
`M` the knot mass, `mP` the Planck mass.
-/
open MeasureTheory Set
open Filter Topology

/-! ## Hadamard recursion in 4D -/
open Filter Topology
open Filter Topology Polynomial
open scoped BigOperators
open Filter Topology Polynomial
open scoped BigOperators
open Filter Topology Polynomial
open Filter Topology Polynomial
open Filter Topology Polynomial
open Filter Topology
open Filter Topology
open Filter Topology
open Filter Topology
open Filter Topology
open Filter Topology
open Filter Topology
open Filter Topology
open scoped Topology
open Filter Topology
#print axioms bogoliubov_planck
#print axioms kms_mode_ratio
#print axioms kms_mode_boltzmann
#print axioms kms_beta_eq
#print axioms planck_from_kms
#print axioms sudden_matching
#print axioms sudden_unitarity
#print axioms sudden_ratio
#print axioms kruskalU_hasDerivAt
#print axioms euclidean_period
#print axioms Gamma_one_add_I_normSq
#print axioms Gamma_I_mul_normSq
#print axioms mode_relation_phase
#print axioms mode_relation_integrand
#print axioms neg_I_cpow_neg
#print axioms oscillatory_gamma
#print axioms abel_oscillatory_gamma_I_mul
#print axioms abel_oscillatory_gamma
#print axioms abel_euler_gamma
#print axioms laplace_cpow_complex
#print axioms planck_from_free_energy
#print axioms thermalEntropy_hasDerivAt
#print axioms freeEnergy_hasDerivAt
#print axioms planck_from_stationarity
#print axioms mode_commutator
#print axioms modeNumber_comm_annih
#print axioms modeNumber_comm_create
#print axioms modeNumber_X_pow_succ
#print axioms mode_vacuum_unique
#print axioms thermalWeight_normalized
#print axioms thermalWeight_mean
#print axioms thermalWeight_succ
#print axioms thermalWeight_mean_eq_planckOccupation
#print axioms zeroPointAbel_mul_sq_tendsto
#print axioms zeroPoint_zeta
#print axioms hadamard_diff
#print axioms hadamard_pointSplit
#print axioms hadamard_leading
#print axioms tendsto_const_div_nhdsGT_zero
#print axioms tendsto_hadamard_pointSplit
#print axioms tendsto_hadamard_leading
#print axioms thermalWightman2d_sub
#print axioms tendsto_thermalWightman2d_sub
#print axioms charge_spectrum
#print axioms winding_homotopy_invariant
#print axioms winding_homotopy_invariant'
#print axioms bekensteinHawkingEntropy_winding
#print axioms entropy_strictMonoOn_nonneg
#print axioms thermoQ_range
#print axioms thermoQ_ensemble_flip
#print axioms horizon_blueshift
#print axioms horizon_no_firewall
#print axioms firewallDensity_tendsto
#print axioms coordinate_divergence_eq_fourth
#print axioms horizon_firewallDensity_le
#print axioms waveOperatorNull_wightman2dFull
#print axioms waveOperatorNull_thermalWightman2dFull
#print axioms wightman2dFull_eq_hadamard
#print axioms thermalWightman2dFull_eq_hadamard
#print axioms tendsto_thermalWightman2d_remainder
#print axioms hadamard4_poleDecomposition
#print axioms hadamard4_doublePole_cancel
#print axioms hadamard4_singlePole_cancel
#print axioms hadamard4_V_coincidence
#print axioms sigma4_gradSq
#print axioms box4Radial_sigma4
#print axioms box4Radial_comp
#print axioms box4Flat_const_div
#print axioms box4Flat_log
#print axioms box4Flat_const_log
#print axioms box4Flat_const_log_ne
#print axioms box4Flat_one_div_add_log
#print axioms box4FlatP_pole
#print axioms box4FlatP_residue
#print axioms box4FlatP_pole_cancel
#print axioms wightman4dFlat_eq_hadamard
#print axioms box4Flat_wightman4d
#print axioms hadamard2d_V_free
#print axioms hadamard4_U_transport_flat
#print axioms box4Curved_zero
#print axioms hadamard4_U_transport_curved
#print axioms U_transport_curved_solution
#print axioms hadamard4_V_coincidence_potential
#print axioms box4Radial_exp
#print axioms box4Flat_exp
#print axioms no_pr_monogamy
#print axioms firewall_dichotomy
#print axioms horizonArea_winding
#print axioms horizon_cells_winding
#print axioms bekensteinHawkingEntropy_quarter_cells
#print axioms horizonMicrostates_unique
#print axioms bekensteinHawkingEntropy_eq_log_microstates
#print axioms freeEnergyQuartic_hessian
#print axioms thermoQ_quartic_extrema
#print axioms quartic_degree_broken
#print axioms kerrMass_deriv_S
#print axioms kerrTemperature_eq_zero_iff
#print axioms kerrTemperature_pos_iff
#print axioms amps_bell_diag
#print axioms amps_bell_offdiag
#print axioms amps_monogamy
#print axioms amps_firewall
#print axioms sum_odd_eq_sq
#print axioms entropy_density_from_first_law
#print axioms entropy_eq_area
#print axioms horizonMicrostates_mul_spacing
#print axioms horizonMicrostates_prod
#print axioms horizonMicrostates_log_eq_modes



/-! ### Audit: van Vleck determinant, all-order Hadamard, collapse modes -/
#print axioms vanVleck_transport_radial
#print axioms hadamard_transport_of_vanVleck
#print axioms hadamard_transport_radial
#print axioms hadamardV_rec
#print axioms hadamardU_rec
#print axioms hadamardPolyU_coeff_zero
#print axioms hadamardPolyV_coeff_zero
#print axioms hadamard_allOrders_dvd
#print axioms box4FlatP_hadamardW
#print axioms hadamardW_residual
#print axioms dustF_ode
#print axioms dustG_ode
#print axioms dust_wronskian
#print axioms dustF_comp_ode
#print axioms dustG_comp_ode
#print axioms dust_modes_linear_independent
#print axioms euclidean_mode_frequency
#print axioms euclidean_mode_action
#print axioms horizon_mode_action
#print axioms per_mode_entropy_eq_two_polarizations
#print axioms amps_bell_diag_mode
#print axioms amps_bell_offdiag_mode
#print axioms amps_monogamy_mode
#print axioms amps_firewall_mode



/-! ### Audit: general-metric van Vleck and Hadamard transport -/
#print axioms pderiv_normalSigma
#print axioms covDiv_normalDelta
#print axioms normalDelta_transport
#print axioms hadamard_transport_general
#print axioms summable_cross
#print axioms summable_sub_normSq
#print axioms amps_bell_diagI
#print axioms amps_bell_offdiagI
#print axioms amps_diag_eqI
#print axioms amps_monogamy_continuum
#print axioms hawkingTemperature_eq_inv_entropy_deriv
#print axioms horizon_smarr
#print axioms euclideanAction_eq_entropy
#print axioms horizon_partition_eq_inv_microstates



/-! ### Audit: solvable Vaidya modes and dust k=0 limit -/
#print axioms vaidyaPotential_selfSimilar
#print axioms vaidya_separable_mode
#print axioms vaidya_power_potential_mode
#print axioms selfSimilarVaidyaC_potential
#print axioms vaidya_horizon_potential
#print axioms euler_eta_sq_dust_k0
#print axioms euler_eta_inv_dust_k0
#print axioms kerrU_deriv_S
#print axioms kerrU_deriv_J
#print axioms kerrU_deriv2_SS
#print axioms kerrU_deriv2_JJ
#print axioms kerrU_deriv2_SJ
#print axioms kerrMass_deriv_J
#print axioms two_mul_mass_mul_temp
#print axioms kerrMass_second_S
#print axioms kerrMass_second_J
#print axioms kerrMass_mixed
#print axioms kerr_hessian_det



/-! ### Audit: Vaidya wave operator from the metric -/
#print axioms efBox_eq



/-! ### Audit: double-null Vaidya Laplacian -/
#print axioms dnBox_eq
#print axioms card_horizonMode
#print axioms card_polarizedMode
#print axioms horizon_total_action
#print axioms horizon_total_action_eq_log_microstates
#print axioms amps_purification_continuum
#print axioms shell_multiplicity_forced
#print axioms shell_multiplicity_area
#print axioms matsubara_lowest
#print axioms matsubara_lowest_eq
#print axioms horizon_fluctuation_count
#print axioms occupation_forced
#print axioms rhoBR_pure_of_factor
#print axioms normSq_sub_mul
#print axioms rank_one_factor_fin
#print axioms hh_occupation_lt_one
end Wavetime
