import WavetimeGR.Part06

namespace Wavetime
open Filter Topology

/-! ## 1. Gravity: tick gradient and the GR checklist -/
open Matrix
#print axioms dipolePower_eq_zero
#print axioms tick_massCostGeodesic
#print axioms polar_orbit_average
#print axioms polar_orbit_average_lt
#print axioms Vec3.ltField_average_x
#print axioms Vec3.ltField_average_z
#print axioms precession_ratio
#print axioms lt_precession_rad_per_year
#print axioms geo_precession_rad_per_year
#print axioms gpb_ratio_check
#print axioms ltPrecession_kappaFromLT
#print axioms kappa_calibrated
#print axioms geo_prediction_check
#print axioms swirl_curl_scale
#print axioms kappa_not_unique
#print axioms angular_momentum_conservation
#print axioms angular_momentum_split_free
#print axioms kappa_from_conservation
#print axioms scalarPower_not_unique
#print axioms Vec3.cross_perp
#print axioms Vec3.cross_sq
#print axioms deriv_rpow_neg_three_halves
#print axioms deriv_mul_inv_r3
#print axioms half_curl_dipole_z
#print axioms half_curl_dipole_z_orbit
#print axioms half_curl_dipole_z_eq_ltField
#print axioms orbitalPeriod_deriv
#print axioms orbitalPeriod_decay
#print axioms tt_at_z_decompose
#print axioms scalar_vs_tensor_power
#print axioms gr_relative_period_decay
#print axioms total_power_eq
#print axioms total_power_ne_tensor
#print axioms gapped_no_real_wavenumber
#print axioms suppressedTotalPower_eq
#print axioms suppressedTotalPower_close
#print axioms gappedSuppression_lt_one
#print axioms tick_eq_zero_iff
#print axioms tick_floor
#print axioms no_blowup
#print axioms massCost_at_schwarzschild
#print axioms tick_at_schwarzschild_linear
#print axioms tickHorizon_iff
#print axioms integral_inv_sqrt_sq_add_sq
#print axioms shapiroIntegral_eq
#print axioms shapiro_roundtrip
#print axioms comovingDistance_const
#print axioms comovingDistance_hasDerivAt
#print axioms rpow_five_thirds_bounds
#print axioms sqrt_bounds
#print axioms peters_sandwich
#print axioms petersRate_hulseTaylor
#print axioms geodesic_tick_surjective
#print axioms linear_tick_at_geodesic_point
#print axioms strong_field_distinguishes
#print axioms comovingDistance_power
#print axioms comovingDistance_log
#print axioms Vec3.dot_smul_sub_eq_cross_cross
#print axioms Vec3.half_dot_smul_sub_eq
#print axioms Vec3.current_dipole_sum_x
#print axioms curl_dipole_z_eq_ltField
#print axioms curl_dipole_orbit_average
#print axioms half_curl_dipole_orbit_average
#print axioms kappa_one_of_full_curl
#print axioms kappa_eq_two_of_half_curl_matches
#print axioms kappa_one_not_half_curl
end Wavetime
