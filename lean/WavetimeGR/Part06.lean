import WavetimeGR.Part05

namespace Wavetime
open Filter Topology

/-! ## 1. Gravity: tick gradient and the GR checklist -/
open Matrix
/-- PSR B1913+16: the tensor quadrupole rate is `-2.4026e-12`, matching the
measured value. -/
theorem petersRate_hulseTaylor :
    |petersRate 6.6743e-11 2.99792458e8 (1.4398 * 1.98847e30) (1.3886 * 1.98847e30)
      27906.98 0.61713 + 2.4026e-12| < 5e-16 := by
  unfold petersRate
  have hpi1 : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi2 : Real.pi < 3.141593 := Real.pi_lt_d6
  set m1 : ℝ := 1.4398 * 1.98847e30 with hm1
  set m2 : ℝ := 1.3886 * 1.98847e30 with hm2
  have hm1pos : 0 < m1 := by rw [hm1]; norm_num
  have hm2pos : 0 < m2 := by rw [hm2]; norm_num
  set x : ℝ := 2 * Real.pi * 6.6743e-11 * (m1 + m2) / (27906.98 * (2.99792458e8) ^ 3) with hxdef
  have hxpos : 0 < x := by rw [hxdef]; positivity
  have hcoef : (0 : ℝ) < 2 * 6.6743e-11 * (m1 + m2) / (27906.98 * (2.99792458e8) ^ 3) := by
    positivity
  have hxlo : (3.136681e-09 : ℝ) ≤ x := by
    rw [hxdef]
    have hm := mul_lt_mul_of_pos_right hpi1 hcoef
    have he : ((3.141592 : ℝ) * (2 * 6.6743e-11 * (m1 + m2)
        / (27906.98 * (2.99792458e8) ^ 3)) : ℝ) ≥ 3.136681e-09 := by
      rw [hm1, hm2]; norm_num
    have hxeq : 2 * Real.pi * 6.6743e-11 * (m1 + m2) / (27906.98 * (2.99792458e8) ^ 3)
        = Real.pi * (2 * 6.6743e-11 * (m1 + m2) / (27906.98 * (2.99792458e8) ^ 3)) := by
      ring
    rw [hxeq]
    linarith
  have hxhi : x ≤ 3.136683e-09 := by
    rw [hxdef]
    have hm := mul_lt_mul_of_pos_right hpi2 hcoef
    have he : ((3.141593 : ℝ) * (2 * 6.6743e-11 * (m1 + m2)
        / (27906.98 * (2.99792458e8) ^ 3)) : ℝ) ≤ 3.136683e-09 := by
      rw [hm1, hm2]; norm_num
    have hxeq : 2 * Real.pi * 6.6743e-11 * (m1 + m2) / (27906.98 * (2.99792458e8) ^ 3)
        = Real.pi * (2 * 6.6743e-11 * (m1 + m2) / (27906.98 * (2.99792458e8) ^ 3)) := by
      ring
    rw [hxeq]
    linarith
  have hX := rpow_five_thirds_bounds hxpos (by norm_num : (0 : ℝ) ≤ 6.7211e-15)
    (by norm_num : (0 : ℝ) ≤ 6.7215e-15)
    (by
      have h1 : (6.7211e-15 : ℝ) ^ 3 ≤ (3.136681e-09 : ℝ) ^ 5 := by norm_num
      have h2 : (3.136681e-09 : ℝ) ^ 5 ≤ x ^ 5 := pow_le_pow_left₀ (by linarith) hxlo 5
      linarith)
    (by
      have h1 : (3.136683e-09 : ℝ) ^ 5 ≤ (6.7215e-15 : ℝ) ^ 3 := by norm_num
      have h2 : x ^ 5 ≤ (3.136683e-09 : ℝ) ^ 5 := pow_le_pow_left₀ (by linarith) hxhi 5
      linarith)
  have hsq : (0.7868 : ℝ) ≤ Real.sqrt (1 - (0.61713 : ℝ) ^ 2) ∧
      Real.sqrt (1 - (0.61713 : ℝ) ^ 2) ≤ 0.7869 := by
    apply sqrt_bounds <;> norm_num
  have hD : (0.18674 : ℝ) ≤ (1 - (0.61713 : ℝ) ^ 2) ^ (7 / 2 : ℝ) ∧
      (1 - (0.61713 : ℝ) ^ 2) ^ (7 / 2 : ℝ) ≤ 0.18678 := by
    have hpow : (1 - (0.61713 : ℝ) ^ 2) ^ (7 / 2 : ℝ)
        = (1 - (0.61713 : ℝ) ^ 2) ^ 3 * Real.sqrt (1 - (0.61713 : ℝ) ^ 2) := by
      rw [show (7 / 2 : ℝ) = 3 + 1 / 2 by norm_num,
        Real.rpow_add (by norm_num : (0:ℝ) < 1 - ((0.61713 : ℝ)) ^ 2) (3 : ℝ) (1 / 2 : ℝ),
        show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.sqrt_eq_rpow]
    have hx3 : 0 ≤ (1 - (0.61713 : ℝ) ^ 2) ^ 3 := by positivity
    have hm1 := mul_le_mul_of_nonneg_left hsq.1 hx3
    have hm2 := mul_le_mul_of_nonneg_left hsq.2 hx3
    have hlo : (0.18674 : ℝ) ≤ (1 - (0.61713 : ℝ) ^ 2) ^ 3 * 0.7868 := by norm_num
    have hhi : (1 - (0.61713 : ℝ) ^ 2) ^ 3 * 0.7869 ≤ 0.18678 := by norm_num
    rw [hpow]
    constructor
    · linarith [hm2, hlo]
    · linarith [hm2, hhi]
  have hDpos : 0 < (1 - (0.61713 : ℝ) ^ 2) ^ (7 / 2 : ℝ) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hnum : 0 < 1 + 73 * (0.61713 : ℝ) ^ 2 / 24 + 37 * (0.61713 : ℝ) ^ 4 / 96 := by
    norm_num
  have hf1 : (11.8552 : ℝ)
      ≤ (1 + 73 * (0.61713 : ℝ) ^ 2 / 24 + 37 * (0.61713 : ℝ) ^ 4 / 96)
        / (1 - (0.61713 : ℝ) ^ 2) ^ (7 / 2 : ℝ) := by
    rw [le_div_iff₀ hDpos]
    have hprod : (11.8552 : ℝ) * 0.18678 ≤ 1 + 73 * (0.61713 : ℝ) ^ 2 / 24 + 37 * (0.61713 : ℝ) ^ 4 / 96 := by
      norm_num
    have hm := mul_le_mul_of_nonneg_left hD.2 (by norm_num : (0:ℝ) ≤ 11.8552)
    linarith
  have hf2 : (1 + 73 * (0.61713 : ℝ) ^ 2 / 24 + 37 * (0.61713 : ℝ) ^ 4 / 96)
        / (1 - (0.61713 : ℝ) ^ 2) ^ (7 / 2 : ℝ) ≤ 11.8578 := by
    rw [div_le_iff₀ hDpos]
    have hprod : 1 + 73 * (0.61713 : ℝ) ^ 2 / 24 + 37 * (0.61713 : ℝ) ^ 4 / 96
        ≤ (11.8578 : ℝ) * 0.18674 := by
      norm_num
    have hm := mul_le_mul_of_nonneg_left hD.1 (by norm_num : (0:ℝ) ≤ 11.8578)
    linarith
  have hr1 : (0.2499 : ℝ) ≤ m1 * m2 / (m1 + m2) ^ 2 := by
    rw [hm1, hm2]; norm_num
  have hr2 : m1 * m2 / (m1 + m2) ^ 2 ≤ 0.24992 := by
    rw [hm1, hm2]; norm_num
  have hpf1 : (120.6371328 : ℝ) ≤ 192 * Real.pi / 5 := by
    have := mul_lt_mul_of_pos_left hpi1 (by norm_num : (0:ℝ) < 192 / 5)
    nlinarith
  have hpf2 : 192 * Real.pi / 5 ≤ 120.6371712 := by
    have := mul_lt_mul_of_pos_left hpi2 (by norm_num : (0:ℝ) < 192 / 5)
    nlinarith
  have hmain := peters_sandwich (pf := 192 * Real.pi / 5) (X := x ^ (5 / 3 : ℝ))
    (ratio := m1 * m2 / (m1 + m2) ^ 2)
    (f := (1 + 73 * (0.61713 : ℝ) ^ 2 / 24 + 37 * (0.61713 : ℝ) ^ 4 / 96)
      / (1 - (0.61713 : ℝ) ^ 2) ^ (7 / 2 : ℝ))
    hpf1 hpf2 hX.1 hX.2 hr1 hr2 hf1 hf2
  convert hmain using 2
  ring

/-! ## 17. Strong-field calibration -/
/-- Under the geodesic calibration the tick reaches any small value `ε`
before `x = 1/2`: strong-field data can distinguish the calibrations. -/
theorem geodesic_tick_surjective :
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ x : ℝ, x < 1 / 2 ∧ tick (massCostGeodesic x) = ε := by
  intro ε hε hε1
  refine ⟨(1 - ε ^ 2) / 2, by nlinarith, ?_⟩
  rw [tick_massCostGeodesic _ (by nlinarith)]
  have h : 1 - 2 * ((1 - ε ^ 2) / 2) = ε ^ 2 := by ring
  rw [h, Real.sqrt_sq hε.le]
/-- The linear calibration at the same point is `2/(3-ε²) ≥ 2/3`. -/
theorem linear_tick_at_geodesic_point {ε : ℝ} (_hε : 0 ≤ ε) (_hε1 : ε ≤ 1) :
    tick ((1 - ε ^ 2) / 2) = 2 / (3 - ε ^ 2) := by
  rw [tick]
  have h : (1 : ℝ) + (1 - ε ^ 2) / 2 = (3 - ε ^ 2) / 2 := by ring
  rw [h]
  field_simp
/-- The two calibrations differ by more than `0.01` already at `x = 1/10`:
they are indistinguishable at first order but not in the strong field. -/
theorem strong_field_distinguishes :
    |1 / (1 + (1 / 10)) - Real.sqrt (1 - 2 * (1 / 10))| > 0.01 := by
  have hsq : (0.8944 : ℝ) ≤ Real.sqrt (1 - 2 * (1 / 10)) ∧
      Real.sqrt (1 - 2 * (1 / 10)) ≤ 0.8945 := by
    apply sqrt_bounds <;> norm_num
  have hlin : (1 : ℝ) / (1 + 1 / 10) = 10 / 11 := by norm_num
  rw [hlin]
  have hpos : 0 < (10 : ℝ) / 11 - Real.sqrt (1 - 2 * (1 / 10)) := by linarith [hsq.2]
  rw [abs_of_pos hpos]
  linarith [hsq.2]

/-! ## 18. More H(z) models -/
/-- Power-law Hubble parameter `H(z) = H0 (1+z)^k`, `k ≠ 1`:
`d = c/H0 · ((1+z)^(1-k) - 1)/(1-k)`. -/
theorem comovingDistance_power {H0 k c z : ℝ} (_hH0 : H0 ≠ 0) (hz : -1 < z) (hk : k ≠ 1) :
    comovingDistance (fun z => H0 * (1 + z) ^ k) c z
      = c / H0 * (((1 + z) ^ (1 - k) - 1) / (1 - k)) := by
  unfold comovingDistance
  have h1 : Set.EqOn (fun z' => (H0 * (1 + z') ^ k)⁻¹)
      (fun z' => H0⁻¹ * (1 + z') ^ (-k)) (Set.uIcc 0 z) := by
    intro z' hz'
    have hz'pos : 0 ≤ 1 + z' := by
      rw [Set.mem_uIcc] at hz'
      rcases hz' with h | h
      · linarith [h.1]
      · linarith [h.1]
    change (H0 * (1 + z') ^ k)⁻¹ = H0⁻¹ * (1 + z') ^ (-k)
    rw [mul_inv]
    congr 1
    exact (Real.rpow_neg hz'pos k).symm
  rw [intervalIntegral.integral_congr h1]
  rw [intervalIntegral.integral_const_mul]
  have hsub : (∫ z' in (0 : ℝ)..z, (1 + z') ^ (-k)) = ∫ u in (1 : ℝ)..(1 + z), u ^ (-k) := by
    have := intervalIntegral.integral_comp_add_left (a := (0 : ℝ)) (b := z)
      (f := fun u : ℝ => u ^ (-k)) 1
    simpa using this
  rw [hsub]
  have h0 : (0 : ℝ) ∉ Set.uIcc (1 : ℝ) (1 + z) := by
    intro h
    rw [Set.mem_uIcc] at h
    rcases h with h | h
    · linarith [h.1]
    · linarith [h.1]
  have hk1 : -k ≠ -1 := by
    intro h
    apply hk
    linarith
  rw [integral_rpow (Or.inr ⟨hk1, h0⟩)]
  have he : -k + 1 = 1 - k := by ring
  rw [he, Real.one_rpow]
  ring
/-- `H(z) = H0 (1+z)`: `d = c/H0 · log(1+z)`. -/
theorem comovingDistance_log {H0 c z : ℝ} (_hH0 : H0 ≠ 0) (hz : -1 < z) :
    comovingDistance (fun z => H0 * (1 + z)) c z = c / H0 * Real.log (1 + z) := by
  unfold comovingDistance
  have h1 : Set.EqOn (fun z' => (H0 * (1 + z'))⁻¹) (fun z' => H0⁻¹ * (1 + z')⁻¹)
      (Set.uIcc 0 z) := by
    intro z' _
    change (H0 * (1 + z'))⁻¹ = H0⁻¹ * (1 + z')⁻¹
    rw [mul_inv]
  rw [intervalIntegral.integral_congr h1]
  rw [intervalIntegral.integral_const_mul]
  have hsub : (∫ z' in (0 : ℝ)..z, (1 + z')⁻¹) = ∫ u in (1 : ℝ)..(1 + z), u⁻¹ := by
    have := intervalIntegral.integral_comp_add_left (a := (0 : ℝ)) (b := z)
      (f := fun u : ℝ => u⁻¹) 1
    simpa using this
  rw [hsub]
  have h0 : (0 : ℝ) ∉ Set.uIcc (1 : ℝ) (1 + z) := by
    intro h
    rw [Set.mem_uIcc] at h
    rcases h with h | h
    · linarith [h.1]
    · linarith [h.1]
  rw [integral_inv h0, div_one]
  ring

/-! ## 19. Axiom audit

Every theorem in this file depends only on Lean's standard three axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/
#print axioms Knot.equivalence
#print axioms movingCost_light
#print axioms redshift_vacuum_observer
#print axioms shapiroDelay_pos
#print axioms sin_bends_toward_slower_tick
#print axioms finrank_transverse
#print axioms orbit_shrinks
#print axioms aberration
#print axioms rotFlow_curl
#print axioms weakField_clock
#print axioms stretch_eq
#print axioms Vec3.swirl_curl
#print axioms Vec3.spin_magnitude_conserved
#print axioms radialP_expand
#print axioms u3Coeff_zero
#print axioms precession_gr
#print axioms gps_gravitational_drift
#print axioms light_deflection_rad
#print axioms hubble_linear
#print axioms hubble_linear_vacuum
#print axioms mercury_precession_arcsec
#print axioms oneAddRedshift_exp
#print axioms exp_hubble_linear
#print axioms distance_of_redshift
#print axioms rotate2_length
#print axioms rotate2_deriv
end Wavetime
