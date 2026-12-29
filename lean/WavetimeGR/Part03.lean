import WavetimeGR.Part02

namespace Wavetime
open Filter Topology

/-! ## 1. Gravity: tick gradient and the GR checklist -/
namespace Vec3
/-- The transverse component of the Lense-Thirring field averages to zero
over a polar orbit. -/
theorem ltField_average_x (J : ℝ) :
    (∫ ψ in (0 : ℝ)..2 * Real.pi, (ltField J ψ).x) / (2 * Real.pi) = 0 := by
  have h : (∫ ψ in (0 : ℝ)..2 * Real.pi, (ltField J ψ).x)
      = 3 * J * ∫ ψ in (0 : ℝ)..2 * Real.pi, Real.sin ψ * Real.cos ψ := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro ψ _
    simp only [ltField]
    ring
  rw [h, integral_sin_mul_cos₁]
  simp [Real.sin_two_pi, Real.sin_zero]
/-- The component along the spin axis averages to `J/2`: the factor `1/2`
of the Lense-Thirring precession is an orbit average. -/
theorem ltField_average_z (J : ℝ) :
    (∫ ψ in (0 : ℝ)..2 * Real.pi, (ltField J ψ).z) / (2 * Real.pi) = J / 2 := by
  have h : (∫ ψ in (0 : ℝ)..2 * Real.pi, (ltField J ψ).z)
      = 3 * J * (∫ ψ in (0 : ℝ)..2 * Real.pi, Real.cos ψ ^ 2) - J * (2 * Real.pi) := by
    have h1 : (∫ ψ in (0 : ℝ)..2 * Real.pi, (ltField J ψ).z)
        = ∫ ψ in (0 : ℝ)..2 * Real.pi, (3 * J * Real.cos ψ ^ 2 - J) := by
      apply intervalIntegral.integral_congr
      intro ψ _
      simp only [ltField]
      ring
    rw [h1, intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const]
    · ring
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
    · exact intervalIntegrable_const
  rw [h, integral_cos_sq]
  simp [Real.sin_two_pi, Real.cos_two_pi]
  field_simp
  ring
end Vec3
/-- Lense-Thirring precession scale after the polar-orbit average:
`Ω_LT = G J / (2 c² r³)` for the natural normalization `κ = 1`. -/
noncomputable def ltPrecession (G J c r : ℝ) : ℝ := G * J / (2 * c ^ 2 * r ^ 3)
/-- Geodetic precession scale for a circular orbit with space part `γ = 1`:
`Ω_geo = (3/2) G M v / (r² c²)`. -/
noncomputable def geoPrecession (G M v c r : ℝ) : ℝ := (3 / 2) * (G * M * v / (r ^ 2 * c ^ 2))
/-- The ratio of the two precessions is `3 M v r / J`. -/
theorem precession_ratio {G M v c r J : ℝ} (hG : G ≠ 0) (hc : c ≠ 0) (hr : r ≠ 0)
    (hJ : J ≠ 0) :
    geoPrecession G M v c r / ltPrecession G J c r = 3 * M * v * r / J := by
  unfold geoPrecession ltPrecession
  field_simp
/-- The Lense-Thirring scale for the GP-B orbit is `1.98e-7 rad/yr`, within
`10%` of the GR/GP-B value `1.90e-7 rad/yr` (`39.2 mas/yr`). -/
theorem lt_precession_rad_per_year :
    |(6.6743e-11 : ℝ) * 5.85e33 / (2 * (2.99792458e8) ^ 2 * (7.018e6) ^ 3) * 3.15576e7
      - 1.90e-7| < 1e-8 := by
  norm_num
/-- The geodetic scale for the GP-B orbit is `3.212e-5 rad/yr`, within `1%`
of the GR/GP-B value `3.203e-5 rad/yr` (`6606 mas/yr`). -/
theorem geo_precession_rad_per_year :
    |(3 / 2) * (6.6743e-11 : ℝ) * 5.9722e24 * 7536.39 / ((7.018e6) ^ 2 * (2.99792458e8) ^ 2)
      * 3.15576e7 - 3.203e-5| < 1e-6 := by
  norm_num
/-- The ratio `3 M v r / J` is `162`, within `10` of the measured GP-B ratio
`6606.1 / 39.2 = 168.5`. -/
theorem gpb_ratio_check :
    |3 * (5.9722e24 : ℝ) * 7536.39 * 7.018e6 / 5.85e33 - 168.5| < 10 := by
  norm_num

/-! ## 6. Path B and Path A: κ calibration and non-uniqueness -/
/-- `κ` calibrated from the measured Lense-Thirring precession. -/
noncomputable def kappaFromLT (G J c r Ω_meas : ℝ) : ℝ := Ω_meas / ltPrecession G J c r
/-- The calibrated `κ` reproduces the measured Lense-Thirring precession. -/
theorem ltPrecession_kappaFromLT {G J c r Ω : ℝ} (h : ltPrecession G J c r ≠ 0) :
    kappaFromLT G J c r Ω * ltPrecession G J c r = Ω := by
  unfold kappaFromLT
  field_simp
/-- The geodetic prediction has no `κ` in it at all. -/
theorem geoPrecession_no_kappa (G M v c r : ℝ) :
    geoPrecession G M v c r = (3 / 2) * (G * M * v / (r ^ 2 * c ^ 2)) := rfl
/-- Calibrating `κ` from the measured Lense-Thirring value gives
`κ ≈ 0.958`. -/
theorem kappa_calibrated :
    |(1.9004696299493808e-7 : ℝ) / 1.9831431476319552e-7 - 0.9583| < 0.001 := by
  norm_num
/-- The geodetic prediction is `3.212e-5 rad/yr`, `1e-6` from the GP-B value
`3.203e-5 rad/yr`. -/
theorem geo_prediction_check :
    |(3.212406609716091e-5 : ℝ) - 3.202727658777705e-5| < 1e-6 := by
  norm_num
/-- Any swirl amplitude is compatible with the kinematic pillar:
`curl (κ ω × r) = 2κω`. Nothing in the pillars fixes `κ`. -/
theorem swirl_curl_scale (κ ω : ℝ) (p : Vec3) :
    Vec3.curl (fun p => ⟨-κ * ω * p.y, κ * ω * p.x, 0⟩) p = ⟨0, 0, 2 * κ * ω⟩ := by
  simp [Vec3.curl]
  ring
/-- The precession depends on `κ`, so the pillars alone do not select a unique
prediction. -/
theorem kappa_not_unique :
    (1 : ℝ) * ltPrecession 1 1 1 1 ≠ 2 * ltPrecession 1 1 1 1 := by
  unfold ltPrecession
  norm_num

/-! ## 7. Angular momentum and radiation coupling -/
/-- Total angular momentum of knot plus weave. -/
def totalAngularMomentum (Jk Jf : ℝ) : ℝ := Jk + Jf
/-- Conservation of total angular momentum: the knot's spin-down equals the
weave's spin-up. -/
theorem angular_momentum_conservation {Jk Jf : ℝ → ℝ} {t Jk' Jf' : ℝ}
    (hk : HasDerivAt Jk Jk' t) (hf : HasDerivAt Jf Jf' t)
    (h : HasDerivAt (Jk + Jf) 0 t) : Jk' + Jf' = 0 := by
  have h' : HasDerivAt (Jk + Jf) (Jk' + Jf') t := hk.add hf
  have := h.unique h'
  linarith
/-- Conservation does not fix the amplitude: any weave angular momentum can
be balanced by a knot angular momentum. -/
theorem angular_momentum_split_free (C Jf : ℝ) :
    ∃ Jk, totalAngularMomentum Jk Jf = C :=
  ⟨C - Jf, by simp [totalAngularMomentum]⟩
/-- Angular momentum of the swirl if it is linear in the amplitude with an
unknown normalization `a`: `a κ`. Conservation fixes only `κ = -Jk/a`. -/
theorem kappa_from_conservation (a Jk : ℝ) (ha : a ≠ 0) :
    ∃ κ, Jk + a * κ = 0 :=
  ⟨-Jk / a, by field_simp; ring⟩
/-- Scalar quadrupole power with coupling `g`: `P = g² P₀`. The coupling is
not fixed by the pillars. -/
noncomputable def scalarPower (g P₀ : ℝ) : ℝ := g ^ 2 * P₀
theorem scalarPower_not_unique {P₀ : ℝ} (hP : P₀ ≠ 0) :
    scalarPower 1 P₀ ≠ scalarPower 2 P₀ := by
  simp only [scalarPower, one_pow]
  intro h
  apply hP
  nlinarith

/-! ## 8. Gravity extension principle: the vector tick potential -/
namespace Vec3
/-- The dipole tick-direction potential of the gravity extension principle:
`A = (G/c²)(J × r)/|r|³`. -/
noncomputable def dipolePotential (G c : ℝ) (J p : Vec3) : Vec3 :=
  let r3 := Real.sqrt (dot p p) ^ 3
  ⟨G / c ^ 2 * (cross J p).x / r3, G / c ^ 2 * (cross J p).y / r3,
    G / c ^ 2 * (cross J p).z / r3⟩
/-- The potential is perpendicular to the radius: `(J × r) · r = 0`. -/
theorem cross_perp (u v : Vec3) : dot (cross u v) v = 0 := by
  simp [dot, cross]
  ring
/-- Lagrange identity: `|u × v|² = |u|²|v|² - (u·v)²`. -/
theorem cross_sq (u v : Vec3) :
    dot (cross u v) (cross u v) = dot u u * dot v v - dot u v ^ 2 := by
  simp [dot, cross]
  ring
end Vec3
theorem deriv_rpow_neg_three_halves (b x : ℝ) (h : 0 < x ^ 2 + b) :
    deriv (fun x : ℝ => (x ^ 2 + b) ^ (-3 / 2 : ℝ)) x
      = -3 * x * (x ^ 2 + b) ^ (-5 / 2 : ℝ) := by
  rw [deriv_rpow_const (f := fun x : ℝ => x ^ 2 + b) (p := -3 / 2) (x := x)
    (by fun_prop) (Or.inl h.ne')]
  rw [deriv_add_const, deriv_pow_field]
  have he : (-3 / 2 : ℝ) - 1 = -5 / 2 := by norm_num
  rw [he]
  ring
theorem differentiableAt_mul_inv_r3 (b x : ℝ) (h : 0 < x ^ 2 + b) :
    DifferentiableAt ℝ (fun s : ℝ => s * (s ^ 2 + b) ^ (-3 / 2 : ℝ)) x := by
  apply DifferentiableAt.mul
  · exact differentiableAt_id
  · apply DifferentiableAt.rpow
    · fun_prop
    · fun_prop
    · exact h.ne'
theorem deriv_mul_inv_r3 (b x : ℝ) (h : 0 < x ^ 2 + b) :
    deriv (fun s : ℝ => s * (s ^ 2 + b) ^ (-3 / 2 : ℝ)) x
      = (x ^ 2 + b) ^ (-3 / 2 : ℝ) - 3 * x ^ 2 * (x ^ 2 + b) ^ (-5 / 2 : ℝ) := by
  have hd : DifferentiableAt ℝ (fun s : ℝ => (s ^ 2 + b) ^ (-3 / 2 : ℝ)) x := by
    apply DifferentiableAt.rpow
    · fun_prop
    · fun_prop
    · exact h.ne'
  rw [show (fun s : ℝ => s * (s ^ 2 + b) ^ (-3 / 2 : ℝ))
      = (fun s : ℝ => s) * (fun s : ℝ => (s ^ 2 + b) ^ (-3 / 2 : ℝ)) from rfl]
  rw [deriv_mul (by fun_prop) hd]
  rw [deriv_id'']
  simp only [one_mul]
  rw [deriv_rpow_neg_three_halves b x h]
  ring
theorem half_curl_dipole_z (K x y z : ℝ) (h : 0 < x ^ 2 + y ^ 2 + z ^ 2) :
    (1 / 2) * (deriv (fun s : ℝ => K * s * (s ^ 2 + (y ^ 2 + z ^ 2)) ^ (-3 / 2 : ℝ)) x
      - deriv (fun s : ℝ => -K * s * (s ^ 2 + (x ^ 2 + z ^ 2)) ^ (-3 / 2 : ℝ)) y)
      = K * (3 * z ^ 2 - (x ^ 2 + y ^ 2 + z ^ 2)) * ((x ^ 2 + y ^ 2 + z ^ 2) ^ (-5 / 2 : ℝ)) / 2 := by
  have hx : deriv (fun s : ℝ => K * s * (s ^ 2 + (y ^ 2 + z ^ 2)) ^ (-3 / 2 : ℝ)) x
      = K * ((x ^ 2 + (y ^ 2 + z ^ 2)) ^ (-3 / 2 : ℝ)
        - 3 * x ^ 2 * (x ^ 2 + (y ^ 2 + z ^ 2)) ^ (-5 / 2 : ℝ)) := by
    rw [show (fun s : ℝ => K * s * (s ^ 2 + (y ^ 2 + z ^ 2)) ^ (-3 / 2 : ℝ))
        = fun s => K * (s * (s ^ 2 + (y ^ 2 + z ^ 2)) ^ (-3 / 2 : ℝ)) by
      funext s; ring]
    rw [deriv_const_mul K (differentiableAt_mul_inv_r3 (y ^ 2 + z ^ 2) x (by nlinarith [h]))]
    rw [deriv_mul_inv_r3 (y ^ 2 + z ^ 2) x (by nlinarith [h])]
  have hy : deriv (fun s : ℝ => -K * s * (s ^ 2 + (x ^ 2 + z ^ 2)) ^ (-3 / 2 : ℝ)) y
      = -K * ((y ^ 2 + (x ^ 2 + z ^ 2)) ^ (-3 / 2 : ℝ)
        - 3 * y ^ 2 * (y ^ 2 + (x ^ 2 + z ^ 2)) ^ (-5 / 2 : ℝ)) := by
    rw [show (fun s : ℝ => -K * s * (s ^ 2 + (x ^ 2 + z ^ 2)) ^ (-3 / 2 : ℝ))
        = fun s => -K * (s * (s ^ 2 + (x ^ 2 + z ^ 2)) ^ (-3 / 2 : ℝ)) by
      funext s; ring]
    rw [deriv_const_mul (-K) (differentiableAt_mul_inv_r3 (x ^ 2 + z ^ 2) y (by nlinarith [h]))]
    rw [deriv_mul_inv_r3 (x ^ 2 + z ^ 2) y (by nlinarith [h])]
  rw [hx, hy]
  have hq : 0 < x ^ 2 + y ^ 2 + z ^ 2 := h
  have hq' : x ^ 2 + (y ^ 2 + z ^ 2) = x ^ 2 + y ^ 2 + z ^ 2 := by ring
  have hq'' : y ^ 2 + (x ^ 2 + z ^ 2) = x ^ 2 + y ^ 2 + z ^ 2 := by ring
  rw [hq', hq'']
  have h3 : (x ^ 2 + y ^ 2 + z ^ 2) * (x ^ 2 + y ^ 2 + z ^ 2) ^ (-5 / 2 : ℝ)
      = (x ^ 2 + y ^ 2 + z ^ 2) ^ (-3 / 2 : ℝ) := by
    calc (x ^ 2 + y ^ 2 + z ^ 2) * (x ^ 2 + y ^ 2 + z ^ 2) ^ (-5 / 2 : ℝ)
        = (x ^ 2 + y ^ 2 + z ^ 2) ^ (1 : ℝ) * (x ^ 2 + y ^ 2 + z ^ 2) ^ (-5 / 2 : ℝ) := by
          rw [Real.rpow_one]
      _ = (x ^ 2 + y ^ 2 + z ^ 2) ^ ((1 : ℝ) + -5 / 2) := by rw [Real.rpow_add hq]
      _ = (x ^ 2 + y ^ 2 + z ^ 2) ^ (-3 / 2 : ℝ) := by norm_num
  rw [← h3]
  ring
/-- At the orbit `r = 1`, the right-hand side is `K(3cos²ψ - 1)/2`. -/
theorem half_curl_dipole_z_orbit (K ψ : ℝ) :
    K * (3 * Real.cos ψ ^ 2 - (Real.sin ψ ^ 2 + Real.cos ψ ^ 2))
      * ((Real.sin ψ ^ 2 + Real.cos ψ ^ 2) ^ (-5 / 2 : ℝ)) / 2
      = K * (3 * Real.cos ψ ^ 2 - 1) / 2 := by
  rw [Real.sin_sq_add_cos_sq]
  norm_num
end Wavetime
