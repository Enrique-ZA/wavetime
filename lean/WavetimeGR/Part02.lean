import WavetimeGR.Part01

namespace Wavetime
open Filter Topology

/-! ## 1. Gravity: tick gradient and the GR checklist -/
/-- Weak field: `1/(1+x) = 1 - x + x²/(1+x)`. The wavetime clock rate is
`1 - x` to first order, the same first-order term as GR's `sqrt(1-2x)`. -/
theorem weakField_clock (x : ℝ) (hx : -1 < x) :
    1 / (1 + x) = 1 - x + x ^ 2 / (1 + x) := by
  have h : (1 + x) ≠ 0 := by linarith
  field_simp
  ring
/-- The stretch factor is `1/tick = 1 + m`: finite for every finite mass
cost. There is no infinite spaghettification. -/
noncomputable def stretch (m : ℝ) : ℝ := 1 / tick m
theorem stretch_eq (m : ℝ) : stretch m = 1 + m := by
  simp only [stretch, tick]
  field_simp

/-! ## 2. Matter orbits and 3D tick direction -/
/-- A vector in 3D space. -/
structure Vec3 where
  x : ℝ
  y : ℝ
  z : ℝ
namespace Vec3
/-- Dot product. -/
def dot (u v : Vec3) : ℝ := u.x * v.x + u.y * v.y + u.z * v.z
/-- Cross product. -/
def cross (u v : Vec3) : Vec3 :=
  ⟨u.y * v.z - u.z * v.y, u.z * v.x - u.x * v.z, u.x * v.y - u.y * v.x⟩
/-- A spin vector precessing in a swirl does not change length:
`S · (Ω × S) = 0`. -/
theorem dot_cross_self (u v : Vec3) : dot u (cross v u) = 0 := by
  simp [dot, cross]
  ring
/-- 3D curl of a vector field. -/
noncomputable def curl (v : Vec3 → Vec3) (p : Vec3) : Vec3 where
  x := deriv (fun y => (v ⟨p.x, y, p.z⟩).z) p.y - deriv (fun z => (v ⟨p.x, p.y, z⟩).y) p.z
  y := deriv (fun z => (v ⟨p.x, p.y, z⟩).x) p.z - deriv (fun x => (v ⟨x, p.y, p.z⟩).z) p.x
  z := deriv (fun x => (v ⟨x, p.y, p.z⟩).y) p.x - deriv (fun y => (v ⟨p.x, y, p.z⟩).x) p.y
/-- Rotating tick flow about the `z` axis: `v = ω × r`. -/
noncomputable def swirl (ω : ℝ) (p : Vec3) : Vec3 := ⟨-ω * p.y, ω * p.x, 0⟩
/-- Frame-dragging: the curl of the rotating tick flow is twice the angular
velocity. The weave swirls. -/
theorem swirl_curl (ω : ℝ) (p : Vec3) : curl (swirl ω) p = ⟨0, 0, 2 * ω⟩ := by
  simp [curl, swirl]
  ring
/-- The spin rate of a gyroscope carried by the swirl: `dS/dt = Ω × S`. -/
def spinRate (Ω S : Vec3) : Vec3 := cross Ω S
/-- The gyroscope axis rotates without changing length. -/
theorem spin_magnitude_conserved (Ω S : Vec3) : dot S (spinRate Ω S) = 0 := by
  simp [spinRate, dot_cross_self]
end Vec3
/-- Radial polynomial for a static metric with time part `(1+M0u)²` and space
part `1+2γM0u`, where `u = 1/r`, `M0 = GM/c²`, `E2 = E²/c²` and `l2 = ℓ²`. -/
noncomputable def radialP (E2 c2 l2 M0 γ u : ℝ) : ℝ :=
  (1 + 2 * γ * M0 * u) * (E2 * (1 + M0 * u) ^ 2 - c2 - l2 * u ^ 2)
/-- Exact expansion of the radial polynomial. The coefficient of `u³` is
`2γM0(E2M0² − l2)`: it vanishes for a pure tick (γ = 0) and is non-zero once
the space part is included (γ ≠ 0). -/
theorem radialP_expand (E2 c2 l2 M0 γ u : ℝ) :
    radialP E2 c2 l2 M0 γ u
      = (E2 - c2)
        + (2 * E2 * M0 + 2 * γ * M0 * (E2 - c2)) * u
        + (E2 * M0 ^ 2 - l2 + 4 * γ * M0 ^ 2 * E2) * u ^ 2
        + (2 * γ * M0 * (E2 * M0 ^ 2 - l2)) * u ^ 3 := by
  simp [radialP]
  ring
/-- Coefficient of `u³` in the radial equation. -/
noncomputable def u3Coeff (E2 M0 l2 γ : ℝ) : ℝ := 2 * γ * M0 * (E2 * M0 ^ 2 - l2)
theorem u3Coeff_expand (E2 M0 l2 γ : ℝ) :
    u3Coeff E2 M0 l2 γ = 2 * γ * M0 * (E2 * M0 ^ 2 - l2) := rfl
/-- A pure tick has no first-order `u³` term. -/
theorem u3Coeff_zero (E2 M0 l2 : ℝ) : u3Coeff E2 M0 l2 0 = 0 := by
  simp [u3Coeff]
/-- Leading part of the `u³` coefficient: `-2γM0ℓ²`. -/
theorem u3Coeff_leading (E2 M0 l2 γ : ℝ) :
    u3Coeff E2 M0 l2 γ = -2 * γ * M0 * l2 + 2 * γ * M0 ^ 3 * E2 := by
  simp only [u3Coeff]
  ring
/-- Precession per orbit from a `u³` coefficient `C` in the radial equation
(near-circular orbit of radius `r`, central parameter `k = GM`):
`Δφ = -6πC/(k r²)`. -/
noncomputable def precession (C k r : ℝ) : ℝ := -6 * Real.pi * C / (k * r ^ 2)
/-- No `u³` term, no precession. -/
theorem precession_zero (k r : ℝ) : precession 0 k r = 0 := by
  simp [precession]
/-- The GR `u³` coefficient `C = -k h²/c²` with `h² = k r` gives the standard
precession `6πGM/(r c²)` per orbit. -/
theorem precession_gr (k r c : ℝ) (hk : k ≠ 0) (hr : r ≠ 0) (hc : c ≠ 0) :
    precession (-(k * (k * r) / c ^ 2)) k r = 6 * Real.pi * k / (r * c ^ 2) := by
  simp only [precession]
  field_simp
/-- GPS gravitational drift, computed from `G`, `M`, `r` and `c`:
the satellite clock runs faster by about `45.72 μs/day`
(`m = GM/(r c²)`, rest cost 1x). -/
theorem gps_gravitational_drift :
    |(clockRatio (6.6743e-11 * 5.9722e24 / (2.6560e7 * (2.99792458e8) ^ 2))
                 (6.6743e-11 * 5.9722e24 / (6.371e6 * (2.99792458e8) ^ 2)) - 1)
      * 86400 * 10 ^ 6 - 45.72| < 0.1 := by
  norm_num [clockRatio, tick]
/-- Light deflection in radians: with the 2x moving cost,
`α = 4GM/(c²b)`, about `8.49e-6 rad` for a ray grazing the Sun
(`b = 6.957e8 m`). -/
theorem light_deflection_rad :
    |4 * (6.6743e-11 : ℝ) * 1.98892e30 / ((2.99792458e8) ^ 2 * 6.957e8) - 8.49e-6| < 1e-7 := by
  norm_num
/-- The 1x (tick only) deflection is half that. -/
theorem light_deflection_rad_one_x :
    |2 * (6.6743e-11 : ℝ) * 1.98892e30 / ((2.99792458e8) ^ 2 * 6.957e8) - 4.245e-6| < 1e-7 := by
  norm_num
/-- Linear Hubble law: light from a patch whose mass cost differs by
`δm = H d / c` is redshifted by `z = δm/(1+m_obs)`. -/
theorem hubble_linear {m_emit m_obs d c H : ℝ} (hm : -1 < m_emit) (hm' : -1 < m_obs)
    (hδ : m_emit - m_obs = H * d / c) :
    redshift m_emit m_obs = (H * d / c) / (1 + m_obs) := by
  rw [redshift_eq hm hm', ← hδ]
/-- For a vacuum observer the Hubble law is `z = H d / c`. -/
theorem hubble_linear_vacuum {m d c H : ℝ} (hm : -1 < m) (hδ : m = H * d / c) :
    redshift m 0 = H * d / c := by
  rw [redshift_vacuum_observer hm, hδ]
/-- Mercury precession in arcseconds per century, for the space part
`γ = 1` (GR value): the `π` cancels between `6π` and `180/π`. -/
theorem mercury_precession_arcsec :
    |6 * (1.32712440018e20 : ℝ) / (5.7909e10 * (1 - 0.20563 ^ 2) * (2.99792458e8) ^ 2)
      * (100 * 365.25 / 87.969) * 180 * 3600 - 42.98| < 0.5 := by
  norm_num

/-! ## 3. Non-linear cosmology, precession and radiation -/
/-- Exponential tick expansion: if the emitter's Wavetime scale factor is
`exp (H d / c)` times the observer's, then `1 + z = exp (H d / c)`. -/
theorem oneAddRedshift_exp {a_emit a_obs H d c : ℝ} (ha : a_obs ≠ 0)
    (h : a_emit = a_obs * Real.exp (H * d / c)) :
    a_emit / a_obs = Real.exp (H * d / c) := by
  rw [h]
  field_simp
/-- The non-linear redshift for exponential expansion:
`z = exp (H d / c) - 1`. -/
theorem redshift_exp {a_emit a_obs H d c : ℝ} (ha : a_obs ≠ 0)
    (h : a_emit = a_obs * Real.exp (H * d / c)) :
    a_emit / a_obs - 1 = Real.exp (H * d / c) - 1 := by
  rw [oneAddRedshift_exp ha h]
/-- The linear Hubble law is the first-order term: for `|x| ≤ 1`,
`|(exp x - 1) - x| ≤ x²`. -/
theorem exp_hubble_linear {x : ℝ} (hx : |x| ≤ 1) :
    |(Real.exp x - 1) - x| ≤ x ^ 2 :=
  Real.abs_exp_sub_one_sub_id_le hx
/-- Distance-redshift relation: for exponential expansion,
`d = (c / H) log (1 + z)`. -/
theorem distance_of_redshift {H c d z : ℝ} (hH : H ≠ 0) (hc : c ≠ 0)
    (h : Real.exp (H * d / c) = 1 + z) :
    d = c / H * Real.log (1 + z) := by
  have h1 : H * d / c = Real.log (1 + z) := by
    rw [← h, Real.log_exp]
  rw [← h1]
  field_simp
/-- Rotation of a 2D spin vector by angle `θ`. -/
noncomputable def rotate2 (s : ℝ × ℝ) (θ : ℝ) : ℝ × ℝ :=
  (Real.cos θ * s.1 - Real.sin θ * s.2, Real.sin θ * s.1 + Real.cos θ * s.2)
/-- Precession preserves the spin length. -/
theorem rotate2_length (s : ℝ × ℝ) (θ : ℝ) :
    (rotate2 s θ).1 ^ 2 + (rotate2 s θ).2 ^ 2 = s.1 ^ 2 + s.2 ^ 2 := by
  simp only [rotate2]
  nlinarith [Real.sin_sq_add_cos_sq θ]
/-- The rate of precession is the orthogonal rotation: `dS/dθ` is `S` rotated
by 90 degrees. -/
theorem rotate2_deriv (s : ℝ × ℝ) (θ : ℝ) :
    deriv (fun θ => (rotate2 s θ).1) θ = -(rotate2 s θ).2
      ∧ deriv (fun θ => (rotate2 s θ).2) θ = (rotate2 s θ).1 := by
  constructor <;> simp [rotate2, Real.deriv_sin, Real.deriv_cos, mul_comm] <;> ring
/-- Dipole radiation power of a scalar tick charge: proportional to
`(q₁/m₁ - q₂/m₂)²`. -/
noncomputable def dipolePower (q₁ m₁ q₂ m₂ : ℝ) : ℝ := (q₁ / m₁ - q₂ / m₂) ^ 2
theorem dipolePower_nonneg (q₁ m₁ q₂ m₂ : ℝ) : 0 ≤ dipolePower q₁ m₁ q₂ m₂ :=
  sq_nonneg _
/-- Dipole radiation vanishes only when the scalar charge-to-mass ratio is
universal (the scalar equivalence principle). -/
theorem dipolePower_eq_zero {q₁ m₁ q₂ m₂ : ℝ} (_hm₁ : m₁ ≠ 0) (_hm₂ : m₂ ≠ 0) :
    dipolePower q₁ m₁ q₂ m₂ = 0 ↔ q₁ / m₁ = q₂ / m₂ := by
  simp [dipolePower, sub_eq_zero]
/-- The geodesic mass-cost calibration `m = 1/sqrt(1-2x) - 1`, `x = |Φ|/c²`. -/
noncomputable def massCostGeodesic (x : ℝ) : ℝ := 1 / Real.sqrt (1 - 2 * x) - 1
/-- With the geodesic calibration the clock rate is exactly GR's
Schwarzschild time part, `sqrt (1 - 2x)`. -/
theorem tick_massCostGeodesic (x : ℝ) (hx : x < 1 / 2) :
    tick (massCostGeodesic x) = Real.sqrt (1 - 2 * x) := by
  have h : 0 < 1 - 2 * x := by linarith
  have hs : Real.sqrt (1 - 2 * x) ≠ 0 := by positivity
  simp only [tick, massCostGeodesic]
  field_simp
  ring

/-! ## 4. Orbit averages -/
/-- Orbit average of the geometric factor over a polar orbit:
the average of `sin²` over a full period is `1/2`. This is the factor that
turns the raw Lense-Thirring scale into the orbit-averaged precession. -/
theorem polar_orbit_average :
    (∫ φ in (0 : ℝ)..2 * Real.pi, Real.sin φ ^ 2) / (2 * Real.pi) = 1 / 2 := by
  rw [integral_sin_sq]
  simp [Real.sin_two_pi, Real.cos_two_pi]
  field_simp
/-- The same average for the `3cos² - 1` factor of the Lense-Thirring field. -/
theorem polar_orbit_average_lt :
    (∫ φ in (0 : ℝ)..2 * Real.pi, (3 * Real.cos φ ^ 2 - 1)) / (2 * Real.pi) = 1 / 2 := by
  have h : ∀ φ : ℝ, 3 * Real.cos φ ^ 2 - 1 = 2 - 3 * Real.sin φ ^ 2 := by
    intro φ
    nlinarith [Real.sin_sq_add_cos_sq φ]
  simp only [h]
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_sin_sq]
  · simp [Real.sin_two_pi, Real.cos_two_pi]
    field_simp
    ring
  · exact intervalIntegrable_const
  · exact Continuous.intervalIntegrable (by fun_prop) _ _

/-! ## 5. Path C: Lense-Thirring orbit average -/
namespace Vec3
/-- Lense-Thirring precession field (geometric part) for a spin `J` along `z`,
at orbit angle `ψ` in the polar plane: `3(J·r̂)r̂ - J` with
`r̂ = (sin ψ, 0, cos ψ)`. -/
noncomputable def ltField (J ψ : ℝ) : Vec3 :=
  ⟨3 * (J * Real.cos ψ) * Real.sin ψ, 0, 3 * (J * Real.cos ψ) * Real.cos ψ - J⟩
end Vec3
end Wavetime
