import WavetimeGR.Part03

namespace Wavetime
open Filter Topology

/-! ## 1. Gravity: tick gradient and the GR checklist -/
/-- With `K = GJ/c²`, the vorticity is `G/(2c²)` times the Lense-Thirring
field of `Vec3.ltField`. -/
theorem half_curl_dipole_z_eq_ltField (G J c ψ : ℝ) (_hc : c ≠ 0) :
    (G * J / c ^ 2) * (3 * Real.cos ψ ^ 2 - 1) / 2
      = G / (2 * c ^ 2) * (Vec3.ltField J ψ).z := by
  simp only [Vec3.ltField]
  ring

/-! ### 8b. The coefficient of the vector sector: the precession is the full curl

The Lense-Thirring precession of the dipole potential `A = (G/c²)(J×r)/r³` is
the curl of `A`, not half of it. The orbit average of `(∇×A)_z` is exactly
`ltPrecession`, while the orbit average of `½(∇×A)_z` is half of it. The `½` in
`half_curl_dipole_z` is the standard factor between the gravitomagnetic metric
potential and the gyroscope precession; since `A` here is already the
tick-direction potential, it does not appear again in `Ω = ∇×A`.

So `κ = 1` is correct for `Ω = ∇×A`. If the precession were defined as
`½(∇×A)`, the matching value would be `κ = 2`, and `κ = 1` would give half the
measured Lense-Thirring scale. The multipole identity
`Vec3.dot_smul_sub_eq_cross_cross` is the source-normalization core: the first
moment of the mass current is the angular-momentum dipole. -/
namespace Vec3
/-- Extensionality for 3-vectors. -/
@[ext] theorem ext {u v : Vec3} (hx : u.x = v.x) (hy : u.y = v.y) (hz : u.z = v.z) :
    u = v := by
  rcases u with ⟨ux, uy, uz⟩
  rcases v with ⟨vx, vy, vz⟩
  simp_all
/-- Scalar multiplication of a 3-vector. -/
def smul (a : ℝ) (u : Vec3) : Vec3 := ⟨a * u.x, a * u.y, a * u.z⟩
/-- Difference of two 3-vectors. -/
def sub (u v : Vec3) : Vec3 := ⟨u.x - v.x, u.y - v.y, u.z - v.z⟩
/-- **The multipole identity for the angular-momentum current.** The first
moment of a particle's mass current, `(R·x) v - (R·v) x`, is exactly the
angular-momentum dipole `(x × v) × R`. This is the algebraic core of the
dipole expansion of the vector tick potential. -/
theorem dot_smul_sub_eq_cross_cross (x v R : Vec3) :
    sub (smul (dot R x) v) (smul (dot R v) x) = cross (cross x v) R := by
  ext <;> simp [dot, cross, smul, sub] <;> ring
/-- The antisymmetric part of the current first moment is half the
angular-momentum dipole: `½[(R·x)v - (R·v)x] = ½ (x×v)×R`. -/
theorem half_dot_smul_sub_eq (x v R : Vec3) :
    smul (1 / 2) (sub (smul (dot R x) v) (smul (dot R v) x))
      = smul (1 / 2) (cross (cross x v) R) := by
  rw [dot_smul_sub_eq_cross_cross]
/-- **The current-distribution multipole identity, x-component.** For particles
of mass `m a` at `x a` with velocity `v a`, the first moment of the mass
current is the angular-momentum dipole: `∑ m [(R·x)v - (R·v)x] = J × R` with
`J = ∑ m x × v`. The `x`-component is shown; the others are the same
computation. -/
theorem current_dipole_sum_x {ι : Type*} [Fintype ι] (m : ι → ℝ) (x v : ι → Vec3)
    (R : Vec3) :
    (∑ a, m a * (dot R (x a) * (v a).x - dot R (v a) * (x a).x))
      = (∑ a, m a * ((x a).z * (v a).x - (x a).x * (v a).z)) * R.z
        - (∑ a, m a * ((x a).x * (v a).y - (x a).y * (v a).x)) * R.y := by
  simp only [dot]
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  ring
end Vec3
/-- The full `z`-component of the curl of the dipole potential equals
`G/c²` times the Lense-Thirring field component. -/
theorem curl_dipole_z_eq_ltField (G J c ψ : ℝ) :
    (G * J / c ^ 2) * (3 * Real.cos ψ ^ 2 - 1)
      = G / c ^ 2 * (Vec3.ltField J ψ).z := by
  simp only [Vec3.ltField]
  ring
/-- **The precession is the full curl.** The orbit average of `(∇×A)_z` for
`A = (G/c²)(J×r)/r³` is exactly `ltPrecession`. -/
theorem curl_dipole_orbit_average (G J c r : ℝ) :
    (G / c ^ 2) * ((∫ ψ in (0 : ℝ)..2 * Real.pi, (Vec3.ltField J ψ).z) / (2 * Real.pi))
      / r ^ 3 = ltPrecession G J c r := by
  rw [Vec3.ltField_average_z]
  unfold ltPrecession
  ring
/-- **The half-curl is half the precession.** The orbit average of
`½(∇×A)_z` is `½ ltPrecession`, so the `½` of `half_curl_dipole_z` cannot be
combined with `κ = 1` to reproduce the measured Lense-Thirring scale. -/
theorem half_curl_dipole_orbit_average (G J c r : ℝ) :
    (1 / 2) * ((G / c ^ 2)
        * ((∫ ψ in (0 : ℝ)..2 * Real.pi, (Vec3.ltField J ψ).z) / (2 * Real.pi))
        / r ^ 3) = (1 / 2) * ltPrecession G J c r := by
  rw [curl_dipole_orbit_average]
/-- With the full curl, `κ = 1` is exactly the Lense-Thirring scale. -/
theorem kappa_one_of_full_curl {G J c r : ℝ} :
    (1 : ℝ) * ((G / c ^ 2)
        * ((∫ ψ in (0 : ℝ)..2 * Real.pi, (Vec3.ltField J ψ).z) / (2 * Real.pi))
        / r ^ 3) = ltPrecession G J c r := by
  rw [curl_dipole_orbit_average]
  ring
/-- If the precession is taken to be `½(∇×A)`, then `κ = 1` gives only half
the measured scale; the matching value is `κ = 2`. -/
theorem kappa_eq_two_of_half_curl_matches {κ G J c r : ℝ}
    (h : ltPrecession G J c r ≠ 0)
    (hm : κ * ((1 / 2) * ((G / c ^ 2)
        * ((∫ ψ in (0 : ℝ)..2 * Real.pi, (Vec3.ltField J ψ).z) / (2 * Real.pi))
        / r ^ 3)) = ltPrecession G J c r) : κ = 2 := by
  rw [half_curl_dipole_orbit_average] at hm
  have h2 : (κ / 2 - 1) * ltPrecession G J c r = 0 := by linarith
  have h3 : κ / 2 - 1 = 0 := by
    rcases mul_eq_zero.mp h2 with h' | h'
    · exact h'
    · exact absurd h' h
  linarith
/-- `κ = 1` is ruled out for the half-curl convention. -/
theorem kappa_one_not_half_curl {G J c r : ℝ} (h : ltPrecession G J c r ≠ 0) :
    (1 / 2 : ℝ) * ltPrecession G J c r ≠ ltPrecession G J c r := by
  intro heq
  apply h
  linarith

/-! ## 9. Orbit period decay, TT polarizations, quadrupole power -/
/-- Kepler period: `P = 2π R^(3/2) / sqrt (G M)`. -/
noncomputable def orbitalPeriod (G M R : ℝ) : ℝ :=
  2 * Real.pi * R ^ (3 / 2 : ℝ) / Real.sqrt (G * M)
/-- `dP/dR = (3/2) P / R`. -/
theorem orbitalPeriod_deriv (G M R : ℝ) (hR : 0 < R) (hGM : 0 < G * M) :
    HasDerivAt (fun R : ℝ => orbitalPeriod G M R) ((3 / 2) * orbitalPeriod G M R / R) R := by
  unfold orbitalPeriod
  have hs : Real.sqrt (G * M) ≠ 0 := (Real.sqrt_pos.mpr hGM).ne'
  have h1 : HasDerivAt (fun R : ℝ => R ^ (3 / 2 : ℝ)) ((3 / 2) * R ^ (1 / 2 : ℝ)) R := by
    have h := Real.hasDerivAt_rpow_const (x := R) (p := 3 / 2)
      (Or.inr (by norm_num : (1 : ℝ) ≤ 3 / 2))
    have he : (3 / 2 : ℝ) - 1 = 1 / 2 := by norm_num
    rw [he] at h
    exact h
  have h2 : HasDerivAt (fun R : ℝ => 2 * Real.pi * R ^ (3 / 2 : ℝ))
      (2 * Real.pi * ((3 / 2) * R ^ (1 / 2 : ℝ))) R := h1.const_mul (2 * Real.pi)
  have h3 := h2.div_const (Real.sqrt (G * M))
  convert h3 using 1
  have hpow : R ^ (3 / 2 : ℝ) = R * R ^ (1 / 2 : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hR, Real.rpow_one]
  rw [hpow]
  field_simp
/-- If the orbit loses energy (`Ṙ = -2R²P/(GMμ)`), the period decreases at
`Ṗ = -3 P_b R P / (GMμ)`. -/
theorem orbitalPeriod_decay {G M mu P R : ℝ} (hG : 0 < G) (hM : 0 < M)
    (hmu : mu ≠ 0) (hR : 0 < R) :
    HasDerivAt (fun t : ℝ => orbitalPeriod G M (R - t * (2 * R ^ 2 * P / (G * M * mu))))
      (-3 * orbitalPeriod G M R * R * P / (G * M * mu)) 0 := by
  have hGM : 0 < G * M := mul_pos hG hM
  have hRfun : HasDerivAt (fun t : ℝ => R - t * (2 * R ^ 2 * P / (G * M * mu)))
      (-(2 * R ^ 2 * P / (G * M * mu))) 0 := by
    have hmul : HasDerivAt (fun t : ℝ => t * (2 * R ^ 2 * P / (G * M * mu)))
        (1 * (2 * R ^ 2 * P / (G * M * mu))) 0 :=
      (hasDerivAt_id (0 : ℝ)).mul_const (2 * R ^ 2 * P / (G * M * mu))
    simpa only [one_mul] using hmul.const_sub R
  have hP := orbitalPeriod_deriv G M R hR hGM
  have hP' : HasDerivAt (fun R : ℝ => orbitalPeriod G M R)
      ((3 / 2) * orbitalPeriod G M R / R) (R - 0 * (2 * R ^ 2 * P / (G * M * mu))) := by
    simpa only [zero_mul, sub_zero] using hP
  have hcomp : HasDerivAt
      ((fun r : ℝ => orbitalPeriod G M r) ∘ fun t : ℝ => R - t * (2 * R ^ 2 * P / (G * M * mu)))
      (((3 / 2) * orbitalPeriod G M R / R) * (-(2 * R ^ 2 * P / (G * M * mu)))) 0 :=
    HasDerivAt.comp (0 : ℝ) hP' hRfun
  exact hcomp.congr_deriv (by field_simp)

/-! ### TT polarizations -/
open Matrix
/-- The plus polarization. -/
def plus : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, -1, 0; 0, 0, 0]
/-- The cross polarization. -/
def cross : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 1, 0, 0; 0, 0, 0]
/-- A symmetric, traceless, transverse (to `z`) tensor is exactly a
combination of the two polarizations `+` and `×`. -/
theorem tt_at_z_decompose (h : Matrix (Fin 3) (Fin 3) ℝ)
    (hsym : ∀ i j, h i j = h j i)
    (htr : h 0 0 + h 1 1 + h 2 2 = 0)
    (ht : ∀ i, h i 2 = 0) :
    h = h 0 0 • plus + h 0 1 • cross := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [plus, cross] <;>
    linarith [hsym 0 1, hsym 0 2, hsym 1 2, htr, ht 0, ht 1, ht 2]
/-- Scalar quadrupole radiated power. -/
noncomputable def scalarQuadrupolePower (G c Q3 : ℝ) : ℝ := G * Q3 ^ 2 / (30 * c ^ 5)
/-- Tensor (GR) quadrupole radiated power. -/
noncomputable def tensorQuadrupolePower (G c Q3 : ℝ) : ℝ := G * Q3 ^ 2 / (5 * c ^ 5)
/-- A scalar tick wave radiates `1/6` of the tensor power: the Hulse-Taylor
rate would be six times too slow with the tick scalar alone. -/
theorem scalar_vs_tensor_power (G c Q3 : ℝ) :
    scalarQuadrupolePower G c Q3 = tensorQuadrupolePower G c Q3 / 6 := by
  unfold scalarQuadrupolePower tensorQuadrupolePower
  ring

/-! ## 10. Tensor shear and the total quadrupole power -/
/-- Tensor quadrupole power of a circular binary,
`P = (32/5) G⁴ M³ μ² / (c⁵ R⁵)`. -/
noncomputable def binaryTensorPower (G M mu R c : ℝ) : ℝ :=
  (32 / 5) * G ^ 4 * M ^ 3 * mu ^ 2 / (c ^ 5 * R ^ 5)
/-- With the tensor quadrupole, the fractional period decay is
`Ṗ/P = -3RP/(GMμ) = -(96/5) G³M²μ/(c⁵R⁴)`. -/
theorem gr_relative_period_decay {G M mu R c : ℝ} (hG : 0 < G) (hM : 0 < M)
    (hmu : mu ≠ 0) (hR : 0 < R) (hc : c ≠ 0) :
    -3 * R * binaryTensorPower G M mu R c / (G * M * mu)
      = -(96 / 5) * G ^ 3 * M ^ 2 * mu / (c ^ 5 * R ^ 4) := by
  unfold binaryTensorPower
  field_simp
  ring
/-- Tick scalar plus tensor shear: `P_total = (7/6) P_tensor`. -/
noncomputable def totalQuadrupolePower (G c Q3 : ℝ) : ℝ :=
  tensorQuadrupolePower G c Q3 + scalarQuadrupolePower G c Q3
/-- The scalar mode adds `1/6`, so the total is `7/6`, not `1`: the scalar
tick must be suppressed (gapped or decoupled) for the pulsar rate to match. -/
theorem total_power_eq {G c Q3 : ℝ} :
    totalQuadrupolePower G c Q3 = (7 / 6) * tensorQuadrupolePower G c Q3 := by
  unfold totalQuadrupolePower scalarQuadrupolePower tensorQuadrupolePower
  ring
/-- And `7/6 ≠ 1`, so the total is not the GR rate. -/
theorem total_power_ne_tensor {G c Q3 : ℝ} (h : tensorQuadrupolePower G c Q3 ≠ 0) :
    totalQuadrupolePower G c Q3 ≠ tensorQuadrupolePower G c Q3 := by
  rw [total_power_eq]
  intro heq
  apply h
  nlinarith

/-! ## 11. Topological gap of the tick scalar -/
/-- Massive tick dispersion: `ω² = c²k² + g²`, with gap `g`. -/
def GappedDispersion (c k g ω : ℝ) : Prop := ω ^ 2 = c ^ 2 * k ^ 2 + g ^ 2
/-- Below the gap there is no real wavenumber: `k² < 0`. The tick mode is
evanescent and cannot carry quadrupole radiation at orbital frequencies. -/
theorem gapped_not_propagating {c k g ω : ℝ} (h : GappedDispersion c k g ω)
    (hbelow : ω ^ 2 < g ^ 2) : k ^ 2 < 0 := by
  unfold GappedDispersion at h
  have hc2 : 0 ≤ c ^ 2 := sq_nonneg c
  have hk2 : 0 ≤ k ^ 2 := sq_nonneg k
  nlinarith
/-- No real wavenumber exists below the gap. -/
theorem gapped_no_real_wavenumber {c k g ω : ℝ} (h : GappedDispersion c k g ω)
    (hbelow : ω ^ 2 < g ^ 2) : False :=
  absurd (gapped_not_propagating h hbelow) (not_lt.mpr (sq_nonneg k))
end Wavetime
