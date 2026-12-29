import WavetimeBHNovel.Part01

namespace Wavetime
open Real intervalIntegral MeasureTheory Filter Topology

/-! ## 1. Healing profile and the logarithmic gradient energy -/
/-- The derivative of the floored profile. -/
theorem tickProfile_hasDerivAt (uc ξ r : ℝ) (hξ : 0 < ξ) (huc : 0 < uc) :
    HasDerivAt (tickProfile uc ξ)
      (r * ξ ^ 2 * (1 - uc ^ 2) / (tickProfile uc ξ r * (ξ ^ 2 + r ^ 2) ^ 2)) r := by
  have hnum : HasDerivAt (fun r => uc ^ 2 * ξ ^ 2 + r ^ 2) (2 * r) r := by
    have := (hasDerivAt_pow 2 r).const_add (uc ^ 2 * ξ ^ 2)
    simpa [mul_comm] using this
  have hden : HasDerivAt (fun r => ξ ^ 2 + r ^ 2) (2 * r) r := by
    have := (hasDerivAt_pow 2 r).const_add (ξ ^ 2)
    simpa using this
  have hdenpos : 0 < ξ ^ 2 + r ^ 2 := by positivity
  have hf : HasDerivAt (fun r => (uc ^ 2 * ξ ^ 2 + r ^ 2) / (ξ ^ 2 + r ^ 2))
      (2 * r * ξ ^ 2 * (1 - uc ^ 2) / (ξ ^ 2 + r ^ 2) ^ 2) r := by
    have h := hnum.div hden hdenpos.ne'
    convert h using 1
    field_simp
    ring
  have hfpos : 0 < (uc ^ 2 * ξ ^ 2 + r ^ 2) / (ξ ^ 2 + r ^ 2) := by positivity
  have h := hf.sqrt hfpos.ne'
  convert h using 1
  · rfl
  · rw [tickProfile]
    field_simp
/-- **No divergence of the tick gradient.** With the tick floor and the finite
core size, the derivative of the tick profile is bounded by
`(1-u_c²)/(u_c ξ)`: the Wavetime analogue of "no curvature singularity" at the
core. The bound is finite for every `r`, including `r = 0`. -/
theorem no_tick_gradient_divergence (uc ξ r : ℝ) (hξ : 0 < ξ) (huc : 0 < uc) (huc1 : uc ≤ 1)
    (hr : 0 ≤ r) : |deriv (tickProfile uc ξ) r| ≤ (1 - uc ^ 2) / (uc * ξ) := by
  rw [(tickProfile_hasDerivAt uc ξ r hξ huc).deriv]
  have hfloor : uc ≤ tickProfile uc ξ r := tickProfile_floor uc ξ r hξ huc.le huc1 hr
  have hu : 0 < tickProfile uc ξ r := tickProfile_pos uc ξ r hξ huc
  have hnum : 0 ≤ r * ξ ^ 2 * (1 - uc ^ 2) := by
    have : 0 ≤ 1 - uc ^ 2 := by nlinarith
    positivity
  have hden : 0 < tickProfile uc ξ r * (ξ ^ 2 + r ^ 2) ^ 2 := by positivity
  rw [abs_of_nonneg (div_nonneg hnum hden.le)]
  calc r * ξ ^ 2 * (1 - uc ^ 2) / (tickProfile uc ξ r * (ξ ^ 2 + r ^ 2) ^ 2)
      ≤ r * ξ ^ 2 * (1 - uc ^ 2) / (uc * (ξ ^ 2 + r ^ 2) ^ 2) := by
        apply div_le_div_of_nonneg_left hnum
        · positivity
        · gcongr
    _ = (ξ ^ 2 * (1 - uc ^ 2) / uc) * (r / (ξ ^ 2 + r ^ 2) ^ 2) := by
        field_simp
    _ ≤ (ξ ^ 2 * (1 - uc ^ 2) / uc) * (1 / ξ ^ 3) := by
        apply mul_le_mul_of_nonneg_left (r_div_sq_add_sq_le ξ r hξ hr)
        have h1 : 0 ≤ 1 - uc ^ 2 := by nlinarith
        positivity
    _ = (1 - uc ^ 2) / (uc * ξ) := by
        field_simp

/-! ## 3. Logarithmic correction to the mass and entropy spectra -/
/-- Defect energy as the linear Planck term plus the vortex log correction. -/
noncomputable def defectEnergy (N mP lam L : ℝ) : ℝ := N * mP + lam * N ^ 2 * L
/-- Entropy of the defect, `S = 4π (E/m_P)²`, the Wavetime area law written in
terms of the defect energy. -/
noncomputable def defectEntropy (N mP lam L : ℝ) : ℝ :=
  4 * Real.pi * (defectEnergy N mP lam L / mP) ^ 2

/-- **Entropy log correction.** Expanding `S = 4π(E/m_P)²` for
`E = N m_P + λN²L` gives the quadratic spectrum `4πN²` plus a cubic log term
and a quartic log² term. The coefficient of the cubic term is forced by the
area law, not chosen. -/
theorem entropy_log_correction (N mP lam L : ℝ) (hmP : mP ≠ 0) :
    defectEntropy N mP lam L
      = 4 * Real.pi * N ^ 2 + 8 * Real.pi * (lam / mP) * N ^ 3 * L
        + 4 * Real.pi * (lam / mP) ^ 2 * N ^ 4 * L ^ 2 := by
  unfold defectEntropy defectEnergy
  field_simp
  try ring
/-- **The forced log coefficient.** The first-order relative correction of the
entropy is exactly twice the relative correction of the mass:
`δS/S = 2 δM/M` at the same order. The absolute coefficient in `S` is
`8π(λ/m_P)N³`, fixed by the area law once the mass correction is `λN²L`. -/
theorem logCorrection_coeff (N mP lam L : ℝ) (hmP : mP ≠ 0) (hN : N ≠ 0) :
    (8 * Real.pi * (lam / mP) * N ^ 3 * L) / (4 * Real.pi * N ^ 2)
      = 2 * ((lam / mP) * N ^ 2 * L) / N := by
  field_simp
  try ring

/-! ## 4. Horizon vortex lattice from rotation -/
/-- **Feynman density versus the UV cell.** At extremality the horizon angular
velocity is `Ω_H = c³/(2GM)` with `M = N m_P`. The Feynman vortex density
`n_v = 2Ω_H/κ₀`, with the Wavetime circulation quantum `κ₀ = 4πGm_P/c` and the
UV cell `16πl_P²`, gives `n_v · (16πl_P²) = 4/N`, not `1`: the vortex lattice
is `N/4` times coarser than the entropy cells. -/
theorem vortex_density_eq (G c mP lP N : ℝ) (hG : 0 < G) (hc : 0 < c) (hmP : 0 < mP)
    (hN : N ≠ 0) (hlP : lP / mP = G / c ^ 2) :
    defectDensity (c ^ 3 / (2 * G * (N * mP))) (circulationQuantum G c mP)
      * horizonCellArea lP = 4 / N := by
  unfold defectDensity circulationQuantum horizonCellArea
  rw [show lP = mP * (G / c ^ 2) by rw [← hlP]; field_simp]
  field_simp
  ring
/-- The mismatch is real for every winding except `N = 4`: `4/N ≠ 1`. -/
theorem vortex_density_ne_cell (N : ℝ) (hN : N ≠ 0) (hN4 : N ≠ 4) : 4 / N ≠ 1 := by
  intro h
  have h4 : 4 = N := by
    field_simp at h
    linarith
  exact hN4 h4.symm
/-- The Feynman vortex count on the `N²` UV cells is `4N`: the density is
`4/N` per cell (`vortex_density_eq`). This is the same `4N` as the
two-polarization background-shell count. -/
theorem vortex_count_from_density (G c mP lP N : ℝ) (hG : 0 < G) (hc : 0 < c)
    (hmP : 0 < mP) (hN : N ≠ 0) (hlP : lP / mP = G / c ^ 2) :
    defectDensity (c ^ 3 / (2 * G * (N * mP))) (circulationQuantum G c mP)
        * horizonCellArea lP * N ^ 2 = 4 * N := by
  rw [vortex_density_eq G c mP lP N hG hc hmP hN hlP]
  field_simp

/-! ## 5. Horizon rotation speed and the Landau criterion -/
/-- The Landau critical velocity of a linear (tick) excitation spectrum:
`ε(p)/p = c` for every `p > 0`, so `v_c = c`. -/
theorem landau_critical_linear (c p : ℝ) (hp : 0 < p) : c * p / p = c := by
  field_simp
/-- **The horizon never reaches the Landau speed.** A Kerr horizon rotates at
`Ω_H r_+ = c · a r_+/(r_+²+a²)`, and `a r_+/(r_+²+a²) ≤ 1/2` by
`(r_+-a)² ≥ 0`. So the horizon speed is at most `c/2`, below the Landau
critical velocity `c` of the linear tick spectrum: the Kerr bound is not a
Landau vortex-nucleation transition. -/
theorem kerr_horizon_speed_le (a rp c : ℝ) (ha : 0 ≤ a) (hrp : 0 < rp) (hc : 0 < c) :
    (a * c / (rp ^ 2 + a ^ 2)) * rp ≤ c / 2 := by
  have h : a * rp / (rp ^ 2 + a ^ 2) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (rp - a)]
  calc (a * c / (rp ^ 2 + a ^ 2)) * rp = c * (a * rp / (rp ^ 2 + a ^ 2)) := by ring
    _ ≤ c * (1 / 2) := by gcongr
    _ = c / 2 := by ring
/-- At extremality `Ω_H = c³/(2GM)` and `r_+ = GM/c²`, so the horizon speed is
exactly `c/2`: extremality is the maximum-speed point, still below `c`. -/
theorem extremal_horizon_speed (G M c : ℝ) (hG : G ≠ 0) (hM : M ≠ 0) (hc : c ≠ 0) :
    (c ^ 3 / (2 * G * M)) * (G * M / c ^ 2) = c / 2 := by
  field_simp
  try ring

/-! ## 6. Kelvin spectrum: dimensionless shape and maximum -/
/-- The dimensionless Kelvin shape `F(x) = x² log(1/x)/(4π)`. -/
noncomputable def kelvinF (x : ℝ) : ℝ := (1 / (4 * Real.pi)) * x ^ 2 * Real.log (1 / x)
/-- **Kelvin dimensionless identity.** With `x = kξ`,
`ω ξ²/κ = F(kξ)` where `F(x) = (1/4π) x² log(1/x)`. This is the shape that
transfers; the dimensional prefactor `κ/ξ²` does not.
-/
theorem kelvin_dimensionless (κ k ξ : ℝ) (hκ : κ ≠ 0) (hkξ : k * ξ ≠ 0) :
    ((κ / (4 * Real.pi)) * k ^ 2 * Real.log (1 / (k * ξ))) * ξ ^ 2 / κ
      = kelvinF (k * ξ) := by
  unfold kelvinF
  field_simp
  try ring
/-- **Kelvin maximum.** `F(x) ≤ 1/(8πe)` for every `x > 0`, with equality at
`x = e^{-1/2}` (`kelvinF_exp`). Proof without calculus: `y log(1/y) ≤ 1/e`
for `y > 0`, from `log z ≤ z/e`. The spectrum accumulates at `k → 0` and has a
maximum, unlike a linear tower. -/
theorem kelvinF_le (x : ℝ) (hx : 0 < x) : kelvinF x ≤ 1 / (8 * Real.pi * Real.exp 1) := by
  unfold kelvinF
  set y := x ^ 2 with hy
  have hypos : 0 < y := by positivity
  have hzpos : 0 < 1 / y := by positivity
  have hlog : Real.log (1 / y) ≤ (1 / y) / Real.exp 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < (1 / y) / Real.exp 1 by positivity)
    rw [Real.log_div hzpos.ne' (Real.exp_ne_zero 1), Real.log_exp] at h
    linarith
  have hmul : y * Real.log (1 / y) ≤ y * ((1 / y) / Real.exp 1) :=
    mul_le_mul_of_nonneg_left hlog hypos.le
  have hye : y * ((1 / y) / Real.exp 1) = 1 / Real.exp 1 := by
    field_simp
  have hlogrel : Real.log (1 / x) = (1 / 2) * Real.log (1 / y) := by
    have h : 1 / y = (1 / x) ^ 2 := by rw [hy]; ring
    rw [h, Real.log_pow]
    push_cast
    ring
  rw [hlogrel]
  calc (1 / (4 * Real.pi)) * y * (1 / 2 * Real.log (1 / y))
      = (1 / (8 * Real.pi)) * (y * Real.log (1 / y)) := by ring
    _ ≤ (1 / (8 * Real.pi)) * (1 / Real.exp 1) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [hye] at hmul
        exact hmul
    _ = 1 / (8 * Real.pi * Real.exp 1) := by ring
/-- The maximum is attained at `x = e^{-1/2}`: `F(e^{-1/2}) = 1/(8πe)`. -/
theorem kelvinF_exp : kelvinF (Real.exp (-1 / 2)) = 1 / (8 * Real.pi * Real.exp 1) := by
  unfold kelvinF
  have h1 : Real.exp (-1 / 2) ^ 2 = Real.exp (-1) := by
    rw [pow_two, ← Real.exp_add]
    norm_num
  have h2 : (1:ℝ) / Real.exp (-1 / 2) = Real.exp (1 / 2) := by
    rw [one_div, ← Real.exp_neg]
    norm_num
  have h3 : Real.exp (-1) = (Real.exp 1)⁻¹ := by
    rw [← Real.exp_neg]
  rw [h1, h2, Real.log_exp, h3]
  field_simp
  try norm_num
end Wavetime
