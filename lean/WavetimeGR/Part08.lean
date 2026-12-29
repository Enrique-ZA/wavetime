import WavetimeGR.Part07

/-!
# Strong-Field Isotropic Calibration & Dynamical Origin of the Scalar Mass Gap

Closes Open Problem 1b (exact strong-field calibration bridge) and Open
Problem 2a (dynamical origin of `GappedDispersion` from discrete lattice
pinning and from circulating strand-soliton boost kinematics):

1. **Strong-field isotropic Schwarzschild calibration** (RSSET provenance:
   isotropic Schwarzschild coordinates `r = ρ(1 + M/(2ρ))²`, lapse
   `N(ρ) = (1 - u)/(1 + u)` where `u = M/(2ρ)`):
   * Proves `1 - 2 (M/r) = ((1 - u)/(1 + u))²` identically for `0 ≤ u < 1`.
   * Proves `tick (massCostIsotropic u) = (1 - u)/(1 + u) = tick (massCostGeodesic x)`,
     identifying `massCostGeodesic x` as the exact rational self-energy
     fixed-point law `m = 2 u / (1 - u)` solving `m = 2 u + u · m`, whereas
     the naive linear mass cost `m_lin = x = 2 u / (1 + u)²` drops the
     feedback term `u · m` and diverges from `massCostGeodesic` at `O(u²)`.
2. **Dynamical origin of the scalar mass gap `GappedDispersion`**:
   * **Discrete Klein-Gordon weave** (RSSET provenance: on-site restored
     discrete wave lattice `Δ²_t φ / dt² = c² Δ²_x φ / a² - g² φ`): proves
     an explicit plane wave `sin(k j a - ω n dt)` satisfies the pinned
     discrete weave equation with dispersion
     `(4/dt²) sin²(ω dt/2) = c² (4/a²) sin²(k a/2) + g²`, whose continuum
     limit `(a, dt) → (0, 0)` is identically `GappedDispersion c k g ω`
     (`ω² = c² k² + g²`), while enforcing both the IR mass gap `g² ≤ ω_lat²`
     and the UV Brillouin ceiling `ω_lat² ≤ g² + 4 c² / a²`.
   * **Circulating strand soliton boost** (RSSET provenance: Korobochka,
     *Relativistic Soliton Mechanics*, Zenodo `10.5281/zenodo.18109461`, §7
     Eq. (27)–(29) & §9.1 Eq. (51)): proves that a localized oscillating strand
     with intrinsic rest tick frequency `ω₀ > 0` moving at speed `|v| < c`
     with Lorentz factor `γ = (1 - v²/c²)⁻¹/²` acquires
     `(ω, k) = (γ ω₀, γ ω₀ v / c²)`, which automatically satisfies
     `GappedDispersion c k ω₀ ω` and leaves the Planck-like ratio
     `E / ω = E₀ / ω₀` velocity-invariant.
-/

namespace Wavetime
open Filter Topology

/-! ## 1. Strong-field isotropic Schwarzschild calibration bridge -/

/-- Areal radius `r` as a function of isotropic radius `ρ` and mass
parameter `M` (`G = c = 1`): `r = ρ (1 + M / (2 ρ))²`. -/
noncomputable def isotropicRadius (M ρ : ℝ) : ℝ :=
  ρ * (1 + M / (2 * ρ)) ^ 2

/-- Isotropic compactness parameter `u = M / (2 ρ)`. -/
noncomputable def isotropicCompactness (M ρ : ℝ) : ℝ :=
  M / (2 * ρ)

/-- Exact Schwarzschild lapse in isotropic coordinates:
`N(u) = (1 - u) / (1 + u)`. -/
noncomputable def isotropicLapse (u : ℝ) : ℝ :=
  (1 - u) / (1 + u)

/-- Rational self-energy feedback mass cost in isotropic compactness `u`:
`m_iso(u) = 2 u / (1 - u)`. -/
noncomputable def massCostIsotropic (u : ℝ) : ℝ :=
  2 * u / (1 - u)

/-- The isotropic mass cost satisfies the exact linear self-energy feedback
fixed-point equation `m = 2 u + u · m` (iterating gives the geometric series
`2 u (1 + u + u² + ...)`). -/
theorem massCostIsotropic_fixedPoint {u : ℝ} (hu : u ≠ 1) :
    massCostIsotropic u = 2 * u + u * massCostIsotropic u := by
  unfold massCostIsotropic
  have h1 : 1 - u ≠ 0 := sub_ne_zero.mpr hu.symm
  field_simp [h1]
  ring

/-- In isotropic coordinates (`u = M/(2ρ)`), the areal compactness `x = M/r`
equals `2 u / (1 + u)²`. -/
theorem arealCompactness_eq_of_isotropic {M ρ : ℝ} (hρ : 0 < ρ) :
    M / isotropicRadius M ρ
      = 2 * isotropicCompactness M ρ / (1 + isotropicCompactness M ρ) ^ 2 := by
  unfold isotropicRadius isotropicCompactness
  field_simp [hρ.ne']

/-- For every exterior isotropic compactness `0 ≤ u < 1`, the areal
compactness `x = 2 u / (1 + u)²` lies strictly below the horizon threshold
`1 / 2`. -/
theorem arealCompactness_lt_half {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    2 * u / (1 + u) ^ 2 < 1 / 2 := by
  have hpos : 0 < (1 + u) ^ 2 := by positivity
  rw [div_lt_div_iff₀ hpos (by norm_num : (0 : ℝ) < 2)]
  nlinarith [sq_pos_of_pos (sub_pos.mpr hu1)]

/-- Exact square-free identity linking areal and isotropic Schwarzschild
lapses: `1 - 2 (2 u / (1 + u)²) = ((1 - u) / (1 + u))²`. -/
theorem one_sub_two_areal_eq_isotropicLapse_sq {u : ℝ} (hu : 1 + u ≠ 0) :
    1 - 2 * (2 * u / (1 + u) ^ 2) = isotropicLapse u ^ 2 := by
  unfold isotropicLapse
  field_simp [hu]
  ring

/-- **Exact Strong-Field Calibration Bridge.** On the exterior domain
`0 ≤ u < 1` with `x = 2 u / (1 + u)²`, the Wavetime `tick` evaluated at the
rational self-feedback mass cost `massCostIsotropic u = 2 u / (1 - u)` equals
both the isotropic lapse `(1 - u) / (1 + u)` and the exact Schwarzschild
geodesic tick `tick (massCostGeodesic x) = √(1 - 2 x)`. -/
theorem tick_massCostIsotropic_eq_geodesic {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    tick (massCostIsotropic u) = isotropicLapse u ∧
    tick (massCostIsotropic u) = tick (massCostGeodesic (2 * u / (1 + u) ^ 2)) ∧
    massCostIsotropic u = massCostGeodesic (2 * u / (1 + u) ^ 2) := by
  have h1u : 1 + u ≠ 0 := by linarith
  have h1mu : 1 - u ≠ 0 := by linarith
  have hlapse_pos : 0 < isotropicLapse u := by
    unfold isotropicLapse
    exact div_pos (by linarith) (by linarith)
  have htick_iso : tick (massCostIsotropic u) = isotropicLapse u := by
    unfold tick massCostIsotropic isotropicLapse
    have hsum : 1 + 2 * u / (1 - u) = (1 + u) / (1 - u) := by
      field_simp [h1mu]; ring
    rw [hsum]
    field_simp [h1u, h1mu]
  have hx : 2 * u / (1 + u) ^ 2 < 1 / 2 := arealCompactness_lt_half hu0 hu1
  have hsqrt : Real.sqrt (1 - 2 * (2 * u / (1 + u) ^ 2)) = isotropicLapse u := by
    rw [one_sub_two_areal_eq_isotropicLapse_sq h1u, Real.sqrt_sq hlapse_pos.le]
  have htick_geo : tick (massCostGeodesic (2 * u / (1 + u) ^ 2)) = isotropicLapse u := by
    rw [tick_massCostGeodesic _ hx, hsqrt]
  have hm_eq : massCostIsotropic u = massCostGeodesic (2 * u / (1 + u) ^ 2) := by
    unfold massCostGeodesic
    rw [hsqrt]
    unfold massCostIsotropic isotropicLapse
    field_simp [h1u, h1mu]
    ring
  exact ⟨htick_iso, htick_iso.trans htick_geo.symm, hm_eq⟩

/-- **Exact Strong-Field Split Formula.** The linear calibration `tick x`
exceeds the geodesic/isotropic calibration `tick (massCostIsotropic u)` for
every `0 < u < 1`, by the exact second-order positive gap
`2 u² (3 + u) / ((1 + u) (u² + 4 u + 1))` (strictly `O(u²)` as
`u → 0`). -/
theorem strongField_linear_sub_isotropic {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    tick (2 * u / (1 + u) ^ 2) - tick (massCostIsotropic u)
      = 2 * u ^ 2 * (3 + u) / ((1 + u) * (u ^ 2 + 4 * u + 1)) ∧
    0 < tick (2 * u / (1 + u) ^ 2) - tick (massCostIsotropic u) := by
  have h1u : 1 + u ≠ 0 := by linarith
  have hq : u ^ 2 + 4 * u + 1 ≠ 0 := by positivity
  have hdiff : tick (2 * u / (1 + u) ^ 2) - tick (massCostIsotropic u)
      = 2 * u ^ 2 * (3 + u) / ((1 + u) * (u ^ 2 + 4 * u + 1)) := by
    rw [(tick_massCostIsotropic_eq_geodesic hu0.le hu1).1]
    unfold tick isotropicLapse
    have hsum : 1 + 2 * u / (1 + u) ^ 2 = (u ^ 2 + 4 * u + 1) / (1 + u) ^ 2 := by
      field_simp [h1u]; ring
    rw [hsum]
    field_simp [h1u, hq]
    ring
  refine ⟨hdiff, ?_⟩
  rw [hdiff]
  positivity

/-! ## 2. Dynamical origin of the scalar mass gap (`GappedDispersion`) -/

/-- Exact discrete Klein-Gordon dispersion relation on a 1D weave with spatial
spacing `a`, tick step `dt`, propagation speed `c`, and on-site strand
restoring frequency `g`:
`(4 / dt²) sin²(ω dt / 2) = c² (4 / a²) sin²(k a / 2) + g²`. -/
def DiscreteKGLatticeDispersion (c k g ω a dt : ℝ) : Prop :=
  (4 / dt ^ 2) * Real.sin (ω * dt / 2) ^ 2
    = c ^ 2 * ((4 / a ^ 2) * Real.sin (k * a / 2) ^ 2) + g ^ 2

/-- Elementary trigonometric identity for the discrete second central
difference of a sine wave:
`sin(θ + δ) - 2 sin(θ) + sin(θ - δ) = -4 sin²(δ / 2) sin(θ)`. -/
theorem sin_second_diff_eq (θ δ : ℝ) :
    Real.sin (θ + δ) - 2 * Real.sin θ + Real.sin (θ - δ)
      = -4 * Real.sin (δ / 2) ^ 2 * Real.sin θ := by
  rw [Real.sin_add, Real.sin_sub]
  have hcos : Real.cos δ = 1 - 2 * Real.sin (δ / 2) ^ 2 := by
    have h := Real.cos_two_mul' (δ / 2)
    have h2 : 2 * (δ / 2) = δ := by ring
    rw [h2] at h
    have hsc := Real.sin_sq_add_cos_sq (δ / 2)
    linarith
  rw [hcos]
  ring

/-- **Exact Discrete Klein-Gordon Plane Wave.** A plane wave
`φ(j, n) = sin(k j a - ω n dt)` satisfies the pinned discrete weave equation
`(φ(j, n+1) - 2 φ(j, n) + φ(j, n-1)) / dt² = c² (φ(j+1, n) - 2 φ(j, n) + φ(j-1, n)) / a² - g² φ(j, n)`
whenever `(c, k, g, ω, a, dt)` obeys `DiscreteKGLatticeDispersion`. -/
theorem discreteKG_plane_wave {c k g ω a dt : ℝ}
    (hdisp : DiscreteKGLatticeDispersion c k g ω a dt) (j n : ℤ) :
    let φ : ℤ → ℤ → ℝ := fun j n => Real.sin (k * (j : ℝ) * a - ω * (n : ℝ) * dt)
    (φ j (n + 1) - 2 * φ j n + φ j (n - 1)) / dt ^ 2
      = c ^ 2 * ((φ (j + 1) n - 2 * φ j n + φ (j - 1) n) / a ^ 2) - g ^ 2 * φ j n := by
  intro φ
  set θ : ℝ := k * (j : ℝ) * a - ω * (n : ℝ) * dt
  have ht_plus : k * (j : ℝ) * a - ω * ((n + 1 : ℤ) : ℝ) * dt = θ - ω * dt := by
    push_cast; simp only [θ]; ring
  have ht_minus : k * (j : ℝ) * a - ω * ((n - 1 : ℤ) : ℝ) * dt = θ + ω * dt := by
    push_cast; simp only [θ]; ring
  have hx_plus : k * ((j + 1 : ℤ) : ℝ) * a - ω * (n : ℝ) * dt = θ + k * a := by
    push_cast; simp only [θ]; ring
  have hx_minus : k * ((j - 1 : ℤ) : ℝ) * a - ω * (n : ℝ) * dt = θ - k * a := by
    push_cast; simp only [θ]; ring
  have ht_diff : φ j (n + 1) - 2 * φ j n + φ j (n - 1)
      = -4 * Real.sin (ω * dt / 2) ^ 2 * Real.sin θ := by
    simp only [φ, ht_plus, ht_minus]
    have h := sin_second_diff_eq θ (ω * dt)
    linarith
  have hx_diff : φ (j + 1) n - 2 * φ j n + φ (j - 1) n
      = -4 * Real.sin (k * a / 2) ^ 2 * Real.sin θ := by
    simp only [φ, hx_plus, hx_minus]
    exact sin_second_diff_eq θ (k * a)
  rw [ht_diff, hx_diff]
  change (-4 * Real.sin (ω * dt / 2) ^ 2 * Real.sin θ) / dt ^ 2
      = c ^ 2 * ((-4 * Real.sin (k * a / 2) ^ 2 * Real.sin θ) / a ^ 2) - g ^ 2 * Real.sin θ
  unfold DiscreteKGLatticeDispersion at hdisp
  have hscaled : (4 / dt ^ 2) * Real.sin (ω * dt / 2) ^ 2 * Real.sin θ
      = (c ^ 2 * ((4 / a ^ 2) * Real.sin (k * a / 2) ^ 2) + g ^ 2) * Real.sin θ := by
    rw [hdisp]
  have h1 : (-4 * Real.sin (ω * dt / 2) ^ 2 * Real.sin θ) / dt ^ 2
      = -((4 / dt ^ 2) * Real.sin (ω * dt / 2) ^ 2 * Real.sin θ) := by ring
  have h2 : c ^ 2 * ((-4 * Real.sin (k * a / 2) ^ 2 * Real.sin θ) / a ^ 2) - g ^ 2 * Real.sin θ
      = -((c ^ 2 * ((4 / a ^ 2) * Real.sin (k * a / 2) ^ 2) + g ^ 2) * Real.sin θ) := by ring
  rw [h1, h2, hscaled]

/-- Helper limit: `(4 / h²) sin²(α h / 2) → α²` as `h → 0` (`h ≠ 0`). -/
theorem tendsto_four_div_sq_sin_sq (α : ℝ) :
    Tendsto (fun h : ℝ => (4 / h ^ 2) * Real.sin (α * h / 2) ^ 2) (𝓝[≠] 0) (𝓝 (α ^ 2)) := by
  have hderiv : HasDerivAt (fun h : ℝ => Real.sin (α * h / 2)) (α / 2) 0 := by
    have hin : HasDerivAt (fun h : ℝ => α * h / 2) (α / 2) 0 := by
      have h1 := (hasDerivAt_id (0 : ℝ)).const_mul α
      simpa [mul_one] using h1.div_const 2
    have hcomp : HasDerivAt (Real.sin ∘ fun h : ℝ => α * h / 2)
        (Real.cos (α * (0 : ℝ) / 2) * (α / 2)) 0 :=
      HasDerivAt.comp (0 : ℝ) (Real.hasDerivAt_sin (α * (0 : ℝ) / 2)) hin
    simpa [Function.comp_def, mul_zero, zero_div, Real.cos_zero, one_mul] using hcomp
  have hslope : Tendsto (fun h : ℝ => Real.sin (α * h / 2) / h) (𝓝[≠] 0) (𝓝 (α / 2)) := by
    have hs := hderiv.tendsto_slope_zero
    simpa [smul_eq_mul, div_eq_inv_mul, zero_add, Real.sin_zero, sub_zero] using hs
  have hsq : Tendsto (fun h : ℝ => 4 * (Real.sin (α * h / 2) / h) ^ 2)
      (𝓝[≠] 0) (𝓝 (4 * (α / 2) ^ 2)) :=
    (hslope.pow 2).const_mul 4
  have hsq' : Tendsto (fun h : ℝ => 4 * (Real.sin (α * h / 2) / h) ^ 2)
      (𝓝[≠] 0) (𝓝 (α ^ 2)) := by
    rwa [show (4 * (α / 2) ^ 2 : ℝ) = α ^ 2 by ring] at hsq
  refine hsq'.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  field_simp [hh]

/-- **Continuum Limit of the Discrete Klein-Gordon Lattice Dispersion.**
If `(c, k, g, ω)` satisfies `DiscreteKGLatticeDispersion c k g ω h h` along a
vanishing lattice spacing `h → 0` (`h ≠ 0`), then `(c, k, g, ω)` satisfies the
exact continuum `GappedDispersion c k g ω` (`ω² = c² k² + g²`). -/
theorem discreteKG_continuum_limit {c k g ω : ℝ}
    (hlat : ∀ᶠ h in 𝓝[≠] (0 : ℝ), DiscreteKGLatticeDispersion c k g ω h h) :
    GappedDispersion c k g ω := by
  have hL : Tendsto (fun h : ℝ => (4 / h ^ 2) * Real.sin (ω * h / 2) ^ 2)
      (𝓝[≠] 0) (𝓝 (ω ^ 2)) := tendsto_four_div_sq_sin_sq ω
  have hR : Tendsto (fun h : ℝ => c ^ 2 * ((4 / h ^ 2) * Real.sin (k * h / 2) ^ 2) + g ^ 2)
      (𝓝[≠] 0) (𝓝 (c ^ 2 * k ^ 2 + g ^ 2)) :=
    ((tendsto_four_div_sq_sin_sq k).const_mul (c ^ 2)).add tendsto_const_nhds
  have hL' : Tendsto (fun h : ℝ => c ^ 2 * ((4 / h ^ 2) * Real.sin (k * h / 2) ^ 2) + g ^ 2)
      (𝓝[≠] 0) (𝓝 (ω ^ 2)) :=
    hL.congr' hlat
  exact tendsto_nhds_unique hL' hR

/-- **Simultaneous IR Mass Gap and UV Lattice Band Ceiling.** Every real
propagating mode of the discrete Klein-Gordon weave lies in the bounded
frequency-squared passband `[g², g² + 4 c² / a²]`. -/
theorem discreteKG_band_bounds {c k g ω a dt : ℝ}
    (hdisp : DiscreteKGLatticeDispersion c k g ω a dt) :
    g ^ 2 ≤ (4 / dt ^ 2) * Real.sin (ω * dt / 2) ^ 2 ∧
    (4 / dt ^ 2) * Real.sin (ω * dt / 2) ^ 2 ≤ g ^ 2 + 4 * c ^ 2 / a ^ 2 := by
  rw [hdisp]
  have hsin_nn : 0 ≤ Real.sin (k * a / 2) ^ 2 := sq_nonneg _
  have hsin_le : Real.sin (k * a / 2) ^ 2 ≤ 1 := Real.sin_sq_le_one _
  have hcoef_nn : 0 ≤ c ^ 2 * (4 / a ^ 2) := by positivity
  constructor
  · have : 0 ≤ c ^ 2 * ((4 / a ^ 2) * Real.sin (k * a / 2) ^ 2) := by positivity
    linarith
  · have hmul : c ^ 2 * ((4 / a ^ 2) * Real.sin (k * a / 2) ^ 2)
        ≤ c ^ 2 * ((4 / a ^ 2) * 1) := by
      have : (4 / a ^ 2) * Real.sin (k * a / 2) ^ 2 ≤ (4 / a ^ 2) * 1 :=
        mul_le_mul_of_nonneg_left hsin_le (by positivity)
      exact mul_le_mul_of_nonneg_left this (sq_nonneg c)
    have hrew : c ^ 2 * ((4 / a ^ 2) * 1) = 4 * c ^ 2 / a ^ 2 := by ring
    linarith

/-! ## 3. Circulating strand-soliton boost derivation of `GappedDispersion` -/

/-- Lorentz factor `γ = (1 - v² / c²)⁻¹/²` for subluminal motion `|v| < c`. -/
noncomputable def solitonGamma (v c : ℝ) : ℝ :=
  1 / Real.sqrt (1 - v ^ 2 / c ^ 2)

/-- **Circulating Strand-Soliton Mass Gap** (Korobochka 2025,
`10.5281/zenodo.18109461`, §7 Eq. (27)–(28) & §9.1 Eq. (51)). A localized
oscillating strand knot with intrinsic rest tick frequency `ω₀` moving at
speed `|v| < c` has boosted frequency `ω = γ ω₀` and longitudinal wavenumber
`k = γ ω₀ v / c²`, which automatically obeys `GappedDispersion c k ω₀ ω`
(`ω² = c² k² + ω₀²`) with gap `g = ω₀`. -/
theorem soliton_boost_gappedDispersion {c v ω₀ : ℝ} (hc : 0 < c)
    (hv : |v| < c) :
    let γ := solitonGamma v c
    GappedDispersion c (γ * ω₀ * v / c ^ 2) ω₀ (γ * ω₀) := by
  intro γ
  unfold GappedDispersion
  have hv2 : v ^ 2 < c ^ 2 := by
    have h1 : |v| < |c| := by rwa [abs_of_pos hc]
    exact sq_lt_sq.mpr h1
  have hfac_pos : 0 < 1 - v ^ 2 / c ^ 2 := by
    rw [sub_pos, div_lt_one (by positivity)]
    exact hv2
  have hγ2 : γ ^ 2 = 1 / (1 - v ^ 2 / c ^ 2) := by
    simp only [γ, solitonGamma, one_div, inv_pow, Real.sq_sqrt hfac_pos.le]
  have hne : 1 - v ^ 2 / c ^ 2 ≠ 0 := hfac_pos.ne'
  have hdiff_ne : c ^ 2 - v ^ 2 ≠ 0 := by linarith
  calc (γ * ω₀) ^ 2
      = γ ^ 2 * ω₀ ^ 2 := by ring
    _ = (1 / (1 - v ^ 2 / c ^ 2)) * ω₀ ^ 2 := by rw [hγ2]
    _ = (1 / (1 - v ^ 2 / c ^ 2)) * (v ^ 2 / c ^ 2) * ω₀ ^ 2 + ω₀ ^ 2 := by
        have h1 : 1 - v ^ 2 / c ^ 2 = (c ^ 2 - v ^ 2) / c ^ 2 := by field_simp [hc.ne']
        rw [h1]
        field_simp [hdiff_ne, hc.ne']
        ring
    _ = c ^ 2 * (γ * ω₀ * v / c ^ 2) ^ 2 + ω₀ ^ 2 := by
        have hrew : c ^ 2 * (γ * ω₀ * v / c ^ 2) ^ 2 = γ ^ 2 * (v ^ 2 / c ^ 2) * ω₀ ^ 2 := by
          field_simp [hc.ne']
        rw [hrew, hγ2]

/-- **Velocity-Invariant Action-Frequency Ratio** (Korobochka 2025,
`10.5281/zenodo.18109461`, §7 Eq. (29)). Because rest energy and rest tick
frequency both scale by the same kinematic factor `γ` under motion (`E = γ E₀`,
`ω = γ ω₀`), their ratio `E / ω = E₀ / ω₀` is strictly independent of `v`. -/
theorem soliton_energy_freq_ratio_invariant {c v E₀ ω₀ : ℝ} (hc : 0 < c)
    (hv : |v| < c) (hω₀ : ω₀ ≠ 0) :
    let γ := solitonGamma v c
    (γ * E₀) / (γ * ω₀) = E₀ / ω₀ := by
  intro γ
  have hv2 : v ^ 2 < c ^ 2 := by
    have h1 : |v| < |c| := by rwa [abs_of_pos hc]
    exact sq_lt_sq.mpr h1
  have hfac_pos : 0 < 1 - v ^ 2 / c ^ 2 := by
    rw [sub_pos, div_lt_one (by positivity)]
    exact hv2
  have hγ_ne : γ ≠ 0 := by
    simp only [γ, solitonGamma]
    exact one_div_ne_zero (Real.sqrt_pos.mpr hfac_pos).ne'
  field_simp [hγ_ne, hω₀]

/-! ## 4. Axiom audit -/
#print axioms massCostIsotropic_fixedPoint
#print axioms arealCompactness_eq_of_isotropic
#print axioms arealCompactness_lt_half
#print axioms one_sub_two_areal_eq_isotropicLapse_sq
#print axioms tick_massCostIsotropic_eq_geodesic
#print axioms strongField_linear_sub_isotropic
#print axioms sin_second_diff_eq
#print axioms discreteKG_plane_wave
#print axioms tendsto_four_div_sq_sin_sq
#print axioms discreteKG_continuum_limit
#print axioms discreteKG_band_bounds
#print axioms soliton_boost_gappedDispersion
#print axioms soliton_energy_freq_ratio_invariant
end Wavetime
