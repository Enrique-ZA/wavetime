import WavetimeBH.Part32

/-!
# Spherical-Harmonic Reduced-Wavelength Cutoff & Exact Single-Null Ingoing Vaidya Matching

Closes Open Problem 2b (spherical-harmonic mode-area reduction and exact
`4 π²` distinction between reduced-wavelength and circumferential-Nyquist
cutoffs on `S²`) and Open Problem 3 (exact single-null ingoing Vaidya `m(v)`
matching):

1. **Spherical-Harmonic Mode-Area Reduction of `HorizonUVRegulator`** (RSSET
   provenance: band-limited spherical harmonics `Y_{lm}` on `S²` with
   `0 ≤ l < L`, dimension `∑_{l < L} (2 l + 1) = L²`, average surface area per
   degree of freedom `ΔA = 4 π R² / L²`; Driscoll & Healy 1994):
   * Defines `nyquistWavelength a = 2 * a` and
     `sphereModeArea R L = 4 π R² / ∑_{l < L} (2 l + 1)`.
   * Proves `sphereModeArea_eq_of_nyquist`: imposing the **reduced-wavelength**
     radial cutoff `R / L = 2 a` (corresponding to wavenumber `k_max = 1/(2a)`
     and great-circle wavelength `λ_min = 2 π (R / L) = 4 π a`) yields
     `sphereModeArea R L = 16 π a² = horizonCellArea a`, independent of `L`.
   * Proves `sphereModeArea_circumferential_ne_cellArea`: by contrast,
     imposing a literal circumferential Nyquist wavelength `2 π R / L = 2 a`
     (with `a > 0`) yields `ΔA = 4 a² / π = horizonCellArea a / (4 π²) ≠ horizonCellArea a`,
     quantifying the exact `4 π²` distinction between reduced-wavelength
     (`k_max = 1/(2 l_P)`) and great-circle (`λ_min = 2 l_P`) cutoffs on `S²`.
   * Proves `schwarzschildRadius_div_nyquist` and
     `sphereModeArea_horizon_eq_cellArea`: for a Schwarzschild horizon of
     Planck-mass index `N` (`M = N m_P`, `r_S = 2 N l_P`), the reduced-wavelength
     radial cutoff `r_S / L = 2 l_P` fixes `L = N`, mode count `N²`, and cell
     area `16 π l_P²`, constructing `nyquistHorizonUVRegulator : HorizonUVRegulator`.
2. **Exact Single-Null Ingoing Vaidya `m(v)` Matching** (RSSET provenance:
   ingoing Vaidya metric `ds² = -(1 - 2 m(v)/r) dv² + 2 dv dr + r² dΩ²`,
   `r`-weighted massless scalar reduction `φ = ψ/r`, self-similar accretion
   `m(v) = λ v` with critical threshold `λ = 1/16`, and exact closed-form
   scale-invariant solution at `λ = 1/18`):
   * Proves `vaidya_apparentHorizon_iff` (`f(v, r) = 0 ↔ r = 2 m(v)`) and
     `vaidya_outgoing_null_slope` (trapping inside `r < 2 m(v)`).
   * Proves `efBox_div_r` (exact `r`-weighted reduction of `efBox f (ψ / r)`
     for arbitrary smooth `f(v, r)`) and `efBox_vaidya_div_r` (exact
     single-null ingoing Vaidya `r`-weighted wave equation with curvature
     potential `2 m(v) / r³` for any `m(v)`).
   * Proves `selfSimilarVaidya_horizon_poly_roots_iff`: for self-similar
     accretion `m(v) = λ v`, the homothetic null-ray quadratic
     `2 Z² - Z + 2 λ = 0` admits real horizon rays `Z_±` iff `λ ≤ 1/16`.
   * Proves `selfSimilarVaidya_exact_solution`: at subcritical accretion
     `λ = 1/18 < 1/16` (`m(v) = v/18`, with `r_AH = v/9`, `r_CH = v/6`,
     `r_EH = v/3`), the explicit non-constant closed-form scalar field
     `φ(v, r) = 12 log ((6 r - v) / (6 r)) + 6 v / (6 r - v)` satisfies
     `efBox (vaidyaF (fun v => v / 18)) φ v r = 0` identically for all
     `v > 0, r > v / 6`, and has strictly non-zero radial derivative for
     all `r > v / 3` (outside the event horizon).
-/

namespace Wavetime
open Filter Topology

/-! ## 1. Spherical-harmonic Nyquist origin of `HorizonUVRegulator` -/

/-- Minimum wavelength resolved without aliasing on a discrete weave of
lattice spacing `a` (Shannon–Nyquist factor 2: two patches per wavelength). -/
def nyquistWavelength (a : ℝ) : ℝ := 2 * a

/-- Average surface area per spherical-harmonic degree of freedom on a sphere
of radius `R` band-limited to `0 ≤ l < L` (`∑_{l < L} (2 l + 1) = L²` modes). -/
noncomputable def sphereModeArea (R : ℝ) (L : ℕ) : ℝ :=
  (4 * Real.pi * R ^ 2) / (∑ l ∈ Finset.range L, (2 * l + 1 : ℝ))

/-- The total spherical-harmonic count below bandlimit `L` is `L²`. -/
theorem sphere_harmonic_count (L : ℕ) :
    (∑ l ∈ Finset.range L, (2 * l + 1 : ℝ)) = (L : ℝ) ^ 2 := by
  have h := sum_odd_eq_sq L
  exact_mod_cast h

/-- **Reduced-Wavelength Cell Area Theorem on `S²`.** Whenever the angular
bandlimit `L > 0` satisfies the reduced-wavelength radial cutoff
`R = L * (2 a)` (equivalently `k_max = L / R = 1 / (2 a)` and great-circle
wavelength `2 π R / L = 4 π a`), the average surface area per spherical-harmonic
degree of freedom is identically `16 π a² = horizonCellArea a`, independent of
`L` and `R`. -/
theorem sphereModeArea_eq_of_nyquist {R a : ℝ} {L : ℕ} (hL : 0 < L)
    (hR : R = (L : ℝ) * nyquistWavelength a) :
    sphereModeArea R L = horizonCellArea a := by
  unfold sphereModeArea horizonCellArea nyquistWavelength at *
  rw [sphere_harmonic_count, hR]
  have hL0 : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  field_simp [hL0]
  ring

/-- **Exact `4 π²` Distinction: Circumferential vs. Reduced-Wavelength Cutoff.**
If instead one imposes a literal great-circle (circumferential) Nyquist
wavelength `2 π R = L * (2 a)` on `S²` (`L > 0`, `a > 0`), the area per
spherical-harmonic mode is `4 a² / π = horizonCellArea a / (4 π²)`, strictly
smaller than `horizonCellArea a = 16 π a²`. Reproducing `16 π l_P²` therefore
requires the reduced-wavelength cutoff `R / L = 2 l_P` (great-circle wavelength
`4 π l_P`, or lattice spacing `2 π l_P` under circumferential sampling). -/
theorem sphereModeArea_circumferential_ne_cellArea {R a : ℝ} {L : ℕ}
    (hL : 0 < L) (ha : 0 < a)
    (hcirc : 2 * Real.pi * R = (L : ℝ) * nyquistWavelength a) :
    sphereModeArea R L = 4 * a ^ 2 / Real.pi ∧
    sphereModeArea R L = horizonCellArea a / (4 * Real.pi ^ 2) ∧
    sphereModeArea R L ≠ horizonCellArea a := by
  unfold sphereModeArea horizonCellArea nyquistWavelength at *
  rw [sphere_harmonic_count]
  have hL0 : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  have hpi : 0 < Real.pi := Real.pi_pos
  have hR : R = (L : ℝ) * a / Real.pi := by
    field_simp [hpi.ne']
    linarith
  have hval : 4 * Real.pi * R ^ 2 / (L : ℝ) ^ 2 = 4 * a ^ 2 / Real.pi := by
    rw [hR]
    field_simp [hL0, hpi.ne']
  have hrat : 4 * a ^ 2 / Real.pi = 16 * Real.pi * a ^ 2 / (4 * Real.pi ^ 2) := by
    field_simp [hpi.ne']
    ring
  refine ⟨hval, hval.trans hrat, ?_⟩
  rw [hval]
  intro heq
  have h1 := congrArg (fun t => t * Real.pi) heq
  field_simp [hpi.ne', ha.ne'] at h1
  have hpi2 : 9 < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  linarith

/-- For a black hole of winding `N` (`M = N m_P`), the Schwarzschild radius
equals `2 N l_P`, so its ratio to the Planck-weave Nyquist wavelength
`2 l_P` is identically `N`. -/
theorem schwarzschildRadius_div_nyquist {G hbar c : ℝ} (hG : 0 < G)
    (hhbar : 0 < hbar) (hc : 0 < c) (N : ℕ) :
    schwarzschildRadius G ((N : ℝ) * planckMass hbar c G) c
      = (N : ℝ) * nyquistWavelength (planckLength hbar c G) := by
  unfold schwarzschildRadius nyquistWavelength planckMass planckLength
  have h1 : G * Real.sqrt (hbar * c / G) / c ^ 2 = Real.sqrt (hbar * G / c ^ 3) := by
    have hpos1 : 0 ≤ hbar * c / G := by positivity
    have hpos2 : 0 ≤ hbar * G / c ^ 3 := by positivity
    have hlhs_nn : 0 ≤ G * Real.sqrt (hbar * c / G) / c ^ 2 := by positivity
    rw [← Real.sqrt_sq hlhs_nn]
    congr 1
    rw [div_pow, mul_pow, Real.sq_sqrt hpos1]
    field_simp [hG.ne', hc.ne']
  calc 2 * G * ((N : ℝ) * Real.sqrt (hbar * c / G)) / c ^ 2
      = 2 * (N : ℝ) * (G * Real.sqrt (hbar * c / G) / c ^ 2) := by ring
    _ = 2 * (N : ℝ) * Real.sqrt (hbar * G / c ^ 3) := by rw [h1]
    _ = (N : ℝ) * (2 * Real.sqrt (hbar * G / c ^ 3)) := by ring

/-- **Nyquist Bandlimit Determines the Horizon Cell Area.** On a Schwarzschild
horizon of winding `N > 0` (`r_S = 2 N l_P`), evaluating `sphereModeArea` at
bandlimit `L = N` gives `horizonCellArea l_P = 16 π l_P²` directly from the
spherical-harmonic count `∑_{l < N} (2 l + 1) = N²`. -/
theorem sphereModeArea_horizon_eq_cellArea {G hbar c : ℝ} (hG : 0 < G)
    (hhbar : 0 < hbar) (hc : 0 < c) {N : ℕ} (hN : 0 < N) :
    sphereModeArea (schwarzschildRadius G ((N : ℝ) * planckMass hbar c G) c) N
      = horizonCellArea (planckLength hbar c G) :=
  sphereModeArea_eq_of_nyquist hN (schwarzschildRadius_div_nyquist hG hhbar hc N)

/-- Canonical `HorizonUVRegulator` induced by the Shannon–Nyquist wavelength
`nyquistWavelength l_P = 2 l_P` and the spherical-harmonic bandlimit
`∑_{l < N} (2 l + 1) = N²`. -/
def nyquistHorizonUVRegulator : HorizonUVRegulator where
  uvInPlanck := nyquistWavelength 1
  uv_eq := by norm_num [nyquistWavelength]
  modes := fun N => ∑ l ∈ Finset.range N, (2 * l + 1)
  modes_eq := fun N => sum_odd_eq_sq N

/-- The Nyquist-derived regulator reproduces the exact Bekenstein–Hawking
entropy `4 π N²` of a winding-`N` horizon. -/
theorem nyquistHorizonUVRegulator_entropy {G hbar c : ℝ} (hG : 0 < G)
    (hhbar : 0 < hbar) (hc : 0 < c) (N : ℕ) :
    (nyquistHorizonUVRegulator.modes N : ℝ) * (4 * Real.pi)
      = bekensteinHawkingEntropy G hbar c ((N : ℝ) * planckMass hbar c G) :=
  nyquistHorizonUVRegulator.entropy hG hhbar hc N

/-! ## 2. Exact single-null ingoing Vaidya `m(v)` matching -/

/-- The ingoing Vaidya metric function `f(v, r) = 1 - 2 m(v) / r` in advanced
Eddington–Finkelstein coordinates `(v, r)`. -/
noncomputable def vaidyaF (m : ℝ → ℝ) (v r : ℝ) : ℝ :=
  1 - 2 * m v / r

/-- **Apparent Horizon of Ingoing Vaidya.** For `r > 0`, the metric function
`vaidyaF m v r` vanishes if and only if `r = 2 m(v)`. -/
theorem vaidya_apparentHorizon_iff (m : ℝ → ℝ) {v r : ℝ} (hr : 0 < r) :
    vaidyaF m v r = 0 ↔ r = 2 * m v := by
  unfold vaidyaF
  have hr0 : r ≠ 0 := hr.ne'
  constructor
  · intro h
    have h1 : 1 = 2 * m v / r := by linarith
    have h2 : r = 2 * m v := by
      have := congrArg (fun t => t * r) h1
      simpa [div_mul_cancel₀ _ hr0] using this
    exact h2
  · intro h
    have hm0 : 2 * m v ≠ 0 := by linarith
    rw [h, div_self hm0, sub_self]

/-- Outgoing radial null geodesic slope `dr / dv = (1/2) f(v, r)` in ingoing
Vaidya coordinates: positive outside the apparent horizon `r > 2 m(v)`,
zero on `r = 2 m(v)`, and negative (trapped) inside `0 < r < 2 m(v)`. -/
theorem vaidya_outgoing_null_trapping (m : ℝ → ℝ) {v r : ℝ} (hr : 0 < r) :
    (r > 2 * m v → 0 < (1 / 2) * vaidyaF m v r) ∧
    (r < 2 * m v → (1 / 2) * vaidyaF m v r < 0) := by
  unfold vaidyaF
  constructor
  · intro h
    have hlt : 2 * m v / r < 1 := (div_lt_one hr).mpr h
    linarith
  · intro h
    have hgt : 1 < 2 * m v / r := (one_lt_div hr).mpr h
    linarith

/-- Radial derivative of the ingoing Vaidya metric function:
`∂_r (1 - 2 m(v) / r) = 2 m(v) / r²`. -/
theorem vaidyaF_hasDerivAt_r (m : ℝ → ℝ) {v r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun r' => vaidyaF m v r') (2 * m v / r ^ 2) r := by
  unfold vaidyaF
  have h1 : HasDerivAt (fun r' : ℝ => r'⁻¹) (-(r ^ 2)⁻¹) r := hasDerivAt_inv hr
  have h2 : HasDerivAt (fun r' : ℝ => 2 * m v * r'⁻¹) ((2 * m v) * (-(r ^ 2)⁻¹)) r :=
    h1.const_mul (2 * m v)
  have h3 : HasDerivAt (fun r' : ℝ => 1 - 2 * m v / r') (0 - (2 * m v) * (-(r ^ 2)⁻¹)) r := by
    convert (hasDerivAt_const r (1 : ℝ)).sub h2 using 1
    funext r'
    simp [div_eq_mul_inv]
  convert h3 using 1
  field_simp [hr]
  ring

/-- **General `r`-Weighted Eddington–Finkelstein Wave Reduction.**
For any smooth metric function `f(v, r)` (including arbitrary `v`-dependent
ingoing Vaidya `m(v)`) and any `C²` field `ψ(v, r)`, setting `φ(v, r) = ψ(v, r) / r`
cancels the first-order `∂_v` term identically and yields:
`efBox f (ψ / r) v r = (1/r) (2 ψ_vr + f ψ_rr + f_r ψ_r - (f_r / r) ψ)`. -/
theorem efBox_div_r {f ψ : ℝ → ℝ → ℝ} {v r : ℝ} (hr : r ≠ 0)
    (hf : DifferentiableAt ℝ (fun r' => f v r') r)
    (hψv : DifferentiableAt ℝ (fun v' => ψ v' r) v)
    (hψr : ∀ᶠ r' in 𝓝 r, DifferentiableAt ℝ (fun s => ψ v s) r')
    (hψv_r : ∀ᶠ r' in 𝓝 r, DifferentiableAt ℝ (fun v' => ψ v' r') v)
    (hψr_v : ∀ᶠ v' in 𝓝 v, DifferentiableAt ℝ (fun r' => ψ v' r') r)
    (hψvr : DifferentiableAt ℝ (fun v' => deriv (fun r' => ψ v' r') r) v)
    (hψrv : DifferentiableAt ℝ (fun r' => deriv (fun v' => ψ v' r') v) r)
    (hψrr : DifferentiableAt ℝ (fun r' => deriv (fun r' => ψ v r') r') r)
    (hmix : deriv (fun v' => deriv (fun r' => ψ v' r') r) v
      = deriv (fun r' => deriv (fun v' => ψ v' r') v) r) :
    efBox f (fun v' r' => ψ v' r' / r') v r
      = (1 / r) * (2 * deriv (fun v' => deriv (fun r' => ψ v' r') r) v
          + f v r * deriv (fun r' => deriv (fun s => ψ v s) r') r
          + deriv (fun r' => f v r') r * deriv (fun r' => ψ v r') r
          - (deriv (fun r' => f v r') r / r) * ψ v r) := by
  let φ : ℝ → ℝ → ℝ := fun v' r' => ψ v' r' / r'
  have hφv_eq : ∀ r' : ℝ, r' ≠ 0 → DifferentiableAt ℝ (fun v' => ψ v' r') v →
      deriv (fun v' => φ v' r') v = deriv (fun v' => ψ v' r') v / r' := by
    intro r' hr' hd
    have h := hd.hasDerivAt.div_const r'
    exact h.deriv
  have hφr_eq : ∀ v' r' : ℝ, r' ≠ 0 → DifferentiableAt ℝ (fun s => ψ v' s) r' →
      deriv (fun s => φ v' s) r' = (deriv (fun s => ψ v' s) r' * r' - ψ v' r') / r' ^ 2 := by
    intro v' r' hr' hd
    have h := hd.hasDerivAt.div (hasDerivAt_id r') hr'
    have hfun : ((fun s => ψ v' s) / id) = fun s => φ v' s := rfl
    rw [hfun] at h
    simpa [mul_one] using h.deriv
  have hφv_diff : DifferentiableAt ℝ (fun v' => φ v' r) v :=
    hψv.div_const r
  have hφr_diff : DifferentiableAt ℝ (fun r' => φ v r') r :=
    hψr.self_of_nhds.div differentiableAt_id hr
  -- First mixed derivative: ∂_v (∂_r φ)
  have hφvr_ev : (fun v' => deriv (fun s => φ v' s) r)
      =ᶠ[𝓝 v] fun v' => (deriv (fun s => ψ v' s) r * r - ψ v' r) / r ^ 2 := by
    filter_upwards [hψr_v] with v' hv'
    exact hφr_eq v' r hr hv'
  have hφvr_hasDeriv : HasDerivAt (fun v' => deriv (fun s => φ v' s) r)
      ((deriv (fun v' => deriv (fun s => ψ v' s) r) v * r - deriv (fun v' => ψ v' r) v) / r ^ 2) v := by
    have h1 : HasDerivAt (fun v' => (deriv (fun s => ψ v' s) r * r - ψ v' r) / r ^ 2)
        ((deriv (fun v' => deriv (fun s => ψ v' s) r) v * r - deriv (fun v' => ψ v' r) v) / r ^ 2) v := by
      have ha := (hψvr.hasDerivAt.mul_const r).sub hψv.hasDerivAt
      exact ha.div_const (r ^ 2)
    exact h1.congr_of_eventuallyEq hφvr_ev
  -- Second mixed derivative: ∂_r (∂_v φ)
  have hφrv_ev : (fun r' => deriv (fun v' => φ v' r') v)
      =ᶠ[𝓝 r] fun r' => deriv (fun v' => ψ v' r') v / r' := by
    filter_upwards [isOpen_ne.mem_nhds hr, hψv_r] with r' hr' hd'
    exact hφv_eq r' hr' hd'
  have hφrv_hasDeriv : HasDerivAt (fun r' => deriv (fun v' => φ v' r') v)
      ((deriv (fun r' => deriv (fun v' => ψ v' r') v) r * r - deriv (fun v' => ψ v' r) v) / r ^ 2) r := by
    have h1 : HasDerivAt (fun r' => deriv (fun v' => ψ v' r') v / r')
        ((deriv (fun r' => deriv (fun v' => ψ v' r') v) r * r - deriv (fun v' => ψ v' r) v * 1) / r ^ 2) r :=
      hψrv.hasDerivAt.div (hasDerivAt_id r) hr
    simpa [mul_one] using h1.congr_of_eventuallyEq hφrv_ev
  -- Second radial derivative: ∂_r (∂_r φ)
  have hφrr_ev : (fun r' => deriv (fun s => φ v s) r')
      =ᶠ[𝓝 r] fun r' => deriv (fun s => ψ v s) r' / r' - ψ v r' / r' ^ 2 := by
    filter_upwards [isOpen_ne.mem_nhds hr, hψr] with r' hr' hd'
    rw [hφr_eq v r' hr' hd']
    field_simp [hr']
  have hφrr_hasDeriv : HasDerivAt (fun r' => deriv (fun s => φ v s) r')
      ((deriv (fun r' => deriv (fun s => ψ v s) r') r * r - deriv (fun s => ψ v s) r) / r ^ 2
        - (deriv (fun s => ψ v s) r * r ^ 2 - ψ v r * (2 * r)) / (r ^ 2) ^ 2) r := by
    have ht1 : HasDerivAt (fun r' => deriv (fun s => ψ v s) r' / r')
        ((deriv (fun r' => deriv (fun s => ψ v s) r') r * r - deriv (fun s => ψ v s) r * 1) / r ^ 2) r :=
      hψrr.hasDerivAt.div (hasDerivAt_id r) hr
    have hr2 : HasDerivAt (fun r' : ℝ => r' ^ 2) (2 * r) r := by
      simpa using (hasDerivAt_pow 2 r)
    have ht2 : HasDerivAt (fun r' => ψ v r' / r' ^ 2)
        ((deriv (fun s => ψ v s) r * r ^ 2 - ψ v r * (2 * r)) / (r ^ 2) ^ 2) r :=
      hψr.self_of_nhds.hasDerivAt.div hr2 (pow_ne_zero 2 hr)
    simpa [mul_one] using (ht1.sub ht2).congr_of_eventuallyEq hφrr_ev
  have hmixφ : deriv (fun v' => deriv (fun s => φ v' s) r) v
      = deriv (fun r' => deriv (fun v' => φ v' r') v) r := by
    rw [hφvr_hasDeriv.deriv, hφrv_hasDeriv.deriv, hmix]
  have hbox := efBox_eq (f := f) (φ := φ) hr hφv_diff hφr_diff
    hφvr_hasDeriv.differentiableAt hφrv_hasDeriv.differentiableAt hφrr_hasDeriv.differentiableAt
    hf hmixφ
  rw [show efBox f (fun v' r' => ψ v' r' / r') v r = efBox f φ v r from rfl, hbox]
  rw [hφvr_hasDeriv.deriv, hφrr_hasDeriv.deriv, hφr_eq v r hr hψr.self_of_nhds,
    hφv_eq r hr hψv]
  field_simp [hr]
  ring

/-- **Exact Single-Null Ingoing Vaidya `r`-Weighted Wave Equation.**
Specializing `efBox_div_r` to `f(v, r) = 1 - 2 m(v) / r` for any mass profile
`m(v)` yields the exact ingoing Vaidya s-wave equation with curvature
backscattering potential `2 m(v) / r³`. -/
theorem efBox_vaidya_div_r {m : ℝ → ℝ} {ψ : ℝ → ℝ → ℝ} {v r : ℝ} (hr : r ≠ 0)
    (hψv : DifferentiableAt ℝ (fun v' => ψ v' r) v)
    (hψr : ∀ᶠ r' in 𝓝 r, DifferentiableAt ℝ (fun s => ψ v s) r')
    (hψv_r : ∀ᶠ r' in 𝓝 r, DifferentiableAt ℝ (fun v' => ψ v' r') v)
    (hψr_v : ∀ᶠ v' in 𝓝 v, DifferentiableAt ℝ (fun r' => ψ v' r') r)
    (hψvr : DifferentiableAt ℝ (fun v' => deriv (fun r' => ψ v' r') r) v)
    (hψrv : DifferentiableAt ℝ (fun r' => deriv (fun v' => ψ v' r') v) r)
    (hψrr : DifferentiableAt ℝ (fun r' => deriv (fun r' => ψ v r') r') r)
    (hmix : deriv (fun v' => deriv (fun r' => ψ v' r') r) v
      = deriv (fun r' => deriv (fun v' => ψ v' r') v) r) :
    efBox (vaidyaF m) (fun v' r' => ψ v' r' / r') v r
      = (1 / r) * (2 * deriv (fun v' => deriv (fun r' => ψ v' r') r) v
          + (1 - 2 * m v / r) * deriv (fun r' => deriv (fun s => ψ v s) r') r
          + (2 * m v / r ^ 2) * deriv (fun r' => ψ v r') r
          - (2 * m v / r ^ 3) * ψ v r) := by
  have hf := vaidyaF_hasDerivAt_r m (v := v) hr
  rw [efBox_div_r hr hf.differentiableAt hψv hψr hψv_r hψr_v hψvr hψrv hψrr hmix]
  rw [hf.deriv, vaidyaF]
  field_simp [hr]

/-- **Critical Accretion Threshold `λ = 1/16` in Self-Similar Ingoing Vaidya.**
For linear accretion `m(v) = λ v`, radial null rays of constant ratio `Z = r / v`
satisfy `2 Z² - Z + 2 λ = 0`. Real homothetic horizon rays exist if and only
if `λ ≤ 1 / 16` (subcritical black hole formation vs. `λ > 1/16` naked
singularity). -/
theorem selfSimilarVaidya_horizon_poly_roots_iff (lam : ℝ) :
    (∃ Z : ℝ, 2 * Z ^ 2 - Z + 2 * lam = 0) ↔ lam ≤ 1 / 16 := by
  constructor
  · rintro ⟨Z, hZ⟩
    have hsq : 0 ≤ (4 * Z - 1) ^ 2 := sq_nonneg _
    nlinarith
  · intro hlam
    refine ⟨(1 + Real.sqrt (1 - 16 * lam)) / 4, ?_⟩
    have hnn : 0 ≤ 1 - 16 * lam := by linarith
    have hsq := Real.sq_sqrt hnn
    nlinarith

/-- Explicit non-constant closed-form scalar wave on the subcritical
self-similar ingoing Vaidya black hole `m(v) = v / 18` (`λ = 1/18 < 1/16`,
with apparent horizon `r = v/9`, Cauchy horizon `r = v/6`, and event horizon
`r = v/3`):
`φ(v, r) = 12 log ((6 r - v) / (6 r)) + 6 v / (6 r - v)`. -/
noncomputable def selfSimilarVaidyaWave (v r : ℝ) : ℝ :=
  12 * Real.log ((6 * r - v) / (6 * r)) + 6 * v / (6 * r - v)

/-- First `r`-derivative of `selfSimilarVaidyaWave`:
`∂_r φ = 12 v (3 r - v) / (r (6 r - v)²)` (vanishing at the event horizon
`r = v/3` and strictly positive everywhere outside `r > v/3`). -/
theorem selfSimilarVaidyaWave_hasDerivAt_r {v r : ℝ} (hr : 0 < r) (h6 : 0 < 6 * r - v) :
    HasDerivAt (fun r' => selfSimilarVaidyaWave v r')
      (12 * v * (3 * r - v) / (r * (6 * r - v) ^ 2)) r := by
  unfold selfSimilarVaidyaWave
  have hr0 : r ≠ 0 := hr.ne'
  have h60 : 6 * r - v ≠ 0 := h6.ne'
  have harg_pos : 0 < (6 * r - v) / (6 * r) := div_pos h6 (by positivity)
  have harg : HasDerivAt (fun r' : ℝ => (6 * r' - v) / (6 * r'))
      (v / (6 * r ^ 2)) r := by
    have hnum : HasDerivAt (fun r' : ℝ => 6 * r' - v) 6 r := by
      simpa using ((hasDerivAt_id r).const_mul 6).sub_const v
    have hden : HasDerivAt (fun r' : ℝ => 6 * r') 6 r := by
      simpa using (hasDerivAt_id r).const_mul 6
    have hq := hnum.div hden (by positivity : (6 * r : ℝ) ≠ 0)
    convert hq using 1
    field_simp [hr0]
    ring
  have hlog : HasDerivAt (fun r' : ℝ => 12 * Real.log ((6 * r' - v) / (6 * r')))
      (12 * ((v / (6 * r ^ 2)) / ((6 * r - v) / (6 * r)))) r :=
    (harg.log harg_pos.ne').const_mul 12
  have hrat : HasDerivAt (fun r' : ℝ => 6 * v / (6 * r' - v))
      ((0 * (6 * r - v) - 6 * v * 6) / (6 * r - v) ^ 2) r := by
    have hden : HasDerivAt (fun r' : ℝ => 6 * r' - v) 6 r := by
      simpa using ((hasDerivAt_id r).const_mul 6).sub_const v
    exact (hasDerivAt_const r (6 * v)).div hden h60
  convert hlog.add hrat using 1
  field_simp [hr0, h60]
  ring

/-- First `v`-derivative of `selfSimilarVaidyaWave`:
`∂_v φ = -12 (3 r - v) / (6 r - v)²`. -/
theorem selfSimilarVaidyaWave_hasDerivAt_v {v r : ℝ} (hr : 0 < r) (h6 : 0 < 6 * r - v) :
    HasDerivAt (fun v' => selfSimilarVaidyaWave v' r)
      (-12 * (3 * r - v) / (6 * r - v) ^ 2) v := by
  unfold selfSimilarVaidyaWave
  have hr0 : r ≠ 0 := hr.ne'
  have h60 : 6 * r - v ≠ 0 := h6.ne'
  have harg_pos : 0 < (6 * r - v) / (6 * r) := div_pos h6 (by positivity)
  have harg : HasDerivAt (fun v' : ℝ => (6 * r - v') / (6 * r))
      ((-1) / (6 * r)) v := by
    have hnum : HasDerivAt (fun v' : ℝ => 6 * r - v') (-1) v :=
      (hasDerivAt_id v).const_sub (6 * r)
    exact hnum.div_const (6 * r)
  have hlog : HasDerivAt (fun v' : ℝ => 12 * Real.log ((6 * r - v') / (6 * r)))
      (12 * (((-1) / (6 * r)) / ((6 * r - v) / (6 * r)))) v :=
    (harg.log harg_pos.ne').const_mul 12
  have hrat : HasDerivAt (fun v' : ℝ => 6 * v' / (6 * r - v'))
      ((6 * (6 * r - v) - 6 * v * (-1)) / (6 * r - v) ^ 2) v := by
    have hnum : HasDerivAt (fun v' : ℝ => 6 * v') 6 v := by
      simpa using (hasDerivAt_id v).const_mul 6
    have hden : HasDerivAt (fun v' : ℝ => 6 * r - v') (-1) v :=
      (hasDerivAt_id v).const_sub (6 * r)
    exact hnum.div hden h60
  convert hlog.add hrat using 1
  field_simp [hr0, h60]
  ring

/-- **Exact Closed-Form Single-Null Ingoing Vaidya Solution (`m(v) = v/18`).**
For every `v > 0` and `r > v / 6` (strictly outside the Cauchy horizon
`r = v/6`, covering both the event horizon `r = v/3` and the exterior),
`selfSimilarVaidyaWave` solves the exact single-null ingoing Vaidya s-wave
equation `efBox (vaidyaF (fun v => v / 18)) selfSimilarVaidyaWave v r = 0`
identically, AND has strictly positive radial derivative everywhere outside
the event horizon (`r > v / 3`), proving non-triviality. -/
theorem selfSimilarVaidya_exact_solution {v r : ℝ} (hv : 0 < v) (h6 : 0 < 6 * r - v) :
    efBox (vaidyaF (fun v' => v' / 18)) selfSimilarVaidyaWave v r = 0 ∧
    (v / 3 < r → 0 < deriv (fun r' => selfSimilarVaidyaWave v r') r) := by
  have hr : 0 < r := by linarith
  have hr0 : r ≠ 0 := hr.ne'
  have h60 : 6 * r - v ≠ 0 := h6.ne'
  -- 1. ∂_v (r² ∂_r φ), where r² ∂_r φ = 12 r v (3 r - v) / (6 r - v)²
  have h1_ev : (fun v' => r ^ 2 * deriv (fun r' => selfSimilarVaidyaWave v' r') r)
      =ᶠ[𝓝 v] fun v' => 12 * r * v' * (3 * r - v') / (6 * r - v') ^ 2 := by
    have hopen : ∀ᶠ v' in 𝓝 v, 0 < 6 * r - v' :=
      (isOpen_lt continuous_const (continuous_const.sub continuous_id)).mem_nhds h6
    filter_upwards [hopen] with v' hv'
    rw [(selfSimilarVaidyaWave_hasDerivAt_r hr hv').deriv]
    field_simp [hr0, hv'.ne']
  have h1_deriv : HasDerivAt (fun v' => r ^ 2 * deriv (fun r' => selfSimilarVaidyaWave v' r') r)
      ((12 * r * (3 * r - 2 * v) * (6 * r - v) ^ 2
        - 12 * r * v * (3 * r - v) * (-2 * (6 * r - v))) / (6 * r - v) ^ 4) v := by
    have hnum : HasDerivAt (fun v' : ℝ => 12 * r * v' * (3 * r - v'))
        (12 * r * (3 * r - 2 * v)) v := by
      have ha : HasDerivAt (fun v' : ℝ => 12 * r * v') (12 * r) v := by
        simpa using (hasDerivAt_id v).const_mul (12 * r)
      have hb : HasDerivAt (fun v' : ℝ => 3 * r - v') (-1) v :=
        (hasDerivAt_id v).const_sub (3 * r)
      convert ha.mul hb using 1
      ring
    have hden : HasDerivAt (fun v' : ℝ => (6 * r - v') ^ 2) (-2 * (6 * r - v)) v := by
      have hb : HasDerivAt (fun v' : ℝ => 6 * r - v') (-1) v :=
        (hasDerivAt_id v).const_sub (6 * r)
      have hp := hb.pow 2
      convert hp using 1
      ring
    have hq := hnum.div hden (pow_ne_zero 2 h60)
    convert hq.congr_of_eventuallyEq h1_ev using 1
    ring
  -- 2. ∂_r (r² ∂_v φ), where r² ∂_v φ = -12 r² (3 r - v) / (6 r - v)²
  have h2_ev : (fun r' => r' ^ 2 * deriv (fun v' => selfSimilarVaidyaWave v' r') v)
      =ᶠ[𝓝 r] fun r' => -12 * r' ^ 2 * (3 * r' - v) / (6 * r' - v) ^ 2 := by
    have hopen1 : ∀ᶠ r' in 𝓝 r, 0 < r' := (isOpen_lt continuous_const continuous_id).mem_nhds hr
    have hopen2 : ∀ᶠ r' in 𝓝 r, 0 < 6 * r' - v :=
      (isOpen_lt continuous_const ((continuous_const.mul continuous_id).sub continuous_const)).mem_nhds h6
    filter_upwards [hopen1, hopen2] with r' hr' h6'
    rw [(selfSimilarVaidyaWave_hasDerivAt_v hr' h6').deriv]
    ring
  have h2_deriv : HasDerivAt (fun r' => r' ^ 2 * deriv (fun v' => selfSimilarVaidyaWave v' r') v)
      (((-12 * (9 * r ^ 2 - 2 * v * r)) * (6 * r - v) ^ 2
        - (-12 * r ^ 2 * (3 * r - v)) * (12 * (6 * r - v))) / (6 * r - v) ^ 4) r := by
    have hnum : HasDerivAt (fun r' : ℝ => -12 * r' ^ 2 * (3 * r' - v))
        (-12 * (9 * r ^ 2 - 2 * v * r)) r := by
      have ha : HasDerivAt (fun r' : ℝ => -12 * r' ^ 2) (-12 * (2 * r)) r := by
        simpa using (hasDerivAt_pow 2 r).const_mul (-12 : ℝ)
      have hb : HasDerivAt (fun r' : ℝ => 3 * r' - v) 3 r := by
        simpa using ((hasDerivAt_id r).const_mul 3).sub_const v
      convert ha.mul hb using 1
      ring
    have hden : HasDerivAt (fun r' : ℝ => (6 * r' - v) ^ 2) (12 * (6 * r - v)) r := by
      have hb : HasDerivAt (fun r' : ℝ => 6 * r' - v) 6 r := by
        simpa using ((hasDerivAt_id r).const_mul 6).sub_const v
      have hp := hb.pow 2
      convert hp using 1
      ring
    have hq := hnum.div hden (pow_ne_zero 2 h60)
    convert hq.congr_of_eventuallyEq h2_ev using 1
    ring
  -- 3. ∂_r (r² f ∂_r φ), where r² f(v,r) ∂_r φ = (4 v / 3) (9 r - v) (3 r - v) / (6 r - v)²
  have h3_ev : (fun r' => r' ^ 2 * vaidyaF (fun v' => v' / 18) v r'
        * deriv (fun s => selfSimilarVaidyaWave v s) r')
      =ᶠ[𝓝 r] fun r' => (4 * v / 3) * ((9 * r' - v) * (3 * r' - v)) / (6 * r' - v) ^ 2 := by
    have hopen1 : ∀ᶠ r' in 𝓝 r, 0 < r' := (isOpen_lt continuous_const continuous_id).mem_nhds hr
    have hopen2 : ∀ᶠ r' in 𝓝 r, 0 < 6 * r' - v :=
      (isOpen_lt continuous_const ((continuous_const.mul continuous_id).sub continuous_const)).mem_nhds h6
    filter_upwards [hopen1, hopen2] with r' hr' h6'
    rw [(selfSimilarVaidyaWave_hasDerivAt_r hr' h6').deriv]
    unfold vaidyaF
    field_simp [hr'.ne', h6'.ne']
    ring
  have h3_deriv : HasDerivAt
      (fun r' => r' ^ 2 * vaidyaF (fun v' => v' / 18) v r'
        * deriv (fun s => selfSimilarVaidyaWave v s) r')
      (((4 * v / 3) * (54 * r - 12 * v) * (6 * r - v) ^ 2
        - (4 * v / 3) * ((9 * r - v) * (3 * r - v)) * (12 * (6 * r - v))) / (6 * r - v) ^ 4) r := by
    have hnum : HasDerivAt (fun r' : ℝ => (4 * v / 3) * ((9 * r' - v) * (3 * r' - v)))
        ((4 * v / 3) * (54 * r - 12 * v)) r := by
      have ha : HasDerivAt (fun r' : ℝ => 9 * r' - v) 9 r := by
        simpa using ((hasDerivAt_id r).const_mul 9).sub_const v
      have hb : HasDerivAt (fun r' : ℝ => 3 * r' - v) 3 r := by
        simpa using ((hasDerivAt_id r).const_mul 3).sub_const v
      convert (ha.mul hb).const_mul (4 * v / 3) using 1
      ring
    have hden : HasDerivAt (fun r' : ℝ => (6 * r' - v) ^ 2) (12 * (6 * r - v)) r := by
      have hb : HasDerivAt (fun r' : ℝ => 6 * r' - v) 6 r := by
        simpa using ((hasDerivAt_id r).const_mul 6).sub_const v
      have hp := hb.pow 2
      convert hp using 1
      ring
    have hq := hnum.div hden (pow_ne_zero 2 h60)
    convert hq.congr_of_eventuallyEq h3_ev using 1
    ring
  constructor
  · unfold efBox
    rw [h1_deriv.deriv, h2_deriv.deriv, h3_deriv.deriv]
    field_simp [hr0, h60]
    ring
  · intro heh
    rw [(selfSimilarVaidyaWave_hasDerivAt_r hr h6).deriv]
    have h3 : 0 < 3 * r - v := by linarith
    positivity

/-! ## 3. Axiom audit -/
#print axioms sphere_harmonic_count
#print axioms sphereModeArea_eq_of_nyquist
#print axioms sphereModeArea_circumferential_ne_cellArea
#print axioms schwarzschildRadius_div_nyquist
#print axioms sphereModeArea_horizon_eq_cellArea
#print axioms nyquistHorizonUVRegulator_entropy
#print axioms vaidya_apparentHorizon_iff
#print axioms vaidya_outgoing_null_trapping
#print axioms vaidyaF_hasDerivAt_r
#print axioms efBox_div_r
#print axioms efBox_vaidya_div_r
#print axioms selfSimilarVaidya_horizon_poly_roots_iff
#print axioms selfSimilarVaidyaWave_hasDerivAt_r
#print axioms selfSimilarVaidyaWave_hasDerivAt_v
#print axioms selfSimilarVaidya_exact_solution
end Wavetime
