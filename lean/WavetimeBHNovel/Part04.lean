import WavetimeBHNovel.Part03

namespace Wavetime
open Real intervalIntegral MeasureTheory Filter Topology

/-! ## 1. Healing profile and the logarithmic gradient energy -/
/-- At the core cutoff `a = ξ` the core energy is finite (in fact at most `ln(R/ξ)`). -/
theorem core_energy_finite_at_core (uc ξ R : ℝ) (hξ : 0 < ξ) (huc : 0 ≤ uc)
    (huc1 : uc ≤ 1) (hR : ξ ≤ R) :
    ∫ r in ξ..R, (tickProfile uc ξ r) ^ 2 / r ≤ Real.log (R / ξ) := by
  have hmono : ∀ r ∈ Set.Icc ξ R, (tickProfile uc ξ r) ^ 2 / r ≤ 1 / r := by
    intro r hr
    have hr0 : 0 < r := lt_of_lt_of_le hξ hr.1
    have h1 : (tickProfile uc ξ r) ^ 2 ≤ 1 := by
      have h2 := tickProfile_le_one uc ξ r hξ huc huc1
      have h3 : 0 ≤ tickProfile uc ξ r := by
        unfold tickProfile
        positivity
      nlinarith
    exact div_le_div_of_nonneg_right h1 hr0.le
  have hcont1 : ContinuousOn (fun r => (tickProfile uc ξ r) ^ 2 / r) (Set.uIcc ξ R) := by
    apply ContinuousOn.div
    · have hbase : ContinuousOn (tickProfile uc ξ) (Set.uIcc ξ R) := by
        unfold tickProfile
        apply ContinuousOn.sqrt
        apply ContinuousOn.div
        · exact continuousOn_const.add (continuousOn_pow 2)
        · exact continuousOn_const.add (continuousOn_pow 2)
        · intro r _
          exact (by positivity : (0 : ℝ) < ξ ^ 2 + r ^ 2).ne'
      exact hbase.pow 2
    · exact continuousOn_id
    · intro r hr
      have hmem : r ∈ Set.Icc ξ R := by rwa [Set.uIcc_of_le hR] at hr
      exact (lt_of_lt_of_le hξ hmem.1).ne'
  have hcont2 : ContinuousOn (fun r => 1 / r) (Set.uIcc ξ R) := by
    apply ContinuousOn.div continuousOn_const continuousOn_id
    intro r hr
    have hmem : r ∈ Set.Icc ξ R := by rwa [Set.uIcc_of_le hR] at hr
    exact (lt_of_lt_of_le hξ hmem.1).ne'
  have hint1 : IntervalIntegrable (fun r => (tickProfile uc ξ r) ^ 2 / r) volume ξ R :=
    hcont1.intervalIntegrable
  have hint2 : IntervalIntegrable (fun r => 1 / r) volume ξ R := hcont2.intervalIntegrable
  have hmono' : ∫ r in ξ..R, (tickProfile uc ξ r) ^ 2 / r ≤ ∫ r in ξ..R, 1 / r :=
    intervalIntegral.integral_mono_on hR hint1 hint2 hmono
  have hright : ∫ r in ξ..R, 1 / r = Real.log (R / ξ) := by
    have hderiv : ∀ r ∈ Set.uIcc ξ R, HasDerivAt Real.log (1 / r) r := by
      intro r hr
      have hmem : r ∈ Set.Icc ξ R := by rwa [Set.uIcc_of_le hR] at hr
      have hr0 : 0 < r := lt_of_lt_of_le hξ hmem.1
      simpa [one_div] using Real.hasDerivAt_log hr0.ne'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint2]
    rw [Real.log_div (lt_of_lt_of_le hξ hR).ne' hξ.ne']
  rwa [hright] at hmono'
/-- **The exact logarithmic coefficient of the core energy is `1`, independent of the
floor.** At the core cutoff `a = ξ`, `∫_ξ^R u²/r = ln(R/ξ) + ((1-u_c²)/2) ln((1+ξ²/R²)/2)`.
The coefficient of `ln(R/ξ)` is exactly the healing value `1` for every `u_c`; only the
finite part depends on the floor. -/
theorem core_energy_log_coeff (uc ξ R : ℝ) (hξ : 0 < ξ) (huc : 0 ≤ uc)
    (hR : ξ ≤ R) :
    ∫ r in ξ..R, (tickProfile uc ξ r) ^ 2 / r
      = Real.log (R / ξ)
        + ((1 - uc ^ 2) / 2) * Real.log ((1 + ξ ^ 2 / R ^ 2) / 2) := by
  have hRpos : 0 < R := lt_of_lt_of_le hξ hR
  rw [tickProfile_core_integral uc ξ ξ R hξ huc hξ hR]
  have harg : (R ^ 2 + ξ ^ 2) / (ξ ^ 2 + ξ ^ 2)
      = (R / ξ) ^ 2 * ((1 + ξ ^ 2 / R ^ 2) / 2) := by
    field_simp
    ring
  rw [harg, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  push_cast
  ring
/-- For a positive floor the core energy diverges as the cutoff is taken to zero:
`∫_a^R u²/r → ∞` as `a → 0⁺`. -/
theorem core_energy_tendsto_atTop (uc ξ R : ℝ) (hξ : 0 < ξ) (huc : 0 < uc)
    (huc1 : uc ≤ 1) (hR : 0 < R) :
    Tendsto (fun a => ∫ r in a..R, (tickProfile uc ξ r) ^ 2 / r) (𝓝[>] 0) atTop := by
  have hlog : Tendsto (fun a : ℝ => Real.log (R / a)) (𝓝[>] 0) atTop := by
    have h1 : Tendsto (fun a : ℝ => Real.log a) (𝓝[>] 0) atBot := Real.tendsto_log_nhdsGT_zero
    have h2 : Tendsto (fun a : ℝ => -Real.log a) (𝓝[>] 0) atTop :=
      tendsto_neg_atBot_atTop.comp h1
    have h3 : Tendsto (fun a : ℝ => -Real.log a + Real.log R) (𝓝[>] 0) atTop :=
      tendsto_atTop_add_const_right _ (Real.log R) h2
    refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with a ha
    have ha0 : 0 < a := ha
    rw [Real.log_div hR.ne' ha0.ne']
    ring
  have hmain : Tendsto (fun a : ℝ => uc ^ 2 * Real.log (R / a)) (𝓝[>] 0) atTop :=
    Tendsto.const_mul_atTop (by positivity) hlog
  refine tendsto_atTop_mono' _ ?_ hmain
  filter_upwards [Ioo_mem_nhdsGT hR] with a ha
  exact core_energy_lower_bound uc ξ a R hξ huc.le huc1 ha.1 ha.2.le
open Real Filter Topology

/-! ## 10. The log coefficient is `1`, so `λ = m_P` is derived

`core_energy_log_coeff` (proved in `TestDerive3.lean`) says that at the core cutoff
`a = ξ` the gradient integral is `ln(R/ξ) + ((1-u_c²)/2) ln((1+ξ²/R²)/2)`.
The coefficient of `ln(R/ξ)` is exactly `1`, independent of the floor. With the only
available mass scale `m_P`, the transferred defect energy is therefore
`E(N) = N m_P + m_P N² ln(R/ξ)`: `λ = m_P` is not free. -/
noncomputable def derivedLambda (mP : ℝ) : ℝ := mP
theorem derivedLambda_eq (mP : ℝ) : derivedLambda mP = mP := rfl
/-- With the derived `λ = m_P` the entropy expansion is
`S = 4π(N + N²L)² = 4πN² + 8πN³L + 4πN⁴L²`. -/
theorem entropy_log_correction_derived (N mP L : ℝ) (hmP : mP ≠ 0) :
    defectEntropy N mP (derivedLambda mP) L
      = 4 * Real.pi * N ^ 2 + 8 * Real.pi * N ^ 3 * L + 4 * Real.pi * N ^ 4 * L ^ 2 := by
  rw [entropy_log_correction N mP (derivedLambda mP) L hmP]
  unfold derivedLambda
  rw [div_self hmP]
  ring
/-- The same expansion in factorized form: `S = 4πN²(1 + NL)²`. -/
theorem entropy_log_correction_factorized (N mP L : ℝ) (hmP : mP ≠ 0) :
    defectEntropy N mP (derivedLambda mP) L = 4 * Real.pi * N ^ 2 * (1 + N * L) ^ 2 := by
  rw [entropy_log_correction_derived N mP L hmP]
  ring
/-- **The two log-correction coefficients are locked together.** In
`S = 4πN² + aN³L + bN⁴L²` the quartic coefficient is fixed by the cubic one:
`b = a²/(16πN²)`. Equivalently the relative corrections are
`(δS/S)₄ = ((δS/S)₃/2)²`. -/
theorem entropy_correction_locked (N mP lam L : ℝ) (hmP : mP ≠ 0) (hN : N ≠ 0) :
    4 * Real.pi * (lam / mP) ^ 2 * N ^ 4 * L ^ 2
      = (8 * Real.pi * (lam / mP) * N ^ 3 * L) ^ 2 / (16 * Real.pi * N ^ 2) := by
  field_simp
  ring
/-- Relative corrections of the derived expansion: `δS/S = 2NL + (NL)²`. -/
theorem relative_correction_derived (N mP L : ℝ) (hmP : mP ≠ 0) (hN : N ≠ 0) :
    (defectEntropy N mP (derivedLambda mP) L - 4 * Real.pi * N ^ 2) / (4 * Real.pi * N ^ 2)
      = 2 * N * L + (N * L) ^ 2 := by
  rw [entropy_log_correction_derived N mP L hmP]
  field_simp
  ring

/-! ## 11. The circulation quantum is forced, not chosen

The horizon defect has field `V_g = αN/r` which reaches `c` at `r_S = 2GM/c²`, so
`αN = 2GM/c`; its circulation is `2παN = 4πGM/c`. With `M = N m_P` the circulation
per winding is `4πGm_P/c`. Any constant `κ` with `Nκ = 4πG(Nm_P)/c` for all `N`
must equal it. -/
theorem circulationQuantum_unique (G c mP κ : ℝ)
    (h : ∀ N : ℝ, N * κ = 4 * Real.pi * G * (N * mP) / c) :
    κ = circulationQuantum G c mP := by
  have h1 := h 1
  simpa [circulationQuantum] using h1
theorem circulationQuantum_eq_four_pi_c_lP (G c mP lP : ℝ) (hc : 0 < c) (hmP : 0 < mP)
    (hlP : lP / mP = G / c ^ 2) :
    circulationQuantum G c mP = 4 * Real.pi * c * lP := by
  unfold circulationQuantum
  have hl : lP = mP * (G / c ^ 2) := by
    rw [← hlP]; field_simp
  rw [hl]
  field_simp
/-- The horizon quantum is twice the superfluid quantum of a Planck-mass vortex:
`κ₀ = 2 · (2πℏ/m_P)` when `m_P l_P c = ℏ`. -/
theorem circulationQuantum_eq_two_hbar_over_mP (G c mP lP hbar : ℝ)
    (hc : 0 < c) (hmP : 0 < mP) (hlP : lP / mP = G / c ^ 2)
    (hhbar : mP * lP * c = hbar) :
    circulationQuantum G c mP = 2 * (2 * Real.pi * hbar / mP) := by
  rw [circulationQuantum_eq_four_pi_c_lP G c mP lP hc hmP hlP]
  have hcl : c * lP = hbar / mP := by
    rw [eq_div_iff hmP.ne']
    nlinarith [hhbar]
  calc 4 * Real.pi * c * lP = 4 * Real.pi * (c * lP) := by ring
    _ = 4 * Real.pi * (hbar / mP) := by rw [hcl]
    _ = 2 * (2 * Real.pi * hbar / mP) := by ring

/-! ## 12. The Feynman lattice mismatch is independent of the quantum choice -/
/-- For any constant circulation quantum `κ`, the Feynman density at extremality
times the UV cell is `(4κ₀/κ)/N`. -/
theorem vortex_density_cell_ratio (G c mP lP κ N : ℝ) (hG : 0 < G) (hc : 0 < c)
    (hmP : 0 < mP) (hκ : κ ≠ 0) (hN : N ≠ 0) (hlP : lP / mP = G / c ^ 2) :
    defectDensity (c ^ 3 / (2 * G * (N * mP))) κ * horizonCellArea lP
      = (4 * circulationQuantum G c mP / κ) / N := by
  unfold defectDensity horizonCellArea circulationQuantum
  rw [show lP = mP * (G / c ^ 2) by rw [← hlP]; field_simp]
  field_simp
  ring
/-- No constant circulation quantum can make the Feynman lattice one vortex per
UV cell at both `N = 1` and `N = 2`: the mismatch is structural, not a choice of
`κ₀`. -/
theorem no_constant_quantum_cell (G c mP lP κ : ℝ) (hG : 0 < G) (hc : 0 < c)
    (hmP : 0 < mP) (hκ : κ ≠ 0) (hlP : lP / mP = G / c ^ 2)
    (h1 : defectDensity (c ^ 3 / (2 * G * (1 * mP))) κ * horizonCellArea lP = 1)
    (h2 : defectDensity (c ^ 3 / (2 * G * (2 * mP))) κ * horizonCellArea lP = 1) :
    False := by
  have hr1 := vortex_density_cell_ratio G c mP lP κ 1 hG hc hmP hκ one_ne_zero hlP
  have hr2 := vortex_density_cell_ratio G c mP lP κ 2 hG hc hmP hκ two_ne_zero hlP
  rw [hr1] at h1
  rw [hr2] at h2
  have hq : 4 * circulationQuantum G c mP / κ = 1 := by
    simpa using h1
  rw [hq] at h2
  norm_num at h2
/-- At extremality the Feynman lattice carries `2N` vortices on the extremal area
`8πN²l_P²`, against `N²` UV cells. -/
theorem vortex_count_extremal (G c mP lP N : ℝ) (hG : 0 < G) (hc : 0 < c)
    (hmP : 0 < mP) (hN : N ≠ 0) (hlP : lP / mP = G / c ^ 2) :
    defectDensity (c ^ 3 / (2 * G * (N * mP))) (circulationQuantum G c mP)
        * (8 * Real.pi * N ^ 2 * lP ^ 2) = 2 * N := by
  unfold defectDensity circulationQuantum
  rw [show lP = mP * (G / c ^ 2) by rw [← hlP]; field_simp]
  field_simp
  ring

/-! ## 13. Entropy density from the UV mode count

The existing regulator has `N²` modes, `4π` nats each, over area `16πN²l_P²`.
Therefore `s = 4π/(16πl_P²) = 1/(4l_P²)`: the entropy density is a mode count,
not a membrane input. -/
theorem entropy_per_cell (lP : ℝ) (hlP : lP ≠ 0) :
    (4 * Real.pi) / horizonCellArea lP = 1 / (4 * lP ^ 2) := by
  unfold horizonCellArea
  field_simp
  norm_num
theorem horizonEntropyDensity_eq_regulator (G lP : ℝ) (hl : lP ^ 2 = G) :
    horizonEntropyDensity G = 1 / (4 * lP ^ 2) := by
  unfold horizonEntropyDensity
  rw [← hl]
end Wavetime
