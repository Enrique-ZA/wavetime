import WavetimeBHNovel.Part02

namespace Wavetime
open Real intervalIntegral MeasureTheory Filter Topology

/-! ## 1. Healing profile and the logarithmic gradient energy -/
/-- **Spacing mismatch with the ringdown tower.** The ringdown tower has constant
spacing `Δf/f = 1/(2N)`; the Kelvin shape does not: at `x = 1/4`,
`F(1/2)-F(1/4) ≠ F(1)-F(1/2)`. The two spectra are not the same spectrum.
-/
theorem kelvin_spacing_not_constant :
    kelvinF (2 * (1 / 4)) - kelvinF (1 / 4) ≠ kelvinF (4 * (1 / 4)) - kelvinF (2 * (1 / 4)) := by
  unfold kelvinF
  norm_num
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    ring
  rw [h4]
  have h2 : Real.log 2 ≠ 0 := by
    intro h
    have := Real.exp_log (by norm_num : (0:ℝ) < 2)
    rw [h, Real.exp_zero] at this
    norm_num at this
  intro hcon
  field_simp at hcon
  nlinarith

/-! ## 7. Membrane two-fluid: `η/s = 1/(4π)` -/
/-- Shear viscosity of the horizon membrane, `η = 1/(16πG)`. -/
noncomputable def membraneViscosity (G : ℝ) : ℝ := 1 / (16 * Real.pi * G)
/-- Entropy density of the horizon membrane, `s = 1/(4G)`. -/
noncomputable def horizonEntropyDensity (G : ℝ) : ℝ := 1 / (4 * G)
/-- **`η/s = 1/(4π)`.** The two membrane coefficients are each `1/G` times a
dimensionless number, so their ratio is independent of `G`, `ℏ` and `c` and
saturates the KSS value.
-/
theorem eta_over_s (G : ℝ) (hG : G ≠ 0) :
    membraneViscosity G / horizonEntropyDensity G = 1 / (4 * Real.pi) := by
  unfold membraneViscosity horizonEntropyDensity
  field_simp
  norm_num
/-- The ratio is scale invariant: it is the same for every unit of `G`. This is
the transfer rule in action: only the dimensionless ratio crosses.
-/
theorem eta_over_s_scale_invariant (G lam : ℝ) (hG : G ≠ 0) (hlam : lam ≠ 0) :
    membraneViscosity (lam * G) / horizonEntropyDensity (lam * G)
      = membraneViscosity G / horizonEntropyDensity G := by
  rw [eta_over_s _ (mul_ne_zero hlam hG), eta_over_s G hG]
/-- If the normal component carries entropy density `1/(4G)` and Planck area is
`l_P² = G` (geometric units), the two-fluid entropy is the area law. What is
missing to derive it is a count of normal-component modes per horizon cell.
-/
theorem two_fluid_entropy_eq_area_law (G A lP : ℝ) (hl : lP ^ 2 = G) :
    horizonEntropyDensity G * A = A / (4 * lP ^ 2) := by
  unfold horizonEntropyDensity
  rw [← hl]
  ring

/-! ## 8. Reconnection and evaporation: charge conservation and tangle kinetics -/
/-- A defect and its conjugate can annihilate: windings add to zero. -/
theorem pair_annihilation {Θ Ψ : ℝ → ℝ} {N : ℝ}
    (hΘ : HasWinding Θ N) (hΨ : HasWinding Ψ (-N)) :
    HasWinding (fun x => Θ x + Ψ x) 0 := by
  have h := hasWinding_add hΘ hΨ
  simpa using h
/-- **Reconnection conserves charge.** Two defects of charges `N₁, N₂` may
reconnect into a new pair with the same individual charges: the total winding
`N₁ + N₂` is the same before and after.
-/
theorem reconnection_charge_conserved {Θ₁ Θ₂ Ψ₁ Ψ₂ : ℝ → ℝ} {N₁ N₂ : ℝ}
    (h₁ : HasWinding Θ₁ N₁) (h₂ : HasWinding Θ₂ N₂)
    (h₁' : HasWinding Ψ₁ N₁) (h₂' : HasWinding Ψ₂ N₂) :
    HasWinding (fun x => Θ₁ x + Θ₂ x) (N₁ + N₂) ∧
      HasWinding (fun x => Ψ₁ x + Ψ₂ x) (N₁ + N₂) :=
  ⟨hasWinding_add h₁ h₂, hasWinding_add h₁' h₂'⟩
/-- **A knot never evaporates to nothing along a continuous single-valued path**:
the winding is constant, so a nonzero charge stays nonzero. Charge can only go
away by being released to the weave or cancelled in pairs.
-/
theorem winding_never_vanishes {Θ : ℝ → ℝ → ℝ} {N : ℝ → ℝ}
    (hN : ∀ s, HasWinding (Θ s) (N s)) (hsv : ∀ s, PhaseSingleValued (Θ s))
    (hcont : Continuous N) {s t : ℝ} (h0 : N s ≠ 0) : N t ≠ 0 := by
  rw [← winding_homotopy_invariant hN hsv hcont s t]
  exact h0
/-- **Merger entropy gain.** Merging windings `N₁, N₂` of the same sign gives
`ΔS = 8πN₁N₂ ≥ 0`: the second law reduces to the sign condition on the product.
-/
theorem merger_entropy_gain (N1 N2 : ℝ) (_h : 0 ≤ N1 * N2) :
    4 * Real.pi * (N1 + N2) ^ 2 - 4 * Real.pi * N1 ^ 2 - 4 * Real.pi * N2 ^ 2
      = 8 * Real.pi * N1 * N2 := by
  ring
/-- The merged entropy is at least the sum (second law for like-signed charges). -/
theorem merger_entropy_monotone (N1 N2 : ℝ) (h : 0 ≤ N1 * N2) :
    4 * Real.pi * N1 ^ 2 + 4 * Real.pi * N2 ^ 2 ≤ 4 * Real.pi * (N1 + N2) ^ 2 := by
  have h' := merger_entropy_gain N1 N2 h
  have h2 : 0 ≤ 8 * Real.pi * N1 * N2 := by nlinarith [h, Real.pi_pos]
  linarith
/-- **Vinen tangle kinetics.** The reconnection-driven line density obeys
`dL/dt = -κL²`, whose solution is `L(t) = L₀/(1+κL₀t)`: the ultraquantum
`t⁻¹` decay shape. The shape is dimensionless and transfers; the rate `κ`
does not (it carries the circulation quantum).
-/
theorem vinen_decay_solution (κ L0 t : ℝ) (hκ : 0 < κ) (hL0 : 0 < L0) (ht : 0 ≤ t) :
    HasDerivAt (fun t => L0 / (1 + κ * L0 * t))
      (-(κ * (L0 / (1 + κ * L0 * t)) ^ 2)) t := by
  have hden : 0 < 1 + κ * L0 * t := by positivity
  have hlin : HasDerivAt (fun t : ℝ => 1 + κ * L0 * t) (κ * L0) t := by
    have h := ((hasDerivAt_id t).const_mul (κ * L0)).const_add 1
    simpa [mul_comm] using h
  have h := (hasDerivAt_const (x := t) L0).div hlin hden.ne'
  convert h using 1
  field_simp
  ring
/-- The tangle density stays positive for all time: evaporation is asymptotic,
never a finite-time disappearance. This is the kinetic shadow of winding
conservation. -/
theorem vinen_decay_pos (κ L0 t : ℝ) (hκ : 0 < κ) (hL0 : 0 < L0) (ht : 0 ≤ t) :
    0 < L0 / (1 + κ * L0 * t) := by
  positivity

/-! ## 9. The core integral exactly: finite at `a = ξ`, divergent only as `a → 0` -/
theorem tickProfile_sq (uc ξ r : ℝ) :
    (tickProfile uc ξ r) ^ 2 = (uc ^ 2 * ξ ^ 2 + r ^ 2) / (ξ ^ 2 + r ^ 2) := by
  unfold tickProfile
  rw [Real.sq_sqrt]
  positivity
theorem tickProfile_core_integrand (uc ξ r : ℝ) (hξ : 0 < ξ) (hr : r ≠ 0) :
    (tickProfile uc ξ r) ^ 2 / r
      = uc ^ 2 / r + (1 - uc ^ 2) * (r / (ξ ^ 2 + r ^ 2)) := by
  rw [tickProfile_sq]
  have hden : ξ ^ 2 + r ^ 2 ≠ 0 := by positivity
  field_simp
  ring
theorem tickProfile_core_integral (uc ξ a R : ℝ) (hξ : 0 < ξ) (huc : 0 ≤ uc)
    (ha : 0 < a) (haR : a ≤ R) :
    ∫ r in a..R, (tickProfile uc ξ r) ^ 2 / r
      = uc ^ 2 * Real.log (R / a)
        + (1 - uc ^ 2) / 2 * Real.log ((R ^ 2 + ξ ^ 2) / (a ^ 2 + ξ ^ 2)) := by
  have hcongr : ∀ r ∈ Set.uIcc a R, (tickProfile uc ξ r) ^ 2 / r
      = uc ^ 2 / r + (1 - uc ^ 2) * (r / (ξ ^ 2 + r ^ 2)) := by
    intro r hr
    have hmem : r ∈ Set.Icc a R := by rwa [Set.uIcc_of_le haR] at hr
    have hr0 : r ≠ 0 := (lt_of_lt_of_le ha hmem.1).ne'
    exact tickProfile_core_integrand uc ξ r hξ hr0
  rw [intervalIntegral.integral_congr hcongr]
  have hderiv : ∀ r ∈ Set.uIcc a R,
      HasDerivAt (fun r => uc ^ 2 * Real.log r + (1 - uc ^ 2) / 2 * Real.log (ξ ^ 2 + r ^ 2))
        (uc ^ 2 / r + (1 - uc ^ 2) * (r / (ξ ^ 2 + r ^ 2))) r := by
    intro r hr
    have hmem : r ∈ Set.Icc a R := by rwa [Set.uIcc_of_le haR] at hr
    have hr0 : 0 < r := lt_of_lt_of_le ha hmem.1
    have h1 : HasDerivAt (fun r => uc ^ 2 * Real.log r) (uc ^ 2 / r) r := by
      have h := (Real.hasDerivAt_log hr0.ne').const_mul (uc ^ 2)
      simpa [div_eq_mul_inv, mul_comm] using h
    have h2 : HasDerivAt (fun r => (1 - uc ^ 2) / 2 * Real.log (ξ ^ 2 + r ^ 2))
        ((1 - uc ^ 2) * (r / (ξ ^ 2 + r ^ 2))) r := by
      have hlog : HasDerivAt (fun r => Real.log (ξ ^ 2 + r ^ 2))
          ((2 * r) / (ξ ^ 2 + r ^ 2)) r := by
        have hpoly : HasDerivAt (fun r => ξ ^ 2 + r ^ 2) (2 * r) r := by
          have := (hasDerivAt_pow 2 r).const_add (ξ ^ 2)
          simpa using this
        exact hpoly.log (by positivity)
      have h := hlog.const_mul ((1 - uc ^ 2) / 2)
      convert h using 1
      field_simp
    exact h1.add h2
  have hint : IntervalIntegrable
      (fun r => uc ^ 2 / r + (1 - uc ^ 2) * (r / (ξ ^ 2 + r ^ 2))) volume a R := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.add
    · apply ContinuousOn.div continuousOn_const continuousOn_id
      intro r hr
      have hmem : r ∈ Set.Icc a R := by rwa [Set.uIcc_of_le haR] at hr
      exact (lt_of_lt_of_le ha hmem.1).ne'
    · apply ContinuousOn.mul continuousOn_const
      apply ContinuousOn.div continuousOn_id
      · exact continuousOn_const.add (continuousOn_pow 2)
      · intro r _
        exact (by positivity : (0 : ℝ) < ξ ^ 2 + r ^ 2).ne'
  have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [hval]
  have hRpos : 0 < R := lt_of_lt_of_le ha haR
  have hlog1 : Real.log R - Real.log a = Real.log (R / a) := by
    rw [Real.log_div hRpos.ne' ha.ne']
  have hlog2 : Real.log (ξ ^ 2 + R ^ 2) - Real.log (ξ ^ 2 + a ^ 2)
      = Real.log ((R ^ 2 + ξ ^ 2) / (a ^ 2 + ξ ^ 2)) := by
    rw [← Real.log_div (by positivity) (by positivity)]
    congr 1
    ring
  rw [show uc ^ 2 * Real.log R + (1 - uc ^ 2) / 2 * Real.log (ξ ^ 2 + R ^ 2)
        - (uc ^ 2 * Real.log a + (1 - uc ^ 2) / 2 * Real.log (ξ ^ 2 + a ^ 2))
      = uc ^ 2 * (Real.log R - Real.log a)
        + (1 - uc ^ 2) / 2 * (Real.log (ξ ^ 2 + R ^ 2) - Real.log (ξ ^ 2 + a ^ 2)) by ring,
    hlog1, hlog2]
end Wavetime
