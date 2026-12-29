import WavetimeBHNovel.Part09

namespace Wavetime
open Real intervalIntegral MeasureTheory Filter Topology

/-! ## 1. Healing profile and the logarithmic gradient energy -/
open Real Filter Topology

/-! ## 10. The log coefficient is `1`, so `λ = m_P` is derived

`core_energy_log_coeff` (proved in `TestDerive3.lean`) says that at the core cutoff
`a = ξ` the gradient integral is `ln(R/ξ) + ((1-u_c²)/2) ln((1+ξ²/R²)/2)`.
The coefficient of `ln(R/ξ)` is exactly `1`, independent of the floor. With the only
available mass scale `m_P`, the transferred defect energy is therefore
`E(N) = N m_P + m_P N² ln(R/ξ)`: `λ = m_P` is not free. -/
open Real Filter Topology

/-! ## 16. Strict Kelvin maximum, Nyquist patch count, charge ODE -/
open Real Matrix

/-! ## 17. Shear response: the scalar no-go and the minimal geometric principle -/
open Real

/-! ## 18. Parity no-go: tick balance is even, the shear response is odd

The moving cost is `m(1+v²/c²)`, even in `v`, so the horizon tick balance
`c·tick(movingCost m v c) = u` is identical for `+σ` and `-σ`. Any prediction
built from the tick is therefore an even function of the shear. The shear
viscosity is the coefficient of the odd response `ησ`. No even function can
equal it when `η ≠ 0`: the current pillars cannot fix `η`.
-/
open Real

/-! ## 19. TT scattering: unitarity + one-way horizon ⇒ χ = 1

A two-port TT junction with coupling `χ` has reflection `r = (1-χ)/(1+χ)` and
transmission `t = 2√χ/(1+χ)`, so `r² + t² = 1` (flux conservation). The
horizon is one-way (directed tick), so the transmitted part is absorbed with
no reflection: `t² = 1`. That forces `χ = 1`, hence `D_shear = r_S` and
`η/s = 1/(4π)`.
-/
open Real intervalIntegral MeasureTheory Filter Topology

/-! ## 20. The tick profile from the mass cost: ξ and u_c are not free

The mass cost at radius `r` is `GM/(rc²)`. Hence the tick is
`tick(GM/(rc²)) = r/(r + GM/c²)`, a derived profile with no model shape.
At the UV cutoff `r = l_P` and `M = N m_P`, `GM/c² = N l_P`, so the floor is
`u_c = 1/(1+N)`. The core size is the UV length `l_P`.
-/
open Real Filter Topology Matrix

/-! ## 26. The tensor tick equation on the weave -/
/-- The tensor tick equation: each TT polarization solves the base wavetime
wave equation. This is the TT sector of `Δ²_tick φ = c² Δ_space φ`. -/
def SatisfiesTTEquation {P : Type*} [Fintype P] (W : Weave P) (c : ℝ)
    (h : TTField P) : Prop :=
  SatisfiesWavetimeEquation W c h.plus ∧ SatisfiesWavetimeEquation W c h.cross
/-- The TT strain matrix of a TT field at a patch and tick. -/
noncomputable def ttStrain (h : TTField (Fin 1)) (p : Fin 1) (n : ℕ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  h.plus p n • plus + h.cross p n • cross
/-- The TT strain is exactly a pair of polarizations: the tensor tick
equation has exactly two components. -/
theorem ttStrain_decompose (h : TTField (Fin 1)) (p : Fin 1) (n : ℕ) :
    ttStrain h p n = h.plus p n • plus + h.cross p n • cross := rfl

/-! ## 27. Flux and impedance of a TT plane wave -/
/-- Time derivative of the right-moving plane wave. -/
theorem deriv_tt_time (k c x t : ℝ) :
    deriv (fun t => Real.sin (k * x - k * c * t)) t
      = -k * c * Real.cos (k * x - k * c * t) := by
  have hg : deriv (fun t : ℝ => k * x - k * c * t) t = -k * c := by
    rw [deriv_const_sub, deriv_const_mul (k * c) (by fun_prop), deriv_id'']
    ring
  rw [show (fun t => Real.sin (k * x - k * c * t))
      = Real.sin ∘ (fun t => k * x - k * c * t) from rfl]
  rw [deriv_comp t Real.differentiableAt_sin (by fun_prop), Real.deriv_sin, hg]
  ring
/-- Space derivative of the right-moving plane wave. -/
theorem deriv_tt_space (k c x t : ℝ) :
    deriv (fun x => Real.sin (k * x - k * c * t)) x
      = k * Real.cos (k * x - k * c * t) := by
  have hg : deriv (fun x : ℝ => k * x - k * c * t) x = k := by
    rw [deriv_sub_const, deriv_const_mul k (by fun_prop), deriv_id'']
    ring
  rw [show (fun x => Real.sin (k * x - k * c * t))
      = Real.sin ∘ (fun x => k * x - k * c * t) from rfl]
  rw [deriv_comp x Real.differentiableAt_sin (by fun_prop), Real.deriv_sin, hg]
  ring
/-- **TT energy flux.** For a right-moving TT plane wave the energy flux is
`F = -c² ḣ h' = c ḣ²`: the characteristic impedance of the tensor tick
equation is `c`. -/
theorem tt_energy_flux (k c x t : ℝ) :
    -c ^ 2 * deriv (fun t => Real.sin (k * x - k * c * t)) t
        * deriv (fun x => Real.sin (k * x - k * c * t)) x
      = c * (deriv (fun t => Real.sin (k * x - k * c * t)) t) ^ 2 := by
  rw [deriv_tt_time, deriv_tt_space]
  ring
/-- The impedance is the flux per unit strain rate squared. -/
noncomputable def ttImpedance (c : ℝ) : ℝ := c
/-- Hence the TT impedance of the weave is the local light speed. -/
theorem tt_impedance_eq (k c x t : ℝ) (h : deriv (fun t => Real.sin (k * x - k * c * t)) t ≠ 0) :
    (-c ^ 2 * deriv (fun t => Real.sin (k * x - k * c * t)) t
        * deriv (fun x => Real.sin (k * x - k * c * t)) x)
      / (deriv (fun t => Real.sin (k * x - k * c * t)) t) ^ 2 = ttImpedance c := by
  rw [tt_energy_flux]
  unfold ttImpedance
  exact mul_div_cancel_right₀ c (pow_ne_zero 2 h)
open Real Filter Topology

/-! ## 28. TT stiffness from the horizon mode count -/
/-- The horizon UV cell: one mode per `16πl_P²`. -/
noncomputable def uvCellArea (lP : ℝ) : ℝ := 16 * Real.pi * lP ^ 2
/-- One canonical TT mode per cell: the TT stiffness per unit area. The
canonical normalization is that of the base wave equation, whose kinetic term
is `ḣ²/2`. -/
noncomputable def ttStiffnessPerArea (lP : ℝ) : ℝ := 1 / uvCellArea lP
/-- The entropy density is `4π` nats per cell. -/
theorem entropy_density_eq_four_pi_over_cell (lP : ℝ) (hlP : lP ≠ 0) :
    horizonEntropyDensity (lP ^ 2) = 4 * Real.pi / uvCellArea lP := by
  unfold horizonEntropyDensity uvCellArea
  field_simp
  ring
/-- Hence the TT stiffness per area is the entropy density over `4π`: one
canonical stiffness per mode, `4π` nats per mode. -/
theorem ttStiffness_eq_entropy_over_four_pi (lP : ℝ) (hlP : lP ≠ 0) :
    ttStiffnessPerArea lP = horizonEntropyDensity (lP ^ 2) / (4 * Real.pi) := by
  rw [entropy_density_eq_four_pi_over_cell lP hlP]
  unfold ttStiffnessPerArea
  field_simp
/-- With unit impedance at the matched horizon (`tt_impedance_eq` with
`c = 1`), the TT stiffness per area is `1/(16πG)`. This is a statement about the
stiffness only; it does not mention `η`. The identification `η =` stiffness is
`eta_eq_ttStiffness_of_absorption`, which uses the absorbed TT flux. -/
theorem eta_eq_inv_sixteen_pi_G (lP G : ℝ) (hlP : lP ≠ 0) (hl : lP ^ 2 = G) :
    ttStiffnessPerArea lP * 1 = 1 / (16 * Real.pi * G) := by
  unfold ttStiffnessPerArea uvCellArea
  rw [← hl]
  field_simp
/-- The TT flux normalization is the mode-count stiffness: at `c = 1` and
`l_P² = G`, `ttFlux = ttStiffnessPerArea · ḣ²`. The flux normalization is
therefore not an independent input. -/
theorem ttFlux_eq_stiffness (lP G hdot : ℝ) (hlP : lP ≠ 0) (hl : lP ^ 2 = G) :
    ttFlux 1 G hdot = ttStiffnessPerArea lP * hdot ^ 2 := by
  unfold ttFlux ttStiffnessPerArea uvCellArea
  rw [← hl]
  field_simp
/-- **The shear viscosity is the TT stiffness.** The TT flux absorbed at the
matched horizon is dissipated by the shear stress, `ttFlux 1 G ḣ = η ḣ²`; the
flux normalization is the mode-count stiffness; hence `η = ttStiffnessPerArea`.
This is the bridge that the stiffness value alone does not supply: it uses the
absorption relation, i.e. the definition of `η` as the dissipative coefficient. -/
theorem eta_eq_ttStiffness_of_absorption (lP G η hdot : ℝ)
    (hlP : lP ≠ 0) (hl : lP ^ 2 = G) (hh : hdot ≠ 0)
    (h : ttFlux 1 G hdot = shearDissipation η hdot) :
    η = ttStiffnessPerArea lP := by
  have hflux := ttFlux_eq_stiffness lP G hdot hlP hl
  unfold shearDissipation at h
  rw [hflux] at h
  have hh2 : hdot ^ 2 ≠ 0 := pow_ne_zero 2 hh
  exact (mul_right_cancel₀ hh2 h).symm
/-- `η = 1/(16πG)` from the absorption bridge and the stiffness value: the
statement now contains `η` and is derived through `η = ttStiffnessPerArea`. -/
theorem eta_eq_inv_sixteen_pi_G_of_absorption (lP G η hdot : ℝ)
    (hlP : lP ≠ 0) (hl : lP ^ 2 = G) (hh : hdot ≠ 0)
    (h : ttFlux 1 G hdot = shearDissipation η hdot) :
    η = 1 / (16 * Real.pi * G) := by
  rw [eta_eq_ttStiffness_of_absorption lP G η hdot hlP hl hh h]
  have hstiff := eta_eq_inv_sixteen_pi_G lP G hlP hl
  simpa using hstiff
/-- Therefore TT-stiffness/s = `1/(4π)`. The viscosity version is
`eta_over_s_from_absorption_bridge`. -/
theorem eta_over_s_from_tt_mode_count (lP G : ℝ) (hlP : lP ≠ 0) (hl : lP ^ 2 = G) :
    (ttStiffnessPerArea lP * 1) / horizonEntropyDensity G = 1 / (4 * Real.pi) := by
  have hG : G ≠ 0 := by
    rw [← hl]
    positivity
  rw [eta_eq_inv_sixteen_pi_G lP G hlP hl]
  exact eta_over_s G hG
/-- `η/s = 1/(4π)` from the absorption bridge: the viscosity is the stiffness,
and the stiffness over the entropy density is the membrane ratio. -/
theorem eta_over_s_from_absorption_bridge (lP G η hdot : ℝ)
    (hlP : lP ≠ 0) (hl : lP ^ 2 = G) (hh : hdot ≠ 0)
    (h : ttFlux 1 G hdot = shearDissipation η hdot) :
    η / horizonEntropyDensity G = 1 / (4 * Real.pi) := by
  rw [eta_eq_ttStiffness_of_absorption lP G η hdot hlP hl hh h]
  simpa using eta_over_s_from_tt_mode_count lP G hlP hl

/-! ## 29. Shear stress from the TT action

The TT stress is the canonical momentum conjugate to the strain rate, i.e. the
derivative of the TT action density. Viscosity is then *defined* by the stress,
`η = σ/ḣ`, and the flux is the dissipated power `σḣ = ηḣ²` as a theorem. -/
/-- Canonical TT Lagrangian density (one polarization), before the
Einstein-Hilbert normalization: `L = ḣ²/2 - c²h'²/2`. -/
noncomputable def ttLagrangian (c hdot hx : ℝ) : ℝ := hdot ^ 2 / 2 - c ^ 2 * hx ^ 2 / 2
/-- The TT action density with the gravitational normalization `1/(16πG)`. -/
noncomputable def ttActionDensity (G c hdot hx : ℝ) : ℝ :=
  (1 / (16 * Real.pi * G)) * ttLagrangian c hdot hx
/-- The shear stress is the canonical momentum conjugate to the strain rate:
`σ = ∂L/∂ḣ = ḣ/(16πG)`. This is a derivative of the action density, not a
definition of `η`. -/
theorem ttActionDensity_hasDerivAt (G c hdot hx : ℝ) :
    HasDerivAt (fun v => ttActionDensity G c v hx) (hdot / (16 * Real.pi * G)) hdot := by
  unfold ttActionDensity ttLagrangian
  have h1 : HasDerivAt (fun v : ℝ => v ^ 2 / 2) hdot hdot := by
    simpa using ((hasDerivAt_id hdot).pow 2).div_const 2
  have h2 : HasDerivAt (fun v : ℝ => v ^ 2 / 2 - c ^ 2 * hx ^ 2 / 2) hdot hdot :=
    h1.sub_const _
  have h3 := h2.const_mul (1 / (16 * Real.pi * G))
  convert h3 using 1
  ring
/-- The shear stress of the TT action. -/
noncomputable def ttStress (G hdot : ℝ) : ℝ := hdot / (16 * Real.pi * G)
/-- The stress is the derivative of the action density with respect to the
strain rate. -/
theorem ttStress_eq_deriv (G c hdot hx : ℝ) :
    ttStress G hdot = deriv (fun v => ttActionDensity G c v hx) hdot :=
  (ttActionDensity_hasDerivAt G c hdot hx).deriv.symm
end Wavetime
