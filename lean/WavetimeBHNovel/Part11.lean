import WavetimeBHNovel.Part10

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
open Real Filter Topology

/-! ## 28. TT stiffness from the horizon mode count -/
/-- Energy density from the TT action: the Legendre transform `πḣ - L`. -/
noncomputable def ttActionEnergyDensity (G c hdot hx : ℝ) : ℝ :=
  hdot * ttStress G hdot - ttActionDensity G c hdot hx
/-- The action energy density is `(1/(16πG))` times the canonical one. -/
theorem ttActionEnergyDensity_eq (G c hdot hx : ℝ) :
    ttActionEnergyDensity G c hdot hx
      = (1 / (16 * Real.pi * G)) * (hdot ^ 2 / 2 + c ^ 2 * hx ^ 2 / 2) := by
  unfold ttActionEnergyDensity ttActionDensity ttLagrangian ttStress
  ring
/-- Energy flux from the TT action: `F = -c²πh'`. -/
noncomputable def ttActionEnergyFlux (G c hdot hx : ℝ) : ℝ :=
  -c ^ 2 * hdot * hx / (16 * Real.pi * G)
/-- For a right-moving wave `h' = -ḣ/c`, the action flux is `c` times the
action energy density. -/
theorem ttActionEnergyFlux_rightMover (G c hdot : ℝ) (hc : c ≠ 0) :
    ttActionEnergyFlux G c hdot (-hdot / c)
      = c * ttActionEnergyDensity G c hdot (-hdot / c) := by
  unfold ttActionEnergyFlux ttActionEnergyDensity ttActionDensity ttLagrangian ttStress
  field_simp
  ring
/-- At `c = 1` the right-moving action flux is the TT flux `ttFlux`. -/
theorem ttActionEnergyFlux_eq_ttFlux (G hdot : ℝ) (hG : G ≠ 0) :
    ttActionEnergyFlux G 1 hdot (-hdot) = ttFlux 1 G hdot := by
  unfold ttActionEnergyFlux ttFlux
  ring
/-- Viscosity defined by the stress: `η = σ/ḣ`. -/
noncomputable def etaOfTTStress (G hdot : ℝ) : ℝ := ttStress G hdot / hdot
/-- The stress-defined viscosity is `1/(16πG)`. -/
theorem etaOfTTStress_eq (G hdot : ℝ) (hG : G ≠ 0) (hh : hdot ≠ 0) :
    etaOfTTStress G hdot = 1 / (16 * Real.pi * G) := by
  unfold etaOfTTStress ttStress
  field_simp
/-- The TT flux is the dissipated power of the stress: `ttFlux = σ ḣ`. -/
theorem ttFlux_eq_stress_mul (G hdot : ℝ) (hG : G ≠ 0) :
    ttFlux 1 G hdot = ttStress G hdot * hdot := by
  unfold ttFlux ttStress
  field_simp
/-- The stress is the viscous response: `σ = η ḣ`. -/
theorem ttStress_eq_eta_mul (G hdot : ℝ) (hh : hdot ≠ 0) :
    ttStress G hdot = etaOfTTStress G hdot * hdot := by
  unfold etaOfTTStress
  field_simp
/-- **The TT flux is the dissipated power of the shear stress.**
`ttFlux = σ ḣ = η ḣ²`, with `η` defined by the stress. No absorption relation
is assumed. -/
theorem ttFlux_eq_eta_mul (G hdot : ℝ) (hG : G ≠ 0) (hh : hdot ≠ 0) :
    ttFlux 1 G hdot = etaOfTTStress G hdot * hdot ^ 2 := by
  rw [ttFlux_eq_stress_mul G hdot hG, ttStress_eq_eta_mul G hdot hh]
  ring
/-- At the horizon the impedance ratio is `1` (the same impedance on both
sides), so the transmission amplitude squared is `1`: all incident flux is
absorbed by the one-way horizon. -/
theorem ttTransmission_at_horizon {G M c : ℝ} (hG : 0 < G) (hM : 0 < M) (hc : 0 < c) :
    ttTransmit (ttImpedance (c * tick (gravitationalMassCost G M (schwarzschildRadius G M c) c)) /
        ttImpedance (c * tick (gravitationalMassCost G M (schwarzschildRadius G M c) c))) ^ 2 = 1 := by
  have hZ : ttImpedance (c * tick (gravitationalMassCost G M (schwarzschildRadius G M c) c)) ≠ 0 := by
    unfold ttImpedance
    have h1 : gravitationalMassCost G M (schwarzschildRadius G M c) c = 1 / 2 :=
      massCost_at_schwarzschild hG.ne' hM.ne' hc.ne'
    rw [h1, tick_at_horizon]
    positivity
  rw [div_self hZ]
  unfold ttTransmit
  norm_num
/-- Flux absorbed at the horizon: incident flux times the transmission. -/
noncomputable def absorbedFlux (T F : ℝ) : ℝ := T * F
/-- At the matched one-way horizon the absorbed flux is the whole incident
flux. -/
theorem absorbedFlux_at_horizon {G M c F : ℝ} (hG : 0 < G) (hM : 0 < M) (hc : 0 < c) :
    absorbedFlux (ttTransmit (ttImpedance (c * tick (gravitationalMassCost G M (schwarzschildRadius G M c) c)) /
        ttImpedance (c * tick (gravitationalMassCost G M (schwarzschildRadius G M c) c))) ^ 2) F = F := by
  rw [ttTransmission_at_horizon hG hM hc]
  unfold absorbedFlux
  ring
/-- **`η` = TT stiffness**, with `η` defined by the stress, not assumed. -/
theorem etaOfTTStress_eq_ttStiffness (lP G hdot : ℝ) (hlP : lP ≠ 0) (hl : lP ^ 2 = G)
    (hh : hdot ≠ 0) :
    etaOfTTStress G hdot = ttStiffnessPerArea lP := by
  have hG : G ≠ 0 := by rw [← hl]; positivity
  rw [etaOfTTStress_eq G hdot hG hh]
  have hst := eta_eq_inv_sixteen_pi_G lP G hlP hl
  simpa using hst.symm
/-- **`η/s = 1/(4π)`** from the stress-defined viscosity. -/
theorem etaOverS_from_stress (lP G hdot : ℝ) (hlP : lP ≠ 0) (hl : lP ^ 2 = G)
    (hh : hdot ≠ 0) :
    etaOfTTStress G hdot / horizonEntropyDensity G = 1 / (4 * Real.pi) := by
  rw [etaOfTTStress_eq_ttStiffness lP G hdot hlP hl hh]
  simpa using eta_over_s_from_tt_mode_count lP G hlP hl
/-- The TT impedance is the local light speed, hence continuous at the
horizon: the matched junction is a property of the tensor tick equation. -/
theorem tt_impedance_continuous_at_horizon {G M c : ℝ}
    (hG : 0 < G) (hM : 0 < M) (hc : 0 < c) :
    ContinuousAt (fun r => ttImpedance (c * tick (gravitationalMassCost G M r c)))
      (schwarzschildRadius G M c) := by
  have h := horizon_impedance_continuous (z := fun u => c * u) hG hM hc (by fun_prop)
  simpa [ttImpedance] using h
open Real Filter Topology
/-- The TT impedance ratio across the horizon tends to one: no surface layer,
so the horizon junction is matched with no separate continuity premise. -/
theorem tt_impedance_ratio_tendsto {G M c : ℝ} (hG : 0 < G) (hM : 0 < M) (hc : 0 < c) :
    Tendsto (fun ε : ℝ =>
        ttImpedance (c * tick (gravitationalMassCost G M (schwarzschildRadius G M c + ε) c)) /
        ttImpedance (c * tick (gravitationalMassCost G M (schwarzschildRadius G M c - ε) c)))
      (𝓝[>] 0) (𝓝 1) := by
  have h := horizon_impedance_ratio_tendsto_of_tick (z := fun u => c * u)
    hG hM hc (by fun_prop) (by positivity)
  simpa [ttImpedance] using h
open Real Filter Topology Matrix

/-! ## The horizon lattice: background shell and fluctuations -/
/-- The background shell `l = N` carries `2N+1` angular mode pairs. -/
theorem background_shell_count (N : ℕ) :
    Fintype.card (Fin (2 * N + 1)) = 2 * N + 1 :=
  Fintype.card_fin _
/-- The nonzero-`m` modes of the background shell, as a type. -/
abbrev BackgroundVortex (N : ℕ) := {m : Fin (2 * N + 1) // m ≠ 0}
/-- `m ↦ m - 1` identifies the nonzero-`m` background modes with `Fin (2N)`. -/
def backgroundVortexEquiv (N : ℕ) : BackgroundVortex N ≃ Fin (2 * N) where
  toFun m :=
    ⟨m.1.val - 1, by
      have h1 := m.1.isLt
      have h2 : m.1.val ≠ 0 := by
        intro h
        exact m.2 (Fin.ext h)
      omega⟩
  invFun k := ⟨⟨k.1 + 1, by have := k.2; omega⟩, by simp⟩
  left_inv m := by
    have h2 : m.1.val ≠ 0 := by
      intro h
      exact m.2 (Fin.ext h)
    have h1 : 1 ≤ m.1.val := Nat.one_le_iff_ne_zero.mpr h2
    apply Subtype.ext
    apply Fin.ext
    simp [Nat.sub_add_cancel h1]
  right_inv k := by
    apply Fin.ext
    simp
/-- The background shell has exactly `2N` nonzero-`m` modes: the extremal
Feynman vortex count (`vortex_count_extremal`). -/
theorem background_nonzero_count (N : ℕ) :
    Fintype.card (BackgroundVortex N) = 2 * N := by
  rw [Fintype.card_congr (backgroundVortexEquiv N), Fintype.card_fin]
/-- One polarization of the background shell: `2N` vortex modes. With two
polarizations `4N`, and `4N/N² = 4/N` -- the Feynman/UV ratio is the ratio of
background vortex modes to fluctuation modes. -/
theorem background_polarized_ratio (N : ℕ) (hN : N ≠ 0) :
    (2 * (2 * N) : ℝ) / (N : ℝ) ^ 2 = 4 / N := by
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  field_simp
  ring
/-- The background shell with two polarizations carries `4N` vortex modes:
`2` polarizations times `2N` nonzero-`m` modes per polarization. This is the
count that divides the horizon entropy, not `2N`. -/
theorem background_polarized_count (N : ℕ) :
    Fintype.card (BackgroundVortex N × Fin 2) = 4 * N := by
  rw [Fintype.card_prod, background_nonzero_count, Fintype.card_fin]
  ring
/-- Entropy per vortex written with the derived count:
`4πN²/(2·(2N)) = πN`. -/
theorem entropy_per_vortex_of_count (N : ℝ) (hN : N ≠ 0) :
    4 * Real.pi * N ^ 2 / (2 * (2 * N)) = Real.pi * N := by
  have h : (2 : ℝ) * (2 * N) = 4 * N := by ring
  rw [h]
  field_simp
end Wavetime
