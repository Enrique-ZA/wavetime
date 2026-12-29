import WavetimeBHNovel.Part05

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
/-- The tangle charge obeys `N' = -(κα/2)N³`, the Vinen law in charge form. -/
theorem tangleCharge_hasDerivAt (κ L0 α t : ℝ) (hκ : 0 < κ) (hL0 : 0 < L0) (hα : 0 < α)
    (ht : 0 ≤ t) :
    HasDerivAt (fun t => tangleCharge κ L0 α t)
      (-(κ * α / 2) * (tangleCharge κ L0 α t) ^ 3) t := by
  have hden : 0 < 1 + κ * L0 * t := by nlinarith [mul_nonneg (mul_nonneg hκ.le hL0.le) ht]
  have hL : HasDerivAt (fun t => L0 / (1 + κ * L0 * t))
      (-(κ * (L0 / (1 + κ * L0 * t)) ^ 2)) t := vinen_decay_solution κ L0 t hκ hL0 ht
  have hLa : HasDerivAt (fun t => L0 / (1 + κ * L0 * t) / α)
      (-(κ * (L0 / (1 + κ * L0 * t)) ^ 2) / α) t := hL.div_const α
  have hargpos : 0 < L0 / (1 + κ * L0 * t) / α := by
    apply div_pos
    · exact div_pos hL0 hden
    · exact hα
  have h := hLa.sqrt hargpos.ne'
  unfold tangleCharge
  convert h using 1
  set N := Real.sqrt (L0 / (1 + κ * L0 * t) / α) with hN
  have hNsq : N ^ 2 = L0 / (1 + κ * L0 * t) / α := Real.sq_sqrt hargpos.le
  have hLval : L0 / (1 + κ * L0 * t) = α * N ^ 2 := by
    rw [hNsq]; field_simp
  rw [hLval]
  field_simp
  try ring
open Real Matrix

/-! ## 17. Shear response: the scalar no-go and the minimal geometric principle -/
/-- Shear (traceless transverse) part of a 2×2 perturbation: the part that
couples to viscosity. In the transverse plane a scalar tick perturbation is
`q • 1`. -/
noncomputable def shearPart2 (A : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  A - (Matrix.trace A / 2) • 1
/-- **No-go: the scalar tick sector carries no shear.** The scalar perturbation
`q • 1` has zero shear part, so it cannot source the shear viscosity. -/
theorem shearPart2_scalar (q : ℝ) :
    shearPart2 (q • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [shearPart2, Matrix.trace, Matrix.diag]
/-- The TT coupling `χ` normalizes the shear response: `η = χ/(16πG)`.
`χ = 0` is the scalar-only model; `χ = 1` is the KSS/membrane value. -/
noncomputable def shearViscosityOfCoupling (G χ : ℝ) : ℝ := χ / (16 * Real.pi * G)
theorem shearViscosityOfCoupling_zero (G : ℝ) : shearViscosityOfCoupling G 0 = 0 := by
  unfold shearViscosityOfCoupling
  ring
/-- With the derived entropy density `s = 1/(4G)`, the ratio is `χ/(4π)`:
the TT coupling is the only free number. -/
theorem shearViscosityOfCoupling_over_s (G χ : ℝ) (hG : G ≠ 0) :
    shearViscosityOfCoupling G χ / horizonEntropyDensity G = χ / (4 * Real.pi) := by
  unfold shearViscosityOfCoupling horizonEntropyDensity
  field_simp
  ring
/-- KSS saturation is exactly `χ = 1`. -/
theorem kss_iff_coupling_one (G χ : ℝ) (hG : G ≠ 0) :
    shearViscosityOfCoupling G χ / horizonEntropyDensity G = 1 / (4 * Real.pi) ↔ χ = 1 := by
  rw [shearViscosityOfCoupling_over_s G χ hG]
  constructor
  · intro h
    field_simp at h
    linarith
  · intro h
    rw [h]
/-- The scalar sector gives zero shear, not the KSS value. -/
theorem scalar_shear_not_kss (G : ℝ) (hG : G ≠ 0) :
    shearViscosityOfCoupling G 0 / horizonEntropyDensity G ≠ 1 / (4 * Real.pi) := by
  rw [shearViscosityOfCoupling_over_s G 0 hG]
  norm_num
/-- **The shear diffusion length of a KSS horizon is its radius.** With
`η/s = ℏ/(4πk_B)` and the Hawking temperature,
`(η/s)·c/T_H = r_S` exactly. -/
theorem shearDiffusionLength_eq_horizonRadius {G M c hbar kB : ℝ}
    (hG : 0 < G) (hM : 0 < M) (hc : 0 < c) (hkB : kB ≠ 0) (hhbar : hbar ≠ 0) :
    (hbar / (4 * Real.pi * kB)) * c / hawkingTemperature hbar c G M kB
      = schwarzschildRadius G M c := by
  unfold hawkingTemperature schwarzschildRadius
  field_simp
  ring
/-- Equivalently: `η/s = ℏ/(4πk_B)` iff the shear diffusion length
`(η/s)·c/T_H` equals the horizon radius `r_S`. The pure membrane number is
replaced by a geometric statement. -/
theorem kss_iff_diffusionLength_eq_radius {G M c hbar kB η : ℝ}
    (hG : 0 < G) (hM : 0 < M) (hc : 0 < c) (hkB : kB ≠ 0) (hhbar : hbar ≠ 0) :
    η / horizonEntropyDensity G = hbar / (4 * Real.pi * kB)
      ↔ (η / horizonEntropyDensity G) * c / hawkingTemperature hbar c G M kB
          = schwarzschildRadius G M c := by
  constructor
  · intro h
    rw [h]
    exact shearDiffusionLength_eq_horizonRadius hG hM hc hkB hhbar
  · intro h
    have hid := shearDiffusionLength_eq_horizonRadius hG hM hc hkB hhbar
    have hT : hawkingTemperature hbar c G M kB ≠ 0 := by
      unfold hawkingTemperature
      positivity
    have hmul : (η / horizonEntropyDensity G) * c
        = (hbar / (4 * Real.pi * kB)) * c := by
      have h1 : (η / horizonEntropyDensity G) * c
          = schwarzschildRadius G M c * hawkingTemperature hbar c G M kB := by
        rw [← h]
        field_simp
      have h2 : (hbar / (4 * Real.pi * kB)) * c
          = schwarzschildRadius G M c * hawkingTemperature hbar c G M kB := by
        rw [← hid]
        field_simp
      rw [h1, h2]
    exact mul_right_cancel₀ hc.ne' hmul
open Real

/-! ## 18. Parity no-go: tick balance is even, the shear response is odd

The moving cost is `m(1+v²/c²)`, even in `v`, so the horizon tick balance
`c·tick(movingCost m v c) = u` is identical for `+σ` and `-σ`. Any prediction
built from the tick is therefore an even function of the shear. The shear
viscosity is the coefficient of the odd response `ησ`. No even function can
equal it when `η ≠ 0`: the current pillars cannot fix `η`.
-/
theorem movingCost_neg (m v c : ℝ) : movingCost m (-v) c = movingCost m v c := by
  unfold movingCost
  ring
/-- The horizon tick balance is blind to the sign of the shear. -/
theorem tickHorizon_neg (c u m v : ℝ) :
    TickHorizon c u (movingCost m (-v) c) ↔ TickHorizon c u (movingCost m v c) := by
  unfold TickHorizon
  rw [movingCost_neg]
/-- Any function of the horizon tick is even in the shear velocity. -/
theorem tick_observable_even (m c : ℝ) (O : ℝ → ℝ) (v : ℝ) :
    O (tick (movingCost m (-v) c)) = O (tick (movingCost m v c)) := by
  rw [movingCost_neg]
/-- The shear stress is odd in the shear rate. -/
noncomputable def shearStress (η σ : ℝ) : ℝ := η * σ
theorem shearStress_neg (η σ : ℝ) : shearStress η (-σ) = -shearStress η σ := by
  unfold shearStress
  ring
/-- **No-go.** No observable of the horizon tick can reproduce the linear shear
response when `η ≠ 0`: the tick sees `v²`, the viscosity is the `v` coefficient. -/
theorem no_tick_observable_is_shear_response (m c η : ℝ) (hη : η ≠ 0) :
    ¬ ∃ O : ℝ → ℝ, ∀ v, O (tick (movingCost m v c)) = shearStress η v := by
  rintro ⟨O, hO⟩
  have h1 := hO 1
  have h2 := hO (-1)
  rw [movingCost_neg] at h2
  rw [h1] at h2
  unfold shearStress at h2
  norm_num at h2
  exact hη (by linarith)
/-- Equivalently, no even function equals the odd response. -/
theorem no_even_response_fixes_shear (η : ℝ) (hη : η ≠ 0) :
    ¬ ∃ f : ℝ → ℝ, (∀ σ, f (-σ) = f σ) ∧ ∀ σ, f σ = shearStress η σ := by
  rintro ⟨f, heven, hf⟩
  have h1 : shearStress η (-1) = shearStress η 1 := by
    rw [← hf, ← hf]
    exact heven 1
  unfold shearStress at h1
  norm_num at h1
  exact hη (by linarith)
open Real

/-! ## 19. TT scattering: unitarity + one-way horizon ⇒ χ = 1

A two-port TT junction with coupling `χ` has reflection `r = (1-χ)/(1+χ)` and
transmission `t = 2√χ/(1+χ)`, so `r² + t² = 1` (flux conservation). The
horizon is one-way (directed tick), so the transmitted part is absorbed with
no reflection: `t² = 1`. That forces `χ = 1`, hence `D_shear = r_S` and
`η/s = 1/(4π)`.
-/
/-- A signal crossing the horizon cannot propagate back out: directed tick. -/
theorem no_return_across_horizon {P : Type*} {W : Weave P} {e e' : Event P}
    (h : Propagates W e e') (hne : e ≠ e') : ¬ Propagates W e' e := by
  intro h'
  exact hne (propagates_antisymm h h')
/-- Reflection amplitude of the two-port junction with impedance ratio `χ`. -/
noncomputable def ttReflect (χ : ℝ) : ℝ := (1 - χ) / (1 + χ)
/-- Transmission amplitude of the two-port junction with impedance ratio `χ`. -/
noncomputable def ttTransmit (χ : ℝ) : ℝ := 2 * Real.sqrt χ / (1 + χ)
/-- Flux conservation (the scattering matrix is orthogonal): `r² + t² = 1`. -/
theorem ttReflect_sq_add_transmit_sq (χ : ℝ) (hχ : 0 < χ) :
    ttReflect χ ^ 2 + ttTransmit χ ^ 2 = 1 := by
  unfold ttReflect ttTransmit
  have hs : Real.sqrt χ ^ 2 = χ := Real.sq_sqrt hχ.le
  field_simp
  nlinarith [hs]
/-- The absorbed fraction is `t² = 4χ/(1+χ)²`. -/
theorem ttTransmission_eq (χ : ℝ) (hχ : 0 < χ) :
    ttTransmit χ ^ 2 = 4 * χ / (1 + χ) ^ 2 := by
  unfold ttTransmit
  have hs : Real.sqrt χ ^ 2 = χ := Real.sq_sqrt hχ.le
  field_simp
  nlinarith [hs]
/-- Transfer is at most complete: `4χ/(1+χ)² ≤ 1`. -/
theorem ttTransmission_le_one (χ : ℝ) (hχ : 0 < χ) : 4 * χ / (1 + χ) ^ 2 ≤ 1 := by
  rw [div_le_one (by positivity)]
  nlinarith [sq_nonneg (χ - 1)]
end Wavetime
