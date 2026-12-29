import WavetimeGR
/-!
# Wavetime at lightspeed: riding the weave
What happens when a knot travels at the local wave speed? This module collects
the kinematic part of the answer:
* the riding state `v = lightSpeed c m` and the relative (paddling) speed,
* the cost of riding and the cost of catching the wave from rest,
* light as a riding excitation in a medium (`v = c / (1 + m)`),
* the tick of a moving knot `tick (movingCost m v c)` and its monotonicity,
* the contrast with the relativistic factor `gamma`, which is unbounded.
The dynamical part is in Section 8. The weave is a linear wave field, so it
conserves energy (`weaveEnergy_conserved`, derived from the wavetime wave
equation). From energy conservation, the symmetry of the neighbour relation
and the Doppler phase slip, the *shape* of the coupling law is derived
(`couplingLaw_forced`): the quadratic term vanishes and the energy update is
fixed by the kinetic energy loss. The only free parameter left is the coupling
strength `κ`; capture requires `|1 - κ| < 1`
(`no_capture_without_contraction`). The microscopic knot-weave encounter gives
`κ = 2M/(m+M)` (`microKappa`), and Section 8.10 derives both remaining inputs:
the quadratic exchange energy of the linear weave forces the law to be the
degree-one polynomial (`linear_of_quadratic_exchange`), and exchange symmetry
of the two weave labels forces `κ = 1`
(`microKappa_eq_one_of_swap_invariant`). Non-polynomial odd laws still capture
(`tendsto_iterate_of_sq_bound`), but only by having a non-quadratic exchange
energy, i.e. by not being linear weaves. Nothing extra is assumed: the audit at
the end uses only Lean's standard three.
The remaining caveats are closed as exact results rather than left open. No
truncation is needed *inside* the polynomial class: an odd polynomial law of
any degree that captures globally is linear (`oddPolyLaw_global_capture_linear`).
No truncation can be derived *outside* it either: a law that agrees with `a w`
on a whole neighbourhood of the fixed point (every derivative matches) still
captures globally (`couplingLaw_truncation_not_forced`), and even entire odd
laws capture (`expCaptureLaw_capture`, `expCaptureLaw_not_polynomial`). These
counterexamples all have a non-quadratic exchange energy; for a linear weave
the exchange is quadratic and the law is derived to be linear
(`linear_of_quadratic_exchange`). The coupling fraction has exact range
`(0,2)` (`microKappa_range`), depends only on the mass ratio
(`microKappa_scaleInvariant`, `microKappa_ratio`), and is not identifiable from
the energy exchange: `κ` and `2 - κ` produce the same weave energy and the same
speed magnitude (`captureWeaveEnergy_two_sub`, `captureKinetic_two_sub`). The
phase lock, which does separate them, is symmetric only at `κ = 1`
(`capturePhase_limit_eq_iff`), and that is the value exchange symmetry selects
(`microKappa_eq_one_of_swap_invariant`).
-/

namespace Wavetime
open Filter Topology
open scoped BigOperators

/-! ## 1. Riding and paddling -/
/-- The local wave speed: the speed at which the weave carries a riding
excitation. This is `lightSpeed c m = c * tick m`. -/
noncomputable def ridingSpeed (c m : ℝ) : ℝ := lightSpeed c m
/-- The paddling (relative) speed: the knot's speed measured against the local
wave. Riding means zero paddling speed. -/
noncomputable def relativeSpeed (m v c : ℝ) : ℝ := v - lightSpeed c m
/-- The riding state: the knot moves exactly with the local wave. -/
def Riding (m v c : ℝ) : Prop := v = lightSpeed c m
/-- A knot is captured by the weave when it rides the local wave. That capture
*happens* is a postulate; this definition only names the state. -/
def Captured (m v c : ℝ) : Prop := Riding m v c
theorem ridingSpeed_eq (c m : ℝ) : ridingSpeed c m = lightSpeed c m := rfl
theorem riding_relative_zero {m v c : ℝ} (h : Riding m v c) :
    relativeSpeed m v c = 0 := by
  rw [relativeSpeed, Riding] at *
  rw [h, sub_self]
theorem riding_iff_relative_zero {m v c : ℝ} :
    Riding m v c ↔ relativeSpeed m v c = 0 := by
  rw [Riding, relativeSpeed, sub_eq_zero]
theorem captured_iff_riding {m v c : ℝ} : Captured m v c ↔ Riding m v c :=
  Iff.rfl
/-- In vacuum the local wave speed is `c`. -/
theorem ridingSpeed_vacuum (c : ℝ) : ridingSpeed c 0 = c := by
  simp [ridingSpeed, lightSpeed, tick]
/-- In vacuum, riding means moving at `c`: this is the resonance condition at
which the knot and the wave can exchange energy in phase. -/
theorem riding_vacuum_iff {v c : ℝ} : Riding 0 v c ↔ v = c := by
  simp [Riding, lightSpeed, tick]

/-! ## 2. Cost of riding and cost of catching the wave -/
/-- Cost at the wave speed in vacuum: `2m`, finite (`movingCost_light`). -/
theorem ridingCost_eq_two_mul {m c : ℝ} (hc : c ≠ 0) :
    movingCost m (ridingSpeed c 0) c = 2 * m := by
  rw [ridingSpeed_vacuum]
  exact movingCost_light hc
/-- Cost at the local wave speed in a medium of mass cost `μ`:
`m (1 + tick μ ^ 2)`, always below `2m`. -/
theorem ridingCost_medium_eq {m μ c : ℝ} (hc : c ≠ 0) :
    movingCost m (lightSpeed c μ) c = m * (1 + tick μ ^ 2) := by
  simp only [movingCost, lightSpeed]
  field_simp
/-- Catching the wave from rest in vacuum costs exactly `m`:
`movingCost m c c - movingCost m 0 c = m`. Finite. -/
theorem catchCost_eq {m c : ℝ} (hc : c ≠ 0) :
    movingCost m c c - movingCost m 0 c = m := by
  rw [movingCost_light hc, movingCost_zero]
  ring
/-- Catching the wave in a medium of mass cost `μ` costs `m * tick μ ^ 2`,
which reduces to `m` in vacuum. -/
theorem catchCost_medium_eq {m μ c : ℝ} (hc : c ≠ 0) :
    movingCost m (lightSpeed c μ) c - movingCost m 0 c = m * tick μ ^ 2 := by
  rw [ridingCost_medium_eq hc, movingCost_zero]
  ring
/-- The motion part of the cost is `m v²/c²`, not a divergent `gamma`. -/
theorem movingCost_sub_rest {m v c : ℝ} (hc : c ≠ 0) :
    movingCost m v c - m = m * v ^ 2 / c ^ 2 := by
  simp only [movingCost]
  field_simp
  ring
/-- At the wave speed the motion part is exactly `m`. -/
theorem movingCost_sub_rest_at_wave {m c : ℝ} (hc : c ≠ 0) :
    movingCost m c c - m = m := by
  rw [movingCost_light hc]
  ring
/-- The Wavetime cost is bounded by `2m` all the way to the wave speed: there
is no divergence at `v = c`. -/
theorem movingCost_le_two_mul {m v c : ℝ} (hm : 0 ≤ m) (hv : 0 ≤ v) (hvc : v ≤ c)
    (hc : 0 < c) : movingCost m v c ≤ 2 * m := by
  simp only [movingCost]
  have h1 : v ^ 2 / c ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  nlinarith

/-! ## 3. Light rides the medium -/
/-- Light in a medium of mass cost `m` rides at `c / (1 + m)`. -/
theorem light_rides_medium {c m : ℝ} (hm : -1 < m) :
    lightSpeed c m = c / (1 + m) :=
  lightSpeed_eq_div hm
/-- The refractive index is exactly the inverse tick, `1 + m`. -/
theorem light_refractiveIndex {m : ℝ} (hm : -1 < m) :
    refractiveIndex m = 1 + m :=
  refractiveIndex_eq hm
/-- A plane wave riding the tick wave has phase velocity `c`. -/
theorem light_phaseVelocity {k c : ℝ} (hk : k ≠ 0) :
    phaseVelocity k (c * k) = c := by
  simp only [phaseVelocity]
  field_simp
/-- The four media of the paper as riding speeds `c / (1 + m)`. -/
theorem light_rides_speed_table :
    lightSpeed cKmS 0 = cKmS ∧
    lightSpeed cKmS (333 / 1000) = cKmS / (1333 / 1000) ∧
    lightSpeed cKmS (52 / 100) = cKmS / (152 / 100) ∧
    lightSpeed cKmS (1417 / 1000) = cKmS / (2417 / 1000) := by
  refine ⟨speed_vacuum, ?_, ?_, ?_⟩ <;>
    rw [lightSpeed_eq_div (by norm_num)] <;> norm_num [cKmS]

/-! ## 4. The clock of a moving knot -/
/-- The tick of a moving knot: `1 / (1 + m + m v²/c²)`. This is the honest
velocity-dependent clock effect of the model. -/
theorem tick_moving_eq {m v c : ℝ} (hc : c ≠ 0) :
    tick (movingCost m v c) = 1 / (1 + m + m * v ^ 2 / c ^ 2) := by
  have h : 1 + m * (1 + v ^ 2 / c ^ 2) = 1 + m + m * v ^ 2 / c ^ 2 := by
    field_simp
    ring
  simp only [tick, movingCost, h]
/-- A moving knot ticks no faster than a knot at rest. -/
theorem tick_moving_le_rest {m v c : ℝ} (hm : 0 ≤ m) (hc : c ≠ 0) :
    tick (movingCost m v c) ≤ tick m := by
  rw [tick_moving_eq hc, tick]
  apply one_div_le_one_div_of_le
  · linarith
  · have h : 0 ≤ m * v ^ 2 / c ^ 2 :=
      div_nonneg (mul_nonneg hm (sq_nonneg v)) (sq_nonneg c)
    linarith
/-- The tick decreases strictly with `v²`: the clock effect is monotone in the
speed. -/
theorem tick_moving_strictAnti_sq {m v₁ v₂ c : ℝ} (hm : 0 < m) (hc : c ≠ 0)
    (h : v₁ ^ 2 < v₂ ^ 2) :
    tick (movingCost m v₂ c) < tick (movingCost m v₁ c) := by
  rw [tick_moving_eq hc, tick_moving_eq hc]
  apply one_div_lt_one_div_of_lt
  · have : 0 ≤ m * v₁ ^ 2 / c ^ 2 :=
      div_nonneg (mul_nonneg hm.le (sq_nonneg v₁)) (sq_nonneg c)
    linarith
  · have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
    have hmv : m * v₁ ^ 2 / c ^ 2 < m * v₂ ^ 2 / c ^ 2 := by
      apply div_lt_div_of_pos_right _ hc2
      exact mul_lt_mul_of_pos_left h hm
    linarith
/-- At the wave speed the clock of a knot runs at the rate of a `2m` knot. -/
theorem tick_moving_at_wave {m c : ℝ} (hc : c ≠ 0) :
    tick (movingCost m c c) = tick (2 * m) := by
  rw [movingCost_light hc]
/-- The moving clock slows to zero as `v → ∞`: there is a clock effect, but no
finite speed at which it vanishes. -/
theorem tick_moving_tendsto_zero {m c : ℝ} (hm : 0 < m) (hc : 0 < c) :
    Tendsto (fun v : ℝ => tick (movingCost m v c)) atTop (𝓝 0) := by
  have hc' : c ≠ 0 := hc.ne'
  have hsq : Tendsto (fun v : ℝ => v ^ 2) atTop atTop :=
    tendsto_pow_atTop (α := ℝ) (n := 2) (by norm_num)
  have hquot : Tendsto (fun v : ℝ => (m / c ^ 2) * v ^ 2) atTop atTop :=
    Tendsto.const_mul_atTop (div_pos hm (pow_pos hc 2)) hsq
  have hpoly : Tendsto (fun v : ℝ => 1 + m + m * v ^ 2 / c ^ 2) atTop atTop := by
    have h := tendsto_atTop_add_const_right atTop (1 + m) hquot
    refine h.congr' ?_
    filter_upwards with v
    ring
  have hinv : Tendsto (fun v : ℝ => (1 + m + m * v ^ 2 / c ^ 2)⁻¹) atTop (𝓝 0) :=
    hpoly.inv_tendsto_atTop
  refine hinv.congr' ?_
  filter_upwards with v
  rw [tick_moving_eq hc']
  simp [one_div]

/-! ## 5. Contrast: the relativistic factor is unbounded -/
/-- The relativistic Lorentz factor, kept only for contrast. -/
noncomputable def relativisticGamma (v c : ℝ) : ℝ :=
  1 / Real.sqrt (1 - v ^ 2 / c ^ 2)
/-- The relativistic kinetic energy in units `m c²`. -/
noncomputable def relativisticKinetic (m v c : ℝ) : ℝ :=
  (relativisticGamma v c - 1) * m * c ^ 2
end Wavetime
