import Wavetime.Part01

namespace Wavetime
open Filter Topology

/-! ## 1. The weave, patches and tick -/
/-- **The plane wave solves the wavetime wave equation.** -/
theorem plane_wave_satisfies (k c x t : ℝ) :
    deriv (fun t => deriv (fun t => Real.sin (k * x - k * c * t)) t) t
      = c ^ 2 * deriv (fun x => deriv (fun x => Real.sin (k * x - k * c * t)) x) x := by
  have hg : ∀ s : ℝ, deriv (fun t : ℝ => k * x - k * c * t) s = -k * c := by
    intro s
    rw [deriv_const_sub, deriv_const_mul (k*c) (by fun_prop), deriv_id'']
    ring
  have hsin : ∀ s, deriv (fun t => Real.sin (k*x - k*c*t)) s = Real.cos (k*x-k*c*s) * (-k*c) := by
    intro s
    rw [show (fun t => Real.sin (k*x-k*c*t)) = Real.sin ∘ (fun t => k*x-k*c*t) from rfl]
    rw [deriv_comp s Real.differentiableAt_sin (by fun_prop), Real.deriv_sin, hg]
  have hcos : ∀ s, deriv (fun t => Real.cos (k*x - k*c*t)) s = -Real.sin (k*x-k*c*s) * (-k*c) := by
    intro s
    rw [show (fun t => Real.cos (k*x-k*c*t)) = Real.cos ∘ (fun t => k*x-k*c*t) from rfl]
    rw [deriv_comp s Real.differentiableAt_cos (by fun_prop), Real.deriv_cos, hg]
  have hgx : ∀ s : ℝ, deriv (fun x : ℝ => k * x - k * c * t) s = k := by
    intro s
    rw [deriv_sub_const, deriv_const_mul k (by fun_prop), deriv_id'']
    simp
  have hsinx : ∀ s, deriv (fun x => Real.sin (k*x - k*c*t)) s = Real.cos (k*s-k*c*t) * k := by
    intro s
    rw [show (fun x => Real.sin (k*x-k*c*t)) = Real.sin ∘ (fun x => k*x-k*c*t) from rfl]
    rw [deriv_comp s Real.differentiableAt_sin (by fun_prop), Real.deriv_sin, hgx]
  have hcosx : ∀ s, deriv (fun x => Real.cos (k*x - k*c*t)) s = -Real.sin (k*s-k*c*t) * k := by
    intro s
    rw [show (fun x => Real.cos (k*x-k*c*t)) = Real.cos ∘ (fun x => k*x-k*c*t) from rfl]
    rw [deriv_comp s Real.differentiableAt_cos (by fun_prop), Real.deriv_cos, hgx]
  have ht1 : (fun s => deriv (fun t => Real.sin (k*x-k*c*t)) s) = fun s => Real.cos (k*x-k*c*s) * (-k*c) :=
    funext hsin
  have hx1 : (fun s => deriv (fun x => Real.sin (k*x-k*c*t)) s) = fun s => Real.cos (k*s-k*c*t) * k :=
    funext hsinx
  rw [ht1, hx1]
  rw [show (fun s => Real.cos (k*x - k*c*s) * (-k*c)) = fun s => (-k*c) * Real.cos (k*x-k*c*s) by
        funext s; ring]
  rw [deriv_const_mul (-k*c) (by fun_prop), hcos]
  rw [show (fun s => Real.cos (k*s - k*c*t) * k) = fun s => k * Real.cos (k*s-k*c*t) by
        funext s; ring]
  rw [deriv_const_mul k (by fun_prop), hcosx]
  ring
/-- Phase velocity of a plane wave `sin (k x - ω t)`. -/
noncomputable def phaseVelocity (k ω : ℝ) : ℝ := ω / k
/-- **Direction selects the outgoing wave.** The wave equation gives the
dispersion relation `ω² = c² k²`; the direction assumption (outward, so
`ω > 0` when `k > 0`) picks `ω = c k`, not `ω = -c k`. -/
theorem omega_eq_of_outgoing {k c ω : ℝ} (hk : 0 < k) (hc : 0 < c)
    (hdisp : ω ^ 2 = c ^ 2 * k ^ 2) (hω : 0 < ω) : ω = c * k := by
  have h2 : (ω - c*k) * (ω + c*k) = 0 := by nlinarith
  have h3 : 0 < ω + c*k := by positivity
  rcases mul_eq_zero.mp h2 with h | h
  · linarith
  · linarith
/-- Hence the phase velocity is exactly `c`: light rides the tick wave at the
propagation speed. -/
theorem phaseVelocity_eq_c {k c ω : ℝ} (hk : 0 < k) (hc : 0 < c)
    (hdisp : ω ^ 2 = c ^ 2 * k ^ 2) (hω : 0 < ω) : phaseVelocity k ω = c := by
  have h := omega_eq_of_outgoing hk hc hdisp hω
  simp [phaseVelocity, h]
  field_simp

/-! ## 6. Tick, mass cost and the speed of light -/
/-- The local tick of a patch with mass cost `m`: `tick = 1 / (1 + m)`. -/
noncomputable def tick (m : ℝ) : ℝ := 1 / (1 + m)
/-- The speed of light in a medium of mass cost `m`: `v = c * tick`. -/
noncomputable def lightSpeed (c m : ℝ) : ℝ := c * tick m
/-- The refractive index is `1 / tick`: not a separate ingredient, just the
inverse of the tick. -/
noncomputable def refractiveIndex (m : ℝ) : ℝ := 1 / tick m
theorem tick_pos {m : ℝ} (hm : 0 ≤ m) : 0 < tick m := by
  simp only [tick]
  positivity
theorem tick_le_one {m : ℝ} (hm : 0 ≤ m) : tick m ≤ 1 := by
  rw [tick, div_le_iff₀ (by linarith)]
  linarith
theorem tick_lt_one {m : ℝ} (hm : 0 < m) : tick m < 1 := by
  rw [tick, div_lt_iff₀ (by linarith)]
  linarith
/-- The tick is never zero: there is no singularity, tick approaches zero but
never reaches it. -/
theorem tick_ne_zero {m : ℝ} (hm : 0 ≤ m) : tick m ≠ 0 := ne_of_gt (tick_pos hm)
theorem refractiveIndex_eq {m : ℝ} (hm : -1 < m) : refractiveIndex m = 1 + m := by
  have h : (1 + m) ≠ 0 := by linarith
  simp only [refractiveIndex, tick]
  field_simp
theorem lightSpeed_eq_div {c m : ℝ} (hm : -1 < m) : lightSpeed c m = c / (1 + m) := by
  have h : (1 + m) ≠ 0 := by linarith
  simp only [lightSpeed, tick]
  field_simp
theorem lightSpeed_le {c m : ℝ} (hc : 0 ≤ c) (hm : 0 ≤ m) : lightSpeed c m ≤ c := by
  calc lightSpeed c m = c * tick m := rfl
    _ ≤ c * 1 := by gcongr; exact tick_le_one hm
    _ = c := mul_one c
theorem lightSpeed_pos {c m : ℝ} (hc : 0 < c) (hm : 0 ≤ m) : 0 < lightSpeed c m :=
  mul_pos hc (tick_pos hm)
theorem tick_strictAnti {m m' : ℝ} (hm : 0 ≤ m) (h : m < m') : tick m' < tick m := by
  simp only [tick]
  exact one_div_lt_one_div_of_lt (by linarith) (by linarith)
/-- As the mass cost grows, the tick approaches `0` but never reaches it:
`tick → 0` is the "no singularity, but quasars" behaviour. -/
theorem tendsto_tick_atTop : Tendsto tick atTop (𝓝 0) := by
  have h1 : Tendsto (fun m : ℝ => m + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_id
  have h1' : Tendsto (fun m : ℝ => 1 + m) atTop atTop := by simpa [add_comm] using h1
  have h2 : Tendsto (fun m : ℝ => (1 + m)⁻¹) atTop (𝓝 0) := h1'.inv_tendsto_atTop
  have htick : tick = fun m : ℝ => (1 + m)⁻¹ := by
    funext m
    simp [tick, one_div]
  rw [htick]
  exact h2
/-- The speed of light in vacuum, in km/s, as used in the paper. -/
def cKmS : ℝ := 299792
theorem speed_vacuum : lightSpeed cKmS 0 = 299792 := by
  norm_num [lightSpeed, tick, cKmS]
/-- In natural units (`c = 1`), vacuum light has speed `1`. -/
theorem speed_vacuum_natural : lightSpeed 1 0 = 1 := by
  norm_num [lightSpeed, tick]
theorem speed_water : |lightSpeed cKmS (333 / 1000) - 224901| < 1 := by
  norm_num [lightSpeed, tick, cKmS]
theorem speed_glass : |lightSpeed cKmS (52 / 100) - 197232| < 1 := by
  norm_num [lightSpeed, tick, cKmS]
theorem speed_diamond : |lightSpeed cKmS (1417 / 1000) - 124035| < 1 := by
  norm_num [lightSpeed, tick, cKmS]
/-- `v = c / n`: the speed is the vacuum speed divided by the refractive
index, and the refractive index is nothing but the inverse tick. -/
theorem lightSpeed_eq_c_div_refractiveIndex {c m : ℝ} (hm : -1 < m) :
    lightSpeed c m = c / refractiveIndex m := by
  rw [lightSpeed_eq_div hm, refractiveIndex_eq hm]
/-- The speed of light in the four media of the paper (rounded to km/s). -/
theorem speed_table :
    lightSpeed cKmS 0 = 299792 ∧
    |lightSpeed cKmS (333 / 1000) - 224901| < 1 ∧
    |lightSpeed cKmS (52 / 100) - 197232| < 1 ∧
    |lightSpeed cKmS (1417 / 1000) - 124035| < 1 :=
  ⟨speed_vacuum, speed_water, speed_glass, speed_diamond⟩
/-- The ticks of the four media, rounded as in the paper. -/
theorem tick_table :
    tick 0 = 1 ∧
    |tick (333 / 1000) - 0.7502| < 0.0001 ∧
    |tick (52 / 100) - 0.6579| < 0.0001 ∧
    |tick (1417 / 1000) - 0.4137| < 0.0001 := by
  refine ⟨by norm_num [tick], ?_, ?_, ?_⟩ <;> norm_num [tick]

/-! ## 7. Axiom audit

Every theorem in this file depends only on Lean's standard three axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/
#print axioms light_cone
#print axioms propagates_antisymm
#print axioms tick_lt_of_propagates
#print axioms wave_equation_of_assumptions
#print axioms satisfies_iff_waveStep
#print axioms waveStep_light_cone
#print axioms uniform_solution
#print axioms plane_wave_satisfies
#print axioms omega_eq_of_outgoing
#print axioms phaseVelocity_eq_c
#print axioms tick_pos
#print axioms tick_ne_zero
#print axioms tendsto_tick_atTop
#print axioms speed_table
#print axioms tick_table
end Wavetime
