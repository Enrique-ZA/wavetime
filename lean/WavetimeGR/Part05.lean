import WavetimeGR.Part04

namespace Wavetime
open Filter Topology

/-! ## 1. Gravity: tick gradient and the GR checklist -/
open Matrix
/-- Total quadrupole power when the tick scalar is suppressed by `σ`. -/
noncomputable def suppressedTotalPower (G c Q3 σ : ℝ) : ℝ :=
  tensorQuadrupolePower G c Q3 + σ * scalarQuadrupolePower G c Q3
theorem suppressedTotalPower_eq (G c Q3 σ : ℝ) :
    suppressedTotalPower G c Q3 σ = (1 + σ / 6) * tensorQuadrupolePower G c Q3 := by
  unfold suppressedTotalPower scalarQuadrupolePower tensorQuadrupolePower
  ring
/-- If the scalar is suppressed by `σ`, the deviation from the GR rate is at
most `σ/6` of it. With `σ = 0` the rate is exactly GR. -/
theorem suppressedTotalPower_close {G c Q3 σ : ℝ} (hσ : 0 ≤ σ) (h : 0 ≤ tensorQuadrupolePower G c Q3) :
    suppressedTotalPower G c Q3 σ - tensorQuadrupolePower G c Q3
      ≤ (σ / 6) * tensorQuadrupolePower G c Q3 := by
  rw [suppressedTotalPower_eq]
  have h6 : (0 : ℝ) ≤ σ / 6 := by linarith
  have := mul_nonneg h6 h
  nlinarith
/-- Exponential suppression of an evanescent tick mode over distance `d`. -/
noncomputable def gappedSuppression (g d c : ℝ) : ℝ := Real.exp (-(g * d / c))
theorem gappedSuppression_lt_one {g d c : ℝ} (hg : 0 < g) (hd : 0 < d) (hc : 0 < c) :
    gappedSuppression g d c < 1 := by
  rw [gappedSuppression, ← Real.exp_zero]
  apply Real.exp_lt_exp.mpr
  have : 0 < g * d / c := by positivity
  linarith
theorem gappedSuppression_pos (g d c : ℝ) : 0 < gappedSuppression g d c :=
  Real.exp_pos _

/-! ## 12. No blowup at finite mass cost -/
/-- The only zero of the tick is at `m = -1`, a negative (unphysical) mass
cost. For every `m ≥ 0` the tick is positive. -/
theorem tick_eq_zero_iff {m : ℝ} : tick m = 0 ↔ m = -1 := by
  rw [tick, div_eq_zero_iff]
  constructor
  · intro h
    rcases h with h | h
    · norm_num at h
    · linarith
  · intro h
    right
    linarith
/-- A knot whose mass cost is bounded by `M` has a positive tick floor
`1/(1+M)`: no singularity at finite mass cost. -/
theorem tick_floor {m M : ℝ} (hm : 0 ≤ m) (h : m ≤ M) :
    1 / (1 + M) ≤ tick m := by
  rw [tick]
  exact one_div_le_one_div_of_le (by linarith) (by linarith)
/-- The stretch factor is bounded by `1 + M` for a bounded knot. -/
theorem stretch_bounded {m M : ℝ} (h : m ≤ M) : stretch m ≤ 1 + M := by
  rw [stretch_eq]
  linarith
theorem stretch_pos {m : ℝ} (hm : 0 ≤ m) : 0 < stretch m := by
  rw [stretch_eq]
  linarith
/-- For a bounded knot nothing blows up: the tick is in `(0,1]` with a
positive floor, and the stretch is finite. -/
theorem no_blowup {m M : ℝ} (hm : 0 ≤ m) (h : m ≤ M) :
    0 < tick m ∧ tick m ≤ 1 ∧ 0 < stretch m ∧ stretch m ≤ 1 + M :=
  ⟨tick_pos hm, tick_le_one hm, stretch_pos hm, stretch_bounded h⟩

/-! ## 13. Horizons in Wavetime -/
/-- Mass cost of a spherical knot: `m = GM/(r c²)`. -/
noncomputable def gravitationalMassCost (G M r c : ℝ) : ℝ := G * M / (r * c ^ 2)
/-- At the Schwarzschild radius `r = 2GM/c²` the mass cost is exactly `1/2`. -/
theorem massCost_at_schwarzschild {G M c : ℝ} (hG : G ≠ 0) (hM : M ≠ 0) (hc : c ≠ 0) :
    gravitationalMassCost G M (2 * G * M / c ^ 2) c = 1 / 2 := by
  unfold gravitationalMassCost
  field_simp
/-- With the linear calibration the tick at the Schwarzschild radius is
`2/3`, not `0`: the horizon is not where the tick stops. -/
theorem tick_at_schwarzschild_linear : tick (1 / 2) = 2 / 3 := by
  norm_num [tick]
/-- A tick horizon: the outward wave speed equals the inward flow speed. -/
def TickHorizon (c u m : ℝ) : Prop := c * tick m = u
/-- A tick horizon exists only if the mass cost is `c/u - 1`. For infall at
light speed (`u = c`) that is `0`: no knot, no horizon. -/
theorem tickHorizon_iff {c u m : ℝ} (hu : u ≠ 0) (hm : 0 ≤ m) :
    TickHorizon c u m ↔ m = c / u - 1 := by
  unfold TickHorizon
  rw [tick]
  have h1 : (1 + m) ≠ 0 := by linarith
  constructor
  · intro h
    field_simp at h
    have h2 : c / u = 1 + m := by
      rw [h]
      field_simp
    linarith
  · intro h
    have hc : c ≠ 0 := by
      intro hc
      rw [hc] at h
      simp only [zero_div] at h
      linarith
    rw [h]
    field_simp
    have hden : u + (c - u) = c := by ring
    rw [hden]
    field_simp

/-! ## 14. Shapiro delay path integral -/
/-- The Shapiro path integral: `∫ ds / sqrt (s² + b²) = arsinh (x2/b) - arsinh (x1/b)`. -/
theorem integral_inv_sqrt_sq_add_sq (b x1 x2 : ℝ) (hb : 0 < b) :
    ∫ s in x1..x2, 1 / Real.sqrt (s ^ 2 + b ^ 2)
      = Real.arsinh (x2 / b) - Real.arsinh (x1 / b) := by
  have hderiv : ∀ s ∈ Set.uIcc x1 x2,
      HasDerivAt (fun s => Real.arsinh (s / b)) (1 / Real.sqrt (s ^ 2 + b ^ 2)) s := by
    intro s _
    have h1 : HasDerivAt (fun s : ℝ => s / b) (1 / b) s := by
      simpa using (hasDerivAt_id s).div_const b
    have h2 := (Real.hasDerivAt_arsinh (s / b)).comp s h1
    convert h2 using 1
    · rfl
    have hb' : b ≠ 0 := hb.ne'
    rw [show 1 + (s / b) ^ 2 = (s ^ 2 + b ^ 2) / b ^ 2 by
      field_simp
      ring]
    rw [Real.sqrt_div' _ (sq_nonneg b), Real.sqrt_sq hb.le]
    field_simp
  have hint : IntervalIntegrable (fun s => 1 / Real.sqrt (s ^ 2 + b ^ 2)) MeasureTheory.volume x1 x2 := by
    apply Continuous.intervalIntegrable
    apply Continuous.div
    · fun_prop
    · fun_prop
    · intro s
      positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
/-- Shapiro delay of light (2x moving cost) along a straight segment with
impact parameter `b`, mass cost `m = GM/(r c²)`. -/
noncomputable def shapiroIntegral (G M c b x1 x2 : ℝ) : ℝ :=
  (2 / c) * (G * M / c ^ 2) * ∫ s in x1..x2, 1 / Real.sqrt (s ^ 2 + b ^ 2)
/-- The delay along the segment. -/
theorem shapiroIntegral_eq (G M c b x1 x2 : ℝ) (hb : 0 < b) :
    shapiroIntegral G M c b x1 x2
      = (2 * G * M / c ^ 3) * (Real.arsinh (x2 / b) - Real.arsinh (x1 / b)) := by
  unfold shapiroIntegral
  rw [integral_inv_sqrt_sq_add_sq b x1 x2 hb]
  ring
/-- Round trip to a distance `x`, grazing at impact parameter `b`:
`Δt = (4GM/c³)(arsinh (x/b) + arsinh (x'/b))` for the two legs. -/
theorem shapiro_roundtrip (G M c b x1 x2 : ℝ) (hb : 0 < b) :
    shapiroIntegral G M c b (-x1) x2 + shapiroIntegral G M c b (-x2) x1
      = (4 * G * M / c ^ 3) * (Real.arsinh (x1 / b) + Real.arsinh (x2 / b)) := by
  rw [shapiroIntegral_eq G M c b (-x1) x2 hb, shapiroIntegral_eq G M c b (-x2) x1 hb]
  rw [show -x1 / b = -(x1 / b) by ring, show -x2 / b = -(x2 / b) by ring]
  rw [Real.arsinh_neg, Real.arsinh_neg]
  ring

/-! ## 15. General cosmology: H(z) -/
/-- Comoving distance in a general cosmology:
`d = c ∫₀ᶻ dz' / H(z')`. -/
noncomputable def comovingDistance (H : ℝ → ℝ) (c z : ℝ) : ℝ :=
  c * ∫ z' in (0 : ℝ)..z, (H z')⁻¹
theorem comovingDistance_zero (H : ℝ → ℝ) (c : ℝ) : comovingDistance H c 0 = 0 := by
  simp [comovingDistance]
/-- For constant `H`: `d = c z / H`. -/
theorem comovingDistance_const {H c z : ℝ} (_hH : H ≠ 0) :
    comovingDistance (fun _ => H) c z = c * z / H := by
  unfold comovingDistance
  rw [intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  ring
/-- The differential form: `dd/dz = c / H(z)`. -/
theorem comovingDistance_hasDerivAt {H : ℝ → ℝ} (hH : Continuous H)
    (hne : ∀ z, H z ≠ 0) (c z : ℝ) :
    HasDerivAt (comovingDistance H c) (c / H z) z := by
  have hcont : Continuous H⁻¹ := hH.inv₀ hne
  have hint : IntervalIntegrable H⁻¹ MeasureTheory.volume 0 z :=
    hcont.intervalIntegrable 0 z
  have h := intervalIntegral.integral_hasDerivAt_right hint
    (hcont.stronglyMeasurableAtFilter MeasureTheory.volume (nhds z)) hcont.continuousAt
  unfold comovingDistance
  exact h.const_mul c

/-! ## 16. The measured Hulse-Taylor rate -/
/-- Bounds for `x^(5/3)` from rational cube bounds. -/
theorem rpow_five_thirds_bounds {x l u : ℝ} (hx : 0 < x) (_hl : 0 ≤ l) (hu : 0 ≤ u)
    (hlx : l ^ 3 ≤ x ^ 5) (hxu : x ^ 5 ≤ u ^ 3) :
    l ≤ x ^ (5 / 3 : ℝ) ∧ x ^ (5 / 3 : ℝ) ≤ u := by
  have hx0 : 0 ≤ x := hx.le
  have hcube : (x ^ (5 / 3 : ℝ)) ^ 3 = x ^ 5 := by
    rw [← Real.rpow_natCast (x ^ (5 / 3 : ℝ)) 3, ← Real.rpow_mul hx0]
    norm_num
  have hnn : 0 ≤ x ^ (5 / 3 : ℝ) := Real.rpow_nonneg hx0 _
  constructor
  · by_contra h
    push Not at h
    have h3 : (x ^ (5 / 3 : ℝ)) ^ 3 < l ^ 3 := pow_lt_pow_left₀ h hnn (by norm_num)
    linarith
  · by_contra h
    push Not at h
    have h3 : u ^ 3 < (x ^ (5 / 3 : ℝ)) ^ 3 := pow_lt_pow_left₀ h hu (by norm_num)
    linarith
/-- Bounds for `√x` from rational square bounds. -/
theorem sqrt_bounds {x l u : ℝ} (hx : 0 ≤ x) (hl : 0 ≤ l) (hu : 0 ≤ u)
    (hlx : l ^ 2 ≤ x) (hxu : x ≤ u ^ 2) : l ≤ Real.sqrt x ∧ Real.sqrt x ≤ u := by
  constructor
  · rw [Real.le_sqrt hl hx]
    exact hlx
  · rw [Real.sqrt_le_left hu]
    exact hxu
/-- Product sandwich for the Peters rate. -/
theorem peters_sandwich {pf X ratio f : ℝ}
    (hpf1 : (120.6371328 : ℝ) ≤ pf) (hpf2 : pf ≤ 120.6371712)
    (hX1 : (6.7211e-15 : ℝ) ≤ X) (hX2 : X ≤ 6.7215e-15)
    (hr1 : (0.2499 : ℝ) ≤ ratio) (hr2 : ratio ≤ 0.24992)
    (hf1 : (11.8552 : ℝ) ≤ f) (hf2 : f ≤ 11.8578) :
    |-(pf * X * ratio * f) + 2.4026e-12| < 5e-16 := by
  have h1 : (120.6371328 : ℝ) * 6.7211e-15 * 0.2499 * 11.8552 ≤ pf * X * ratio * f := by
    gcongr
  have h2 : pf * X * ratio * f ≤ 120.6371712 * 6.7215e-15 * 0.24992 * 11.8578 := by
    gcongr
  rw [abs_lt]
  constructor <;> nlinarith
/-- Peters formula for the orbital period decay of an eccentric binary:
`Ṗ = -(192π/5) (2πGM/(P c³))^(5/3) (m₁m₂/M²) f(e)`,
`f(e) = (1 + 73e²/24 + 37e⁴/96)/(1-e²)^(7/2)`. -/
noncomputable def petersRate (G c m1 m2 Pb e : ℝ) : ℝ :=
  -(192 * Real.pi / 5)
    * (2 * Real.pi * G * (m1 + m2) / (Pb * c ^ 3)) ^ (5 / 3 : ℝ)
    * (m1 * m2 / (m1 + m2) ^ 2)
    * ((1 + 73 * e ^ 2 / 24 + 37 * e ^ 4 / 96) / (1 - e ^ 2) ^ (7 / 2 : ℝ))
end Wavetime
