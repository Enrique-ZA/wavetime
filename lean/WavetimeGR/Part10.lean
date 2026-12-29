import WavetimeGR.Part09

/-!
# Cosmic birefringence: primitive winding rotation `β = α/2`, variable-`α` scaling, and CMB pulls

Ported from the companion elementary-particle formalization (`Birefringence.lean`,
`BirefringenceV2.lean`) into the cosmological Wavetime suite and generalized to
arbitrary fine-structure coupling `α`:
1. **Geometry & rotation law:** counter-rotating circular modes superpose to a
   linear polarization rotated by half the helicity phase difference
   (`circular_superposition_linear`, `rotation_half_phase_difference`), with
   parity-violating dispersion split `2 ε k` (`dispersion_split_identity`) and
   rotation angle `birefringenceAngle α c Δθ = α c Δθ / (4π)`
   (`birefringenceAngle_eq_half_g`).
2. **Primitive winding quantization:** `β = α/2` radians holds iff `c Δθ = 2π`
   (`birefringence_half_alpha_iff`), integer windings give `β = (c n)(α/2)`
   (`birefringence_integer_multiple`), and `α/2` is the smallest positive nonzero
   rotation quantum (`birefringence_min_positive`).
3. **Variable-`α` update law:** if the effective fine-structure constant shifts
   in curved/expanding weavespace (`α' = α₀ + Δα`), the single-winding rotation
   tracks `α` linearly (`birefringence_alpha_update`, `birefringence_relative_shift_eq`).
4. **Certified CODATA bounds & CMB pulls:** at `α₀ = 1/137.035999084`,
   `α₀/2` radians lies strictly in `(0.20905°, 0.20906°)`
   (`beta_half_alpha_deg_bounds`), whereas literal `1/α₀` radians exceeds
   `7000°` (`inv_alpha_not_birefringence`) and two quanta (`α₀` rad) exceed
   `0.418°` (`beta_alpha_deg_bounds`, `two_windings_exceed_data`). Certified
   pulls are computed against ACT DR6, Eskilt (2026), Lonappan et al. (2026),
   and WMAP+Planck (Eskilt & Komatsu, 2022).
-/

namespace Wavetime
open Real

/-! ## 26. Constants, polarization geometry, and quantized rotation law -/

/-- CODATA reference fine-structure constant `α₀ = 1 / 137.035999084`. -/
noncomputable def alphaCODATA : ℝ := 1 / 137.035999084

theorem alphaCODATA_bounds : 0.0072973 < alphaCODATA ∧ alphaCODATA < 0.0072974 := by
  unfold alphaCODATA
  constructor <;> norm_num

theorem inv_alphaCODATA_value : 1 / alphaCODATA = 137.035999084 := by
  unfold alphaCODATA
  norm_num

/-- Convert radians to degrees: `x * (180 / π)`. -/
noncomputable def radToDeg (x : ℝ) : ℝ := x * (180 / π)

/-- Superposition of two counter-rotating circular modes with helicity phase
difference `2 d` yields linear polarization rotated by angle `-d`. -/
theorem circular_superposition_linear (s d u : ℝ) :
    cos (s + d + u) + cos (s - d + u) = 2 * cos (s + u) * cos d ∧
    -sin (s + d + u) + sin (s - d + u) = 2 * cos (s + u) * (-sin d) := by
  constructor
  · have h1 : cos (s + d + u) = cos ((s + u) + d) := by ring_nf
    have h2 : cos (s - d + u) = cos ((s + u) - d) := by ring_nf
    rw [h1, h2, cos_add, cos_sub]
    ring
  · have h1 : sin (s + d + u) = sin ((s + u) + d) := by ring_nf
    have h2 : sin (s - d + u) = sin ((s + u) - d) := by ring_nf
    rw [h1, h2, sin_add, sin_sub]
    ring

/-- A helicity phase difference `Δ = φ₊ − φ₋` rotates linear polarization by `−Δ/2`. -/
theorem rotation_half_phase_difference (Δ : ℝ) :
    (cos (Δ / 2), -sin (Δ / 2)) = (cos (-(Δ / 2)), sin (-(Δ / 2))) := by
  simp [cos_neg, sin_neg]

/-- Dispersion split between opposite helicities under Chern–Simons-type coupling:
`(k² + ε k) - (k² - ε k) = 2 ε k`. -/
theorem dispersion_split_identity (k ε : ℝ) :
    (k ^ 2 + ε * k) - (k ^ 2 - ε * k) = 2 * ε * k := by
  ring

/-- Parity-violating polarization rotation angle `β(α, c, Δθ) = α c Δθ / (4π)`
for fine-structure coupling `α`, anomaly/linking coefficient `c`, and phase
excursion `Δθ`. -/
noncomputable def birefringenceAngle (α c Δθ : ℝ) : ℝ := α * c * Δθ / (4 * π)

theorem birefringenceAngle_eq_half_g (α c f Δφ : ℝ) (hf : f ≠ 0) :
    (α * c / (2 * π * f)) / 2 * Δφ = birefringenceAngle α c (Δφ / f) := by
  unfold birefringenceAngle
  have hp : π ≠ 0 := pi_ne_zero
  field_simp
  ring

/-- For `α > 0`, the rotation angle equals `α / 2` radians if and only if
`c Δθ = 2π` (one primitive winding with unit linking/anomaly coefficient). -/
theorem birefringence_half_alpha_iff {α : ℝ} (hα : 0 < α) (c Δθ : ℝ) :
    birefringenceAngle α c Δθ = α / 2 ↔ c * Δθ = 2 * π := by
  unfold birefringenceAngle
  have hp : 0 < π := pi_pos
  constructor
  · intro h
    field_simp at h
    nlinarith
  · intro h
    have hmul : α * c * Δθ = α * (c * Δθ) := by ring
    rw [hmul, h]
    field_simp
    ring

/-- `n` primitive windings with `c = 1` give `β = n (α / 2)`. -/
theorem birefringence_winding (α : ℝ) (n : ℕ) :
    birefringenceAngle α 1 (2 * π * n) = n * (α / 2) := by
  unfold birefringenceAngle
  have hp : π ≠ 0 := pi_ne_zero
  field_simp
  ring

/-- Single primitive winding (`c = 1`, `Δθ = 2π`): `β = α / 2` radians. -/
theorem birefringence_one_winding (α : ℝ) :
    birefringenceAngle α 1 (2 * π) = α / 2 := by
  simpa using birefringence_winding α 1

/-- Quantization for arbitrary integers `c, n ∈ ℤ`: `β = (c n)(α / 2)`. -/
theorem birefringence_integer_multiple (α : ℝ) (c n : ℤ) :
    birefringenceAngle α (c : ℝ) (2 * π * n) = ((c * n : ℤ) : ℝ) * (α / 2) := by
  unfold birefringenceAngle
  have hp : π ≠ 0 := pi_ne_zero
  push_cast
  field_simp
  ring

/-- For `α > 0`, `α / 2` is the smallest positive integer-winding rotation quantum. -/
theorem birefringence_min_positive {α : ℝ} (hα : 0 < α) (k : ℤ) (hk : 0 < k) :
    α / 2 ≤ (k : ℝ) * (α / 2) := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  nlinarith

/-! ## 27. Variable-`α` update law in curved/expanding weavespace -/

/-- Additive update under a shift `α₀ ↦ α₀ + Δα`: the single-winding rotation
angle shifts directly by `Δα / 2` radians. -/
theorem birefringence_alpha_update (α₀ Δα : ℝ) :
    birefringenceAngle (α₀ + Δα) 1 (2 * π)
      = birefringenceAngle α₀ 1 (2 * π) + Δα / 2 := by
  rw [birefringence_one_winding, birefringence_one_winding]
  ring

/-- **Exact fractional tracking with variable `α`:** for any `α₀ ≠ 0`, the
relative change in the predicted single-winding birefringence angle equals the
relative variation `Δα / α₀` identically. -/
theorem birefringence_relative_shift_eq {α₀ : ℝ} (hα : α₀ ≠ 0) (α' : ℝ) :
    (birefringenceAngle α' 1 (2 * π) - birefringenceAngle α₀ 1 (2 * π))
        / birefringenceAngle α₀ 1 (2 * π)
      = (α' - α₀) / α₀ := by
  rw [birefringence_one_winding, birefringence_one_winding]
  field_simp

/-! ## 28. Certified CODATA degree bounds and exclusion of non-`α/2` forms -/

/-- At CODATA `α₀ = 1/137.035999084`, `α₀ / 2` radians lies strictly in
`(0.20905°, 0.20906°)`. -/
theorem beta_half_alpha_deg_bounds :
    0.20905 < radToDeg (alphaCODATA / 2) ∧ radToDeg (alphaCODATA / 2) < 0.20906 := by
  have p1 := pi_gt_d6
  have p2 := pi_lt_d6
  have hα : alphaCODATA = 1 / 137.035999084 := rfl
  unfold radToDeg
  rw [show alphaCODATA / 2 * (180 / π) = alphaCODATA * 90 / π by ring, hα]
  constructor
  · rw [lt_div_iff₀ pi_pos]; nlinarith
  · rw [div_lt_iff₀ pi_pos]; nlinarith

/-- Two quanta (`α₀` radians) lie strictly in `(0.4180°, 0.4184°)`. -/
theorem beta_alpha_deg_bounds :
    0.4180 < radToDeg alphaCODATA ∧ radToDeg alphaCODATA < 0.4184 := by
  obtain ⟨h1, h2⟩ := alphaCODATA_bounds
  have p1 := pi_gt_d4
  have p2 := pi_lt_d4
  unfold radToDeg
  constructor
  · rw [show alphaCODATA * (180 / π) = alphaCODATA * 180 / π by ring, lt_div_iff₀ pi_pos]
    nlinarith
  · rw [show alphaCODATA * (180 / π) = alphaCODATA * 180 / π by ring, div_lt_iff₀ pi_pos]
    nlinarith

/-- Literal `1 / α₀` radians exceeds `7000°` (cannot represent `0.209°`). -/
theorem inv_alpha_not_birefringence : 7000 < radToDeg (1 / alphaCODATA) := by
  have hα : 1 / alphaCODATA = 137.035999084 := inv_alphaCODATA_value
  have p2 := pi_lt_d6
  unfold radToDeg
  rw [hα, show (137.035999084 : ℝ) * (180 / π) = 137.035999084 * 180 / π by ring,
    lt_div_iff₀ pi_pos]
  nlinarith

/-- Only the `α/2` form (not `α`) hits the `0.209°` window. -/
theorem only_half_alpha :
    ¬ (0.20905 < radToDeg alphaCODATA ∧ radToDeg alphaCODATA < 0.20906) := by
  intro ⟨_, h2⟩
  have h := beta_alpha_deg_bounds.1
  linarith

/-- `n` primitive windings in degrees equal `n` times the single-quantum angle. -/
theorem biref_n_windings_deg (α : ℝ) (n : ℕ) :
    radToDeg (birefringenceAngle α 1 (2 * π * n)) = n * radToDeg (α / 2) := by
  rw [birefringence_winding]
  unfold radToDeg
  ring

/-- Two windings exceed `0.41°`. -/
theorem two_windings_exceed_data :
    0.41 < radToDeg (birefringenceAngle alphaCODATA 1 (2 * π * 2)) := by
  have h := biref_n_windings_deg alphaCODATA 2
  have hlo := beta_half_alpha_deg_bounds.1
  push_cast at h
  rw [h]
  linarith

/-! ## 29. Certified CMB observational pulls -/

/-- Asymmetric pull `(obs − pred) / σ` using `σ₋` when `pred ≤ obs` and `σ₊` when `obs < pred`. -/
noncomputable def birefPullAsym (pred obs σp σm : ℝ) : ℝ :=
  if pred ≤ obs then (obs - pred) / σm else (obs - pred) / σp

theorem birefPullAsym_lower {pred obs σp σm : ℝ} (h : pred ≤ obs) :
    birefPullAsym pred obs σp σm = (obs - pred) / σm := by
  simp [birefPullAsym, h]

theorem birefPullAsym_upper {pred obs σp σm : ℝ} (h : obs < pred) :
    birefPullAsym pred obs σp σm = (obs - pred) / σp := by
  simp [birefPullAsym, not_le.mpr h]

/-- ACT DR6 (`β = 0.215° ± 0.074°`, Diego-Palazuelos & Komatsu, arXiv:2509.13654):
pull of `α₀ / 2` lies in `(0.080, 0.081)`. -/
theorem birefPull_ACT :
    0.080 < birefPullAsym (radToDeg (alphaCODATA / 2)) 0.215 0.074 0.074 ∧
    birefPullAsym (radToDeg (alphaCODATA / 2)) 0.215 0.074 0.074 < 0.081 := by
  obtain ⟨h1, h2⟩ := beta_half_alpha_deg_bounds
  rw [birefPullAsym_lower (by linarith)]
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith

/-- Eskilt (arXiv:2608.06480, joint ACT + Planck, `β = 0.277° ± 0.057°`):
pull of `α₀ / 2` lies in `(1.19, 1.20)`. -/
theorem birefPull_Eskilt :
    1.19 < birefPullAsym (radToDeg (alphaCODATA / 2)) 0.277 0.057 0.057 ∧
    birefPullAsym (radToDeg (alphaCODATA / 2)) 0.277 0.057 0.057 < 1.20 := by
  obtain ⟨h1, h2⟩ := beta_half_alpha_deg_bounds
  rw [birefPullAsym_lower (by linarith)]
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith

/-- Lonappan et al. (ApJL 2026, eight Planck maps, `β = 0.37° ± 0.12°`):
pull of `α₀ / 2` lies in `(1.34, 1.35)`. -/
theorem birefPull_Lonappan :
    1.34 < birefPullAsym (radToDeg (alphaCODATA / 2)) 0.37 0.12 0.12 ∧
    birefPullAsym (radToDeg (alphaCODATA / 2)) 0.37 0.12 0.12 < 1.35 := by
  obtain ⟨h1, h2⟩ := beta_half_alpha_deg_bounds
  rw [birefPullAsym_lower (by linarith)]
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith

/-- WMAP + Planck (Eskilt & Komatsu 2022, arXiv:2205.13962, `β = 0.342° +0.094° −0.091°`):
asymmetric pull of `α₀ / 2` lies in `(1.46, 1.47)`. -/
theorem birefPull_WMAPPlanck22 :
    1.46 < birefPullAsym (radToDeg (alphaCODATA / 2)) 0.342 0.094 0.091 ∧
    birefPullAsym (radToDeg (alphaCODATA / 2)) 0.342 0.094 0.091 < 1.47 := by
  obtain ⟨h1, h2⟩ := beta_half_alpha_deg_bounds
  rw [birefPullAsym_lower (by linarith)]
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith

/-- Comparison of two quanta (`0.418°`) and zero quanta (`0°`) against ACT DR6 and Eskilt (2026). -/
theorem birefTwoQuanta_pull_ACT : 2.7 < (radToDeg alphaCODATA - 0.215) / 0.074 := by
  have h := beta_alpha_deg_bounds.1
  rw [lt_div_iff₀ (by norm_num)]
  linarith

theorem birefTwoQuanta_pull_Eskilt : 2.4 < (radToDeg alphaCODATA - 0.277) / 0.057 := by
  have h := beta_alpha_deg_bounds.1
  rw [lt_div_iff₀ (by norm_num)]
  linarith

theorem birefZeroQuanta_pull_ACT : (2.9 : ℝ) < (0.215 - 0) / 0.074 := by
  rw [lt_div_iff₀ (by norm_num)]
  norm_num

theorem birefZeroQuanta_pull_Eskilt : (4.8 : ℝ) < (0.277 - 0) / 0.057 := by
  rw [lt_div_iff₀ (by norm_num)]
  norm_num

/-! ## 30. Axiom audit for Part 10 -/

#print axioms alphaCODATA_bounds
#print axioms inv_alphaCODATA_value
#print axioms circular_superposition_linear
#print axioms rotation_half_phase_difference
#print axioms dispersion_split_identity
#print axioms birefringenceAngle_eq_half_g
#print axioms birefringence_half_alpha_iff
#print axioms birefringence_winding
#print axioms birefringence_one_winding
#print axioms birefringence_integer_multiple
#print axioms birefringence_min_positive
#print axioms birefringence_alpha_update
#print axioms birefringence_relative_shift_eq
#print axioms beta_half_alpha_deg_bounds
#print axioms beta_alpha_deg_bounds
#print axioms inv_alpha_not_birefringence
#print axioms only_half_alpha
#print axioms biref_n_windings_deg
#print axioms two_windings_exceed_data
#print axioms birefPullAsym_lower
#print axioms birefPullAsym_upper
#print axioms birefPull_ACT
#print axioms birefPull_Eskilt
#print axioms birefPull_Lonappan
#print axioms birefPull_WMAPPlanck22
#print axioms birefTwoQuanta_pull_ACT
#print axioms birefTwoQuanta_pull_Eskilt
#print axioms birefZeroQuanta_pull_ACT
#print axioms birefZeroQuanta_pull_Eskilt

end Wavetime
