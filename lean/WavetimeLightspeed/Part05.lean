import WavetimeLightspeed.Part04

namespace Wavetime
open Filter Topology
open scoped BigOperators

/-! ## 1. Riding and paddling -/
/-- The captured step realizes the derived law with `a = 1 - κ`: speed,
energy and phase all match. -/
theorem captureStep_eq_derived (κ ω : ℝ) (s : CaptureState) :
    (captureStep κ ω s).w = (1 - κ) * s.w ∧
    (captureStep κ ω s).e = s.e + (1 - (1 - κ) ^ 2) * s.w ^ 2 / 2 ∧
    (captureStep κ ω s).φ = s.φ + ω * s.w := by
  refine ⟨rfl, ?_, rfl⟩
  simp only [captureStep]
  ring
/-- Without the degree-two truncation the law is not unique: an odd cubic
term preserves both the reflection symmetry and energy conservation. The
truncation is the weak-coupling approximation, and this is exactly what it
drops. -/
theorem odd_cubic_allowed (κ γ : ℝ) :
    (∀ w : ℝ, ((1 - κ) * (-w) + γ * (-w) ^ 3) = -((1 - κ) * w + γ * w ^ 3)) ∧
    (∀ w e : ℝ, ((1 - κ) * w + γ * w ^ 3) ^ 2 / 2
      + (e + (w ^ 2 - ((1 - κ) * w + γ * w ^ 3) ^ 2) / 2) = w ^ 2 / 2 + e) := by
  constructor
  · intro w
    ring
  · intro w e
    ring

/-! ### The Doppler phase law -/
/-- The phase `k x - ω t` of a plane wave at the position `x = x₀ + v t` of a
knot moving at speed `v`. -/
noncomputable def seenPhase (k ω x₀ v : ℝ) (t : ℝ) : ℝ :=
  k * (x₀ + v * t) - ω * t
/-- **Doppler phase slip.** In a wave of speed `c` (`ω = c k`), a knot moving
at `v` sees the phase slip by `k (v - c)` per tick. With `w = v - c` the
relative speed, this is the phase equation `φ' = φ + (ω/c) w`. -/
theorem seenPhase_slip {k c x₀ v : ℝ} (t : ℝ) :
    seenPhase k (c * k) x₀ v (t + 1) - seenPhase k (c * k) x₀ v t = k * (v - c) := by
  simp only [seenPhase]
  ring
/-- In natural units `c = 1`, the slip is exactly `ω w`: the phase equation of
the capture model, derived from the wave speed and the relative motion. -/
theorem doppler_phase_law {ω x₀ v : ℝ} (t : ℝ) :
    seenPhase ω ω x₀ v (t + 1) - seenPhase ω ω x₀ v t = ω * (v - 1) := by
  simpa using seenPhase_slip (k := ω) (c := 1) (x₀ := x₀) (v := v) (t := t)

/-! ### 8.3 Capture needs contraction -/
/-- **Capture needs contraction.** If the speed map does not contract
(`|1 - κ| ≥ 1`), a knot with nonzero relative speed never reaches the riding
state: a purely conservative exchange rotates energy but does not capture. -/
theorem no_capture_without_contraction {κ w₀ : ℝ} (h : 1 ≤ |1 - κ|) (hw : w₀ ≠ 0) :
    ¬ Tendsto (fun n => captureSpeed κ w₀ n) atTop (𝓝 0) := by
  intro ht
  have habs : Tendsto (fun n => |captureSpeed κ w₀ n|) atTop (𝓝 0) := by
    simpa using ht.abs
  have hconst : Tendsto (fun _ : ℕ => |w₀|) atTop (𝓝 |w₀|) := tendsto_const_nhds
  have hle : ∀ n, |w₀| ≤ |captureSpeed κ w₀ n| := by
    intro n
    rw [captureSpeed, abs_mul, abs_pow]
    calc |w₀| = 1 * |w₀| := (one_mul _).symm
      _ ≤ |1 - κ| ^ n * |w₀| := by gcongr; exact one_le_pow₀ h
  have hfin : |w₀| ≤ 0 := le_of_tendsto_of_tendsto hconst habs (Eventually.of_forall hle)
  exact absurd hfin (not_le.mpr (abs_pos.mpr hw))

/-! ### 8.4 The exact capture window -/
/-- Geometric damping converges whenever `|1 - κ| < 1`, not only for
`0 < κ < 1`. -/
theorem tendsto_captureSpeed_of_abs_lt_one {κ w₀ : ℝ} (h : |1 - κ| < 1) :
    Tendsto (fun n => captureSpeed κ w₀ n) atTop (𝓝 0) := by
  have hpow : Tendsto (fun n : ℕ => (1 - κ) ^ n) atTop (𝓝 0) := by
    have hgeom : Tendsto (fun n : ℕ => |1 - κ| ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg _) h
    have hnorm : Tendsto (fun n : ℕ => ‖(1 - κ : ℝ) ^ n‖) atTop (𝓝 0) := by
      simpa [Real.norm_eq_abs, abs_pow] using hgeom
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
  simpa [captureSpeed] using hpow.mul_const w₀
/-- The geometric series of the phase increments converges for
`|1 - κ| < 1`. -/
theorem hasSum_geometric_capture_of_abs {κ : ℝ} (h : |1 - κ| < 1) :
    HasSum (fun k : ℕ => (1 - κ) ^ k) (1 / κ) := by
  have hgeom := hasSum_geometric_of_norm_lt_one (ξ := 1 - κ) (by simpa using h)
  have h1 : 1 - (1 - κ) = κ := by ring
  rw [h1] at hgeom
  simpa [one_div] using hgeom
/-- Phase locking for `|1 - κ| < 1`. -/
theorem tendsto_capturePhase_of_abs {κ ω w₀ φ₀ : ℝ} (h : |1 - κ| < 1) :
    Tendsto (fun n => capturePhase κ ω w₀ φ₀ n) atTop (𝓝 (φ₀ + ω * w₀ / κ)) := by
  have hsum := (hasSum_geometric_capture_of_abs h).tendsto_sum_nat
  have h' := (tendsto_const_nhds (x := φ₀)).add (hsum.const_mul (ω * w₀))
  have hval : φ₀ + ω * w₀ * (1 / κ) = φ₀ + ω * w₀ / κ := by ring
  rw [hval] at h'
  simpa [capturePhase] using h'
/-- **The exact capture window.** For a nonzero relative speed, the knot is
captured exactly when `0 < κ < 2`. The four pillars, through the structure of
the law, constrain `κ` to this interval and to nothing smaller. -/
theorem captureSpeed_tendsto_iff {κ w₀ : ℝ} (hw : w₀ ≠ 0) :
    Tendsto (fun n => captureSpeed κ w₀ n) atTop (𝓝 0) ↔ 0 < κ ∧ κ < 2 := by
  constructor
  · intro ht
    by_contra h
    have hcases : κ ≤ 0 ∨ 2 ≤ κ := by
      by_cases h0 : 0 < κ
      · right
        by_contra h2
        exact h ⟨h0, lt_of_not_ge h2⟩
      · left
        linarith
    have hge : 1 ≤ |1 - κ| := by
      rcases hcases with h | h
      · have h1 : 0 ≤ 1 - κ := by linarith
        rw [abs_of_nonneg h1]
        linarith
      · have h1 : 1 - κ ≤ 0 := by linarith
        rw [abs_of_nonpos h1]
        linarith
    exact no_capture_without_contraction hge hw ht
  · rintro ⟨h0, h2⟩
    apply tendsto_captureSpeed_of_abs_lt_one
    rw [abs_lt]
    constructor <;> linarith
/-- **No-go: the structural constraints do not select κ.** Every `κ` in the
capture window `(0, 2)` satisfies all of them at once: energy conservation,
capture, and phase locking. So no theorem of this kind can single out a value
of `κ`; it is a coupling strength, not a derived number. -/
theorem kappa_admissible {κ ω : ℝ} (h0 : 0 < κ) (h2 : κ < 2) :
    (∀ s : CaptureState, captureEnergy (captureStep κ ω s) = captureEnergy s) ∧
    (∀ w₀, Tendsto (fun n => captureSpeed κ w₀ n) atTop (𝓝 0)) ∧
    (∀ w₀ φ₀, Tendsto (fun n => capturePhase κ ω w₀ φ₀ n) atTop (𝓝 (φ₀ + ω * w₀ / κ))) := by
  have habs : |1 - κ| < 1 := by
    rw [abs_lt]
    constructor <;> linarith
  exact ⟨fun s => captureEnergy_step κ ω s,
    fun w₀ => tendsto_captureSpeed_of_abs_lt_one habs,
    fun w₀ φ₀ => tendsto_capturePhase_of_abs habs⟩

/-! ### 8.5 The truncation: only the linear odd law captures globally -/
/-- Iterates of a scaling: `(fun w => a * w)^[n] w₀ = aⁿ w₀`. -/
theorem iterate_mul (a w₀ : ℝ) (n : ℕ) :
    (fun w : ℝ => a * w)^[n] w₀ = a ^ n * w₀ := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih, pow_succ]
      ring
/-- **Superlinear maps do not capture globally.** If outside some radius the
map increases the absolute value, then there is an initial condition whose
iterates never reach the riding state. -/
theorem no_global_capture_of_growth {W : ℝ → ℝ}
    (h : ∃ R : ℝ, 0 ≤ R ∧ ∀ w : ℝ, R ≤ |w| → |w| < |W w|) :
    ∃ w₀ : ℝ, ¬ Tendsto (fun n => W^[n] w₀) atTop (𝓝 0) := by
  obtain ⟨R, hR, hgrow⟩ := h
  refine ⟨max R 1, ?_⟩
  have h1 : 0 < max R 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hbound : ∀ n : ℕ, max R 1 ≤ |W^[n] (max R 1)| := by
    intro n
    induction n with
    | zero =>
        have hpos : 0 ≤ max R 1 := le_trans zero_le_one (le_max_right _ _)
        simp [Function.iterate_zero_apply, abs_of_nonneg hpos]
    | succ n ih =>
        rw [Function.iterate_succ_apply']
        have hRle : R ≤ |W^[n] (max R 1)| := le_trans (le_max_left _ _) ih
        have := hgrow _ hRle
        linarith
  intro ht
  have habs : Tendsto (fun n => |W^[n] (max R 1)|) atTop (𝓝 0) := by
    simpa using ht.abs
  have hconst : Tendsto (fun _ : ℕ => max R 1) atTop (𝓝 (max R 1)) := tendsto_const_nhds
  have hfin : max R 1 ≤ 0 := le_of_tendsto_of_tendsto hconst habs (Eventually.of_forall hbound)
  linarith
end Wavetime
