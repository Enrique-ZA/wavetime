import WavetimeLightspeed.Part05

namespace Wavetime
open Filter Topology
open scoped BigOperators

/-! ## 1. Riding and paddling -/
/-- A cubic law `w ↦ a w + γ w³` with `γ ≠ 0` grows without bound, so it has
an orbit that never rides. -/
theorem cubic_growth {a γ : ℝ} (hγ : γ ≠ 0) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ w : ℝ, R ≤ |w| → |w| < |a * w + γ * w ^ 3| := by
  have hγpos : 0 < |γ| := abs_pos.mpr hγ
  refine ⟨max 1 ((1 + |a|) / |γ| + 1), ?_, ?_⟩
  · positivity
  · intro w hw
    have hw1 : 1 ≤ |w| := le_trans (le_max_left _ _) hw
    have hwR : (1 + |a|) / |γ| + 1 ≤ |w| := le_trans (le_max_right _ _) hw
    have hw0 : 0 < |w| := lt_of_lt_of_le zero_lt_one hw1
    have hmul : (1 + |a|) + |γ| ≤ |γ| * |w| := by
      have h := mul_le_mul_of_nonneg_left hwR (le_of_lt hγpos)
      have heq : |γ| * ((1 + |a|) / |γ| + 1) = (1 + |a|) + |γ| := by
        field_simp
      rwa [heq] at h
    have hw2 : 1 + |a| < |γ| * w ^ 2 := by
      have hwle : |w| ≤ |w| ^ 2 := by nlinarith [hw1, abs_nonneg w]
      have h2 : |γ| * |w| ≤ |γ| * |w| ^ 2 := mul_le_mul_of_nonneg_left hwle (le_of_lt hγpos)
      have h3 : |γ| * |w| ^ 2 = |γ| * w ^ 2 := by rw [sq_abs]
      linarith
    have hfac : a * w + γ * w ^ 3 = w * (a + γ * w ^ 2) := by ring
    rw [hfac, abs_mul]
    have hinner : 1 < |a + γ * w ^ 2| := by
      have htri : |γ| * w ^ 2 - |a| ≤ |a + γ * w ^ 2| := by
        have hkey := abs_sub_abs_le_abs_sub (γ * w ^ 2) (-a)
        have h1 : |γ * w ^ 2| = |γ| * w ^ 2 := by
          rw [abs_mul, abs_pow, sq_abs]
        have h2 : |-a| = |a| := abs_neg a
        have h3 : γ * w ^ 2 - -a = a + γ * w ^ 2 := by ring
        rw [h1, h2, h3] at hkey
        have hpos : 0 ≤ |γ| * w ^ 2 - |a| := by linarith
        have hX : |(|γ| * w ^ 2 - |a|)| = |γ| * w ^ 2 - |a| := abs_of_nonneg hpos
        linarith [hkey]
      linarith
    nlinarith [hinner, hw0]
/-- Without the quadratic truncation the cubic term is not allowed if the law
is to capture from every initial speed. -/
theorem odd_cubic_not_global_capture {a γ : ℝ} (hγ : γ ≠ 0) :
    ∃ w₀ : ℝ,
      ¬ Tendsto (fun n => (fun w : ℝ => a * w + γ * w ^ 3)^[n] w₀) atTop (𝓝 0) :=
  no_global_capture_of_growth (cubic_growth hγ)
/-- **The linear law is the only globally capturing odd cubic law.** Global
capture plus oddness plus degree at most three forces `γ = 0` and `|a| < 1`:
the quadratic truncation is not an extra assumption once global capture is
required at cubic order. -/
theorem odd_cubic_global_capture_iff {a γ : ℝ} :
    (∀ w₀ : ℝ,
      Tendsto (fun n => (fun w : ℝ => a * w + γ * w ^ 3)^[n] w₀) atTop (𝓝 0))
      ↔ γ = 0 ∧ |a| < 1 := by
  constructor
  · intro h
    have hγ : γ = 0 := by
      by_contra hne
      obtain ⟨w₀, hw⟩ := odd_cubic_not_global_capture hne
      exact hw (h w₀)
    refine ⟨hγ, ?_⟩
    have hκ : Tendsto (fun n => captureSpeed (1 - a) 1 n) atTop (𝓝 0) := by
      have h1 := h 1
      rw [hγ] at h1
      simpa [captureSpeed, iterate_mul] using h1
    have hwin := (captureSpeed_tendsto_iff (κ := 1 - a) (w₀ := 1) one_ne_zero).mp hκ
    rw [abs_lt]
    constructor <;> linarith [hwin.1, hwin.2]
  · rintro ⟨rfl, ha⟩
    intro w₀
    have hκ : |1 - (1 - a)| < 1 := by simpa using ha
    have h1 := tendsto_captureSpeed_of_abs_lt_one (κ := 1 - a) (w₀ := w₀) hκ
    simpa [captureSpeed, iterate_mul] using h1

/-! ### 8.6 The microscopic knot-weave model: the value of κ

The capture law has one free parameter, `κ`. A microscopic model fixes it.
The knot is a mass cost `m`; the weave cell it meets is a mass cost `M`. The
encounter is elastic: momentum and kinetic energy are conserved, and the cell
is at rest in the weave frame before the encounter. The knot's speed after the
encounter is `((m - M)/(m + M)) w`, which is the capture speed update with

  `κ = 2M/(m + M) = 1 - (m - M)/(m + M)`.

The capture window is then automatic for positive mass costs, and a knot and a
cell made of the same weave (`m = M`) exchange completely: `κ = 1`. -/
/-- The microscopic coupling fraction of a knot of mass cost `m` meeting a
weave cell of mass cost `M`. -/
noncomputable def microKappa (m M : ℝ) : ℝ := 2 * M / (m + M)
/-- The post-encounter knot speed is the capture update with `κ = microKappa`. -/
theorem one_sub_microKappa {m M : ℝ} (h : m + M ≠ 0) :
    1 - microKappa m M = (m - M) / (m + M) := by
  unfold microKappa
  field_simp
  ring
/-- Momentum is conserved in the encounter. -/
theorem elastic_momentum {m M w : ℝ} (h : m + M ≠ 0) :
    m * w = m * ((m - M) / (m + M) * w) + M * (2 * m / (m + M) * w) := by
  field_simp
  ring
/-- Kinetic energy is conserved in the encounter. -/
theorem elastic_energy {m M w : ℝ} (h : m + M ≠ 0) :
    m * w ^ 2 = m * ((m - M) / (m + M) * w) ^ 2
      + M * (2 * m / (m + M) * w) ^ 2 := by
  field_simp
  ring
/-- The microscopic model is inside the capture window exactly when the mass
costs are positive. -/
theorem microKappa_window {m M : ℝ} (hm : 0 < m) (hM : 0 < M) :
    0 < microKappa m M ∧ microKappa m M < 2 := by
  constructor
  · unfold microKappa
    positivity
  · unfold microKappa
    rw [div_lt_iff₀ (by linarith)]
    linarith
/-- **The numerical value in the symmetric weave.** A knot and a weave cell
made of the same weave have equal mass cost, and then `κ = 1`: the encounter
transfers the whole relative speed. -/
theorem microKappa_symmetric {m : ℝ} (hm : 0 < m) : microKappa m m = 1 := by
  unfold microKappa
  field_simp
  ring
/-- `κ = 1` is exactly the equal-mass case: complete exchange happens only
between identical knots. -/
theorem microKappa_eq_one_iff {m M : ℝ} (hm : 0 < m) (hM : 0 < M) :
    microKappa m M = 1 ↔ m = M := by
  constructor
  · intro h
    unfold microKappa at h
    have hden : m + M ≠ 0 := by positivity
    field_simp at h
    linarith
  · intro h
    rw [← h]
    exact microKappa_symmetric hm
/-- The microscopic model always captures: positive mass costs give a
contraction. -/
theorem microKappa_capture {m M : ℝ} (hm : 0 < m) (hM : 0 < M) (w₀ : ℝ) :
    Tendsto (fun n => captureSpeed (microKappa m M) w₀ n) atTop (𝓝 0) := by
  have hwin := microKappa_window hm hM
  exact tendsto_captureSpeed_of_abs_lt_one (by
    rw [abs_lt]
    constructor <;> linarith [hwin.1, hwin.2])
/-- The capture step with the microscopic `κ` is exactly the elastic speed
update: the knot leaves the encounter at `((m-M)/(m+M)) w`. -/
theorem captureStep_microKappa {m M ω : ℝ} (h : m + M ≠ 0) (s : CaptureState) :
    (captureStep (microKappa m M) ω s).w = (m - M) / (m + M) * s.w := by
  simp only [captureStep]
  rw [one_sub_microKappa h]
/-- Concrete values: equal knots give `1`, a knot three times heavier than the
weave cell gives `1/2`, and a knot three times lighter gives `3/2`. -/
theorem microKappa_values :
    microKappa 1 1 = 1 ∧ microKappa 3 1 = 1 / 2 ∧ microKappa 1 3 = 3 / 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [microKappa]

/-! ### 8.7 The polynomial class is an input: non-polynomial odd laws capture

`couplingLaw_forced` truncates the speed update at degree two, and
`odd_cubic_global_capture_iff` forces the cubic coefficient to vanish under
global capture. That does not make the polynomial class a consequence of
capture: odd non-polynomial laws capture too. The general criterion below is
that the squared update is bounded by `w²/(1 + c w²)`; then the reciprocal
squared speed grows linearly and the knot is captured. -/
end Wavetime
