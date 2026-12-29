import WavetimeLightspeed.Part10

namespace Wavetime
open Filter Topology
open scoped BigOperators

/-! ## 1. Riding and paddling -/
/-- `κ = 1` is exactly the maximal-transfer case. -/
theorem captureEnergy_coeff_eq_one_iff {κ : ℝ} :
    κ * (1 - κ / 2) = 1 / 2 ↔ κ = 1 := by
  constructor
  · intro h
    have h1 : κ * (1 - κ / 2) = 1 / 2 - (κ - 1) ^ 2 / 2 := by ring
    rw [h1] at h
    have h2 : (κ - 1) ^ 2 = 0 := by linarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp h2)
  · rintro rfl
    norm_num
/-- The coupling fraction relative to the symmetric value: `κ - 1` has the
sign of `M - m`. -/
theorem microKappa_sub_one {m M : ℝ} (h : m + M ≠ 0) :
    microKappa m M - 1 = (M - m) / (m + M) := by
  unfold microKappa
  field_simp
  ring


/-! ### 8.9 The three questions, closed -/
/-- **The truncation question, closed.** Inside the polynomial class no
truncation is needed; outside it no truncation can be derived: a law with a
fully linear jet that still captures exists. -/
theorem truncation_closed :
    (∀ (n : ℕ) (a : ℕ → ℝ),
      (∀ w₀ : ℝ, Tendsto (fun k => (oddPolyLaw n a)^[k] w₀) atTop (𝓝 0)) →
      ∃ c : ℝ, |c| < 1 ∧ ∀ w, oddPolyLaw n a w = c * w) ∧
    (∃ (W : ℝ → ℝ) (E : ℝ → ℝ → ℝ),
      (∀ w, W (-w) = -W w) ∧
      (∀ w e, W w ^ 2 / 2 + E w e = w ^ 2 / 2 + e) ∧
      (∀ w₀, Tendsto (fun k => W^[k] w₀) atTop (𝓝 0)) ∧
      (∀ᶠ w in 𝓝 (0 : ℝ), W w = (1 / 2 : ℝ) * w) ∧
      ¬ ∃ b c : ℝ, ∀ w, W w = b * w + c * w ^ 2) := by
  refine ⟨fun n a h => oddPolyLaw_global_capture_linear h, ?_⟩
  exact couplingLaw_truncation_not_forced (a := 1 / 2) (by norm_num) (by norm_num) 1
/-- **The `κ` question, closed.** The capture window is exactly the range of
the mass-ratio formula, the symmetric value is a choice, and the energy
exchange is invariant under `κ ↦ 2 - κ`. -/
theorem kappa_closed :
    (∀ κ : ℝ, 0 < κ → κ < 2 → ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ microKappa m M = κ) ∧
    (∃ m M : ℝ, 0 < m ∧ 0 < M ∧ microKappa m M ≠ 1) ∧
    (∀ (κ w₀ e₀ : ℝ) (n : ℕ),
      captureWeaveEnergy (2 - κ) w₀ e₀ n = captureWeaveEnergy κ w₀ e₀ n) :=
  ⟨fun _ h0 h2 => microKappa_surjective h0 h2, microKappa_ne_one,
    fun _ _ _ _ => captureWeaveEnergy_two_sub _ _ _ _⟩
/-- **The polynomial-class question, closed.** The entire odd law
`w exp(-w²)` captures, is not an odd cubic, and is not linear: capture does
not force the polynomial class, and does not force linearity outside it. -/
theorem polynomialClass_closed :
    (∀ w₀ : ℝ, Tendsto (fun n => expCaptureLaw^[n] w₀) atTop (𝓝 0)) ∧
    (¬ ∃ a b : ℝ, ∀ w, expCaptureLaw w = a * w + b * w ^ 3) ∧
    (¬ ∃ c : ℝ, ∀ w, expCaptureLaw w = c * w) := by
  refine ⟨expCaptureLaw_capture, expCaptureLaw_not_polynomial, expCaptureLaw_not_linear⟩

/-! ### 8.10 Deriving the two inputs

Section 8.9 closed the polynomial class and the coupling fraction as inputs.
Here they are derived.

**The polynomial class comes from the linear weave.** The weave is a linear
wave field, so the energy a weave mode gains in one tick is quadratic in the
relative speed: `E w e = e + q w²` for a fixed `q`. With energy conservation this
gives `W w ^ 2 = (1 - 2q) w²`. A continuous odd `W` cannot switch branches, so
it is exactly `c w`: a degree-one polynomial. No polynomial-class hypothesis is
used. The non-polynomial capturing laws of Section 8.7 have a non-quadratic
exchange energy, i.e. they are not linear weaves.

**The value of `κ` comes from the identity of the two labels.** A knot and a
weave cell are both one quantum of the same weave, so swapping their names is a
symmetry of the encounter. Exchange symmetry forces the mass costs to be equal,
and then `κ = 2M/(m+M) = 1`: the velocities are exchanged completely. The same
value is selected by the phase lock (the only observable that separates `κ`
from `2 - κ`) and by maximal energy transfer (impedance matching). -/
/-- **The polynomial class is derived.** If the exchange energy is quadratic in
the relative speed (the energy of a linear weave mode driven by the knot), a
continuous odd speed law is linear. No polynomial hypothesis is needed: a
linear law is the degree-one polynomial. -/
theorem linear_of_quadratic_exchange {W : ℝ → ℝ} {E : ℝ → ℝ → ℝ} {q : ℝ}
    (hodd : ∀ w, W (-w) = -W w) (hcont : Continuous W)
    (hE : ∀ w e, W w ^ 2 / 2 + E w e = w ^ 2 / 2 + e)
    (hq : ∀ w e, E w e = e + q * w ^ 2) :
    ∃ c : ℝ, (∀ w, W w = c * w) ∧ c ^ 2 = 1 - 2 * q := by
  have hsq : ∀ w : ℝ, W w ^ 2 = (1 - 2 * q) * w ^ 2 := by
    intro w
    have h := hE w 0
    rw [hq w 0] at h
    linarith
  set c : ℝ := W 1 with hcdef
  have hc2 : c ^ 2 = 1 - 2 * q := by
    have h := hsq 1
    rw [hcdef]
    simpa using h
  have hpos : ∀ t : ℝ, 0 < t → W t = c * t := by
    intro t ht
    by_cases hc0 : c = 0
    · have h := hsq t
      have hW0 : W t = 0 := by
        have h2 : W t ^ 2 = 0 := by
          rw [← hc2] at h
          rw [hc0] at h
          simpa using h
        exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2
      rw [hW0, hc0]
      ring
    · have hfcont : ContinuousOn (fun s : ℝ => W s / s) (Set.Ioi (0 : ℝ)) :=
        hcont.continuousOn.div continuousOn_id (fun s hs => ne_of_gt hs)
      have hsq' : ∀ s ∈ Set.Ioi (0 : ℝ), (W s / s) ^ 2 = c ^ 2 := by
        intro s hs
        have hs0 : s ≠ 0 := ne_of_gt hs
        rw [div_pow, hsq s]
        field_simp
        linarith [hc2]
      have hne : ∀ s ∈ Set.Ioi (0 : ℝ), W s / s ≠ 0 := by
        intro s hs h
        have h2 := hsq' s hs
        rw [h] at h2
        have hc : c = 0 := by
          have h3 : c ^ 2 = 0 := by simpa using h2.symm
          exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h3
        exact hc0 hc
      have hbranch := isPreconnected_Ioi.mapsTo_Ioi_or_Iio hfcont hne
      have h1 : (1 : ℝ) ∈ Set.Ioi (0 : ℝ) := by norm_num
      have hval : W 1 / 1 = c := by simp [hcdef]
      have hsign : W t / t = c := by
        have hsqs := hsq' t ht
        rcases hbranch with h | h
        · have h1' : 0 < W 1 / 1 := h h1
          rw [hval] at h1'
          have hspos : 0 < W t / t := h ht
          have hfac : (W t / t - c) * (W t / t + c) = 0 := by nlinarith
          rcases mul_eq_zero.mp hfac with h' | h'
          · linarith
          · linarith
        · have h1' : W 1 / 1 < 0 := h h1
          rw [hval] at h1'
          have hsneg : W t / t < 0 := h ht
          have hfac : (W t / t - c) * (W t / t + c) = 0 := by nlinarith
          rcases mul_eq_zero.mp hfac with h' | h'
          · linarith
          · linarith
      rwa [div_eq_iff (ne_of_gt ht)] at hsign
  refine ⟨c, ?_, hc2⟩
  intro w
  rcases lt_trichotomy w 0 with hw | hw | hw
  · have hp := hpos (-w) (by linarith)
    rw [hodd w] at hp
    linarith
  · subst hw
    have h0 : W 0 = 0 := by
      have h : W 0 = -W 0 := by simpa using hodd 0
      linarith
    rw [h0]
    ring
  · exact hpos w hw

/-- **Oddness removes the cross term.** For a general quadratic exchange
`E w e = e + a w + q w²`, energy conservation at `w` and at `-w` together with
oddness of `W` forces `a = 0`. So the pure quadratic form is not an extra
assumption: it is the only odd energy exchange. -/
theorem cross_coeff_eq_zero {W : ℝ → ℝ} {E : ℝ → ℝ → ℝ} {a q : ℝ}
    (hodd : ∀ w, W (-w) = -W w)
    (hE : ∀ w e, W w ^ 2 / 2 + E w e = w ^ 2 / 2 + e)
    (hq : ∀ w e, E w e = e + a * w + q * w ^ 2) : a = 0 := by
  have h1 : W 1 ^ 2 = 1 - 2 * a - 2 * q := by
    have h := hE 1 0
    rw [hq 1 0] at h
    linarith
  have h2 : W (-1) ^ 2 = 1 + 2 * a - 2 * q := by
    have h := hE (-1) 0
    rw [hq (-1) 0] at h
    ring_nf at h ⊢
    linarith
  rw [hodd 1] at h2
  nlinarith
/-- **The polynomial class is derived, in full generality.** A continuous odd
speed law with a quadratic exchange energy (any linear and quadratic terms) is
linear, and the linear term of the exchange vanishes. -/
theorem linear_of_general_quadratic_exchange {W : ℝ → ℝ} {E : ℝ → ℝ → ℝ} {a q : ℝ}
    (hodd : ∀ w, W (-w) = -W w) (hcont : Continuous W)
    (hE : ∀ w e, W w ^ 2 / 2 + E w e = w ^ 2 / 2 + e)
    (hq : ∀ w e, E w e = e + a * w + q * w ^ 2) :
    ∃ c : ℝ, (∀ w, W w = c * w) ∧ a = 0 ∧ c ^ 2 = 1 - 2 * q := by
  have ha : a = 0 := cross_coeff_eq_zero hodd hE hq
  obtain ⟨c, hc, hc2⟩ := linear_of_quadratic_exchange hodd hcont hE (by
    intro w e
    rw [hq w e, ha]
    ring)
  exact ⟨c, hc, ha, hc2⟩
/-- A linear weave mode driven by the knot: the amplitude updates linearly,
`a' = a + g w`, and the mode energy is `a²/2`. The energy gain is quadratic in
the drive plus a cross term. -/
theorem linear_mode_energy_gain (a g w : ℝ) :
    (a + g * w) ^ 2 / 2 - a ^ 2 / 2 = a * g * w + (g * w) ^ 2 / 2 := by
  ring
end Wavetime
