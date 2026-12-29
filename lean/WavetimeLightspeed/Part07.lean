import WavetimeLightspeed.Part06

namespace Wavetime
open Filter Topology
open scoped BigOperators

/-! ## 1. Riding and paddling -/
/-- **A general capture class.** If the squared speed update is bounded by
`w²/(1 + c w²)` with `c > 0`, every initial speed is captured. -/
theorem tendsto_iterate_of_sq_bound {W : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hW : ∀ w, (W w) ^ 2 ≤ w ^ 2 / (1 + c * w ^ 2)) (w₀ : ℝ) :
    Tendsto (fun n => W^[n] w₀) atTop (𝓝 0) := by
  have hden : ∀ t : ℝ, 0 ≤ t → 0 < 1 + c * t := fun t ht => by nlinarith
  have hmono : ∀ a b : ℝ, 0 ≤ a → a ≤ b → a / (1 + c * a) ≤ b / (1 + c * b) := by
    intro a b ha hab
    rw [div_le_div_iff₀ (hden a ha) (hden b (le_trans ha hab))]
    nlinarith
  have hbound : ∀ n : ℕ, (W^[n] w₀) ^ 2 ≤ w₀ ^ 2 / (1 + (n : ℝ) * c * w₀ ^ 2) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Function.iterate_succ_apply']
        have hnonneg : 0 ≤ (W^[n] w₀) ^ 2 := sq_nonneg _
        have hd : (0 : ℝ) < 1 + (n : ℝ) * c * w₀ ^ 2 := by
          have : 0 ≤ (n : ℝ) * c * w₀ ^ 2 := by positivity
          nlinarith
        have hstep : (W (W^[n] w₀)) ^ 2
            ≤ (w₀ ^ 2 / (1 + (n : ℝ) * c * w₀ ^ 2))
                / (1 + c * (w₀ ^ 2 / (1 + (n : ℝ) * c * w₀ ^ 2))) :=
          le_trans (hW _) (hmono _ _ hnonneg ih)
        have heq : (w₀ ^ 2 / (1 + (n : ℝ) * c * w₀ ^ 2))
              / (1 + c * (w₀ ^ 2 / (1 + (n : ℝ) * c * w₀ ^ 2)))
            = w₀ ^ 2 / (1 + ((n : ℝ) + 1) * c * w₀ ^ 2) := by
          have hd' : 1 + (n : ℝ) * c * w₀ ^ 2 ≠ 0 := ne_of_gt hd
          have hd'' : 1 + c * (w₀ ^ 2 / (1 + (n : ℝ) * c * w₀ ^ 2)) ≠ 0 := by
            have hq : 0 ≤ w₀ ^ 2 / (1 + (n : ℝ) * c * w₀ ^ 2) := by positivity
            nlinarith
          field_simp
          ring
        rw [heq] at hstep
        simpa [Nat.cast_add, Nat.cast_one] using hstep
  have hlim : Tendsto (fun n : ℕ => w₀ ^ 2 / (1 + (n : ℝ) * c * w₀ ^ 2)) atTop (𝓝 0) := by
    by_cases hw : w₀ = 0
    · simp [hw]
    · have hinv0 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      have hinv : Tendsto (fun n : ℕ => (1 / c) * (n : ℝ)⁻¹) atTop (𝓝 0) := by
        simpa using hinv0.const_mul (1 / c)
      refine squeeze_zero' (Eventually.of_forall (fun n => by positivity)) ?_ hinv
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hnpos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le zero_lt_one hn1
      have hnc : 0 < (n : ℝ) * c := mul_pos hnpos hc
      have hle : w₀ ^ 2 / (1 + (n : ℝ) * c * w₀ ^ 2) ≤ 1 / ((n : ℝ) * c) := by
        rw [div_le_div_iff₀ (by positivity) hnc]
        nlinarith [mul_nonneg hc.le (sq_nonneg w₀)]
      have heq : (1 / c) * (n : ℝ)⁻¹ = 1 / ((n : ℝ) * c) := by
        field_simp
      rwa [heq]
  have hsq : Tendsto (fun n : ℕ => (W^[n] w₀) ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun n => sq_nonneg _) hbound hlim
  have habs : Tendsto (fun n : ℕ => |W^[n] w₀|) atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun n : ℕ => Real.sqrt ((W^[n] w₀) ^ 2)) atTop (𝓝 0) := by
      have h := (Real.continuous_sqrt.tendsto 0).comp hsq
      simpa [Function.comp_def] using h
    simpa [Real.sqrt_sq_eq_abs] using hsqrt
  exact (tendsto_zero_iff_abs_tendsto_zero _).mpr habs
/-- The odd non-polynomial law `w ↦ w / (1 + w²)`. -/
noncomputable def rationalCaptureLaw (w : ℝ) : ℝ := w / (1 + w ^ 2)
/-- The rational law is odd. -/
theorem rationalCaptureLaw_odd (w : ℝ) :
    rationalCaptureLaw (-w) = -rationalCaptureLaw w := by
  simp only [rationalCaptureLaw]
  rw [neg_sq]
  ring
/-- **A non-polynomial odd law captures.** `w/(1 + w²)` satisfies the general
criterion with `c = 1`, so it captures from every initial speed even though it
is not of the truncated form `a w + b w²`. -/
theorem rationalCaptureLaw_capture (w₀ : ℝ) :
    Tendsto (fun n => rationalCaptureLaw^[n] w₀) atTop (𝓝 0) := by
  apply tendsto_iterate_of_sq_bound (c := 1) one_pos
  intro w
  have hpos : 0 ≤ 1 + w ^ 2 := by positivity
  have hne : 1 + w ^ 2 ≠ 0 := by positivity
  rw [rationalCaptureLaw, div_pow]
  have h1 : 1 + w ^ 2 ≤ (1 + w ^ 2) ^ 2 := by nlinarith [sq_nonneg w]
  have h2 : w ^ 2 * (1 + w ^ 2) ≤ w ^ 2 * (1 + w ^ 2) ^ 2 :=
    mul_le_mul_of_nonneg_left h1 (sq_nonneg w)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  simpa using h2
/-- The rational law is not an odd cubic: the polynomial class of
`couplingLaw_forced` is a genuine input, not a consequence of capture. -/
theorem rationalCaptureLaw_not_polynomial :
    ¬ ∃ a b : ℝ, ∀ w, rationalCaptureLaw w = a * w + b * w ^ 3 := by
  rintro ⟨a, b, h⟩
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  simp only [rationalCaptureLaw] at h1 h2 h3
  norm_num at h1 h2 h3
  linarith
/-- The square-root law `w ↦ w/√(1 + c w²)` is another non-polynomial odd law
that captures; its squared update is exactly the bound of the general
criterion. -/
theorem sqrtCaptureLaw_capture (c : ℝ) (hc : 0 < c) (w₀ : ℝ) :
    Tendsto (fun n => (fun w : ℝ => w / Real.sqrt (1 + c * w ^ 2))^[n] w₀)
      atTop (𝓝 0) := by
  apply tendsto_iterate_of_sq_bound hc
  intro w
  have hpos : 0 < 1 + c * w ^ 2 := by positivity
  rw [div_pow, Real.sq_sqrt hpos.le]

/-! ## The truncation is underivable at every order: a flat-jet capturing law -/
/-- A capturing odd law whose jet at the fixed point is exactly linear to every
order: it equals `a w` on the unit ball and is damped by
`|w| ^ (2m+2)` outside. -/
noncomputable def flatJetLaw (a : ℝ) (m : ℕ) (w : ℝ) : ℝ :=
  a * w / (max 1 |w|) ^ (2 * m + 2)
theorem flatJetLaw_odd (a : ℝ) (m : ℕ) (w : ℝ) :
    flatJetLaw a m (-w) = -flatJetLaw a m w := by
  simp only [flatJetLaw, abs_neg]
  ring
theorem flatJetLaw_eq_linear {a : ℝ} {m : ℕ} {w : ℝ} (hw : |w| ≤ 1) :
    flatJetLaw a m w = a * w := by
  simp only [flatJetLaw, max_eq_left hw, one_pow, div_one]
/-- Near `0` the law is exactly linear: every derivative matches `a w`, so no
jet at the fixed point can tell it apart from the linear law. -/
theorem flatJetLaw_eventually_linear (a : ℝ) (m : ℕ) :
    ∀ᶠ w in 𝓝 (0 : ℝ), flatJetLaw a m w = a * w := by
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with w hw
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hw
  exact flatJetLaw_eq_linear (le_of_lt hw)
theorem flatJetLaw_abs_le (a : ℝ) (m : ℕ) (w : ℝ) :
    |flatJetLaw a m w| ≤ |a| := by
  have hmax : (1 : ℝ) ≤ max 1 |w| := le_max_left _ _
  have hden : (0 : ℝ) < (max 1 |w|) ^ (2 * m + 2) := by positivity
  have hnum : |a| * |w| ≤ |a| * max 1 |w| := by
    have h : |w| ≤ max 1 |w| := le_max_right _ _
    nlinarith [abs_nonneg a]
  have hdiv : |a| * max 1 |w| / (max 1 |w|) ^ (2 * m + 2) ≤ |a| := by
    rw [div_le_iff₀ hden]
    have hpow : max 1 |w| ≤ (max 1 |w|) ^ (2 * m + 2) := by
      rw [show 2 * m + 2 = (2 * m + 1) + 1 by ring, pow_succ]
      calc max 1 |w| = 1 * max 1 |w| := (one_mul _).symm
        _ ≤ (max 1 |w|) ^ (2 * m + 1) * max 1 |w| := by
            gcongr
            exact one_le_pow₀ hmax
    nlinarith [abs_nonneg a]
  rw [flatJetLaw, abs_div, abs_mul, abs_pow,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ max 1 |w|)]
  exact le_trans (by gcongr) hdiv
end Wavetime
