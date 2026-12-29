import WavetimeLightspeed.Part07

namespace Wavetime
open Filter Topology
open scoped BigOperators

/-! ## 1. Riding and paddling -/
theorem flatJetLaw_capture {a : ℝ} (ha : |a| < 1) (m : ℕ) (w₀ : ℝ) :
    Tendsto (fun n => (flatJetLaw a m)^[n] w₀) atTop (𝓝 0) := by
  have ha1 : |a| ≤ 1 := le_of_lt ha
  have hW1 : |flatJetLaw a m w₀| ≤ |a| := flatJetLaw_abs_le a m w₀
  have hkey : ∀ k : ℕ,
      |(flatJetLaw a m)^[k + 1] w₀| = |a| ^ k * |flatJetLaw a m w₀| := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        have hle1 : |(flatJetLaw a m)^[k + 1] w₀| ≤ 1 := by
          rw [ih]
          have hk : |a| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg a) ha1
          nlinarith [pow_nonneg (abs_nonneg a) k, abs_nonneg a]
        have hstep : (flatJetLaw a m)^[k + 1 + 1] w₀
            = flatJetLaw a m ((flatJetLaw a m)^[k + 1] w₀) :=
          Function.iterate_succ_apply' _ _ _
        rw [hstep, flatJetLaw_eq_linear hle1, abs_mul, ih, pow_succ]
        ring
  have hbound : ∀ n : ℕ, |(flatJetLaw a m)^[n] w₀| ≤ |a| ^ n * |w₀| := by
    intro n
    rcases n with _ | k
    · simp
    · rw [hkey k]
      have hle : |flatJetLaw a m w₀| ≤ |a| * |w₀| := by
        by_cases hw : |w₀| ≤ 1
        · rw [flatJetLaw_eq_linear hw, abs_mul]
        · rw [not_le] at hw
          have hw0 : (0 : ℝ) < |w₀| := lt_trans zero_lt_one hw
          have hW : |flatJetLaw a m w₀| = |a| / |w₀| ^ (2 * m + 1) := by
            rw [flatJetLaw, abs_div, abs_mul, max_eq_right (le_of_lt hw)]
            have hden : abs ((|w₀|) ^ (2 * m + 2)) = |w₀| ^ (2 * m + 1) * |w₀| := by
              rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (|w₀|) ^ (2 * m + 2)),
                show 2 * m + 2 = (2 * m + 1) + 1 by ring, pow_succ]
            rw [hden]
            field_simp
          rw [hW, div_le_iff₀ (by positivity : (0 : ℝ) < |w₀| ^ (2 * m + 1))]
          have h1 : (1 : ℝ) ≤ |w₀| ^ (2 * m + 1) := one_le_pow₀ (le_of_lt hw)
          have h2 : (1 : ℝ) ≤ |w₀| := le_of_lt hw
          calc |a| = |a| * 1 := (mul_one _).symm
            _ ≤ |a| * (|w₀| * |w₀| ^ (2 * m + 1)) := by
                apply mul_le_mul_of_nonneg_left _ (abs_nonneg a)
                calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
                  _ ≤ |w₀| * |w₀| ^ (2 * m + 1) :=
                      mul_le_mul h2 h1 (by norm_num) (le_of_lt hw0)
            _ = |a| * |w₀| * |w₀| ^ (2 * m + 1) := by ring
      have hmul : |a| ^ k * |flatJetLaw a m w₀| ≤ |a| ^ k * (|a| * |w₀|) :=
        mul_le_mul_of_nonneg_left hle (pow_nonneg (abs_nonneg a) k)
      have heq : |a| ^ k * (|a| * |w₀|) = |a| ^ (k + 1) * |w₀| := by
        rw [pow_succ]
        ring
      linarith
  have habs : Tendsto (fun n : ℕ => |(flatJetLaw a m)^[n] w₀|) atTop (𝓝 0) :=
    squeeze_zero (fun n => abs_nonneg _) hbound
      (by simpa using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg a) ha).mul_const |w₀|)
  exact tendsto_zero_iff_abs_tendsto_zero _ |>.mpr habs
theorem flatJetLaw_not_linear {a : ℝ} (ha : a ≠ 0) (m : ℕ) :
    ∃ w : ℝ, flatJetLaw a m w ≠ a * w := by
  refine ⟨2, ?_⟩
  have h2 : flatJetLaw a m 2 = a * 2 / 2 ^ (2 * m + 2) := by
    rw [flatJetLaw, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      max_eq_right (by norm_num : (1 : ℝ) ≤ 2)]
  rw [h2]
  intro h
  have h2pos : (0 : ℝ) < 2 ^ (2 * m + 2) := by positivity
  have h2ne : (2 : ℝ) ^ (2 * m + 2) ≠ 1 := by
    have hgt : (1 : ℝ) < 2 ^ (2 * m + 2) := by
      have hpos : 0 < 2 * m + 2 := by omega
      calc (1 : ℝ) = 1 ^ (2 * m + 2) := (one_pow _).symm
        _ < 2 ^ (2 * m + 2) := pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
    linarith
  field_simp at h
  exact h2ne h.symm

/-! ### Energy bookkeeping for the flat-jet law -/
noncomputable def flatJetEnergy (a : ℝ) (m : ℕ) (w e : ℝ) : ℝ :=
  e + (w ^ 2 - flatJetLaw a m w ^ 2) / 2
theorem flatJetEnergy_conserves (a : ℝ) (m : ℕ) (w e : ℝ) :
    flatJetLaw a m w ^ 2 / 2 + flatJetEnergy a m w e = w ^ 2 / 2 + e := by
  simp only [flatJetEnergy]
  ring
/-- **The truncation cannot be derived at any order.** Oddness, energy
conservation and global capture are all satisfied by a law that agrees with
`a w` on a whole neighbourhood of the fixed point (so at every derivative
order) and is not even of the quadratic form. Hence no finite truncation of
the coupling law is a consequence of the pillars. -/
theorem couplingLaw_truncation_not_forced {a : ℝ} (ha0 : a ≠ 0) (ha : |a| < 1)
    (m : ℕ) :
    ∃ (W : ℝ → ℝ) (E : ℝ → ℝ → ℝ),
      (∀ w, W (-w) = -W w) ∧
      (∀ w e, W w ^ 2 / 2 + E w e = w ^ 2 / 2 + e) ∧
      (∀ w₀, Tendsto (fun n => W^[n] w₀) atTop (𝓝 0)) ∧
      (∀ᶠ w in 𝓝 (0 : ℝ), W w = a * w) ∧
      (¬ ∃ b c : ℝ, ∀ w, W w = b * w + c * w ^ 2) := by
  refine ⟨flatJetLaw a m, flatJetEnergy a m, flatJetLaw_odd a m,
    flatJetEnergy_conserves a m, flatJetLaw_capture ha m, flatJetLaw_eventually_linear a m,
    ?_⟩
  rintro ⟨b, c, hbc⟩
  have hc : c = 0 := by
    have h1 := hbc 1
    have h2 := hbc (-1)
    rw [flatJetLaw_odd a m 1] at h2
    norm_num at h1 h2 ⊢
    linarith
  have hb : b = a := by
    have h1 := hbc 1
    rw [hc] at h1
    rw [flatJetLaw_eq_linear (by norm_num : |(1 : ℝ)| ≤ 1)] at h1
    norm_num at h1 ⊢
    linarith
  obtain ⟨w, hw⟩ := flatJetLaw_not_linear ha0 m
  exact hw (by rw [hbc w, hc, hb]; ring)

/-! ### The coupling fraction `κ` is a parameter, not a prediction -/
/-- The elastic knot-weave model realizes every coupling fraction in `(0,2)`:
`κ = 2M/(m+M)` is onto the capture window as the mass ratio varies. -/
theorem microKappa_surjective {κ : ℝ} (h0 : 0 < κ) (h2 : κ < 2) :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ microKappa m M = κ := by
  refine ⟨2 - κ, κ, by linarith, h0, ?_⟩
  unfold microKappa
  rw [show 2 - κ + κ = 2 by ring]
  ring
/-- The exact range of the microscopic coupling fraction is the capture
window. -/
theorem microKappa_range {κ : ℝ} :
    (0 < κ ∧ κ < 2) ↔ ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ microKappa m M = κ := by
  constructor
  · rintro ⟨h0, h2⟩
    exact microKappa_surjective h0 h2
  · rintro ⟨m, M, hm, hM, rfl⟩
    exact microKappa_window hm hM
/-- `κ` depends only on the mass ratio, not on the overall mass scale. -/
theorem microKappa_scaleInvariant {m M t : ℝ} (h : m + M ≠ 0) (ht : t ≠ 0) :
    microKappa (t * m) (t * M) = microKappa m M := by
  unfold microKappa
  have hden : t * m + t * M ≠ 0 := by
    intro hz
    apply h
    have : t * (m + M) = 0 := by rw [← hz]; ring
    exact (mul_eq_zero.mp this).resolve_left ht
  field_simp
/-- In terms of the mass ratio: `κ = 2 / (m/M + 1)`. -/
theorem microKappa_ratio {m M : ℝ} (hM : M ≠ 0) (h : m + M ≠ 0) :
    microKappa m M = 2 / (m / M + 1) := by
  unfold microKappa
  field_simp
/-- Swapping the knot and the cell reflects `κ` about `1`. -/
theorem microKappa_swap {m M : ℝ} (h : m + M ≠ 0) :
    microKappa M m = 2 - microKappa m M := by
  unfold microKappa
  have h' : M + m ≠ 0 := by
    intro hz
    exact h (by linarith)
  field_simp
  ring
/-- Some positive mass ratio gives `κ ≠ 1`: the symmetric value is a choice of
masses, not a prediction. -/
theorem microKappa_ne_one : ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ microKappa m M ≠ 1 := by
  refine ⟨3, 1, by norm_num, by norm_num, ?_⟩
  norm_num [microKappa]
/-- Replacing `κ` by `2 - κ` flips the sign of the relative speed. -/
theorem captureSpeed_two_sub (κ w₀ : ℝ) (n : ℕ) :
    captureSpeed (2 - κ) w₀ n = (-1) ^ n * captureSpeed κ w₀ n := by
  simp only [captureSpeed]
  have h : 1 - (2 - κ) = -(1 - κ) := by ring
  rw [h, neg_pow]
  ring
theorem captureSpeed_abs_two_sub (κ w₀ : ℝ) (n : ℕ) :
    |captureSpeed (2 - κ) w₀ n| = |captureSpeed κ w₀ n| := by
  rw [captureSpeed_two_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
/-- The relative kinetic energy is invariant under `κ ↦ 2 - κ`. -/
theorem captureKinetic_two_sub (κ w₀ : ℝ) (n : ℕ) :
    captureKinetic (2 - κ) w₀ n = captureKinetic κ w₀ n := by
  simp only [captureKinetic]
  rw [← sq_abs (captureSpeed (2 - κ) w₀ n), captureSpeed_abs_two_sub, sq_abs]
/-- The weave energy gain is invariant under `κ ↦ 2 - κ`: the two values are
indistinguishable by the energy exchange and the speed magnitude. -/
theorem captureWeaveEnergy_two_sub (κ w₀ e₀ : ℝ) (n : ℕ) :
    captureWeaveEnergy (2 - κ) w₀ e₀ n = captureWeaveEnergy κ w₀ e₀ n := by
  simp only [captureWeaveEnergy]
  have hcoef : (2 - κ) * (1 - (2 - κ) / 2) = κ * (1 - κ / 2) := by ring
  have hsum : ∑ k ∈ Finset.range n, ((1 - (2 - κ)) ^ 2) ^ k
      = ∑ k ∈ Finset.range n, ((1 - κ) ^ 2) ^ k := by
    apply Finset.sum_congr rfl
    intro k _
    rw [show 1 - (2 - κ) = -(1 - κ) by ring, neg_sq]
  rw [hcoef, hsum]
end Wavetime
