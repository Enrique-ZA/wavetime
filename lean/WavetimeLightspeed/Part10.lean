import WavetimeLightspeed.Part09

namespace Wavetime
open Filter Topology
open scoped BigOperators

/-! ## 1. Riding and paddling -/
/-- **Growth of a non-linear odd polynomial.** If any coefficient of degree at
least three is nonzero, the law is eventually superlinear in absolute value. -/
theorem oddPolyLaw_growth {n : ℕ} {a : ℕ → ℝ}
    (h : ∃ i ∈ Finset.range (n + 1), 1 ≤ i ∧ a i ≠ 0) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ w : ℝ, R ≤ |w| → |w| < |oddPolyLaw n a w| := by
  classical
  set I : Finset ℕ := (Finset.range (n + 1)).filter (fun i => a i ≠ 0) with hI
  have hIne : I.Nonempty := by
    obtain ⟨i, hi, -, hai⟩ := h
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, hai⟩⟩
  set i₀ : ℕ := I.max' hIne with hi₀
  have hi₀I : i₀ ∈ I := Finset.max'_mem I hIne
  have hi₀range : i₀ ∈ Finset.range (n + 1) := (Finset.mem_filter.mp hi₀I).1
  have hai₀ : a i₀ ≠ 0 := (Finset.mem_filter.mp hi₀I).2
  have hi₀1 : 1 ≤ i₀ := by
    obtain ⟨i, hi, hi1, hai⟩ := h
    have hle : i ≤ i₀ := Finset.le_max' I i (Finset.mem_filter.mpr ⟨hi, hai⟩)
    omega
  have hzero : ∀ j ∈ Finset.range (n + 1), i₀ < j → a j = 0 := by
    intro j hj hlt
    by_contra hne
    have hmem : j ∈ I := Finset.mem_filter.mpr ⟨hj, hne⟩
    have hle : j ≤ i₀ := Finset.le_max' I j hmem
    omega
  set S : ℝ := ∑ i ∈ Finset.range i₀, |a i| with hS
  have hSnon : 0 ≤ S := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  have ha₀ : 0 < |a i₀| := abs_pos.mpr hai₀
  refine ⟨max 1 (2 * (S + 1) / |a i₀|), le_trans zero_le_one (le_max_left _ _), ?_⟩
  intro w hw
  have hw1 : 1 ≤ |w| := le_trans (le_max_left _ _) hw
  have hwR : 2 * (S + 1) / |a i₀| ≤ |w| := le_trans (le_max_right _ _) hw
  have hw0 : 0 < |w| := lt_of_lt_of_le zero_lt_one hw1
  have hW : oddPolyLaw n a w
      = (∑ i ∈ Finset.range i₀, a i * w ^ (2 * i + 1)) + a i₀ * w ^ (2 * i₀ + 1) := by
    rw [oddPolyLaw]
    have hsub : Finset.range i₀ ⊆ Finset.range (n + 1) := by
      intro i hi
      rw [Finset.mem_range] at hi ⊢
      have hi₀n : i₀ < n + 1 := Finset.mem_range.mp hi₀range
      omega
    have hsd : ∑ i ∈ Finset.range (n + 1) \ Finset.range i₀, a i * w ^ (2 * i + 1)
        = a i₀ * w ^ (2 * i₀ + 1) := by
      apply Finset.sum_eq_single i₀
      · intro j hj hne
        have hjr : j ∈ Finset.range (n + 1) := (Finset.mem_sdiff.mp hj).1
        have hjn : j ∉ Finset.range i₀ := (Finset.mem_sdiff.mp hj).2
        have hle : i₀ ≤ j := by
          by_contra hlt
          exact hjn (Finset.mem_range.mpr (by omega))
        have hlt : i₀ < j := lt_of_le_of_ne hle (Ne.symm hne)
        rw [hzero j hjr hlt, zero_mul]
      · intro hnot
        exact absurd (Finset.mem_sdiff.mpr ⟨hi₀range, Finset.notMem_range_self⟩) hnot
    rw [← Finset.sum_sdiff hsub, hsd]
    ring
  have htail : |∑ i ∈ Finset.range i₀, a i * w ^ (2 * i + 1)| ≤ S * |w| ^ (2 * i₀) := by
    have h1 : |∑ i ∈ Finset.range i₀, a i * w ^ (2 * i + 1)|
        ≤ ∑ i ∈ Finset.range i₀, |a i * w ^ (2 * i + 1)| :=
      Finset.abs_sum_le_sum_abs _ _
    have h2 : ∑ i ∈ Finset.range i₀, |a i * w ^ (2 * i + 1)|
        ≤ ∑ i ∈ Finset.range i₀, |a i| * |w| ^ (2 * i₀) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul, abs_pow]
      have hii : i < i₀ := Finset.mem_range.mp hi
      have hle : |w| ^ (2 * i + 1) ≤ |w| ^ (2 * i₀) :=
        pow_le_pow_right₀ hw1 (by omega)
      exact mul_le_mul_of_nonneg_left hle (abs_nonneg _)
    have h3 : ∑ i ∈ Finset.range i₀, |a i| * |w| ^ (2 * i₀) = S * |w| ^ (2 * i₀) := by
      rw [hS, Finset.sum_mul]
    rw [h3] at h2
    exact le_trans h1 h2
  have hmain : |oddPolyLaw n a w|
      ≥ |a i₀| * |w| ^ (2 * i₀ + 1) - S * |w| ^ (2 * i₀) := by
    rw [hW]
    have h1 : |a i₀ * w ^ (2 * i₀ + 1)|
        - |∑ i ∈ Finset.range i₀, a i * w ^ (2 * i + 1)|
        ≤ |(∑ i ∈ Finset.range i₀, a i * w ^ (2 * i + 1)) + a i₀ * w ^ (2 * i₀ + 1)| := by
      have h := abs_sub_abs_le_abs_sub (a i₀ * w ^ (2 * i₀ + 1))
        (-(∑ i ∈ Finset.range i₀, a i * w ^ (2 * i + 1)))
      rw [abs_neg,
        show a i₀ * w ^ (2 * i₀ + 1) - -(∑ i ∈ Finset.range i₀, a i * w ^ (2 * i + 1))
          = (∑ i ∈ Finset.range i₀, a i * w ^ (2 * i + 1)) + a i₀ * w ^ (2 * i₀ + 1)
          from by ring] at h
      exact h
    rw [abs_mul, abs_pow] at h1
    linarith [htail]
  have hkey : 2 ≤ |a i₀| * |w| - S := by
    have h1 : |a i₀| * (2 * (S + 1) / |a i₀|) = 2 * (S + 1) := by field_simp
    have h2 : |a i₀| * (2 * (S + 1) / |a i₀|) ≤ |a i₀| * |w| :=
      mul_le_mul_of_nonneg_left hwR (le_of_lt ha₀)
    linarith
  have hp1 : |w| ≤ |w| ^ (2 * i₀) := by
    calc |w| = |w| ^ 1 := (pow_one _).symm
      _ ≤ |w| ^ (2 * i₀) := pow_le_pow_right₀ hw1 (by omega)
  have hX : |w| < |w| ^ (2 * i₀) * (|a i₀| * |w| - S) := by
    have hA : |w| * 2 ≤ |w| ^ (2 * i₀) * (|a i₀| * |w| - S) :=
      mul_le_mul hp1 hkey (by linarith) (pow_nonneg (abs_nonneg w) _)
    nlinarith [hw0]
  have hXeq : |w| ^ (2 * i₀) * (|a i₀| * |w| - S)
      = |a i₀| * |w| ^ (2 * i₀ + 1) - S * |w| ^ (2 * i₀) := by
    rw [pow_succ]
    ring
  linarith
/-- A non-linear odd polynomial law has an orbit that never rides. -/
theorem oddPolyLaw_no_global_capture {n : ℕ} {a : ℕ → ℝ}
    (h : ∃ i ∈ Finset.range (n + 1), 1 ≤ i ∧ a i ≠ 0) :
    ∃ w₀ : ℝ, ¬ Tendsto (fun k => (oddPolyLaw n a)^[k] w₀) atTop (𝓝 0) :=
  no_global_capture_of_growth (oddPolyLaw_growth h)
/-- **Global capture forces an odd polynomial law to be linear.** No truncation
assumption is needed: within the whole polynomial class, capture at every
initial speed leaves only `c w` with `|c| < 1`. -/
theorem oddPolyLaw_global_capture_linear {n : ℕ} {a : ℕ → ℝ}
    (hcap : ∀ w₀ : ℝ, Tendsto (fun k => (oddPolyLaw n a)^[k] w₀) atTop (𝓝 0)) :
    ∃ c : ℝ, |c| < 1 ∧ ∀ w : ℝ, oddPolyLaw n a w = c * w := by
  have hlin : ∀ i ∈ Finset.range (n + 1), 1 ≤ i → a i = 0 := by
    intro i hi hi1
    by_contra hne
    obtain ⟨w₀, hw⟩ := oddPolyLaw_no_global_capture ⟨i, hi, hi1, hne⟩
    exact hw (hcap w₀)
  have hW : ∀ w : ℝ, oddPolyLaw n a w = a 0 * w := by
    intro w
    rw [oddPolyLaw, Finset.sum_eq_single 0]
    · simp
    · intro j hj hne
      have hj1 : 1 ≤ j := by
        rcases Nat.eq_zero_or_pos j with h0 | hpos
        · exact absurd h0 hne
        · exact hpos
      rw [hlin j hj hj1, zero_mul]
    · intro h0
      exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h0
  have hfun : oddPolyLaw n a = fun w => a 0 * w := funext hW
  have h1 : Tendsto (fun k => (oddPolyLaw n a)^[k] 1) atTop (𝓝 0) := hcap 1
  have hwin := (captureSpeed_tendsto_iff (κ := 1 - a 0) (w₀ := 1) one_ne_zero).mp (by
    simpa [hfun, captureSpeed, iterate_mul] using h1)
  refine ⟨a 0, ?_, hW⟩
  rw [abs_lt]
  constructor <;> linarith [hwin.1, hwin.2]
/-- **No capturing non-linear law is an odd polynomial.** The classification
of the polynomial class transports: if a law captures and is not linear, then
it is not `oddPolyLaw n a` for any degree. -/
theorem not_oddPoly_of_capture_not_linear {W : ℝ → ℝ}
    (hcap : ∀ w₀ : ℝ, Tendsto (fun k => W^[k] w₀) atTop (𝓝 0))
    (hlin : ¬ ∃ c : ℝ, ∀ w, W w = c * w) {n : ℕ} {a : ℕ → ℝ} :
    ¬ ∀ w, W w = oddPolyLaw n a w := by
  intro h
  have hcap' : ∀ w₀ : ℝ, Tendsto (fun k => (oddPolyLaw n a)^[k] w₀) atTop (𝓝 0) := by
    intro w₀
    have h' := hcap w₀
    have hfun : W = oddPolyLaw n a := funext h
    rwa [hfun] at h'
  obtain ⟨c, -, hc⟩ := oddPolyLaw_global_capture_linear hcap'
  exact hlin ⟨c, fun w => by rw [h w, hc w]⟩
/-- The flat-jet law is not an odd polynomial of any degree: the polynomial
class is not a smoothness class. -/
theorem flatJetLaw_not_oddPoly {a : ℝ} (ha0 : a ≠ 0) (ha : |a| < 1) (m n : ℕ)
    (coeff : ℕ → ℝ) :
    ¬ ∀ w, flatJetLaw a m w = oddPolyLaw n coeff w := by
  apply not_oddPoly_of_capture_not_linear (flatJetLaw_capture ha m)
  rintro ⟨c, hc⟩
  have hc1 : c = a := by
    have h1 := hc 1
    rw [flatJetLaw_eq_linear (by norm_num : |(1 : ℝ)| ≤ 1)] at h1
    linarith
  obtain ⟨w, hw⟩ := flatJetLaw_not_linear ha0 m
  exact hw (by rw [hc w, hc1])
/-- `w exp(-w²)` is not an odd polynomial of any degree. -/
theorem expCaptureLaw_not_oddPoly {n : ℕ} {a : ℕ → ℝ} :
    ¬ ∀ w, expCaptureLaw w = oddPolyLaw n a w :=
  not_oddPoly_of_capture_not_linear expCaptureLaw_capture expCaptureLaw_not_linear
/-- **The coupling law without any truncation.** An energy-conserving odd
polynomial coupling that captures globally is linear, and its energy update is
fixed. This supersedes `couplingLaw_forced`, whose degree-two truncation is
not needed. -/
theorem couplingLaw_forced_poly {n : ℕ} {a : ℕ → ℝ} {E : ℝ → ℝ → ℝ}
    (hE : ∀ w e, (oddPolyLaw n a w) ^ 2 / 2 + E w e = w ^ 2 / 2 + e)
    (hcap : ∀ w₀ : ℝ, Tendsto (fun k => (oddPolyLaw n a)^[k] w₀) atTop (𝓝 0)) :
    ∃ c : ℝ, |c| < 1 ∧ (∀ w, oddPolyLaw n a w = c * w) ∧
      (∀ w e, E w e = e + (1 - c ^ 2) * w ^ 2 / 2) := by
  obtain ⟨c, hc, hW⟩ := oddPolyLaw_global_capture_linear hcap
  refine ⟨c, hc, hW, ?_⟩
  intro w e
  have h := hE w e
  rw [hW w] at h
  linarith
/-- The energy transferred per tick is maximal at `κ = 1`:
`κ(1 - κ/2) = 1/2 - (κ-1)²/2`. -/
theorem captureEnergy_coeff_le (κ : ℝ) : κ * (1 - κ / 2) ≤ 1 / 2 := by
  have h : κ * (1 - κ / 2) = 1 / 2 - (κ - 1) ^ 2 / 2 := by ring
  rw [h]
  nlinarith [sq_nonneg (κ - 1)]
end Wavetime
