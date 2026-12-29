import WavetimeBH.Part13

namespace Wavetime
open Filter Topology Matrix

/-!
# Black holes as topological defects in the weave

Formal core of the topological-defect picture from `Blackholes/BHMath.md`,
rewritten in Wavetime terms: the defect is a winding of the tick phase in the
weave, and the horizon is where the defect field reaches the propagation
speed `c`.

Notation: `α` is the defect-field normalization, `N` the winding number,
`M` the knot mass, `mP` the Planck mass.
-/
open MeasureTheory Set
open Filter Topology

/-! ## Hadamard recursion in 4D -/
theorem kerrMass_deriv_S (S J : ℝ) (hS : 0 < S) :
    HasDerivAt (fun S => kerrMass S J) (kerrTemperature S J) S := by
  have h1 : HasDerivAt (fun S : ℝ => S / (4 * Real.pi)) (1 / (4 * Real.pi)) S := by
    simpa using (hasDerivAt_id S).div_const (4 * Real.pi)
  have h2 : HasDerivAt ((fun _ : ℝ => Real.pi * J ^ 2) / id)
      (-(Real.pi * J ^ 2) / S ^ 2) S := by
    have h := (hasDerivAt_const S (Real.pi * J ^ 2)).div (hasDerivAt_id S) hS.ne'
    convert h using 1
    simp
  have hfun : (fun S : ℝ => kerrU S J)
      = (fun S => S / (4 * Real.pi)) + ((fun _ => Real.pi * J ^ 2) / id) := by
    funext x
    simp only [kerrU, Pi.add_apply, Pi.div_apply, id_eq]
  have hu : HasDerivAt (fun S : ℝ => kerrU S J)
      (1 / (4 * Real.pi) - Real.pi * J ^ 2 / S ^ 2) S := by
    rw [hfun]
    have h := h1.add h2
    convert h using 1
    ring
  have hpos : kerrU S J ≠ 0 := by
    unfold kerrU
    positivity
  have hs := hu.sqrt hpos
  unfold kerrMass kerrTemperature
  exact hs
theorem kerrU_pos (S J : ℝ) (hS : 0 < S) : 0 < kerrU S J := by
  unfold kerrU
  positivity
theorem kerrTemperature_eq (S J : ℝ) (hS : 0 < S) :
    kerrTemperature S J
      = (S ^ 2 - (2 * Real.pi * J) ^ 2) / (8 * Real.pi * S ^ 2 * Real.sqrt (kerrU S J)) := by
  unfold kerrTemperature
  have hu : Real.sqrt (kerrU S J) ≠ 0 := (Real.sqrt_pos.mpr (kerrU_pos S J hS)).ne'
  field_simp
  ring
/-- The horizon temperature vanishes exactly at extremality `S = 2πJ`. -/
theorem kerrTemperature_eq_zero_iff (S J : ℝ) (hS : 0 < S) (hJ : 0 < J) :
    kerrTemperature S J = 0 ↔ S = 2 * Real.pi * J := by
  rw [kerrTemperature_eq S J hS, div_eq_zero_iff]
  have hden : 8 * Real.pi * S ^ 2 * Real.sqrt (kerrU S J) ≠ 0 := by
    have := Real.sqrt_pos.mpr (kerrU_pos S J hS)
    positivity
  rw [or_iff_left hden]
  have hK : 0 < 2 * Real.pi * J := by positivity
  constructor
  · intro h
    have h3 : (S - 2 * Real.pi * J) * (S + 2 * Real.pi * J) = 0 := by nlinarith
    have h4 : S + 2 * Real.pi * J ≠ 0 := by positivity
    rcases mul_eq_zero.mp h3 with h5 | h5
    · linarith
    · exact absurd h5 h4
  · intro h
    rw [h]
    ring
/-- The outer horizon `S > 2πJ` has positive temperature; the inner one has
negative temperature. -/
theorem kerrTemperature_pos_iff (S J : ℝ) (hS : 0 < S) (hJ : 0 < J) :
    0 < kerrTemperature S J ↔ 2 * Real.pi * J < S := by
  rw [kerrTemperature_eq S J hS, div_pos_iff]
  have hden : 0 < 8 * Real.pi * S ^ 2 * Real.sqrt (kerrU S J) := by
    have := Real.sqrt_pos.mpr (kerrU_pos S J hS)
    positivity
  constructor
  · rintro (⟨h1, _⟩ | ⟨h1, h2⟩)
    · have h3 : 0 < (S - 2 * Real.pi * J) * (S + 2 * Real.pi * J) := by nlinarith
      have h4 : 0 ≤ S + 2 * Real.pi * J := by positivity
      have h5 : 0 < S - 2 * Real.pi * J := pos_of_mul_pos_left h3 h4
      linarith
    · exact absurd hden (not_lt.mpr h2.le)
  · intro h
    left
    constructor
    · have h3 : 0 < (S - 2 * Real.pi * J) * (S + 2 * Real.pi * J) :=
        mul_pos (by linarith) (by positivity)
      nlinarith
    · exact hden

/-! ## Quantum AMPS: monogamy of entanglement -/
/-- Amplitudes of a pure state on `A ⊗ B ⊗ R`, three qubits. -/
abbrev TriAmp := Fin 2 → Fin 2 → Fin 2 → ℂ
/-- The `AB` marginal of a tripartite pure state. -/
noncomputable def rhoAB (T : TriAmp) (i j i' j' : Fin 2) : ℂ :=
  ∑ k, T i j k * star (T i' j' k)
/-- The `BR` marginal of a tripartite pure state. -/
noncomputable def rhoBR (T : TriAmp) (j k j' k' : Fin 2) : ℂ :=
  ∑ i, T i j k * star (T i j' k')
/-- The `B` marginal of a tripartite pure state. -/
noncomputable def rhoB (T : TriAmp) (j j' : Fin 2) : ℂ :=
  ∑ i, ∑ k, T i j k * star (T i j' k)
/-- The `R` marginal of a tripartite pure state. -/
noncomputable def rhoR (T : TriAmp) (k k' : Fin 2) : ℂ :=
  ∑ i, ∑ j, T i j k * star (T i j k')
/-- The projector on the Bell state `(|00⟩+|11⟩)/√2`. -/
noncomputable def bellProj (i j i' j' : Fin 2) : ℂ :=
  if i = j ∧ i' = j' then (1/2 : ℂ) else 0
theorem ofReal_normSq (z : ℂ) : ((Complex.normSq z : ℝ) : ℂ) = z * star z := by
  rw [Complex.normSq_eq_conj_mul_self, Complex.star_def, mul_comm]
theorem normSq_sub (a b : ℂ) :
    Complex.normSq (a - b) = Complex.normSq a + Complex.normSq b - 2 * (a * star b).re := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring
/-- The squared norms of the amplitudes seen as a complex sum. -/
theorem sum_normSq_eq (T : TriAmp) (i j : Fin 2) :
    ((∑ k, Complex.normSq (T i j k) : ℝ) : ℂ) = ∑ k, T i j k * star (T i j k) := by
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  push_cast
  rw [ofReal_normSq, ofReal_normSq]
/-- If the `AB` marginal is the Bell projector, the diagonal squared norms
are `1/2` on the `i = j` entries and `0` off them. -/
theorem amps_bell_diag (T : TriAmp)
    (hAB : ∀ i j i' j', rhoAB T i j i' j' = bellProj i j i' j') :
    ∀ i j : Fin 2, (∑ k, Complex.normSq (T i j k)) = if i = j then 1/2 else 0 := by
  intro i j
  have h := hAB i j i j
  simp only [rhoAB, bellProj] at h
  have h' : ((∑ k, Complex.normSq (T i j k) : ℝ) : ℂ)
      = if i = j then (1/2 : ℂ) else 0 := by
    rw [sum_normSq_eq T i j, h]
    simp
  by_cases hij : i = j
  · have := congrArg Complex.re h'
    simpa [hij] using this
  · have := congrArg Complex.re h'
    simpa [hij] using this
/-- If the `AB` marginal is the Bell projector, every amplitude with
`i ≠ j` vanishes. -/
theorem amps_bell_offdiag (T : TriAmp)
    (hAB : ∀ i j i' j', rhoAB T i j i' j' = bellProj i j i' j') :
    ∀ i j : Fin 2, i ≠ j → ∀ k, T i j k = 0 := by
  intro i j hij k
  have h := hAB i j i j
  have hif : ¬ (i = j ∧ i = j) := by
    intro hh; exact hij hh.1
  simp only [rhoAB, bellProj, if_neg hif] at h
  have hsum : (∑ k, Complex.normSq (T i j k)) = 0 := by
    have h' : ((∑ k, Complex.normSq (T i j k) : ℝ) : ℂ) = 0 := by
      rw [sum_normSq_eq T i j, h]
    have := congrArg Complex.re h'
    simpa using this
  have hk := (Finset.sum_eq_zero_iff_of_nonneg
    (fun k _ => Complex.normSq_nonneg (T i j k))).mp hsum k (Finset.mem_univ k)
  exact Complex.normSq_eq_zero.mp hk
/-- **Quantum AMPS monogamy.** For a pure state on `A ⊗ B ⊗ R`, if the `AB`
marginal is a maximally entangled Bell pair then `B` factorizes from `R`:
`ρ_BR = ρ_B ⊗ ρ_R`. In AMPS language: a smooth horizon (`B` paired with its
interior partner `A`) leaves `B` uncorrelated with the early radiation `R`,
so `B` cannot also be purified by `R`. -/
theorem amps_monogamy (T : TriAmp)
    (hAB : ∀ i j i' j', rhoAB T i j i' j' = bellProj i j i' j') :
    ∀ j k j' k', rhoBR T j k j' k' = rhoB T j j' * rhoR T k k' := by
  have hzero := amps_bell_offdiag T hAB
  have hdiag := amps_bell_diag T hAB
  have hcross : (∑ k, T 0 0 k * star (T 1 1 k)) = 1/2 := by
    have h := hAB 0 0 1 1
    simpa [rhoAB, bellProj] using h
  have heq : ∀ k, T 0 0 k = T 1 1 k := by
    have hsum : (∑ k, Complex.normSq (T 0 0 k - T 1 1 k)) = 0 := by
      have hexp : ∀ k, Complex.normSq (T 0 0 k - T 1 1 k)
          = Complex.normSq (T 0 0 k) + Complex.normSq (T 1 1 k)
            - 2 * (T 0 0 k * star (T 1 1 k)).re := fun k => normSq_sub _ _
      calc (∑ k, Complex.normSq (T 0 0 k - T 1 1 k))
          = ∑ k, (Complex.normSq (T 0 0 k) + Complex.normSq (T 1 1 k)
              - 2 * (T 0 0 k * star (T 1 1 k)).re) := by
            apply Finset.sum_congr rfl
            intro k _
            exact hexp k
        _ = (∑ k, Complex.normSq (T 0 0 k)) + (∑ k, Complex.normSq (T 1 1 k))
              - 2 * (∑ k, (T 0 0 k * star (T 1 1 k))).re := by
            rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
              Complex.re_sum]
        _ = 0 := by
            rw [hdiag 0 0, hdiag 1 1, hcross]
            norm_num
    intro k
    have hk := (Finset.sum_eq_zero_iff_of_nonneg
      (fun k _ => Complex.normSq_nonneg (T 0 0 k - T 1 1 k))).mp hsum k (Finset.mem_univ k)
    exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp hk)
  have hnorm : T 1 1 0 * star (T 1 1 0) + T 1 1 1 * star (T 1 1 1) = 1/2 := by
    have h := hdiag 1 1
    rw [Fin.sum_univ_two] at h
    norm_num at h
    have h2 : ((Complex.normSq (T 1 1 0) + Complex.normSq (T 1 1 1) : ℝ) : ℂ)
        = (1/2 : ℂ) := by
      have := congrArg (fun x : ℝ => (x : ℂ)) h
      simpa using this
    push_cast at h2
    rwa [ofReal_normSq, ofReal_normSq] at h2
  have hB : ∀ j j', rhoB T j j' = if j = j' then (1/2 : ℂ) else 0 := by
    intro j j'
    fin_cases j <;> fin_cases j'
    · simpa [rhoB, Fin.sum_univ_two, hzero 0 1 (by decide), hzero 1 0 (by decide), heq]
        using hnorm
    · simp [rhoB, Fin.sum_univ_two, hzero 0 1 (by decide), hzero 1 0 (by decide)]
    · simp [rhoB, Fin.sum_univ_two, hzero 0 1 (by decide), hzero 1 0 (by decide)]
    · simpa [rhoB, Fin.sum_univ_two, hzero 0 1 (by decide), hzero 1 0 (by decide)]
        using hnorm
  have hBR : ∀ j k j' k', rhoBR T j k j' k'
      = if j = j' then T 1 1 k * star (T 1 1 k') else 0 := by
    intro j k j' k'
    fin_cases j <;> fin_cases j' <;>
      simp [rhoBR, Fin.sum_univ_two, hzero 0 1 (by decide), hzero 1 0 (by decide), heq]
  have hR : ∀ k k', rhoR T k k' = 2 * (T 1 1 k * star (T 1 1 k')) := by
    intro k k'
    simp [rhoR, Fin.sum_univ_two, hzero 0 1 (by decide), hzero 1 0 (by decide), heq]
    ring
  intro j k j' k'
  rw [hBR, hB, hR]
  by_cases hj : j = j'
  · simp only [hj, ↓reduceIte]; ring
  · simp [hj]
end Wavetime
