import WavetimeBH.Part15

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
open Filter Topology
open Filter Topology Polynomial
open scoped BigOperators
/-- **Quantum AMPS monogamy for a field mode.** If the `AB` marginal of a pure
state is maximally entangled (`d` levels), then `B` factorizes from `R`:
`ρ_BR = ρ_B ⊗ ρ_R`. `d` is the mode cutoff; `e` is the environment size. -/
theorem amps_monogamy_mode {d e : ℕ} [NeZero d] [NeZero e]
    (T : TriAmpD d e)
    (hAB : ∀ i j i' j', rhoABD T i j i' j' = bellProjD d i j i' j') :
    ∀ (j : Fin d) (k : Fin e) (j' : Fin d) (k' : Fin e),
      rhoBRD T j k j' k' = rhoBD T j j' * rhoRD T k k' := by
  have hd : (0 : ℝ) < d := by exact_mod_cast NeZero.pos d
  have hdc : (d : ℂ) ≠ 0 := by
    exact_mod_cast (NeZero.ne d : d ≠ 0)
  have hdiag := amps_bell_diag_mode T hAB
  have hzero := amps_bell_offdiag_mode T hAB
  -- all diagonal amplitudes agree
  have heq : ∀ i (k : Fin e), T i i k = T 0 0 k := by
    intro i k
    have hcross : (∑ k, T i i k * star (T 0 0 k)) = ((1 / (d : ℝ) : ℝ) : ℂ) := by
      have h := hAB i i 0 0
      simpa [rhoABD, bellProjD] using h
    have hsum : (∑ k, Complex.normSq (T i i k - T 0 0 k)) = 0 := by
      have hexp : ∀ k, Complex.normSq (T i i k - T 0 0 k)
          = Complex.normSq (T i i k) + Complex.normSq (T 0 0 k)
            - 2 * (T i i k * star (T 0 0 k)).re := fun k => normSq_sub _ _
      calc (∑ k, Complex.normSq (T i i k - T 0 0 k))
          = ∑ k, (Complex.normSq (T i i k) + Complex.normSq (T 0 0 k)
              - 2 * (T i i k * star (T 0 0 k)).re) := by
            apply Finset.sum_congr rfl
            intro k _
            exact hexp k
        _ = (∑ k, Complex.normSq (T i i k)) + (∑ k, Complex.normSq (T 0 0 k))
              - 2 * (∑ k, (T i i k * star (T 0 0 k))).re := by
            rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
              Complex.re_sum]
        _ = 0 := by
            rw [hdiag i i, hdiag 0 0, hcross]
            simp only [if_true, Complex.ofReal_re]
            ring
    have hk := (Finset.sum_eq_zero_iff_of_nonneg
      (fun k _ => Complex.normSq_nonneg (T i i k - T 0 0 k))).mp hsum k (Finset.mem_univ k)
    exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp hk)
  -- the R marginal is d times the chi chi-dagger
  have hR : ∀ k k', rhoRD T k k' = (d : ℂ) * (T 0 0 k * star (T 0 0 k')) := by
    intro k k'
    unfold rhoRD
    calc (∑ i, ∑ j, T i j k * star (T i j k'))
        = ∑ i, (T i i k * star (T i i k')) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_eq_single i]
          · intro j _ hji
            rw [hzero i j hji.symm k, zero_mul]
          · intro h
            exact absurd (Finset.mem_univ i) h
      _ = ∑ _i : Fin d, (T 0 0 k * star (T 0 0 k')) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [heq i k, heq i k']
      _ = (d : ℂ) * (T 0 0 k * star (T 0 0 k')) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- the B marginal is the identity over d
  have hB : ∀ j j', rhoBD T j j' = if j = j' then 1 / (d : ℂ) else 0 := by
    intro j j'
    by_cases hjj : j = j'
    · subst hjj
      unfold rhoBD
      rw [Finset.sum_eq_single j]
      · have h := hAB j j j j
        simpa [rhoABD, bellProjD] using h
      · intro i _ hi
        apply Finset.sum_eq_zero
        intro k _
        rw [hzero i j hi k, zero_mul]
      · intro h
        exact absurd (Finset.mem_univ j) h
    · rw [if_neg hjj]
      apply Finset.sum_eq_zero
      intro i _
      apply Finset.sum_eq_zero
      intro k _
      by_cases hi : i = j
      · simp [hzero i j' (fun h => hjj (hi.symm.trans h)) k]
      · rw [hzero i j hi k, zero_mul]
  intro j k j' k'
  by_cases hjj : j = j'
  · subst hjj
    rw [hB, if_pos rfl, hR]
    unfold rhoBRD
    rw [Finset.sum_eq_single j]
    · rw [heq j k, heq j k']
      field_simp
    · intro i _ hi
      rw [hzero i j hi k, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ j) h
  · rw [hB, if_neg hjj, zero_mul]
    unfold rhoBRD
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i = j
    · simp [hzero i j' (fun h => hjj (hi.symm.trans h)) k']
    · rw [hzero i j hi k, zero_mul]
/-- **Firewall dichotomy for a field mode.** For `d ≥ 2`, a smooth horizon
(`AB` maximally entangled) excludes the late mode `B` being maximally
entangled with the radiation `R`. -/
theorem amps_firewall_mode {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    (T : TriAmpD d d)
    (hAB : ∀ i j i' j', rhoABD T i j i' j' = bellProjD d i j i' j') :
    ¬ (∀ j k j' k', rhoBRD T j k j' k' = bellProjD d j k j' k') := by
  intro hBR
  have hmono := amps_monogamy_mode T hAB
  have hzero := amps_bell_offdiag_mode T hAB
  have h01 : (0 : Fin d) ≠ 1 := by
    intro h
    have hv := congrArg Fin.val h
    simp at hv
    omega
  have h1 : rhoBRD T 0 0 1 1 = ((1 / (d : ℝ) : ℝ) : ℂ) := by
    simpa [bellProjD] using hBR 0 0 1 1
  have h2 : rhoBRD T 0 0 1 1 = rhoBD T 0 1 * rhoRD T 0 1 := hmono 0 0 1 1
  have hB01 : rhoBD T 0 1 = 0 := by
    unfold rhoBD
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro k _
    by_cases hi : i = 0
    · have hi1 : i ≠ 1 := by rw [hi]; exact h01
      simp [hzero i 1 hi1 k]
    · rw [hzero i 0 hi k, zero_mul]
  rw [h2, hB01] at h1
  simp only [zero_mul] at h1
  have hd0 : (0 : ℝ) < d := by exact_mod_cast NeZero.pos d
  have hne : ((1 / (d : ℝ) : ℝ) : ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    positivity
  exact hne h1.symm
section ContinuumAmps
variable {d : ℕ} [NeZero d]
abbrev FieldAmp (d : ℕ) := Fin d → Fin d → ℕ → ℂ
/-- The `AB` marginal. -/
noncomputable def rhoABI {d : ℕ} (T : FieldAmp d) (i j i' j' : Fin d) : ℂ :=
  ∑' k, T i j k * star (T i' j' k)
/-- The `BR` marginal. -/
noncomputable def rhoBRI {d : ℕ} (T : FieldAmp d) (j : Fin d) (k : ℕ) (j' : Fin d)
    (k' : ℕ) : ℂ :=
  ∑ i, T i j k * star (T i j' k')
/-- The `B` marginal. -/
noncomputable def rhoBI {d : ℕ} (T : FieldAmp d) (j j' : Fin d) : ℂ :=
  ∑ i, ∑' k, T i j k * star (T i j' k)
/-- The `R` marginal. -/
noncomputable def rhoRI {d : ℕ} (T : FieldAmp d) (k k' : ℕ) : ℂ :=
  ∑ i, ∑ j, T i j k * star (T i j k')
/-- The projector on the maximally entangled state `(1/√d) ∑ᵢ |ii⟩`. -/
noncomputable def bellProjGen (d : ℕ) (i j i' j' : Fin d) : ℂ :=
  if i = j ∧ i' = j' then ((1 / (d : ℝ) : ℝ) : ℂ) else 0
variable {d : ℕ} [NeZero d]
/-- Cross terms of `ℓ²` sequences are summable: `|ab| ≤ (a²+b²)/2`. -/
theorem summable_cross {T : FieldAmp d}
    (hT : ∀ i j, Summable (fun k => Complex.normSq (T i j k))) (i j i' j' : Fin d) :
    Summable (fun k => T i j k * star (T i' j' k)) := by
  apply Summable.of_norm
  have hle : ∀ k, ‖T i j k * star (T i' j' k)‖
      ≤ (Complex.normSq (T i j k) + Complex.normSq (T i' j' k)) / 2 := by
    intro k
    rw [norm_mul, norm_star, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    nlinarith [sq_nonneg (‖T i j k‖ - ‖T i' j' k‖)]
  exact Summable.of_nonneg_of_le (fun k => norm_nonneg _) hle
    (((hT i j).add (hT i' j')).div_const 2)
/-- The squared norm of a difference of two `ℓ²` sequences is summable. -/
theorem summable_sub_normSq {T : FieldAmp d}
    (hT : ∀ i j, Summable (fun k => Complex.normSq (T i j k))) (i i' : Fin d) :
    Summable (fun k => Complex.normSq (T i i k - T i' i' k)) := by
  refine Summable.of_nonneg_of_le
    (f := fun k => 2 * Complex.normSq (T i i k) + 2 * Complex.normSq (T i' i' k))
    (fun k => Complex.normSq_nonneg _) ?_ ?_
  · intro k
    simp only [Complex.normSq_eq_norm_sq]
    have h1 : ‖T i i k - T i' i' k‖ ≤ ‖T i i k‖ + ‖T i' i' k‖ := norm_sub_le _ _
    have h2 : ‖T i i k - T i' i' k‖ ^ 2 ≤ (‖T i i k‖ + ‖T i' i' k‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h3 : (‖T i i k‖ + ‖T i' i' k‖) ^ 2
        ≤ 2 * ‖T i i k‖ ^ 2 + 2 * ‖T i' i' k‖ ^ 2 := by
      nlinarith [sq_nonneg (‖T i i k‖ - ‖T i' i' k‖)]
    linarith
  · exact (Summable.mul_left 2 (hT i i)).add (Summable.mul_left 2 (hT i' i'))
/-- Diagonal squared norms. -/
theorem amps_bell_diagI {T : FieldAmp d}
    (hT : ∀ i j, Summable (fun k => Complex.normSq (T i j k)))
    (hAB : ∀ i j i' j', rhoABI T i j i' j' = bellProjGen d i j i' j') :
    ∀ i j : Fin d, (∑' k, Complex.normSq (T i j k)) = if i = j then (1 : ℝ) / d else 0 := by
  intro i j
  have h : (∑' k, T i j k * star (T i j k)) = bellProjGen d i j i j := hAB i j i j
  have h1 : (∑' k, T i j k * star (T i j k))
      = ↑(∑' k, Complex.normSq (T i j k)) := by
    rw [Complex.ofReal_tsum]
    exact tsum_congr (fun k => (ofReal_normSq (T i j k)).symm)
  rw [h1] at h
  have hre := congrArg Complex.re h
  simp only [Complex.ofReal_re, bellProjGen] at hre
  by_cases hij : i = j
  · rw [if_pos (show i = j ∧ i = j from ⟨hij, hij⟩)] at hre
    rw [if_pos hij]
    simpa using hre
  · rw [if_neg (show ¬ (i = j ∧ i = j) from fun hh => hij hh.1)] at hre
    rw [if_neg hij]
    simpa using hre
end ContinuumAmps
end Wavetime
