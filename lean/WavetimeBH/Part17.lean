import WavetimeBH.Part16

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
section ContinuumAmps
variable {d : ℕ} [NeZero d]
variable {d : ℕ} [NeZero d]
/-- Off-diagonal amplitudes vanish. -/
theorem amps_bell_offdiagI {T : FieldAmp d}
    (hT : ∀ i j, Summable (fun k => Complex.normSq (T i j k)))
    (hAB : ∀ i j i' j', rhoABI T i j i' j' = bellProjGen d i j i' j') :
    ∀ i j : Fin d, i ≠ j → ∀ k, T i j k = 0 := by
  intro i j hij k
  have hdiag := amps_bell_diagI hT hAB
  have hsum : (∑' k, Complex.normSq (T i j k)) = 0 := by
    rw [hdiag i j, if_neg hij]
  have hle : Complex.normSq (T i j k) ≤ ∑' k, Complex.normSq (T i j k) := by
    have := (hT i j).sum_le_tsum {k} (fun n _ => Complex.normSq_nonneg (T i j n))
    simpa using this
  rw [hsum] at hle
  exact Complex.normSq_eq_zero.mp (le_antisymm hle (Complex.normSq_nonneg _))
/-- All diagonal amplitudes agree. -/
theorem amps_diag_eqI {T : FieldAmp d}
    (hT : ∀ i j, Summable (fun k => Complex.normSq (T i j k)))
    (hAB : ∀ i j i' j', rhoABI T i j i' j' = bellProjGen d i j i' j')
    (i : Fin d) (k : ℕ) : T i i k = T 0 0 k := by
  have hdiag := amps_bell_diagI hT hAB
  have hcr : (∑' k, T i i k * star (T 0 0 k)) = ((1 / (d : ℝ) : ℝ) : ℂ) := by
    have h := hAB i i 0 0
    simpa [rhoABI, bellProjGen] using h
  have hs1 := summable_sub_normSq hT i 0
  have hs2 := summable_cross hT i i 0 0
  have hsre : Summable (fun k => (T i i k * star (T 0 0 k)).re) :=
    hs2.map Complex.reCLM Complex.reCLM.continuous
  have hsum : (∑' k, Complex.normSq (T i i k - T 0 0 k)) = 0 := by
    have hpt : ∀ k, Complex.normSq (T i i k - T 0 0 k)
        = Complex.normSq (T i i k) + Complex.normSq (T 0 0 k)
          - 2 * (T i i k * star (T 0 0 k)).re := fun k => normSq_sub _ _
    calc (∑' k, Complex.normSq (T i i k - T 0 0 k))
        = ∑' k, (Complex.normSq (T i i k) + Complex.normSq (T 0 0 k)
            - 2 * (T i i k * star (T 0 0 k)).re) := tsum_congr hpt
      _ = (∑' k, (Complex.normSq (T i i k) + Complex.normSq (T 0 0 k)))
            - ∑' k, 2 * (T i i k * star (T 0 0 k)).re := by
          rw [Summable.tsum_sub ((hT i i).add (hT 0 0)) (hsre.mul_left 2)]
      _ = (∑' k, Complex.normSq (T i i k)) + (∑' k, Complex.normSq (T 0 0 k))
            - 2 * (∑' k, (T i i k * star (T 0 0 k)).re) := by
          rw [Summable.tsum_add (hT i i) (hT 0 0), tsum_mul_left]
      _ = (∑' k, Complex.normSq (T i i k)) + (∑' k, Complex.normSq (T 0 0 k))
            - 2 * (∑' k, T i i k * star (T 0 0 k)).re := by
          rw [Complex.re_tsum hs2]
      _ = 0 := by
          rw [hdiag i i, hdiag 0 0, hcr]
          simp only [if_true, Complex.ofReal_re]
          ring
  have hle : Complex.normSq (T i i k - T 0 0 k) ≤ ∑' k, Complex.normSq (T i i k - T 0 0 k) := by
    have := hs1.sum_le_tsum {k} (fun n _ => Complex.normSq_nonneg (T i i n - T 0 0 n))
    simpa using this
  rw [hsum] at hle
  have hk := le_antisymm hle (Complex.normSq_nonneg _)
  exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp hk)
/-- **AMPS monogamy in the continuum.** For a field mode on `A ⊗ B ⊗ R` with
`R = ℓ²(ℕ)` (separable continuum), if `AB` is maximally entangled then
`ρ_BR = ρ_B ⊗ ρ_R`. -/
theorem amps_monogamy_continuum {T : FieldAmp d}
    (hT : ∀ i j, Summable (fun k => Complex.normSq (T i j k)))
    (hAB : ∀ i j i' j', rhoABI T i j i' j' = bellProjGen d i j i' j') :
    ∀ (j : Fin d) (k : ℕ) (j' : Fin d) (k' : ℕ),
      rhoBRI T j k j' k' = rhoBI T j j' * rhoRI T k k' := by
  have hzero := amps_bell_offdiagI hT hAB
  have heq := amps_diag_eqI hT hAB
  have hdc : (d : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne d : d ≠ 0)
  have hR : ∀ k k', rhoRI T k k' = (d : ℂ) * (T 0 0 k * star (T 0 0 k')) := by
    intro k k'
    unfold rhoRI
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
  have hB : ∀ j j', rhoBI T j j' = if j = j' then 1 / (d : ℂ) else 0 := by
    intro j j'
    by_cases hjj : j = j'
    · subst hjj
      unfold rhoBI
      rw [Finset.sum_eq_single j]
      · have h := hAB j j j j
        simpa [rhoABI, bellProjGen] using h
      · intro i _ hi
        have hz : (fun k => T i j k * star (T i j k)) = fun _ => (0 : ℂ) := by
          funext k
          rw [hzero i j hi k, zero_mul]
        rw [hz, tsum_zero]
      · intro h
        exact absurd (Finset.mem_univ j) h
    · rw [if_neg hjj]
      apply Finset.sum_eq_zero
      intro i _
      have hz : (fun k => T i j k * star (T i j' k)) = fun _ => (0 : ℂ) := by
        funext k
        by_cases hi : i = j
        · rw [show T i j' k = 0 from hzero i j' (fun h => hjj (hi.symm.trans h)) k,
            star_zero, mul_zero]
        · rw [hzero i j hi k, zero_mul]
      rw [hz, tsum_zero]
  intro j k j' k'
  by_cases hjj : j = j'
  · subst hjj
    rw [hB, if_pos rfl, hR]
    unfold rhoBRI
    rw [Finset.sum_eq_single j]
    · rw [heq j k, heq j k']
      field_simp
    · intro i _ hi
      rw [hzero i j hi k, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ j) h
  · rw [hB, if_neg hjj, zero_mul]
    unfold rhoBRI
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i = j
    · rw [show T i j' k' = 0 from hzero i j' (fun h => hjj (hi.symm.trans h)) k',
        star_zero, mul_zero]
    · rw [hzero i j hi k, zero_mul]
end ContinuumAmps

/-! ## All-order Hadamard coefficients -/
/-- Log-series Hadamard coefficients: `V₀ = -P U₀/2`,
`2(k+1)(k+2) V_{k+1} + P V_k = 0`. -/
noncomputable def hadamardV (P : ℝ) : ℕ → ℝ
  | 0 => -P / 2
  | k + 1 => -P * hadamardV P k / (2 * (k + 1) * (k + 2))
/-- Power-series Hadamard coefficients: `U₀ = 1`, `U₁ = 0`,
`2(j+1)(j+2) U_{j+2} + P U_{j+1} + (4j+6) V_{j+1} = 0`. -/
noncomputable def hadamardU (P : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 0
  | j + 2 => -(P * hadamardU P (j + 1) + (4 * j + 6) * hadamardV P (j + 1))
      / (2 * (j + 1) * (j + 2))
theorem hadamardV_rec (P : ℝ) (k : ℕ) :
    2 * (k + 1) * (k + 2) * hadamardV P (k + 1) + P * hadamardV P k = 0 := by
  cases k with
  | zero =>
      simp [hadamardV]
      ring
  | succ k =>
      simp [hadamardV]
      field_simp
      ring
theorem hadamardU_rec (P : ℝ) (j : ℕ) :
    2 * (j + 1) * (j + 2) * hadamardU P (j + 2) + P * hadamardU P (j + 1)
      + (4 * j + 6) * hadamardV P (j + 1) = 0 := by
  simp [hadamardU]
  field_simp
  ring
open Filter Topology Polynomial
open scoped BigOperators
noncomputable def hadamardA (P : ℝ) (N : ℕ) : Polynomial ℝ :=
  Finset.sum (Finset.range N) (fun k => Polynomial.C (hadamardU P k) * Polynomial.X ^ k)
noncomputable def hadamardB (P : ℝ) (N : ℕ) : Polynomial ℝ :=
  Finset.sum (Finset.range N) (fun k => Polynomial.C (hadamardV P k) * Polynomial.X ^ k)
theorem hadamardA_coeff {P : ℝ} {N k : ℕ} (hk : k < N) :
    (hadamardA P N).coeff k = hadamardU P k := by
  unfold hadamardA
  rw [← lcoeff_apply, map_sum]
  rw [Finset.sum_eq_single k]
  · simp [lcoeff_apply]
  · intro b hb hbk
    rw [lcoeff_apply, coeff_C_mul_X_pow]
    simp [Ne.symm hbk]
  · intro hkn
    exact absurd (Finset.mem_range.mpr hk) hkn
theorem hadamardA_coeff_of_le {P : ℝ} {N k : ℕ} (hk : N ≤ k) :
    (hadamardA P N).coeff k = 0 := by
  unfold hadamardA
  rw [← lcoeff_apply, map_sum]
  rw [Finset.sum_eq_zero]
  intro b hb
  rw [lcoeff_apply, coeff_C_mul_X_pow]
  have hbk : b ≠ k := by
    have : b < N := Finset.mem_range.mp hb
    omega
  simp [Ne.symm hbk]
theorem hadamardB_coeff {P : ℝ} {N k : ℕ} (hk : k < N) :
    (hadamardB P N).coeff k = hadamardV P k := by
  unfold hadamardB
  rw [← lcoeff_apply, map_sum]
  rw [Finset.sum_eq_single k]
  · simp [lcoeff_apply]
  · intro b hb hbk
    rw [lcoeff_apply, coeff_C_mul_X_pow]
    simp [Ne.symm hbk]
  · intro hkn
    exact absurd (Finset.mem_range.mpr hk) hkn
theorem hadamardB_coeff_of_le {P : ℝ} {N k : ℕ} (hk : N ≤ k) :
    (hadamardB P N).coeff k = 0 := by
  unfold hadamardB
  rw [← lcoeff_apply, map_sum]
  rw [Finset.sum_eq_zero]
  intro b hb
  rw [lcoeff_apply, coeff_C_mul_X_pow]
  have hbk : b ≠ k := by
    have : b < N := Finset.mem_range.mp hb
    omega
  simp [Ne.symm hbk]
end Wavetime
