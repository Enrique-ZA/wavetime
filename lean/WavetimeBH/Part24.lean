import WavetimeBH.Part23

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
open Filter Topology Polynomial
open scoped BigOperators
open Filter Topology Polynomial
open Filter Topology Polynomial
open Filter Topology Polynomial
open Filter Topology
open Filter Topology
open Filter Topology
open Filter Topology
open Filter Topology
open Filter Topology
open Filter Topology
open Filter Topology
open scoped Topology
open Filter Topology
theorem dnBox_eq {f r φ : ℝ → ℝ → ℝ} {u v : ℝ} (hr : r u v ≠ 0) (hf : f u v ≠ 0)
    (hru : DifferentiableAt ℝ (fun u => r u v) u)
    (hrv : DifferentiableAt ℝ (fun v => r u v) v)
    (hφvu : DifferentiableAt ℝ (fun u => deriv (fun v => φ u v) v) u)
    (hφuv : DifferentiableAt ℝ (fun v => deriv (fun u => φ u v) u) v)
    (hmix : deriv (fun u => deriv (fun v => φ u v) v) u
      = deriv (fun v => deriv (fun u => φ u v) u) v) :
    dnBox f r φ u v
      = -(2 / f u v) *
        (deriv (fun u => deriv (fun v => φ u v) v) u
          + (deriv (fun u => r u v) u / r u v) * deriv (fun v => φ u v) v
          + (deriv (fun v => r u v) v / r u v) * deriv (fun u => φ u v) u) := by
  unfold dnBox
  have hr2u : HasDerivAt (fun u : ℝ => (r u v) ^ 2)
      (2 * r u v * deriv (fun u => r u v) u) u := by
    have h := hru.hasDerivAt.pow 2
    convert h using 1
    ring
  have hr2v : HasDerivAt (fun v : ℝ => (r u v) ^ 2)
      (2 * r u v * deriv (fun v => r u v) v) v := by
    have h := hrv.hasDerivAt.pow 2
    convert h using 1
    ring
  have h1 : deriv (fun u : ℝ => - (r u v) ^ 2 * deriv (fun v => φ u v) v) u
      = - (2 * r u v * deriv (fun u => r u v) u * deriv (fun v => φ u v) v
          + (r u v) ^ 2 * deriv (fun u => deriv (fun v => φ u v) v) u) := by
    have hprod := hr2u.mul hφvu.hasDerivAt
    have hneg := hprod.neg
    have hfun : (fun u : ℝ => - (r u v) ^ 2 * deriv (fun v => φ u v) v)
        = -((fun u => (r u v) ^ 2) * (fun u => deriv (fun v => φ u v) v)) := by
      funext z
      simp only [Pi.mul_apply, Pi.neg_apply]
      ring
    rw [hfun]
    exact hneg.deriv
  have h2 : deriv (fun v : ℝ => - (r u v) ^ 2 * deriv (fun u => φ u v) u) v
      = - (2 * r u v * deriv (fun v => r u v) v * deriv (fun u => φ u v) u
          + (r u v) ^ 2 * deriv (fun v => deriv (fun u => φ u v) u) v) := by
    have hprod := hr2v.mul hφuv.hasDerivAt
    have hneg := hprod.neg
    have hfun : (fun v : ℝ => - (r u v) ^ 2 * deriv (fun u => φ u v) u)
        = -((fun v => (r u v) ^ 2) * (fun v => deriv (fun u => φ u v) u)) := by
      funext z
      simp only [Pi.mul_apply, Pi.neg_apply]
      ring
    rw [hfun]
    exact hneg.deriv
  rw [h1, h2, hmix]
  field_simp [hr, hf]
  ring

/-! ## Mode-pair count per angular shell -/
/-- The angular modes of a horizon of winding `N`: shell `l < N` with
`m < 2l+1`. This is the mode spectrum of the tick field on the horizon
sphere. -/
abbrev HorizonMode (N : ℕ) := Σ l : Fin N, Fin (2 * l.val + 1)
/-- A polarization mode: an angular mode times one of the two TT
polarizations. -/
abbrev PolarizedMode (N : ℕ) := HorizonMode N × Fin 2
/-- Shell `l` carries exactly `2l+1` angular mode pairs. -/
theorem shell_pair_count (l : ℕ) : Fintype.card (Fin (2 * l + 1)) = 2 * l + 1 :=
  Fintype.card_fin _
/-- The horizon of winding `N` carries `N²` angular mode pairs. -/
theorem card_horizonMode (N : ℕ) : Fintype.card (HorizonMode N) = N ^ 2 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Finset.sum_fin_eq_sum_range]
  trans ∑ i ∈ Finset.range N, (2 * i + 1)
  · apply Finset.sum_congr rfl
    intro i hi
    rw [dif_pos (Finset.mem_range.mp hi)]
  · exact sum_odd_eq_sq N
/-- With two TT polarizations per angular mode, the horizon carries `2N²`
polarization modes. -/
theorem card_polarizedMode (N : ℕ) : Fintype.card (PolarizedMode N) = 2 * N ^ 2 := by
  rw [Fintype.card_prod, Fintype.card_fin, card_horizonMode]
  ring
/-- Each polarization mode contributes the Euclidean action `βκ = 2π`
(`horizon_mode_action`), so the total action is `2N² · 2π = 4πN²`. -/
theorem horizon_total_action {κ : ℝ} (hκ : 0 < κ) (N : ℕ) :
    (∑ _ : PolarizedMode N, κ * euclideanPeriod κ) = 4 * Real.pi * N ^ 2 := by
  rw [Finset.sum_const, Finset.card_univ, card_polarizedMode, nsmul_eq_mul,
    horizon_mode_action hκ]
  push_cast
  ring
/-- The total Euclidean action equals the log of the microstate count:
the Boltzmann degeneracy is derived from the mode spectrum, not assumed. -/
theorem horizon_total_action_eq_log_microstates {κ : ℝ} (hκ : 0 < κ) (N : ℕ) :
    (∑ _ : PolarizedMode N, κ * euclideanPeriod κ) = Real.log (horizonMicrostates N) := by
  rw [horizon_total_action hκ, horizonMicrostates_log]
/-- **Operator-algebraic AMPS for the field mode.** Model the exterior purity
of the `BR` state by a purification hypothesis: the global pure-state
amplitude factorizes as `T i j k = χ i * ψ j k` (no `A`-`BR` entanglement, so
`BR` is pure). Then the horizon cannot be smooth: `AB` cannot be maximally
entangled for `d ≥ 2`. -/
theorem amps_purification_continuum {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {T : FieldAmp d} {χ : Fin d → ℂ} {ψ : Fin d → ℕ → ℂ}
    (hψ : ∀ j, Summable (fun k => Complex.normSq (ψ j k)))
    (hT : ∀ i j k, T i j k = χ i * ψ j k)
    (hAB : ∀ i j i' j', rhoABI T i j i' j' = bellProjGen d i j i' j') : False := by
  have h01 : (0 : Fin d) ≠ 1 := by
    intro h
    have hv := congrArg Fin.val h
    simp at hv
    omega
  have hTsum : ∀ i j, Summable (fun k => Complex.normSq (T i j k)) := by
    intro i j
    have hfun : (fun k => Complex.normSq (T i j k))
        = fun k => Complex.normSq (χ i) * Complex.normSq (ψ j k) := by
      funext k
      rw [hT, Complex.normSq_mul]
    rw [hfun]
    exact (hψ j).mul_left _
  have hdiag := amps_bell_diagI hTsum hAB
  -- the 00 diagonal gives N0 * |χ0|² = 1/d
  have hN0 : (∑' k, Complex.normSq (ψ 0 k)) * Complex.normSq (χ 0) = 1 / d := by
    have h := hdiag 0 0
    rw [if_pos rfl] at h
    rw [show (∑' k, Complex.normSq (T 0 0 k))
        = (∑' k, Complex.normSq (ψ 0 k)) * Complex.normSq (χ 0) from ?_] at h
    · exact h
    · rw [show (∑' k, Complex.normSq (T 0 0 k))
          = ∑' k, Complex.normSq (χ 0) * Complex.normSq (ψ 0 k) from
            tsum_congr (fun k => by rw [hT, Complex.normSq_mul])]
      rw [tsum_mul_left]
      ring
  have hd0 : (0 : ℝ) < d := by exact_mod_cast NeZero.pos d
  have hchi0 : 0 < Complex.normSq (χ 0) := by
    rcases mul_pos_iff.mp (by rw [hN0]; positivity : 0 < (∑' k, Complex.normSq (ψ 0 k)) * Complex.normSq (χ 0)) with
      ⟨_, h⟩ | ⟨h1, h2⟩
    · exact h
    · exact absurd h1 (not_lt.mpr (tsum_nonneg (fun k => Complex.normSq_nonneg _)))
  -- the 01 diagonal is zero, hence N1 = 0
  have hN1 : (∑' k, Complex.normSq (ψ 1 k)) = 0 := by
    have h := hdiag 0 1
    rw [if_neg h01] at h
    have h' : (∑' k, Complex.normSq (T 0 1 k))
        = Complex.normSq (χ 0) * (∑' k, Complex.normSq (ψ 1 k)) := by
      rw [show (∑' k, Complex.normSq (T 0 1 k))
          = ∑' k, Complex.normSq (χ 0) * Complex.normSq (ψ 1 k) from
            tsum_congr (fun k => by rw [hT, Complex.normSq_mul])]
      rw [tsum_mul_left]
    rw [h'] at h
    rcases mul_eq_zero.mp h with h2 | h2
    · exact absurd h2 hchi0.ne'
    · exact h2
  have hpsi1 : ∀ k, ψ 1 k = 0 := by
    intro k
    have hle : Complex.normSq (ψ 1 k) ≤ ∑' k, Complex.normSq (ψ 1 k) := by
      have := (hψ 1).sum_le_tsum {k} (fun n _ => Complex.normSq_nonneg (ψ 1 n))
      simpa using this
    rw [hN1] at hle
    exact Complex.normSq_eq_zero.mp (le_antisymm hle (Complex.normSq_nonneg _))
  -- the 00-11 cross entry would be 1/d, but it vanishes
  have hcross : (∑' k, T 0 0 k * star (T 1 1 k)) = 1 / (d : ℂ) := by
    have h := hAB 0 0 1 1
    simpa [rhoABI, bellProjGen] using h
  have hcross0 : (∑' k, T 0 0 k * star (T 1 1 k)) = 0 := by
    rw [show (∑' k, T 0 0 k * star (T 1 1 k))
        = ∑' k, (χ 0 * star (χ 1)) * (ψ 0 k * star (ψ 1 k)) from
          tsum_congr (fun k => by simp only [hT, star_mul]; ring)]
    rw [tsum_mul_left]
    rw [show (∑' k, ψ 0 k * star (ψ 1 k)) = 0 from ?_]
    · ring
    · rw [show (fun k => ψ 0 k * star (ψ 1 k)) = fun _ => (0 : ℂ) from by
        funext k
        rw [hpsi1 k, star_zero, mul_zero]]
      rw [tsum_zero]
  rw [hcross0] at hcross
  have hne : (1 / (d : ℂ)) ≠ 0 := by
    apply div_ne_zero one_ne_zero
    exact_mod_cast (NeZero.ne d : d ≠ 0)
  exact hne hcross.symm
/-- **Shell multiplicities are forced by the area law.** If every angular
mode carries the Euclidean action `4π` (two polarizations times `βκ = 2π`)
and the total action is the horizon entropy `4πN²`, then the cumulative mode
count is `N²` and shell `N` must carry exactly `2N+1` modes. The `l < N`
spectrum is therefore not an independent ansatz: it is the unique spectrum
consistent with `S = A/4` and one `2π` quantum per polarization. -/
theorem shell_multiplicity_forced (cnt : ℕ → ℕ)
    (h : ∀ N : ℕ, (∑ l ∈ Finset.range N, (cnt l : ℝ)) = N ^ 2) (N : ℕ) :
    cnt N = 2 * N + 1 := by
  have hN := h N
  have hN1 := h (N + 1)
  rw [Finset.sum_range_succ, hN] at hN1
  push_cast at hN1
  have hc : (cnt N : ℝ) = 2 * N + 1 := by nlinarith
  exact_mod_cast hc
/-- Conversely, `cnt l = 2l+1` gives the area law back. -/
theorem shell_multiplicity_area (N : ℕ) :
    (∑ l ∈ Finset.range N, ((2 * l + 1 : ℕ) : ℝ)) = (N : ℝ) ^ 2 := by
  rw [← Nat.cast_sum, sum_odd_eq_sq, Nat.cast_pow]
/-- The lowest positive Matsubara mode has action `2π`: any regular Euclidean
mode with `m ≥ 1` has action at least `βκ = 2π`. -/
theorem matsubara_lowest {κ : ℝ} (hκ : 0 < κ) {m : ℤ} (hm : 1 ≤ m) :
    2 * Real.pi ≤ (m : ℝ) * κ * euclideanPeriod κ := by
  rw [euclidean_mode_action hκ]
  have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  nlinarith [Real.pi_pos]
end Wavetime
