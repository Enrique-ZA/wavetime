import WavetimeBH.Part25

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
/-- **AMPS firewall without the factorization hypothesis.** If the `BR`
marginal is rank one (`ρ_BR = |v⟩⟨v|`) and the horizon is smooth (`AB` Bell),
we get a contradiction for `d ≥ 2`. The rank-one marginal is converted to the
factorization `T = χ ⊗ ψ` by `rank_one_factor_fin`; Bell on `AB` kills
`T 0 1`, so `ψ 1 = 0` and hence `T 1 1 = 0`, contradicting the Bell diagonal
`∑ₖ |T 1 1 k|² = 1/d`. -/
theorem amps_firewall_rank {d e : ℕ} [NeZero d] [NeZero e] (hd : 2 ≤ d)
    (T : TriAmpD d e) (v : Fin d → Fin e → ℂ)
    (hBR : ∀ j k j' k', (∑ i, T i j k * star (T i j' k')) = v j k * star (v j' k'))
    (j0 : Fin d) (k0 : Fin e) (hv : v j0 k0 ≠ 0)
    (hAB : ∀ i j i' j', rhoABD T i j i' j' = bellProjD d i j i' j') : False := by
  obtain ⟨χ, ψ, hfact⟩ := rank_one_factor_fin T v hBR j0 k0 hv
  have h01 : (0 : Fin d) ≠ 1 := by
    intro h
    have hv' := congrArg Fin.val h
    simp at hv'
    omega
  have hzero := amps_bell_offdiag_mode T hAB
  have hdiag := amps_bell_diag_mode T hAB
  have hd : (0 : ℝ) < d := by exact_mod_cast NeZero.pos d
  -- χ 0 is nonzero, since the 00 diagonal is 1/d
  have hchi0 : χ 0 ≠ 0 := by
    intro h
    have hsum : (∑ k, Complex.normSq (T 0 0 k)) = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      rw [hfact 0 0 k, h, zero_mul, Complex.normSq_zero]
    rw [hdiag 0 0, if_pos rfl] at hsum
    have : (0 : ℝ) < 1 / d := by positivity
    linarith
  -- hence ψ 1 vanishes, because T 0 1 vanishes
  have hpsi : ∀ k, ψ 1 k = 0 := by
    intro k
    have h := hzero 0 1 h01 k
    rw [hfact 0 1 k] at h
    exact (mul_eq_zero.mp h).resolve_left hchi0
  -- so T 1 1 vanishes
  have hT11 : ∀ k, T 1 1 k = 0 := by
    intro k
    rw [hfact 1 1 k, hpsi k, mul_zero]
  -- but the 11 diagonal of a Bell pair is 1/d
  have hpos : 0 < ∑ k, Complex.normSq (T 1 1 k) := by
    rw [hdiag 1 1, if_pos rfl]
    positivity
  have hz : (∑ k, Complex.normSq (T 1 1 k)) = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    rw [hT11 k, Complex.normSq_zero]
  linarith
/-- Adopted UV completion of the horizon tick field:

* the shell spectrum is the sphere spectrum, shell `l` carries `2l+1` angular
  pairs;
* the background shell `l = N` carries the winding of a horizon of charge `N`,
  so the fluctuation space is `l < N` (`horizon_fluctuation_count`);
* each TT polarization mode carries one `2π` Matsubara quantum
  (`horizon_mode_action`), i.e. occupation one.

The first and third items are the principles the current horizon dynamics
does not select (`matsubara_action_shell_independent`,
`hh_occupation_lt_one_all`); they are adopted explicitly and documented in the
assumption ledger. -/
structure HorizonUVCompletion where
  /-- angular multiplicity of shell `l`. -/
  shell : ℕ → ℕ
  shell_eq : ∀ l, shell l = 2 * l + 1
  /-- number of `2π` quanta per polarization mode. -/
  quantum : ℝ
  quantum_eq : quantum = 1
/-- The adopted completion reproduces the area law: `N²` angular pairs, two
polarizations, one `2π` quantum each, total `4πN²`. -/
theorem HorizonUVCompletion.total_action (h : HorizonUVCompletion) (N : ℕ) :
    (∑ l ∈ Finset.range N, (h.shell l : ℝ)) * (2 * h.quantum * (2 * Real.pi))
      = 4 * Real.pi * N ^ 2 := by
  have hs : ∀ l, h.shell l = 2 * l + 1 := h.shell_eq
  simp only [hs]
  rw [← Nat.cast_sum, sum_odd_eq_sq, h.quantum_eq]
  push_cast
  ring
/-- Under the adopted completion the microstate count is the exponential of
the total action. -/
theorem HorizonUVCompletion.microstates_eq (h : HorizonUVCompletion) (N : ℕ) :
    horizonMicrostates N
      = Real.exp ((∑ l ∈ Finset.range N, (h.shell l : ℝ))
          * (2 * h.quantum * (2 * Real.pi))) := by
  rw [h.total_action N]
  simp [horizonMicrostates]
/-- **Continuum AMPS firewall without factorization.** For the `ℓ²(ℕ)`
field-mode continuum: if the `BR` marginal is rank one (`ρ_BR = |v⟩⟨v|`) and
the horizon is smooth (`AB` Bell), contradiction for `d ≥ 2`. The rank-one
marginal factorizes the amplitude (`rank_one_factor_fin`), Bell kills `T 0 1`,
so `ψ 1 = 0` and `T 1 1 = 0`, contradicting the Bell diagonal
`∑'ₖ |T 1 1 k|² = 1/d`. -/
theorem amps_firewall_rank_continuum {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {T : FieldAmp d} (v : Fin d → ℕ → ℂ)
    (hT : ∀ i j, Summable (fun k => Complex.normSq (T i j k)))
    (hBR : ∀ j k j' k', (∑ i, T i j k * star (T i j' k')) = v j k * star (v j' k'))
    (j0 : Fin d) (k0 : ℕ) (hv : v j0 k0 ≠ 0)
    (hAB : ∀ i j i' j', rhoABI T i j i' j' = bellProjGen d i j i' j') : False := by
  obtain ⟨χ, ψ, hfact⟩ := rank_one_factor_fin T v hBR j0 k0 hv
  have h01 : (0 : Fin d) ≠ 1 := by
    intro h
    have hv' := congrArg Fin.val h
    simp at hv'
    omega
  have hzero := amps_bell_offdiagI hT hAB
  have hdiag := amps_bell_diagI hT hAB
  have hd' : (0 : ℝ) < d := by exact_mod_cast NeZero.pos d
  -- χ 0 is nonzero, since the 00 diagonal is 1/d
  have hchi0 : χ 0 ≠ 0 := by
    intro h
    have hsum : (∑' k, Complex.normSq (T 0 0 k)) = 0 := by
      rw [show (fun k => Complex.normSq (T 0 0 k))
          = fun _ => (0 : ℝ) from funext (fun k => by
            rw [hfact 0 0 k, h, zero_mul, Complex.normSq_zero])]
      exact tsum_zero
    rw [hdiag 0 0, if_pos rfl] at hsum
    have : (0 : ℝ) < 1 / d := by positivity
    linarith
  -- hence ψ 1 vanishes, because T 0 1 vanishes
  have hpsi : ∀ k, ψ 1 k = 0 := by
    intro k
    have h := hzero 0 1 h01 k
    rw [hfact 0 1 k] at h
    exact (mul_eq_zero.mp h).resolve_left hchi0
  -- so T 1 1 vanishes
  have hT11 : ∀ k, T 1 1 k = 0 := by
    intro k
    rw [hfact 1 1 k, hpsi k, mul_zero]
  -- but the 11 diagonal of a Bell pair is 1/d
  have hpos : 0 < ∑' k, Complex.normSq (T 1 1 k) := by
    rw [hdiag 1 1, if_pos rfl]
    positivity
  have hz : (∑' k, Complex.normSq (T 1 1 k)) = 0 := by
    rw [show (fun k => Complex.normSq (T 1 1 k))
        = fun _ => (0 : ℝ) from funext (fun k => by rw [hT11 k, Complex.normSq_zero])]
    exact tsum_zero
  linarith
/-- Bose occupation of a mode with exponent `x = β(ω-μ)`. -/
noncomputable def boseOccupation (x : ℝ) : ℝ := 1 / (Real.exp x - 1)
/-- The new Wavetime horizon principle: a chemical potential
`μ = ω - T ln 2`. -/
noncomputable def horizonChemicalPotential (ω T : ℝ) : ℝ := ω - T * Real.log 2
/-- At `x = ln 2` the Bose occupation is exactly one. -/
theorem boseOccupation_log_two : boseOccupation (Real.log 2) = 1 := by
  unfold boseOccupation
  rw [Real.exp_log (by norm_num)]
  norm_num
/-- **The principle does what it claims**: with `μ = ω - T ln 2` the horizon
mode has occupation exactly one. -/
theorem occupation_eq_one_of_chemical {ω T : ℝ} (hT : T ≠ 0) :
    boseOccupation ((ω - horizonChemicalPotential ω T) / T) = 1 := by
  unfold horizonChemicalPotential
  rw [show (ω - (ω - T * Real.log 2)) / T = Real.log 2 by
    field_simp
    ring]
  exact boseOccupation_log_two
/-- The thermal entropy at occupation one is `2 ln 2`. -/
theorem thermalEntropy_one : thermalEntropy 1 = 2 * Real.log 2 := by
  unfold thermalEntropy
  norm_num
/-- `2 ln 2` is not `4π`, so the chemical-potential principle fixes the
occupation but does **not** supply the per-mode `4π` degeneracy: that stays
with the Euclidean action. -/
theorem two_log_two_ne_four_pi : 2 * Real.log 2 ≠ 4 * Real.pi := by
  intro h
  have h1 : Real.log 2 < 1 := by
    have hlt := Real.log_lt_sub_one_of_pos (by norm_num : (0:ℝ) < 2) (by norm_num : (2:ℝ) ≠ 1)
    linarith
  have h2 : 3 < Real.pi := Real.pi_gt_three
  linarith
/-- With the occupation derived from the chemical potential, the total
Euclidean action over the horizon spectrum is `4πN²`: the `q = 1` input of
`HorizonUVCompletion` is replaced by the new principle. -/
theorem chemical_total_action {ω T : ℝ} (hT : T ≠ 0) (N : ℕ) :
    (∑ l ∈ Finset.range N, (2 * l + 1 : ℝ))
        * (2 * boseOccupation ((ω - horizonChemicalPotential ω T) / T) * (2 * Real.pi))
      = 4 * Real.pi * N ^ 2 := by
  rw [occupation_eq_one_of_chemical hT]
  have h := HorizonUVCompletion.total_action
    ⟨fun l => 2 * l + 1, fun l => rfl, 1, rfl⟩ N
  simpa using h
/-- The Bose occupation inverts: `x = ln(1+1/n)` gives occupation `n`. -/
theorem boseOccupation_log_one_add_inv {n : ℝ} (hn : 0 < n) :
    boseOccupation (Real.log (1 + 1 / n)) = n := by
  unfold boseOccupation
  rw [Real.exp_log (by positivity)]
  field_simp
  ring
/-- The modified chemical potential achieving a prescribed occupation `n`:
`μ = ω - T ln(1+1/n)`. For `n = 1` this is `ω - T ln 2`. -/
noncomputable def horizonChemicalPotentialOf (ω T n : ℝ) : ℝ :=
  ω - T * Real.log (1 + 1 / n)
end Wavetime
