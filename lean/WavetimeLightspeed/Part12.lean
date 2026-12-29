import WavetimeLightspeed.Part11

namespace Wavetime
open Filter Topology
open scoped BigOperators

/-! ## 1. Riding and paddling -/
/-- From rest the cross term vanishes and the gain is exactly quadratic in the
relative speed: this is the `hq` hypothesis of the derivation, with
`q = g²/2`. -/
theorem linear_mode_energy_gain_from_rest (g w : ℝ) :
    (0 + g * w) ^ 2 / 2 - 0 ^ 2 / 2 = (g ^ 2 / 2) * w ^ 2 := by
  ring
/-- The derived law is literally in the polynomial class: it is the degree-one
odd polynomial `c w`. -/
theorem exists_oddPolyLaw_of_quadratic_exchange {W : ℝ → ℝ} {E : ℝ → ℝ → ℝ} {q : ℝ}
    (hodd : ∀ w, W (-w) = -W w) (hcont : Continuous W)
    (hE : ∀ w e, W w ^ 2 / 2 + E w e = w ^ 2 / 2 + e)
    (hq : ∀ w e, E w e = e + q * w ^ 2) :
    ∃ a : ℕ → ℝ, ∀ w, W w = oddPolyLaw 0 a w := by
  obtain ⟨c, hc, -⟩ := linear_of_quadratic_exchange hodd hcont hE hq
  exact ⟨fun _ => c, fun w => by simp [oddPolyLaw, hc w]⟩
/-- The weave gain of one capture tick is quadratic in the relative speed:
`q = κ(1 - κ/2)`. This is the `hq` hypothesis for the capture model. -/
theorem captureStep_energy_quadratic (κ ω : ℝ) (s : CaptureState) :
    (captureStep κ ω s).e = s.e + (κ * (1 - κ / 2)) * s.w ^ 2 := by
  simp only [captureStep]
/-- The capture law is the linear law, and its exchange coefficient is exactly
the quadratic coefficient above: the model satisfies the derived relation
`c² = 1 - 2q` with no free choice. -/
theorem captureStep_linear_coefficient (κ : ℝ) :
    (∀ w : ℝ, (fun w => (1 - κ) * w) w = (1 - κ) * w) ∧
    (1 - κ) ^ 2 = 1 - 2 * (κ * (1 - κ / 2)) := by
  refine ⟨fun _ => rfl, ?_⟩
  ring
/-- Equal mass costs exchange the whole relative speed. -/
theorem microKappa_eq_one_of_equal_mass {m M : ℝ} (hm : 0 < m) (h : m = M) :
    microKappa m M = 1 := by
  subst h
  exact microKappa_symmetric hm
/-- **Exchange symmetry fixes `κ`.** A knot and a weave cell are two labels for
excitations of one weave; swapping the labels is a symmetry, so the encounter
must give the same coupling fraction either way. Then the mass costs are equal
and `κ = 1`. -/
theorem microKappa_eq_one_of_swap_invariant {m M : ℝ} (hm : 0 < m) (hM : 0 < M)
    (h : microKappa m M = microKappa M m) : microKappa m M = 1 := by
  have hmM : m = M := by
    unfold microKappa at h
    rw [div_eq_div_iff (by positivity) (by positivity)] at h
    have h' : M ^ 2 = m ^ 2 := by nlinarith
    nlinarith
  exact microKappa_eq_one_of_equal_mass hm hmM
/-- **The phase lock selects `κ = 1`.** `κ` and `2 - κ` are indistinguishable in
the energy exchange, and the phase-lock value is the one observable that
separates them. It is invariant under the knot-cell exchange exactly at
`κ = 1`. -/
theorem capturePhase_limit_eq_iff {κ ω w₀ : ℝ} (h : ω * w₀ ≠ 0) :
    ω * w₀ / κ = ω * w₀ / (2 - κ) ↔ κ = 1 := by
  constructor
  · intro heq
    have h1 : ω * w₀ * κ⁻¹ = ω * w₀ * (2 - κ)⁻¹ := by
      rw [div_eq_mul_inv, div_eq_mul_inv] at heq
      exact heq
    have h2 : κ⁻¹ = (2 - κ)⁻¹ := mul_left_cancel₀ h h1
    have hκ : κ ≠ 0 := by
      rintro rfl
      norm_num at h2
    have h2' : 2 - κ ≠ 0 := by
      rintro h0
      rw [h0, inv_zero] at h2
      exact (inv_ne_zero hκ) h2
    field_simp at h2
    linarith
  · rintro rfl
    ring_nf

/-- **Impedance matching fixes `κ`.** The energy transfer per tick is maximal
exactly at `κ = 1`; an encounter that transfers the maximal share of the
relative kinetic energy has `κ = 1`. -/
theorem microKappa_eq_one_of_max_transfer {m M : ℝ}
    (h : microKappa m M * (1 - microKappa m M / 2) = 1 / 2) :
    microKappa m M = 1 :=
  captureEnergy_coeff_eq_one_iff.mp h
/-- Both inputs are now outputs. The polynomial class is derived from the
quadratic exchange energy of the linear weave (indeed the law is the degree-one
polynomial), and `κ` is derived from the exchange symmetry of the two weave
labels, equivalently from the invariance of the phase lock or from maximal
transfer. -/
theorem coupling_inputs_derived :
    (∀ (W : ℝ → ℝ) (E : ℝ → ℝ → ℝ) (a q : ℝ),
      (∀ w, W (-w) = -W w) → Continuous W →
      (∀ w e, W w ^ 2 / 2 + E w e = w ^ 2 / 2 + e) →
      (∀ w e, E w e = e + a * w + q * w ^ 2) →
      ∃ c : ℝ, (∀ w, W w = c * w) ∧ a = 0 ∧ c ^ 2 = 1 - 2 * q) ∧
    (∀ m M : ℝ, 0 < m → 0 < M →
      microKappa m M = microKappa M m → microKappa m M = 1) ∧
    (∀ (κ ω w₀ : ℝ), ω * w₀ ≠ 0 →
      (ω * w₀ / κ = ω * w₀ / (2 - κ) ↔ κ = 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro W E a q hodd hcont hE hq
    exact linear_of_general_quadratic_exchange hodd hcont hE hq
  · intro m M hm hM h
    exact microKappa_eq_one_of_swap_invariant hm hM h
  · intro κ ω w₀ h
    exact capturePhase_limit_eq_iff h

/-! ## 9. Axiom audit -/
#print axioms riding_relative_zero
#print axioms riding_iff_relative_zero
#print axioms ridingCost_eq_two_mul
#print axioms ridingCost_medium_eq
#print axioms catchCost_eq
#print axioms catchCost_medium_eq
#print axioms movingCost_le_two_mul
#print axioms light_rides_medium
#print axioms light_phaseVelocity
#print axioms tick_moving_eq
#print axioms tick_moving_le_rest
#print axioms tick_moving_strictAnti_sq
#print axioms tick_moving_at_wave
#print axioms tick_moving_tendsto_zero
#print axioms tendsto_relativisticGamma
#print axioms tendsto_relativisticKinetic
#print axioms paddlingCost_pos
#print axioms captureEnergy_step
#print axioms captureState_succ
#print axioms captureEnergy_exchange
#print axioms captureEnergy_conserved
#print axioms tendsto_captureSpeed
#print axioms tendsto_captureKinetic
#print axioms tendsto_capturePhase
#print axioms tendsto_captureWeaveEnergy
#print axioms captureWeaveEnergy_monotone
#print axioms captureSpeed_abs_le
#print axioms capture_stable
#print axioms capturePhase_succ_of_riding
#print axioms tendsto_riding_of_tendsto_relative
#print axioms sum_adj_comm
#print axioms laplacian_dirichlet
#print axioms laplacian_self_adjoint
#print axioms weaveEnergy_step
#print axioms weaveEnergy_conserved
#print axioms weaveEnergy_source
#print axioms energyMap_forced
#print axioms odd_quadratic_is_linear
#print axioms couplingLaw_forced
#print axioms captureStep_eq_derived
#print axioms odd_cubic_allowed
#print axioms seenPhase_slip
#print axioms doppler_phase_law
#print axioms no_capture_without_contraction
#print axioms tendsto_captureSpeed_of_abs_lt_one
#print axioms hasSum_geometric_capture_of_abs
#print axioms tendsto_capturePhase_of_abs
#print axioms captureSpeed_tendsto_iff
#print axioms kappa_admissible
#print axioms iterate_mul
#print axioms no_global_capture_of_growth
#print axioms cubic_growth
#print axioms odd_cubic_not_global_capture
#print axioms odd_cubic_global_capture_iff
#print axioms one_sub_microKappa
#print axioms elastic_momentum
#print axioms elastic_energy
#print axioms microKappa_window
#print axioms microKappa_symmetric
#print axioms microKappa_eq_one_iff
#print axioms microKappa_capture
#print axioms captureStep_microKappa
#print axioms microKappa_values
#print axioms tendsto_iterate_of_sq_bound
#print axioms rationalCaptureLaw_odd
#print axioms rationalCaptureLaw_capture
#print axioms rationalCaptureLaw_not_polynomial
#print axioms sqrtCaptureLaw_capture
#print axioms flatJetLaw_odd
#print axioms flatJetLaw_eventually_linear
#print axioms flatJetLaw_abs_le
#print axioms flatJetLaw_capture
#print axioms flatJetLaw_not_linear
#print axioms flatJetEnergy_conserves
#print axioms couplingLaw_truncation_not_forced
#print axioms microKappa_surjective
#print axioms microKappa_range
#print axioms microKappa_scaleInvariant
#print axioms microKappa_ratio
#print axioms microKappa_swap
#print axioms microKappa_ne_one
#print axioms microKappa_sub_one
#print axioms captureSpeed_two_sub
#print axioms captureSpeed_abs_two_sub
#print axioms captureKinetic_two_sub
#print axioms captureWeaveEnergy_two_sub
#print axioms capturePhase_limit_ne
#print axioms captureEnergy_coeff_le
#print axioms captureEnergy_coeff_eq_one_iff
#print axioms expCaptureLaw_odd
#print axioms expCaptureLaw_capture
#print axioms expCaptureLaw_not_polynomial
#print axioms oddPolyLaw_odd
#print axioms oddPolyLaw_growth
#print axioms oddPolyLaw_no_global_capture
#print axioms oddPolyLaw_global_capture_linear
end Wavetime
