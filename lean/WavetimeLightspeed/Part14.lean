import WavetimeLightspeed.Part13

/-!
# Maximal weave coupling (`κ = 1`) and uncoupled causal chain delay

This module proves two structural contrasts between propagating *through* the
weave (nearest-neighbour patch-by-patch stepping) and coupling *along* the weave
(locking onto a shared weave mode):
1. **Single-tick deadbeat capture:** among all coupling strengths `κ`, maximal
   coupling `κ = 1` is the unique value that cancels any initial relative speed
   `w₀ ≠ 0` in a single tick (`maximalCoupling_deadbeat_iff`), transfers 100%
   of the relative kinetic energy on tick 1 (`maximalCoupling_full_energy_transfer`),
   and locks the phase permanently after tick 1 (`maximalCoupling_phase_locked`),
   whereas every `κ ≠ 1` retains nonzero lag at every finite tick
   (`nonMaximalCoupling_never_zero`).
2. **Uncoupled causal delay vs. coupled two-pole synchronization:** on the 1D
   nearest-neighbour weave `chainWeave`, `Reach chainWeave n p q` enforces
   `|p - q| ≤ n` (`chainWeave_reach_dist_le`), so no local rule can transmit a
   localized perturbation across separation `d` in fewer than `d` ticks
   (`uncoupled_no_early_signal`). By contrast, a two-pole shared-mode coupling
   step `twoPoleStep κ` conserves the pole sum (`twoPoleStep_sum_conserved`),
   contracts the inter-pole difference by `1 - κ` (`twoPoleStep_diff_eq`) with
   the exact capture energy exchange `κ(1 - κ/2)` (`twoPoleStep_energy_balance`),
   and synchronizes both poles in one tick iff `κ = 1` (`twoPoleStep_sync_iff`).
-/

namespace Wavetime
open Filter Topology
open scoped BigOperators

/-! ## 10. Maximal coupling (`κ = 1`) and uncoupled causal chain delay -/

/-! ### 10.1 Single-tick deadbeat lock-on at maximal coupling `κ = 1` -/

/-- At maximal coupling `κ = 1`, the relative speed vanishes on tick 1 and
stays zero for every `n ≥ 1`. -/
theorem maximalCoupling_deadbeat_speed (w₀ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    captureSpeed 1 w₀ n = 0 := by
  have hne : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
  simp [captureSpeed, zero_pow hne]

/-- For nonzero initial relative speed `w₀ ≠ 0`, exact single-tick capture
occurs if and only if `κ = 1`. -/
theorem maximalCoupling_deadbeat_iff {κ w₀ : ℝ} (hw : w₀ ≠ 0) :
    captureSpeed κ w₀ 1 = 0 ↔ κ = 1 := by
  simp only [captureSpeed, pow_one, mul_eq_zero]
  constructor
  · intro h
    rcases h with h1 | h2
    · linarith
    · exact absurd h2 hw
  · rintro rfl
    left
    ring

/-- Conversely, for any non-maximal coupling `κ ≠ 1` and `w₀ ≠ 0`, the relative
speed never vanishes at any finite tick `n`. -/
theorem nonMaximalCoupling_never_zero {κ w₀ : ℝ} (hκ : κ ≠ 1) (hw : w₀ ≠ 0) (n : ℕ) :
    captureSpeed κ w₀ n ≠ 0 := by
  simp only [captureSpeed]
  apply mul_ne_zero
  · apply pow_ne_zero
    intro h
    exact hκ (by linarith)
  · exact hw

/-- At maximal coupling `κ = 1`, the full relative kinetic energy `w₀² / 2`
transfers to the weave mode on tick 1 and remains conserved thereafter. -/
theorem maximalCoupling_full_energy_transfer (w₀ e₀ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    captureWeaveEnergy 1 w₀ e₀ n = e₀ + w₀ ^ 2 / 2 ∧ captureKinetic 1 w₀ n = 0 := by
  have hspd : captureSpeed 1 w₀ n = 0 := maximalCoupling_deadbeat_speed w₀ hn
  have hkin : captureKinetic 1 w₀ n = 0 := by
    simp [captureKinetic, hspd]
  have hcons := captureEnergy_conserved 1 w₀ e₀ n
  rw [hkin, zero_add] at hcons
  exact ⟨by linarith, hkin⟩

/-- At maximal coupling `κ = 1`, the phase locks permanently after tick 1:
`φ_n = φ₀ + ω w₀` for every `n ≥ 1`. -/
theorem maximalCoupling_phase_locked (ω w₀ φ₀ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    capturePhase 1 ω w₀ φ₀ n = φ₀ + ω * w₀ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero =>
      simp [capturePhase]
  | succ m ih =>
      have hm : 1 ≤ m + 1 := Nat.le_add_left 1 m
      have hspd : captureSpeed 1 w₀ (m + 1) = 0 := maximalCoupling_deadbeat_speed w₀ hm
      rw [show m + 1 + 1 = (m + 1) + 1 by rfl, capturePhase_succ, hspd, mul_zero, add_zero]
      exact ih hm

/-! ### 10.2 Uncoupled causal delay vs. coupled two-pole synchronization -/

/-- The 1D nearest-neighbour chain weave on `ℤ`: each patch `p` is adjacent
only to `p + 1` and `p - 1`. -/
def chainWeave : Weave ℤ where
  adj p q := q = p + 1 ∨ q = p - 1
  symm := by
    intro p q h
    rcases h with rfl | rfl
    · right; omega
    · left; omega

/-- In `chainWeave`, `n`-tick causal reachability cannot exceed graph distance
`n`: local uncoupled propagation speed is strictly bounded by 1 patch/tick. -/
theorem chainWeave_reach_dist_le {n : ℕ} {p q : ℤ} (h : Reach chainWeave n p q) :
    Int.natAbs (p - q) ≤ n := by
  induction h with
  | zero =>
      simp
  | succ hstep hreach ih =>
      rcases hstep with rfl | hadj
      · exact le_trans ih (Nat.le_succ _)
      · rcases hadj with rfl | rfl <;> omega

/-- **Uncoupled causal delay lower bound.** If two fields evolve under the same
first-order `LocalRule` on `chainWeave` and differ at tick 0 only at a single
source patch `q`, then at any receiver patch `p` with `n < |p - q|` the two
fields agree identically at tick `n`. -/
theorem uncoupled_no_early_signal (R : LocalRule chainWeave) (φ ψ : Field ℤ)
    (hφ : EvolvesFrom R φ) (hψ : EvolvesFrom R ψ)
    (p q : ℤ) (n : ℕ) (hdist : n < Int.natAbs (p - q))
    (hagree : ∀ r : ℤ, r ≠ q → φ r 0 = ψ r 0) :
    φ p n = ψ p n := by
  apply light_cone hφ hψ
  intro r hreach
  apply hagree r
  intro hr
  subst hr
  have hle := chainWeave_reach_dist_le hreach
  omega

/-- One tick of symmetric two-pole shared-mode coupling with coupling strength `κ`:
both poles relax symmetrically toward their shared mean `(uA + uB) / 2`. -/
noncomputable def twoPoleStep (κ uA uB : ℝ) : ℝ × ℝ :=
  (uA - (κ / 2) * (uA - uB), uB + (κ / 2) * (uA - uB))

/-- The two-pole shared-mode coupling step conserves the pole sum identically. -/
theorem twoPoleStep_sum_conserved (κ uA uB : ℝ) :
    (twoPoleStep κ uA uB).1 + (twoPoleStep κ uA uB).2 = uA + uB := by
  simp only [twoPoleStep]
  ring

/-- The inter-pole mismatch `uA - uB` obeys the exact linear capture contraction
law with factor `1 - κ`. -/
theorem twoPoleStep_diff_eq (κ uA uB : ℝ) :
    (twoPoleStep κ uA uB).1 - (twoPoleStep κ uA uB).2 = (1 - κ) * (uA - uB) := by
  simp only [twoPoleStep]
  ring

/-- The mismatch energy lost by the two poles equals the exact capture-model
weave exchange `κ(1 - κ/2)(uA - uB)²`. -/
theorem twoPoleStep_energy_balance (κ uA uB : ℝ) :
    (uA - uB) ^ 2 / 2 - ((twoPoleStep κ uA uB).1 - (twoPoleStep κ uA uB).2) ^ 2 / 2
      = κ * (1 - κ / 2) * (uA - uB) ^ 2 := by
  rw [twoPoleStep_diff_eq]
  ring

/-- At maximal coupling `κ = 1`, both scalars in the 0D shared-mode map
synchronize to their shared mean in a single tick. -/
theorem twoPoleStep_maximal_sync (uA uB : ℝ) :
    (twoPoleStep 1 uA uB).1 = (uA + uB) / 2 ∧ (twoPoleStep 1 uA uB).2 = (uA + uB) / 2 := by
  simp only [twoPoleStep]
  constructor <;> ring

/-- For distinct initial pole values `uA ≠ uB`, exact single-tick
synchronization occurs if and only if `κ = 1`. -/
theorem twoPoleStep_sync_iff {κ uA uB : ℝ} (hne : uA ≠ uB) :
    (twoPoleStep κ uA uB).1 = (twoPoleStep κ uA uB).2 ↔ κ = 1 := by
  have hsub : uA - uB ≠ 0 := sub_ne_zero.mpr hne
  rw [← sub_eq_zero, twoPoleStep_diff_eq, mul_eq_zero]
  constructor
  · intro h
    rcases h with h1 | h2
    · linarith
    · exact absurd h2 hsub
  · rintro rfl
    left
    ring

/-! ### 10.3 Axiom audit for Part 14 -/

#print axioms maximalCoupling_deadbeat_speed
#print axioms maximalCoupling_deadbeat_iff
#print axioms nonMaximalCoupling_never_zero
#print axioms maximalCoupling_full_energy_transfer
#print axioms maximalCoupling_phase_locked
#print axioms chainWeave_reach_dist_le
#print axioms uncoupled_no_early_signal
#print axioms twoPoleStep_sum_conserved
#print axioms twoPoleStep_diff_eq
#print axioms twoPoleStep_energy_balance
#print axioms twoPoleStep_maximal_sync
#print axioms twoPoleStep_sync_iff

end Wavetime
