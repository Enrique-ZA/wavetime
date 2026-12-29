import WavetimeBH.Part11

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
/-- The density diverges as the horizon is approached: `δr → 0⁺` gives
arbitrarily large stress energy. -/
theorem firewallDensity_tendsto {hbar c : ℝ} (hh : 0 < hbar) (hc : 0 < c) :
    Tendsto (firewallDensity hbar c) (𝓝[>] 0) atTop := by
  have hbase : Tendsto (fun δr : ℝ => δr ^ 4) (𝓝 0) (𝓝 0) := by
    have h : Tendsto (fun δr : ℝ => δr) (𝓝 0) (𝓝 0) := tendsto_id
    simpa using h.pow 4
  have hbase' : Tendsto (fun δr : ℝ => δr ^ 4) (𝓝[>] 0) (𝓝 0) :=
    hbase.mono_left nhdsWithin_le_nhds
  have hpow : Tendsto (fun δr : ℝ => δr ^ 4) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (fun δr : ℝ => δr ^ 4) hbase'
      (by
        filter_upwards [self_mem_nhdsWithin] with x hx
        have hx' : (0 : ℝ) < x := hx
        exact pow_pos hx' 4)
  have hinv : Tendsto (fun δr : ℝ => (δr ^ 4)⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.comp hpow
  have hmul : Tendsto (fun δr : ℝ => hbar * c * (δr ^ 4)⁻¹) (𝓝[>] 0) atTop :=
    Tendsto.const_mul_atTop (by positivity) hinv
  refine hmul.congr' ?_
  filter_upwards with δr
  unfold firewallDensity
  rw [div_eq_mul_inv]
/-- Candelas' coordinate divergence `(1-r_S/r)⁻²` becomes `δr⁻⁴` in proper
distance: with `δr² = k(1-r_S/r)`, the coordinate factor is `k²/δr⁴`. -/
theorem coordinate_divergence_eq_fourth {r rS k δr : ℝ} (hk : k ≠ 0) (hδr : 0 < δr)
    (hδ : δr ^ 2 = k * (1 - rS / r)) :
    (1 - rS / r)⁻¹ ^ 2 = k ^ 2 / δr ^ 4 := by
  have h1 : 1 - rS / r = δr ^ 2 / k := by
    rw [eq_div_iff hk]
    linarith
  rw [h1, inv_div]
  field_simp
/-- The firewall density at the Wavetime horizon is bounded: with blueshift
`B = c/u ≤ c/u₀`, the proper distance is `δr = 1/B` and the density is at
most `ℏc(c/u₀)⁴`. -/
theorem horizon_firewallDensity_le {hbar c u u0 : ℝ} (hh : 0 ≤ hbar) (hc : 0 < c)
    (hu : 0 < u) (hu0 : 0 < u0) (h : u0 ≤ u) :
    firewallDensity hbar c (1 / (c / u)) ≤ hbar * c * (c / u0) ^ 4 := by
  have hB : 0 < c / u := by positivity
  have hle : c / u ≤ c / u0 := div_le_div_of_nonneg_left hc.le hu0 h
  have hpos : 0 < c / u0 := by positivity
  have h1 : firewallDensity hbar c (1 / (c / u)) = hbar * c * (c / u) ^ 4 := by
    unfold firewallDensity
    rw [one_div, inv_pow]
    field_simp
  rw [h1]
  have h2 : (c / u) ^ 4 ≤ (c / u0) ^ 4 := pow_le_pow_left₀ hB.le hle 4
  have hnn : 0 ≤ hbar * c := mul_nonneg hh hc.le
  exact mul_le_mul_of_nonneg_left h2 hnn

/-! ## Monogamy without Hilbert space: the PR-box model

A finite no-signaling box model of the AMPS argument. The late Hawking
quantum `B` cannot be perfectly correlated both with the early radiation `A`
(unitarity) and with its interior partner `C` (a smooth horizon). -/
/-- The Popescu-Rohrlich box on two bits: `a xor b = x and y`, with uniform
marginals. -/
noncomputable def prBox (a b x y : Bool) : ℝ :=
  if Bool.xor a b = Bool.and x y then 1 / 2 else 0
theorem prBox_eq_zero {a b x y : Bool} (h : Bool.xor a b ≠ Bool.and x y) :
    prBox a b x y = 0 := by
  simp [prBox, h]
theorem prBox_normalized (x y : Bool) : (∑ a, ∑ b, prBox a b x y) = 1 := by
  cases x <;> cases y <;>
    simp only [Fintype.sum_bool, prBox] <;>
    norm_num
theorem xor_xor_xor (a b c : Bool) :
    Bool.xor (Bool.xor a b) (Bool.xor b c) = Bool.xor a c := by
  cases a <;> cases b <;> cases c <;> rfl
/-- No tripartite no-signaling box has both the `AB` and the `BC` marginal
equal to the PR box: PR boxes are monogamous. This is the AMPS monogamy
statement in a finite model with no Hilbert space.

`AB` is the late quantum `B` paired with the early radiation `A`;
`BC` is `B` paired with its interior partner `C`. `hAC` is the no-signaling
condition that the `AC` marginal does not depend on `B`'s input. -/
theorem no_pr_monogamy
    (P : Bool → Bool → Bool → Bool → Bool → Bool → ℝ)
    (hP : ∀ a b c x y z, 0 ≤ P a b c x y z)
    (hAB : ∀ a b x y z, (∑ c, P a b c x y z) = prBox a b x y)
    (hBC : ∀ (_a : Bool) b c x y z, (∑ a', P a' b c x y z) = prBox b c y z)
    (hAC : ∀ a c x y z, (∑ b, P a b c x y z) = (∑ b, P a b c x false z)) :
    False := by
  have hzeroAB : ∀ a b c x y z, Bool.xor a b ≠ Bool.and x y → P a b c x y z = 0 := by
    intro a b c x y z h
    have hs := hAB a b x y z
    rw [prBox_eq_zero h] at hs
    have h1 : 0 ≤ P a b false x y z := hP _ _ _ _ _ _
    have h2 : 0 ≤ P a b true x y z := hP _ _ _ _ _ _
    rw [Fintype.sum_bool] at hs
    cases c <;> linarith
  have hzeroBC : ∀ a b c x y z, Bool.xor b c ≠ Bool.and y z → P a b c x y z = 0 := by
    intro a b c x y z h
    have hs := hBC a b c x y z
    rw [prBox_eq_zero h] at hs
    have h1 : 0 ≤ P false b c x y z := hP _ _ _ _ _ _
    have h2 : 0 ≤ P true b c x y z := hP _ _ _ _ _ _
    rw [Fintype.sum_bool] at hs
    cases a <;> linarith
  have hQ : ∀ a c, (∑ b, P a b c true true false) = 0 := by
    intro a c
    have hmain : ∀ y : Bool, Bool.xor a c ≠ y → (∑ b, P a b c true y false) = 0 := by
      intro y h
      have hb : ∀ b : Bool, P a b c true y false = 0 := by
        intro b
        by_cases h1 : Bool.xor a b = Bool.and true y
        · have h2 : Bool.xor b c ≠ Bool.and y false := by
            intro h2
            have hx := xor_xor_xor a b c
            rw [h1, h2] at hx
            rw [← hx] at h
            cases y <;> simp at h
          exact hzeroBC a b c true y false h2
        · exact hzeroAB a b c true y false h1
      rw [Fintype.sum_bool, hb true, hb false, add_zero]
    rcases h : Bool.xor a c with _ | _
    · exact hmain true (by rw [h]; exact Bool.noConfusion)
    · rw [hAC a c true true false]
      exact hmain false (by rw [h]; exact Bool.noConfusion)
  have hsum : (∑ a, ∑ c, (∑ b, P a b c true true false)) = 1 := by
    calc
      (∑ a, ∑ c, ∑ b, P a b c true true false)
          = ∑ a, ∑ b, ∑ c, P a b c true true false := by
              apply Finset.sum_congr rfl
              intro a _
              exact Finset.sum_comm
      _ = ∑ a, ∑ b, prBox a b true true := by simp only [hAB]
      _ = 1 := prBox_normalized true true
  have hzero : (∑ a, ∑ c, (∑ b, P a b c true true false)) = 0 := by
    apply Finset.sum_eq_zero
    intro a _
    apply Finset.sum_eq_zero
    intro c _
    exact hQ a c
  rw [hzero] at hsum
  norm_num at hsum
/-- Firewall dichotomy. If the late mode is perfectly correlated with the
early radiation (`AB` PR), then the horizon cannot be smooth (`BC` PR).
Equivalently: unitarity and a smooth horizon cannot both hold.

The Page curve enters through `pageEntropy_eq_fall`: after the Page time the
radiation entropy is the falling horizon branch, so the radiation is the
large subsystem and the interior partner is no longer a fresh purification
of the late mode. -/
theorem firewall_dichotomy
    (P : Bool → Bool → Bool → Bool → Bool → Bool → ℝ)
    (hP : ∀ a b c x y z, 0 ≤ P a b c x y z)
    (hAB : ∀ a b x y z, (∑ c, P a b c x y z) = prBox a b x y)
    (hAC : ∀ a c x y z, (∑ b, P a b c x y z) = (∑ b, P a b c x false z)) :
    ¬ (∀ (_a : Bool) b c x y z, (∑ a', P a' b c x y z) = prBox b c y z) := by
  intro hBC
  exact no_pr_monogamy P hP hAB hBC hAC

/-! ## Horizon area and microstate count -/
/-- Horizon area of a defect of winding `N`, in Planck units:
`A = 16πN² l_P²`. -/
theorem horizonArea_winding {G hbar c : ℝ} (hG : 0 < G) (hhbar : 0 < hbar) (hc : 0 < c)
    (N : ℝ) :
    horizonArea G (N * planckMass hbar c G) c
      = 16 * Real.pi * N ^ 2 * (planckLength hbar c G) ^ 2 := by
  rw [horizonArea_eq]
  unfold planckMass planckLength
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  field_simp
/-- The horizon has `16πN²` Planck-area cells. -/
theorem horizon_cells_winding {G hbar c : ℝ} (hG : 0 < G) (hhbar : 0 < hbar) (hc : 0 < c)
    (N : ℝ) :
    horizonArea G (N * planckMass hbar c G) c / (planckLength hbar c G) ^ 2
      = 16 * Real.pi * N ^ 2 := by
  rw [horizonArea_winding hG hhbar hc N]
  have hl : planckLength hbar c G ≠ 0 := by
    unfold planckLength
    exact (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp
/-- Entropy is a quarter of the Planck-cell count. -/
theorem bekensteinHawkingEntropy_quarter_cells {G hbar c : ℝ} (N : ℝ) :
    bekensteinHawkingEntropy G hbar c (N * planckMass hbar c G)
      = horizonArea G (N * planckMass hbar c G) c / (planckLength hbar c G) ^ 2 / 4 := by
  unfold bekensteinHawkingEntropy
  ring
/-- Boltzmann microstate count of a horizon of winding `N`: `Ω = e^{4πN²}`. -/
noncomputable def horizonMicrostates (N : ℝ) : ℝ := Real.exp (4 * Real.pi * N ^ 2)
theorem horizonMicrostates_pos (N : ℝ) : 0 < horizonMicrostates N := Real.exp_pos _
theorem horizonMicrostates_log (N : ℝ) :
    Real.log (horizonMicrostates N) = 4 * Real.pi * N ^ 2 :=
  Real.log_exp _
theorem horizonMicrostates_even (N : ℝ) : horizonMicrostates (-N) = horizonMicrostates N := by
  unfold horizonMicrostates
  rw [show (-N) ^ 2 = N ^ 2 by ring]
/-- The area law fixes the degeneracy uniquely: a positive microstate count
whose logarithm is the entropy is `e^{4πN²}`. -/
theorem horizonMicrostates_unique {N Ω : ℝ} (hΩ : 0 < Ω)
    (h : Real.log Ω = 4 * Real.pi * N ^ 2) : Ω = horizonMicrostates N := by
  rw [horizonMicrostates, ← h, Real.exp_log hΩ]
/-- The Bekenstein-Hawking entropy is the logarithm of the microstate count. -/
theorem bekensteinHawkingEntropy_eq_log_microstates {G hbar c : ℝ} (hG : 0 < G)
    (hhbar : 0 < hbar) (hc : 0 < c) (N : ℝ) :
    bekensteinHawkingEntropy G hbar c (N * planckMass hbar c G)
      = Real.log (horizonMicrostates N) := by
  rw [bekensteinHawkingEntropy_winding hG hhbar hc N, horizonMicrostates_log]

/-! ## Thermodynamic charge from a quartic free energy -/
/-- Quartic free energy in the fixed-`J` ensemble. -/
noncomputable def freeEnergyQuartic (a b J : ℝ) : ℝ := a * J ^ 2 / 2 + b * J ^ 4 / 4
theorem freeEnergyQuartic_deriv (a b J : ℝ) :
    deriv (freeEnergyQuartic a b) J = a * J + b * J ^ 3 := by
  unfold freeEnergyQuartic
  have h : (fun J : ℝ => a * J ^ 2 / 2 + b * J ^ 4 / 4)
      = (fun J => (a / 2) * J ^ 2) + (fun J => (b / 4) * J ^ 4) := by
    funext J
    simp
    ring
  rw [h]
  rw [deriv_add (by fun_prop) (by fun_prop)]
  rw [deriv_const_mul _ (by fun_prop), deriv_const_mul _ (by fun_prop)]
  rw [deriv_pow_field, deriv_pow_field]
  simp
  ring
end Wavetime
