import WavetimeBHNovel.Part08

namespace Wavetime
open Real intervalIntegral MeasureTheory Filter Topology

/-! ## 1. Healing profile and the logarithmic gradient energy -/
open Real Filter Topology

/-! ## 10. The log coefficient is `1`, so `λ = m_P` is derived

`core_energy_log_coeff` (proved in `TestDerive3.lean`) says that at the core cutoff
`a = ξ` the gradient integral is `ln(R/ξ) + ((1-u_c²)/2) ln((1+ξ²/R²)/2)`.
The coefficient of `ln(R/ξ)` is exactly `1`, independent of the floor. With the only
available mass scale `m_P`, the transferred defect energy is therefore
`E(N) = N m_P + m_P N² ln(R/ξ)`: `λ = m_P` is not free. -/
open Real Filter Topology

/-! ## 16. Strict Kelvin maximum, Nyquist patch count, charge ODE -/
open Real Matrix

/-! ## 17. Shear response: the scalar no-go and the minimal geometric principle -/
open Real

/-! ## 18. Parity no-go: tick balance is even, the shear response is odd

The moving cost is `m(1+v²/c²)`, even in `v`, so the horizon tick balance
`c·tick(movingCost m v c) = u` is identical for `+σ` and `-σ`. Any prediction
built from the tick is therefore an even function of the shear. The shear
viscosity is the coefficient of the odd response `ησ`. No even function can
equal it when `η ≠ 0`: the current pillars cannot fix `η`.
-/
open Real

/-! ## 19. TT scattering: unitarity + one-way horizon ⇒ χ = 1

A two-port TT junction with coupling `χ` has reflection `r = (1-χ)/(1+χ)` and
transmission `t = 2√χ/(1+χ)`, so `r² + t² = 1` (flux conservation). The
horizon is one-way (directed tick), so the transmitted part is absorbed with
no reflection: `t² = 1`. That forces `χ = 1`, hence `D_shear = r_S` and
`η/s = 1/(4π)`.
-/
open Real intervalIntegral MeasureTheory Filter Topology

/-! ## 20. The tick profile from the mass cost: ξ and u_c are not free

The mass cost at radius `r` is `GM/(rc²)`. Hence the tick is
`tick(GM/(rc²)) = r/(r + GM/c²)`, a derived profile with no model shape.
At the UV cutoff `r = l_P` and `M = N m_P`, `GM/c² = N l_P`, so the floor is
`u_c = 1/(1+N)`. The core size is the UV length `l_P`.
-/
/-- Consequently the reflection amplitude vanishes and the absorption is
perfect in the matched limit: `r → 0` and `T → 1`. -/
theorem horizon_junction_matched {Z : ℝ → ℝ} {rH : ℝ}
    (hZ : ContinuousAt Z rH) (hne : Z rH ≠ 0) :
    Tendsto (fun ε : ℝ => ttReflect (Z (rH + ε) / Z (rH - ε))) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun ε : ℝ =>
        4 * (Z (rH + ε) / Z (rH - ε)) / (1 + Z (rH + ε) / Z (rH - ε)) ^ 2)
      (𝓝[>] 0) (𝓝 1) := by
  have h := horizon_impedance_ratio_tendsto (Z := Z) hZ hne
  constructor
  · have hc : ContinuousAt ttReflect 1 := by
      unfold ttReflect
      exact (continuousAt_const.sub continuousAt_id).div
        (continuousAt_const.add continuousAt_id) (by change (1 : ℝ) + 1 ≠ 0; norm_num)
    have h0 : ttReflect 1 = 0 := by norm_num [ttReflect]
    have h' : Tendsto (fun ε : ℝ => ttReflect (Z (rH + ε) / Z (rH - ε)))
        (𝓝[>] 0) (𝓝 (ttReflect 1)) := hc.tendsto.comp h
    rw [h0] at h'
    exact h'
  · have hc : ContinuousAt (fun χ : ℝ => 4 * χ / (1 + χ) ^ 2) 1 := by
      exact (continuousAt_const.mul continuousAt_id).div
        ((continuousAt_const.add continuousAt_id).pow 2) (by change ((1 : ℝ) + 1) ^ 2 ≠ 0; norm_num)
    have h1 : 4 * (1:ℝ) / (1 + 1) ^ 2 = 1 := by norm_num
    have h' : Tendsto (fun ε : ℝ => 4 * (Z (rH + ε) / Z (rH - ε)) /
        (1 + Z (rH + ε) / Z (rH - ε)) ^ 2)
        (𝓝[>] 0) (𝓝 (4 * 1 / (1 + 1) ^ 2)) := hc.tendsto.comp h
    rw [h1] at h'
    exact h'
/-- The tick is continuous at every mass cost where it is defined (`m ≠ -1`). -/
theorem continuousAt_tick {m : ℝ} (hm : m ≠ -1) : ContinuousAt tick m := by
  unfold tick
  exact continuousAt_const.div (continuousAt_const.add continuousAt_id) (by
    change (1 : ℝ) + m ≠ 0
    intro h; apply hm; linarith)
/-- At the horizon the tick is `2/3`: the medium is regular there. -/
theorem tick_at_horizon : tick (1 / 2) = 2 / 3 := by
  norm_num [tick]
/-- Any impedance that is a continuous function of the tick is continuous at
the horizon (mass cost `1/2`, tick `2/3`). -/
theorem horizon_impedance_continuous {z : ℝ → ℝ} {G M c : ℝ}
    (hG : 0 < G) (hM : 0 < M) (hc : 0 < c) (hz : ContinuousAt z (2 / 3)) :
    ContinuousAt (fun r => z (tick (gravitationalMassCost G M r c)))
      (schwarzschildRadius G M c) := by
  have hr : schwarzschildRadius G M c ≠ 0 := by
    unfold schwarzschildRadius
    positivity
  have hm : ContinuousAt (fun r => gravitationalMassCost G M r c)
      (schwarzschildRadius G M c) := by
    unfold gravitationalMassCost
    exact continuousAt_const.div (continuousAt_id.mul continuousAt_const) (by
      have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc.ne'
      exact mul_ne_zero hr hc2)
  have hval : gravitationalMassCost G M (schwarzschildRadius G M c) c = 1 / 2 := by
    rw [schwarzschildRadius]
    exact massCost_at_schwarzschild hG.ne' hM.ne' hc.ne'
  have htick : ContinuousAt tick
      (gravitationalMassCost G M (schwarzschildRadius G M c) c) := by
    apply continuousAt_tick
    rw [hval]
    norm_num
  have h1 : ContinuousAt (fun r => tick (gravitationalMassCost G M r c))
      (schwarzschildRadius G M c) :=
    ContinuousAt.comp (f := fun r => gravitationalMassCost G M r c) (g := tick) htick hm
  have hz' : ContinuousAt z
      (tick (gravitationalMassCost G M (schwarzschildRadius G M c) c)) := by
    rw [hval, tick_at_horizon]
    exact hz
  have h := ContinuousAt.comp (f := fun r => tick (gravitationalMassCost G M r c))
    (g := z) hz' h1
  exact h
/-- The horizon junction is matched for any impedance that is a continuous
function of the tick. -/
theorem horizon_impedance_ratio_tendsto_of_tick {z : ℝ → ℝ} {G M c : ℝ}
    (hG : 0 < G) (hM : 0 < M) (hc : 0 < c) (hz : ContinuousAt z (2 / 3))
    (hne : z (2 / 3) ≠ 0) :
    Tendsto (fun ε : ℝ =>
        z (tick (gravitationalMassCost G M (schwarzschildRadius G M c + ε) c)) /
        z (tick (gravitationalMassCost G M (schwarzschildRadius G M c - ε) c)))
      (𝓝[>] 0) (𝓝 1) := by
  have hcont := horizon_impedance_continuous hG hM hc hz
  have hval : gravitationalMassCost G M (schwarzschildRadius G M c) c = 1 / 2 := by
    rw [schwarzschildRadius]
    exact massCost_at_schwarzschild hG.ne' hM.ne' hc.ne'
  have hne' : z (tick (gravitationalMassCost G M (schwarzschildRadius G M c) c)) ≠ 0 := by
    rw [hval, tick_at_horizon]
    exact hne
  exact horizon_impedance_ratio_tendsto
    (Z := fun r => z (tick (gravitationalMassCost G M r c))) hcont hne'


/-! ## 24. Shear viscosity from the absorbed TT flux -/
/-- The TT energy flux of the tensor action, one polarization:
`F = c³ ḣ²/(16πG)`. -/
noncomputable def ttFlux (c G hdot : ℝ) : ℝ := c ^ 3 * hdot ^ 2 / (16 * Real.pi * G)
/-- The flux dissipated by a shear stress `σ = η ḣ`: `F = η ḣ²`. -/
noncomputable def shearDissipation (η hdot : ℝ) : ℝ := η * hdot ^ 2
/-- Dissipated power is the shear stress times the strain rate:
`shearDissipation η ḣ = shearStress η ḣ · ḣ`. -/
theorem shearDissipation_eq_shearStress_mul (η hdot : ℝ) :
    shearDissipation η hdot = shearStress η hdot * hdot := by
  unfold shearDissipation shearStress
  ring
/-- **Shear viscosity from the absorbed TT flux.** All incoming TT flux is
absorbed at the matched horizon and dissipated as shear, so `η` is the TT flux
coefficient: `η = c³/(16πG)`. No membrane definition is used. -/
theorem eta_of_tt_absorption {c G η hdot : ℝ} (hG : G ≠ 0) (hh : hdot ≠ 0)
    (h : ttFlux c G hdot = shearDissipation η hdot) :
    η = c ^ 3 / (16 * Real.pi * G) := by
  unfold ttFlux shearDissipation at h
  have hh2 : hdot ^ 2 ≠ 0 := pow_ne_zero 2 hh
  have hπ : (16 * Real.pi : ℝ) ≠ 0 := by positivity
  field_simp [hh2, hG, hπ] at h ⊢
  linarith
/-- Hence `η/s = 1/(4π)` with `s = 1/(4G)` (units `c = 1`), the membrane value
now derived from TT flux absorption rather than assumed. -/
theorem eta_over_s_of_tt_absorption {G η hdot : ℝ} (hG : G ≠ 0) (hh : hdot ≠ 0)
    (h : ttFlux 1 G hdot = shearDissipation η hdot) :
    η / horizonEntropyDensity G = 1 / (4 * Real.pi) := by
  have heta : η = 1 ^ 3 / (16 * Real.pi * G) := eta_of_tt_absorption hG hh h
  rw [heta]
  unfold horizonEntropyDensity
  field_simp
  ring

/-! ## 25. Feynman lattice versus UV lattice: the ratio is the prediction

The Feynman density gives `4/N` vortices per `16πl_P²` UV cell, i.e. one
vortex per `N/4` cells. The two lattices coincide at `N = 4`; below it the
Feynman lattice is finer, above it coarser. This is a dimensionless
prediction, not a failure: it fixes the cell of the horizon tangle.
-/
/-- The Feynman cell at extremality is `N/4` UV cells:
`4πN l_P² = (N/4)·16π l_P²`. -/
theorem feynman_cell_eq (N lP : ℝ) :
    4 * Real.pi * N * lP ^ 2 = (N / 4) * (16 * Real.pi * lP ^ 2) := by ring
/-- One vortex per `N/4` UV cells (the reciprocal of `4/N`). -/
theorem cells_per_vortex (N : ℝ) (hN : N ≠ 0) : (4 / N)⁻¹ = N / 4 := by
  field_simp
/-- The Feynman lattice is finer than the UV lattice for `0 < N < 4`. -/
theorem feynman_finer (N : ℝ) (hN : 0 < N) (h4 : N < 4) : 1 < 4 / N := by
  rw [lt_div_iff₀ hN]
  linarith
/-- The Feynman lattice is coarser than the UV lattice for `N > 4`. -/
theorem feynman_coarser (N : ℝ) (h4 : 4 < N) : 4 / N < 1 := by
  rw [div_lt_one (by linarith)]
  linarith
/-- The two lattices coincide exactly at `N = 4`. -/
theorem feynman_uv_match (N : ℝ) (hN : N ≠ 0) : 4 / N = 1 ↔ N = 4 := by
  field_simp
  constructor <;> intro h <;> linarith
/-- Entropy per vortex pair: `4πN²` nats over `2N` pairs (`4N` vortices with
two polarizations) is `2πN` nats per pair. -/
theorem entropy_per_vortex_pair (N : ℝ) (hN : N ≠ 0) :
    4 * Real.pi * N ^ 2 / (2 * N) = 2 * Real.pi * N := by
  field_simp
  norm_num
/-- Entropy per vortex: `4πN²` nats over the `4N` vortex modes of the two
polarizations is `πN` nats. -/
theorem entropy_per_vortex (N : ℝ) (hN : N ≠ 0) :
    4 * Real.pi * N ^ 2 / (4 * N) = Real.pi * N := by
  field_simp
open Real Filter Topology Matrix

/-! ## 26. The tensor tick equation on the weave -/
/-- A TT tensor field: the two polarizations, one value per patch per tick. -/
structure TTField (P : Type*) where
  plus : P → ℕ → ℝ
  cross : P → ℕ → ℝ
end Wavetime
