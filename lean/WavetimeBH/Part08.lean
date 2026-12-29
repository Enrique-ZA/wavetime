import WavetimeBH.Part07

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
/-- The Abel-regulated zero-point energy has a quadratic pole: `ε² E → 1/2`. -/
theorem zeroPointAbel_mul_sq_tendsto :
    Tendsto (fun ε : ℝ => ε ^ 2 * zeroPointAbel ε) (𝓝[>] 0) (𝓝 (1 / 2)) := by
  have hbase : Tendsto (fun ε : ℝ => (1 - Real.exp (-ε)) / ε) (𝓝[>] 0) (𝓝 1) :=
    tendsto_one_sub_exp_neg_div.mono_left (nhdsWithin_mono 0 (fun x hx => ne_of_gt hx))
  have hinv : Tendsto (fun ε : ℝ => ε / (1 - Real.exp (-ε))) (𝓝[>] 0) (𝓝 1) := by
    have h := hbase.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
    rw [inv_one] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε0 : ε ≠ 0 := ne_of_gt hε
    have hlt : Real.exp (-ε) < 1 := exp_neg_lt_one hε
    have h1r : 1 - Real.exp (-ε) ≠ 0 := by linarith
    field_simp
  have hexp : Tendsto (fun ε : ℝ => Real.exp (-ε)) (𝓝[>] 0) (𝓝 1) := by
    have hneg : Tendsto (fun ε : ℝ => -ε) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((tendsto_id (α := ℝ)).neg.mono_left
        (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Set.Ioi 0)))
    have hcomp := (Real.continuous_exp.tendsto 0).comp hneg
    convert hcomp using 1
    · funext ε
      rfl
    · rw [Real.exp_zero]
  have heq : (fun ε : ℝ => ε ^ 2 * zeroPointAbel ε) =ᶠ[𝓝[>] 0]
      fun ε => (1 / 2) * Real.exp (-ε) * (ε / (1 - Real.exp (-ε))) ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hr : ‖Real.exp (-ε)‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact exp_neg_lt_one hε
    have hlt : Real.exp (-ε) < 1 := exp_neg_lt_one hε
    have h1r : 1 - Real.exp (-ε) ≠ 0 := by linarith
    unfold zeroPointAbel
    rw [tsum_coe_mul_geometric_of_norm_lt_one hr]
    field_simp
  rw [tendsto_congr' heq]
  have hlim : Tendsto (fun ε : ℝ =>
      (1 / 2) * Real.exp (-ε) * (ε / (1 - Real.exp (-ε))) ^ 2) (𝓝[>] 0) (𝓝 (1 / 2)) := by
    have h := ((hinv.pow 2).mul hexp).const_mul (1 / 2)
    simpa [mul_assoc, mul_comm, mul_left_comm] using h
  exact hlim
/-- The zeta-regularized zero-point energy: `½ ζ(-1) = -1/24`. -/
theorem zeroPoint_zeta :
    (1 / 2) * riemannZeta (-1) = (-1 / 24 : ℂ) := by
  have h := riemannZeta_neg_nat_eq_bernoulli (k := 1)
  rw [_root_.bernoulli_two] at h
  norm_num at h ⊢
  rw [h]
  norm_num

/-! ## Hadamard form at the ansatz level -/
/-- Singular part of the Hadamard two-point function: `U/σ + V log σ`. -/
noncomputable def hadamardSingular (U V σ : ℝ) : ℝ := U / σ + V * Real.log σ
/-- Hadamard form of a two-point function: universal singular part plus a
state-dependent remainder. This is an ansatz: the theorems below check the
algebra of the form, not that a Wavetime vacuum two-point function has it. -/
noncomputable def hadamard (U V R σ : ℝ) : ℝ := hadamardSingular U V σ + R
/-- Two Hadamard states with the same geometry differ only by a regular term:
the singular part is state independent. -/
theorem hadamard_diff (U V R1 R2 σ : ℝ) :
    hadamard U V R1 σ - hadamard U V R2 σ = R1 - R2 := by
  unfold hadamard hadamardSingular
  ring
/-- Point splitting: subtracting the universal singular part leaves the
regular remainder. -/
theorem hadamard_pointSplit (U V R σ : ℝ) :
    hadamard U V R σ - hadamardSingular U V σ = R := by
  unfold hadamard
  ring
/-- The leading singularity is `U/σ`: `σ (W - V log σ) = U + σ R`. -/
theorem hadamard_leading (U V R σ : ℝ) (hσ : σ ≠ 0) :
    σ * (hadamard U V R σ - V * Real.log σ) = U + σ * R := by
  unfold hadamard hadamardSingular
  field_simp
  ring
/-- The singular part diverges at coincidence: `1/σ → +∞` from above. -/
theorem tendsto_const_div_nhdsGT_zero {U : ℝ} (hU : 0 < U) :
    Tendsto (fun σ : ℝ => U / σ) (𝓝[>] 0) atTop := by
  have h : Tendsto (fun σ : ℝ => σ⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
  have h2 : Tendsto (fun σ : ℝ => U * σ⁻¹) (𝓝[>] 0) atTop :=
    h.const_mul_atTop hU
  simpa [div_eq_mul_inv] using h2
/-- Point splitting gives a finite coincidence limit whenever the remainder is
continuous there: the renormalized two-point function is `R`. -/
theorem tendsto_hadamard_pointSplit {U V : ℝ} {R : ℝ → ℝ} (hR : ContinuousAt R 0) :
    Tendsto (fun σ => hadamard U V (R σ) σ - hadamardSingular U V σ) (𝓝[>] 0) (𝓝 (R 0)) := by
  have h : Tendsto R (𝓝 0) (𝓝 (R 0)) := hR
  have h' := h.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Set.Ioi 0))
  simpa [hadamard_pointSplit] using h'
/-- The leading Hadamard coefficient is `U`: `σ (W - V log σ) → U`. -/
theorem tendsto_hadamard_leading {U V : ℝ} {R : ℝ → ℝ} (hR : ContinuousAt R 0) :
    Tendsto (fun σ => σ * (hadamard U V (R σ) σ - V * Real.log σ)) (𝓝[>] 0) (𝓝 U) := by
  have h : Tendsto (fun σ : ℝ => U + σ * R σ) (𝓝[>] 0) (𝓝 U) := by
    have h1 : Tendsto (fun σ : ℝ => σ) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Set.Ioi 0))
    have hR' : Tendsto R (𝓝[>] 0) (𝓝 (R 0)) :=
      hR.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Set.Ioi 0))
    have h2 : Tendsto (fun σ : ℝ => σ * R σ) (𝓝[>] 0) (𝓝 (0 * R 0)) := h1.mul hR'
    have h3 : Tendsto (fun σ : ℝ => U + σ * R σ) (𝓝[>] 0) (𝓝 (U + 0 * R 0)) :=
      tendsto_const_nhds.add h2
    simpa using h3
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  exact (hadamard_leading U V (R σ) σ (ne_of_gt hσ)).symm
/-- 2D vacuum Wightman function in a null direction: `W = -(1/4π) log u`. -/
noncomputable def wightman2d (u : ℝ) : ℝ := -(1 / (4 * Real.pi)) * Real.log u
/-- 2D thermal Wightman function:
`W_β = -(1/4π) log((β/π) sinh(πu/β))`. -/
noncomputable def thermalWightman2d (β u : ℝ) : ℝ :=
  -(1 / (4 * Real.pi)) * Real.log ((β / Real.pi) * Real.sinh (Real.pi * u / β))
/-- Thermal minus vacuum is the log of `sinh x / x` with `x = πu/β`. -/
theorem thermalWightman2d_sub {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) :
    thermalWightman2d β u - wightman2d u
      = -(1 / (4 * Real.pi)) *
          Real.log (Real.sinh (Real.pi * u / β) / (Real.pi * u / β)) := by
  unfold thermalWightman2d wightman2d
  have hπ : 0 < Real.pi := Real.pi_pos
  have hx : 0 < Real.pi * u / β := by positivity
  have hsinh : 0 < Real.sinh (Real.pi * u / β) := Real.sinh_pos_iff.mpr hx
  rw [← mul_sub]
  congr 1
  rw [← Real.log_div (by positivity) hu.ne']
  congr 1
  field_simp
/-- The explicit 2D thermal two-point function is Hadamard: its difference from
the vacuum is regular at coincidence. -/
theorem tendsto_thermalWightman2d_sub {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun u : ℝ => thermalWightman2d β u - wightman2d u) (𝓝[>] 0) (𝓝 0) := by
  have hsinh : Tendsto (fun x : ℝ => Real.sinh x / x) (𝓝[≠] 0) (𝓝 1) := by
    have hslope := (Real.hasDerivAt_sinh 0).tendsto_slope
    rw [slope_fun_def_field] at hslope
    simpa [Real.sinh_zero] using hslope
  have hx : Tendsto (fun u : ℝ => Real.pi * u / β) (𝓝[>] 0) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have h1 : Tendsto (fun u : ℝ => Real.pi * u / β) (𝓝 0) (𝓝 0) := by
        have h2 := (((continuous_const : Continuous fun _ : ℝ => Real.pi).mul
          continuous_id).div_const β).tendsto 0
        simpa using h2
      exact h1.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Set.Ioi 0))
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact ne_of_gt (div_pos (mul_pos Real.pi_pos hu) hβ)
  have hratio : Tendsto (fun u : ℝ => Real.sinh (Real.pi * u / β) / (Real.pi * u / β))
      (𝓝[>] 0) (𝓝 1) := hsinh.comp hx
  have hlog : Tendsto (fun u : ℝ => Real.log (Real.sinh (Real.pi * u / β) / (Real.pi * u / β)))
      (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hratio
    rw [Function.comp_def] at h
    simpa using h
  have hmul := hlog.const_mul (-(1 / (4 * Real.pi)))
  have heq : (fun u : ℝ => -(1 / (4 * Real.pi)) *
        Real.log (Real.sinh (Real.pi * u / β) / (Real.pi * u / β)))
      =ᶠ[𝓝[>] 0] fun u : ℝ => thermalWightman2d β u - wightman2d u := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact (thermalWightman2d_sub hβ hu).symm
  simpa using hmul.congr' heq
/-- The 2D wave operator in null coordinates, `∂_u ∂_v`. -/
noncomputable def waveOperatorNull (W : ℝ → ℝ → ℝ) (u v : ℝ) : ℝ :=
  deriv (fun v => deriv (fun u => W u v) u) v
/-- A right-moving mode is a solution: `∂_u ∂_v F(u) = 0`. -/
theorem waveOperatorNull_of_rightMoving (F : ℝ → ℝ) (u v : ℝ) :
    waveOperatorNull (fun u _ => F u) u v = 0 := by
  unfold waveOperatorNull
  simp
/-- Separable solutions `F(u) + G(v)` solve the 2D wave equation. -/
theorem waveOperatorNull_of_separable (F G : ℝ → ℝ) (u v : ℝ) :
    waveOperatorNull (fun u v => F u + G v) u v = 0 := by
  unfold waveOperatorNull
  simp only [deriv_add_const]
  simp
/-- Full 2D vacuum Wightman function: left- plus right-moving part. -/
noncomputable def wightman2dFull (u v : ℝ) : ℝ := wightman2d u + wightman2d v
/-- Full 2D thermal Wightman function: left- plus right-moving part. -/
noncomputable def thermalWightman2dFull (β u v : ℝ) : ℝ :=
  thermalWightman2d β u + thermalWightman2d β v
/-- The 2D vacuum two-point function solves the wave equation. -/
theorem waveOperatorNull_wightman2dFull (u v : ℝ) :
    waveOperatorNull wightman2dFull u v = 0 :=
  waveOperatorNull_of_separable wightman2d wightman2d u v
/-- The 2D thermal two-point function solves the wave equation. -/
theorem waveOperatorNull_thermalWightman2dFull (β u v : ℝ) :
    waveOperatorNull (thermalWightman2dFull β) u v = 0 :=
  waveOperatorNull_of_separable (thermalWightman2d β) (thermalWightman2d β) u v
/-- The 2D vacuum two-point function is exactly of Hadamard form: `U = 0`,
`V = -1/(4π)`, `R = 0`, with `σ = uv`. -/
theorem wightman2dFull_eq_hadamard {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    wightman2dFull u v = hadamard 0 (-(1 / (4 * Real.pi))) 0 (u * v) := by
  unfold wightman2dFull wightman2d hadamard hadamardSingular
  rw [Real.log_mul hu.ne' hv.ne']
  ring
/-- The 2D thermal two-point function has the same Hadamard singular part as
the vacuum; the remainder is the sum of the two regular thermal differences. -/
theorem thermalWightman2dFull_eq_hadamard {β u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    thermalWightman2dFull β u v
      = hadamard 0 (-(1 / (4 * Real.pi)))
          ((thermalWightman2d β u - wightman2d u)
            + (thermalWightman2d β v - wightman2d v)) (u * v) := by
  unfold thermalWightman2dFull wightman2d thermalWightman2d hadamard hadamardSingular
  rw [Real.log_mul hu.ne' hv.ne']
  ring
/-- The thermal remainder has vanishing coincidence limit. -/
theorem tendsto_thermalWightman2d_remainder {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun p : ℝ × ℝ =>
      (thermalWightman2d β p.1 - wightman2d p.1)
        + (thermalWightman2d β p.2 - wightman2d p.2))
      (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 0) := by
  have h1 := (tendsto_thermalWightman2d_sub (β := β) hβ).comp
    (tendsto_fst (f := 𝓝[>] (0 : ℝ)) (g := 𝓝[>] (0 : ℝ)))
  have h2 := (tendsto_thermalWightman2d_sub (β := β) hβ).comp
    (tendsto_snd (f := 𝓝[>] (0 : ℝ)) (g := 𝓝[>] (0 : ℝ)))
  simpa using h1.add h2
open Filter Topology

/-! ## Hadamard recursion in 4D -/
/-- Double-pole coefficient of the 4D Hadamard singular part, in terms of
`B = □σ`, `C = ∇σ·∇U`: `2C + (B-4)U`. Its vanishing is the U transport
equation. -/
def hadamard4DoublePole (B C U : ℝ) : ℝ := 2 * C + (B - 4) * U
/-- Single-pole coefficient of the 4D Hadamard singular part, in terms of
`B = □σ`, `D = □U`, `E = ∇σ·∇V`: `D + 2E + (B-2)V`. Its vanishing is the V
recursion. -/
def hadamard4SinglePole (B D E V : ℝ) : ℝ := D + 2 * E + (B - 2) * V
end Wavetime
