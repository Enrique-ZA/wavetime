import WavetimeBH.Part31

namespace Wavetime
open Filter Topology
/-- **Exact nonzero-`k` matching for the double-null dust profile.** The ratio
`dustG(k η)/dustF(k η)` solves the double-null wave equation. The mass is
`m(η)`, not the standard Vaidya `m(v)`: this is a dust solution in double-null
coordinates, not a derivation of ingoing Vaidya collapse from dust. -/
theorem nullDust_matching {k u v : ℝ} (hk : k ≠ 0) (hη : u - v ≠ 0)
    (hR : dustF (k * (u - v)) ≠ 0) (hF' : deriv dustF (k * (u - v)) ≠ 0) :
    dnBox (nullDustF k) (nullDustR k)
      (fun u v => nullDustS k u v / nullDustR k u v) u v = 0 := by
  have hx : k * (u - v) ≠ 0 := mul_ne_zero hk hη
  have hf : nullDustF k u v ≠ 0 := by
    unfold nullDustF
    exact mul_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne' (mul_ne_zero hk hF')
  have hr : nullDustR k u v ≠ 0 := hR
  have hgF : ∀ᶠ y in 𝓝 (u - v), DifferentiableAt ℝ (fun y => dustF (k * y)) y := by
    filter_upwards [isOpen_ne.mem_nhds hη] with y hy
    exact (HasDerivAt.comp y (dustF_hasDerivAt (mul_ne_zero hk hy))
      ((hasDerivAt_id y).const_mul k)).differentiableAt
  have hgF' : DifferentiableAt ℝ (deriv (fun y => dustF (k * y))) (u - v) := by
    have hev : deriv (fun y => dustF (k * y)) =ᶠ[𝓝 (u - v)]
        fun y => k * deriv dustF (k * y) := by
      filter_upwards [isOpen_ne.mem_nhds hη] with y hy
      have h := nullDust_r_u (u := y) (v := 0) hk (by simpa using hy)
      simpa [nullDustR] using h
    apply DifferentiableAt.congr_of_eventuallyEq _ hev
    exact (DifferentiableAt.comp (u - v) (dustF'_differentiableAt hx) (differentiableAt_id.const_mul k)).const_mul k
  have hgG : ∀ᶠ y in 𝓝 (u - v), DifferentiableAt ℝ (fun y => dustG (k * y)) y := by
    filter_upwards [isOpen_ne.mem_nhds hη] with y hy
    exact (HasDerivAt.comp y (dustG_hasDerivAt (mul_ne_zero hk hy))
      ((hasDerivAt_id y).const_mul k)).differentiableAt
  have hgG' : DifferentiableAt ℝ (deriv (fun y => dustG (k * y))) (u - v) := by
    have hev : deriv (fun y => dustG (k * y)) =ᶠ[𝓝 (u - v)]
        fun y => k * deriv dustG (k * y) := by
      filter_upwards [isOpen_ne.mem_nhds hη] with y hy
      have h := nullDust_s_u (u := y) (v := 0) hk (by simpa using hy)
      simpa [nullDustS] using h
    apply DifferentiableAt.congr_of_eventuallyEq _ hev
    exact (DifferentiableAt.comp (u - v) (dustG'_differentiableAt hx) (differentiableAt_id.const_mul k)).const_mul k
  have hmixr : deriv (fun u => deriv (fun v => nullDustR k u v) v) u
      = deriv (fun v => deriv (fun u => nullDustR k u v) u) v := by
    unfold nullDustR
    exact mixed_deriv_sub_eq (g := fun y => dustF (k * y)) hgF hgF'
  have hmixψ : deriv (fun u => deriv (fun v => nullDustS k u v) v) u
      = deriv (fun v => deriv (fun u => nullDustS k u v) u) v := by
    unfold nullDustS
    exact mixed_deriv_sub_eq (g := fun y => dustG (k * y)) hgG hgG'
  have hin_u : HasDerivAt (fun u : ℝ => k * (u - v)) k u := by
    have h := (hasDerivAt_id u).sub_const v
    simpa using h.const_mul k
  have hin_v : HasDerivAt (fun v : ℝ => k * (u - v)) (-k) v := by
    have h := (hasDerivAt_const v u).sub (hasDerivAt_id v)
    have h' := h.const_mul k
    simpa using h'
  have hru : DifferentiableAt ℝ (fun u => nullDustR k u v) u := by
    unfold nullDustR
    exact (HasDerivAt.comp u (dustF_hasDerivAt hx) hin_u).differentiableAt
  have hrv : DifferentiableAt ℝ (fun v => nullDustR k u v) v := by
    unfold nullDustR
    exact (HasDerivAt.comp v (dustF_hasDerivAt hx) hin_v).differentiableAt
  have hψu : DifferentiableAt ℝ (fun u => nullDustS k u v) u := by
    unfold nullDustS
    exact (HasDerivAt.comp u (dustG_hasDerivAt hx) hin_u).differentiableAt
  have hψv : DifferentiableAt ℝ (fun v => nullDustS k u v) v := by
    unfold nullDustS
    exact (HasDerivAt.comp v (dustG_hasDerivAt hx) hin_v).differentiableAt
  have hrvu : DifferentiableAt ℝ (fun u => deriv (fun v => nullDustR k u v) v) u := by
    unfold nullDustR
    exact differentiableAt_deriv_sub_right (g := fun y => dustF (k * y)) hgF hgF'
  have hruv : DifferentiableAt ℝ (fun v => deriv (fun u => nullDustR k u v) u) v := by
    unfold nullDustR
    exact differentiableAt_deriv_sub_left (g := fun y => dustF (k * y)) hgF hgF'
  have hψvu : DifferentiableAt ℝ (fun u => deriv (fun v => nullDustS k u v) v) u := by
    unfold nullDustS
    exact differentiableAt_deriv_sub_right (g := fun y => dustG (k * y)) hgG hgG'
  have hψuv : DifferentiableAt ℝ (fun v => deriv (fun u => nullDustS k u v) u) v := by
    unfold nullDustS
    exact differentiableAt_deriv_sub_left (g := fun y => dustG (k * y)) hgG hgG'
  have hU : ∀ᶠ u' in 𝓝 u, nullDustR k u' v ≠ 0
      ∧ DifferentiableAt ℝ (fun v => nullDustR k u' v) v
      ∧ DifferentiableAt ℝ (fun v => nullDustS k u' v) v := by
    have hRcont : ∀ᶠ u' in 𝓝 u, nullDustR k u' v ≠ 0 := by
      have hcont : ContinuousAt (fun u' => nullDustR k u' v) u := by
        unfold nullDustR
        exact ContinuousAt.comp' (dustF_hasDerivAt hx).continuousAt
          (continuousAt_const.mul (continuousAt_id.sub continuousAt_const))
      exact hcont.eventually_ne hR
    filter_upwards [isOpen_ne.mem_nhds (sub_ne_zero.mp hη), hRcont] with u' hu' hne'
    have hx' : k * (u' - v) ≠ 0 := mul_ne_zero hk (sub_ne_zero.mpr hu')
    have hin : HasDerivAt (fun v : ℝ => k * (u' - v)) (-k) v := by
      have h := (hasDerivAt_const v u').sub (hasDerivAt_id v)
      have h' := h.const_mul k
      simpa using h'
    exact ⟨hne', (HasDerivAt.comp v (dustF_hasDerivAt hx') hin).differentiableAt,
      (HasDerivAt.comp v (dustG_hasDerivAt hx') hin).differentiableAt⟩
  have hV : ∀ᶠ v' in 𝓝 v, nullDustR k u v' ≠ 0
      ∧ DifferentiableAt ℝ (fun u => nullDustR k u v') u
      ∧ DifferentiableAt ℝ (fun u => nullDustS k u v') u := by
    have hRcont : ∀ᶠ v' in 𝓝 v, nullDustR k u v' ≠ 0 := by
      have hcont : ContinuousAt (fun v' => nullDustR k u v') v := by
        unfold nullDustR
        exact ContinuousAt.comp' (dustF_hasDerivAt hx).continuousAt
          (continuousAt_const.mul (continuousAt_const.sub continuousAt_id))
      exact hcont.eventually_ne hR
    filter_upwards [isOpen_ne.mem_nhds (show v ≠ u from (sub_ne_zero.mp hη).symm),
      hRcont] with v' hv' hne'
    have hx' : k * (u - v') ≠ 0 := mul_ne_zero hk (sub_ne_zero.mpr hv'.symm)
    have hin : HasDerivAt (fun u : ℝ => k * (u - v')) k u := by
      have h := (hasDerivAt_id u).sub_const v'
      simpa using h.const_mul k
    exact ⟨hne', (HasDerivAt.comp u (dustF_hasDerivAt hx') hin).differentiableAt,
      (HasDerivAt.comp u (dustG_hasDerivAt hx') hin).differentiableAt⟩
  rw [dnBox_div_eq (f := nullDustF k) (r := nullDustR k) (ψ := nullDustS k)
    hf hr hru hrv hrvu hruv hψu hψv hψvu hψuv hU hV hmixψ hmixr]
  have hψpot := nullDust_s_uv_potential hk hη
  have hrpot := nullDust_r_uv_potential hk hη
  rw [hψpot, hrpot]
  field_simp [hr]
  ring
end Wavetime
namespace Wavetime

/-! ### Audit: mixed partials, double-null reduction, Vaidya profile, dust matching -/
#print axioms mixed_partial_eq
#print axioms dnBox_div_eq
#print axioms nullDust_eikonal
#print axioms nullDust_mass
#print axioms nullDust_r_uv_potential
#print axioms nullDust_s_uv_potential
#print axioms nullDust_matching
#print axioms boseOccupation_log_two
#print axioms occupation_eq_one_of_chemical
#print axioms thermalEntropy_one
#print axioms two_log_two_ne_four_pi
#print axioms chemical_total_action
#print axioms boseOccupation_log_one_add_inv
#print axioms occupation_eq_of_chemical
#print axioms thermalEntropy_strictMonoOn
#print axioms per_mode_entropy_of_chemical
#print axioms entropy_four_pi_ne_one
#print axioms entropy_four_pi_unique
#print axioms thermalEntropy_eq_log_form
#print axioms two_log_two_lt_four_pi
#print axioms exists_entropy_four_pi
#print axioms exists_chemical_per_mode_four_pi
end Wavetime
namespace Wavetime
open Filter Topology
/-- `efBox_eq` with the mixed-partial hypothesis discharged for `C²` fields. -/
theorem efBox_eq_of_contDiff {f φ : ℝ → ℝ → ℝ} {v r : ℝ} (hr : r ≠ 0)
    (hφv : DifferentiableAt ℝ (fun v => φ v r) v)
    (hφr : DifferentiableAt ℝ (fun r => φ v r) r)
    (hφvr : DifferentiableAt ℝ (fun v => deriv (fun r => φ v r) r) v)
    (hφrv : DifferentiableAt ℝ (fun r => deriv (fun v => φ v r) v) r)
    (hφrr : DifferentiableAt ℝ (fun r => deriv (fun r => φ v r) r) r)
    (hf : DifferentiableAt ℝ (fun r => f v r) r)
    (hφ : ContDiff ℝ 2 (fun p : ℝ × ℝ => φ p.1 p.2)) :
    efBox f φ v r
      = 2 * deriv (fun v => deriv (fun r => φ v r) r) v
        + f v r * deriv (fun r => deriv (fun r => φ v r) r) r
        + (2 * f v r / r + deriv (fun r => f v r) r) * deriv (fun r => φ v r) r
        + (2 / r) * deriv (fun v => φ v r) v :=
  efBox_eq hr hφv hφr hφvr hφrv hφrr hf (mixed_partial_eq hφ v r)
/-- `dnBox_eq` with the mixed-partial hypothesis discharged for `C²` fields. -/
theorem dnBox_eq_of_contDiff {f r φ : ℝ → ℝ → ℝ} {u v : ℝ} (hr : r u v ≠ 0)
    (hf : f u v ≠ 0)
    (hru : DifferentiableAt ℝ (fun u => r u v) u)
    (hrv : DifferentiableAt ℝ (fun v => r u v) v)
    (hφvu : DifferentiableAt ℝ (fun u => deriv (fun v => φ u v) v) u)
    (hφuv : DifferentiableAt ℝ (fun v => deriv (fun u => φ u v) u) v)
    (hφ : ContDiff ℝ 2 (fun p : ℝ × ℝ => φ p.1 p.2)) :
    dnBox f r φ u v
      = -(2 / f u v) *
        (deriv (fun u => deriv (fun v => φ u v) v) u
          + (deriv (fun u => r u v) u / r u v) * deriv (fun v => φ u v) v
          + (deriv (fun v => r u v) v / r u v) * deriv (fun u => φ u v) u) :=
  dnBox_eq hr hf hru hrv hφvu hφuv (mixed_partial_eq hφ u v)
/-- `dnBox_div_eq` with both mixed-partial hypotheses discharged for `C²`
fields. -/
theorem dnBox_div_eq_of_contDiff {f r ψ : ℝ → ℝ → ℝ} {u v : ℝ} (hf : f u v ≠ 0)
    (hr : r u v ≠ 0)
    (hru : DifferentiableAt ℝ (fun u => r u v) u)
    (hrv : DifferentiableAt ℝ (fun v => r u v) v)
    (hrvu : DifferentiableAt ℝ (fun u => deriv (fun v => r u v) v) u)
    (hruv : DifferentiableAt ℝ (fun v => deriv (fun u => r u v) u) v)
    (hψu : DifferentiableAt ℝ (fun u => ψ u v) u)
    (hψv : DifferentiableAt ℝ (fun v => ψ u v) v)
    (hψvu : DifferentiableAt ℝ (fun u => deriv (fun v => ψ u v) v) u)
    (hψuv : DifferentiableAt ℝ (fun v => deriv (fun u => ψ u v) u) v)
    (hU : ∀ᶠ u' in 𝓝 u, r u' v ≠ 0 ∧ DifferentiableAt ℝ (fun v => r u' v) v
      ∧ DifferentiableAt ℝ (fun v => ψ u' v) v)
    (hV : ∀ᶠ v' in 𝓝 v, r u v' ≠ 0 ∧ DifferentiableAt ℝ (fun u => r u v') u
      ∧ DifferentiableAt ℝ (fun u => ψ u v') u)
    (hψ : ContDiff ℝ 2 (fun p : ℝ × ℝ => ψ p.1 p.2))
    (hrc : ContDiff ℝ 2 (fun p : ℝ × ℝ => r p.1 p.2)) :
    dnBox f r (fun u v => ψ u v / r u v) u v
      = -(2 / (f u v * r u v)) *
        (deriv (fun u => deriv (fun v => ψ u v) v) u
          - (deriv (fun u => deriv (fun v => r u v) v) u / r u v) * ψ u v) :=
  dnBox_div_eq hf hr hru hrv hrvu hruv hψu hψv hψvu hψuv hU hV
    (mixed_partial_eq hψ u v) (mixed_partial_eq hrc u v)
end Wavetime
namespace Wavetime

/-! ### Audit: mixed-partial discharge in the box operators -/
#print axioms efBox_eq_of_contDiff
#print axioms dnBox_eq_of_contDiff
#print axioms dnBox_div_eq_of_contDiff
#print axioms HorizonUVRegulator.cellArea_eq
#print axioms horizon_cell_cover
#print axioms HorizonUVRegulator.entropy
end Wavetime
