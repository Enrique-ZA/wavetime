import WavetimeBH.Part22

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
open Filter in
/-- `M_JJ = (u_JJ - 2 M_J²)/(2M)`. -/
theorem kerrMass_second_J (S J : ℝ) (hS : 0 < S) :
    deriv (fun J => Real.pi * J / (kerrMass S J * S)) J
      = (2 * Real.pi / S - 2 * (Real.pi * J / (kerrMass S J * S)) ^ 2)
        / (2 * kerrMass S J) := by
  have hM : kerrMass S J ≠ 0 := (Real.sqrt_pos.mpr (kerrU_pos S J hS)).ne'
  have hfun : (fun J => 2 * kerrMass S J * (Real.pi * J / (kerrMass S J * S)))
      =ᶠ[𝓝 J] fun J => 2 * Real.pi * J / S := by
    filter_upwards with x
    have hx : kerrMass S x ≠ 0 := (Real.sqrt_pos.mpr (kerrU_pos S x hS)).ne'
    have hMS : kerrMass S x * S ≠ 0 := mul_ne_zero hx hS.ne'
    have h := mul_div_cancel₀ (2 * Real.pi * x / S) hMS
    convert h using 1 <;> field_simp
  have hT : HasDerivAt (fun J => Real.pi * J / (kerrMass S J * S))
      (deriv (fun J => Real.pi * J / (kerrMass S J * S)) J) J := by
    apply DifferentiableAt.hasDerivAt
    unfold kerrMass
    have hkuJ : DifferentiableAt ℝ (fun J : ℝ => kerrU S J) J := by
      unfold kerrU
      exact (differentiableAt_const (c := S / (4 * Real.pi))).add
        (((differentiableAt_const (c := Real.pi)).mul (differentiableAt_pow 2)).div_const S)
    apply DifferentiableAt.div ((differentiableAt_const (c := Real.pi)).mul differentiableAt_id)
    · apply DifferentiableAt.mul
      · exact DifferentiableAt.sqrt hkuJ (kerrU_pos S J hS).ne'
      · exact differentiableAt_const (c := S)
    · exact mul_ne_zero (Real.sqrt_pos.mpr (kerrU_pos S J hS)).ne' hS.ne' 
  have h1 : HasDerivAt (fun J => 2 * kerrMass S J * (Real.pi * J / (kerrMass S J * S)))
      (2 * (Real.pi * J / (kerrMass S J * S)) * (Real.pi * J / (kerrMass S J * S))
        + 2 * kerrMass S J * deriv (fun J => Real.pi * J / (kerrMass S J * S)) J) J := by
    have h2M : HasDerivAt (fun J => 2 * kerrMass S J)
        (2 * (Real.pi * J / (kerrMass S J * S))) J := by
      have h := (kerrMass_deriv_J S J hS).const_mul 2
      simpa [mul_comm] using h
    have hmul := h2M.mul hT
    convert hmul using 1 <;> ring
  have h2 : HasDerivAt (fun J => 2 * Real.pi * J / S) (2 * Real.pi / S) J :=
    kerrU_deriv2_JJ S J
  have h3 : HasDerivAt (fun J => 2 * Real.pi * J / S)
      (2 * (Real.pi * J / (kerrMass S J * S)) * (Real.pi * J / (kerrMass S J * S))
        + 2 * kerrMass S J * deriv (fun J => Real.pi * J / (kerrMass S J * S)) J) J :=
    h1.congr_of_eventuallyEq hfun.symm
  have huniq := h3.unique h2
  field_simp [hM] at huniq ⊢
  linarith
open Filter in
/-- `M_SJ = (u_SJ - 2 M_S M_J)/(2M)`. -/
theorem kerrMass_mixed (S J : ℝ) (hS : 0 < S) :
    deriv (fun J => kerrTemperature S J) J
      = (-(2 * Real.pi * J / S ^ 2)
          - 2 * kerrTemperature S J * (Real.pi * J / (kerrMass S J * S)))
        / (2 * kerrMass S J) := by
  have hM : kerrMass S J ≠ 0 := (Real.sqrt_pos.mpr (kerrU_pos S J hS)).ne'
  have hfun : (fun J => 2 * kerrMass S J * kerrTemperature S J)
      =ᶠ[𝓝 J] fun J => 1 / (4 * Real.pi) - Real.pi * J ^ 2 / S ^ 2 := by
    filter_upwards with x
    exact two_mul_mass_mul_temp S x hS
  have hT : HasDerivAt (fun J => kerrTemperature S J)
      (deriv (fun J => kerrTemperature S J) J) J := by
    apply DifferentiableAt.hasDerivAt
    unfold kerrTemperature
    have hkuJ : DifferentiableAt ℝ (fun J : ℝ => kerrU S J) J := by
      unfold kerrU
      exact (differentiableAt_const (c := S / (4 * Real.pi))).add
        (((differentiableAt_const (c := Real.pi)).mul (differentiableAt_pow 2)).div_const S)
    have hnumJ : DifferentiableAt ℝ (fun J : ℝ => 1 / (4 * Real.pi) - Real.pi * J ^ 2 / S ^ 2) J :=
      (differentiableAt_const (c := 1 / (4 * Real.pi))).sub
        (((differentiableAt_const (c := Real.pi)).mul (differentiableAt_pow 2)).div_const (S ^ 2))
    apply DifferentiableAt.div hnumJ
    · exact DifferentiableAt.const_mul
        (DifferentiableAt.sqrt hkuJ (kerrU_pos S J hS).ne') 2
    · exact mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (kerrU_pos S J hS)).ne'
  have h1 : HasDerivAt (fun J => 2 * kerrMass S J * kerrTemperature S J)
      (2 * (Real.pi * J / (kerrMass S J * S)) * kerrTemperature S J
        + 2 * kerrMass S J * deriv (fun J => kerrTemperature S J) J) J := by
    have h2M : HasDerivAt (fun J => 2 * kerrMass S J)
        (2 * (Real.pi * J / (kerrMass S J * S))) J := by
      have h := (kerrMass_deriv_J S J hS).const_mul 2
      simpa [mul_comm] using h
    have hmul := h2M.mul hT
    convert hmul using 1 <;> ring
  have h2 : HasDerivAt (fun J => 1 / (4 * Real.pi) - Real.pi * J ^ 2 / S ^ 2)
      (-(2 * Real.pi * J / S ^ 2)) J := kerrU_deriv2_SJ S J
  have h3 : HasDerivAt (fun J => 1 / (4 * Real.pi) - Real.pi * J ^ 2 / S ^ 2)
      (2 * (Real.pi * J / (kerrMass S J * S)) * kerrTemperature S J
        + 2 * kerrMass S J * deriv (fun J => kerrTemperature S J) J) J :=
    h1.congr_of_eventuallyEq hfun.symm
  have huniq := h3.unique h2
  field_simp [hM] at huniq ⊢
  linarith
open Filter in
/-- **Hessian determinant of the Kerr horizon:** `M_SS M_JJ - M_SJ² = -π/(4S³)`.
The determinant is negative for every Kerr horizon, so its actual
thermodynamic charge in the `(T, Ω)` ensemble is `-1`. -/
theorem kerr_hessian_det (S J : ℝ) (hS : 0 < S) :
    deriv (fun S => kerrTemperature S J) S
      * deriv (fun J => Real.pi * J / (kerrMass S J * S)) J
      - (deriv (fun J => kerrTemperature S J) J) ^ 2
    = -Real.pi / (4 * S ^ 3) := by
  rw [kerrMass_second_S S J hS, kerrMass_second_J S J hS, kerrMass_mixed S J hS]
  set w := Real.sqrt (kerrU S J) with hwdef
  have hw2 : w ^ 2 = S / (4 * Real.pi) + Real.pi * J ^ 2 / S := by
    rw [hwdef, Real.sq_sqrt (le_of_lt (kerrU_pos S J hS))]
    rfl
  have hw : w ≠ 0 := by
    rw [hwdef]; exact (Real.sqrt_pos.mpr (kerrU_pos S J hS)).ne'
  have hM : kerrMass S J = w := by rw [kerrMass, hwdef]
  rw [hM]
  unfold kerrTemperature
  rw [← hwdef]
  have hw4 : w ^ 4 = (S / (4 * Real.pi) + Real.pi * J ^ 2 / S) ^ 2 := by
    rw [show w ^ 4 = (w ^ 2) ^ 2 by ring, hw2]
  have hw6 : w ^ 6 = (S / (4 * Real.pi) + Real.pi * J ^ 2 / S) ^ 3 := by
    rw [show w ^ 6 = (w ^ 2) ^ 3 by ring, hw2]
  field_simp [hw]
  rw [hw6, hw2]
  field_simp [hS.ne']
  ring
open Filter Topology
/-- The massless scalar Laplacian in Eddington-Finkelstein Vaidya coordinates,
for a spherically symmetric (s-wave) field:
`ds² = -f dv² + 2 dv dr + r² dΩ²`, so `√(-g) = r²` (angular factor omitted)
and `g^{vr}=g^{rv}=1`, `g^{rr}=f`. -/
noncomputable def efBox (f φ : ℝ → ℝ → ℝ) (v r : ℝ) : ℝ :=
  (1 / r ^ 2) *
    ( deriv (fun v => r ^ 2 * deriv (fun r => φ v r) r) v
      + deriv (fun r => r ^ 2 * deriv (fun v => φ v r) v) r
      + deriv (fun r => r ^ 2 * f v r * deriv (fun r => φ v r) r) r )
/-- Expanding the metric Laplacian gives the standard s-wave wave operator in
Eddington-Finkelstein coordinates. -/
theorem efBox_eq {f φ : ℝ → ℝ → ℝ} {v r : ℝ} (hr : r ≠ 0)
    (_hφv : DifferentiableAt ℝ (fun v => φ v r) v)
    (_hφr : DifferentiableAt ℝ (fun r => φ v r) r)
    (hφvr : DifferentiableAt ℝ (fun v => deriv (fun r => φ v r) r) v)
    (hφrv : DifferentiableAt ℝ (fun r => deriv (fun v => φ v r) v) r)
    (hφrr : DifferentiableAt ℝ (fun r => deriv (fun r => φ v r) r) r)
    (hf : DifferentiableAt ℝ (fun r => f v r) r)
    (hmix : deriv (fun v => deriv (fun r => φ v r) r) v
      = deriv (fun r => deriv (fun v => φ v r) v) r) :
    efBox f φ v r
      = 2 * deriv (fun v => deriv (fun r => φ v r) r) v
        + f v r * deriv (fun r => deriv (fun r => φ v r) r) r
        + (2 * f v r / r + deriv (fun r => f v r) r) * deriv (fun r => φ v r) r
        + (2 / r) * deriv (fun v => φ v r) v := by
  unfold efBox
  have h1 : deriv (fun v => r ^ 2 * deriv (fun r => φ v r) r) v
      = r ^ 2 * deriv (fun v => deriv (fun r => φ v r) r) v := by
    rw [deriv_const_mul _ hφvr]
  have h2 : deriv (fun r => r ^ 2 * deriv (fun v => φ v r) v) r
      = 2 * r * deriv (fun v => φ v r) v + r ^ 2 * deriv (fun r => deriv (fun v => φ v r) v) r := by
    change deriv ((fun r : ℝ => r ^ 2) * (fun r => deriv (fun v => φ v r) v)) r = _
    rw [deriv_mul (by fun_prop) hφrv]
    rw [show deriv (fun r : ℝ => r ^ 2) r = 2 * r by
      rw [show (fun r : ℝ => r ^ 2) = (fun r : ℝ => r) ^ 2 from rfl, deriv_pow (by fun_prop)]
      norm_num]
  have h3 : deriv (fun r => r ^ 2 * f v r * deriv (fun r => φ v r) r) r
      = (2 * r * f v r + r ^ 2 * deriv (fun r => f v r) r) * deriv (fun r => φ v r) r
        + r ^ 2 * f v r * deriv (fun r => deriv (fun r => φ v r) r) r := by
    have hinner : deriv (fun r : ℝ => r ^ 2 * f v r) r
        = 2 * r * f v r + r ^ 2 * deriv (fun r => f v r) r := by
      have h := deriv_mul (by fun_prop : DifferentiableAt ℝ (fun r : ℝ => r ^ 2) r) hf
      change deriv ((fun r : ℝ => r ^ 2) * (fun r => f v r)) r = _
      rw [h]
      rw [show deriv (fun r : ℝ => r ^ 2) r = 2 * r by
        rw [show (fun r : ℝ => r ^ 2) = (fun r : ℝ => r) ^ 2 from rfl, deriv_pow (by fun_prop)]
        norm_num]
    change deriv ((fun r : ℝ => r ^ 2 * f v r) * (fun r => deriv (fun r => φ v r) r)) r = _
    rw [deriv_mul (by fun_prop : DifferentiableAt ℝ (fun r : ℝ => r ^ 2 * f v r) r) hφrr]
    rw [hinner]
  rw [h1, h2, h3, hmix]
  field_simp [hr]
  ring_nf

open Filter Topology
noncomputable def dnBox (f r φ : ℝ → ℝ → ℝ) (u v : ℝ) : ℝ :=
  (1 / (f u v * (r u v) ^ 2)) *
    ( deriv (fun u => - (r u v) ^ 2 * deriv (fun v => φ u v) v) u
      + deriv (fun v => - (r u v) ^ 2 * deriv (fun u => φ u v) u) v )
end Wavetime
