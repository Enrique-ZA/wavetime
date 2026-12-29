import WavetimeBH.Part08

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
/-- Exact decomposition of the non-log singular part of `□(U/σ + V log σ)`:
`σ² (D/σ - 2C/σ² - BU/σ² + 4U/σ² + 2E/σ + (B-2)V/σ)
  = σ (D + 2E + (B-2)V) - (2C + (B-4)U)`. -/
theorem hadamard4_poleDecomposition (B C D E U V s : ℝ) (hs : s ≠ 0) :
    s ^ 2 * (D / s - 2 * C / s ^ 2 - B * U / s ^ 2 + 4 * U / s ^ 2
        + 2 * E / s + (B - 2) * V / s)
      = s * hadamard4SinglePole B D E V - hadamard4DoublePole B C U := by
  unfold hadamard4SinglePole hadamard4DoublePole
  field_simp
  ring
/-- The U transport equation kills the double pole. -/
theorem hadamard4_doublePole_cancel {B C U : ℝ}
    (hU : hadamard4DoublePole B C U = 0) (D E V s : ℝ) (hs : s ≠ 0) :
    s ^ 2 * (D / s - 2 * C / s ^ 2 - B * U / s ^ 2 + 4 * U / s ^ 2
        + 2 * E / s + (B - 2) * V / s) = s * hadamard4SinglePole B D E V := by
  rw [hadamard4_poleDecomposition B C D E U V s hs, hU, sub_zero]
/-- The U transport equation and the V recursion kill both poles. -/
theorem hadamard4_singlePole_cancel {B C D E U V : ℝ}
    (hU : hadamard4DoublePole B C U = 0) (hV : hadamard4SinglePole B D E V = 0)
    (s : ℝ) (hs : s ≠ 0) :
    s ^ 2 * (D / s - 2 * C / s ^ 2 - B * U / s ^ 2 + 4 * U / s ^ 2
        + 2 * E / s + (B - 2) * V / s) = 0 := by
  rw [hadamard4_poleDecomposition B C D E U V s hs, hU, hV]
  ring
/-- At coincidence (`□σ = 4`, `∇σ·∇V = 0`), the V recursion fixes the
coincidence value of `V`: `V = -□U/2`. -/
theorem hadamard4_V_coincidence {D V : ℝ} (h : hadamard4SinglePole 4 D 0 V = 0) :
    V = -D / 2 := by
  unfold hadamard4SinglePole at h
  norm_num at h
  linarith

/-! ## The flat 4D model -/
/-- Radial flat coordinate in 4D: `σ = (r² - t²)/2`. -/
noncomputable def sigma4 (t r : ℝ) : ℝ := (r ^ 2 - t ^ 2) / 2
/-- The 4D flat radial wave operator: `□f = -(∂_t)² f + (∂_r)² f + (2/r) ∂_r f`. -/
noncomputable def box4Radial (f : ℝ → ℝ) (t r : ℝ) : ℝ :=
  - deriv (fun t => deriv (fun t => f (sigma4 t r)) t) t
    + deriv (fun r => deriv (fun r => f (sigma4 t r)) r) r
    + (2 / r) * deriv (fun r => f (sigma4 t r)) r
/-- The reduced 4D operator on functions of `σ`: `2σ F'' + 4 F'`. -/
noncomputable def box4Flat (F : ℝ → ℝ) (s : ℝ) : ℝ :=
  2 * s * deriv (deriv F) s + 4 * deriv F s
theorem sigma4_deriv_t (t r : ℝ) : deriv (fun t => sigma4 t r) t = -t := by
  have h : (fun t : ℝ => sigma4 t r) = fun t => r ^ 2 / 2 - (1 / 2) * t ^ 2 := by
    funext t; unfold sigma4; ring
  rw [h, deriv_const_sub, deriv_const_mul (1 / 2) (by fun_prop), deriv_pow_field]
  ring
theorem sigma4_deriv_r (t r : ℝ) : deriv (fun r => sigma4 t r) r = r := by
  have h : (fun r : ℝ => sigma4 t r) = fun r => (1 / 2) * r ^ 2 - t ^ 2 / 2 := by
    funext r; unfold sigma4; ring
  rw [h, deriv_sub_const, deriv_const_mul (1 / 2) (by fun_prop), deriv_pow_field]
  ring
theorem sigma4_deriv2_t (t r : ℝ) : deriv (fun t => deriv (fun t => sigma4 t r) t) t = -1 := by
  have h : (fun t => deriv (fun t => sigma4 t r) t) = fun t => -t := by
    funext t; rw [sigma4_deriv_t]
  rw [h]
  simp
theorem sigma4_deriv2_r (t r : ℝ) : deriv (fun r => deriv (fun r => sigma4 t r) r) r = 1 := by
  have h : (fun r => deriv (fun r => sigma4 t r) r) = fun r => r := by
    funext r; rw [sigma4_deriv_r]
  rw [h]
  simp
theorem sigma4_gradSq (t r : ℝ) :
    -(deriv (fun t => sigma4 t r) t) ^ 2 + (deriv (fun r => sigma4 t r) r) ^ 2
      = 2 * sigma4 t r := by
  rw [sigma4_deriv_t, sigma4_deriv_r]
  unfold sigma4
  ring
theorem box4Radial_sigma4 (t r : ℝ) (hr : r ≠ 0) :
    box4Radial (fun s => s) t r = 4 := by
  unfold box4Radial
  rw [sigma4_deriv2_t, sigma4_deriv2_r, sigma4_deriv_r]
  field_simp
  ring
theorem box4Radial_comp {F : ℝ → ℝ} (hF : ∀ s, DifferentiableAt ℝ F s)
    (hF' : ∀ s, DifferentiableAt ℝ (deriv F) s) (t r : ℝ) (hr : r ≠ 0) :
    box4Radial F t r = box4Flat F (sigma4 t r) := by
  unfold box4Radial box4Flat
  have hσt : ∀ t, DifferentiableAt ℝ (fun x => sigma4 x r) t := by
    intro t; unfold sigma4; fun_prop
  have hσr : ∀ r, DifferentiableAt ℝ (fun x => sigma4 t x) r := by
    intro r; unfold sigma4; fun_prop
  have h1t : ∀ t, deriv (fun t => F (sigma4 t r)) t = deriv F (sigma4 t r) * (-t) := by
    intro t
    rw [show (fun t => F (sigma4 t r)) = F ∘ (fun x => sigma4 x r) from rfl]
    rw [deriv_comp t (hF _) (hσt t), sigma4_deriv_t]
  have h1r : ∀ r, deriv (fun r => F (sigma4 t r)) r = deriv F (sigma4 t r) * r := by
    intro r
    rw [show (fun r => F (sigma4 t r)) = F ∘ (fun x => sigma4 t x) from rfl]
    rw [deriv_comp r (hF _) (hσr r), sigma4_deriv_r]
  have h2t : deriv (fun t => deriv (fun t => F (sigma4 t r)) t) t
      = deriv (deriv F) (sigma4 t r) * t ^ 2 - deriv F (sigma4 t r) := by
    rw [show (fun t => deriv (fun t => F (sigma4 t r)) t)
        = fun t => deriv F (sigma4 t r) * (-t) by funext t; exact h1t t]
    change deriv ((fun t => deriv F (sigma4 t r)) * (fun t => -t)) t = _
    rw [deriv_mul]
    · rw [show (fun t => deriv F (sigma4 t r)) = deriv F ∘ (fun t => sigma4 t r) from rfl]
      rw [deriv_comp t (hF' _) (hσt t), sigma4_deriv_t]
      rw [deriv_neg]
      ring
    · exact (hF' _).comp t (hσt t)
    · fun_prop
  have h2r : deriv (fun r => deriv (fun r => F (sigma4 t r)) r) r
      = deriv (deriv F) (sigma4 t r) * r ^ 2 + deriv F (sigma4 t r) := by
    rw [show (fun r => deriv (fun r => F (sigma4 t r)) r)
        = fun r => deriv F (sigma4 t r) * r by funext r; exact h1r r]
    change deriv ((fun r => deriv F (sigma4 t r)) * (fun r => r)) r = _
    rw [deriv_mul]
    · rw [show (fun r => deriv F (sigma4 t r)) = deriv F ∘ (fun r => sigma4 t r) from rfl]
      rw [deriv_comp r (hF' _) (hσr r), sigma4_deriv_r]
      rw [deriv_id'']
      ring
    · exact (hF' _).comp r (hσr r)
    · fun_prop
  rw [h2t, h2r, h1r r]
  have h2r' : (2 / r) * (deriv F (sigma4 t r) * r) = 2 * deriv F (sigma4 t r) := by
    field_simp
  rw [h2r']
  unfold sigma4
  ring
theorem box4Flat_const_div (c s : ℝ) (hs : s ≠ 0) : box4Flat (fun s => c / s) s = 0 := by
  unfold box4Flat
  have h1 : deriv (fun s : ℝ => c / s) s = -c / s ^ 2 := by
    rw [show (fun s : ℝ => c / s) = fun s => c * s⁻¹ by funext s; rw [div_eq_mul_inv]]
    rw [deriv_const_mul c (differentiableAt_inv hs), deriv_inv]
    field_simp
  have h2 : deriv (fun s : ℝ => deriv (fun s => c / s) s) s = 2 * c / s ^ 3 := by
    have heq : (fun x => deriv (fun s => c / s) x) =ᶠ[𝓝 s] fun x => -c / x ^ 2 := by
      filter_upwards [(isOpen_ne (x := (0 : ℝ))).mem_nhds hs] with x hx
      rw [show (fun s : ℝ => c / s) = fun s => c * s⁻¹ by funext s; rw [div_eq_mul_inv]]
      rw [deriv_const_mul c (differentiableAt_inv hx), deriv_inv]
      field_simp
    rw [heq.deriv_eq]
    rw [show (fun x : ℝ => -c / x ^ 2) = fun x => (-c) * (x ^ 2)⁻¹ by
      funext x; rw [div_eq_mul_inv]]
    have hd : DifferentiableAt ℝ (fun x : ℝ => (x ^ 2)⁻¹) s := by
      apply DifferentiableAt.inv
      · exact differentiableAt_pow 2
      · exact pow_ne_zero 2 hs
    rw [deriv_const_mul (-c) hd]
    rw [show (fun x : ℝ => (x ^ 2)⁻¹) = (fun y => y⁻¹) ∘ (fun x => x ^ 2) from rfl]
    rw [deriv_comp (h := fun x : ℝ => x ^ 2) s (differentiableAt_inv (pow_ne_zero 2 hs))
      (by fun_prop), deriv_inv, deriv_pow_field]
    field_simp
    ring
  rw [h1, h2]
  field_simp
  ring
theorem box4Flat_log (s : ℝ) (hs : s ≠ 0) : box4Flat Real.log s = 2 / s := by
  unfold box4Flat
  have h1 : deriv Real.log s = s⁻¹ := Real.deriv_log s
  have h2 : deriv (deriv Real.log) s = -(s ^ 2)⁻¹ := by
    rw [show deriv Real.log = fun s => s⁻¹ by funext s; exact Real.deriv_log s]
    exact deriv_inv
  rw [h1, h2]
  field_simp
  ring
theorem box4Flat_const_log (V s : ℝ) (hs : s ≠ 0) :
    box4Flat (fun s => V * Real.log s) s = 2 * V / s := by
  unfold box4Flat
  have h1 : deriv (fun s : ℝ => V * Real.log s) s = V * s⁻¹ := by
    rw [deriv_const_mul V (Real.differentiableAt_log hs), Real.deriv_log]
  have h2 : deriv (fun s : ℝ => deriv (fun s => V * Real.log s) s) s
      = -V * (s ^ 2)⁻¹ := by
    have heq : (fun x => deriv (fun s => V * Real.log s) x) =ᶠ[𝓝 s] fun x => V * x⁻¹ := by
      filter_upwards [(isOpen_ne (x := (0 : ℝ))).mem_nhds hs] with x hx
      rw [deriv_const_mul V (Real.differentiableAt_log hx), Real.deriv_log]
    rw [heq.deriv_eq]
    rw [deriv_const_mul V (differentiableAt_inv hs), deriv_inv]
    ring
  rw [h1, h2]
  field_simp
  ring
theorem box4Flat_const_log_ne (V s : ℝ) (hV : V ≠ 0) (hs : s ≠ 0) :
    box4Flat (fun s => V * Real.log s) s ≠ 0 := by
  rw [box4Flat_const_log V s hs]
  exact div_ne_zero (mul_ne_zero (by norm_num) hV) hs
theorem box4Flat_one_div_add_log (V s : ℝ) (hs : s ≠ 0) :
    box4Flat (fun s => 1 / s + V * Real.log s) s = 2 * V / s := by
  unfold box4Flat
  have h1 : ∀ x, x ≠ 0 →
      deriv (fun s : ℝ => 1 / s + V * Real.log s) x = -(x ^ 2)⁻¹ + V * x⁻¹ := by
    intro x hx
    rw [show (fun s : ℝ => 1 / s + V * Real.log s)
        = (fun s => 1 / s) + (fun s => V * Real.log s) by funext s; rfl]
    rw [deriv_add]
    · rw [show (fun s : ℝ => 1 / s) = fun s => s⁻¹ by funext; rw [one_div], deriv_inv]
      rw [deriv_const_mul V (Real.differentiableAt_log hx), Real.deriv_log]
    · rw [show (fun s : ℝ => 1 / s) = fun s => s⁻¹ by funext; rw [one_div]]
      exact differentiableAt_inv hx
    · exact (Real.differentiableAt_log hx).const_mul V
  have heq : (fun x => deriv (fun s => 1 / s + V * Real.log s) x)
      =ᶠ[𝓝 s] fun x => -(x ^ 2)⁻¹ + V * x⁻¹ := by
    filter_upwards [(isOpen_ne (x := (0 : ℝ))).mem_nhds hs] with x hx
    exact h1 x hx
  have h2 : deriv (fun s : ℝ => deriv (fun s => 1 / s + V * Real.log s) s) s
      = 2 * (s ^ 3)⁻¹ - V * (s ^ 2)⁻¹ := by
    rw [heq.deriv_eq]
    have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * s) s := by
      simpa using hasDerivAt_pow 2 s
    have hcomp : HasDerivAt (fun x : ℝ => (x ^ 2)⁻¹) (-((s ^ 2) ^ 2)⁻¹ * (2 * s)) s := by
      have h1 : HasDerivAt (fun y : ℝ => y⁻¹) (-((s ^ 2) ^ 2)⁻¹) (s ^ 2) :=
        hasDerivAt_inv (pow_ne_zero 2 hs)
      simpa [Function.comp_def] using h1.comp (h := fun x : ℝ => x ^ 2) s hsq
    have hV : HasDerivAt (fun x : ℝ => V * x⁻¹) (V * -(s ^ 2)⁻¹) s :=
      (hasDerivAt_inv hs).const_mul V
    have hsum : HasDerivAt (fun x : ℝ => -(x ^ 2)⁻¹ + V * x⁻¹)
        (-(-((s ^ 2) ^ 2)⁻¹ * (2 * s)) + V * -(s ^ 2)⁻¹) s := hcomp.neg.add hV
    rw [hsum.deriv]
    field_simp
    ring
  rw [h1 s hs, h2]
  field_simp
  ring
noncomputable def box4FlatP (P : ℝ) (F : ℝ → ℝ) (s : ℝ) : ℝ := box4Flat F s + P * F s
end Wavetime
