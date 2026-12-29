import WavetimeBH.Part21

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
/-- `η²` solves the `k=0` homogeneous-dust equation `χ'' - (2/η²)χ = 0`. -/
theorem euler_eta_sq_dust_k0 {η : ℝ} (hη : η ≠ 0) :
    deriv (fun η => deriv (fun η => η ^ 2) η) η - (2 / η ^ 2) * η ^ 2 = 0 := by
  have h1 : deriv (fun η : ℝ => η ^ 2) = fun η => 2 * η := by
    funext y
    rw [show (fun η : ℝ => η ^ 2) = (fun η : ℝ => η) ^ 2 from rfl, deriv_pow (by fun_prop)]
    norm_num
  rw [h1]
  have h2 : deriv (fun η : ℝ => 2 * η) = fun _ => 2 := by
    funext y
    rw [deriv_const_mul 2 (by fun_prop)]
    simp
  rw [h2]
  field_simp
  ring
/-- `η⁻¹` solves the `k=0` homogeneous-dust equation `χ'' - (2/η²)χ = 0`. -/
theorem euler_eta_inv_dust_k0 {η : ℝ} (hη : η ≠ 0) :
    deriv (fun η => deriv (fun η => η⁻¹) η) η - (2 / η ^ 2) * η⁻¹ = 0 := by
  have h1 : deriv (fun η : ℝ => η⁻¹) = fun η => -(η ^ 2)⁻¹ := by
    funext y; exact deriv_inv
  rw [h1]
  have h2 : deriv (fun η : ℝ => -(η ^ 2)⁻¹) η = 2 * η * (η ^ 2)⁻¹ ^ 2 := by
    have hsq : HasDerivAt (fun η : ℝ => η ^ 2) (2 * η) η := by
      have h := (hasDerivAt_id η).pow 2
      convert h using 1
      · funext z; rfl
      · simp
    have hinv := hsq.inv (pow_ne_zero 2 hη)
    have hneg := hinv.neg
    convert hneg.deriv using 1
    field_simp
  rw [h2]
  field_simp
  ring
/-- `∂u/∂S = 1/(4π) - πJ²/S²`. -/
theorem kerrU_deriv_S (S J : ℝ) (hS : 0 < S) :
    HasDerivAt (fun S => kerrU S J) (1 / (4 * Real.pi) - Real.pi * J ^ 2 / S ^ 2) S := by
  have h1 : HasDerivAt (fun S : ℝ => S / (4 * Real.pi)) (1 / (4 * Real.pi)) S := by
    simpa using (hasDerivAt_id S).div_const (4 * Real.pi)
  have h2 : HasDerivAt ((fun _ : ℝ => Real.pi * J ^ 2) / id)
      (-(Real.pi * J ^ 2) / S ^ 2) S := by
    have h := (hasDerivAt_const S (Real.pi * J ^ 2)).div (hasDerivAt_id S) hS.ne'
    convert h using 1 <;> (try funext x) <;> (try simp only [id_eq]) <;> norm_num <;> ring
  have hfun : (fun S : ℝ => kerrU S J)
      = (fun S => S / (4 * Real.pi)) + ((fun _ => Real.pi * J ^ 2) / id) := by
    funext x
    simp only [kerrU, Pi.add_apply, Pi.div_apply, id_eq]
  rw [hfun]
  have h := h1.add h2
  convert h using 1 <;> (try funext x) <;> (try simp only [id_eq]) <;> norm_num <;> ring
/-- `∂u/∂J = 2πJ/S`. -/
theorem kerrU_deriv_J (S J : ℝ) :
    HasDerivAt (fun J => kerrU S J) (2 * Real.pi * J / S) J := by
  have h1 : HasDerivAt (fun _ : ℝ => S / (4 * Real.pi)) 0 J := hasDerivAt_const J _
  have h2 : HasDerivAt (fun J : ℝ => Real.pi * J ^ 2 / S) (Real.pi * (2 * J) / S) J := by
    have h := ((hasDerivAt_pow 2 J).const_mul Real.pi).div_const S
    convert h using 1 <;> (try funext x) <;> (try simp only [id_eq]) <;> norm_num <;> ring
  have hfun : (fun J : ℝ => kerrU S J)
      = (fun _ => S / (4 * Real.pi)) + fun J => Real.pi * J ^ 2 / S := by
    funext x
    simp [kerrU]
  rw [hfun]
  have h := h1.add h2
  convert h using 1 <;> (try funext x) <;> (try simp only [id_eq]) <;> norm_num <;> ring
/-- `∂²u/∂S² = 2πJ²/S³`. -/
theorem kerrU_deriv2_SS (S J : ℝ) (hS : 0 < S) :
    HasDerivAt (fun S => 1 / (4 * Real.pi) - Real.pi * J ^ 2 / S ^ 2)
      (2 * Real.pi * J ^ 2 / S ^ 3) S := by
  have h1 : HasDerivAt (fun _ : ℝ => 1 / (4 * Real.pi)) 0 S := hasDerivAt_const S _
  have h2 : HasDerivAt (fun S : ℝ => Real.pi * J ^ 2 / S ^ 2)
      (-(2 * Real.pi * J ^ 2 / S ^ 3)) S := by
    have hsq : HasDerivAt (fun S : ℝ => S ^ 2) (2 * S) S := by
      simpa using (hasDerivAt_pow 2 S)
    have hinv := hsq.inv (by positivity : S ^ 2 ≠ 0)
    have hmul := hinv.const_mul (Real.pi * J ^ 2)
    have hval : Real.pi * J ^ 2 * (-(2 * S) / (S ^ 2) ^ 2)
        = -(2 * Real.pi * J ^ 2 / S ^ 3) := by
      field_simp
    rw [hval] at hmul
    convert hmul using 1
    funext x
    simp only [Pi.inv_apply]
    ring
  have h := h1.sub h2
  convert h using 1 <;> (try funext x) <;> (try simp only [id_eq]) <;> norm_num <;> ring
/-- `∂²u/∂J² = 2π/S`. -/
theorem kerrU_deriv2_JJ (S J : ℝ) :
    HasDerivAt (fun J => 2 * Real.pi * J / S) (2 * Real.pi / S) J := by
  have h := (hasDerivAt_const J (2 * Real.pi / S)).mul (hasDerivAt_id J)
  have hfun : (fun J : ℝ => 2 * Real.pi * J / S) = (fun _ => 2 * Real.pi / S) * id := by
    funext x
    simp only [Pi.mul_apply, id_eq]
    ring
  rw [hfun]
  simpa using h
/-- `∂²u/∂S∂J = -2πJ/S²`. -/
theorem kerrU_deriv2_SJ (S J : ℝ) :
    HasDerivAt (fun J => 1 / (4 * Real.pi) - Real.pi * J ^ 2 / S ^ 2)
      (-(2 * Real.pi * J / S ^ 2)) J := by
  have h1 : HasDerivAt (fun _ : ℝ => 1 / (4 * Real.pi)) 0 J := hasDerivAt_const J _
  have h2 : HasDerivAt (fun J : ℝ => Real.pi * J ^ 2 / S ^ 2)
      (Real.pi * (2 * J) / S ^ 2) J := by
    have h := ((hasDerivAt_pow 2 J).const_mul Real.pi).div_const (S ^ 2)
    convert h using 1 <;> (try funext x) <;> (try simp only [id_eq]) <;> norm_num <;> ring
  have h := h1.sub h2
  convert h using 1 <;> (try funext x) <;> (try simp only [id_eq]) <;> norm_num <;> ring
/-- `∂M/∂J = πJ/(MS)`. -/
theorem kerrMass_deriv_J (S J : ℝ) (hS : 0 < S) :
    HasDerivAt (fun J => kerrMass S J) (Real.pi * J / (kerrMass S J * S)) J := by
  have hu := kerrU_deriv_J S J
  have hpos : kerrU S J ≠ 0 := (kerrU_pos S J hS).ne'
  have hs := hu.sqrt hpos
  unfold kerrMass
  convert hs using 1 <;> (try funext x) <;> (try simp only [id_eq]) <;> norm_num <;> ring
open scoped Topology
/-- `2 M M_S = u_S`. -/
theorem two_mul_mass_mul_temp (S J : ℝ) (hS : 0 < S) :
    2 * kerrMass S J * kerrTemperature S J
      = 1 / (4 * Real.pi) - Real.pi * J ^ 2 / S ^ 2 := by
  unfold kerrMass kerrTemperature
  have h2u : 2 * Real.sqrt (kerrU S J) ≠ 0 := by
    have := Real.sqrt_pos.mpr (kerrU_pos S J hS)
    positivity
  have h := mul_div_cancel₀ (1 / (4 * Real.pi) - Real.pi * J ^ 2 / S ^ 2) h2u
  convert h using 1
theorem kerrTemperature_differentiable (S J : ℝ) (hS : 0 < S) :
    DifferentiableAt ℝ (fun S => kerrTemperature S J) S := by
  have hS2 : S ^ 2 ≠ 0 := by positivity
  have hku : DifferentiableAt ℝ (fun S => kerrU S J) S := by
    unfold kerrU
    have h1 : DifferentiableAt ℝ (fun S : ℝ => S / (4 * Real.pi)) S :=
      differentiableAt_id.div_const (4 * Real.pi)
    have h2 : DifferentiableAt ℝ (fun S : ℝ => Real.pi * J ^ 2 / S) S :=
      (differentiableAt_const (x := S) (c := Real.pi * J ^ 2)).div differentiableAt_id hS.ne'
    exact h1.add h2
  have h2u : 2 * Real.sqrt (kerrU S J) ≠ 0 := by
    have := Real.sqrt_pos.mpr (kerrU_pos S J hS)
    positivity
  unfold kerrTemperature
  apply DifferentiableAt.div
  · have h1 : DifferentiableAt ℝ (fun _ : ℝ => 1 / (4 * Real.pi)) S :=
      differentiableAt_const (x := S) (c := 1 / (4 * Real.pi))
    have h2 : DifferentiableAt ℝ (fun S : ℝ => Real.pi * J ^ 2 / S ^ 2) S :=
      (differentiableAt_const (x := S) (c := Real.pi * J ^ 2)).div (differentiableAt_pow 2) hS2
    exact h1.sub h2
  · exact DifferentiableAt.const_mul (DifferentiableAt.sqrt hku (kerrU_pos S J hS).ne') 2
  · exact h2u
open Filter in
/-- `M_SS = (u_SS - 2 M_S²)/(2M)`, from differentiating `2 M M_S = u_S`. -/
theorem kerrMass_second_S (S J : ℝ) (hS : 0 < S) :
    deriv (fun S => kerrTemperature S J) S
      = (2 * Real.pi * J ^ 2 / S ^ 3 - 2 * kerrTemperature S J ^ 2)
        / (2 * kerrMass S J) := by
  have hM : kerrMass S J ≠ 0 := (Real.sqrt_pos.mpr (kerrU_pos S J hS)).ne'
  have hfun : (fun S => 2 * kerrMass S J * kerrTemperature S J)
      =ᶠ[𝓝 S] fun S => 1 / (4 * Real.pi) - Real.pi * J ^ 2 / S ^ 2 := by
    filter_upwards [Ioi_mem_nhds hS] with x hx
    exact two_mul_mass_mul_temp x J hx
  have hT : HasDerivAt (fun S => kerrTemperature S J)
      (deriv (fun S => kerrTemperature S J) S) S :=
    (kerrTemperature_differentiable S J hS).hasDerivAt
  have h1 : HasDerivAt (fun S => 2 * kerrMass S J * kerrTemperature S J)
      (2 * kerrTemperature S J * kerrTemperature S J
        + 2 * kerrMass S J * deriv (fun S => kerrTemperature S J) S) S := by
    have h2M : HasDerivAt (fun S => 2 * kerrMass S J) (2 * kerrTemperature S J) S := by
      have h := (kerrMass_deriv_S S J hS).const_mul 2
      simpa [mul_comm] using h
    have hmul := h2M.mul hT
    convert hmul using 1
  have h2 : HasDerivAt (fun S => 1 / (4 * Real.pi) - Real.pi * J ^ 2 / S ^ 2)
      (2 * Real.pi * J ^ 2 / S ^ 3) S := kerrU_deriv2_SS S J hS
  have h3 : HasDerivAt (fun S => 1 / (4 * Real.pi) - Real.pi * J ^ 2 / S ^ 2)
      (2 * kerrTemperature S J * kerrTemperature S J
        + 2 * kerrMass S J * deriv (fun S => kerrTemperature S J) S) S :=
    h1.congr_of_eventuallyEq hfun.symm
  have huniq := h3.unique h2
  field_simp [hM] at huniq ⊢
  linarith
end Wavetime
