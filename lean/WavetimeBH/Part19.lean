import WavetimeBH.Part18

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
noncomputable def dustF (x : ℝ) : ℝ := Real.sin x / x - Real.cos x
noncomputable def dustG (x : ℝ) : ℝ := Real.cos x / x + Real.sin x
theorem dustF_hasDerivAt {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt dustF (Real.cos x / x - Real.sin x / x ^ 2 + Real.sin x) x := by
  unfold dustF
  have h := ((Real.hasDerivAt_sin x).div (hasDerivAt_id x) hx).sub (Real.hasDerivAt_cos x)
  convert h using 1
  · funext y; rfl
  · simp only [id_eq]
    field_simp
    ring
theorem dustF'_hasDerivAt {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ => Real.cos y / y - Real.sin y / y ^ 2 + Real.sin y)
      (-Real.sin x / x - 2 * Real.cos x / x ^ 2 + 2 * Real.sin x / x ^ 3 + Real.cos x) x := by
  have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
  have h1 := (Real.hasDerivAt_cos x).div (hasDerivAt_id x) hx
  have h2 := (Real.hasDerivAt_sin x).div (hasDerivAt_pow 2 x) hx2
  have h3 := Real.hasDerivAt_sin x
  have h := (h1.sub h2).add h3
  convert h using 1
  · funext y; rfl
  · simp only [id_eq]
    field_simp
    ring
theorem dustF_ode {x : ℝ} (hx : x ≠ 0) :
    deriv (fun x => deriv dustF x) x + (1 - 2 / x ^ 2) * dustF x = 0 := by
  have h1 : deriv dustF x = Real.cos x / x - Real.sin x / x ^ 2 + Real.sin x :=
    (dustF_hasDerivAt hx).deriv
  have h1eq : (fun y => deriv dustF y) =ᶠ[𝓝 x]
      fun y => Real.cos y / y - Real.sin y / y ^ 2 + Real.sin y := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact (dustF_hasDerivAt hy).deriv
  rw [h1eq.deriv_eq, (dustF'_hasDerivAt hx).deriv]
  unfold dustF
  field_simp
  ring_nf
open Filter Topology
theorem dustG_hasDerivAt {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt dustG (-Real.sin x / x - Real.cos x / x ^ 2 + Real.cos x) x := by
  unfold dustG
  have h := ((Real.hasDerivAt_cos x).div (hasDerivAt_id x) hx).add (Real.hasDerivAt_sin x)
  convert h using 1
  · funext y; rfl
  · simp only [id_eq]
    field_simp
theorem dustG'_hasDerivAt {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ => -Real.sin y / y - Real.cos y / y ^ 2 + Real.cos y)
      (-Real.cos x / x + 2 * Real.sin x / x ^ 2 + 2 * Real.cos x / x ^ 3 - Real.sin x) x := by
  have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
  have h1 := (Real.hasDerivAt_sin x).div (hasDerivAt_id x) hx
  have h2 := (Real.hasDerivAt_cos x).div (hasDerivAt_pow 2 x) hx2
  have h3 := Real.hasDerivAt_cos x
  have h := (h1.neg.sub h2).add h3
  convert h using 1
  · funext y; simp
    ring
  · simp only [id_eq]
    field_simp
    ring
theorem dustG_ode {x : ℝ} (hx : x ≠ 0) :
    deriv (fun x => deriv dustG x) x + (1 - 2 / x ^ 2) * dustG x = 0 := by
  have h1 : deriv dustG x = -Real.sin x / x - Real.cos x / x ^ 2 + Real.cos x :=
    (dustG_hasDerivAt hx).deriv
  have h1eq : (fun y => deriv dustG y) =ᶠ[𝓝 x]
      fun y => -Real.sin y / y - Real.cos y / y ^ 2 + Real.cos y := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact (dustG_hasDerivAt hy).deriv
  rw [h1eq.deriv_eq, (dustG'_hasDerivAt hx).deriv]
  unfold dustG
  field_simp
  ring_nf
/-- The dust modes are a fundamental system: their Wronskian is `-1`. -/
theorem dust_wronskian {x : ℝ} (hx : x ≠ 0) :
    dustF x * deriv dustG x - dustG x * deriv dustF x = -1 := by
  rw [(dustF_hasDerivAt hx).deriv, (dustG_hasDerivAt hx).deriv]
  unfold dustF dustG
  field_simp
  ring_nf
  have htrig : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := Real.sin_sq_add_cos_sq x
  calc -(Real.sin x ^ 2 * x ^ 3) - x ^ 3 * Real.cos x ^ 2
      = -(x ^ 3 * (Real.sin x ^ 2 + Real.cos x ^ 2)) := by ring
    _ = -x ^ 3 := by rw [htrig]; ring
open Filter Topology
theorem dustF_second_deriv {x : ℝ} (hx : x ≠ 0) :
    deriv (fun x => deriv dustF x) x
      = -Real.sin x / x - 2 * Real.cos x / x ^ 2 + 2 * Real.sin x / x ^ 3 + Real.cos x := by
  have h1eq : (fun y => deriv dustF y) =ᶠ[𝓝 x]
      fun y => Real.cos y / y - Real.sin y / y ^ 2 + Real.sin y := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact (dustF_hasDerivAt hy).deriv
  rw [h1eq.deriv_eq, (dustF'_hasDerivAt hx).deriv]
theorem dustF_comp_ode {k η : ℝ} (hk : k ≠ 0) (hη : η ≠ 0) :
    deriv (fun η => deriv (fun η => dustF (k * η)) η) η
      + (k ^ 2 - 2 / η ^ 2) * dustF (k * η) = 0 := by
  have hx : k * η ≠ 0 := mul_ne_zero hk hη
  have h1eq : (fun y => deriv (fun η => dustF (k * η)) y) =ᶠ[𝓝 η]
      fun y => k * (Real.cos (k * y) / (k * y) - Real.sin (k * y) / (k * y) ^ 2
        + Real.sin (k * y)) := by
    filter_upwards [isOpen_ne.mem_nhds hη] with y hy
    have h := ((dustF_hasDerivAt (mul_ne_zero hk hy)).comp y ((hasDerivAt_id y).const_mul k)).deriv
    convert h using 1
    · simp [Function.comp_def]
    · ring
  rw [h1eq.deriv_eq]
  have h2 : HasDerivAt (fun y => k * (Real.cos (k * y) / (k * y) - Real.sin (k * y) / (k * y) ^ 2
        + Real.sin (k * y)))
      (k * (k * (-Real.sin (k * η) / (k * η) - 2 * Real.cos (k * η) / (k * η) ^ 2
        + 2 * Real.sin (k * η) / (k * η) ^ 3 + Real.cos (k * η)))) η := by
    have h := ((dustF'_hasDerivAt hx).comp η ((hasDerivAt_id η).const_mul k)).const_mul k
    convert h using 1
    · funext y; simp
    · ring
  rw [h2.deriv]
  have hode := dustF_ode hx
  rw [dustF_second_deriv hx] at hode
  unfold dustF at hode ⊢
  have hcoef : k ^ 2 - 2 / η ^ 2 = k ^ 2 * (1 - 2 / (k * η) ^ 2) := by
    field_simp
  rw [hcoef]
  nlinarith [hode]
open Filter Topology
theorem dustG_second_deriv {x : ℝ} (hx : x ≠ 0) :
    deriv (fun x => deriv dustG x) x
      = -Real.cos x / x + 2 * Real.sin x / x ^ 2 + 2 * Real.cos x / x ^ 3 - Real.sin x := by
  have h1eq : (fun y => deriv dustG y) =ᶠ[𝓝 x]
      fun y => -Real.sin y / y - Real.cos y / y ^ 2 + Real.cos y := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact (dustG_hasDerivAt hy).deriv
  rw [h1eq.deriv_eq, (dustG'_hasDerivAt hx).deriv]
theorem dustG_comp_ode {k η : ℝ} (hk : k ≠ 0) (hη : η ≠ 0) :
    deriv (fun η => deriv (fun η => dustG (k * η)) η) η
      + (k ^ 2 - 2 / η ^ 2) * dustG (k * η) = 0 := by
  have hx : k * η ≠ 0 := mul_ne_zero hk hη
  have h1eq : (fun y => deriv (fun η => dustG (k * η)) y) =ᶠ[𝓝 η]
      fun y => k * (-Real.sin (k * y) / (k * y) - Real.cos (k * y) / (k * y) ^ 2
        + Real.cos (k * y)) := by
    filter_upwards [isOpen_ne.mem_nhds hη] with y hy
    have h := ((dustG_hasDerivAt (mul_ne_zero hk hy)).comp y ((hasDerivAt_id y).const_mul k)).deriv
    have hfun : (fun η => dustG (k * η)) = dustG ∘ HMul.hMul k := rfl
    rw [hfun, h]
    ring
  rw [h1eq.deriv_eq]
  have h2 : HasDerivAt (fun y => k * (-Real.sin (k * y) / (k * y) - Real.cos (k * y) / (k * y) ^ 2
        + Real.cos (k * y)))
      (k * (k * (-Real.cos (k * η) / (k * η) + 2 * Real.sin (k * η) / (k * η) ^ 2
        + 2 * Real.cos (k * η) / (k * η) ^ 3 - Real.sin (k * η)))) η := by
    have h := ((dustG'_hasDerivAt hx).comp η ((hasDerivAt_id η).const_mul k)).const_mul k
    convert h using 1
    · funext y; simp
    · ring
  rw [h2.deriv]
  have hode := dustG_ode hx
  rw [dustG_second_deriv hx] at hode
  unfold dustG at hode ⊢
  have hcoef : k ^ 2 - 2 / η ^ 2 = k ^ 2 * (1 - 2 / (k * η) ^ 2) := by
    field_simp
  rw [hcoef]
  nlinarith [hode]
/-- The two dust modes are linearly independent: the Wronskian is nonzero. -/
theorem dust_modes_linear_independent {A B : ℝ}
    (h : ∀ x : ℝ, x ≠ 0 → A * dustF x + B * dustG x = 0) : A = 0 ∧ B = 0 := by
  have hx : (1 : ℝ) ≠ 0 := one_ne_zero
  have h1 : A * dustF 1 + B * dustG 1 = 0 := h 1 hx
  have heq : (fun x : ℝ => A * dustF x + B * dustG x) =ᶠ[𝓝 (1:ℝ)] fun _ => 0 := by
    filter_upwards [isOpen_ne.mem_nhds hx] with x hx'
    exact h x hx'
  have hder := heq.deriv_eq
  have hder0 : deriv (fun x : ℝ => A * dustF x + B * dustG x) 1 = 0 := by
    rw [hder]
    simp
  have h2 : A * deriv dustF 1 + B * deriv dustG 1 = 0 := by
    rw [← hder0]
    have hd1 : DifferentiableAt ℝ dustF 1 := (dustF_hasDerivAt hx).differentiableAt
    have hd2 : DifferentiableAt ℝ dustG 1 := (dustG_hasDerivAt hx).differentiableAt
    rw [show (fun x : ℝ => A * dustF x + B * dustG x)
        = (fun x => A * dustF x) + (fun x => B * dustG x) from rfl]
    rw [deriv_add]
    · rw [deriv_const_mul _ hd1, deriv_const_mul _ hd2]
    · exact hd1.const_mul A
    · exact hd2.const_mul B
  have hdet := dust_wronskian hx
  constructor
  · have hcomb : A * (dustF 1 * deriv dustG 1 - dustG 1 * deriv dustF 1) = 0 := by
      linear_combination (deriv dustG 1) * h1 - (dustG 1) * h2
    rw [hdet] at hcomb
    linarith
  · have hcomb : B * (dustG 1 * deriv dustF 1 - dustF 1 * deriv dustG 1) = 0 := by
      linear_combination (deriv dustF 1) * h1 - (dustF 1) * h2
    have hdet' : dustG 1 * deriv dustF 1 - dustF 1 * deriv dustG 1 = 1 := by linarith
    rw [hdet'] at hcomb
    linarith
open Filter Topology
/-- Four Cartesian normal coordinates around a point. -/
abbrev NormalCoord : Type := Fin 4 → ℝ
/-- Coordinate pderiv derivative along the `i`-th axis,
`∂ᵢ f(x) = d/dt f(x + t eᵢ)|₀`. -/
noncomputable def pderiv (f : NormalCoord → ℝ) (i : Fin 4) (x : NormalCoord) : ℝ :=
  deriv (fun t : ℝ => f (x + t • Pi.single i 1)) 0
/-- Directional derivative along the radial normal-coordinate field `x`:
`x·∇f = ∑ᵢ xᵢ ∂ᵢf`. This is `∇σ·∇f` since `∇σ = x`. -/
noncomputable def radialDir (f : NormalCoord → ℝ) (x : NormalCoord) : ℝ :=
  ∑ i, x i * pderiv f i x
/-- Coordinate divergence `∑ᵢ ∂ᵢ Wⁱ`. -/
noncomputable def coordDiv (W : NormalCoord → NormalCoord) (x : NormalCoord) : ℝ :=
  ∑ i, pderiv (fun y => W y i) i x
/-- Covariant divergence with volume element `h = √g`:
`(1/h) ∂ᵢ(h Wⁱ)`. -/
noncomputable def covDiv (h : NormalCoord → ℝ) (W : NormalCoord → NormalCoord)
    (x : NormalCoord) : ℝ :=
  (1 / h x) * coordDiv (fun y => h y • W y) x
end Wavetime
