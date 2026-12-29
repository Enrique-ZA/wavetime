import WavetimeBH.Part19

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
/-- Van Vleck determinant in normal coordinates: `Δ = 1/√g = 1/h`. -/
noncomputable def normalDelta (h : NormalCoord → ℝ) (x : NormalCoord) : ℝ :=
  1 / h x
/-- `□σ` in normal coordinates: `∇·∇σ` with `∇σ = x`. -/
noncomputable def boxSigma (h : NormalCoord → ℝ) (x : NormalCoord) : ℝ :=
  covDiv h (fun y => y) x
theorem partial_congr {f g : NormalCoord → ℝ} {i : Fin 4} {x : NormalCoord}
    (h : ∀ y, f y = g y) : pderiv f i x = pderiv g i x := by
  unfold pderiv
  congr 1
  funext t
  rw [h]
theorem differentiableAt_line {f : NormalCoord → ℝ} {x : NormalCoord} {i : Fin 4}
    (hf : DifferentiableAt ℝ f x) :
    DifferentiableAt ℝ (fun t : ℝ => f (x + t • Pi.single i 1)) 0 := by
  have hf' : DifferentiableAt ℝ f (x + (0:ℝ) • Pi.single i 1) := by simpa using hf
  exact DifferentiableAt.comp (0 : ℝ) hf' (by fun_prop)
theorem partial_coord (i j : Fin 4) (x : NormalCoord) :
    pderiv (fun y => y j) i x = if j = i then 1 else 0 := by
  unfold pderiv
  have hline : (fun t : ℝ => (x + t • (Pi.single i 1 : NormalCoord)) j)
      = fun t => x j + t * (if j = i then 1 else 0) := by
    funext t
    simp [Pi.single_apply]
  rw [hline]
  by_cases h : j = i <;> simp [h]
theorem partial_mul {f g : NormalCoord → ℝ} {i : Fin 4} {x : NormalCoord}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pderiv (fun y => f y * g y) i x = pderiv f i x * g x + f x * pderiv g i x := by
  unfold pderiv
  have hline : (fun t : ℝ => (fun y => f y * g y) (x + t • Pi.single i 1))
      = (fun t => f (x + t • Pi.single i 1)) * (fun t => g (x + t • Pi.single i 1)) := rfl
  rw [hline, deriv_mul]
  · simp
  · exact differentiableAt_line hf
  · exact differentiableAt_line hg
theorem partial_inv {f : NormalCoord → ℝ} {i : Fin 4} {x : NormalCoord}
    (hf : DifferentiableAt ℝ f x) (hx : f x ≠ 0) :
    pderiv (fun y => (f y)⁻¹) i x = - pderiv f i x / (f x) ^ 2 := by
  unfold pderiv
  have hline : (fun t : ℝ => (fun y => (f y)⁻¹) (x + t • Pi.single i 1))
      = fun t => (f (x + t • Pi.single i 1))⁻¹ := rfl
  rw [hline]
  have hfd : DifferentiableAt ℝ (fun t : ℝ => f (x + t • Pi.single i 1)) 0 :=
    differentiableAt_line hf
  have hH : HasDerivAt (fun t : ℝ => f (x + t • Pi.single i 1))
      (deriv (fun t : ℝ => f (x + t • Pi.single i 1)) 0) 0 := hfd.hasDerivAt
  have hinv := hH.inv (by simpa using hx)
  have heq : (fun t : ℝ => (f (x + t • Pi.single i 1))⁻¹)
      =ᶠ[𝓝 (0:ℝ)] (fun t : ℝ => f (x + t • Pi.single i 1))⁻¹ := by
    filter_upwards with t
    rw [Pi.inv_apply]
  rw [heq.deriv_eq]
  simpa using hinv.deriv
open Filter Topology
theorem radialDir_coord (i : Fin 4) (x : NormalCoord) :
    radialDir (fun y => y i) x = x i := by
  unfold radialDir
  rw [Finset.sum_eq_single i]
  · rw [partial_coord i i]
    simp
  · intro j _ hji
    rw [partial_coord j i]
    simp [Ne.symm hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi
theorem coordDiv_id (x : NormalCoord) : coordDiv (fun y => y) x = 4 := by
  unfold coordDiv
  have hterm : ∀ i : Fin 4, pderiv (fun y => (fun y => y) y i) i x = 1 := by
    intro i
    simpa using partial_coord i i x
  rw [Finset.sum_congr rfl (fun i _ => hterm i)]
  simp
theorem partial_h_mul_coord {h : NormalCoord → ℝ} {x : NormalCoord}
    (hd : DifferentiableAt ℝ h x) (i : Fin 4) :
    pderiv (fun y => h y * y i) i x = pderiv h i x * x i + h x := by
  have hcoord : DifferentiableAt ℝ (fun y : NormalCoord => y i) x :=
    differentiableAt_apply i x
  rw [partial_mul hd hcoord]
  rw [partial_coord i i]
  simp
theorem coordDiv_h_mul_id {h : NormalCoord → ℝ} {x : NormalCoord}
    (hd : DifferentiableAt ℝ h x) :
    coordDiv (fun y => h y • y) x = 4 * h x + radialDir h x := by
  unfold coordDiv radialDir
  have hterm : ∀ i : Fin 4,
      pderiv (fun y => (h y • y) i) i x = pderiv h i x * x i + h x := by
    intro i
    have hfun : (fun y => (h y • y) i) = fun y => h y * y i := by
      funext y
      rw [Pi.smul_apply, smul_eq_mul]
    rw [hfun]
    exact partial_h_mul_coord hd i
  rw [Finset.sum_congr rfl (fun i _ => hterm i)]
  rw [Finset.sum_add_distrib]
  have hsum : ∑ i : Fin 4, pderiv h i x * x i = ∑ i : Fin 4, x i * pderiv h i x := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hsum]
  simp
  ring
theorem boxSigma_eq {h : NormalCoord → ℝ} {x : NormalCoord}
    (hd : DifferentiableAt ℝ h x) (hh : 0 < h x) :
    boxSigma h x = 4 + radialDir h x / h x := by
  unfold boxSigma covDiv
  rw [coordDiv_h_mul_id hd]
  field_simp [hh.ne']
theorem radialDir_inv {h : NormalCoord → ℝ} {x : NormalCoord}
    (hd : DifferentiableAt ℝ h x) (hh : 0 < h x) :
    radialDir (fun y => (h y)⁻¹) x = - radialDir h x / (h x) ^ 2 := by
  unfold radialDir
  have hterm : ∀ i : Fin 4,
      pderiv (fun y => (h y)⁻¹) i x = - pderiv h i x / (h x) ^ 2 := by
    intro i
    exact partial_inv hd hh.ne'
  calc ∑ i : Fin 4, x i * pderiv (fun y => (h y)⁻¹) i x
      = ∑ i : Fin 4, x i * (- pderiv h i x / (h x) ^ 2) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hterm i]
    _ = ∑ i : Fin 4, - (x i * pderiv h i x) / (h x) ^ 2 := by
        apply Finset.sum_congr rfl
        intro i _
        ring
    _ = (∑ i : Fin 4, - (x i * pderiv h i x)) / (h x) ^ 2 := by
        rw [Finset.sum_div]
    _ = - (∑ i : Fin 4, x i * pderiv h i x) / (h x) ^ 2 := by
        rw [Finset.sum_neg_distrib]
theorem covDiv_normalDelta {h : NormalCoord → ℝ} {x : NormalCoord}
    (hh : ∀ y, 0 < h y) :
    covDiv h (fun y => normalDelta h y • y) x = 4 * normalDelta h x := by
  unfold covDiv normalDelta
  have hfun : (fun y => h y • ((1 / h y) • y)) = fun y => y := by
    funext y
    rw [smul_smul]
    have h1 : h y * (1 / h y) = 1 := by field_simp [(hh y).ne']
    rw [h1, one_smul]
  rw [hfun, coordDiv_id]
  have hx : h x ≠ 0 := (hh x).ne'
  field_simp [hx]
theorem normalDelta_transport {h : NormalCoord → ℝ} {x : NormalCoord}
    (hd : DifferentiableAt ℝ h x) (hh : ∀ y, 0 < h y) :
    radialDir (normalDelta h) x + (boxSigma h x - 4) * normalDelta h x = 0 := by
  have hdΔ : DifferentiableAt ℝ (normalDelta h) x := by
    have hx : h x ≠ 0 := (hh x).ne'
    unfold normalDelta
    fun_prop
  have hΔinv : radialDir (normalDelta h) x = - radialDir h x / (h x) ^ 2 := by
    unfold normalDelta
    rw [show (fun y => 1 / h y) = fun y => (h y)⁻¹ by funext y; rw [one_div]]
    exact radialDir_inv hd (hh x)
  rw [hΔinv, boxSigma_eq hd (hh x)]
  unfold normalDelta
  field_simp [(hh x).ne']
  ring
theorem partial_sqrt {f : NormalCoord → ℝ} {i : Fin 4} {x : NormalCoord}
    (hf : DifferentiableAt ℝ f x) (hx : f x ≠ 0) :
    pderiv (fun y => Real.sqrt (f y)) i x = pderiv f i x / (2 * Real.sqrt (f x)) := by
  unfold pderiv
  have hfd : DifferentiableAt ℝ (fun t : ℝ => f (x + t • Pi.single i 1)) 0 :=
    differentiableAt_line hf
  have hH : HasDerivAt (fun t : ℝ => f (x + t • Pi.single i 1))
      (deriv (fun t : ℝ => f (x + t • Pi.single i 1)) 0) 0 := hfd.hasDerivAt
  have hsqrt := hH.sqrt (by simpa using hx)
  have heq : (fun t : ℝ => Real.sqrt (f (x + t • Pi.single i 1)))
      =ᶠ[𝓝 (0:ℝ)] fun t => Real.sqrt ((fun t : ℝ => f (x + t • Pi.single i 1)) t) := by
    filter_upwards with t
    rfl
  rw [heq.deriv_eq]
  simpa using hsqrt.deriv
end Wavetime
