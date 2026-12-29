import WavetimeBH.Part20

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
theorem hadamard_transport_general {h : NormalCoord → ℝ} {x : NormalCoord}
    (hd : DifferentiableAt ℝ h x) (hh : ∀ y, 0 < h y) :
    2 * radialDir (fun y => Real.sqrt (normalDelta h y)) x
      + (boxSigma h x - 4) * Real.sqrt (normalDelta h x) = 0 := by
  have hΔpos : 0 < normalDelta h x := by
    unfold normalDelta
    exact one_div_pos.mpr (hh x)
  have hΔne : normalDelta h x ≠ 0 := hΔpos.ne'
  have hΔeq : boxSigma h x * normalDelta h x + radialDir (normalDelta h) x
      = 4 * normalDelta h x := by
    have := normalDelta_transport hd hh
    linarith
  have habs := hadamard_transport_of_vanVleck (Δ := normalDelta h x)
    (B := boxSigma h x) (C := radialDir (normalDelta h) x) hΔpos hΔeq
  have hsqrt : radialDir (fun y => Real.sqrt (normalDelta h y)) x
      = radialDir (normalDelta h) x / (2 * Real.sqrt (normalDelta h x)) := by
    unfold radialDir
    have hterm : ∀ i : Fin 4,
        pderiv (fun y => Real.sqrt (normalDelta h y)) i x
          = pderiv (normalDelta h) i x / (2 * Real.sqrt (normalDelta h x)) := by
      intro i
      exact partial_sqrt (by
        have hx : h x ≠ 0 := (hh x).ne'
        unfold normalDelta
        fun_prop) hΔne
    calc ∑ i : Fin 4, x i * pderiv (fun y => Real.sqrt (normalDelta h y)) i x
        = ∑ i : Fin 4, x i * (pderiv (normalDelta h) i x / (2 * Real.sqrt (normalDelta h x))) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [hterm i]
      _ = ∑ i : Fin 4, (x i * pderiv (normalDelta h) i x) / (2 * Real.sqrt (normalDelta h x)) := by
          apply Finset.sum_congr rfl
          intro i _
          ring
      _ = (∑ i : Fin 4, x i * pderiv (normalDelta h) i x) / (2 * Real.sqrt (normalDelta h x)) := by
          rw [Finset.sum_div]
  rw [hsqrt]
  exact habs
open Filter Topology
/-- Normal-coordinate world function `σ = ½|x|²`. -/
noncomputable def normalSigma (x : NormalCoord) : ℝ :=
  (1 / 2) * ∑ i, (x i) ^ 2
/-- In normal coordinates `∇σ = x`: each coordinate partial of `½|x|²` is `xᵢ`. -/
theorem pderiv_normalSigma (i : Fin 4) (x : NormalCoord) :
    pderiv normalSigma i x = x i := by
  unfold pderiv normalSigma
  have hline : (fun t : ℝ => (1 / 2) * ∑ j, ((x + t • (Pi.single i 1 : NormalCoord)) j) ^ 2)
      = fun t => (1 / 2) * ∑ j, (x j + t * (if j = i then 1 else 0)) ^ 2 := by
    funext t
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [show (x + t • (Pi.single i 1 : NormalCoord)) j = x j + t * (if j = i then 1 else 0) by
      simp [Pi.single_apply]]
  rw [hline]
  rw [deriv_const_mul _ (by fun_prop)]
  have hsum : (fun t : ℝ => ∑ j, (x j + t * (if j = i then 1 else 0)) ^ 2)
      = ∑ j, (fun t : ℝ => (x j + t * (if j = i then 1 else 0)) ^ 2) := by
    funext t
    rw [Finset.sum_apply]
  rw [hsum, deriv_sum]
  · have hterm : ∀ j : Fin 4,
        deriv (fun t : ℝ => (x j + t * (if j = i then 1 else 0)) ^ 2) 0
          = if j = i then 2 * x i else 0 := by
      intro j
      by_cases hj : j = i
      · subst hj
        have hfun : (fun t : ℝ => (x j + t * (if j = j then 1 else 0)) ^ 2)
            = fun t => (x j + t) ^ 2 := by
          funext t
          simp
        rw [hfun]
        have h := ((hasDerivAt_id (0:ℝ)).const_add (x j)).pow 2
        have h' : deriv (fun t => (x j + t) ^ 2) 0 = 2 * x j := by
          have hfun2 : (fun t : ℝ => (x j + t) ^ 2) = ((fun x_1 => x j + x_1) ^ 2) := by
            funext t
            rfl
          rw [hfun2]
          simpa using h.deriv
        rw [h']
        simp
      · simp [hj]
    simp only [hterm]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [hji]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  · intro j _
    fun_prop
/-- Equivalently `(∇σ)² = 2σ` in normal coordinates. -/
theorem radialDir_normalSigma (x : NormalCoord) :
    radialDir normalSigma x = ∑ i, (x i) ^ 2 := by
  unfold radialDir
  apply Finset.sum_congr rfl
  intro i _
  rw [pderiv_normalSigma]
  ring
open Filter Topology
/-- The massless scalar mode operator in double-null coordinates:
`∂ᵤ∂ᵥψ + V ψ`, where `V = f (ℓ(ℓ+1)/(2r²) + σ m/r³)` is the Vaidya potential. -/
noncomputable def vaidyaModeOp (V ψ : ℝ → ℝ → ℝ) (u v : ℝ) : ℝ :=
  deriv (fun u => deriv (fun v => ψ u v) v) u + V u v * ψ u v
/-- Separation for a potential depending only on `u`: if `lam X' + g X = 0`,
then `ψ = e^{lamv} X(u)` solves the Vaidya mode equation. -/
theorem vaidya_separable_mode {g X : ℝ → ℝ} {lam u v : ℝ}
    (hdX : DifferentiableAt ℝ X u)
    (hX : lam * deriv X u + g u * X u = 0) :
    vaidyaModeOp (fun u _ => g u) (fun u v => Real.exp (lam * v) * X u) u v = 0 := by
  unfold vaidyaModeOp
  have hinner : (fun u => deriv (fun v => Real.exp (lam * v) * X u) v)
      = fun u => lam * Real.exp (lam * v) * X u := by
    funext y
    rw [show (fun v : ℝ => Real.exp (lam * v) * X y)
        = (fun _ : ℝ => X y) * (fun v => Real.exp (lam * v)) by
      funext v
      rw [Pi.mul_apply]
      ring]
    rw [deriv_mul]
    · rw [deriv_const]
      rw [show (fun v : ℝ => Real.exp (lam * v)) = Real.exp ∘ (fun v => lam * v) from rfl]
      rw [deriv_comp v Real.differentiableAt_exp (by fun_prop), Real.deriv_exp]
      rw [deriv_const_mul lam (by fun_prop)]
      simp [mul_comm, mul_left_comm]
    · exact differentiableAt_const _
    · fun_prop
  rw [hinner]
  rw [show (fun u : ℝ => lam * Real.exp (lam * v) * X u)
      = fun u => (lam * Real.exp (lam * v)) * X u by funext u; rfl]
  rw [deriv_const_mul _ hdX]
  have hg : g u * X u = -(lam * deriv X u) := by linarith
  have hXexp : g u * (Real.exp (lam * v) * X u)
      = -(lam * Real.exp (lam * v) * deriv X u) := by
    calc g u * (Real.exp (lam * v) * X u)
        = Real.exp (lam * v) * (g u * X u) := by ring
      _ = Real.exp (lam * v) * (-(lam * deriv X u)) := by rw [hg]
      _ = -(lam * Real.exp (lam * v) * deriv X u) := by ring
  change lam * Real.exp (lam * v) * deriv X u
      + g u * (Real.exp (lam * v) * X u) = 0
  rw [hXexp]
  ring
/-- Exact mode for the self-similar power-law potential `V = c/u²`:
`ψ = e^{lamv} exp(c/(lamu))`. -/
theorem vaidya_power_potential_mode {c lam u v : ℝ} (hlam : lam ≠ 0) (hu : u ≠ 0) :
    vaidyaModeOp (fun u _ => c / u ^ 2)
      (fun u v => Real.exp (lam * v) * Real.exp (c / (lam * u))) u v = 0 := by
  have hlu : lam * u ≠ 0 := mul_ne_zero hlam hu
  apply vaidya_separable_mode (g := fun u => c / u ^ 2)
    (X := fun u => Real.exp (c / (lam * u))) (lam := lam) (u := u) (v := v)
  · fun_prop
  · have h : deriv (fun u : ℝ => Real.exp (c / (lam * u))) u
        = Real.exp (c / (lam * u)) * (-c / (lam * u ^ 2)) := by
      rw [show (fun u : ℝ => Real.exp (c / (lam * u)))
          = Real.exp ∘ (fun u => c / (lam * u)) from rfl]
      rw [deriv_comp u Real.differentiableAt_exp (by fun_prop)]
      rw [Real.deriv_exp]
      congr 1
      rw [show (fun u : ℝ => c / (lam * u)) = fun u => c * (lam * u)⁻¹ by
        funext u; rw [div_eq_mul_inv]]
      rw [deriv_const_mul _ (by fun_prop)]
      have hlin : HasDerivAt (fun u : ℝ => lam * u) lam u := by
        simpa using (hasDerivAt_id u).const_mul lam
      have hinv := hlin.inv hlu
      have hderiv : deriv (fun u : ℝ => (lam * u)⁻¹) u = -lam / (lam * u) ^ 2 := hinv.deriv
      rw [hderiv]
      field_simp
    rw [h]
    field_simp
    ring
/-- The standard Vaidya potential for a scalar mode with angular number `ℓ`:
`V = f (ℓ(ℓ+1)/(2r²) + σ m/r³)` (here `σ = 1`). -/
noncomputable def vaidyaPotential (r f : ℝ → ℝ → ℝ) (m : ℝ → ℝ) (l : ℕ)
    (u v : ℝ) : ℝ :=
  f u v * (((l : ℝ) * ((l : ℝ) + 1)) / (2 * (r u v) ^ 2) + (m u) / (r u v) ^ 3)
/-- In the self-similar near-horizon model `r = u`, `m = c u`, `f = 1-2c`,
the `ℓ=0` potential is `c(1-2c)/u²`. -/
theorem vaidyaPotential_selfSimilar {c u v : ℝ} (hu : u ≠ 0) :
    vaidyaPotential (fun u _ => u) (fun _ _ => 1 - 2 * c) (fun u => c * u) 0 u v
      = c * (1 - 2 * c) / u ^ 2 := by
  unfold vaidyaPotential
  norm_num
  field_simp
/-- The self-similar Vaidya parameter `c = (1-√5)/4`, chosen so that the
near-horizon potential `c(1-2c)/u²` equals `-1/(2u²)`. -/
noncomputable def selfSimilarVaidyaC : ℝ := (1 - Real.sqrt 5) / 4
theorem selfSimilarVaidyaC_potential :
    selfSimilarVaidyaC * (1 - 2 * selfSimilarVaidyaC) = -1 / 2 := by
  unfold selfSimilarVaidyaC
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith
/-- The self-similar Vaidya near-horizon potential with `r = u`, `m = c u`,
`f = 1-2c` is exactly the dust `k=0` potential `-1/(2u²)`. -/
theorem vaidya_horizon_potential {u : ℝ} (hu : u ≠ 0) :
    ((1 - 2 * selfSimilarVaidyaC) * (selfSimilarVaidyaC * u) / u ^ 3)
      = -1 / (2 * u ^ 2) := by
  rw [show (1 - 2 * selfSimilarVaidyaC) * (selfSimilarVaidyaC * u) / u ^ 3
      = selfSimilarVaidyaC * (1 - 2 * selfSimilarVaidyaC) / u ^ 2 by
    field_simp]
  rw [selfSimilarVaidyaC_potential]
  field_simp
end Wavetime
