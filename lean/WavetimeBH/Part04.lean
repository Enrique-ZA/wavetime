import WavetimeBH.Part03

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
/-- The symplectic inner product of the two modes on the slice `[a,b]`:
`i ∫ W dx = 2λ (log b - log a)`. -/
theorem symplectic_inner (lam a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Complex.I * ∫ x in a..b,
        (modeOut lam x * deriv (modeIn lam) x - modeIn lam x * deriv (modeOut lam) x)
      = 2 * lam * (Real.log b - Real.log a) := by
  have hcongr : (∫ x in a..b,
        (modeOut lam x * deriv (modeIn lam) x - modeIn lam x * deriv (modeOut lam) x))
      = ∫ x in a..b, (-2 * Complex.I * (lam : ℂ)) * (x : ℂ)⁻¹ := by
    apply intervalIntegral.integral_congr
    intro x hx
    have hxpos : 0 < x := by
      rw [Set.mem_uIcc] at hx
      rcases hx with h | h
      · linarith [h.1]
      · linarith [h.2]
    have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hxpos.ne'
    change modeOut lam x * deriv (modeIn lam) x - modeIn lam x * deriv (modeOut lam) x
      = -2 * Complex.I * (lam : ℂ) * ((x : ℂ)⁻¹)
    rw [mode_wronskian lam x hxpos, div_eq_mul_inv]
  rw [hcongr]
  have hreal : (fun x : ℝ => (-2 * Complex.I * (lam : ℂ)) * (x : ℂ)⁻¹)
      = fun x => Complex.I * ((-2 * lam : ℝ) : ℂ) * ((x⁻¹ : ℝ) : ℂ) := by
    funext x
    push_cast
    ring
  rw [hreal]
  rw [show (fun x : ℝ => Complex.I * ((-2 * lam : ℝ) : ℂ) * ((x⁻¹ : ℝ) : ℂ))
      = fun x => (Complex.I * ((-2 * lam : ℝ) : ℂ)) * ((x⁻¹ : ℝ) : ℂ) by funext x; ring]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal, integral_inv]
  · push_cast
    rw [Real.log_div hb.ne' ha.ne', ← Complex.ofReal_sub]
    rw [show Complex.I * (Complex.I * (-2 * (lam : ℂ)) * ((Real.log b - Real.log a : ℝ) : ℂ))
        = Complex.I * (Complex.I * ((-2 * (lam : ℂ)) * ((Real.log b - Real.log a : ℝ) : ℂ)))
        by ring]
    rw [I_mul_I_mul]
    ring
  · intro h
    rw [Set.mem_uIcc] at h
    rcases h with h | h
    · linarith [h.1]
    · linarith [h.2]

/-! ## Box normalization and absolute Bogoliubov coefficients -/
/-- Box norm of a mode on a slice. -/
noncomputable def boxNorm (T : ℝ) : ℝ := Real.sqrt T
/-- Normalizing by the square root of the symplectic inner product makes it
`1`. -/
theorem normalized_inner {T : ℝ} (hT : 0 < T) :
    (1 / boxNorm T) * (1 / boxNorm T) * T = 1 := by
  rw [boxNorm]
  have h : Real.sqrt T ≠ 0 := (Real.sqrt_pos.mpr hT).ne'
  field_simp
  rw [Real.sq_sqrt hT.le]
/-- The near-horizon inner product `2λ(log b - log a)` is the box norm
squared, so the normalized in/out modes have inner product `1`. -/
theorem symplectic_inner_normalized (lam a b : ℝ) (_ha : 0 < a) (_hb : 0 < b)
    (hT : 0 < 2 * lam * (Real.log b - Real.log a)) :
    (1 / boxNorm (2 * lam * (Real.log b - Real.log a)))
        * (1 / boxNorm (2 * lam * (Real.log b - Real.log a)))
        * (2 * lam * (Real.log b - Real.log a)) = 1 :=
  normalized_inner hT
/-- Absolute Bogoliubov coefficient `α = 1/√(1-μ²)`. -/
noncomputable def bogoliubovAlpha (mu : ℝ) : ℝ := 1 / Real.sqrt (1 - mu ^ 2)
/-- Absolute Bogoliubov coefficient `β = μ/√(1-μ²)`. -/
noncomputable def bogoliubovBeta (mu : ℝ) : ℝ := mu / Real.sqrt (1 - mu ^ 2)
theorem bogoliubovAlpha_sq {mu : ℝ} (h : 0 < 1 - mu ^ 2) :
    bogoliubovAlpha mu ^ 2 = 1 / (1 - mu ^ 2) := by
  unfold bogoliubovAlpha
  rw [div_pow, one_pow, Real.sq_sqrt h.le]
theorem bogoliubovBeta_sq_eq {mu : ℝ} (h : 0 < 1 - mu ^ 2) :
    bogoliubovBeta mu ^ 2 = mu ^ 2 / (1 - mu ^ 2) := by
  unfold bogoliubovBeta
  rw [div_pow, Real.sq_sqrt h.le]
/-- Unitarity `α²-β²=1` holds for the absolute coefficients. -/
theorem bogoliubovAlpha_sq_sub {mu : ℝ} (h0 : 0 ≤ mu) (h1 : mu < 1) :
    bogoliubovAlpha mu ^ 2 - bogoliubovBeta mu ^ 2 = 1 := by
  have h : 0 < 1 - mu ^ 2 := by nlinarith
  rw [bogoliubovAlpha_sq h, bogoliubovBeta_sq_eq h]
  field_simp
/-- The ratio is the matching factor `μ`. -/
theorem bogoliubovBeta_sq_ratio {mu : ℝ} (h0 : 0 ≤ mu) (h1 : mu < 1) :
    bogoliubovBeta mu ^ 2 / bogoliubovAlpha mu ^ 2 = mu ^ 2 := by
  have h : 0 < 1 - mu ^ 2 := by nlinarith
  rw [bogoliubovAlpha_sq h, bogoliubovBeta_sq_eq h]
  field_simp
/-- The absolute occupation `β² = μ²/(1-μ²)`. -/
theorem bogoliubovBeta_sq {mu : ℝ} (h0 : 0 ≤ mu) (h1 : mu < 1) :
    bogoliubovBeta mu ^ 2 = mu ^ 2 / (1 - mu ^ 2) :=
  bogoliubovBeta_sq_eq (by nlinarith)
/-- With the horizon matching `μ² = e^{-2πω/κ}`, the absolute occupation is
Planckian. -/
theorem bogoliubov_planck {mu ω κ : ℝ} (h0 : 0 ≤ mu) (h1 : mu < 1)
    (hmu : mu ^ 2 = Real.exp (-(2 * Real.pi * ω / κ))) :
    bogoliubovBeta mu ^ 2 = 1 / (Real.exp (2 * Real.pi * ω / κ) - 1) := by
  rw [bogoliubovBeta_sq h0 h1, hmu]
  have hx : 0 < Real.exp (2 * Real.pi * ω / κ) := Real.exp_pos _
  rw [show Real.exp (-(2 * Real.pi * ω / κ)) = (Real.exp (2 * Real.pi * ω / κ))⁻¹ by
    rw [Real.exp_neg]]
  field_simp

/-! ## KMS periodicity and the thermal factor

The horizon two-point function is periodic in imaginary time with period
`β = 2π/κ` (Gibbons-Hawking). A mode `e^{-iωt}` then picks up the Boltzmann
factor `e^{-ωβ}` under `t → t - iβ`.
-/
/-- A mode picks up `e^{-ωβ}` under `t → t - iβ`. -/
theorem kms_mode_ratio (ω β t : ℝ) :
    Complex.exp (-Complex.I * (ω : ℂ) * ((t : ℂ) - Complex.I * (β : ℂ)))
      = (Real.exp (-(ω * β)) : ℂ) *
        Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) := by
  have h : -Complex.I * (ω : ℂ) * ((t : ℂ) - Complex.I * (β : ℂ))
      = ((-(ω * β) : ℝ) : ℂ) + -Complex.I * (ω : ℂ) * (t : ℂ) := by
    push_cast
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination ((ω : ℂ) * (β : ℂ)) * hI
  rw [h, Complex.exp_add, Complex.ofReal_exp]
/-- With the horizon period `β = 2π/κ`, the factor is
`e^{-2πω/κ}`. -/
theorem kms_mode_boltzmann (ω κ t : ℝ) (_hκ : κ ≠ 0) :
    Complex.exp (-Complex.I * (ω : ℂ) *
        ((t : ℂ) - Complex.I * ((2 * Real.pi / κ : ℝ) : ℂ)))
      = (Real.exp (-(2 * Real.pi * ω / κ)) : ℂ) *
        Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) := by
  rw [kms_mode_ratio]
  congr 2
  congr 1
  ring
/-- The KMS period is `ℏ/(k_B T)` for the Hawking temperature. -/
theorem kms_beta_eq {hbar kB T κ : ℝ} (hkB : kB ≠ 0) (hκ : κ ≠ 0) (hhbar : hbar ≠ 0)
    (hT : T = hbar * κ / (2 * Real.pi * kB)) :
    2 * Real.pi / κ = hbar / (kB * T) := by
  rw [hT]
  field_simp
/-- Feeding the KMS factor into the absolute Bogoliubov occupation gives the
Planck spectrum. -/
theorem planck_from_kms {ω κ : ℝ} (hω : 0 < ω) (hκ : 0 < κ) :
    bogoliubovBeta (Real.exp (-(Real.pi * ω / κ))) ^ 2
      = 1 / (Real.exp (2 * Real.pi * ω / κ) - 1) := by
  apply bogoliubov_planck
  · positivity
  · rw [Real.exp_lt_one_iff]
    have : 0 < Real.pi * ω / κ := by positivity
    linarith
  · rw [monodromy_sq]

/-! ## Sudden mode matching

A solvable matching: the mode frequency jumps from `ω0` to `ω1` at `t = 0`.
Matching `φ` and `φ'` gives the Bogoliubov coefficients. This is a model of the
matching mechanism, not the full collapse geometry.
-/
/-- Bogoliubov coefficient `α` for a sudden frequency jump. -/
noncomputable def suddenAlpha (ω0 ω1 : ℝ) : ℝ :=
  (Real.sqrt (ω1 / ω0) + Real.sqrt (ω0 / ω1)) / 2
/-- Bogoliubov coefficient `β` for a sudden frequency jump. -/
noncomputable def suddenBeta (ω0 ω1 : ℝ) : ℝ :=
  (Real.sqrt (ω1 / ω0) - Real.sqrt (ω0 / ω1)) / 2
/-- Matching of `φ` and `φ'` across `t = 0`. -/
theorem sudden_matching {ω0 ω1 : ℝ} (_h0 : 0 < ω0) (_h1 : 0 < ω1) :
    suddenAlpha ω0 ω1 + suddenBeta ω0 ω1 = Real.sqrt (ω1 / ω0) ∧
      suddenAlpha ω0 ω1 - suddenBeta ω0 ω1 = Real.sqrt (ω0 / ω1) := by
  constructor <;> unfold suddenAlpha suddenBeta <;> ring
/-- Unitarity of the sudden matching: `α² - β² = 1`. -/
theorem sudden_unitarity {ω0 ω1 : ℝ} (h0 : 0 < ω0) (h1 : 0 < ω1) :
    suddenAlpha ω0 ω1 ^ 2 - suddenBeta ω0 ω1 ^ 2 = 1 := by
  have h := sudden_matching h0 h1
  have hm : Real.sqrt (ω1 / ω0) * Real.sqrt (ω0 / ω1) = 1 := by
    rw [← Real.sqrt_mul (by positivity)]
    rw [show ω1 / ω0 * (ω0 / ω1) = 1 by field_simp]
    exact Real.sqrt_one
  have hprod : (suddenAlpha ω0 ω1 + suddenBeta ω0 ω1)
      * (suddenAlpha ω0 ω1 - suddenBeta ω0 ω1) = 1 := by
    rw [h.1, h.2, hm]
  linear_combination hprod
/-- The ratio `β/α` is `(ω1-ω0)/(ω1+ω0)`. -/
theorem sudden_ratio {ω0 ω1 : ℝ} (h0 : 0 < ω0) (h1 : 0 < ω1) :
    suddenBeta ω0 ω1 / suddenAlpha ω0 ω1 = (ω1 - ω0) / (ω1 + ω0) := by
  have hm : Real.sqrt (ω1 / ω0) * Real.sqrt (ω0 / ω1) = 1 := by
    rw [← Real.sqrt_mul (by positivity)]
    rw [show ω1 / ω0 * (ω0 / ω1) = 1 by field_simp]
    exact Real.sqrt_one
  have hs1 : 0 < Real.sqrt (ω1 / ω0) := Real.sqrt_pos.mpr (by positivity)
  have hsq1 : Real.sqrt (ω1 / ω0) ^ 2 = ω1 / ω0 := Real.sq_sqrt (by positivity)
  have hrw : suddenBeta ω0 ω1 / suddenAlpha ω0 ω1
      = (Real.sqrt (ω1 / ω0) - Real.sqrt (ω0 / ω1))
        / (Real.sqrt (ω1 / ω0) + Real.sqrt (ω0 / ω1)) := by
    unfold suddenBeta suddenAlpha
    field_simp
  rw [hrw, eq_inv_of_mul_eq_one_right hm]
  have hsne : Real.sqrt (ω1 / ω0) ≠ 0 := hs1.ne'
  field_simp
  rw [hsq1]
  field_simp

/-! ## Euclidean period from the exponential redshift -/
/-- Outgoing affine (Kruskal) coordinate `U = -e^{-κu}/κ`. -/
noncomputable def kruskalU (κ u : ℝ) : ℝ := -Real.exp (-κ * u) / κ
/-- `dU/du = e^{-κu}`. -/
theorem kruskalU_hasDerivAt (κ u : ℝ) (_hκ : κ ≠ 0) :
    HasDerivAt (fun u => kruskalU κ u) (Real.exp (-κ * u)) u := by
  unfold kruskalU
  have h1 : HasDerivAt (fun u : ℝ => Real.exp (-κ * u)) (Real.exp (-κ * u) * (-κ)) u := by
    have h2 : HasDerivAt (fun u : ℝ => -κ * u) (-κ) u := by
      simpa using (hasDerivAt_id u).const_mul (-κ)
    simpa [mul_comm] using h2.exp
  have h3 := (h1.div_const κ).neg
  convert h3 using 1
  · funext y
    simp only [Pi.neg_apply]
    ring
  · field_simp
end Wavetime
