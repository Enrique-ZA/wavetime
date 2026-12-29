import WavetimeBH.Part02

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
/-- Unitarity `α²-β²=1` plus the exponential mode ratio `β²/α²=e^{-x}`
gives the Planck occupation `β² = 1/(e^x - 1)`. -/
theorem planck_from_bogoliubov {α β x : ℝ} (_hα : α ≠ 0)
    (hunit : α ^ 2 - β ^ 2 = 1) (hratio : β ^ 2 / α ^ 2 = Real.exp (-x)) :
    β ^ 2 = 1 / (Real.exp x - 1) := by
  have hexp : 0 < Real.exp x := Real.exp_pos x
  have hα2 : α ^ 2 = β ^ 2 + 1 := by linarith
  rw [hα2] at hratio
  have hden : β ^ 2 + 1 ≠ 0 := by positivity
  have h : β ^ 2 = Real.exp (-x) * (β ^ 2 + 1) := by
    field_simp [hden] at hratio ⊢
    linarith
  have h1 : Real.exp (-x) = (Real.exp x)⁻¹ := Real.exp_neg x
  rw [h1] at h
  have hx0 : Real.exp x ≠ 0 := hexp.ne'
  have hx1 : Real.exp x - 1 ≠ 0 := by
    intro h0
    have hxe : Real.exp x = 1 := by linarith
    rw [hxe, inv_one, one_mul] at h
    linarith
  rw [inv_eq_one_div] at h
  field_simp [hx0] at h
  field_simp
  linarith
/-- The Hawking exponent `2πω/κ` equals `ℏω/(k_B T)` for
`T = ℏκ/(2π k_B)`. -/
theorem hawking_exponent_eq {hbar kB T κ ω : ℝ} (hkB : kB ≠ 0) (hκ : κ ≠ 0)
    (hhbar : hbar ≠ 0) (hT : T = hbar * κ / (2 * Real.pi * kB)) :
    2 * Real.pi * ω / κ = hbar * ω / (kB * T) := by
  rw [hT]
  field_simp
/-- The monodromy modulus: continuing `x^(iω/κ)` around the horizon,
`x → -x = e^{iπ}x`, multiplies the mode by a factor of modulus
`e^{-πω/κ}`. -/
theorem hawking_monodromy (x ω κ : ℝ) (_hx : 0 < x) (_hκ : κ ≠ 0) :
    ‖Complex.exp (Complex.I * ((ω / κ : ℝ) : ℂ) *
        ((Real.log x : ℂ) + Complex.I * Real.pi))‖
      = Real.exp (-(Real.pi * ω / κ)) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-! ## Near-horizon mode equation

The 1D Painlevé-Gullstrand-like flow `(∂t + u ∂x)² φ = c² ∂x² φ` with
`u = -c + κ x` factors as
`(∂t + (u - c)∂x)(∂t + (u + c)∂x) φ = 0`.
The outgoing branch solves `∂t φ + (u + c) ∂x φ = 0`, whose characteristics are
`dx/dt = u + c = κ x`.
-/
/-- The flow profile. -/
noncomputable def pgFlow (c κ x : ℝ) : ℝ := -c + κ * x
/-- Outgoing eikonal phase `θ = -ω t + (ω/κ) log x`. -/
noncomputable def pgPhase (ω κ t x : ℝ) : ℝ := -ω * t + (ω / κ) * Real.log x
theorem pgPhase_hasDerivAt_t (ω κ t x : ℝ) :
    HasDerivAt (fun t => pgPhase ω κ t x) (-ω) t := by
  unfold pgPhase
  simpa using ((hasDerivAt_id t).const_mul (-ω)).add_const ((ω / κ) * Real.log x)
theorem pgPhase_hasDerivAt_x (ω κ t x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun x => pgPhase ω κ t x) ((ω / κ) * x⁻¹) x := by
  unfold pgPhase
  simpa using ((Real.hasDerivAt_log hx).const_mul (ω / κ)).const_add (-ω * t)
/-- The flow plus `c` is `κx`. -/
theorem pgFlow_add (c κ x : ℝ) : pgFlow c κ x + c = κ * x := by
  unfold pgFlow
  ring
/-- The eikonal equation for the outgoing branch: `∂t θ + (u+c) ∂x θ = 0`. -/
theorem pg_eikonal (ω κ t x : ℝ) (hx : x ≠ 0) (_hκ : κ ≠ 0) :
    -ω + (pgFlow 1 κ x + 1) * ((ω / κ) * x⁻¹) = 0 := by
  rw [pgFlow_add]
  field_simp
  ring
/-- The outgoing characteristic `x = x0 e^{κ t}`. -/
theorem pg_ray (x0 κ t : ℝ) :
    HasDerivAt (fun t => x0 * Real.exp (κ * t)) (κ * (x0 * Real.exp (κ * t))) t := by
  have h1 : HasDerivAt (fun t : ℝ => Real.exp (κ * t)) (Real.exp (κ * t) * κ) t := by
    have h2 : HasDerivAt (fun t : ℝ => κ * t) κ t := by
      simpa using (hasDerivAt_id t).const_mul κ
    simpa [mul_comm] using h2.exp
  simpa [mul_comm, mul_left_comm, mul_assoc] using h1.const_mul x0
/-- The eikonal phase is constant along the outgoing characteristic. -/
theorem pgPhase_along_ray (ω κ t x0 : ℝ) (hx0 : 0 < x0) (_hκ : κ ≠ 0) :
    HasDerivAt (fun t => pgPhase ω κ t (x0 * Real.exp (κ * t))) 0 t := by
  have hlogx : ∀ y : ℝ, Real.log (x0 * Real.exp (κ * y)) = Real.log x0 + κ * y := by
    intro y
    rw [Real.log_mul hx0.ne' (Real.exp_ne_zero _), Real.log_exp]
  have hfun : (fun t => pgPhase ω κ t (x0 * Real.exp (κ * t)))
      = fun t => -ω * t + (ω / κ) * (Real.log x0 + κ * t) := by
    funext y
    unfold pgPhase
    rw [hlogx]
  rw [hfun]
  have h1 : HasDerivAt (fun t : ℝ => -ω * t + (ω / κ) * (Real.log x0 + κ * t))
      (-ω + (ω / κ) * κ) t := by
    have h2 := ((hasDerivAt_id t).const_mul (-ω)).add
      ((((hasDerivAt_id t).const_mul κ).const_add (Real.log x0)).const_mul (ω / κ))
    convert h2 using 1
    · funext y
      simp only [Pi.add_apply, id]
    · field_simp
  have h0 : -ω + (ω / κ) * κ = 0 := by
    field_simp
    ring
  rwa [h0] at h1

/-! ## Mode matching across the horizon

The standard derivation (Hawking 1975, Unruh 1976) relates the affine
parameters of outgoing and ingoing null rays by an exponential redshift
`U = Ustar - A e^{-κ u}`. Continuing around the horizon multiplies the
outgoing mode by `e^{-πω/κ}`; its square is `e^{-2πω/κ}`, which feeds the
Bogoliubov/Planck algebra.
-/
/-- Affine-parameter redshift across the horizon. -/
noncomputable def affineRedshift (Ustar A κ u : ℝ) : ℝ :=
  Ustar - A * Real.exp (-κ * u)
/-- Its derivative is `A κ e^{-κu}`: the redshift rate is set by the surface
gravity `κ`. -/
theorem affineRedshift_hasDerivAt (Ustar A κ u : ℝ) :
    HasDerivAt (fun u => affineRedshift Ustar A κ u)
      (A * κ * Real.exp (-κ * u)) u := by
  unfold affineRedshift
  have h1 : HasDerivAt (fun u : ℝ => Real.exp (-κ * u))
      (Real.exp (-κ * u) * (-κ)) u := by
    have h2 : HasDerivAt (fun u : ℝ => -κ * u) (-κ) u := by
      simpa using (hasDerivAt_id u).const_mul (-κ)
    simpa [mul_comm] using h2.exp
  have h3 := h1.const_mul A
  have h4 := (hasDerivAt_const u Ustar).sub h3
  convert h4 using 1
  ring
/-- The squared monodromy factor: `(e^{-πω/κ})² = e^{-2πω/κ}`. -/
theorem monodromy_sq (ω κ : ℝ) :
    Real.exp (-(Real.pi * ω / κ)) ^ 2 = Real.exp (-(2 * Real.pi * ω / κ)) := by
  rw [show -(2 * Real.pi * ω / κ) = ((2 : ℕ) : ℝ) * (-(Real.pi * ω / κ)) by
    push_cast
    ring]
  rw [Real.exp_nat_mul]
/-- The mode-matching ratio plus Bogoliubov unitarity gives the Planck
occupation with exponent `2πω/κ`. -/
theorem planck_from_monodromy {α β ω κ : ℝ} (hα : α ≠ 0)
    (hunit : α ^ 2 - β ^ 2 = 1)
    (hratio : β ^ 2 / α ^ 2 = Real.exp (-(Real.pi * ω / κ)) ^ 2) :
    β ^ 2 = 1 / (Real.exp (2 * Real.pi * ω / κ) - 1) :=
  planck_from_bogoliubov (x := 2 * Real.pi * ω / κ) hα hunit (by rw [← monodromy_sq]; exact hratio)

/-! ## Symplectic inner product of the near-horizon modes

Outgoing `x^{iλ}` and ingoing `x^{-iλ}` modes, `λ = ω/κ`. Their Wronskian on a
slice determines the symplectic inner product without a Hilbert space.
-/
/-- Outgoing near-horizon mode `x^{iλ} = exp (i λ log x)`. -/
noncomputable def modeOut (lam x : ℝ) : ℂ :=
  Complex.exp (Complex.I * lam * (Real.log x : ℂ))
/-- Ingoing near-horizon mode `x^{-iλ} = exp (-i λ log x)`. -/
noncomputable def modeIn (lam x : ℝ) : ℂ :=
  Complex.exp (-Complex.I * lam * (Real.log x : ℂ))
theorem modeOut_hasDerivAt (lam x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (modeOut lam) (modeOut lam x * (Complex.I * lam * (x⁻¹ : ℝ))) x := by
  unfold modeOut
  have h1 : HasDerivAt (fun x : ℝ => (Complex.I * lam) * (Real.log x : ℂ))
      ((Complex.I * lam) * (x⁻¹ : ℝ)) x := by
    have h2 : HasDerivAt (fun x : ℝ => (Real.log x : ℂ)) (x⁻¹ : ℝ) x :=
      (Real.hasDerivAt_log hx).ofReal_comp
    exact h2.const_mul _
  have h3 := h1.cexp
  convert h3 using 1
theorem modeIn_hasDerivAt (lam x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (modeIn lam) (modeIn lam x * (-Complex.I * lam * (x⁻¹ : ℝ))) x := by
  unfold modeIn
  have h1 : HasDerivAt (fun x : ℝ => (-Complex.I * lam) * (Real.log x : ℂ))
      ((-Complex.I * lam) * (x⁻¹ : ℝ)) x := by
    have h2 : HasDerivAt (fun x : ℝ => (Real.log x : ℂ)) (x⁻¹ : ℝ) x :=
      (Real.hasDerivAt_log hx).ofReal_comp
    exact h2.const_mul _
  have h3 := h1.cexp
  convert h3 using 1
theorem mode_mul (lam x : ℝ) : modeOut lam x * modeIn lam x = 1 := by
  unfold modeOut modeIn
  rw [← Complex.exp_add]
  have h : Complex.I * (lam : ℂ) * (Real.log x : ℂ)
      + -Complex.I * lam * (Real.log x : ℂ) = 0 := by ring
  rw [h, Complex.exp_zero]
/-- The Wronskian of the two modes is `-2 i λ / x`. -/
theorem mode_wronskian (lam x : ℝ) (hx : 0 < x) :
    modeOut lam x * deriv (modeIn lam) x - modeIn lam x * deriv (modeOut lam) x
      = -2 * Complex.I * (lam : ℂ) / (x : ℂ) := by
  rw [(modeOut_hasDerivAt lam x hx.ne').deriv, (modeIn_hasDerivAt lam x hx.ne').deriv]
  have hfg : modeOut lam x * modeIn lam x = 1 := mode_mul lam x
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hkey : modeOut lam x * (modeIn lam x * (-Complex.I * lam * (x⁻¹ : ℝ)))
      - modeIn lam x * (modeOut lam x * (Complex.I * lam * (x⁻¹ : ℝ)))
      = (-2 * Complex.I * (lam : ℂ) * ((x⁻¹ : ℝ) : ℂ)) * (modeOut lam x * modeIn lam x) := by
    push_cast
    ring
  rw [hkey, hfg, mul_one]
  rw [Complex.ofReal_inv]
  ring
theorem I_mul_I_mul (x : ℂ) : Complex.I * (Complex.I * x) = -x := by
  rw [← mul_assoc, Complex.I_mul_I]
  simp
end Wavetime
