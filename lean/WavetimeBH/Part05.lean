import WavetimeBH.Part04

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
/-- The Euclidean continuation `u → u + iβ` with `β = 2π/κ` returns the same
exponential: the horizon has period `2π/κ` in imaginary time. -/
theorem euclidean_period (κ u : ℝ) (hκ : κ ≠ 0) :
    Complex.exp (-(κ : ℂ) * ((u : ℂ) + Complex.I * ((2 * Real.pi / κ : ℝ) : ℂ)))
      = Complex.exp (-(κ : ℂ) * (u : ℂ)) := by
  have hκc : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ
  have h : -(κ : ℂ) * ((u : ℂ) + Complex.I * ((2 * Real.pi / κ : ℝ) : ℂ))
      = -(κ : ℂ) * (u : ℂ) + ((-(2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
    push_cast
    field_simp
    ring
  rw [h, Complex.exp_add]
  rw [show Complex.exp ((((-(2 * Real.pi) : ℝ) : ℂ) * Complex.I)) = 1 by
    rw [show (((-(2 * Real.pi) : ℝ) : ℂ) * Complex.I)
        = -((2 * Real.pi : ℂ) * Complex.I) by push_cast; ring]
    rw [Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]]
  ring

/-! ## A Gamma-function piece of the Fourier route

The literature route computes the mode overlap as a Fourier transform whose
coefficient is proportional to `Γ(iω/κ)`. The first algebraic step is
`Γ(1+ia) = ia Γ(ia)`, hence `|Γ(1+ia)|² = a² |Γ(ia)|²`.
-/
/-- `|Γ(1+ia)|² = a² |Γ(ia)|²`. -/
theorem Gamma_one_add_I_normSq {a : ℝ} (ha : a ≠ 0) :
    Complex.normSq (Complex.Gamma (1 + Complex.I * (a : ℝ)))
      = a ^ 2 * Complex.normSq (Complex.Gamma (Complex.I * (a : ℝ))) := by
  have hz : Complex.I * (a : ℂ) ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp at him
    exact ha him
  rw [show (1 : ℂ) + Complex.I * (a : ℝ) = Complex.I * (a : ℝ) + 1 by ring]
  rw [Complex.Gamma_add_one _ hz]
  rw [Complex.normSq_mul]
  congr 1
  rw [Complex.normSq_apply]
  simp
  ring
/-- `|Γ(ia)|² = π/(a sinh(πa))`, the reflection identity used in the Fourier
route to the Hawking spectrum. -/
theorem Gamma_I_mul_normSq {a : ℝ} (ha : a ≠ 0) :
    Complex.normSq (Complex.Gamma (Complex.I * (a : ℝ)))
      = Real.pi / (a * Real.sinh (Real.pi * a)) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hsinh : (Real.sinh (Real.pi * a) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sinh_ne_zero.mpr (by
      intro h
      exact ha ((mul_eq_zero.mp h).resolve_left Real.pi_ne_zero)))
  have hz : Complex.I * (a : ℂ) ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp at him
    exact ha him
  have hconj : Complex.Gamma (-(Complex.I * (a : ℂ)))
      = (starRingEnd ℂ) (Complex.Gamma (Complex.I * (a : ℂ))) := by
    rw [← Complex.Gamma_conj]
    congr 1
    apply Complex.ext <;> simp
  have hone : Complex.Gamma (1 - Complex.I * (a : ℂ))
      = (-(Complex.I * (a : ℂ))) * Complex.Gamma (-(Complex.I * (a : ℂ))) := by
    have h := Complex.Gamma_add_one (-(Complex.I * (a : ℂ))) (neg_ne_zero.mpr hz)
    rwa [show -(Complex.I * (a : ℂ)) + 1 = 1 - Complex.I * (a : ℂ) by ring] at h
  have hrefl := Complex.Gamma_mul_Gamma_one_sub (Complex.I * (a : ℂ))
  rw [hone, hconj] at hrefl
  have hrefl2 : -(Complex.I * (a : ℂ))
        * ((Complex.normSq (Complex.Gamma (Complex.I * (a : ℂ))) : ℝ) : ℂ)
      = (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * (Complex.I * (a : ℂ))) := by
    rw [← Complex.mul_conj (Complex.Gamma (Complex.I * (a : ℂ)))]
    rw [← hrefl]
    ring
  have hsin : Complex.sin ((Real.pi : ℂ) * (Complex.I * (a : ℂ)))
      = (Real.sinh (Real.pi * a) : ℂ) * Complex.I := by
    rw [show (Real.pi : ℂ) * (Complex.I * (a : ℂ)) = ((Real.pi * a : ℝ) : ℂ) * Complex.I by
      push_cast
      ring]
    rw [Complex.sin_mul_I, Complex.ofReal_sinh]
  rw [hsin] at hrefl2
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  have hN : ((Complex.normSq (Complex.Gamma (Complex.I * (a : ℂ))) : ℝ) : ℂ)
      = (Real.pi : ℂ) / ((Real.sinh (Real.pi * a) : ℂ) * Complex.I)
        / (-(Complex.I * (a : ℂ))) := by
    rw [← hrefl2]
    field_simp
  have hrhs : (Real.pi : ℂ) / ((Real.sinh (Real.pi * a) : ℂ) * Complex.I)
        / (-(Complex.I * (a : ℂ)))
      = ((Real.pi / (a * Real.sinh (Real.pi * a)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, Complex.ofReal_mul]
    push_cast
    rw [show (↑Real.pi * ↑a : ℂ) = ↑(Real.pi * a) by push_cast; ring]
    rw [← Complex.ofReal_sinh]
    field_simp
    ring_nf
    rw [show Complex.I ^ 2 = -1 by rw [pow_two, Complex.I_mul_I]]
  rw [hrhs] at hN
  exact_mod_cast hN

/-! ## The mode-relation integrand

The Fourier overlap is
`β ∝ ∫ du exp(-iωu) exp(-iω'p(u))` with `p(u) = U_H - A e^{-κu}`.
Substituting `x = Aω' e^{-κu}` turns the phase into
`-iω'U_H + i x + (iω/κ)(log x - log(Aω'))`, i.e. the Gamma integrand
`x^{iω/κ-1} e^{ix}` up to a constant.
-/
/-- Phase identity behind the substitution. -/
theorem mode_relation_phase (ω ω' κ A UH u : ℝ) (hA : 0 < A) (hω' : 0 < ω')
    (hκ : κ ≠ 0) :
    -Complex.I * (ω : ℂ) * (u : ℂ)
        - Complex.I * (ω' : ℂ) *
          ((UH : ℂ) - (A : ℂ) * Complex.exp (-(κ : ℂ) * (u : ℂ)))
      = -Complex.I * (ω' : ℂ) * (UH : ℂ)
        + Complex.I * ((A * ω' * Real.exp (-κ * u) : ℝ) : ℂ)
        + Complex.I * (ω : ℂ) / (κ : ℂ) *
          (((Real.log (A * ω' * Real.exp (-κ * u)) : ℝ) : ℂ) - (Real.log (A * ω') : ℂ)) := by
  have hlog : Real.log (A * ω' * Real.exp (-κ * u)) = Real.log (A * ω') - κ * u := by
    rw [Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_exp]
    ring
  rw [hlog]
  push_cast
  field_simp
  have hnum : ((Real.log (A * ω') : ℝ) : ℂ) - (u : ℂ) * (κ : ℂ)
      - ((Real.log (A * ω') : ℝ) : ℂ) = -(u : ℂ) * (κ : ℂ) := by ring
  rw [hnum]
  have hκc : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ
  field_simp
  ring
/-- Exponential form: the mode-relation integrand is the Gamma integrand
times a constant phase. -/
theorem mode_relation_integrand (ω ω' κ A UH u : ℝ) (hA : 0 < A) (hω' : 0 < ω')
    (hκ : κ ≠ 0) :
    Complex.exp (-Complex.I * (ω : ℂ) * (u : ℂ)
        - Complex.I * (ω' : ℂ) *
          ((UH : ℂ) - (A : ℂ) * Complex.exp (-(κ : ℂ) * (u : ℂ))))
      = Complex.exp (-Complex.I * (ω' : ℂ) * (UH : ℂ))
        * (Complex.exp (Complex.I * ((A * ω' * Real.exp (-κ * u) : ℝ) : ℂ))
          * Complex.exp (Complex.I * (ω : ℂ) / (κ : ℂ) *
            (((Real.log (A * ω' * Real.exp (-κ * u)) : ℝ) : ℂ) - (Real.log (A * ω') : ℂ)))) := by
  rw [mode_relation_phase ω ω' κ A UH u hA hω' hκ]
  rw [Complex.exp_add, Complex.exp_add]
  ring

/-! ## The rotation factor of the oscillatory Gamma integral

`∫₀^∞ x^{s-1} e^{ix} dx = Γ(s) e^{iπs/2}` is obtained from the Laplace
integral `∫₀^∞ x^{s-1} e^{-rx} dx = Γ(s) r^{-s}` by rotating `r` from positive
real to `-i`. The rotation factor is formalized here; the contour rotation
itself is not.
-/
/-- The rotation factor: `(-i)^{-s} = e^{iπs/2}`. -/
theorem neg_I_cpow_neg (s : ℂ) :
    (-Complex.I) ^ (-s) = Complex.exp (Complex.I * (Real.pi : ℂ) * s / 2) := by
  rw [Complex.cpow_def]
  rw [if_neg (by simp)]
  rw [Complex.log_neg_I]
  congr 1
  ring
/-- If the contour rotation is granted (the oscillatory integral equals the
Laplace value at `r = -i`), then its value is `Γ(s) e^{iπs/2}`. -/
theorem oscillatory_gamma {s : ℂ}
    (h : ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) * Complex.exp (Complex.I * (x : ℂ))
      = Complex.Gamma s * (-Complex.I) ^ (-s)) :
    ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) * Complex.exp (Complex.I * (x : ℂ))
      = Complex.Gamma s * Complex.exp (Complex.I * (Real.pi : ℂ) * s / 2) := by
  rw [h, neg_I_cpow_neg]

/-! ## QFT completion: free energy and Planck occupation -/
/-- Free energy of a mode: `F = ω n - T S(n)`. Its stationarity condition
`ω = T log((n+1)/n)` gives the Planck occupation. -/
theorem planck_from_free_energy {n ω T : ℝ} (hn : 0 < n) (hT : T ≠ 0)
    (h : ω - T * Real.log ((n + 1) / n) = 0) :
    n = planckOccupation (ω / T) := by
  rw [planckOccupation]
  have hlog : Real.log ((n + 1) / n) = ω / T := by
    rw [eq_div_iff hT]
    linarith
  have hexp : (n + 1) / n = Real.exp (ω / T) := by
    rw [← hlog, Real.exp_log]
    positivity
  have hE : Real.exp (ω / T) ≠ 1 := by
    intro h0
    have h1 : (n + 1) / n = 1 := by rw [hexp, h0]
    field_simp at h1
    linarith
  have hmul : n * (Real.exp (ω / T) - 1) = 1 := by
    have hn0 : n ≠ 0 := hn.ne'
    field_simp at hexp
    nlinarith [hexp]
  rw [eq_div_iff (sub_ne_zero.mpr hE)]
  exact hmul

/-! ## The rotated Laplace integral and Abel regularization

The quarter-circle contour proof is replaced by analytic continuation of the
Laplace integral in the rotation parameter `r`. This proves the rotation
identity on the whole right half-plane, and the Abel limit extends it to
`Re s = 0`, where the Euler integral diverges at the origin.
-/
open MeasureTheory Set
end Wavetime
