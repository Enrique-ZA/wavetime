import WavetimeBH.Part06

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
/-- The `s = i a` form of `abel_oscillatory_gamma`, with `e^{iπs/2}` written as
`e^{-πa/2}`. -/
theorem abel_oscillatory_gamma_I_mul {a : ℝ} (ha : a ≠ 0) :
    Tendsto (fun δ : ℝ => ∫ x in Ioi (0 : ℝ),
        (x : ℂ) ^ (Complex.I * (a : ℂ) + (δ : ℂ) - 1) *
          Complex.exp (-(((δ : ℂ) - Complex.I) * (x : ℂ))))
      (𝓝[>] (0 : ℝ))
      (𝓝 (Complex.Gamma (Complex.I * (a : ℂ)) *
        Complex.exp (-(Real.pi * a) / 2))) := by
  have hs0 : Complex.I * (a : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (by exact_mod_cast ha)
  have hmain := abel_oscillatory_gamma (s := Complex.I * (a : ℂ)) (by simp) hs0
  have harg : Complex.I * (Real.pi : ℂ) * (Complex.I * (a : ℂ)) / 2
      = -((Real.pi : ℂ) * (a : ℂ)) / 2 := by
    calc
      Complex.I * (Real.pi : ℂ) * (Complex.I * (a : ℂ)) / 2
          = ((Real.pi : ℂ) * (a : ℂ)) * (Complex.I * Complex.I) / 2 := by ring
      _ = -((Real.pi : ℂ) * (a : ℂ)) / 2 := by rw [Complex.I_mul_I]; ring
  rw [harg] at hmain
  have hcast : Complex.exp (-(Real.pi * a) / 2 : ℂ) = (Real.exp (-(Real.pi * a) / 2) : ℂ) := by
    push_cast; rfl
  simpa only [Complex.ofReal_exp, Complex.ofReal_div, Complex.ofReal_neg,
    Complex.ofReal_mul, Complex.ofReal_ofNat] using hmain


/-! ## Mode algebra and the single-mode vacuum -/
/-- Annihilation operator on the polynomial (Bargmann) model: derivative. -/
noncomputable def modeAnnih (p : Polynomial ℝ) : Polynomial ℝ := p.derivative
/-- Creation operator: multiplication by `X`. -/
noncomputable def modeCreate (p : Polynomial ℝ) : Polynomial ℝ := Polynomial.X * p
/-- Number operator `N = a† a`. -/
noncomputable def modeNumber (p : Polynomial ℝ) : Polynomial ℝ :=
  Polynomial.X * p.derivative
/-- Canonical commutator `[a, a†] = 1`. -/
theorem mode_commutator (p : Polynomial ℝ) :
    modeAnnih (modeCreate p) - modeCreate (modeAnnih p) = p := by
  simp only [modeAnnih, modeCreate]
  rw [Polynomial.derivative_mul, Polynomial.derivative_X]
  ring
/-- `[N, a] = -a`. -/
theorem modeNumber_comm_annih (p : Polynomial ℝ) :
    modeNumber (modeAnnih p) - modeAnnih (modeNumber p) = - modeAnnih p := by
  simp only [modeNumber, modeAnnih]
  rw [Polynomial.derivative_mul, Polynomial.derivative_X]
  ring
/-- `[N, a†] = a†`. -/
theorem modeNumber_comm_create (p : Polynomial ℝ) :
    modeNumber (modeCreate p) - modeCreate (modeNumber p) = modeCreate p := by
  simp only [modeNumber, modeCreate]
  rw [Polynomial.derivative_mul, Polynomial.derivative_X]
  ring
/-- Creation raises the monomial index. -/
theorem modeCreate_X_pow (n : ℕ) :
    modeCreate (Polynomial.X ^ n) = Polynomial.X ^ (n + 1) := by
  unfold modeCreate
  rw [pow_succ']
/-- Annihilation lowers the monomial index. -/
theorem modeAnnih_X_pow_succ (n : ℕ) :
    modeAnnih (Polynomial.X ^ (n + 1)) = Polynomial.C ((n : ℝ) + 1) * Polynomial.X ^ n := by
  unfold modeAnnih
  rw [Polynomial.derivative_X_pow_succ]
/-- The monomials are number eigenstates with eigenvalue `n+1`. -/
theorem modeNumber_X_pow_succ (n : ℕ) :
    modeNumber (Polynomial.X ^ (n + 1)) = Polynomial.C ((n : ℝ) + 1) * Polynomial.X ^ (n + 1) := by
  unfold modeNumber
  rw [Polynomial.derivative_X_pow_succ]
  rw [pow_succ']
  ring
/-- The vacuum is annihilated. -/
theorem modeAnnih_one : modeAnnih (1 : Polynomial ℝ) = 0 := by
  simp [modeAnnih]
/-- The vacuum has no quanta. -/
theorem modeNumber_one : modeNumber (1 : Polynomial ℝ) = 0 := by
  simp [modeNumber]
/-- Any state annihilated by `a` is a constant: the vacuum sector is one
dimensional. -/
theorem mode_vacuum_unique {p : Polynomial ℝ} (h : modeAnnih p = 0) :
    p = Polynomial.C (p.coeff 0) :=
  Polynomial.eq_C_of_derivative_eq_zero h

/-! ## The derivative of the mode entropy -/
/-- `S'(n) = log((n+1)/n)`: the derivative of the mode entropy. -/
theorem thermalEntropy_hasDerivAt {n : ℝ} (hn : 0 < n) :
    HasDerivAt thermalEntropy (Real.log ((n + 1) / n)) n := by
  have hn1 : (n + 1) ≠ 0 := by positivity
  have hA : HasDerivAt (fun m : ℝ => (m + 1) * Real.log (m + 1))
      (Real.log (n + 1) + 1) n := by
    have h1 : HasDerivAt (fun m : ℝ => m + 1) 1 n := by
      simpa using (hasDerivAt_id n).add_const 1
    have h2 : HasDerivAt (fun m : ℝ => Real.log (m + 1)) ((n + 1)⁻¹) n := by
      have hlog := h1.log hn1
      simpa using hlog
    have hmul := h1.mul h2
    convert hmul using 1
    rw [one_mul, mul_inv_cancel₀ hn1]
  have hB : HasDerivAt (fun m : ℝ => m * Real.log m) (Real.log n + 1) n := by
    have hlog := Real.hasDerivAt_log hn.ne'
    have hmul := (hasDerivAt_id n).mul hlog
    convert hmul using 1
    · funext m; rfl
    · simp only [id_eq, one_mul]
      rw [mul_inv_cancel₀ hn.ne']
  have hsub := hA.sub hB
  change HasDerivAt thermalEntropy
    (Real.log (n + 1) + 1 - (Real.log n + 1)) n at hsub
  convert hsub using 1
  rw [Real.log_div (by positivity) hn.ne']
  ring
/-- Free energy of a mode, `F(n) = ω n - T S(n)`. -/
noncomputable def freeEnergy (ω T n : ℝ) : ℝ := ω * n - T * thermalEntropy n
/-- Stationarity of the free energy: `F'(n) = ω - T log((n+1)/n)`. -/
theorem freeEnergy_hasDerivAt {n ω T : ℝ} (hn : 0 < n) :
    HasDerivAt (fun m => freeEnergy ω T m) (ω - T * Real.log ((n + 1) / n)) n := by
  have h1 : HasDerivAt (fun m : ℝ => ω * m) ω n := by
    simpa using (hasDerivAt_id n).const_mul ω
  have h2 : HasDerivAt (fun m : ℝ => T * thermalEntropy m)
      (T * Real.log ((n + 1) / n)) n :=
    (thermalEntropy_hasDerivAt hn).const_mul T
  have h := h1.sub h2
  unfold freeEnergy
  convert h using 1
/-- A stationary point of the free energy is the Planck occupation. -/
theorem planck_from_stationarity {n ω T : ℝ} (hn : 0 < n) (hT : T ≠ 0)
    (h : ω - T * Real.log ((n + 1) / n) = 0) :
    n = planckOccupation (ω / T) :=
  planck_from_free_energy hn hT h

/-! ## Thermal weights and regularization -/
/-- Boltzmann weight of level `n` at inverse temperature `β` and frequency `ω`. -/
noncomputable def thermalWeight (β ω : ℝ) (n : ℕ) : ℝ :=
  (1 - Real.exp (-(β * ω))) * Real.exp (-(β * ω)) ^ n
theorem exp_neg_lt_one {x : ℝ} (hx : 0 < x) : Real.exp (-x) < 1 := by
  rw [Real.exp_lt_one_iff]
  linarith
/-- The Boltzmann weights are normalized. -/
theorem thermalWeight_normalized {β ω : ℝ} (h : 0 < β * ω) :
    (∑' n : ℕ, thermalWeight β ω n) = 1 := by
  have hr : ‖Real.exp (-(β * ω))‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact exp_neg_lt_one h
  have hlt : Real.exp (-(β * ω)) < 1 := exp_neg_lt_one h
  unfold thermalWeight
  rw [tsum_mul_left, tsum_geometric_of_norm_lt_one hr]
  have hne : (1 - Real.exp (-(β * ω))) ≠ 0 := by
    intro h0
    have : Real.exp (-(β * ω)) = 1 := by linarith
    rw [this] at hlt
    exact lt_irrefl 1 hlt
  field_simp
/-- The mean occupation of the Boltzmann distribution is the Planck
occupation. -/
theorem thermalWeight_mean {β ω : ℝ} (h : 0 < β * ω) :
    (∑' n : ℕ, (n : ℝ) * thermalWeight β ω n)
      = 1 / (Real.exp (β * ω) - 1) := by
  have hr : ‖Real.exp (-(β * ω))‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact exp_neg_lt_one h
  have hlt : Real.exp (-(β * ω)) < 1 := exp_neg_lt_one h
  have hne : (1 - Real.exp (-(β * ω))) ≠ 0 := by
    intro h0
    have : Real.exp (-(β * ω)) = 1 := by linarith
    rw [this] at hlt
    exact lt_irrefl 1 hlt
  have hfac : ∀ n : ℕ,
      (n : ℝ) * thermalWeight β ω n
        = (1 - Real.exp (-(β * ω))) * ((n : ℝ) * Real.exp (-(β * ω)) ^ n) := by
    intro n
    unfold thermalWeight
    ring
  simp_rw [hfac]
  rw [tsum_mul_left, tsum_coe_mul_geometric_of_norm_lt_one hr]
  rw [Real.exp_neg]
  have hexp : Real.exp (β * ω) ≠ 0 := Real.exp_ne_zero _
  field_simp
/-- Detailed balance: `w_{n+1} = e^{-βω} w_n`. -/
theorem thermalWeight_succ (β ω : ℝ) (n : ℕ) :
    thermalWeight β ω (n + 1) = Real.exp (-(β * ω)) * thermalWeight β ω n := by
  unfold thermalWeight
  rw [pow_succ]
  ring
/-- The mean occupation is the Planck occupation at `x = βω`. -/
theorem thermalWeight_mean_eq_planckOccupation {β ω : ℝ} (h : 0 < β * ω) :
    (∑' n : ℕ, (n : ℝ) * thermalWeight β ω n) = planckOccupation (β * ω) := by
  rw [thermalWeight_mean h]
  rfl
/-- Abel-regulated zero-point energy of a mode tower: `½ Σ n e^{-εn}`. -/
noncomputable def zeroPointAbel (ε : ℝ) : ℝ :=
  (1 / 2) * ∑' n : ℕ, (n : ℝ) * Real.exp (-ε) ^ n
theorem tendsto_one_sub_exp_neg_div :
    Tendsto (fun ε : ℝ => (1 - Real.exp (-ε)) / ε) (𝓝[≠] 0) (𝓝 1) := by
  have h0 : Tendsto (fun x : ℝ => (Real.exp x - 1) / x) (𝓝[≠] 0) (𝓝 1) := by
    have hslope := (Real.hasDerivAt_exp 0).tendsto_slope
    rw [slope_fun_def_field] at hslope
    simpa [Real.exp_zero] using hslope
  have hneg : Tendsto (fun ε : ℝ => -ε) (𝓝[≠] 0) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · simpa using ((tendsto_id (α := ℝ)).neg.mono_left
        (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := {0}ᶜ)))
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      simpa using hε
  have hcomp := h0.comp hneg
  convert hcomp using 1
  funext ε
  simp only [Function.comp_apply]
  rw [div_neg, ← neg_div, show -(Real.exp (-ε) - 1) = 1 - Real.exp (-ε) by ring]
end Wavetime
