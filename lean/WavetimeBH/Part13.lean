import WavetimeBH.Part12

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
theorem freeEnergyQuartic_hessian (a b J : ℝ) :
    deriv (fun J => deriv (freeEnergyQuartic a b) J) J = a + 3 * b * J ^ 2 := by
  have h : (fun J => deriv (freeEnergyQuartic a b) J) = fun J => a * J + b * J ^ 3 := by
    funext J
    exact freeEnergyQuartic_deriv a b J
  rw [h]
  have h2 : (fun J : ℝ => a * J + b * J ^ 3)
      = (fun J => a * J) + (fun J => b * J ^ 3) := by
    funext J
    simp
  rw [h2]
  rw [deriv_add (by fun_prop) (by fun_prop)]
  rw [deriv_const_mul _ (by fun_prop), deriv_const_mul _ (by fun_prop)]
  rw [deriv_id'', deriv_pow_field]
  simp
  ring
/-- At a nonzero critical point `J² = -a/b`, the Hessian is `-2a`, the
opposite sign to the Hessian at the origin. -/
theorem freeEnergyQuartic_hessian_extremum {a b J : ℝ} (hb : b ≠ 0) (hJ : J ^ 2 = -a / b) :
    deriv (fun J => deriv (freeEnergyQuartic a b) J) J = -2 * a := by
  rw [freeEnergyQuartic_hessian, hJ]
  field_simp
  ring
/-- The charge at the symmetric pair of extrema is opposite to the charge at
the origin: the spectrum is not a single fixed label. -/
theorem thermoQ_quartic_extrema {a b J : ℝ} (hb : b ≠ 0) (hJ : J ^ 2 = -a / b) :
    thermoQ (deriv (fun J => deriv (freeEnergyQuartic a b) J) J)
      = -thermoQ (deriv (fun J => deriv (freeEnergyQuartic a b) J) 0) := by
  rw [freeEnergyQuartic_hessian_extremum hb hJ, freeEnergyQuartic_hessian]
  norm_num
  rcases lt_trichotomy a 0 with h | h | h
  · rw [thermoQ_neg h, thermoQ_pos (by linarith)]
    norm_num
  · rw [h]
    simp [thermoQ]
  · rw [thermoQ_pos h, thermoQ_neg (by linarith)]
/-- The broken-phase radius, `J = √(-a/b)` for `a<0<b`. -/
noncomputable def quarticBrokenJ (a b : ℝ) : ℝ := Real.sqrt (-a / b)
theorem quarticBrokenJ_sq {a b : ℝ} (ha : a ≤ 0) (hb : 0 < b) :
    quarticBrokenJ a b ^ 2 = -a / b := by
  unfold quarticBrokenJ
  apply Real.sq_sqrt
  exact div_nonneg (by linarith) hb.le
/-- In the symmetric phase (`a>0`) the only charge is `+1`. -/
theorem quartic_degree_symmetric {a : ℝ} (ha : 0 < a) : thermoQ a = 1 :=
  thermoQ_pos ha
/-- In the broken phase the charges at the three extrema sum to `+1`: the
degree of the gradient map is one, independent of `a`. -/
theorem quartic_degree_broken {a : ℝ} (ha : a < 0) :
    thermoQ a + thermoQ (-2 * a) + thermoQ (-2 * a) = 1 := by
  have h1 : thermoQ a = -1 := thermoQ_neg ha
  have h2 : thermoQ (-2 * a) = 1 := thermoQ_pos (by linarith)
  rw [h1, h2]
  norm_num
/-- At the critical parameter the charge is zero: the extremum is degenerate. -/
theorem quartic_degree_critical : thermoQ 0 = 0 := thermoQ_zero

/-! ## Weave microstates from horizon dynamics -/
/-- The number of angular modes with `l < n` is `n²`, since shell `l` has
`2l+1` modes. This is the horizon mode spectrum of the tick field. -/
theorem sum_odd_eq_sq (n : ℕ) : (∑ k ∈ Finset.range n, (2 * k + 1)) = n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring
/-- The entropy density of a horizon is fixed by the first law and the Hawking
temperature: with `dM/dA = κ/(8πG)` and `dS = c² dM/T`, `T = ℏκ/(2π k_B c)`,
one gets `dS/dA = c³ k_B/(4Gℏ) = k_B/(4 l_P²)`. -/
theorem entropy_density_from_first_law {G hbar c κ kB T dMdA dSdA : ℝ}
    (hG : 0 < G) (hhbar : 0 < hbar) (hc : 0 < c) (hκ : 0 < κ) (hkB : 0 < kB)
    (hT : T = hbar * κ / (2 * Real.pi * kB * c))
    (hfirst : dMdA = κ / (8 * Real.pi * G))
    (hsecond : dSdA = c ^ 2 * dMdA / T) :
    dSdA = c ^ 3 * kB / (4 * G * hbar) := by
  rw [hT] at hsecond
  rw [hfirst] at hsecond
  rw [hsecond]
  field_simp
  ring
/-- Integrating the density from zero area: `S(A) = S(0) + A c³k_B/(4Gℏ)`.
The entropy of a horizon is linear in its area, so the Planck-area cell
counts are uniform. -/
theorem entropy_eq_area (S : ℝ → ℝ) {A G hbar c kB S0 : ℝ}
    (hS0 : S 0 = S0)
    (hderiv : deriv S = fun _ => c ^ 3 * kB / (4 * G * hbar))
    (hdiff : ∀ x ∈ Set.uIcc 0 A, DifferentiableAt ℝ S x) :
    S A = S0 + A * (c ^ 3 * kB / (4 * G * hbar)) := by
  have hcont : ContinuousOn (fun _ : ℝ => c ^ 3 * kB / (4 * G * hbar)) (Set.uIcc 0 A) :=
    continuous_const.continuousOn
  have h := intervalIntegral.integral_deriv_eq_sub' S hderiv hdiff hcont
  rw [intervalIntegral.integral_const] at h
  simp only [sub_zero, smul_eq_mul] at h
  linarith
/-- Adding one unit of winding multiplies the microstate count by the
degeneracy of the new shell, `e^{4π(2N+1)}`: the shell has `2N+1` angular
modes and each contributes `e^{4π}`. -/
theorem horizonMicrostates_mul_spacing (N : ℝ) :
    horizonMicrostates (N + 1)
      = horizonMicrostates N * Real.exp (4 * Real.pi * (2 * N + 1)) := by
  unfold horizonMicrostates
  rw [← Real.exp_add]
  congr 1
  ring
/-- Shell decomposition of the microstate count: `Ω(n) = ∏_{k<n} e^{4π(2k+1)}`.
Each shell contributes one factor per angular mode. -/
theorem horizonMicrostates_prod (n : ℕ) :
    horizonMicrostates n
      = ∏ k ∈ Finset.range n, Real.exp (4 * Real.pi * (2 * k + 1)) := by
  induction n with
  | zero => simp [horizonMicrostates]
  | succ n ih =>
    push_cast
    rw [horizonMicrostates_mul_spacing, ih, Finset.prod_range_succ]
/-- The exponent of the microstate count is the total angular-mode count
times `4π`: `log Ω(n) = 4π n² = 4π × #modes`. -/
theorem horizonMicrostates_log_eq_modes (n : ℕ) :
    Real.log (horizonMicrostates n) = 4 * Real.pi * (∑ k ∈ Finset.range n, (2 * k + 1)) := by
  unfold horizonMicrostates
  rw [Real.log_exp, sum_odd_eq_sq]
  push_cast
  ring
noncomputable def euclideanPeriod (κ : ℝ) : ℝ := 2 * Real.pi / κ
/-- Regularity of the Euclidean mode `e^{iωτ}` at the horizon forces
`ω · β ∈ 2πℤ`: the mode frequency is an integer multiple of the surface
gravity. -/
theorem euclidean_mode_frequency {κ ω : ℝ} (hκ : 0 < κ) {m : ℤ}
    (hm : ω * euclideanPeriod κ = 2 * Real.pi * (m : ℝ)) : ω = (m : ℝ) * κ := by
  have h2 : 2 * Real.pi ≠ 0 := by positivity
  unfold euclideanPeriod at hm
  field_simp at hm
  linarith
/-- The Euclidean action of the horizon mode of order `m` is `βω = 2πm`. -/
theorem euclidean_mode_action {κ : ℝ} (hκ : 0 < κ) (m : ℝ) :
    (m * κ) * euclideanPeriod κ = 2 * Real.pi * m := by
  unfold euclideanPeriod
  field_simp
/-- The first horizon mode (`m = 1`) has Euclidean action `βκ = 2π`:
one quantum per polarization. -/
theorem horizon_mode_action {κ : ℝ} (hκ : 0 < κ) :
    κ * euclideanPeriod κ = 2 * Real.pi := by
  have h := euclidean_mode_action hκ 1
  simpa using h
/-- Two polarizations per horizon mode (the two TT polarizations of the
tensor sector): the per-mode Euclidean action is `2 × 2π = 4π`, which is the
per-mode entropy used in `horizonMicrostates_prod`. -/
theorem per_mode_entropy_eq_two_polarizations {κ : ℝ} (hκ : 0 < κ) :
    4 * Real.pi = κ * euclideanPeriod κ + κ * euclideanPeriod κ := by
  rw [horizon_mode_action hκ]
  ring
/-- The Hawking temperature is `c²` over the mass derivative of the physical
entropy `S_phys = k_B S`: `T = (∂S_phys/∂E)⁻¹` with `E = M c²`. -/
theorem hawkingTemperature_eq_inv_entropy_deriv {G hbar c M kB : ℝ}
    (hG : 0 < G) (hhbar : 0 < hbar) (hc : 0 < c) (hM : 0 < M) (hkB : 0 < kB) :
    hawkingTemperature hbar c G M kB
      = c ^ 2 / deriv (fun M => kB * bekensteinHawkingEntropy G hbar c M) M := by
  have hfun : (fun M => kB * bekensteinHawkingEntropy G hbar c M)
      = fun M => kB * (4 * Real.pi * G * M ^ 2 / (hbar * c)) := by
    funext M
    rw [bekensteinHawkingEntropy_eq hG hhbar hc]
  have hderiv : deriv (fun M => kB * bekensteinHawkingEntropy G hbar c M) M
      = 8 * Real.pi * G * kB * M / (hbar * c) := by
    rw [hfun]
    have h : (fun M => kB * (4 * Real.pi * G * M ^ 2 / (hbar * c)))
        = fun M => (kB * 4 * Real.pi * G / (hbar * c)) * M ^ 2 := by
      funext M; ring
    rw [h, deriv_const_mul _ (by fun_prop), deriv_pow_field]
    ring
  rw [hderiv]
  unfold hawkingTemperature
  field_simp
/-- The Smarr relation for the Schwarzschild horizon:
`M c² = 2 T S_phys`, which follows from `S ∝ M²` and the first law. -/
theorem horizon_smarr {G hbar c M kB : ℝ} (hG : 0 < G) (hhbar : 0 < hbar)
    (hc : 0 < c) (hM : 0 < M) (hkB : 0 < kB) :
    M * c ^ 2
      = 2 * hawkingTemperature hbar c G M kB
        * (kB * bekensteinHawkingEntropy G hbar c M) := by
  rw [bekensteinHawkingEntropy_eq hG hhbar hc]
  unfold hawkingTemperature
  field_simp
  ring
/-- **On-shell Euclidean action equals the entropy.** With
`I_E = βE - S_phys` and the Smarr relation `E = 2 T S_phys`, one gets
`I_E = S_phys`: the saddle value of the horizon partition function is
`Z = e^{-I_E} = e^{-S_phys}`. -/
theorem euclideanAction_eq_entropy {G hbar c M kB : ℝ} (hG : 0 < G)
    (hhbar : 0 < hbar) (hc : 0 < c) (hM : 0 < M) (hkB : 0 < kB) :
    M * c ^ 2 / hawkingTemperature hbar c G M kB
        - kB * bekensteinHawkingEntropy G hbar c M
      = kB * bekensteinHawkingEntropy G hbar c M := by
  have h := horizon_smarr hG hhbar hc hM hkB
  have hT : hawkingTemperature hbar c G M kB ≠ 0 := by
    unfold hawkingTemperature
    positivity
  field_simp
  linarith [h]
/-- The horizon partition function at winding `N` is the inverse microstate
count: `Z = e^{-S} = 1/Ω`. -/
theorem horizon_partition_eq_inv_microstates {G hbar c : ℝ} (hG : 0 < G)
    (hhbar : 0 < hbar) (hc : 0 < c) (N : ℝ) :
    Real.exp (-(bekensteinHawkingEntropy G hbar c (N * planckMass hbar c G)))
      = (horizonMicrostates N)⁻¹ := by
  rw [bekensteinHawkingEntropy_eq_log_microstates hG hhbar hc N, Real.exp_neg,
    Real.exp_log (horizonMicrostates_pos N)]

/-! ## The actual charge of a Kerr horizon -/
/-- The mass function of a Kerr horizon in terms of entropy and angular
momentum: `M² = S/(4π) + πJ²/S`. At `J = 0` this is Schwarzschild
(`S = 4πM²`); at extremality `S = 2πM² = 2πJ`. -/
noncomputable def kerrU (S J : ℝ) : ℝ := S / (4 * Real.pi) + Real.pi * J ^ 2 / S
/-- Kerr mass `M = √(S/(4π) + πJ²/S)`. -/
noncomputable def kerrMass (S J : ℝ) : ℝ := Real.sqrt (kerrU S J)
/-- The horizon temperature `T = ∂M/∂S`. -/
noncomputable def kerrTemperature (S J : ℝ) : ℝ :=
  (1 / (4 * Real.pi) - Real.pi * J ^ 2 / S ^ 2) / (2 * Real.sqrt (kerrU S J))
end Wavetime
