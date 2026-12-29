import WavetimeBH.Part14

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
/-- **Firewall dichotomy, quantum form.** If the horizon is smooth (`AB` is a
Bell pair) then the late mode `B` cannot also be maximally entangled with the
early radiation `R`: the `BR` marginal cannot be a Bell pair. This is the
AMPS trilemma with unitarity (`BR` pure) and smoothness (`AB` pure) as the
two incompatible legs. -/
theorem amps_firewall (T : TriAmp)
    (hAB : ∀ i j i' j', rhoAB T i j i' j' = bellProj i j i' j') :
    ¬ (∀ j k j' k', rhoBR T j k j' k' = bellProj j k j' k') := by
  intro hBR
  have hmono := amps_monogamy T hAB
  have hzero := amps_bell_offdiag T hAB
  have h1 : rhoBR T 0 0 1 1 = 1/2 := by
    simpa [bellProj] using hBR 0 0 1 1
  have h2 : rhoBR T 0 0 1 1 = rhoB T 0 1 * rhoR T 0 1 := hmono 0 0 1 1
  have hB01 : rhoB T 0 1 = 0 := by
    simp [rhoB, Fin.sum_univ_two, hzero 0 1 (by decide), hzero 1 0 (by decide)]
  rw [h2, hB01] at h1
  simp at h1
open Filter Topology
noncomputable def vanVleckRadial (h : ℝ → ℝ) (r : ℝ) : ℝ := r ^ 3 / h r
noncomputable def hadamardURadial (h : ℝ → ℝ) (r : ℝ) : ℝ := Real.sqrt (vanVleckRadial h r)
noncomputable def divRadial (h : ℝ → ℝ) (V : ℝ → ℝ) (r : ℝ) : ℝ :=
  (1 / h r) * deriv (fun r => h r * V r) r
noncomputable def box4RadialGeneral (h : ℝ → ℝ) (F : ℝ → ℝ) (r : ℝ) : ℝ :=
  (1 / h r) * deriv (fun r => h r * deriv F r) r
theorem deriv_id_pow (n : ℕ) (x : ℝ) :
    deriv (fun y : ℝ => y ^ n) x = (n : ℝ) * x ^ (n - 1) := by
  have h : (fun y : ℝ => y ^ n) = (fun y : ℝ => y) ^ n := rfl
  rw [h, deriv_pow (by fun_prop)]
  simp
theorem vanVleck_transport_radial {h : ℝ → ℝ} {r : ℝ} (hr : 0 < r) (hh : 0 < h r)
    (hc : ContinuousAt h r) :
    divRadial h (fun x => vanVleckRadial h x * x) r = 4 * vanVleckRadial h r := by
  have hhne : h r ≠ 0 := hh.ne'
  have hcont : ∀ᶠ x in 𝓝 r, h x ≠ 0 := hc.eventually (isOpen_ne.mem_nhds hhne)
  have heq : (fun x => h x * (vanVleckRadial h x * x)) =ᶠ[𝓝 r] fun x => x ^ 4 := by
    filter_upwards [hcont] with x hx
    unfold vanVleckRadial
    field_simp
  have hderiv : deriv (fun x => h x * (vanVleckRadial h x * x)) r = 4 * r ^ 3 := by
    rw [heq.deriv_eq, deriv_id_pow]
    norm_num
  unfold divRadial
  rw [hderiv]
  unfold vanVleckRadial
  field_simp
theorem box4RadialGeneral_sigma {h : ℝ → ℝ} {r : ℝ} (hd : DifferentiableAt ℝ h r)
    (hh : h r ≠ 0) :
    box4RadialGeneral h (fun x => x ^ 2 / 2) r = 1 + r * deriv h r / h r := by
  unfold box4RadialGeneral
  have h1 : deriv (fun x : ℝ => x ^ 2 / 2) = fun x => x := by
    funext x
    rw [show (fun y : ℝ => y ^ 2 / 2) = fun y => (1 / 2) * y ^ 2 by funext y; ring]
    rw [deriv_const_mul (1 / 2) (by fun_prop)]
    rw [deriv_id_pow]
    ring
  rw [h1]
  have h2 : deriv (fun x : ℝ => h x * x) r = deriv h r * r + h r := by
    rw [show (fun x : ℝ => h x * x) = h * fun x => x from rfl]
    have := deriv_mul hd (by fun_prop : DifferentiableAt ℝ (fun x : ℝ => x) r)
    simpa using this
  rw [h2]
  field_simp
  ring
theorem vanVleck_radial_eq {h : ℝ → ℝ} {r : ℝ} (_hr : 0 < r) (hh : 0 < h r)
    (hd : DifferentiableAt ℝ h r) :
    r * deriv (vanVleckRadial h) r
      + (box4RadialGeneral h (fun x => x ^ 2 / 2) r - 4) * vanVleckRadial h r = 0 := by
  have hhne : h r ≠ 0 := hh.ne'
  have hderiv : deriv (vanVleckRadial h) r
      = (3 * r ^ 2 * h r - r ^ 3 * deriv h r) / h r ^ 2 := by
    unfold vanVleckRadial
    have hd3 : DifferentiableAt ℝ (fun x : ℝ => x ^ 3) r := by fun_prop
    have := deriv_div hd3 hd hhne
    rw [deriv_id_pow] at this
    norm_num at this
    rw [show (fun r : ℝ => r ^ 3 / h r) = (fun x => x ^ 3) / h from rfl]
    exact this
  rw [hderiv, box4RadialGeneral_sigma hd hhne]
  unfold vanVleckRadial
  field_simp
  ring
theorem hadamard_transport_of_vanVleck {Δ B C : ℝ} (hΔ : 0 < Δ)
    (h : B * Δ + C = 4 * Δ) :
    2 * (C / (2 * Real.sqrt Δ)) + (B - 4) * Real.sqrt Δ = 0 := by
  have hU : Real.sqrt Δ ≠ 0 := (Real.sqrt_pos.mpr hΔ).ne'
  have hsq : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt hΔ.le
  have hmain : C + (B - 4) * Δ = 0 := by nlinarith
  have hkey : 2 * (C / (2 * Real.sqrt Δ)) + (B - 4) * Real.sqrt Δ
      = (C + (B - 4) * Δ) / Real.sqrt Δ := by
    field_simp
    ring_nf
    rw [hsq]
    ring
  rw [hkey, hmain]
  simp
theorem hadamard_transport_radial {h : ℝ → ℝ} {r : ℝ} (hr : 0 < r) (hh : 0 < h r)
    (_hc : ContinuousAt h r) (hd : DifferentiableAt ℝ h r) :
    2 * (r * deriv (hadamardURadial h) r)
      + (box4RadialGeneral h (fun x => x ^ 2 / 2) r - 4) * hadamardURadial h r = 0 := by
  have hΔpos : 0 < vanVleckRadial h r := by
    unfold vanVleckRadial
    positivity
  have hΔne : vanVleckRadial h r ≠ 0 := hΔpos.ne'
  have hdiffΔ : DifferentiableAt ℝ (vanVleckRadial h) r := by
    unfold vanVleckRadial
    exact (by fun_prop : DifferentiableAt ℝ (fun x : ℝ => x ^ 3) r).div hd hh.ne'
  have hderivU : deriv (hadamardURadial h) r
      = deriv (vanVleckRadial h) r / (2 * hadamardURadial h r) := by
    unfold hadamardURadial
    exact deriv_sqrt hdiffΔ hΔne
  have hΔeq := vanVleck_radial_eq hr hh hd
  have hsq : hadamardURadial h r ^ 2 = vanVleckRadial h r := by
    unfold hadamardURadial
    exact Real.sq_sqrt hΔpos.le
  rw [hderivU]
  have hkey : 2 * (r * (deriv (vanVleckRadial h) r / (2 * hadamardURadial h r)))
      + (box4RadialGeneral h (fun x => x ^ 2 / 2) r - 4) * hadamardURadial h r
      = (r * deriv (vanVleckRadial h) r
          + (box4RadialGeneral h (fun x => x ^ 2 / 2) r - 4) * vanVleckRadial h r)
        / hadamardURadial h r := by
    field_simp
    ring_nf
    rw [hsq]
    ring
  rw [hkey, hΔeq]
  simp
open Filter Topology Polynomial
open scoped BigOperators
theorem deriv_id_pow' (n : ℕ) (x : ℝ) :
    deriv (fun y : ℝ => y ^ n) x = (n : ℝ) * x ^ (n - 1) := by
  have h : (fun y : ℝ => y ^ n) = (fun y : ℝ => y) ^ n := rfl
  rw [h, deriv_pow (by fun_prop)]
  simp
theorem differentiableAt_eval_polynomial (p : Polynomial ℝ) (s : ℝ) :
    DifferentiableAt ℝ (fun x => p.eval x) s := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      have hfun : (fun x => (p + q).eval x) = (fun x => p.eval x) + (fun x => q.eval x) := by
        funext x; simp
      rw [hfun]
      exact hp.add hq
  | monomial n a =>
      have h : (fun x : ℝ => (Polynomial.monomial n a).eval x) = fun x => a * x ^ n := by
        funext x; simp
      rw [h]
      fun_prop
theorem deriv_eval_polynomial (p : Polynomial ℝ) (s : ℝ) :
    deriv (fun x => p.eval x) s = p.derivative.eval s := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      have hfun : (fun x => (p + q).eval x) = (fun x => p.eval x) + (fun x => q.eval x) := by
        funext x; simp
      rw [hfun, deriv_add (differentiableAt_eval_polynomial p s) (differentiableAt_eval_polynomial q s)]
      rw [hp, hq, derivative_add, eval_add]
  | monomial n a =>
      have h : (fun x : ℝ => (Polynomial.monomial n a).eval x) = fun x => a * x ^ n := by
        funext x; simp
      rw [h, deriv_const_mul _ (by fun_prop), deriv_id_pow']
      rw [Polynomial.derivative_monomial]
      simp
      ring
abbrev TriAmpD (d e : ℕ) := Fin d → Fin d → Fin e → ℂ
/-- The `AB` marginal. -/
noncomputable def rhoABD {d e : ℕ} (T : TriAmpD d e) (i j i' j' : Fin d) : ℂ :=
  ∑ k, T i j k * star (T i' j' k)
/-- The `BR` marginal. -/
noncomputable def rhoBRD {d e : ℕ} (T : TriAmpD d e) (j : Fin d) (k : Fin e)
    (j' : Fin d) (k' : Fin e) : ℂ :=
  ∑ i, T i j k * star (T i j' k')
/-- The `B` marginal. -/
noncomputable def rhoBD {d e : ℕ} (T : TriAmpD d e) (j j' : Fin d) : ℂ :=
  ∑ i, ∑ k, T i j k * star (T i j' k)
/-- The `R` marginal. -/
noncomputable def rhoRD {d e : ℕ} (T : TriAmpD d e) (k k' : Fin e) : ℂ :=
  ∑ i, ∑ j, T i j k * star (T i j k')
/-- The projector on the maximally entangled state `(1/√d) ∑ᵢ |ii⟩`. -/
noncomputable def bellProjD (d : ℕ) (i j i' j' : Fin d) : ℂ :=
  if i = j ∧ i' = j' then ((1 / (d : ℝ) : ℝ) : ℂ) else 0
theorem re_mul_star (z : ℂ) : (z * star z).re = Complex.normSq z := by
  simp only [Complex.normSq_apply, Complex.star_def, Complex.mul_re, Complex.conj_re,
    Complex.conj_im]
  ring
theorem amps_bell_diag_mode {d e : ℕ} [NeZero d] [NeZero e]
    (T : TriAmpD d e)
    (hAB : ∀ i j i' j', rhoABD T i j i' j' = bellProjD d i j i' j') :
    ∀ i j : Fin d, (∑ k, Complex.normSq (T i j k))
      = if i = j then (1 : ℝ) / d else 0 := by
    intro i j
    have h := hAB i j i j
    simp only [rhoABD, bellProjD] at h
    have hre := congrArg Complex.re h
    simp only [Complex.re_sum, re_mul_star] at hre
    by_cases hij : i = j
    · have hre' : (∑ k, Complex.normSq (T i j k)) = 1 / (d : ℝ) := by
        simpa [hij] using hre
      rwa [if_pos hij]
    · have hre' : (∑ k, Complex.normSq (T i j k)) = 0 := by
        simpa [hij] using hre
      rwa [if_neg hij]
theorem amps_bell_offdiag_mode {d e : ℕ} [NeZero d] [NeZero e]
    (T : TriAmpD d e)
    (hAB : ∀ i j i' j', rhoABD T i j i' j' = bellProjD d i j i' j') :
    ∀ i j : Fin d, i ≠ j → ∀ k, T i j k = 0 := by
    intro i j hij k
    have hsum : (∑ k, Complex.normSq (T i j k)) = 0 := by
      have h := hAB i j i j
      simp only [rhoABD, bellProjD] at h
      have hre := congrArg Complex.re h
      simp only [Complex.re_sum, re_mul_star] at hre
      rw [if_neg (by tauto : ¬ (i = j ∧ i = j))] at hre
      simpa using hre
    have hk := (Finset.sum_eq_zero_iff_of_nonneg
      (fun k _ => Complex.normSq_nonneg (T i j k))).mp hsum k (Finset.mem_univ k)
    exact Complex.normSq_eq_zero.mp hk
end Wavetime
