import WavetimeBH.Part17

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
theorem hadamard_log_coeff_zero {P : ℝ} {N j : ℕ} (h : j + 2 < N) :
    (2 * (Polynomial.X * (hadamardB P N).derivative.derivative)
      + 4 * (hadamardB P N).derivative
      + Polynomial.C P * hadamardB P N).coeff (j + 1) = 0 := by
  rw [coeff_add, coeff_add, coeff_C_mul]
  rw [show (2 : Polynomial ℝ) = Polynomial.C 2 from rfl,
    show (4 : Polynomial ℝ) = Polynomial.C 4 from rfl]
  rw [coeff_C_mul, coeff_X_mul]
  rw [coeff_C_mul]
  rw [coeff_derivative, coeff_derivative]
  rw [hadamardB_coeff (by omega), hadamardB_coeff (by omega)]
  have hrec := hadamardV_rec P (j + 1)
  push_cast at hrec ⊢
  ring_nf at hrec ⊢
  nlinarith
theorem hadamard_nonlog_coeff_zero {P : ℝ} {N j : ℕ} (h : j + 2 < N) :
    (Polynomial.X * (2 * (hadamardA P N).derivative.derivative
        + 4 * (hadamardB P N).derivative)
      + 2 * hadamardB P N + Polynomial.C P * hadamardA P N).coeff (j + 1) = 0 := by
  rw [mul_add, coeff_add, coeff_add, coeff_add]
  rw [show (2 : Polynomial ℝ) = Polynomial.C 2 from rfl,
    show (4 : Polynomial ℝ) = Polynomial.C 4 from rfl]
  rw [coeff_X_mul, coeff_X_mul]
  rw [coeff_C_mul, coeff_C_mul, coeff_C_mul, coeff_C_mul]
  rw [coeff_derivative, coeff_derivative, coeff_derivative]
  rw [hadamardA_coeff (by omega), hadamardA_coeff (by omega), hadamardB_coeff (by omega)]
  have hrec := hadamardU_rec P j
  push_cast at hrec ⊢
  ring_nf at hrec ⊢
  nlinarith
open Filter Topology Polynomial
noncomputable def hadamardW (P : ℝ) (N : ℕ) (s : ℝ) : ℝ :=
  (hadamardA P N).eval s / s + Real.log s * (hadamardB P N).eval s
theorem box4FlatP_hadamardW (P : ℝ) (N : ℕ) (s : ℝ) (hs : s ≠ 0) :
    box4FlatP P (hadamardW P N) s
      = (2 * (hadamardA P N).derivative.derivative.eval s
          + 4 * (hadamardB P N).derivative.eval s
          + 2 * (hadamardB P N).eval s / s
          + P * (hadamardA P N).eval s / s)
        + Real.log s *
          (2 * s * (hadamardB P N).derivative.derivative.eval s
            + 4 * (hadamardB P N).derivative.eval s
            + P * (hadamardB P N).eval s) := by
  unfold box4FlatP box4Flat hadamardW
  set A := hadamardA P N
  set B := hadamardB P N
  have hA : ∀ x, HasDerivAt (fun y => A.eval y) (A.derivative.eval x) x := by
    intro x
    simpa [deriv_eval_polynomial] using (differentiableAt_eval_polynomial A x).hasDerivAt
  have hA' : ∀ x, HasDerivAt (fun y => A.derivative.eval y) (A.derivative.derivative.eval x) x := by
    intro x
    simpa [deriv_eval_polynomial] using
      (differentiableAt_eval_polynomial A.derivative x).hasDerivAt
  have hB : ∀ x, HasDerivAt (fun y => B.eval y) (B.derivative.eval x) x := by
    intro x
    simpa [deriv_eval_polynomial] using (differentiableAt_eval_polynomial B x).hasDerivAt
  have hB' : ∀ x, HasDerivAt (fun y => B.derivative.eval y) (B.derivative.derivative.eval x) x := by
    intro x
    simpa [deriv_eval_polynomial] using
      (differentiableAt_eval_polynomial B.derivative x).hasDerivAt
  let F : ℝ → ℝ := fun x => A.eval x / x + Real.log x * B.eval x
  let F' : ℝ → ℝ := fun x => (A.derivative.eval x * x - A.eval x) / x ^ 2
    + (1 / x) * B.eval x + Real.log x * B.derivative.eval x
  have hF' : ∀ x, x ≠ 0 → HasDerivAt F (F' x) x := by
    intro x hx
    dsimp only [F, F']
    have h1 : HasDerivAt (fun y => A.eval y / y)
        ((A.derivative.eval x * x - A.eval x) / x ^ 2) x := by
      have h := (hA x).div (hasDerivAt_id x) hx
      convert h using 1
      · funext y; rfl
      · rw [id_eq, mul_one]
    have h2 : HasDerivAt (fun y => Real.log y * B.eval y)
        ((1 / x) * B.eval x + Real.log x * B.derivative.eval x) x := by
      have h := (Real.hasDerivAt_log hx).mul (hB x)
      convert h using 1
      · rw [one_div]
    have h := h1.add h2
    convert h using 1
    · ring
  have hF'' : HasDerivAt F' (A.derivative.derivative.eval s / s
      - 2 * (A.derivative.eval s * s - A.eval s) / s ^ 3
      - B.eval s / s ^ 2 + 2 * B.derivative.eval s / s
      + Real.log s * B.derivative.derivative.eval s) s := by
    dsimp only [F']
    have h1 : HasDerivAt (fun x => (A.derivative.eval x * x - A.eval x) / x ^ 2)
        (A.derivative.derivative.eval s / s
          - 2 * (A.derivative.eval s * s - A.eval s) / s ^ 3) s := by
      have hnum : HasDerivAt (fun x => A.derivative.eval x * x - A.eval x)
          (A.derivative.derivative.eval s * s) s := by
        have h := (hA' s).mul (hasDerivAt_id s)
        convert h.sub (hA s) using 1
        · funext y; rfl
        · rw [id_eq]
          ring
      have h := hnum.div (hasDerivAt_pow 2 s) (pow_ne_zero 2 hs)
      convert h using 1
      field_simp
      ring
    have h2 : HasDerivAt (fun x => (1 / x) * B.eval x)
        (-(B.eval s) / s ^ 2 + B.derivative.eval s / s) s := by
      have h := (hasDerivAt_inv hs).mul (hB s)
      convert h using 1
      · funext y; simp [one_div]
      · field_simp
    have h3 : HasDerivAt (fun x => Real.log x * B.derivative.eval x)
        (B.derivative.eval s / s + Real.log s * B.derivative.derivative.eval s) s := by
      have h := (Real.hasDerivAt_log hs).mul (hB' s)
      convert h using 1
      · rw [div_eq_mul_inv, mul_comm]
    have h := (h1.add h2).add h3
    convert h using 1
    ring
  have hW' : deriv F s = F' s := (hF' s hs).deriv
  have hW'' : deriv (fun x => deriv F x) s = deriv F' s := by
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [isOpen_ne.mem_nhds hs] with x hx
    exact (hF' x hx).deriv
  have hF''deriv : deriv F' s = _ := hF''.deriv
  rw [hW'', hF''deriv, hW']
  unfold F'
  field_simp
  ring
open Filter Topology Polynomial
noncomputable def hadamardPolyU (P : ℝ) (N : ℕ) : Polynomial ℝ :=
  Polynomial.X * (2 * (hadamardA P N).derivative.derivative
      + 4 * (hadamardB P N).derivative)
    + 2 * hadamardB P N + Polynomial.C P * hadamardA P N
noncomputable def hadamardPolyV (P : ℝ) (N : ℕ) : Polynomial ℝ :=
  2 * (Polynomial.X * (hadamardB P N).derivative.derivative)
    + 4 * (hadamardB P N).derivative + Polynomial.C P * hadamardB P N
theorem hadamardPolyU_coeff_zero {P : ℝ} {N m : ℕ} (hm : m + 1 < N) :
    (hadamardPolyU P N).coeff m = 0 := by
  rcases m with _ | m
  · have hN : 1 < N := hm
    unfold hadamardPolyU
    rw [coeff_add, coeff_add, coeff_C_mul]
    rw [coeff_X_mul_zero]
    rw [show (2 : Polynomial ℝ) = Polynomial.C 2 from rfl, coeff_C_mul]
    rw [hadamardB_coeff (by omega), hadamardA_coeff (by omega)]
    simp [hadamardV, hadamardU]
    ring
  · unfold hadamardPolyU
    exact hadamard_nonlog_coeff_zero (j := m) (by omega)
theorem hadamardPolyV_coeff_zero {P : ℝ} {N m : ℕ} (hm : m + 1 < N) :
    (hadamardPolyV P N).coeff m = 0 := by
  rcases m with _ | m
  · have hN : 1 < N := hm
    unfold hadamardPolyV
    rw [coeff_add, coeff_add, coeff_C_mul]
    rw [show (2 : Polynomial ℝ) = Polynomial.C 2 from rfl, coeff_C_mul, coeff_X_mul_zero, mul_zero]
    rw [show (4 : Polynomial ℝ) = Polynomial.C 4 from rfl, coeff_C_mul]
    rw [coeff_derivative, hadamardB_coeff (by omega), hadamardB_coeff (by omega)]
    have hrec := hadamardV_rec P 0
    norm_num at hrec
    simp only [Nat.cast_zero, zero_add, mul_one]
    exact hrec
  · unfold hadamardPolyV
    exact hadamard_log_coeff_zero (j := m) (by omega)
theorem hadamard_allOrders_dvd (P : ℝ) {N : ℕ} (hN : 2 ≤ N) :
    Polynomial.X ^ (N - 1) ∣ hadamardPolyU P N ∧
      Polynomial.X ^ (N - 1) ∣ hadamardPolyV P N := by
  constructor
  · rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    exact hadamardPolyU_coeff_zero (by omega)
  · rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    exact hadamardPolyV_coeff_zero (by omega)
open Filter Topology Polynomial
theorem box4FlatP_hadamardW_poly (P : ℝ) (N : ℕ) (s : ℝ) (hs : s ≠ 0) :
    box4FlatP P (hadamardW P N) s
      = (hadamardPolyU P N).eval s / s
        + Real.log s * (hadamardPolyV P N).eval s := by
  rw [box4FlatP_hadamardW P N s hs]
  unfold hadamardPolyU hadamardPolyV
  simp only [eval_add, eval_mul, eval_C, eval_X]
  norm_num
  field_simp
theorem hadamardW_residual {P : ℝ} {N : ℕ} (hN : 2 ≤ N) (s : ℝ) (hs : s ≠ 0) :
    ∃ RU RV : Polynomial ℝ,
      box4FlatP P (hadamardW P N) s
        = s ^ (N - 2) * RU.eval s
          + Real.log s * s ^ (N - 1) * RV.eval s := by
  obtain ⟨RU, hRU⟩ := (hadamard_allOrders_dvd P hN).1
  obtain ⟨RV, hRV⟩ := (hadamard_allOrders_dvd P hN).2
  refine ⟨RU, RV, ?_⟩
  rw [box4FlatP_hadamardW_poly P N s hs]
  rw [hRU, hRV]
  simp only [eval_mul, eval_pow, eval_X]
  have hpow : s ^ (N - 1) = s ^ (N - 2) * s := by
    rw [← pow_succ]
    congr 1
    omega
  rw [hpow]
  field_simp
open Filter Topology
noncomputable def dustScale (A η : ℝ) : ℝ := A * η ^ 2
theorem dustScale_conformalAccel {A η : ℝ} (hA : A ≠ 0) (hη : η ≠ 0) :
    deriv (fun η => deriv (dustScale A) η) η / dustScale A η = 2 / η ^ 2 := by
  unfold dustScale
  have h2 : deriv (fun η : ℝ => A * η ^ 2) = fun η => A * (2 * η) := by
    funext y
    rw [deriv_const_mul A (by fun_prop)]
    rw [show (fun y : ℝ => y ^ 2) = (fun y : ℝ => y) ^ 2 from rfl, deriv_pow (by fun_prop)]
    norm_num
  rw [h2]
  have h3 : deriv (fun η : ℝ => A * (2 * η)) = fun η => A * 2 := by
    funext y
    rw [deriv_const_mul A (by fun_prop)]
    rw [deriv_const_mul 2 (by fun_prop)]
    simp
  rw [h3]
  field_simp
end Wavetime
