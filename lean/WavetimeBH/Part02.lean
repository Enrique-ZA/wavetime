import WavetimeBH.Part01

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
/-- Entropy grows with the mass. -/
theorem bekensteinHawkingEntropy_lt {G hbar c M1 M2 : ℝ} (hG : 0 < G) (hhbar : 0 < hbar)
    (hc : 0 < c) (hM1 : 0 < M1) (h12 : M1 < M2) :
    bekensteinHawkingEntropy G hbar c M1 < bekensteinHawkingEntropy G hbar c M2 := by
  rw [bekensteinHawkingEntropy_eq hG hhbar hc, bekensteinHawkingEntropy_eq hG hhbar hc]
  have hsq : M1 ^ 2 < M2 ^ 2 := by nlinarith
  have hcoef : 0 < 4 * Real.pi * G := by positivity
  have hp := mul_lt_mul_of_pos_left hsq hcoef
  exact div_lt_div_of_pos_right hp (by positivity)

/-! ## Page curve monotonicity, ensemble stability, thermal entropy -/
/-- Before the Page time the entropy is the rising branch. -/
theorem pageEntropy_eq_rise {rise fall : ℝ → ℝ} {tP t : ℝ}
    (hrise : Monotone rise) (hfall : Antitone fall) (hcross : rise tP = fall tP)
    (ht : t ≤ tP) : pageEntropy rise fall t = rise t := by
  unfold pageEntropy
  rw [min_eq_left]
  exact (hrise ht).trans ((le_of_eq hcross).trans (hfall ht))
/-- After the Page time the entropy is the falling branch. -/
theorem pageEntropy_eq_fall {rise fall : ℝ → ℝ} {tP t : ℝ}
    (hrise : Monotone rise) (hfall : Antitone fall) (hcross : rise tP = fall tP)
    (ht : tP ≤ t) : pageEntropy rise fall t = fall t := by
  unfold pageEntropy
  rw [min_eq_right]
  exact (hfall ht).trans ((le_of_eq hcross.symm).trans (hrise ht))
/-- The Page entropy rises up to the Page time and falls after it. -/
theorem pageEntropy_monotone {rise fall : ℝ → ℝ} {tP : ℝ}
    (hrise : Monotone rise) (hfall : Antitone fall) (hcross : rise tP = fall tP) :
    MonotoneOn (pageEntropy rise fall) (Set.Iic tP) ∧
      AntitoneOn (pageEntropy rise fall) (Set.Ici tP) := by
  constructor
  · intro t1 h1 t2 h2 h12
    rw [pageEntropy_eq_rise hrise hfall hcross h1,
      pageEntropy_eq_rise hrise hfall hcross h2]
    exact hrise h12
  · intro t1 h1 t2 h2 h12
    rw [pageEntropy_eq_fall hrise hfall hcross h1,
      pageEntropy_eq_fall hrise hfall hcross h2]
    exact hfall h12
/-- Free energy in the fixed-angular-momentum ensemble (quadratic model). -/
noncomputable def freeEnergyJ (a J : ℝ) : ℝ := a * J ^ 2 / 2
/-- The same free energy in the fixed-angular-velocity ensemble, after the
Legendre transform `G = F - ΩJ`. -/
noncomputable def freeEnergyOmega (a Ω : ℝ) : ℝ := -Ω ^ 2 / (2 * a)
/-- Legendre transform flips the sign of the Hessian: stability (and hence the
thermodynamic topological charge) depends on the ensemble. -/
theorem legendre_hessian_flip (a : ℝ) (ha : a ≠ 0) :
    deriv (fun J => deriv (fun J => freeEnergyJ a J) J) 0
      * deriv (fun Ω => deriv (fun Ω => freeEnergyOmega a Ω) Ω) 0 = -1 := by
  have hJ : deriv (fun J : ℝ => deriv (fun J => freeEnergyJ a J) J) 0 = a := by
    have h1 : (fun J : ℝ => deriv (fun J => freeEnergyJ a J) J) = fun J => a * J := by
      funext J
      unfold freeEnergyJ
      rw [show (fun J : ℝ => a * J ^ 2 / 2) = fun J => (a / 2) * J ^ 2 by funext; ring]
      rw [deriv_const_mul (a / 2) (by fun_prop), deriv_pow_field]
      simp
      ring
    rw [h1]
    simp
  have hO : deriv (fun Ω : ℝ => deriv (fun Ω => freeEnergyOmega a Ω) Ω) 0 = -1 / a := by
    have h1 : (fun Ω : ℝ => deriv (fun Ω => freeEnergyOmega a Ω) Ω) = fun Ω => -Ω / a := by
      funext Ω
      unfold freeEnergyOmega
      rw [show (fun Ω : ℝ => -Ω ^ 2 / (2 * a)) = fun Ω => (-1 / (2 * a)) * Ω ^ 2 by funext; ring]
      rw [deriv_const_mul (-1 / (2 * a)) (by fun_prop), deriv_pow_field]
      simp
      ring
    rw [h1]
    rw [show (fun Ω : ℝ => -Ω / a) = fun Ω => (-1 / a) * Ω by funext; ring]
    rw [deriv_const_mul (-1 / a) (by fun_prop), deriv_id'']
    simp
  rw [hJ, hO]
  field_simp
/-- Boltzmann entropy of a mode with occupation `n`:
`S = (n+1)log(n+1) - n log n`. -/
noncomputable def thermalEntropy (n : ℝ) : ℝ :=
  (n + 1) * Real.log (n + 1) - n * Real.log n
theorem thermalEntropy_zero : thermalEntropy 0 = 0 := by
  simp [thermalEntropy]
/-- The entropy of an occupied mode is positive. -/
theorem thermalEntropy_pos {n : ℝ} (hn : 0 < n) : 0 < thermalEntropy n := by
  have h1 : 0 < Real.log (n + 1) := Real.log_pos (by linarith)
  have h2 : 0 < Real.log ((n + 1) / n) := by
    apply Real.log_pos
    rw [one_lt_div hn]
    linarith
  have h3 : thermalEntropy n
      = Real.log (n + 1) + n * Real.log ((n + 1) / n) := by
    unfold thermalEntropy
    rw [Real.log_div (by linarith) hn.ne']
    ring
  rw [h3]
  positivity

/-! ## Hawking spectrum and the island patch -/
/-- Planck occupation `n = 1/(e^x - 1)`, `x = ℏω/(k_B T)`. -/
noncomputable def planckOccupation (x : ℝ) : ℝ := 1 / (Real.exp x - 1)
theorem planckOccupation_pos {x : ℝ} (hx : 0 < x) : 0 < planckOccupation x := by
  unfold planckOccupation
  apply div_pos one_pos
  have h : 1 < Real.exp x := Real.one_lt_exp_iff.mpr hx
  linarith
/-- Stimulated emission: `n + 1 = e^x n`. -/
theorem planckOccupation_add_one {x : ℝ} (hx : x ≠ 0) :
    planckOccupation x + 1 = Real.exp x * planckOccupation x := by
  have h : Real.exp x - 1 ≠ 0 := by
    intro h0
    have h1 : Real.exp x = 1 := by linarith
    exact hx ((Real.exp_eq_one_iff x).mp h1)
  unfold planckOccupation
  field_simp
  ring
/-- Detailed balance: the emission/absorption ratio is `e^{-x}`. -/
theorem planck_detailed_balance {x : ℝ} (hx : 0 < x) :
    planckOccupation x / (planckOccupation x + 1) = Real.exp (-x) := by
  have hn : planckOccupation x ≠ 0 := (planckOccupation_pos hx).ne'
  rw [planckOccupation_add_one hx.ne', Real.exp_neg]
  field_simp
/-- Optimal island radius for a patch with area term `πr²/(Gℏ)` and bulk term
`S0 - λr`. -/
noncomputable def islandRadius (G hbar lam : ℝ) : ℝ :=
  lam * G * hbar / (2 * Real.pi)
/-- Entropy of an island patch of radius `r`: boundary area term plus a bulk
term that decreases as more of the interior is included. -/
noncomputable def islandEntropy (G hbar S0 lam r : ℝ) : ℝ :=
  Real.pi * r ^ 2 / (G * hbar) + S0 - lam * r
/-- Completing the square: the patch entropy is the area term around the
optimal radius plus the minimum value. -/
theorem islandEntropy_expand (G hbar S0 lam r : ℝ) (hG : G ≠ 0) (hhbar : hbar ≠ 0) :
    islandEntropy G hbar S0 lam r
      = Real.pi / (G * hbar) * (r - islandRadius G hbar lam) ^ 2
        + S0 - lam ^ 2 * G * hbar / (4 * Real.pi) := by
  unfold islandEntropy islandRadius
  field_simp
  ring
/-- The island entropy is minimal at the optimal radius. -/
theorem islandEntropy_min {G hbar S0 lam : ℝ} (hG : 0 < G) (hhbar : 0 < hbar) (r : ℝ) :
    islandEntropy G hbar S0 lam (islandRadius G hbar lam)
      ≤ islandEntropy G hbar S0 lam r := by
  have hmin : islandEntropy G hbar S0 lam (islandRadius G hbar lam)
      = S0 - lam ^ 2 * G * hbar / (4 * Real.pi) := by
    rw [islandEntropy_expand G hbar S0 lam (islandRadius G hbar lam) hG.ne' hhbar.ne']
    ring
  rw [hmin, islandEntropy_expand G hbar S0 lam r hG.ne' hhbar.ne']
  have h : 0 ≤ Real.pi / (G * hbar) * (r - islandRadius G hbar lam) ^ 2 := by positivity
  linarith
theorem islandRadius_pos {G hbar lam : ℝ} (hG : 0 < G) (hhbar : 0 < hbar) (hlam : 0 < lam) :
    0 < islandRadius G hbar lam := by
  unfold islandRadius
  positivity

/-! ## Island formula with a quadratic bulk term -/
/-- Island entropy with a quadratic bulk term. -/
noncomputable def islandEntropyQuad (G hbar S0 lam mu r : ℝ) : ℝ :=
  Real.pi * r ^ 2 / (G * hbar) + S0 - lam * r + mu * r ^ 2 / 2
/-- The optimal island radius. -/
noncomputable def islandRadiusQuad (G hbar lam mu : ℝ) : ℝ :=
  lam / (2 * (Real.pi / (G * hbar) + mu / 2))
/-- Completing the square. -/
theorem islandEntropyQuad_expand (G hbar S0 lam mu r : ℝ) (hG : 0 < G) (hhbar : 0 < hbar)
    (hmu : 0 ≤ mu) :
    islandEntropyQuad G hbar S0 lam mu r
      = (Real.pi / (G * hbar) + mu / 2) * (r - islandRadiusQuad G hbar lam mu) ^ 2
        + S0 - lam ^ 2 / (4 * (Real.pi / (G * hbar) + mu / 2)) := by
  have hden : Real.pi * 2 + G * hbar * mu ≠ 0 := by positivity
  unfold islandEntropyQuad islandRadiusQuad
  field_simp
  ring
/-- The island entropy is minimal at the optimal radius. -/
theorem islandEntropyQuad_min {G hbar S0 lam mu : ℝ} (hG : 0 < G) (hhbar : 0 < hbar)
    (hmu : 0 ≤ mu) (r : ℝ) :
    islandEntropyQuad G hbar S0 lam mu (islandRadiusQuad G hbar lam mu)
      ≤ islandEntropyQuad G hbar S0 lam mu r := by
  have hmin : islandEntropyQuad G hbar S0 lam mu (islandRadiusQuad G hbar lam mu)
      = S0 - lam ^ 2 / (4 * (Real.pi / (G * hbar) + mu / 2)) := by
    rw [islandEntropyQuad_expand G hbar S0 lam mu (islandRadiusQuad G hbar lam mu)
      hG hhbar hmu]
    ring
  rw [hmin, islandEntropyQuad_expand G hbar S0 lam mu r hG hhbar hmu]
  have hcoef : 0 ≤ Real.pi / (G * hbar) + mu / 2 := by positivity
  have h : 0 ≤ (Real.pi / (G * hbar) + mu / 2) * (r - islandRadiusQuad G hbar lam mu) ^ 2 :=
    mul_nonneg hcoef (sq_nonneg _)
  linarith
/-- The optimal radius is the least element of the range of the patch entropy:
the island formula's minimisation over patches. -/
theorem islandEntropyQuad_isLeast {G hbar S0 lam mu : ℝ} (hG : 0 < G) (hhbar : 0 < hbar)
    (hmu : 0 ≤ mu) :
    IsLeast (Set.range (islandEntropyQuad G hbar S0 lam mu))
      (islandEntropyQuad G hbar S0 lam mu (islandRadiusQuad G hbar lam mu)) := by
  constructor
  · exact Set.mem_range_self _
  · rintro _ ⟨r, rfl⟩
    exact islandEntropyQuad_min hG hhbar hmu r

/-! ## Area-law bulk entropy of a weave patch

String theory / holography gives an area-law bulk entropy (Ryu-Takayanagi,
plus the Faulkner-Lewkowycz-Maldacena bulk correction). In Wavetime this is the
boundary entropy of a weave patch, not a mode count over its volume. The
quadratic island model is exactly that case.
-/
/-- Area-law entropy of a patch boundary: `S = 4πσ r²`. -/
noncomputable def bulkAreaEntropy (sigma r : ℝ) : ℝ := 4 * Real.pi * sigma * r ^ 2
/-- The quadratic island model is the area-law model with `μ = 8πσ`. -/
theorem islandEntropyQuad_eq_areaLaw (G hbar S0 lam sigma r : ℝ) :
    islandEntropyQuad G hbar S0 lam (8 * Real.pi * sigma) r
      = Real.pi * r ^ 2 / (G * hbar) + S0 - lam * r + bulkAreaEntropy sigma r := by
  unfold islandEntropyQuad bulkAreaEntropy
  ring
/-- The effective area coefficient is positive, so an area-law island still
has a minimum. -/
theorem islandAreaCoeff_pos {G hbar sigma : ℝ} (hG : 0 < G) (hhbar : 0 < hbar)
    (hsigma : 0 ≤ sigma) : 0 < Real.pi / (G * hbar) + 4 * Real.pi * sigma := by
  positivity
/-- The area-law island entropy is minimal at its optimal radius. -/
theorem islandEntropyAreaLaw_min {G hbar S0 lam sigma : ℝ} (hG : 0 < G)
    (hhbar : 0 < hbar) (hsigma : 0 ≤ sigma) (r : ℝ) :
    islandEntropyQuad G hbar S0 lam (8 * Real.pi * sigma)
        (islandRadiusQuad G hbar lam (8 * Real.pi * sigma))
      ≤ islandEntropyQuad G hbar S0 lam (8 * Real.pi * sigma) r :=
  islandEntropyQuad_min hG hhbar (by positivity) r

/-! ## Hawking spectrum from Bogoliubov data (no Hilbert space) -/
end Wavetime
