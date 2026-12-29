import WavetimeBH.Part26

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
open Filter Topology
open Filter Topology
open scoped Topology
open Filter Topology
/-- With the modified potential the horizon mode has exactly the prescribed
occupation `n`. -/
theorem occupation_eq_of_chemical {ω T n : ℝ} (hT : T ≠ 0) (hn : 0 < n) :
    boseOccupation ((ω - horizonChemicalPotentialOf ω T n) / T) = n := by
  unfold horizonChemicalPotentialOf
  rw [show (ω - (ω - T * Real.log (1 + 1 / n))) / T = Real.log (1 + 1 / n) by
    field_simp
    ring]
  exact boseOccupation_log_one_add_inv hn
/-- The mode entropy is strictly increasing on `(0, ∞)`: its derivative is
`log(1+1/n) > 0`. -/
theorem thermalEntropy_strictMonoOn : StrictMonoOn thermalEntropy (Set.Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
  · apply ContinuousOn.mono _ (le_refl _)
    unfold thermalEntropy
    fun_prop
  · intro x hx
    rw [interior_Ioi] at hx
    have hx' : (0 : ℝ) < x := hx
    have h1 : HasDerivAt (fun x : ℝ => (x + 1) * Real.log (x + 1)) (Real.log (x + 1) + 1) x := by
      have hlog : HasDerivAt (fun x : ℝ => Real.log (x + 1)) (1 / (x + 1)) x := by
        have h := (hasDerivAt_id x).add_const 1 |>.log (by linarith : x + 1 ≠ 0)
        simpa only [id_eq] using h
      have h := (hasDerivAt_id x).add_const 1 |>.mul hlog
      convert h using 1
      · funext y
        simp only [Pi.mul_apply, id_eq]
      · field_simp
        simp only [id_eq]
        ring
    have h2 : HasDerivAt (fun x : ℝ => x * Real.log x) (Real.log x + 1) x := by
      have h := (hasDerivAt_id x).mul (Real.hasDerivAt_log hx'.ne')
      convert h using 1
      · funext y
        simp only [Pi.mul_apply, id_eq]
      · simp only [id_eq]
        field_simp
    have hd : deriv thermalEntropy x = Real.log (x + 1) - Real.log x := by
      unfold thermalEntropy
      rw [show (fun x : ℝ => (x + 1) * Real.log (x + 1) - x * Real.log x)
          = (fun x : ℝ => (x + 1) * Real.log (x + 1)) - (fun x : ℝ => x * Real.log x)
          from rfl]
      rw [(h1.sub h2).deriv]
      ring
    rw [hd, ← Real.log_div (by linarith : x + 1 ≠ 0) hx'.ne']
    apply Real.log_pos
    rw [one_lt_div hx']
    linarith
/-- **The modified potential reaches `4π` per mode.** If `n` is the
occupation with mode entropy `4π`, then the chemical potential
`μ = ω - T ln(1+1/n)` gives exactly `4π` nats per horizon mode. -/
theorem per_mode_entropy_of_chemical {ω T n : ℝ} (hT : T ≠ 0) (hn : 0 < n)
    (h : thermalEntropy n = 4 * Real.pi) :
    thermalEntropy (boseOccupation ((ω - horizonChemicalPotentialOf ω T n) / T))
      = 4 * Real.pi := by
  rw [occupation_eq_of_chemical hT hn, h]
/-- That occupation is not the unit occupation: `s(n) = 4π` forces `n ≠ 1`. -/
theorem entropy_four_pi_ne_one {n : ℝ} (h : thermalEntropy n = 4 * Real.pi) :
    n ≠ 1 := by
  intro hn
  apply two_log_two_ne_four_pi
  rw [← thermalEntropy_one, ← hn, h]
/-- Uniqueness of the `4π` occupation. -/
theorem entropy_four_pi_unique {n n' : ℝ} (hn : 0 < n) (hn' : 0 < n')
    (h : thermalEntropy n = 4 * Real.pi) (h' : thermalEntropy n' = 4 * Real.pi) :
    n = n' :=
  thermalEntropy_strictMonoOn.injOn (Set.mem_Ioi.mpr hn) (Set.mem_Ioi.mpr hn') (h.trans h'.symm)
theorem thermalEntropy_eq_log_form (n : ℝ) (hn : 0 < n) :
    thermalEntropy n = n * Real.log (1 + 1 / n) + Real.log (n + 1) := by
  unfold thermalEntropy
  have h1 : (1 : ℝ) + 1 / n = (n + 1) / n := by
    field_simp
  rw [h1, Real.log_div (by linarith) hn.ne']
  ring
theorem two_log_two_lt_four_pi : 2 * Real.log 2 < 4 * Real.pi := by
  have hlog : Real.log 2 < 1 := by
    have h := Real.log_lt_sub_one_of_pos (by norm_num : (0:ℝ) < 2) (by norm_num : (2:ℝ) ≠ 1)
    linarith
  have hpi : 3 < Real.pi := Real.pi_gt_three
  linarith
/-- **Existence of the `4π` occupation.** `s(n) ≥ log(n+1)` grows without
bound while `s(1) = 2 ln 2 < 4π`, so by the intermediate value theorem (and
`thermalEntropy_strictMonoOn` for uniqueness) there is exactly one occupation
with `4π` nats. -/
theorem exists_entropy_four_pi :
    ∃ n : ℝ, 0 < n ∧ thermalEntropy n = 4 * Real.pi := by
  have hn2pos : 0 < Real.exp (4 * Real.pi) - 1 := by
    have h := Real.one_lt_exp_iff.mpr (by positivity : (0:ℝ) < 4 * Real.pi)
    linarith
  have hle1 : (1 : ℝ) ≤ Real.exp (4 * Real.pi) - 1 := by
    have h := Real.add_one_le_exp (4 * Real.pi)
    have hpi : 3 < Real.pi := Real.pi_gt_three
    linarith
  have hcont : ContinuousOn thermalEntropy (Set.Icc 1 (Real.exp (4 * Real.pi) - 1)) := by
    unfold thermalEntropy
    fun_prop
  have hleft : thermalEntropy 1 ≤ 4 * Real.pi := by
    rw [thermalEntropy_one]
    exact le_of_lt two_log_two_lt_four_pi
  have hright : 4 * Real.pi ≤ thermalEntropy (Real.exp (4 * Real.pi) - 1) := by
    rw [thermalEntropy_eq_log_form _ hn2pos]
    have hlog : Real.log (Real.exp (4 * Real.pi) - 1 + 1) = 4 * Real.pi := by
      rw [sub_add_cancel, Real.log_exp]
    rw [hlog]
    have hnn : 0 ≤ (Real.exp (4 * Real.pi) - 1)
        * Real.log (1 + 1 / (Real.exp (4 * Real.pi) - 1)) := by
      apply mul_nonneg hn2pos.le
      apply Real.log_nonneg
      have : 0 ≤ 1 / (Real.exp (4 * Real.pi) - 1) := by positivity
      linarith
    linarith
  obtain ⟨x, hx, hxeq⟩ := intermediate_value_Icc hle1 hcont ⟨hleft, hright⟩
  exact ⟨x, lt_of_lt_of_le zero_lt_one hx.1, hxeq⟩
/-- **The chemical potential reaches `4π` per horizon mode.** There is an
occupation `n` whose chemical potential `μ = ω - T ln(1+1/n)` gives a mode
with exactly `4π` nats of entropy. -/
theorem exists_chemical_per_mode_four_pi (ω T : ℝ) (hT : T ≠ 0) :
    ∃ n : ℝ, 0 < n ∧
      thermalEntropy (boseOccupation ((ω - horizonChemicalPotentialOf ω T n) / T))
        = 4 * Real.pi := by
  obtain ⟨n, hn, h⟩ := exists_entropy_four_pi
  exact ⟨n, hn, per_mode_entropy_of_chemical hT hn h⟩
/-- Area of one horizon cell of the adopted UV regulator. -/
noncomputable def horizonCellArea (lP : ℝ) : ℝ := 16 * Real.pi * lP ^ 2
/-- The horizon UV regulator principle: one tick mode per horizon patch of
area `16π l_P²`, i.e. the shortest admitted wavelength is `2 l_P` (twice the
Planck length). A horizon of winding `N` carries `N²` such modes. Combined
with the chemical potential that gives `4π` nats per mode, this fixes the
microstate count. -/
structure HorizonUVRegulator where
  /-- shortest admitted wavelength, in Planck lengths. -/
  uvInPlanck : ℝ
  uv_eq : uvInPlanck = 2
  /-- number of modes on a horizon of winding `N`. -/
  modes : ℕ → ℕ
  modes_eq : ∀ N, modes N = N ^ 2
/-- The cell area is the sphere area at the UV wavelength: `4π (2 l_P)²`. -/
theorem HorizonUVRegulator.cellArea_eq (h : HorizonUVRegulator) (lP : ℝ) :
    horizonCellArea lP = 4 * Real.pi * (h.uvInPlanck * lP) ^ 2 := by
  rw [h.uv_eq, horizonCellArea]
  ring
/-- `N²` cells tile the horizon of winding `N`. -/
theorem horizon_cell_cover {G hbar c : ℝ} (hG : 0 < G) (hhbar : 0 < hbar) (hc : 0 < c)
    (N : ℕ) :
    (N : ℝ) ^ 2 * horizonCellArea (planckLength hbar c G)
      = horizonArea G ((N : ℝ) * planckMass hbar c G) c := by
  rw [horizonArea_winding hG hhbar hc, horizonCellArea]
  push_cast
  ring
/-- With `4π` nats per mode the regulator reproduces the Bekenstein-Hawking
entropy exactly. -/
theorem HorizonUVRegulator.entropy (h : HorizonUVRegulator) {G hbar c : ℝ}
    (hG : 0 < G) (hhbar : 0 < hbar) (hc : 0 < c) (N : ℕ) :
    (h.modes N : ℝ) * (4 * Real.pi)
      = bekensteinHawkingEntropy G hbar c ((N : ℝ) * planckMass hbar c G) := by
  rw [h.modes_eq, bekensteinHawkingEntropy_winding hG hhbar hc]
  push_cast
  ring

/-! ## Axiom audit -/
#print axioms defectField_horizon
#print axioms circulation_eq
#print axioms mass_quantisation
#print axioms kerrMassRatio_8_17
#print axioms kerrMassRatio_09
#print axioms latticeSpacing_sq
#print axioms surface_gravity
#print axioms ringdown_line_spacing
#print axioms hawkingTemperature_eq
#print axioms hawkingTemperature_mul_mass
#print axioms horizonArea_lt
#print axioms bekensteinHawkingEntropy_eq
#print axioms bogoliubov_commutator
#print axioms bogoliubov_unitary
#print axioms pageEntropy_le_pageTime
#print axioms pageEntropy_max_linear
#print axioms bekensteinHawkingEntropy_lt
#print axioms pageEntropy_monotone
#print axioms legendre_hessian_flip
#print axioms thermalEntropy_pos
#print axioms planck_detailed_balance
#print axioms islandEntropy_min
#print axioms islandRadius_pos
#print axioms islandEntropyQuad_min
#print axioms islandEntropyQuad_isLeast
#print axioms islandEntropyQuad_eq_areaLaw
#print axioms islandEntropyAreaLaw_min
#print axioms planck_from_bogoliubov
#print axioms hawking_exponent_eq
#print axioms hawking_monodromy
#print axioms pg_eikonal
#print axioms pg_ray
#print axioms pgPhase_along_ray
#print axioms affineRedshift_hasDerivAt
#print axioms monodromy_sq
#print axioms planck_from_monodromy
#print axioms mode_wronskian
#print axioms symplectic_inner
#print axioms normalized_inner
#print axioms bogoliubovAlpha_sq_sub
#print axioms bogoliubovBeta_sq_ratio
end Wavetime
