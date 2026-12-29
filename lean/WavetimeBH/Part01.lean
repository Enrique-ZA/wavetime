import WavetimeGR
/-!
# Wavetime black holes as topological defects
Lean core of `Wavetime-BH.md`. The defect is a winding of the tick phase in
the weave; the horizon is where the defect field reaches `c`.
-/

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
/-- Schwarzschild radius. -/
noncomputable def schwarzschildRadius (G M c : ℝ) : ℝ := 2 * G * M / c ^ 2
/-- The defect field `V_g = α N / r`. -/
noncomputable def defectField (α N r : ℝ) : ℝ := α * N / r
/-- The defect field reaches `c` exactly at the Schwarzschild radius when
`α N = 2GM/c`. -/
theorem defectField_horizon {G M c α N : ℝ} (hG : G ≠ 0) (hM : M ≠ 0) (hc : c ≠ 0)
    (h : α * N = 2 * G * M / c) :
    defectField α N (schwarzschildRadius G M c) = c := by
  unfold defectField schwarzschildRadius
  rw [h]
  field_simp
/-- Circulation of the defect: `κ = 2π α N = 4πGM/c`. -/
theorem circulation_eq {G M c α N : ℝ} (h : α * N = 2 * G * M / c) :
    α * (2 * Real.pi * N) = 4 * Real.pi * G * M / c := by
  have h1 : α * (2 * Real.pi * N) = 2 * Real.pi * (α * N) := by ring
  rw [h1, h]
  ring
/-- Planck mass. -/
noncomputable def planckMass (hbar c G : ℝ) : ℝ := Real.sqrt (hbar * c / G)
/-- Planck length. -/
noncomputable def planckLength (hbar c G : ℝ) : ℝ := Real.sqrt (hbar * G / c ^ 3)
/-- Circulation quantum `κ₀ = 4πG mP / c`. -/
noncomputable def circulationQuantum (G c mP : ℝ) : ℝ := 4 * Real.pi * G * mP / c
/-- If `M = N mP`, then `N κ₀ = 4πGM/c`: mass is winding number in Planck
units. -/
theorem mass_quantisation {G c mP N : ℝ} :
    N * circulationQuantum G c mP = 4 * Real.pi * G * (N * mP) / c := by
  unfold circulationQuantum
  ring
/-- The naive mass from the horizon angular velocity, `Mpred/M` for Kerr. -/
noncomputable def kerrMassRatio (a : ℝ) : ℝ := (1 + Real.sqrt (1 - a ^ 2)) / (4 * a)
/-- The shortcut is exact only at `a = 8/17`. -/
theorem kerrMassRatio_8_17 : kerrMassRatio (8 / 17) = 1 := by
  unfold kerrMassRatio
  have h : (1 : ℝ) - (8 / 17) ^ 2 = (15 / 17) ^ 2 := by norm_num
  rw [h, Real.sqrt_sq (by norm_num)]
  norm_num
/-- At `a = 0.9` the shortcut is about `0.40`, i.e. it fails badly. -/
theorem kerrMassRatio_09 : |kerrMassRatio 0.9 - 0.40| < 0.01 := by
  unfold kerrMassRatio
  have hsq : (0.4358 : ℝ) ≤ Real.sqrt (1 - (0.9 : ℝ) ^ 2) ∧
      Real.sqrt (1 - (0.9 : ℝ) ^ 2) ≤ 0.4360 := by
    apply sqrt_bounds <;> norm_num
  have hd : (0 : ℝ) < 4 * 0.9 := by norm_num
  have h1 : (0.3988 : ℝ) ≤ (1 + Real.sqrt (1 - (0.9 : ℝ) ^ 2)) / (4 * 0.9) := by
    rw [le_div_iff₀ hd]
    nlinarith [hsq.1]
  have h2 : (1 + Real.sqrt (1 - (0.9 : ℝ) ^ 2)) / (4 * 0.9) ≤ 0.3990 := by
    rw [div_le_iff₀ hd]
    nlinarith [hsq.2]
  rw [abs_lt]
  constructor <;> linarith
/-- Areal defect density of a rigidly rotating patch, `n = 2Ω/κ`. -/
noncomputable def defectDensity (Ω κ : ℝ) : ℝ := 2 * Ω / κ
/-- Lattice spacing, `l = √(κ/2Ω)`. -/
noncomputable def latticeSpacing (Ω κ : ℝ) : ℝ := Real.sqrt (κ / (2 * Ω))
/-- The spacing is the inverse square root of the density. -/
theorem latticeSpacing_sq {Ω κ : ℝ} (hΩ : 0 < Ω) (hκ : 0 < κ) :
    latticeSpacing Ω κ ^ 2 * defectDensity Ω κ = 1 := by
  unfold latticeSpacing defectDensity
  rw [Real.sq_sqrt (by positivity)]
  field_simp
/-- Painlevé-Gullstrand radial shift, `N^r = -c √(r_S/r)`. -/
noncomputable def pgShift (c rS r : ℝ) : ℝ := -c * Real.sqrt (rS / r)
/-- Surface gravity from the PG shift: `½ d/dr (c² - (N^r)²)` at `r_S` has
magnitude `c⁴/(4GM)`. -/
theorem surface_gravity {G M c : ℝ} (hG : 0 < G) (hM : 0 < M) (hc : 0 < c) :
    |(1 / 2) * deriv (fun r => c ^ 2 - (pgShift c (schwarzschildRadius G M c) r) ^ 2)
      (schwarzschildRadius G M c)| = c ^ 4 / (4 * G * M) := by
  have hrS : 0 < schwarzschildRadius G M c := by unfold schwarzschildRadius; positivity
  have heq : (fun r => c ^ 2 - (pgShift c (schwarzschildRadius G M c) r) ^ 2)
      =ᶠ[𝓝 (schwarzschildRadius G M c)]
        fun r => c ^ 2 - c ^ 2 * schwarzschildRadius G M c / r := by
    filter_upwards [Ioi_mem_nhds hrS] with r hr
    unfold pgShift
    rw [mul_pow, Real.sq_sqrt (le_of_lt (div_pos hrS hr))]
    ring
  rw [heq.deriv_eq]
  have hd : deriv (fun r => c ^ 2 * schwarzschildRadius G M c / r)
      (schwarzschildRadius G M c) = - c ^ 2 / schwarzschildRadius G M c := by
    rw [deriv_const_div (c := c ^ 2 * schwarzschildRadius G M c) (d := fun r : ℝ => r)
      (x := schwarzschildRadius G M c) differentiableAt_id hrS.ne']
    simp
    field_simp
  rw [deriv_const_sub, hd]
  have hpos : 0 < (1 / 2 : ℝ) * -(-c ^ 2 / schwarzschildRadius G M c) := by
    apply mul_pos (by norm_num)
    rw [neg_div, neg_neg]
    positivity
  rw [abs_of_pos hpos]
  unfold schwarzschildRadius
  field_simp
  ring
/-- The area-quantisation ringdown spacing is far below any detector:
`Δf/f = 1/(2N)` with `N ≈ 3.21e79` is about `1.6e-80`. -/
theorem ringdown_line_spacing :
    |1 / (2 * (3.21e79 : ℝ)) - 1.6e-80| < 1e-81 := by
  norm_num

/-! ## Thermodynamics, unitarity and the Page turnover -/
/-- Hawking temperature `T = ℏc³/(8πGMk_B)`. -/
noncomputable def hawkingTemperature (hbar c G M kB : ℝ) : ℝ :=
  hbar * c ^ 3 / (8 * Real.pi * G * M * kB)
/-- It is `ℏ κ_H/(2π k_B c)` with the surface gravity `κ_H = c⁴/(4GM)`. -/
theorem hawkingTemperature_eq {hbar c G M kB : ℝ} (hG : 0 < G) (hM : 0 < M)
    (hc : 0 < c) (hkB : kB ≠ 0) :
    hawkingTemperature hbar c G M kB
      = hbar * (c ^ 4 / (4 * G * M)) / (2 * Real.pi * kB * c) := by
  unfold hawkingTemperature
  field_simp
  ring
/-- `T · M` is independent of `M`: lighter holes are hotter. -/
theorem hawkingTemperature_mul_mass {hbar c G M kB : ℝ} (hM : M ≠ 0) :
    hawkingTemperature hbar c G M kB * M
      = hbar * c ^ 3 / (8 * Real.pi * G * kB) := by
  unfold hawkingTemperature
  field_simp
/-- Horizon area `A = 4π r_S²`. -/
noncomputable def horizonArea (G M c : ℝ) : ℝ :=
  4 * Real.pi * (schwarzschildRadius G M c) ^ 2
theorem horizonArea_eq (G M c : ℝ) :
    horizonArea G M c = 16 * Real.pi * G ^ 2 * M ^ 2 / c ^ 4 := by
  unfold horizonArea schwarzschildRadius
  ring
/-- The area decreases with the mass: after the Page time the radiation
entropy tracks a shrinking horizon. -/
theorem horizonArea_lt {G c M1 M2 : ℝ} (hG : 0 < G) (hc : 0 < c) (hM : 0 < M2)
    (h : M2 < M1) : horizonArea G M2 c < horizonArea G M1 c := by
  rw [horizonArea_eq, horizonArea_eq]
  have hM1 : 0 < M1 := lt_trans hM h
  have hsq : M2 ^ 2 < M1 ^ 2 := by nlinarith
  have hcoef : 0 < 16 * Real.pi * G ^ 2 := by positivity
  have hp : 16 * Real.pi * G ^ 2 * M2 ^ 2 < 16 * Real.pi * G ^ 2 * M1 ^ 2 :=
    mul_lt_mul_of_pos_left hsq hcoef
  exact div_lt_div_of_pos_right hp (by positivity)
/-- Bekenstein-Hawking entropy `S = A/(4l_P²)`. -/
noncomputable def bekensteinHawkingEntropy (G hbar c M : ℝ) : ℝ :=
  horizonArea G M c / (4 * (planckLength hbar c G) ^ 2)
/-- In closed form `S = 4πGM²/(ℏc)`: entropy is quadratic in the mass. -/
theorem bekensteinHawkingEntropy_eq {G hbar c M : ℝ} (hG : 0 < G) (hhbar : 0 < hbar)
    (hc : 0 < c) :
    bekensteinHawkingEntropy G hbar c M = 4 * Real.pi * G * M ^ 2 / (hbar * c) := by
  unfold bekensteinHawkingEntropy horizonArea schwarzschildRadius planckLength
  rw [Real.sq_sqrt (by positivity : (0:ℝ) ≤ hbar * G / c ^ 3)]
  field_simp
  ring
/-- Annihilation matrix on the two-level truncation. -/
def annih : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
/-- Creation matrix. -/
def create : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1, 0]
/-- Bogoliubov transformation `a_out = α a + β a†`. -/
def bogoliubov (α β : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := α • annih + β • create
theorem bogoliubov_apply (α β : ℝ) : bogoliubov α β = !![0, α; β, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [bogoliubov, annih, create]
theorem bogoliubov_transpose (α β : ℝ) : (bogoliubov α β)ᵀ = !![0, β; α, 0] := by
  rw [bogoliubov_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> simp
/-- The commutator of the Bogoliubov-transformed operators is
`(α²-β²)` times the original commutator. -/
theorem bogoliubov_commutator (α β : ℝ) :
    bogoliubov α β * (bogoliubov α β)ᵀ - (bogoliubov α β)ᵀ * bogoliubov α β
      = (α ^ 2 - β ^ 2) • (annih * create - create * annih) := by
  rw [bogoliubov_transpose, bogoliubov_apply]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [annih, create, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
/-- Unitarity `|α|²-|β|²=1` preserves the commutator. -/
theorem bogoliubov_unitary {α β : ℝ} (h : α ^ 2 - β ^ 2 = 1) :
    bogoliubov α β * (bogoliubov α β)ᵀ - (bogoliubov α β)ᵀ * bogoliubov α β
      = annih * create - create * annih := by
  rw [bogoliubov_commutator, h, one_smul]

/-! ## The Page curve turnover -/
/-- The Page entropy is the minimum of a rising branch and a falling branch. -/
noncomputable def pageEntropy (rise fall : ℝ → ℝ) (t : ℝ) : ℝ := min (rise t) (fall t)
/-- If the rising branch increases, the falling branch decreases, and they
cross at the Page time, then the Page entropy is maximal at the Page time. -/
theorem pageEntropy_le_pageTime {rise fall : ℝ → ℝ} {tP : ℝ}
    (hrise : Monotone rise) (hfall : Antitone fall) (hcross : rise tP = fall tP) :
    ∀ t, pageEntropy rise fall t ≤ pageEntropy rise fall tP := by
  intro t
  unfold pageEntropy
  rw [← hcross, min_self]
  rcases le_total t tP with h | h
  · have h1 : rise t ≤ fall t :=
      (hrise h).trans ((le_of_eq hcross).trans (hfall h))
    rw [min_eq_left h1]
    exact hrise h
  · have h2 : fall t ≤ rise t :=
      (hfall h).trans ((le_of_eq hcross.symm).trans (hrise h))
    rw [min_eq_right h2]
    exact (hfall h).trans (le_of_eq hcross.symm)
/-- Linear rising branch `(c/3) t`. -/
noncomputable def pageRise (c t : ℝ) : ℝ := c / 3 * t
/-- Linear falling branch `Smax - λ t`. -/
noncomputable def pageFall (Smax lam t : ℝ) : ℝ := Smax - lam * t
/-- The Page time for the linear branches. -/
noncomputable def pageTime (Smax c lam : ℝ) : ℝ := Smax / (lam + c / 3)
/-- With non-negative slopes the entropy peaks at the Page time. -/
theorem pageEntropy_max_linear {Smax c lam : ℝ} (hc : 0 ≤ c) (hlam : 0 ≤ lam)
    (h : 0 < lam + c / 3) :
    ∀ t, pageEntropy (pageRise c) (pageFall Smax lam) t
      ≤ pageEntropy (pageRise c) (pageFall Smax lam) (pageTime Smax c lam) := by
  apply pageEntropy_le_pageTime
  · intro a b hab
    unfold pageRise
    gcongr
  · intro a b hab
    unfold pageFall
    nlinarith
  · unfold pageRise pageFall pageTime
    have hne : lam + c / 3 ≠ 0 := h.ne'
    have key : (c / 3 + lam) * (Smax / (lam + c / 3)) = Smax := by
      rw [show c / 3 + lam = lam + c / 3 by ring]
      rw [← mul_div_assoc]
      exact mul_div_cancel_left₀ Smax hne
    nlinarith [key]
end Wavetime
