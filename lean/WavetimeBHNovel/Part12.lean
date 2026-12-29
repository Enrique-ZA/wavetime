import WavetimeBHNovel.Part11

namespace Wavetime
open Real intervalIntegral MeasureTheory Filter Topology

/-! ## 1. Healing profile and the logarithmic gradient energy -/
open Real Filter Topology

/-! ## 10. The log coefficient is `1`, so `λ = m_P` is derived

`core_energy_log_coeff` (proved in `TestDerive3.lean`) says that at the core cutoff
`a = ξ` the gradient integral is `ln(R/ξ) + ((1-u_c²)/2) ln((1+ξ²/R²)/2)`.
The coefficient of `ln(R/ξ)` is exactly `1`, independent of the floor. With the only
available mass scale `m_P`, the transferred defect energy is therefore
`E(N) = N m_P + m_P N² ln(R/ξ)`: `λ = m_P` is not free. -/
open Real Filter Topology

/-! ## 16. Strict Kelvin maximum, Nyquist patch count, charge ODE -/
open Real Matrix

/-! ## 17. Shear response: the scalar no-go and the minimal geometric principle -/
open Real

/-! ## 18. Parity no-go: tick balance is even, the shear response is odd

The moving cost is `m(1+v²/c²)`, even in `v`, so the horizon tick balance
`c·tick(movingCost m v c) = u` is identical for `+σ` and `-σ`. Any prediction
built from the tick is therefore an even function of the shear. The shear
viscosity is the coefficient of the odd response `ησ`. No even function can
equal it when `η ≠ 0`: the current pillars cannot fix `η`.
-/
open Real

/-! ## 19. TT scattering: unitarity + one-way horizon ⇒ χ = 1

A two-port TT junction with coupling `χ` has reflection `r = (1-χ)/(1+χ)` and
transmission `t = 2√χ/(1+χ)`, so `r² + t² = 1` (flux conservation). The
horizon is one-way (directed tick), so the transmitted part is absorbed with
no reflection: `t² = 1`. That forces `χ = 1`, hence `D_shear = r_S` and
`η/s = 1/(4π)`.
-/
open Real intervalIntegral MeasureTheory Filter Topology

/-! ## 20. The tick profile from the mass cost: ξ and u_c are not free

The mass cost at radius `r` is `GM/(rc²)`. Hence the tick is
`tick(GM/(rc²)) = r/(r + GM/c²)`, a derived profile with no model shape.
At the UV cutoff `r = l_P` and `M = N m_P`, `GM/c² = N l_P`, so the floor is
`u_c = 1/(1+N)`. The core size is the UV length `l_P`.
-/
open Real Filter Topology Matrix

/-! ## 26. The tensor tick equation on the weave -/
open Real Filter Topology

/-! ## 28. TT stiffness from the horizon mode count -/
open Real Filter Topology
open Real Filter Topology Matrix

/-! ## The horizon lattice: background shell and fluctuations -/
/-- Entropy per vortex from the mode-count entropy `N²·4π`, not from an
independent entropy input. -/
theorem entropy_per_vortex_eq_mode_count (N : ℝ) (hN : N ≠ 0) :
    N ^ 2 * (4 * Real.pi) / (2 * (2 * N)) = Real.pi * N := by
  have h : (2 : ℝ) * (2 * N) = 4 * N := by ring
  rw [h]
  field_simp
/-- The same division with the entropy written as the area law
`s·A = (1/(4l_P²))·(N²·16πl_P²)`. -/
theorem entropy_per_vortex_eq_area_law (lP N : ℝ) (hlP : lP ≠ 0) (hN : N ≠ 0) :
    (1 / (4 * lP ^ 2)) * (N ^ 2 * horizonCellArea lP) / (2 * (2 * N))
      = Real.pi * N := by
  rw [← area_law_from_mode_count lP N hlP]
  exact entropy_per_vortex_eq_mode_count N hN
/-- Geometric form: `4N` vortices on the winding-`N` horizon area
`N²·16πl_P²` give area `4πN l_P²` per vortex, hence entropy `πN` at
`s = 1/(4l_P²)`. -/
theorem entropy_per_vortex_eq_area_per_vortex (lP N : ℝ) (hlP : lP ≠ 0) (hN : N ≠ 0) :
    (N ^ 2 * horizonCellArea lP) / (2 * (2 * N)) / (4 * lP ^ 2) = Real.pi * N := by
  unfold horizonCellArea
  have h : (2 : ℝ) * (2 * N) = 4 * N := by ring
  rw [h]
  field_simp
  norm_num
/-- Entropy of the extremal horizon, area `8πN²l_P²`: `2πN²`. The extremal
area is half the winding-`N` area `16πN²l_P²`, so the same vortex count carries
half the entropy per vortex. -/
theorem extremalHorizonEntropy (lP N : ℝ) (hlP : lP ≠ 0) :
    8 * Real.pi * N ^ 2 * lP ^ 2 / (4 * lP ^ 2) = 2 * Real.pi * N ^ 2 := by
  field_simp
  ring
/-- Entropy per vortex on the extremal horizon (`4N` vortices): `πN/2`. -/
theorem entropy_per_vortex_extremal (N : ℝ) (hN : N ≠ 0) :
    2 * Real.pi * N ^ 2 / (4 * N) = Real.pi * N / 2 := by
  field_simp
  norm_num
/-- Entropy per vortex pair on the extremal horizon: `πN`. -/
theorem entropy_per_vortex_pair_extremal (N : ℝ) (hN : N ≠ 0) :
    2 * Real.pi * N ^ 2 / (2 * N) = Real.pi * N := by
  field_simp
/-- The full shells `l ≤ N` carry `(N+1)²` modes: `N²` fluctuations
(`HorizonMode N`) plus the `2N+1` background modes. -/
theorem full_shell_count (N : ℕ) :
    (N + 1) ^ 2 = N ^ 2 + (2 * N + 1) := by ring
/-- The fluctuation lattice is exactly the shells below the background:
`HorizonMode N` is `l < N`. -/
theorem fluctuation_is_below_background (N : ℕ) :
    Fintype.card (HorizonMode N) = N ^ 2 := card_horizonMode N

/-! ## Path T: the TT space is exactly two-dimensional -/
/-- The TT space at `z` has exactly two coordinates: every TT tensor is
`a • plus + b • cross` for a unique pair `(a,b)`. -/
theorem tt_at_z_unique_coords (h : Matrix (Fin 3) (Fin 3) ℝ)
    (hsym : ∀ i j, h i j = h j i) (htr : h 0 0 + h 1 1 + h 2 2 = 0)
    (ht : ∀ i, h i 2 = 0) :
    ∃! p : ℝ × ℝ, h = p.1 • plus + p.2 • cross := by
  refine ⟨(h 0 0, h 0 1), tt_at_z_decompose h hsym htr ht, ?_⟩
  rintro ⟨a, b⟩ hab
  have h1 : a = h 0 0 := by
    have := congrFun (congrFun hab 0) 0
    simpa [plus, cross] using this.symm
  have h2 : b = h 0 1 := by
    have := congrFun (congrFun hab 0) 1
    simpa [plus, cross] using this.symm
  simp [h1, h2]
/-- Consequently the two polarizations are linearly independent. -/
theorem plus_cross_linearIndependent : LinearIndependent ℝ ![plus, cross] := by
  rw [linearIndependent_fin2]
  constructor
  · intro hzero
    have := congrFun (congrFun hzero 0) 1
    norm_num [cross] at this
  · intro a ha
    have := congrFun (congrFun ha 0) 0
    norm_num [plus, cross] at this
open Real Filter Topology Matrix

/-! ## Near miss: a displacement gradient carries no TT part -/
/-- Symmetric gradient of a plane-wave displacement:
`h_ij = (k_i U_j + k_j U_i)/2`. -/
noncomputable def symGradient (k U : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => (k i * U j + k j * U i) / 2
/-- **Near miss discarded.** A TT tensor at `z` that is the symmetric gradient
of a displacement must vanish: an elastic displacement carries helicity `±1`,
not the TT helicity `±2`. So Path T is not an elastic displacement sector. -/
theorem tt_symGradient_eq_zero (U : Fin 3 → ℝ) (h : Matrix (Fin 3) (Fin 3) ℝ)
    (heq : h = symGradient (fun i => if i = 2 then 1 else 0) U)
    (ht : ∀ i, h i 2 = 0) : h = 0 := by
  have h0 : U 0 = 0 := by
    have := ht 0
    rw [heq] at this
    simpa [symGradient] using this
  have h1 : U 1 = 0 := by
    have := ht 1
    rw [heq] at this
    simpa [symGradient] using this
  have h2 : U 2 = 0 := by
    have := ht 2
    rw [heq] at this
    simpa [symGradient] using this
  rw [heq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [symGradient, h0, h1, h2]

/-! ## The per-mode stiffness from the conserved energy functional -/
/-- Energy density of a TT polarization: `e = ḣ²/2 + c²h'²/2`. The kinetic
coefficient `1/2` is the base wave equation's normalization. -/
noncomputable def ttEnergyDensity (c : ℝ) (h : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun t => h x t) t ^ 2 / 2 + c ^ 2 * deriv (fun x => h x t) x ^ 2 / 2
/-- Energy flux of a TT polarization: `F = -c² ḣ h'`. -/
noncomputable def ttEnergyFlux (c : ℝ) (h : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  -c ^ 2 * deriv (fun t => h x t) t * deriv (fun x => h x t) x
/-- A traveling wave `f (x - ct)` conserves `∂_t e + ∂_x (c e) = 0`: the flux is
`c` times the density, so the stiffness is the density coefficient. -/
theorem traveling_wave_conservation (f : ℝ → ℝ) (hf : Differentiable ℝ f)
    (c x t : ℝ) :
    deriv (fun t => f (x - c * t)) t + deriv (fun x => c * f (x - c * t)) x = 0 := by
  have h1 : deriv (fun t => f (x - c * t)) t = deriv f (x - c * t) * (-c) := by
    have harg : HasDerivAt (fun t : ℝ => x - c * t) (-c) t := by
      simpa using ((hasDerivAt_id t).const_mul c).const_sub x
    exact (hf (x - c * t)).hasDerivAt.comp t harg |>.deriv
  have h2 : deriv (fun x => c * f (x - c * t)) x = c * deriv f (x - c * t) := by
    have harg : HasDerivAt (fun x : ℝ => x - c * t) 1 x := by
      simpa using (hasDerivAt_id x).sub_const (c * t)
    have h := (hf (x - c * t)).hasDerivAt.comp x harg
    have hc := h.const_mul c
    simpa using hc.deriv
  rw [h1, h2]
  ring
/-- **Local energy conservation** of the tensor tick equation for its plane
wave: `∂_t e + ∂_x F = 0`. The energy functional is the base one, so this is
not a separate conservation law. -/
theorem tt_energy_conservation_wave (k c x t : ℝ) :
    deriv (fun t => ttEnergyDensity c (fun x t => Real.sin (k * x - k * c * t)) x t) t
      + deriv (fun x => ttEnergyFlux c (fun x t => Real.sin (k * x - k * c * t)) x t) x
      = 0 := by
  have he : ∀ x t, ttEnergyDensity c (fun x t => Real.sin (k * x - k * c * t)) x t
      = k ^ 2 * c ^ 2 * Real.cos (k * (x - c * t)) ^ 2 := by
    intro x t
    unfold ttEnergyDensity
    rw [deriv_tt_time, deriv_tt_space]
    have hphase : k * x - k * c * t = k * (x - c * t) := by ring
    rw [hphase]
    ring
  have hF : ∀ x t, ttEnergyFlux c (fun x t => Real.sin (k * x - k * c * t)) x t
      = c * (k ^ 2 * c ^ 2 * Real.cos (k * (x - c * t)) ^ 2) := by
    intro x t
    unfold ttEnergyFlux
    rw [deriv_tt_time, deriv_tt_space]
    have hphase : k * x - k * c * t = k * (x - c * t) := by ring
    rw [hphase]
    ring
  simp only [he, hF]
  exact traveling_wave_conservation (fun s => k ^ 2 * c ^ 2 * Real.cos (k * s) ^ 2)
    (by fun_prop) c x t
end Wavetime
