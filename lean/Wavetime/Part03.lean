import Wavetime.Part02

/-!
# Continuum Limit of the Discrete 3D Weave and CFL Stability

Closes Open Problem 1a (discrete-to-continuum wave operator bridge):
* Constructs the 6-neighbor 3D cubic weave `cubicWeave3D` on `ℤ × ℤ × ℤ` and
  proves its finite-neighborhood graph Laplacian equals the sum of the three
  axial second central differences.
* Proves exact convergence of the centered second difference
  `(f (x + h) - 2 f x + f (x - h)) / h² → f'' x` as `h → 0` (`h ≠ 0`) for any
  twice-differentiable function (standard second-order Taylor / L'Hôpital
  quotient, RSSET provenance: finite-difference PDE consistency analysis).
* Proves the 3D discrete Wavetime wave residual converges as `h → 0` to the
  continuum wave operator `∂²_t Φ - c² (∂²_x Φ + ∂²_y Φ + ∂²_z Φ)`, and with
  local tick speed `lightSpeed c (m x y z) = c * tick (m x y z)` converges to
  the inhomogeneous / curved-space wave operator
  `∂²_t Φ - (c * tick (m x y z))² (∂²_x Φ + ∂²_y Φ + ∂²_z Φ)`.
* Proves the exact 3D Von Neumann CFL stability criterion: the 7-point stencil
  amplification parameter `A(ν, k_x, k_y, k_z)` lies in `[-1, 1]` for all real
  wavenumbers if and only if `3 ν² ≤ 1` (`|ν| ≤ 1 / √3`).
-/

namespace Wavetime
open Filter Topology

/-! ## 1. The 3D cubic weave and its 7-point graph Laplacian -/

/-- The 6-neighbor nearest-neighbor adjacency relation on the 3D integer
lattice `ℤ × ℤ × ℤ`. -/
def cubicAdj3D (p q : ℤ × ℤ × ℤ) : Prop :=
  (q = (p.1 + 1, p.2.1, p.2.2)) ∨
  (q = (p.1 - 1, p.2.1, p.2.2)) ∨
  (q = (p.1, p.2.1 + 1, p.2.2)) ∨
  (q = (p.1, p.2.1 - 1, p.2.2)) ∨
  (q = (p.1, p.2.1, p.2.2 + 1)) ∨
  (q = (p.1, p.2.1, p.2.2 - 1))

theorem cubicAdj3D_symm {p q : ℤ × ℤ × ℤ} (h : cubicAdj3D p q) : cubicAdj3D q p := by
  rcases p with ⟨x, y, z⟩
  rcases q with ⟨x', y', z'⟩
  rcases h with h | h | h | h | h | h <;>
    simp only [Prod.mk.injEq] at h <;>
    rcases h with ⟨rfl, rfl, rfl⟩ <;>
    unfold cubicAdj3D <;>
    simp [add_sub_cancel_right, sub_add_cancel]

/-- The 3D regular cubic weave on `ℤ × ℤ × ℤ`. -/
def cubicWeave3D : Weave (ℤ × ℤ × ℤ) where
  adj := cubicAdj3D
  symm := cubicAdj3D_symm

/-- The 6-neighbor discrete Laplacian on the 3D cubic weave, summing
`ψ q - ψ p` over the 6 adjacent lattice patches. -/
def cubicLaplacian3D (ψ : (ℤ × ℤ × ℤ) → ℝ) (p : ℤ × ℤ × ℤ) : ℝ :=
  (ψ (p.1 + 1, p.2.1, p.2.2) - ψ p) +
  (ψ (p.1 - 1, p.2.1, p.2.2) - ψ p) +
  (ψ (p.1, p.2.1 + 1, p.2.2) - ψ p) +
  (ψ (p.1, p.2.1 - 1, p.2.2) - ψ p) +
  (ψ (p.1, p.2.1, p.2.2 + 1) - ψ p) +
  (ψ (p.1, p.2.1, p.2.2 - 1) - ψ p)

/-- Centered second finite difference quotient with step `h`. -/
noncomputable def secondDiff (f : ℝ → ℝ) (x h : ℝ) : ℝ :=
  (f (x + h) - 2 * f x + f (x - h)) / h ^ 2

/-- Sampling a continuum field `Φ(x, y, z)` on the 3D cubic weave of mesh
spacing `h` around `(x0, y0, z0)`. -/
def sampleGrid3D (Φ : ℝ → ℝ → ℝ → ℝ) (x0 y0 z0 h : ℝ) (p : ℤ × ℤ × ℤ) : ℝ :=
  Φ (x0 + (p.1 : ℝ) * h) (y0 + (p.2.1 : ℝ) * h) (z0 + (p.2.2 : ℝ) * h)

/-- The 6-neighbor cubic weave Laplacian divided by `h²` equals the exact sum
of the three axial centered second finite-difference quotients. -/
theorem cubicLaplacian3D_sample_div_sq (Φ : ℝ → ℝ → ℝ → ℝ) (x0 y0 z0 h : ℝ) :
    cubicLaplacian3D (sampleGrid3D Φ x0 y0 z0 h) (0, 0, 0) / h ^ 2
      = secondDiff (fun x => Φ x y0 z0) x0 h
        + secondDiff (fun y => Φ x0 y z0) y0 h
        + secondDiff (fun z => Φ x0 y0 z) z0 h := by
  unfold cubicLaplacian3D sampleGrid3D secondDiff
  simp only [Int.cast_zero, zero_mul, add_zero, zero_add, Int.cast_one, one_mul,
    zero_sub, Int.cast_neg, neg_mul, ← sub_eq_add_neg]
  ring

/-! ## 2. Exact second-difference continuum limit -/

/-- Exact convergence of the centered second difference quotient
`(f(x + h) - 2 f(x) + f(x - h)) / h² → f''(x)` as `h → 0` (`h ≠ 0`),
assuming `f` is differentiable near `x` and `deriv f` has derivative `f''`
at `x`. Proved via L'Hôpital's rule on `g(h) = f(x + h) + f(x - h) - 2 f(x)`
and `d(h) = h²`. -/
theorem tendsto_secondDiff {f : ℝ → ℝ} {x f'' : ℝ}
    (hf : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y)
    (hf'' : HasDerivAt (deriv f) f'' x) :
    Tendsto (fun h => secondDiff f x h) (𝓝[≠] 0) (𝓝 f'') := by
  -- Helper numerator g(h) = f(x + h) - 2 f(x) + f(x - h)
  let g : ℝ → ℝ := fun h => f (x + h) - 2 * f x + f (x - h)
  let g' : ℝ → ℝ := fun h => deriv f (x + h) - deriv f (x - h)
  have hplus_cont : ContinuousAt (fun h : ℝ => x + h) 0 := by fun_prop
  have hminus_cont : ContinuousAt (fun h : ℝ => x - h) 0 := by fun_prop
  have hdiff_ev : ∀ᶠ h in 𝓝 (0 : ℝ),
      DifferentiableAt ℝ f (x + h) ∧ DifferentiableAt ℝ f (x - h) := by
    have hp : ∀ᶠ h in 𝓝 (0 : ℝ), DifferentiableAt ℝ f (x + h) :=
      hplus_cont.tendsto.eventually (by simpa using hf)
    have hm : ∀ᶠ h in 𝓝 (0 : ℝ), DifferentiableAt ℝ f (x - h) :=
      hminus_cont.tendsto.eventually (by simpa using hf)
    exact hp.and hm
  have hg_hasDeriv : ∀ᶠ h in 𝓝[≠] (0 : ℝ), HasDerivAt g (g' h) h := by
    filter_upwards [nhdsWithin_le_nhds hdiff_ev] with h ⟨hp, hm⟩
    have h1 : HasDerivAt (fun t : ℝ => f (x + t)) (deriv f (x + h)) h := by
      have hid : HasDerivAt (fun t : ℝ => x + t) 1 h := (hasDerivAt_id h).const_add x
      simpa [Function.comp_def, mul_one] using hp.hasDerivAt.comp h hid
    have h2 : HasDerivAt (fun t : ℝ => f (x - t)) (-deriv f (x - h)) h := by
      have hid : HasDerivAt (fun t : ℝ => x - t) (-1) h := (hasDerivAt_id h).const_sub x
      simpa [Function.comp_def, mul_neg, mul_one] using hm.hasDerivAt.comp h hid
    have h3 : HasDerivAt (fun t : ℝ => f (x + t) - 2 * f x + f (x - t))
        (deriv f (x + h) - 0 + (-deriv f (x - h))) h :=
      (h1.sub (hasDerivAt_const h (2 * f x))).add h2
    convert h3 using 1
    ring
  have hd_hasDeriv : ∀ᶠ h in 𝓝[≠] (0 : ℝ), HasDerivAt (fun t : ℝ => t ^ 2) (2 * h) h := by
    filter_upwards with h
    simpa using (hasDerivAt_pow 2 h)
  have hd'_ne : ∀ᶠ h in 𝓝[≠] (0 : ℝ), (2 * h : ℝ) ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact mul_ne_zero (by norm_num) hh
  have hg_zero : Tendsto g (𝓝[≠] 0) (𝓝 0) := by
    have hfx : DifferentiableAt ℝ f x := hf.self_of_nhds
    have hcont : ContinuousAt g 0 := by
      have c1 : ContinuousAt (fun h : ℝ => f (x + h)) 0 :=
        ContinuousAt.comp (by simpa using hfx.continuousAt) hplus_cont
      have c2 : ContinuousAt (fun h : ℝ => f (x - h)) 0 :=
        ContinuousAt.comp (by simpa using hfx.continuousAt) hminus_cont
      exact (c1.sub continuousAt_const).add c2
    have hg0 : g 0 = 0 := by simp [g]; ring
    simpa [hg0] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hd_zero : Tendsto (fun t : ℝ => t ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun t : ℝ => t ^ 2) 0 := by fun_prop
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  -- Ratio of derivatives: (deriv f (x + h) - deriv f (x - h)) / (2 h) → f''
  have hratio : Tendsto (fun h : ℝ => g' h / (2 * h)) (𝓝[≠] 0) (𝓝 f'') := by
    have hslope_pos : Tendsto (fun h : ℝ => (deriv f (x + h) - deriv f x) / h)
        (𝓝[≠] 0) (𝓝 f'') := by
      simpa [hasDerivAt_iff_tendsto_slope_zero, smul_eq_mul, div_eq_inv_mul] using
        hf''.tendsto_slope_zero
    have hneg_map : Tendsto (fun h : ℝ => -h) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hcont : ContinuousAt (fun h : ℝ => -h) 0 := by fun_prop
        simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with h hh
        exact neg_ne_zero.mpr hh
    have hslope_neg : Tendsto (fun h : ℝ => (deriv f (x - h) - deriv f x) / (-h))
        (𝓝[≠] 0) (𝓝 f'') := by
      have hcomp := hslope_pos.comp hneg_map
      simpa [Function.comp_def, sub_eq_add_neg] using hcomp
    have havg : Tendsto (fun h : ℝ =>
        ((deriv f (x + h) - deriv f x) / h + (deriv f (x - h) - deriv f x) / (-h)) / 2)
        (𝓝[≠] 0) (𝓝 ((f'' + f'') / 2)) :=
      (hslope_pos.add hslope_neg).div_const 2
    have havg' : Tendsto (fun h : ℝ =>
        ((deriv f (x + h) - deriv f x) / h + (deriv f (x - h) - deriv f x) / (-h)) / 2)
        (𝓝[≠] 0) (𝓝 f'') := by
      simpa [add_halves] using havg
    refine havg'.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    simp only [g']
    field_simp [hh]
    ring
  have hlhop : Tendsto (fun h : ℝ => g h / h ^ 2) (𝓝[≠] 0) (𝓝 f'') :=
    HasDerivAt.lhopital_zero_nhdsNE hg_hasDeriv hd_hasDeriv hd'_ne hg_zero hd_zero hratio
  simpa [secondDiff, g] using hlhop

/-! ## 3. 3D discrete Wavetime wave operator → continuum wave operator -/

/-- Rescaled 3D discrete Wavetime wave residual at `(x, y, z, t)` with mesh
step `h` and local propagation speed `v`:
`(Δ²_tick Φ - v² Δ_cubic Φ) / h²`. -/
noncomputable def discreteWaveResidual3D (v : ℝ) (Φ : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x y z t h : ℝ) : ℝ :=
  secondDiff (fun s => Φ x y z s) t h
    - v ^ 2 * (cubicLaplacian3D (sampleGrid3D (fun a b c => Φ a b c t) x y z h) (0, 0, 0) / h ^ 2)

/-- **3D Discrete-to-Continuum Wavetime Wave Limit.** For any field `Φ` whose
axial slices at `(x, y, z, t)` are twice-differentiable, the rescaled 3D
discrete Wavetime wave residual converges as `h → 0` (`h ≠ 0`) to the exact
3D continuum wave operator `∂²_t Φ - c² (∂²_x Φ + ∂²_y Φ + ∂²_z Φ)`. -/
theorem tendsto_discreteWave_3D (c : ℝ) (Φ : ℝ → ℝ → ℝ → ℝ → ℝ)
    {x y z t Φtt Φxx Φyy Φzz : ℝ}
    (ht : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ (fun u => Φ x y z u) s)
    (htt : HasDerivAt (deriv (fun u => Φ x y z u)) Φtt t)
    (hx : ∀ᶠ a in 𝓝 x, DifferentiableAt ℝ (fun u => Φ u y z t) a)
    (hxx : HasDerivAt (deriv (fun u => Φ u y z t)) Φxx x)
    (hy : ∀ᶠ b in 𝓝 y, DifferentiableAt ℝ (fun u => Φ x u z t) b)
    (hyy : HasDerivAt (deriv (fun u => Φ x u z t)) Φyy y)
    (hz : ∀ᶠ d in 𝓝 z, DifferentiableAt ℝ (fun u => Φ x y u t) d)
    (hzz : HasDerivAt (deriv (fun u => Φ x y u t)) Φzz z) :
    Tendsto (fun h => discreteWaveResidual3D c Φ x y z t h) (𝓝[≠] 0)
      (𝓝 (Φtt - c ^ 2 * (Φxx + Φyy + Φzz))) := by
  have hT := tendsto_secondDiff ht htt
  have hX := tendsto_secondDiff hx hxx
  have hY := tendsto_secondDiff hy hyy
  have hZ := tendsto_secondDiff hz hzz
  have hLap : Tendsto (fun h =>
      cubicLaplacian3D (sampleGrid3D (fun a b d => Φ a b d t) x y z h) (0, 0, 0) / h ^ 2)
      (𝓝[≠] 0) (𝓝 (Φxx + Φyy + Φzz)) := by
    have hsum := (hX.add hY).add hZ
    refine hsum.congr (fun h => (cubicLaplacian3D_sample_div_sq (fun a b d => Φ a b d t) x y z h).symm)
  exact hT.sub (hLap.const_mul (c ^ 2))

/-- **Inhomogeneous / Local-Tick Continuum Limit.** When each patch carries
local mass cost `m(x, y, z)` and propagates at local speed
`lightSpeed c (m x y z) = c * tick (m x y z)`, the rescaled 3D discrete weave
wave residual converges as `h → 0` to the curved/optical wave operator
`∂²_t Φ - (c * tick (m x y z))² ∇² Φ`. -/
theorem tendsto_discreteWave_3D_localTick (c : ℝ) (m : ℝ → ℝ → ℝ → ℝ)
    (Φ : ℝ → ℝ → ℝ → ℝ → ℝ)
    {x y z t Φtt Φxx Φyy Φzz : ℝ}
    (ht : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ (fun u => Φ x y z u) s)
    (htt : HasDerivAt (deriv (fun u => Φ x y z u)) Φtt t)
    (hx : ∀ᶠ a in 𝓝 x, DifferentiableAt ℝ (fun u => Φ u y z t) a)
    (hxx : HasDerivAt (deriv (fun u => Φ u y z t)) Φxx x)
    (hy : ∀ᶠ b in 𝓝 y, DifferentiableAt ℝ (fun u => Φ x u z t) b)
    (hyy : HasDerivAt (deriv (fun u => Φ x u z t)) Φyy y)
    (hz : ∀ᶠ d in 𝓝 z, DifferentiableAt ℝ (fun u => Φ x y u t) d)
    (hzz : HasDerivAt (deriv (fun u => Φ x y u t)) Φzz z) :
    Tendsto (fun h => discreteWaveResidual3D (lightSpeed c (m x y z)) Φ x y z t h) (𝓝[≠] 0)
      (𝓝 (Φtt - (c * tick (m x y z)) ^ 2 * (Φxx + Φyy + Φzz))) := by
  simpa [lightSpeed] using
    tendsto_discreteWave_3D (lightSpeed c (m x y z)) Φ ht htt hx hxx hy hyy hz hzz

/-! ## 4. Exact 3D Von Neumann CFL stability criterion -/

/-- The Von Neumann amplification discriminant parameter for the 3D 7-point
explicit wave stencil with Courant number `ν = c Δt / h` and phase angles
`(θx, θy, θz) = (k_x h / 2, k_y h / 2, k_z h / 2)`:
`G² - 2 A G + 1 = 0` has unit-modulus roots (`|G| = 1`) iff `|A| ≤ 1`. -/
noncomputable def vonNeumannA3D (ν θx θy θz : ℝ) : ℝ :=
  1 - 2 * ν ^ 2 * (Real.sin θx ^ 2 + Real.sin θy ^ 2 + Real.sin θz ^ 2)

/-- **3D Courant-Friedrichs-Lewy (CFL) Stability Equivalence.** The 3D 7-point
discrete wave scheme is Von Neumann stable (`|A(ν, θx, θy, θz)| ≤ 1` for all
Fourier modes `(θx, θy, θz) ∈ ℝ³`) if and only if `3 ν² ≤ 1`
(equivalently `|ν| ≤ 1 / √3`). -/
theorem cfl_3D_iff (ν : ℝ) :
    (∀ θx θy θz : ℝ, |vonNeumannA3D ν θx θy θz| ≤ 1) ↔ 3 * ν ^ 2 ≤ 1 := by
  constructor
  · intro h
    have hpi := h (Real.pi / 2) (Real.pi / 2) (Real.pi / 2)
    unfold vonNeumannA3D at hpi
    rw [Real.sin_pi_div_two] at hpi
    have hlow := (abs_le.mp hpi).1
    linarith
  · intro h θx θy θz
    unfold vonNeumannA3D
    have hx : 0 ≤ Real.sin θx ^ 2 ∧ Real.sin θx ^ 2 ≤ 1 :=
      ⟨sq_nonneg _, Real.sin_sq_le_one θx⟩
    have hy : 0 ≤ Real.sin θy ^ 2 ∧ Real.sin θy ^ 2 ≤ 1 :=
      ⟨sq_nonneg _, Real.sin_sq_le_one θy⟩
    have hz : 0 ≤ Real.sin θz ^ 2 ∧ Real.sin θz ^ 2 ≤ 1 :=
      ⟨sq_nonneg _, Real.sin_sq_le_one θz⟩
    have hsum_nn : 0 ≤ Real.sin θx ^ 2 + Real.sin θy ^ 2 + Real.sin θz ^ 2 := by linarith
    have hsum_le : Real.sin θx ^ 2 + Real.sin θy ^ 2 + Real.sin θz ^ 2 ≤ 3 := by linarith
    have hν2 : 0 ≤ ν ^ 2 := sq_nonneg ν
    rw [abs_le]
    constructor
    · nlinarith
    · nlinarith

/-! ## 5. Axiom audit -/
#print axioms cubicAdj3D_symm
#print axioms cubicLaplacian3D_sample_div_sq
#print axioms tendsto_secondDiff
#print axioms tendsto_discreteWave_3D
#print axioms tendsto_discreteWave_3D_localTick
#print axioms cfl_3D_iff
end Wavetime
