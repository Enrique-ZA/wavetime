import WavetimeLightspeed.Part01

namespace Wavetime
open Filter Topology
open scoped BigOperators

/-! ## 1. Riding and paddling -/
/-- `gamma → ∞` as `v → c` from below: the relativistic cost diverges at the
wave speed. -/
theorem tendsto_relativisticGamma {c : ℝ} (hc : 0 < c) :
    Tendsto (fun v : ℝ => relativisticGamma v c) (𝓝[<] c) atTop := by
  have hc' : c ≠ 0 := hc.ne'
  have hval : 1 - c ^ 2 / c ^ 2 = 0 := by
    field_simp
    ring
  have hcont : Tendsto (fun v : ℝ => 1 - v ^ 2 / c ^ 2) (𝓝[<] c) (𝓝 0) := by
    have hcontf : Continuous (fun v : ℝ => 1 - v ^ 2 / c ^ 2) := by fun_prop
    have h : Tendsto (fun v : ℝ => 1 - v ^ 2 / c ^ 2) (𝓝 c)
        (𝓝 (1 - c ^ 2 / c ^ 2)) := hcontf.tendsto c
    rw [hval] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ v : ℝ in 𝓝[<] c, 1 - v ^ 2 / c ^ 2 ∈ Set.Ioi (0 : ℝ) := by
    filter_upwards [Ioo_mem_nhdsLT (show -c < c by linarith)] with v hv
    have hv2 : v ^ 2 < c ^ 2 := by nlinarith [hv.1, hv.2]
    have : v ^ 2 / c ^ 2 < 1 := by
      rw [div_lt_one (by positivity)]
      simpa using hv2
    exact sub_pos.mpr this
  have hmono : Tendsto (fun v : ℝ => (1 - v ^ 2 / c ^ 2)⁻¹) (𝓝[<] c) atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hcont, hev⟩)
  have hsqrt : Tendsto (fun v : ℝ => Real.sqrt ((1 - v ^ 2 / c ^ 2)⁻¹)) (𝓝[<] c) atTop :=
    Real.tendsto_sqrt_atTop.comp hmono
  refine hsqrt.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show -c < c by linarith)] with v hv
  have hv2 : v ^ 2 < c ^ 2 := by nlinarith [hv.1, hv.2]
  have hy : 0 < 1 - v ^ 2 / c ^ 2 := by
    have : v ^ 2 / c ^ 2 < 1 := by
      rw [div_lt_one (by positivity)]
      simpa using hv2
    linarith
  simp only [relativisticGamma]
  rw [Real.sqrt_inv]
  simp [one_div]
/-- The relativistic kinetic energy diverges at the wave speed. -/
theorem tendsto_relativisticKinetic {m c : ℝ} (hm : 0 < m) (hc : 0 < c) :
    Tendsto (fun v : ℝ => relativisticKinetic m v c) (𝓝[<] c) atTop := by
  have hg : Tendsto (fun v : ℝ => relativisticGamma v c - 1) (𝓝[<] c) atTop := by
    have h := tendsto_relativisticGamma hc
    have h' := tendsto_atTop_add_const_right (𝓝[<] c) (-1) h
    simpa [sub_eq_add_neg] using h'
  have hmc : 0 < m * c ^ 2 := by positivity
  have h := hg.const_mul_atTop hmc
  refine h.congr' ?_
  filter_upwards with v
  simp only [relativisticKinetic]
  ring

/-! ## 6. Paddling cost (a model choice) -/
/-- The cost of working against the weave instead of riding it: quadratic in
the relative speed. This is a modelling choice, not a consequence of the four
pillars. -/
noncomputable def paddlingCost (m v c : ℝ) : ℝ :=
  m * (relativeSpeed m v c / c) ^ 2

theorem paddlingCost_nonneg {m v c : ℝ} (hm : 0 ≤ m) :
    0 ≤ paddlingCost m v c := by
  simp only [paddlingCost]
  positivity
/-- In the riding state there is no paddling cost: the weave carries you. -/
theorem paddlingCost_riding_zero {m v c : ℝ} (h : Riding m v c) :
    paddlingCost m v c = 0 := by
  simp [paddlingCost, riding_relative_zero h]
/-- Any mismatch with the wave costs something. -/
theorem paddlingCost_pos {m v c : ℝ} (hm : 0 < m) (hc : c ≠ 0)
    (h : ¬ Riding m v c) : 0 < paddlingCost m v c := by
  have hrel : relativeSpeed m v c ≠ 0 := fun hz =>
    h (riding_iff_relative_zero.mpr hz)
  have hdiv : relativeSpeed m v c / c ≠ 0 := div_ne_zero hrel hc
  simp only [paddlingCost]
  exact mul_pos hm (sq_pos_of_ne_zero hdiv)

/-! ## 7. A capture model: damping, phase locking and energy exchange -/
/-- State of the vibrational capture model: relative speed `w`, weave mode
energy `e`, relative phase `φ`. -/
structure CaptureState where
  w : ℝ
  e : ℝ
  φ : ℝ
@[ext]
theorem CaptureState.ext {s t : CaptureState} (h1 : s.w = t.w) (h2 : s.e = t.e)
    (h3 : s.φ = t.φ) : s = t := by
  cases s
  cases t
  simp_all
/-- One coupling step. A fraction `κ` of the relative speed is damped away,
its kinetic energy is transferred to the weave mode, and the phase slips by
`ω w`. This is a *model* of the coupling, not a consequence of the four
pillars. -/
noncomputable def captureStep (κ ω : ℝ) (s : CaptureState) : CaptureState where
  w := (1 - κ) * s.w
  e := s.e + κ * (1 - κ / 2) * s.w ^ 2
  φ := s.φ + ω * s.w
/-- Total energy: relative kinetic plus weave vibrational. -/
noncomputable def captureEnergy (s : CaptureState) : ℝ := s.w ^ 2 / 2 + s.e
/-- The energy is exactly conserved by one coupling step. -/
theorem captureEnergy_step (κ ω : ℝ) (s : CaptureState) :
    captureEnergy (captureStep κ ω s) = captureEnergy s := by
  simp only [captureEnergy, captureStep]
  ring
/-- Explicit relative speed after `n` coupling ticks: geometric damping. -/
noncomputable def captureSpeed (κ w₀ : ℝ) (n : ℕ) : ℝ := (1 - κ) ^ n * w₀
/-- Explicit weave phase after `n` ticks. -/
noncomputable def capturePhase (κ ω w₀ φ₀ : ℝ) (n : ℕ) : ℝ :=
  φ₀ + ω * w₀ * ∑ k ∈ Finset.range n, (1 - κ) ^ k
/-- Explicit weave mode energy after `n` ticks. -/
noncomputable def captureWeaveEnergy (κ w₀ e₀ : ℝ) (n : ℕ) : ℝ :=
  e₀ + κ * (1 - κ / 2) * w₀ ^ 2 * ∑ k ∈ Finset.range n, ((1 - κ) ^ 2) ^ k
/-- Relative kinetic energy after `n` ticks. -/
noncomputable def captureKinetic (κ w₀ : ℝ) (n : ℕ) : ℝ :=
  captureSpeed κ w₀ n ^ 2 / 2
/-- The explicit state sequence. -/
noncomputable def captureState (κ ω w₀ e₀ φ₀ : ℝ) (n : ℕ) : CaptureState where
  w := captureSpeed κ w₀ n
  e := captureWeaveEnergy κ w₀ e₀ n
  φ := capturePhase κ ω w₀ φ₀ n
theorem captureSpeed_succ (κ w₀ : ℝ) (n : ℕ) :
    captureSpeed κ w₀ (n + 1) = (1 - κ) * captureSpeed κ w₀ n := by
  simp [captureSpeed, pow_succ]
  ring
theorem captureSpeed_sq (κ w₀ : ℝ) (n : ℕ) :
    captureSpeed κ w₀ n ^ 2 = ((1 - κ) ^ 2) ^ n * w₀ ^ 2 := by
  rw [captureSpeed, mul_pow, ← pow_mul, mul_comm n 2, pow_mul]
theorem capturePhase_succ (κ ω w₀ φ₀ : ℝ) (n : ℕ) :
    capturePhase κ ω w₀ φ₀ (n + 1)
      = capturePhase κ ω w₀ φ₀ n + ω * captureSpeed κ w₀ n := by
  simp [capturePhase, captureSpeed, Finset.sum_range_succ]
  ring
theorem captureWeaveEnergy_succ (κ w₀ e₀ : ℝ) (n : ℕ) :
    captureWeaveEnergy κ w₀ e₀ (n + 1)
      = captureWeaveEnergy κ w₀ e₀ n + κ * (1 - κ / 2) * captureSpeed κ w₀ n ^ 2 := by
  rw [captureWeaveEnergy, Finset.sum_range_succ, captureWeaveEnergy, captureSpeed_sq]
  ring
theorem captureKinetic_succ (κ w₀ : ℝ) (n : ℕ) :
    captureKinetic κ w₀ (n + 1) = (1 - κ) ^ 2 * captureKinetic κ w₀ n := by
  simp [captureKinetic, captureSpeed_succ]
  ring
theorem captureKinetic_nonneg (κ w₀ : ℝ) (n : ℕ) : 0 ≤ captureKinetic κ w₀ n := by
  simp [captureKinetic]
  positivity
/-- The explicit sequences are exactly the iterates of the coupling step:
the model is consistent. -/
theorem captureState_succ (κ ω w₀ e₀ φ₀ : ℝ) (n : ℕ) :
    captureState κ ω w₀ e₀ φ₀ (n + 1)
      = captureStep κ ω (captureState κ ω w₀ e₀ φ₀ n) := by
  ext <;>
    simp [captureState, captureStep, captureSpeed_succ, captureWeaveEnergy_succ,
      capturePhase_succ, eq_comm]
/-- Energy bookkeeping: at every tick, weave energy gain equals relative
kinetic energy loss. -/
theorem captureEnergy_exchange (κ w₀ e₀ : ℝ) (n : ℕ) :
    captureWeaveEnergy κ w₀ e₀ (n + 1) - captureWeaveEnergy κ w₀ e₀ n
      = captureKinetic κ w₀ n - captureKinetic κ w₀ (n + 1) := by
  rw [captureWeaveEnergy_succ, captureKinetic_succ]
  simp [captureKinetic]
  ring
/-- Total energy is conserved at every tick. -/
theorem captureEnergy_conserved (κ w₀ e₀ : ℝ) (n : ℕ) :
    captureKinetic κ w₀ n + captureWeaveEnergy κ w₀ e₀ n = w₀ ^ 2 / 2 + e₀ := by
  induction n with
  | zero => simp [captureKinetic, captureWeaveEnergy, captureSpeed]
  | succ n ih =>
      have h := captureEnergy_exchange κ w₀ e₀ n
      linarith
/-- Capture: for `0 < κ < 1` the relative speed decays to zero. -/
theorem tendsto_captureSpeed {κ w₀ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) :
    Tendsto (fun n => captureSpeed κ w₀ n) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (1 - κ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
  simpa [captureSpeed] using h.mul_const w₀
theorem tendsto_captureKinetic {κ w₀ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) :
    Tendsto (fun n => captureKinetic κ w₀ n) atTop (𝓝 0) := by
  have h := tendsto_captureSpeed (w₀ := w₀) hκ0 hκ1
  have h2 : Tendsto (fun n => captureSpeed κ w₀ n ^ 2) atTop (𝓝 0) := by
    simpa [pow_two] using h.mul h
  simpa [captureKinetic] using h2.div_const 2
theorem hasSum_geometric_capture {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) :
    HasSum (fun k : ℕ => (1 - κ) ^ k) (1 / κ) := by
  have h := hasSum_geometric_of_lt_one (by linarith : (0 : ℝ) ≤ 1 - κ) (by linarith : 1 - κ < 1)
  convert h using 1
  rw [show 1 - (1 - κ) = κ by ring, one_div]
/-- Phase locking: the phase converges, because the phase increments are
summable once the relative speed is captured. -/
theorem tendsto_capturePhase {κ ω w₀ φ₀ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) :
    Tendsto (fun n => capturePhase κ ω w₀ φ₀ n) atTop (𝓝 (φ₀ + ω * w₀ / κ)) := by
  have hsum := (hasSum_geometric_capture hκ0 hκ1).tendsto_sum_nat
  have h : Tendsto (fun n => ω * w₀ * ∑ k ∈ Finset.range n, (1 - κ) ^ k) atTop
      (𝓝 (ω * w₀ * (1 / κ))) := hsum.const_mul (ω * w₀)
  have hconst : Tendsto (fun _ : ℕ => φ₀) atTop (𝓝 φ₀) := tendsto_const_nhds
  have h' := hconst.add h
  have hval : φ₀ + ω * w₀ * (1 / κ) = φ₀ + ω * w₀ / κ := by ring
  rw [hval] at h'
  simpa [capturePhase] using h'
end Wavetime
