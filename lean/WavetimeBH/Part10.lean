import WavetimeBH.Part09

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
theorem box4FlatP_pole (P V s : ℝ) (hs : s ≠ 0) :
    box4FlatP P (fun s => 1 / s + V * Real.log s) s
      = (P + 2 * V) / s + P * V * Real.log s := by
  unfold box4FlatP
  rw [box4Flat_one_div_add_log V s hs]
  field_simp
  ring
theorem box4FlatP_residue (P V s : ℝ) (hs : s ≠ 0) :
    s * box4FlatP P (fun s => 1 / s + V * Real.log s) s
      = (P + 2 * V) + P * V * s * Real.log s := by
  rw [box4FlatP_pole P V s hs]
  field_simp
theorem box4FlatP_pole_cancel (P s : ℝ) (hs : s ≠ 0) :
    box4FlatP P (fun s => 1 / s - (P / 2) * Real.log s) s
      = -(P ^ 2 / 2) * Real.log s := by
  have h := box4FlatP_pole P (-P / 2) s hs
  rw [show (fun s => 1 / s + (-P / 2) * Real.log s)
      = fun s => 1 / s - (P / 2) * Real.log s by funext s; ring] at h
  rw [h]
  ring
noncomputable def wightman4dFlat (s : ℝ) : ℝ := 1 / (4 * Real.pi ^ 2 * s)
theorem wightman4dFlat_eq_hadamard (s : ℝ) (hs : s ≠ 0) :
    wightman4dFlat s = hadamard (1 / (4 * Real.pi ^ 2)) 0 0 s := by
  unfold wightman4dFlat hadamard hadamardSingular
  rw [zero_mul, add_zero]
  field_simp
  ring
theorem box4Flat_wightman4d (s : ℝ) (hs : s ≠ 0) : box4Flat wightman4dFlat s = 0 := by
  have h : wightman4dFlat = fun s => (1 / (4 * Real.pi ^ 2)) / s := by
    funext s; unfold wightman4dFlat; ring
  rw [h]
  exact box4Flat_const_div _ s hs
theorem hadamard2d_V_free (V u v : ℝ) (hu : u ≠ 0) (hv : v ≠ 0) :
    waveOperatorNull (fun u v => hadamard 0 V 0 (u * v)) u v = 0 := by
  unfold waveOperatorNull
  have inner : ∀ w, w ≠ 0 → deriv (fun u => hadamard 0 V 0 (u * w)) u = V * u⁻¹ := by
    intro w hw
    have hlog : (fun u => hadamard 0 V 0 (u * w)) =ᶠ[𝓝 u]
        fun u => V * (Real.log u + Real.log w) := by
      filter_upwards [(isOpen_ne (x := (0 : ℝ))).mem_nhds hu] with x hx
      unfold hadamard hadamardSingular
      rw [Real.log_mul hx hw]
      ring
    rw [hlog.deriv_eq]
    rw [show (fun u : ℝ => V * (Real.log u + Real.log w))
        = (fun u => V * Real.log u) + (fun _ => V * Real.log w) by
          funext u; rw [Pi.add_apply, mul_add]]
    rw [deriv_add]
    · rw [deriv_const_mul V (Real.differentiableAt_log hu), Real.deriv_log]
      simp
    · exact (Real.differentiableAt_log hu).const_mul V
    · fun_prop
  have houter : (fun w => deriv (fun u => hadamard 0 V 0 (u * w)) u) =ᶠ[𝓝 v]
      fun w => V * u⁻¹ := by
    filter_upwards [(isOpen_ne (x := (0 : ℝ))).mem_nhds hv] with w hw
    exact inner w hw
  rw [houter.deriv_eq]
  simp
/-- In flat 4D, the U transport equation `2C + (B-4)U = 0` with
`B = □σ = 4` and `C = ∇σ·∇U = 2σ U'` forces `U' = 0`: `U` is constant. -/
theorem hadamard4_U_transport_flat (U : ℝ → ℝ) (s : ℝ) (hs : s ≠ 0)
    (h : hadamard4DoublePole 4 (2 * s * deriv U s) (U s) = 0) :
    deriv U s = 0 := by
  unfold hadamard4DoublePole at h
  norm_num at h
  rcases h with h' | h'
  · exact absurd h' hs
  · exact h'
/-- Model 4D operator with a curvature correction `□σ = 4 + b₁σ`:
`2σ F'' + (4 + b₁σ) F'`. -/
noncomputable def box4Curved (b1 : ℝ) (F : ℝ → ℝ) (s : ℝ) : ℝ :=
  2 * s * deriv (deriv F) s + (4 + b1 * s) * deriv F s
theorem box4Curved_zero (F : ℝ → ℝ) (s : ℝ) : box4Curved 0 F s = box4Flat F s := by
  unfold box4Curved box4Flat
  ring_nf
/-- The U transport equation in the curved model reduces to the ODE
`4U' + b₁U = 0`. -/
theorem hadamard4_U_transport_curved {b1 : ℝ} {U : ℝ → ℝ} {s : ℝ} (hs : s ≠ 0)
    (h : hadamard4DoublePole (4 + b1 * s) (2 * s * deriv U s) (U s) = 0) :
    4 * deriv U s + b1 * U s = 0 := by
  unfold hadamard4DoublePole at h
  have h' : s * (4 * deriv U s + b1 * U s) = 0 := by nlinarith [h]
  rcases mul_eq_zero.mp h' with h'' | h''
  · exact absurd h'' hs
  · exact h''
/-- The transport solution with `U(0) = 1` is `U = exp(-b₁σ/4)`. -/
theorem U_transport_curved_solution (b1 s : ℝ) :
    4 * deriv (fun s => Real.exp (-b1 * s / 4)) s
      + b1 * Real.exp (-b1 * s / 4) = 0 := by
  have h : deriv (fun s : ℝ => Real.exp (-b1 * s / 4))
      = fun s => Real.exp (-b1 * s / 4) * (-b1 / 4) := by
    funext s
    rw [show (fun s : ℝ => Real.exp (-b1 * s / 4))
        = Real.exp ∘ (fun s => -b1 * s / 4) from rfl]
    rw [deriv_comp s Real.differentiableAt_exp (by fun_prop), Real.deriv_exp]
    congr 1
    rw [show (fun s : ℝ => -b1 * s / 4) = fun s => (-b1 / 4) * s by funext s; ring]
    rw [deriv_const_mul (-b1 / 4) (by fun_prop), deriv_id'']
    simp
  rw [h]
  ring
def hadamard4SinglePoleP (B D E U V P : ℝ) : ℝ := D + 2 * E + (B - 2) * V + P * U
/-- At coincidence, the V recursion with a potential fixes
`V = -(□U + P)/2` (the trace-anomaly relation). -/
theorem hadamard4_V_coincidence_potential {D V P : ℝ}
    (h : hadamard4SinglePoleP 4 D 0 1 V P = 0) : V = -(D + P) / 2 := by
  unfold hadamard4SinglePoleP at h
  norm_num at h
  linarith
theorem box4Radial_exp (t r : ℝ) (hr : r ≠ 0) :
    box4Radial Real.exp t r = box4Flat Real.exp (sigma4 t r) := by
  have h1 : deriv Real.exp = Real.exp := Real.deriv_exp
  exact box4Radial_comp (fun _ => Real.differentiableAt_exp)
    (fun s => by rw [h1]; exact Real.differentiableAt_exp) t r hr
theorem box4Flat_exp (s : ℝ) :
    box4Flat Real.exp s = Real.exp s * (2 * s + 4) := by
  unfold box4Flat
  have h1 : deriv Real.exp = Real.exp := Real.deriv_exp
  rw [h1]
  rw [h1]
  ring

/-! ## Topological charge spectrum of the tick-phase defect -/
/-- A tick-phase configuration has winding `N` when one full turn advances
the phase by `2πN`. -/
def HasWinding (Θ : ℝ → ℝ) (N : ℝ) : Prop :=
  ∀ x, Θ (x + 2 * Real.pi) = Θ x + 2 * Real.pi * N
/-- The defect field `e^{iΘ}` is single-valued: a full turn changes the phase
by an integer multiple of `2π`. -/
def PhaseSingleValued (Θ : ℝ → ℝ) : Prop :=
  ∀ x, ∃ k : ℤ, Θ (x + 2 * Real.pi) = Θ x + 2 * Real.pi * k
/-- The linear phase `Θ(x) = N x` has winding `N`. -/
theorem hasWinding_linear (N : ℝ) : HasWinding (fun x => N * x) N := by
  intro x; ring
/-- Fusing two defects adds their windings. -/
theorem hasWinding_add {Θ₁ Θ₂ : ℝ → ℝ} {N₁ N₂ : ℝ}
    (h₁ : HasWinding Θ₁ N₁) (h₂ : HasWinding Θ₂ N₂) :
    HasWinding (fun x => Θ₁ x + Θ₂ x) (N₁ + N₂) := by
  intro x
  simp only [h₁ x, h₂ x]
  ring
/-- Charge conjugation reverses the winding. -/
theorem hasWinding_neg {Θ : ℝ → ℝ} {N : ℝ} (h : HasWinding Θ N) :
    HasWinding (fun x => -Θ x) (-N) := by
  intro x
  simp only [h x]
  ring
/-- A winding is unique. -/
theorem hasWinding_unique {Θ : ℝ → ℝ} {N M : ℝ}
    (hN : HasWinding Θ N) (hM : HasWinding Θ M) : N = M := by
  have h := hN 0
  have h' := hM 0
  have h2 : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have : 2 * Real.pi * N = 2 * Real.pi * M := by linarith
  exact mul_left_cancel₀ h2 this
/-- Single-valuedness forces the winding to be an integer. -/
theorem hasWinding_int {Θ : ℝ → ℝ} {N : ℝ}
    (hN : HasWinding Θ N) (h : PhaseSingleValued Θ) : ∃ k : ℤ, N = k := by
  obtain ⟨k, hk⟩ := h 0
  have h0 := hN 0
  have h2 : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have heq : 2 * Real.pi * N = 2 * Real.pi * (k : ℝ) := by
    rw [h0] at hk
    linarith
  exact ⟨k, mul_left_cancel₀ h2 heq⟩
/-- The integer winding configuration is single-valued. -/
theorem phaseSingleValued_linear (k : ℤ) :
    PhaseSingleValued (fun x => (k : ℝ) * x) := by
  intro x
  exact ⟨k, by push_cast; ring⟩
/-- The charge spectrum is exactly the integers: every winding is an integer
and every integer occurs. -/
theorem charge_spectrum :
    {N : ℝ | ∃ Θ : ℝ → ℝ, HasWinding Θ N ∧ PhaseSingleValued Θ}
      = Set.range (fun k : ℤ => (k : ℝ)) := by
  ext N
  constructor
  · rintro ⟨Θ, hN, h⟩
    obtain ⟨k, rfl⟩ := hasWinding_int hN h
    exact ⟨k, rfl⟩
  · rintro ⟨k, rfl⟩
    exact ⟨fun x => (k : ℝ) * x, hasWinding_linear _, phaseSingleValued_linear k⟩
end Wavetime
