import WavetimeLightspeed.Part02

namespace Wavetime
open Filter Topology
open scoped BigOperators

/-! ## 1. Riding and paddling -/
/-- All relative kinetic energy ends in the weave mode. -/
theorem tendsto_captureWeaveEnergy {κ w₀ e₀ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) :
    Tendsto (fun n => captureWeaveEnergy κ w₀ e₀ n) atTop (𝓝 (e₀ + w₀ ^ 2 / 2)) := by
  have hk := tendsto_captureKinetic (w₀ := w₀) hκ0 hκ1
  have hconst : Tendsto (fun _ : ℕ => w₀ ^ 2 / 2 + e₀) atTop (𝓝 (w₀ ^ 2 / 2 + e₀)) :=
    tendsto_const_nhds
  have h := hconst.sub hk
  rw [show w₀ ^ 2 / 2 + e₀ - 0 = e₀ + w₀ ^ 2 / 2 by ring] at h
  refine h.congr' ?_
  filter_upwards with n
  have hc := captureEnergy_conserved κ w₀ e₀ n
  linarith
/-- The weave energy never decreases while energy is being transferred. -/
theorem captureWeaveEnergy_monotone {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ2 : κ ≤ 2)
    (w₀ e₀ : ℝ) : Monotone (captureWeaveEnergy κ w₀ e₀) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [captureWeaveEnergy_succ]
  have h2 : 0 ≤ 1 - κ / 2 := by linarith
  have h3 : 0 ≤ captureSpeed κ w₀ n ^ 2 := sq_nonneg _
  have : 0 ≤ κ * (1 - κ / 2) * captureSpeed κ w₀ n ^ 2 := by positivity
  linarith
/-- Lyapunov stability of riding: a small relative speed stays small. -/
theorem captureSpeed_abs_le {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (w₀ : ℝ) (n : ℕ) :
    |captureSpeed κ w₀ n| ≤ |w₀| := by
  rw [captureSpeed, abs_mul, abs_pow]
  have h : |1 - κ| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  calc |1 - κ| ^ n * |w₀| ≤ 1 ^ n * |w₀| := by gcongr
    _ = |w₀| := by simp
theorem capture_stable {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    ∀ ε : ℝ, 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧ ∀ w₀ : ℝ, |w₀| < δ → ∀ n : ℕ, |captureSpeed κ w₀ n| < ε := by
  intro ε hε
  exact ⟨ε, hε, fun w₀ hw n => lt_of_le_of_lt (captureSpeed_abs_le hκ0 hκ1 w₀ n) hw⟩
/-- The phase stops slipping exactly when the knot rides: zero relative speed
gives zero phase increment. -/
theorem capturePhase_succ_of_riding {κ ω w₀ φ₀ : ℝ} (h : w₀ = 0) (n : ℕ) :
    capturePhase κ ω w₀ φ₀ (n + 1) = capturePhase κ ω w₀ φ₀ n := by
  rw [capturePhase_succ, h]
  simp [captureSpeed]
/-- If the relative speed tends to zero, the knot tends to the riding state
`v = lightSpeed c m`. -/
theorem tendsto_riding_of_tendsto_relative {m c : ℝ} {w : ℕ → ℝ}
    (h : Tendsto w atTop (𝓝 0)) :
    Tendsto (fun n => lightSpeed c m + w n) atTop (𝓝 (lightSpeed c m)) := by
  simpa using tendsto_const_nhds.add h

/-! ## 8. Deriving the coupling law from the weave

The coupling law used in Section 7 was a model choice. The four pillars
constrain it much more than that. The weave is a linear wave field (pillar 2),
so its energy is conserved; its neighbour relation is symmetric, so the
coupling is odd in the relative speed; and the phase seen by a moving knot
slips at the relative frequency (Doppler). What follows derives the *shape* of
the law from these facts, leaving only the coupling strength `κ` free. -/

/-! ### 8.1 The weave conserves energy -/
section WeaveEnergy
variable {P : Type*} [Fintype P]

/-! The symmetry of the neighbour relation, and the Dirichlet form of the
Laplacian, are the two algebraic facts behind energy conservation. -/
theorem sum_adj_comm (W : Weave P) [DecidableRel W.adj] (f : P → P → ℝ) :
    ∑ p, ∑ q, (if W.adj p q then f p q else 0)
      = ∑ p, ∑ q, (if W.adj p q then f q p else 0) := by
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  by_cases h : W.adj p q
  · have h' : W.adj q p := W.symm h
    simp [h, h']
  · have h' : ¬ W.adj q p := fun hh => h (W.symm hh)
    simp [h, h']
theorem laplacian_dirichlet (W : Weave P) [DecidableRel W.adj] (ψ φ : P → ℝ) :
    ∑ p, ψ p * laplacian W φ p
      = - (1 / 2) * ∑ p, ∑ q,
          (if W.adj p q then (ψ q - ψ p) * (φ q - φ p) else 0) := by
  set A : ℝ := ∑ p, ∑ q, (if W.adj p q then ψ p * φ q else 0) with hAdef
  set B : ℝ := ∑ p, ∑ q, (if W.adj p q then ψ p * φ p else 0) with hBdef
  have hA : A = ∑ p, ∑ q, (if W.adj p q then ψ q * φ p else 0) :=
    sum_adj_comm W (fun p q => ψ p * φ q)
  have hB : B = ∑ p, ∑ q, (if W.adj p q then ψ q * φ q else 0) :=
    sum_adj_comm W (fun p q => ψ p * φ p)
  have hL : ∑ p, ψ p * laplacian W φ p = A - B := by
    have h1 : ∑ p, ψ p * laplacian W φ p
        = ∑ p, ∑ q, (if W.adj p q then ψ p * (φ q - φ p) else 0) := by
      apply Finset.sum_congr rfl
      intro p _
      rw [laplacian, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      by_cases h : W.adj p q
      · simp only [h, ite_true]
      · simp only [h, ite_false, mul_zero]
    have h2 : ∑ p, ∑ q, (if W.adj p q then ψ p * (φ q - φ p) else 0)
        = ∑ p, ∑ q, ((if W.adj p q then ψ p * φ q else 0)
            - (if W.adj p q then ψ p * φ p else 0)) := by
      apply Finset.sum_congr rfl
      intro p _
      apply Finset.sum_congr rfl
      intro q _
      by_cases h : W.adj p q
      · simp only [h, ite_true]
        ring
      · simp [h]
    rw [h1, h2]
    simp only [Finset.sum_sub_distrib]
    rw [← hAdef, ← hBdef]
  have hS : ∑ p, ∑ q, (if W.adj p q then (ψ q - ψ p) * (φ q - φ p) else 0)
      = 2 * (B - A) := by
    have h2 : ∑ p, ∑ q, (if W.adj p q then (ψ q - ψ p) * (φ q - φ p) else 0)
        = ∑ p, ∑ q, ((if W.adj p q then (ψ q * φ q - ψ q * φ p) else 0)
            - (if W.adj p q then (ψ p * φ q - ψ p * φ p) else 0)) := by
      apply Finset.sum_congr rfl
      intro p _
      apply Finset.sum_congr rfl
      intro q _
      by_cases h : W.adj p q
      · simp only [h, ite_true]
        ring
      · simp [h]
    have hs1 : ∀ p q : P, (if W.adj p q then (ψ q * φ q - ψ q * φ p) else 0)
        = (if W.adj p q then ψ q * φ q else 0)
          - (if W.adj p q then ψ q * φ p else 0) := by
      intro p q
      by_cases h : W.adj p q <;> simp [h]
    have hs2 : ∀ p q : P, (if W.adj p q then (ψ p * φ q - ψ p * φ p) else 0)
        = (if W.adj p q then ψ p * φ q else 0)
          - (if W.adj p q then ψ p * φ p else 0) := by
      intro p q
      by_cases h : W.adj p q <;> simp [h]
    calc ∑ p, ∑ q, (if W.adj p q then (ψ q - ψ p) * (φ q - φ p) else 0)
        = ∑ p, ∑ q, ((if W.adj p q then (ψ q * φ q - ψ q * φ p) else 0)
            - (if W.adj p q then (ψ p * φ q - ψ p * φ p) else 0)) := h2
      _ = ∑ p, ∑ q, (((if W.adj p q then ψ q * φ q else 0)
              - (if W.adj p q then ψ q * φ p else 0))
            - ((if W.adj p q then ψ p * φ q else 0)
              - (if W.adj p q then ψ p * φ p else 0))) := by
            simp only [hs1, hs2]
      _ = ((∑ p, ∑ q, (if W.adj p q then ψ q * φ q else 0))
            - (∑ p, ∑ q, (if W.adj p q then ψ q * φ p else 0)))
          - ((∑ p, ∑ q, (if W.adj p q then ψ p * φ q else 0))
            - (∑ p, ∑ q, (if W.adj p q then ψ p * φ p else 0))) := by
            simp only [Finset.sum_sub_distrib]
      _ = 2 * (B - A) := by
            rw [← hA, ← hB]
            ring
  rw [hL, hS]
  ring
theorem laplacian_self_adjoint (W : Weave P) [DecidableRel W.adj] (ψ φ : P → ℝ) :
    ∑ p, ψ p * laplacian W φ p = ∑ p, φ p * laplacian W ψ p := by
  rw [laplacian_dirichlet W ψ φ, laplacian_dirichlet W φ ψ]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  by_cases h : W.adj p q
  · simp only [h, ite_true]
    ring
  · simp only [h, ite_false]
theorem laplacian_sub (W : Weave P) [DecidableRel W.adj] (ψ φ : P → ℝ) (p : P) :
    laplacian W (fun q => ψ q - φ q) p = laplacian W ψ p - laplacian W φ p := by
  rw [laplacian, laplacian, laplacian, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro q _
  by_cases h : W.adj p q
  · simp only [h, ite_true]
    ring
  · simp [h]

/-! The leapfrog energy of the wavetime wave equation: kinetic (tick
difference) plus mixed potential (neighbour mismatch). -/
noncomputable def weaveEnergy (W : Weave P) [DecidableRel W.adj] (c : ℝ)
    (φ : Field P) (n : ℕ) : ℝ :=
  (1 / 2) * ∑ p, (φ p (n + 1) - φ p n) ^ 2
    + (1 / 4) * c ^ 2 * ∑ p, ∑ q,
        (if W.adj p q then
          (φ q n - φ p n) * (φ q (n + 1) - φ p (n + 1)) else 0)
end WeaveEnergy
end Wavetime
