import WavetimeGR.Part08

/-!
# Weave expansion: high-to-low mass-cost diffusion, local speed floor, and monopole-contained cell dynamics

This module formalizes the mathematical structure of Wavetime expansion without
postulating a separate dark-energy fluid:
1. **High-to-low mass-cost diffusion on any finite weave:** under the explicit
   discrete heat-kernel step `massCostDiffuseStep W α m p = m p + α * laplacian W m p`,
   total mass cost is conserved (`massCostDiffusion_sum_conserved`), the discrete
   maximum principle holds whenever `0 ≤ α` and `α * deg_W(p) ≤ 1`
   (`massCostDiffusion_le_bound`, `massCostDiffusion_ge_bound`), the local tick
   rate and effective wave speed stay strictly positive for all ticks
   (`massCostDiffusion_lightSpeed_floor`), and the `L²` mass-cost variance
   decreases monotonically (`massCostDiffusion_l2_le`).
2. **Local cell expansion prevents `c_eff → 0`:** on a static weave (`a = 1`),
   unbounded charge accumulation drives `lightSpeed c (Q / a³) → 0`
   (`staticWeave_lightSpeed_tendsto_zero`), whereas cell expansion maintaining
   `Q ≤ m_max * a³` enforces `c / (1 + m_max) ≤ lightSpeed` unconditionally
   (`expandingWeave_lightSpeed_floor`).
3. **Monopole-contained weave cells and exact cosmological expansion:**
   constant per-cell monopole / heat-kernel energy density `ρ_cell` forces
   effective pressure `p = -ρ_cell` (`w = -1`, `monopoleCell_eos_neg_one`),
   while imperfect containment `ρ_cell(a) = ρ₀ a^(-δ)` shifts the effective
   equation of state to `w_eff = -1 + δ/3` (`imperfectContainment_eos`).
   Together with diluted matter `ρ_m / a³`, the Raychaudhuri acceleration
   transitions from deceleration to acceleration at `a³ = ρ_m / (2 ρ_cell)`
   (`weaveAccel_pos_iff`, `weaveAccel_zero_iff`), solved identically by the
   closed-form scale factor `a(t) = (Ω_m / Ω_cell)^(1/3) sinh^(2/3)(3/2 H₀ √Ω_cell t)`
   (`weaveScaleFactor_friedmann_eq`). At the background `H(z)` level, exact
   constant containment (`δ = 0`) is algebraically degenerate with flat `ΛCDM`
   (`weaveExpansion_hubble_degeneracy`), giving transition redshift
   `0.63 < z_tr < 0.64` at Planck 2018 `Ω_m = 0.315`
   (`planck2018_transition_redshift_bounds`).
-/

namespace Wavetime
open Filter Topology
open scoped BigOperators

/-! ## 22. High-to-low mass-cost diffusion on a finite weave -/

section MassCostDiffusion
variable {P : Type*} [Fintype P]

/-- Degree (number of adjacent neighbours) of patch `p` in a finite weave `W`. -/
noncomputable def weaveDegree (W : Weave P) [DecidableRel W.adj] (p : P) : ℝ :=
  ∑ q : P, (if W.adj p q then (1 : ℝ) else 0)

theorem weaveDegree_nonneg (W : Weave P) [DecidableRel W.adj] (p : P) :
    0 ≤ weaveDegree W p := by
  unfold weaveDegree
  apply Finset.sum_nonneg
  intro q _
  by_cases h : W.adj p q <;> simp [h]

/-- Symmetry of summed adjacency terms on a finite weave. -/
theorem weave_sum_adj_comm (W : Weave P) [DecidableRel W.adj] (f : P → P → ℝ) :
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

/-- The sum of the unweighted graph Laplacian over all patches vanishes identically. -/
theorem laplacian_sum_zero (W : Weave P) [DecidableRel W.adj] (m : P → ℝ) :
    ∑ p, laplacian W m p = 0 := by
  have h1 : ∑ p, laplacian W m p
      = (∑ p, ∑ q, (if W.adj p q then m q else 0))
        - (∑ p, ∑ q, (if W.adj p q then m p else 0)) := by
    have hsplit : ∀ p : P, laplacian W m p
        = (∑ q, (if W.adj p q then m q else 0))
          - (∑ q, (if W.adj p q then m p else 0)) := by
      intro p
      unfold laplacian
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro q _
      by_cases h : W.adj p q <;> simp [h]
    simp_rw [hsplit]
    rw [Finset.sum_sub_distrib]
  rw [h1, weave_sum_adj_comm W (fun p q => m q)]
  ring

/-- Quadratic Dirichlet form of the unweighted graph Laplacian. -/
theorem laplacian_quad_dirichlet (W : Weave P) [DecidableRel W.adj] (m : P → ℝ) :
    2 * ∑ p, m p * laplacian W m p
      = - ∑ p, ∑ q, (if W.adj p q then (m q - m p) ^ 2 else 0) := by
  have hL : ∑ p, m p * laplacian W m p
      = (∑ p, ∑ q, (if W.adj p q then m p * m q else 0))
        - (∑ p, ∑ q, (if W.adj p q then m p * m p else 0)) := by
    have hstep : ∀ p : P, m p * laplacian W m p
        = (∑ q, (if W.adj p q then m p * m q else 0))
          - (∑ q, (if W.adj p q then m p * m p else 0)) := by
      intro p
      unfold laplacian
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro q _
      by_cases h : W.adj p q
      · simp [h]; ring
      · simp [h]
    simp_rw [hstep]
    rw [Finset.sum_sub_distrib]
  have hSq : ∑ p, ∑ q, (if W.adj p q then (m q - m p) ^ 2 else 0)
      = (∑ p, ∑ q, (if W.adj p q then m q * m q else 0))
        - 2 * (∑ p, ∑ q, (if W.adj p q then m p * m q else 0))
        + (∑ p, ∑ q, (if W.adj p q then m p * m p else 0)) := by
    have hpt : ∀ p q : P,
        (if W.adj p q then (m q - m p) ^ 2 else 0)
          = (if W.adj p q then m q * m q else 0)
            - 2 * (if W.adj p q then m p * m q else 0)
            + (if W.adj p q then m p * m p else 0) := by
      intro p q
      by_cases h : W.adj p q
      · simp [h]; ring
      · simp [h]
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hsym : ∑ p, ∑ q, (if W.adj p q then m q * m q else 0)
      = ∑ p, ∑ q, (if W.adj p q then m p * m p else 0) :=
    weave_sum_adj_comm W (fun _ q => m q * m q)
  rw [hL, hSq, hsym]
  ring

/-- One explicit discrete heat-kernel diffusion step redistributing mass cost
from high-cost patches to lower-cost neighbours. -/
noncomputable def massCostDiffuseStep (W : Weave P) [DecidableRel W.adj]
    (α : ℝ) (m : P → ℝ) (p : P) : ℝ :=
  m p + α * laplacian W m p

/-- Iterated `n`-tick mass-cost diffusion on a finite weave. -/
noncomputable def massCostDiffuseIter (W : Weave P) [DecidableRel W.adj]
    (α : ℝ) (m₀ : P → ℝ) (n : ℕ) : P → ℝ :=
  (massCostDiffuseStep W α)^[n] m₀

/-- Convex-combination rewrite of the diffusion step:
`m'(p) = (1 - α deg(p)) m(p) + α ∑_{q ~ p} m(q)`. -/
theorem massCostDiffuseStep_eq_convex (W : Weave P) [DecidableRel W.adj]
    (α : ℝ) (m : P → ℝ) (p : P) :
    massCostDiffuseStep W α m p
      = (1 - α * weaveDegree W p) * m p
        + α * ∑ q, (if W.adj p q then m q else 0) := by
  have hsub : laplacian W m p
      = (∑ q, (if W.adj p q then m q else 0)) - weaveDegree W p * m p := by
    unfold laplacian weaveDegree
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro q _
    by_cases h : W.adj p q <;> simp [h]
  unfold massCostDiffuseStep
  rw [hsub]
  ring

/-- **Exact conservation of total mass cost** under diffusive redistribution. -/
theorem massCostDiffusion_sum_conserved (W : Weave P) [DecidableRel W.adj]
    (α : ℝ) (m : P → ℝ) :
    ∑ p, massCostDiffuseStep W α m p = ∑ p, m p := by
  unfold massCostDiffuseStep
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, laplacian_sum_zero, mul_zero, add_zero]

/-- **Discrete Maximum Principle (upper bound):** under the CFL step condition
`0 ≤ α` and `α * deg_W(p) ≤ 1`, diffusion never exceeds an initial ceiling `M`. -/
theorem massCostDiffusion_le_bound (W : Weave P) [DecidableRel W.adj]
    {α M : ℝ} (hα : 0 ≤ α) (m : P → ℝ)
    (hcfl : ∀ p, α * weaveDegree W p ≤ 1)
    (hm : ∀ q, m q ≤ M) (p : P) :
    massCostDiffuseStep W α m p ≤ M := by
  rw [massCostDiffuseStep_eq_convex]
  have h1 : 0 ≤ 1 - α * weaveDegree W p := by linarith [hcfl p]
  have hself : (1 - α * weaveDegree W p) * m p ≤ (1 - α * weaveDegree W p) * M :=
    mul_le_mul_of_nonneg_left (hm p) h1
  have hnbr : ∑ q, (if W.adj p q then m q else 0) ≤ weaveDegree W p * M := by
    unfold weaveDegree
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro q _
    by_cases h : W.adj p q
    · simp [h, hm q]
    · simp [h]
  have hnbr' : α * ∑ q, (if W.adj p q then m q else 0) ≤ α * (weaveDegree W p * M) :=
    mul_le_mul_of_nonneg_left hnbr hα
  linarith

/-- **Discrete Minimum Principle (lower bound):** under `0 ≤ α` and
`α * deg_W(p) ≤ 1`, diffusion preserves nonnegativity (or any lower bound `M₀`). -/
theorem massCostDiffusion_ge_bound (W : Weave P) [DecidableRel W.adj]
    {α M₀ : ℝ} (hα : 0 ≤ α) (m : P → ℝ)
    (hcfl : ∀ p, α * weaveDegree W p ≤ 1)
    (hm : ∀ q, M₀ ≤ m q) (p : P) :
    M₀ ≤ massCostDiffuseStep W α m p := by
  rw [massCostDiffuseStep_eq_convex]
  have h1 : 0 ≤ 1 - α * weaveDegree W p := by linarith [hcfl p]
  have hself : (1 - α * weaveDegree W p) * M₀ ≤ (1 - α * weaveDegree W p) * m p :=
    mul_le_mul_of_nonneg_left (hm p) h1
  have hnbr : weaveDegree W p * M₀ ≤ ∑ q, (if W.adj p q then m q else 0) := by
    unfold weaveDegree
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro q _
    by_cases h : W.adj p q
    · simp [h, hm q]
    · simp [h]
  have hnbr' : α * (weaveDegree W p * M₀) ≤ α * ∑ q, (if W.adj p q then m q else 0) :=
    mul_le_mul_of_nonneg_left hnbr hα
  linarith

/-- **Iterated tick and local wave-speed floor:** if initial mass cost lies in
`[0, M]`, high-to-low weave diffusion preserves `0 ≤ m(p, n) ≤ M`, keeping
`τ(m) ≥ 1/(1+M) > 0` and `c_eff ≥ c/(1+M) > 0` for every patch and every tick. -/
theorem massCostDiffusion_lightSpeed_floor (W : Weave P) [DecidableRel W.adj]
    {α c M : ℝ} (hα : 0 ≤ α) (hc : 0 < c) (_hM : 0 ≤ M) (m₀ : P → ℝ)
    (hcfl : ∀ p, α * weaveDegree W p ≤ 1)
    (hlo : ∀ q, 0 ≤ m₀ q) (hhi : ∀ q, m₀ q ≤ M) (n : ℕ) (p : P) :
    c / (1 + M) ≤ lightSpeed c (massCostDiffuseIter W α m₀ n p) := by
  have hbounds : ∀ k : ℕ,
      (∀ q, 0 ≤ massCostDiffuseIter W α m₀ k q) ∧
      (∀ q, massCostDiffuseIter W α m₀ k q ≤ M) := by
    intro k
    induction k with
    | zero =>
        exact ⟨hlo, hhi⟩
    | succ k ih =>
        constructor
        · intro q
          simpa [massCostDiffuseIter, Function.iterate_succ_apply'] using
            massCostDiffusion_ge_bound W hα _ hcfl ih.1 q
        · intro q
          simpa [massCostDiffuseIter, Function.iterate_succ_apply'] using
            massCostDiffusion_le_bound W hα _ hcfl ih.2 q
  have hq0 := (hbounds n).1 p
  have hqM := (hbounds n).2 p
  rw [lightSpeed_eq_div (by linarith)]
  exact div_le_div_of_nonneg_left hc.le (by linarith) (by linarith)

/-- **High-to-low `L²` dissipation:** under the exact same CFL condition
`0 ≤ α` and `α * deg_W(p) ≤ 1`, one diffusion step never increases the `L²`
mass-cost energy `∑_p m(p)²`, smoothing spatial peaks monotonically. -/
theorem massCostDiffusion_l2_le (W : Weave P) [DecidableRel W.adj]
    {α : ℝ} (hα : 0 ≤ α) (m : P → ℝ)
    (hcfl : ∀ p, α * weaveDegree W p ≤ 1) :
    ∑ p, (massCostDiffuseStep W α m p) ^ 2 ≤ ∑ p, (m p) ^ 2 := by
  have hexpand : ∑ p, (massCostDiffuseStep W α m p) ^ 2 - ∑ p, (m p) ^ 2
      = α * (2 * ∑ p, m p * laplacian W m p) + α ^ 2 * ∑ p, (laplacian W m p) ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    have hpt : ∀ p : P, (massCostDiffuseStep W α m p) ^ 2 - (m p) ^ 2
        = 2 * α * (m p * laplacian W m p) + α ^ 2 * (laplacian W m p) ^ 2 := by
      intro p
      unfold massCostDiffuseStep
      ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  have hcs : ∀ p : P, (laplacian W m p) ^ 2
      ≤ weaveDegree W p * ∑ q, (if W.adj p q then (m q - m p) ^ 2 else 0) := by
    intro p
    have hrewrite : laplacian W m p
        = ∑ q : P, (if W.adj p q then (1 : ℝ) else 0)
            * (if W.adj p q then m q - m p else 0) := by
      unfold laplacian
      apply Finset.sum_congr rfl
      intro q _
      by_cases h : W.adj p q <;> simp [h]
    rw [hrewrite]
    have hbound := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset P)
      (fun q => if W.adj p q then (1 : ℝ) else 0)
      (fun q => if W.adj p q then m q - m p else 0)
    have h1 : ∑ q : P, (if W.adj p q then (1 : ℝ) else 0) ^ 2 = weaveDegree W p := by
      unfold weaveDegree
      apply Finset.sum_congr rfl
      intro q _
      by_cases h : W.adj p q <;> simp [h]
    have h2 : ∑ q : P, (if W.adj p q then m q - m p else 0) ^ 2
        = ∑ q : P, (if W.adj p q then (m q - m p) ^ 2 else 0) := by
      apply Finset.sum_congr rfl
      intro q _
      by_cases h : W.adj p q <;> simp [h]
    rw [h1, h2] at hbound
    exact hbound
  have hlap_bound : α ^ 2 * ∑ p, (laplacian W m p) ^ 2
      ≤ α * ∑ p, ∑ q, (if W.adj p q then (m q - m p) ^ 2 else 0) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p _
    have hsum_nn : 0 ≤ ∑ q, (if W.adj p q then (m q - m p) ^ 2 else 0) :=
      Finset.sum_nonneg (fun q _ => by by_cases h : W.adj p q <;> positivity)
    have h1 : α ^ 2 * (laplacian W m p) ^ 2
        ≤ α ^ 2 * (weaveDegree W p * ∑ q, (if W.adj p q then (m q - m p) ^ 2 else 0)) :=
      mul_le_mul_of_nonneg_left (hcs p) (sq_nonneg α)
    have h2 : α ^ 2 * weaveDegree W p ≤ α := by
      have hmul := mul_le_mul_of_nonneg_left (hcfl p) hα
      nlinarith
    have h3 : α ^ 2 * (weaveDegree W p * ∑ q, (if W.adj p q then (m q - m p) ^ 2 else 0))
        = (α ^ 2 * weaveDegree W p) * ∑ q, (if W.adj p q then (m q - m p) ^ 2 else 0) := by
      ring
    rw [h3] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_right h2 hsum_nn)
  rw [laplacian_quad_dirichlet] at hexpand
  linarith

end MassCostDiffusion

/-! ## 23. Local cell expansion prevents `c_eff → 0` -/

/-- Effective local mass-cost density of accumulated charge cost `Q` distributed
across a local weave cell of linear scale factor `a` (volume `a³`). -/
noncomputable def localMassCostDensity (Q a : ℝ) : ℝ := Q / a ^ 3

/-- **Static-weave freeze-out:** on a non-expanding weave (`a = 1`), unbounded
charge-cost accumulation `Q → ∞` forces the local wave speed `c_eff → 0`. -/
theorem staticWeave_lightSpeed_tendsto_zero (c : ℝ) :
    Tendsto (fun Q : ℝ => lightSpeed c (localMassCostDensity Q 1)) atTop (𝓝 0) := by
  have h := (tendsto_tick_atTop).const_mul c
  rw [mul_zero] at h
  refine h.congr' (Eventually.of_forall fun Q => ?_)
  simp [lightSpeed, localMassCostDensity]

/-- **Expanding-weave speed floor:** if local cell expansion keeps `0 ≤ Q ≤ m_max a³`
(`a > 0`), the local effective light speed stays strictly bounded above `0` by
`c / (1 + m_max)`. -/
theorem expandingWeave_lightSpeed_floor {c Q a m_max : ℝ}
    (hc : 0 < c) (ha : 0 < a) (hQ0 : 0 ≤ Q) (_hm : 0 ≤ m_max)
    (hcap : Q ≤ m_max * a ^ 3) :
    c / (1 + m_max) ≤ lightSpeed c (localMassCostDensity Q a) := by
  have ha3 : 0 < a ^ 3 := pow_pos ha 3
  have hdens0 : 0 ≤ localMassCostDensity Q a := div_nonneg hQ0 ha3.le
  have hdens_le : localMassCostDensity Q a ≤ m_max := by
    unfold localMassCostDensity
    rwa [div_le_iff₀ ha3]
  rw [lightSpeed_eq_div (by linarith)]
  exact div_le_div_of_nonneg_left hc.le (by linarith) (by linarith)

/-! ## 24. Monopole-contained weave cells, equation of state, and exact expansion -/

/-- **Monopole-contained cell equation of state (`w = -1`):** if each weave cell
carries constant monopole / heat-kernel containment energy density `ρ_cell`
(`E(V) = ρ_cell * V`), the adiabatic energy balance `dE/dV + p = 0` holds if
and only if the effective pressure is `p = -ρ_cell`. -/
theorem monopoleCell_eos_neg_one (ρ_cell p V : ℝ) :
    HasDerivAt (fun v : ℝ => ρ_cell * v) (-p) V ↔ p = -ρ_cell := by
  have hd : HasDerivAt (fun v : ℝ => ρ_cell * v) ρ_cell V := by
    simpa using (hasDerivAt_id V).const_mul ρ_cell
  constructor
  · intro h
    have heq := hd.unique h
    linarith
  · rintro rfl
    simpa using hd

/-- **Imperfect monopole containment discriminator (`w_eff = -1 + δ/3`):**
if the per-cell monopole containment density scales with the weave scale factor
as `ρ_cell(a) = ρ₀ a^(-δ)` (so comoving cell energy is `E(a) = ρ₀ a^(3 - δ)`
in volume `V(a) = a³`), then adiabatic conservation `dE/da + p dV/da = 0` holds
if and only if `p = (-1 + δ/3) ρ₀ a^(-δ)`. -/
theorem imperfectContainment_eos {ρ₀ δ p a : ℝ} (ha : 0 < a) :
    HasDerivAt (fun s : ℝ => ρ₀ * s ^ (3 - δ)) (-p * (3 * a ^ 2)) a
      ↔ p = (-1 + δ / 3) * (ρ₀ * a ^ (-δ)) := by
  have hd : HasDerivAt (fun s : ℝ => ρ₀ * s ^ (3 - δ))
      (ρ₀ * ((3 - δ) * a ^ ((3 - δ) - 1))) a :=
    (Real.hasDerivAt_rpow_const (Or.inl ha.ne')).const_mul ρ₀
  have hpow : a ^ ((3 - δ) - 1) = a ^ (-δ) * a ^ 2 := by
    have h2 : a ^ (2 : ℝ) = a ^ (2 : ℕ) := Real.rpow_natCast a 2
    rw [← h2, ← Real.rpow_add ha]
    congr 1
    ring
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha.ne'
  constructor
  · intro h
    have heq := hd.unique h
    rw [hpow] at heq
    have hmul : 3 * a ^ 2 * p = 3 * a ^ 2 * ((-1 + δ / 3) * (ρ₀ * a ^ (-δ))) := by
      linarith
    exact mul_left_cancel₀ (mul_ne_zero three_ne_zero ha2) hmul
  · rintro rfl
    convert hd using 1
    rw [hpow]
    ring

/-- Raychaudhuri acceleration `ä/a = -(4πG/3)(ρ + 3p)` for matter density
`ρ_m / a³` plus monopole-contained weave cell density `ρ_cell` (`p = -ρ_cell`). -/
noncomputable def weaveAccel (G ρ_m ρ_cell a : ℝ) : ℝ :=
  -(4 * Real.pi * G / 3) * ((ρ_m / a ^ 3 + ρ_cell) + 3 * (-ρ_cell))

/-- Simplified acceleration law: `ä/a = (4πG/3)(2 ρ_cell - ρ_m / a³)`. -/
theorem weaveAccel_eq (G ρ_m ρ_cell a : ℝ) :
    weaveAccel G ρ_m ρ_cell a = (4 * Real.pi * G / 3) * (2 * ρ_cell - ρ_m / a ^ 3) := by
  unfold weaveAccel
  ring

/-- **Deceleration-to-acceleration transition:** expansion accelerates (`ä/a > 0`)
if and only if `2 ρ_cell a³ > ρ_m`. -/
theorem weaveAccel_pos_iff {G ρ_m ρ_cell a : ℝ} (hG : 0 < G) (ha : 0 < a) :
    0 < weaveAccel G ρ_m ρ_cell a ↔ ρ_m < 2 * ρ_cell * a ^ 3 := by
  rw [weaveAccel_eq]
  have hpref : 0 < 4 * Real.pi * G / 3 := by positivity
  have ha3 : 0 < a ^ 3 := pow_pos ha 3
  rw [mul_pos_iff_of_pos_left hpref, sub_pos, div_lt_iff₀ ha3]

/-- Exact inflection point `ä/a = 0 ↔ a³ = ρ_m / (2 ρ_cell)`. -/
theorem weaveAccel_zero_iff {G ρ_m ρ_cell a : ℝ}
    (hG : 0 < G) (hρc : 0 < ρ_cell) (ha : 0 < a) :
    weaveAccel G ρ_m ρ_cell a = 0 ↔ a ^ 3 = ρ_m / (2 * ρ_cell) := by
  rw [weaveAccel_eq]
  have hpref : 4 * Real.pi * G / 3 ≠ 0 := by positivity
  have ha3 : a ^ 3 ≠ 0 := pow_ne_zero 3 ha.ne'
  have h2ρ : 2 * ρ_cell ≠ 0 := by positivity
  rw [mul_eq_zero, or_iff_right hpref, sub_eq_zero, eq_comm, div_eq_iff ha3,
    eq_div_iff h2ρ]
  constructor <;> intro h <;> linarith

/-- Exact closed-form scale factor for flat matter + monopole-cell expansion:
`a(t) = (Ω_m / Ω_cell)^(1/3) · sinh(3/2 · H₀ · √Ω_cell · t)^(2/3)`. -/
noncomputable def weaveScaleFactor (H0 Ωm Ωcell t : ℝ) : ℝ :=
  (Ωm / Ωcell) ^ (1 / 3 : ℝ) * (Real.sinh (3 / 2 * H0 * Real.sqrt Ωcell * t)) ^ (2 / 3 : ℝ)

theorem weaveScaleFactor_pos {H0 Ωm Ωcell t : ℝ}
    (hH : 0 < H0) (hm : 0 < Ωm) (hc : 0 < Ωcell) (ht : 0 < t) :
    0 < weaveScaleFactor H0 Ωm Ωcell t := by
  unfold weaveScaleFactor
  have harg : 0 < 3 / 2 * H0 * Real.sqrt Ωcell * t := by positivity
  have hsinh : 0 < Real.sinh (3 / 2 * H0 * Real.sqrt Ωcell * t) := Real.sinh_pos_iff.mpr harg
  exact mul_pos (Real.rpow_pos_of_pos (div_pos hm hc) _) (Real.rpow_pos_of_pos hsinh _)

/-- Exact derivative of the closed-form weave expansion scale factor `a(t)`. -/
theorem weaveScaleFactor_hasDerivAt {H0 Ωm Ωcell t : ℝ}
    (hH : 0 < H0) (hm : 0 < Ωm) (hc : 0 < Ωcell) (ht : 0 < t) :
    HasDerivAt (weaveScaleFactor H0 Ωm Ωcell)
      (H0 * Real.sqrt Ωcell
        * (Real.cosh (3 / 2 * H0 * Real.sqrt Ωcell * t)
            / Real.sinh (3 / 2 * H0 * Real.sqrt Ωcell * t))
        * weaveScaleFactor H0 Ωm Ωcell t) t := by
  set α : ℝ := 3 / 2 * H0 * Real.sqrt Ωcell with hαdef
  set A : ℝ := (Ωm / Ωcell) ^ (1 / 3 : ℝ) with hAdef
  have harg : 0 < α * t := by positivity
  have hsinh : 0 < Real.sinh (α * t) := Real.sinh_pos_iff.mpr harg
  have hlin : HasDerivAt (fun s : ℝ => α * s) α t := by
    simpa using (hasDerivAt_id t).const_mul α
  have hsh : HasDerivAt (fun s : ℝ => Real.sinh (α * s)) (Real.cosh (α * t) * α) t :=
    (Real.hasDerivAt_sinh (α * t)).comp t hlin
  have hpow : HasDerivAt (fun s : ℝ => (Real.sinh (α * s)) ^ (2 / 3 : ℝ))
      (Real.cosh (α * t) * α * (2 / 3 : ℝ) * (Real.sinh (α * t)) ^ ((2 / 3 : ℝ) - 1)) t :=
    hsh.rpow_const (Or.inl hsinh.ne')
  have hfull := hpow.const_mul A
  have hrew : A * (Real.cosh (α * t) * α * (2 / 3 : ℝ) * (Real.sinh (α * t)) ^ ((2 / 3 : ℝ) - 1))
      = H0 * Real.sqrt Ωcell * (Real.cosh (α * t) / Real.sinh (α * t))
          * (A * (Real.sinh (α * t)) ^ (2 / 3 : ℝ)) := by
    have hrpow : (Real.sinh (α * t)) ^ ((2 / 3 : ℝ) - 1)
        = (Real.sinh (α * t)) ^ (2 / 3 : ℝ) / Real.sinh (α * t) := by
      rw [Real.rpow_sub hsinh, Real.rpow_one]
    rw [hrpow, hαdef]
    have hsne : Real.sinh (3 / 2 * H0 * Real.sqrt Ωcell * t) ≠ 0 := hsinh.ne'
    field_simp
  rw [hrew] at hfull
  exact hfull

/-- **Exact closed-form Friedmann expansion theorem:** the weave scale factor
`a(t) = (Ω_m / Ω_cell)^(1/3) · sinh^(2/3)(3/2 H₀ √Ω_cell t)` satisfies
`(ȧ/a)² = H₀² (Ω_m / a³ + Ω_cell)` identically for all `t > 0`. -/
theorem weaveScaleFactor_friedmann_eq {H0 Ωm Ωcell t : ℝ}
    (hH : 0 < H0) (hm : 0 < Ωm) (hc : 0 < Ωcell) (ht : 0 < t) :
    (H0 * Real.sqrt Ωcell
      * (Real.cosh (3 / 2 * H0 * Real.sqrt Ωcell * t)
          / Real.sinh (3 / 2 * H0 * Real.sqrt Ωcell * t))) ^ 2
      = H0 ^ 2 * (Ωm / (weaveScaleFactor H0 Ωm Ωcell t) ^ 3 + Ωcell) := by
  set x : ℝ := 3 / 2 * H0 * Real.sqrt Ωcell * t
  have hx : 0 < x := by positivity
  have hsinh : 0 < Real.sinh x := Real.sinh_pos_iff.mpr hx
  have ha3 : (weaveScaleFactor H0 Ωm Ωcell t) ^ 3
      = (Ωm / Ωcell) * (Real.sinh x) ^ 2 := by
    unfold weaveScaleFactor
    rw [mul_pow]
    have h1 : ((Ωm / Ωcell) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = Ωm / Ωcell := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hm hc).le]
      norm_num
    have h2 : ((Real.sinh x) ^ (2 / 3 : ℝ)) ^ (3 : ℕ) = (Real.sinh x) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hsinh.le]
      norm_num
    rw [h1, h2]
  rw [ha3]
  have hcosh2 : (Real.cosh x) ^ 2 = (Real.sinh x) ^ 2 + 1 := by
    have h := Real.cosh_sq_sub_sinh_sq x
    linarith
  have hsq : (Real.sqrt Ωcell) ^ 2 = Ωcell := Real.sq_sqrt hc.le
  have hsne : Real.sinh x ≠ 0 := hsinh.ne'
  have hmne : Ωm ≠ 0 := hm.ne'
  have hcne : Ωcell ≠ 0 := hc.ne'
  calc (H0 * Real.sqrt Ωcell * (Real.cosh x / Real.sinh x)) ^ 2
      = H0 ^ 2 * (Real.sqrt Ωcell) ^ 2 * ((Real.cosh x) ^ 2 / (Real.sinh x) ^ 2) := by
        ring
    _ = H0 ^ 2 * Ωcell * (((Real.sinh x) ^ 2 + 1) / (Real.sinh x) ^ 2) := by
        rw [hsq, hcosh2]
    _ = H0 ^ 2 * (Ωm / (Ωm / Ωcell * (Real.sinh x) ^ 2) + Ωcell) := by
        field_simp
        ring

/-- Background Hubble parameter `H(z) = H₀ √(Ω_m (1+z)³ + Ω_cell)` for constant
per-cell monopole containment. -/
noncomputable def weaveHubble (H0 Ωm Ωcell z : ℝ) : ℝ :=
  H0 * Real.sqrt (Ωm * (1 + z) ^ 3 + Ωcell)

/-- **Epistemic degeneracy theorem:** at exact constant monopole containment
(`δ = 0`), the background expansion rate `H(z)` and comoving distance
`comovingDistance` are identically equal to flat `ΛCDM` with `Ω_Λ = Ω_cell`;
background `H(z)` alone separates the two only when containment varies (`δ ≠ 0`). -/
theorem weaveExpansion_hubble_degeneracy (H0 Ωm ΩΛ c z : ℝ) :
    comovingDistance (weaveHubble H0 Ωm ΩΛ) c z
      = comovingDistance (fun z' => H0 * Real.sqrt (Ωm * (1 + z') ^ 3 + ΩΛ)) c z :=
  rfl

/-- **Planck 2018 transition redshift bound:** at Planck 2018 baseline
`Ω_m = 0.315`, `Ω_cell = 1 - Ω_m = 0.685`, the deceleration-to-acceleration
transition redshift `z_tr = (2 Ω_cell / Ω_m)^(1/3) - 1` lies strictly in
`(0.63, 0.64)`. -/
theorem planck2018_transition_redshift_bounds :
    (0.63 : ℝ) < (2 * (0.685 : ℝ) / 0.315) ^ (1 / 3 : ℝ) - 1 ∧
    (2 * (0.685 : ℝ) / 0.315) ^ (1 / 3 : ℝ) - 1 < 0.64 := by
  set r : ℝ := 2 * (0.685 : ℝ) / 0.315
  have hr : 0 < r := by positivity
  have hlo3 : (1.63 : ℝ) ^ (3 : ℕ) < r := by norm_num [r]
  have hhi3 : r < (1.64 : ℝ) ^ (3 : ℕ) := by norm_num [r]
  have hcube : (r ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = r := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]
    norm_num
  have hpos : 0 < r ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hr _
  constructor
  · have hlt : (1.63 : ℝ) < r ^ (1 / 3 : ℝ) := by
      by_contra hle
      push Not at hle
      have h3 : (r ^ (1 / 3 : ℝ)) ^ (3 : ℕ) ≤ (1.63 : ℝ) ^ (3 : ℕ) :=
        pow_le_pow_left₀ hpos.le hle 3
      rw [hcube] at h3
      linarith
    linarith
  · have hlt : r ^ (1 / 3 : ℝ) < 1.64 := by
      by_contra hle
      push Not at hle
      have h3 : (1.64 : ℝ) ^ (3 : ℕ) ≤ (r ^ (1 / 3 : ℝ)) ^ (3 : ℕ) :=
        pow_le_pow_left₀ (by norm_num) hle 3
      rw [hcube] at h3
      linarith
    linarith

/-! ## 25. Axiom audit for Part 09 -/

#print axioms weaveDegree_nonneg
#print axioms weave_sum_adj_comm
#print axioms laplacian_sum_zero
#print axioms laplacian_quad_dirichlet
#print axioms massCostDiffuseStep_eq_convex
#print axioms massCostDiffusion_sum_conserved
#print axioms massCostDiffusion_le_bound
#print axioms massCostDiffusion_ge_bound
#print axioms massCostDiffusion_lightSpeed_floor
#print axioms massCostDiffusion_l2_le
#print axioms staticWeave_lightSpeed_tendsto_zero
#print axioms expandingWeave_lightSpeed_floor
#print axioms monopoleCell_eos_neg_one
#print axioms imperfectContainment_eos
#print axioms weaveAccel_eq
#print axioms weaveAccel_pos_iff
#print axioms weaveAccel_zero_iff
#print axioms weaveScaleFactor_pos
#print axioms weaveScaleFactor_hasDerivAt
#print axioms weaveScaleFactor_friedmann_eq
#print axioms weaveExpansion_hubble_degeneracy
#print axioms planck2018_transition_redshift_bounds

end Wavetime
