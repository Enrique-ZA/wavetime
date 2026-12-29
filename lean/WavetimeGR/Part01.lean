import Wavetime
/-!
# GR extension of Wavetime
The gravity / GR-extension part of the model: tick gradient, redshift,
lensing, Shapiro delay, the gravity extension principle (vector tick potential), tensor
shear, the topological gap, singularities and horizons.
The base four-assumption model is in `Wavetime.lean`. The assumptions added
here are labelled in the text and are *not* part of the original four pillars.
-/

namespace Wavetime
open Filter Topology

/-! ## 1. Gravity: tick gradient and the GR checklist -/
/-- A knot: mass cost is the single cost of the knot. -/
structure Knot where
  massCost : ℝ
  nonneg : 0 ≤ massCost
/-- Inertial mass: the cost of dragging the knot through the weave. -/
def Knot.inertialMass (k : Knot) : ℝ := k.massCost
/-- Gravitational mass: the cost of slowing the tick. -/
def Knot.gravitationalMass (k : Knot) : ℝ := k.massCost
/-- **Equivalence principle.** Inertial and gravitational mass are the same
knot cost, not two numbers that happen to coincide. -/
theorem Knot.equivalence (k : Knot) : k.inertialMass = k.gravitationalMass := rfl
/-- Mass-energy equivalence: a knot of energy `E` has mass cost `E / c²`. -/
noncomputable def massCostOfEnergy (E c : ℝ) : ℝ := E / c ^ 2
theorem massCostOfEnergy_add {E₁ E₂ c : ℝ} :
    massCostOfEnergy (E₁ + E₂) c = massCostOfEnergy E₁ c + massCostOfEnergy E₂ c := by
  simp only [massCostOfEnergy]
  ring
theorem massCostOfEnergy_eq {m c : ℝ} (hc : c ≠ 0) :
    massCostOfEnergy (m * c ^ 2) c = m := by
  simp only [massCostOfEnergy]
  field_simp
/-- The rest cost of a knot: what a stationary clock feels. -/
noncomputable def restCost (m : ℝ) : ℝ := m
/-- The cost felt by a probe moving at speed `v`: rest cost plus the
equivalent motion cost, `m (1 + v²/c²)`. -/
noncomputable def movingCost (m v c : ℝ) : ℝ := m * (1 + v ^ 2 / c ^ 2)
/-- A stationary probe feels only the rest cost: 1x. -/
theorem movingCost_zero (m c : ℝ) : movingCost m 0 c = m := by
  simp [movingCost]
/-- Light moves at `c`, so it feels rest cost plus motion cost: 2x. -/
theorem movingCost_light {m c : ℝ} (hc : c ≠ 0) : movingCost m c c = 2 * m := by
  simp only [movingCost]
  field_simp
  ring
/-- Clock rate at mass cost `m`, relative to a clock at mass cost `m'`. -/
noncomputable def clockRatio (m m' : ℝ) : ℝ := tick m / tick m'
theorem clockRatio_eq {m m' : ℝ} (_hm : -1 < m) (_hm' : -1 < m') :
    clockRatio m m' = (1 + m') / (1 + m) := by
  simp only [clockRatio, tick]
  field_simp
/-- A clock deeper in the weave (larger mass cost) runs slower. -/
theorem clockRatio_lt_one {m m' : ℝ} (hm : -1 < m) (hm' : -1 < m') (h : m' < m) :
    clockRatio m m' < 1 := by
  rw [clockRatio_eq hm hm', div_lt_one (by linarith)]
  linarith
/-- `1 + z = f_emit / f_obs = tick_obs / tick_emit`. -/
noncomputable def oneAddRedshift (m m' : ℝ) : ℝ := tick m' / tick m
/-- The redshift `z`. -/
noncomputable def redshift (m m' : ℝ) : ℝ := oneAddRedshift m m' - 1
theorem oneAddRedshift_eq {m m' : ℝ} (_hm : -1 < m) (_hm' : -1 < m') :
    oneAddRedshift m m' = (1 + m) / (1 + m') := by
  simp only [oneAddRedshift, tick]
  field_simp
theorem redshift_eq {m m' : ℝ} (hm : -1 < m) (hm' : -1 < m') :
    redshift m m' = (m - m') / (1 + m') := by
  have h : (1 + m') ≠ 0 := by linarith
  rw [redshift, oneAddRedshift_eq hm hm']
  field_simp
  ring
/-- Light climbing out to vacuum is redshifted by exactly the mass cost:
`z = m`. -/
theorem redshift_vacuum_observer {m : ℝ} (hm : -1 < m) : redshift m 0 = m := by
  rw [redshift_eq hm (by linarith)]
  ring
theorem redshift_pos {m m' : ℝ} (hm : -1 < m) (hm' : -1 < m') (h : m' < m) :
    0 < redshift m m' := by
  rw [redshift_eq hm hm']
  exact div_pos (by linarith) (by linarith)
/-- The scale factor seen by the tick: `a = 1 / tick = 1 + m`. -/
noncomputable def scaleFactor (m : ℝ) : ℝ := 1 / tick m
theorem scaleFactor_eq (m : ℝ) : scaleFactor m = 1 + m := by
  simp only [scaleFactor, tick]
  field_simp
/-- Cosmological redshift is the same ratio: `1 + z = a_emit / a_obs`. -/
theorem oneAddRedshift_eq_scaleFactor {m m' : ℝ} (hm : -1 < m) (hm' : -1 < m') :
    oneAddRedshift m m' = scaleFactor m / scaleFactor m' := by
  rw [oneAddRedshift_eq hm hm', scaleFactor_eq, scaleFactor_eq]
/-- Travel time through a segment of length `L` and mass cost `m`. -/
noncomputable def travelTime (c m L : ℝ) : ℝ := (1 + m) * L / c
/-- Shapiro excess delay over vacuum. -/
noncomputable def shapiroDelay (c m L : ℝ) : ℝ := m * L / c
/-- Travel time is the vacuum time plus the Shapiro delay. -/
theorem travelTime_eq (c m L : ℝ) (hc : c ≠ 0) :
    travelTime c m L = L / c + shapiroDelay c m L := by
  simp only [travelTime, shapiroDelay]
  field_simp
theorem shapiroDelay_pos {c m L : ℝ} (hc : 0 < c) (hm : 0 < m) (hL : 0 < L) :
    0 < shapiroDelay c m L := by
  simp only [shapiroDelay]
  positivity
theorem shapiroDelay_add {c m L₁ L₂ : ℝ} (hc : c ≠ 0) :
    shapiroDelay c m L₁ + shapiroDelay c m L₂ = shapiroDelay c m (L₁ + L₂) := by
  simp only [shapiroDelay]
  field_simp
/-- Snell's law: across a layer, `n sin θ` is conserved (`n = 1 / tick`). -/
theorem snell {t₁ t₂ θ₁ θ₂ : ℝ} (ht₁ : t₁ ≠ 0) (ht₂ : t₂ ≠ 0)
    (h : Real.sin θ₁ * (1 / t₁) = Real.sin θ₂ * (1 / t₂)) :
    Real.sin θ₂ = t₂ / t₁ * Real.sin θ₁ := by
  field_simp at h ⊢
  linarith
/-- Light bends toward the slower tick: if the second layer ticks slower
(`t₂ < t₁`), the sine of the angle with the normal decreases. -/
theorem sin_bends_toward_slower_tick {t₁ t₂ θ₁ θ₂ : ℝ}
    (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (h : t₂ < t₁)
    (hθ : 0 < θ₁) (hθ' : θ₁ < Real.pi / 2)
    (hs : Real.sin θ₁ * (1 / t₁) = Real.sin θ₂ * (1 / t₂)) :
    Real.sin θ₂ < Real.sin θ₁ := by
  have hs' := snell ht₁.ne' ht₂.ne' hs
  have hsin : 0 < Real.sin θ₁ :=
    Real.sin_pos_of_pos_of_lt_pi hθ (by linarith [Real.pi_pos])
  have hr : t₂ / t₁ < 1 := (div_lt_one ht₁).mpr h
  rw [hs']
  nlinarith [mul_lt_mul_of_pos_right hr hsin]
/-- The transverse plane of a propagation direction in 3D. -/
def transverse (k : Fin 3 → ℝ) : Submodule ℝ (Fin 3 → ℝ) where
  carrier := {v | ∑ i, k i * v i = 0}
  zero_mem' := by simp
  add_mem' := by
    intro u v hu hv
    simp only [Set.mem_ofPred_eq] at hu hv ⊢
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hu, hv, add_zero]
  smul_mem' := by
    intro a v hv
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul] at hv ⊢
    calc ∑ i, k i * (a * v i) = ∑ i, a * (k i * v i) := by
          refine Finset.sum_congr rfl fun i _ => by ring
      _ = a * ∑ i, k i * v i := by rw [Finset.mul_sum]
      _ = 0 := by rw [hv, mul_zero]
/-- The linear form `v ↦ ∑ i, k i * v i`. -/
noncomputable def dotLinear (k : Fin 3 → ℝ) : (Fin 3 → ℝ) →ₗ[ℝ] ℝ where
  toFun v := ∑ i, k i * v i
  map_add' := by
    intro u v
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro a v
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    calc ∑ i, k i * (a * v i) = ∑ i, a * (k i * v i) := by
          refine Finset.sum_congr rfl fun i _ => by ring
      _ = a * ∑ i, k i * v i := by rw [Finset.mul_sum]
theorem transverse_eq_ker (k : Fin 3 → ℝ) :
    transverse k = LinearMap.ker (dotLinear k) := rfl
/-- The transverse space has exactly two dimensions: the two polarizations
`+` and `×`. -/
theorem finrank_transverse {k : Fin 3 → ℝ} (hk : k ≠ 0) :
    Module.finrank ℝ (transverse k) = 2 := by
  have h := LinearMap.finrank_range_add_finrank_ker (dotLinear k)
  rw [← transverse_eq_ker] at h
  have hdom : Module.finrank ℝ (Fin 3 → ℝ) = 3 := by simp
  have hrange : Module.finrank ℝ (LinearMap.range (dotLinear k)) = 1 := by
    have htop : LinearMap.range (dotLinear k) = ⊤ := by
      apply LinearMap.range_eq_top.mpr
      intro y
      have ⟨i, hi⟩ : ∃ i, k i ≠ 0 := by
        simpa using Function.ne_iff.mp hk
      refine ⟨fun j => if j = i then y / k i else 0, ?_⟩
      have hsum : ∑ j : Fin 3, k j * (if j = i then y / k i else 0) = k i * (y / k i) := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hj
          simp [hj]
        · intro hi'
          exact absurd (Finset.mem_univ i) hi'
      change ∑ j : Fin 3, k j * (if j = i then y / k i else 0) = y
      rw [hsum]
      field_simp
    rw [htop, finrank_top, Module.finrank_self]
  rw [hdom, hrange] at h
  omega
/-- Orbital energy of a circular two-body orbit: `E = - K / r`. -/
noncomputable def orbitalEnergy (K r : ℝ) : ℝ := - K / r
/-- The derivative of the orbital energy. -/
theorem orbitalEnergy_hasDerivAt {r : ℝ → ℝ} {r' K t : ℝ} (hr : r t ≠ 0)
    (h : HasDerivAt r r' t) :
    HasDerivAt (fun s => orbitalEnergy K (r s)) (K * r' / (r t) ^ 2) t := by
  unfold orbitalEnergy
  have h1 := h.inv hr
  have h2 := h1.const_mul K
  have h3 := h2.neg
  have hfun : (fun s => -K / r s) = fun s => - (K * (r s)⁻¹) := by
    funext s
    simp only [div_eq_mul_inv]
    ring
  have hderiv : -(K * (-r' / (r t) ^ 2)) = K * r' / (r t) ^ 2 := by
    field_simp
  rw [hderiv] at h3
  rw [hfun]
  exact h3
/-- If the tick ripple carries energy away (`E' < 0`), the orbit shrinks. -/
theorem orbit_shrinks {K r r' : ℝ} (hK : 0 < K) (hr : 0 < r)
    (hE : K * r' / r ^ 2 < 0) : r' < 0 := by
  have hr2 : 0 < r ^ 2 := by positivity
  have hmul : K * r' < 0 := by
    by_contra h
    push Not at h
    have h' : 0 ≤ K * r' / r ^ 2 := div_nonneg h hr2.le
    linarith
  nlinarith
/-- Retardation: a source at distance `r` moving transversally at speed `v`
during the light travel time `τ = r / c` is seen at an angle `δ` with
`tan δ = v / c`. -/
theorem aberration {v c r τ δ : ℝ} (hc : 0 < c) (hr : r = c * τ) (hτ : τ ≠ 0)
    (h : Real.tan δ = v * τ / r) : Real.tan δ = v / c := by
  rw [hr] at h
  rw [h]
  field_simp
/-- The canonical aberration angle. -/
theorem aberration_angle (v c : ℝ) :
    Real.tan (Real.arctan (v / c)) = v / c :=
  Real.tan_arctan _
/-- A rotating tick flow: `v(x,y) = (-ω y, ω x)`. -/
noncomputable def rotFlow (ω : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (-ω * p.2, ω * p.1)
/-- The swirl is perpendicular to the radius: it is a rotation, not a pull. -/
theorem rotFlow_perp (ω x y : ℝ) :
    (rotFlow ω (x, y)).1 * x + (rotFlow ω (x, y)).2 * y = 0 := by
  simp [rotFlow]
  ring
/-- Frame-dragging: the curl of the rotating tick flow is twice the angular
velocity. The weave swirls. -/
theorem rotFlow_curl (ω : ℝ) :
    deriv (fun x : ℝ => (rotFlow ω (x, 0)).2) 0
      - deriv (fun y : ℝ => (rotFlow ω (0, y)).1) 0 = 2 * ω := by
  simp [rotFlow]
  ring
end Wavetime
