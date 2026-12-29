import WavetimeBH.Part10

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
/-- A continuous integer-valued function on `ℝ` is constant. -/
theorem intValued_continuous_const {f : ℝ → ℝ} (hf : Continuous f)
    (hint : ∀ s, ∃ k : ℤ, f s = k) (s t : ℝ) : f s = f t := by
  obtain ⟨k, hk⟩ := hint s
  obtain ⟨l, hl⟩ := hint t
  by_contra hne
  have hkl : k ≠ l := by
    intro h
    subst h
    exact hne (by rw [hk, hl])
  rcases lt_or_gt_of_ne hkl with hlt | hgt
  · have hmem : (k : ℝ) + 1 / 2 ∈ Set.Icc (f s) (f t) := by
      rw [hk, hl]
      constructor
      · norm_num
      · have h1 : (k : ℝ) + 1 ≤ (l : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
        linarith
    obtain ⟨u, hu⟩ := intermediate_value_univ s t hf hmem
    obtain ⟨m, hm⟩ := hint u
    have hcast : (m : ℝ) = (k : ℝ) + 1 / 2 := by rw [← hm, hu]
    have hfloor : m = k := by
      have h1 : ⌊(m : ℝ)⌋ = ⌊(k : ℝ) + 1 / 2⌋ := by rw [hcast]
      rw [Int.floor_intCast, add_comm (k : ℝ) (1 / 2), Int.floor_add_intCast,
        Int.floor_eq_zero_iff.mpr (by norm_num)] at h1
      omega
    subst hfloor
    linarith
  · have hmem : (l : ℝ) + 1 / 2 ∈ Set.Icc (f t) (f s) := by
      rw [hk, hl]
      constructor
      · norm_num
      · have h1 : (l : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
        linarith
    obtain ⟨u, hu⟩ := intermediate_value_univ t s hf hmem
    obtain ⟨m, hm⟩ := hint u
    have hcast : (m : ℝ) = (l : ℝ) + 1 / 2 := by rw [← hm, hu]
    have hfloor : m = l := by
      have h1 : ⌊(m : ℝ)⌋ = ⌊(l : ℝ) + 1 / 2⌋ := by rw [hcast]
      rw [Int.floor_intCast, add_comm (l : ℝ) (1 / 2), Int.floor_add_intCast,
        Int.floor_eq_zero_iff.mpr (by norm_num)] at h1
      omega
    subst hfloor
    linarith
/-- The winding is a topological invariant: it cannot change along a
continuous family of single-valued configurations. -/
theorem winding_homotopy_invariant {Θ : ℝ → ℝ → ℝ} {N : ℝ → ℝ}
    (hN : ∀ s, HasWinding (Θ s) (N s)) (hsv : ∀ s, PhaseSingleValued (Θ s))
    (hcont : Continuous N) (s t : ℝ) : N s = N t :=
  intValued_continuous_const hcont (fun s => hasWinding_int (hN s) (hsv s)) s t
/-- If the phase depends continuously on the deformation parameter, the
winding is automatically continuous, hence constant. -/
theorem winding_homotopy_invariant' {Θ : ℝ → ℝ → ℝ} {N : ℝ → ℝ}
    (hN : ∀ s, HasWinding (Θ s) (N s)) (hsv : ∀ s, PhaseSingleValued (Θ s))
    (h0 : Continuous fun s => Θ s 0) (h2 : Continuous fun s => Θ s (2 * Real.pi))
    (s t : ℝ) : N s = N t := by
  have hcont : Continuous N := by
    have h : Continuous fun s => (Θ s (2 * Real.pi) - Θ s 0) / (2 * Real.pi) :=
      (h2.sub h0).div_const _
    convert h using 1
    funext s
    have hs := hN s 0
    simp only [zero_add] at hs
    rw [hs]
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  exact winding_homotopy_invariant hN hsv hcont s t
/-- A physical knot of positive mass has positive winding. -/
theorem winding_pos_of_mass_pos {mP M N : ℝ} (hmP : 0 < mP) (hM : 0 < M)
    (h : M = N * mP) : 0 < N := by
  nlinarith
/-- The entropy of a defect of winding `N` is `4πN²`: quadratic in the
charge and equal for a defect and its conjugate. -/
theorem bekensteinHawkingEntropy_winding {G hbar c : ℝ} (hG : 0 < G) (hhbar : 0 < hbar)
    (hc : 0 < c) (N : ℝ) :
    bekensteinHawkingEntropy G hbar c (N * planckMass hbar c G) = 4 * Real.pi * N ^ 2 := by
  rw [bekensteinHawkingEntropy_eq hG hhbar hc]
  unfold planckMass
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  field_simp
theorem entropy_even (N : ℝ) : 4 * Real.pi * (-N) ^ 2 = 4 * Real.pi * N ^ 2 := by ring
theorem entropy_spacing (N : ℝ) :
    4 * Real.pi * (N + 1) ^ 2 - 4 * Real.pi * N ^ 2 = 4 * Real.pi * (2 * N + 1) := by ring
theorem entropy_strictMonoOn_nonneg :
    StrictMonoOn (fun N : ℝ => 4 * Real.pi * N ^ 2) (Set.Ici 0) := by
  intro a ha b hb hab
  have hsq : a ^ 2 < b ^ 2 := pow_lt_pow_left₀ hab ha (by norm_num)
  exact mul_lt_mul_of_pos_left hsq (by positivity)
/-- The thermodynamic topological charge is the sign of the stability
Hessian of the free energy. -/
noncomputable def thermoQ (h : ℝ) : ℤ := if 0 < h then 1 else if h < 0 then -1 else 0
theorem thermoQ_pos {h : ℝ} (hh : 0 < h) : thermoQ h = 1 := by simp [thermoQ, hh]
theorem thermoQ_neg {h : ℝ} (hh : h < 0) : thermoQ h = -1 := by
  simp [thermoQ, not_lt.mpr hh.le, hh]
theorem thermoQ_zero : thermoQ 0 = 0 := by simp [thermoQ]
/-- The charge spectrum of the sign observable is exactly `{-1,0,+1}`. -/
theorem thermoQ_range : Set.range thermoQ = ({-1, 0, 1} : Set ℤ) := by
  ext z
  constructor
  · rintro ⟨h, rfl⟩
    unfold thermoQ
    split_ifs <;> simp
  · intro hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    · exact ⟨-1, by norm_num [thermoQ]⟩
    · exact ⟨0, by norm_num [thermoQ]⟩
    · exact ⟨1, by norm_num [thermoQ]⟩
/-- Switching ensemble flips the sign of the charge: the fixed-`J` and
fixed-`Ω` Hessians are reciprocal with a minus sign. -/
theorem thermoQ_ensemble_flip {a : ℝ} (ha : a ≠ 0) : thermoQ a * thermoQ (-1 / a) = -1 := by
  rcases lt_or_gt_of_ne ha with hneg | hpos
  · rw [thermoQ_neg hneg]
    have hpos' : 0 < -1 / a := by
      apply div_pos_of_neg_of_neg (by norm_num) hneg
    rw [thermoQ_pos hpos']
    norm_num
  · rw [thermoQ_pos hpos]
    have hneg' : -1 / a < 0 := by
      have h : -1 / a = -(1 / a) := by ring
      rw [h]
      exact neg_lt_zero.mpr (by positivity)
    rw [thermoQ_neg hneg']
    norm_num

/-! ## Firewall: horizon redshift and the `δr⁻⁴` stress tensor -/
/-- The blueshift `1+z` of a mode at mass cost `m` seen from vacuum is the
stretch `1+m`. -/
theorem oneAddRedshift_vacuum {m : ℝ} (hm : -1 < m) : oneAddRedshift m 0 = 1 + m := by
  rw [oneAddRedshift_eq hm (by linarith)]
  ring
/-- At the tick horizon the blueshift is `c/u`: finite whenever the inward
flow is non-zero. -/
theorem horizon_blueshift {c u : ℝ} (hc : 0 < c) (hu : 0 < u) :
    oneAddRedshift (c / u - 1) 0 = c / u := by
  have hm : -1 < c / u - 1 := by
    have : 0 < c / u := by positivity
    linarith
  rw [oneAddRedshift_vacuum hm]
  ring
theorem horizon_blueshift_pos {c u : ℝ} (hc : 0 < c) (hu : 0 < u) : 0 < c / u := by
  positivity
/-- A positive lower bound on the inward flow bounds the horizon
blueshift. -/
theorem horizon_blueshift_le {c u u0 : ℝ} (hc : 0 < c) (_hu : 0 < u) (hu0 : 0 < u0)
    (h : u0 ≤ u) : c / u ≤ c / u0 :=
  div_le_div_of_nonneg_left hc.le hu0 h
/-- The blueshift is the inverse tick, so a vanishing tick is exactly what
makes it diverge. -/
theorem blueshift_eq_inv_tick (m : ℝ) (_hm : -1 < m) : 1 + m = 1 / tick m := by
  rw [tick]
  field_simp
/-- At a Wavetime horizon the tick is `u/c > 0` and the stretch is bounded:
there is no horizon firewall divergence. -/
theorem horizon_no_firewall {c u u0 : ℝ} (hc : 0 < c) (hu : 0 < u) (hu0 : 0 < u0)
    (h : u0 ≤ u) :
    tick (c / u - 1) = u / c ∧ stretch (c / u - 1) ≤ c / u0 := by
  have hcu : 0 < c / u := by positivity
  constructor
  · rw [tick]
    have h1 : 1 + (c / u - 1) = c / u := by ring
    rw [h1, one_div, inv_div]
  · rw [stretch_eq]
    have hle : c / u ≤ c / u0 := div_le_div_of_nonneg_left hc.le hu0 h
    linarith
/-- In the null-horizon limit (tick → 0) the blueshift is unbounded. -/
theorem blueshift_unbounded (B : ℝ) : ∃ m : ℝ, 0 ≤ m ∧ B ≤ 1 + m := by
  refine ⟨max 0 (B - 1), le_max_left _ _, ?_⟩
  have : B - 1 ≤ max 0 (B - 1) := le_max_right _ _
  linarith
/-- The tick tends to zero at infinite mass cost: a firewall would live at
infinite cost, not at a finite knot. -/
theorem tick_tendsto_zero : Tendsto tick atTop (𝓝 0) := by
  have hmono : Tendsto (fun m : ℝ => 1 + m) atTop atTop :=
    tendsto_atTop_mono (fun m => by show m ≤ 1 + m; linarith) tendsto_id
  have h : Tendsto (fun m : ℝ => (1 + m)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hmono
  have htk : tick = fun m : ℝ => (1 + m)⁻¹ := by
    funext m
    rw [tick, one_div]
  rw [htk]
  exact h
/-- The stretch is unbounded at infinite mass cost. -/
theorem stretch_tendsto_atTop : Tendsto stretch atTop atTop := by
  have h : Tendsto (fun m : ℝ => 1 + m) atTop atTop :=
    tendsto_atTop_mono (fun m => by show m ≤ 1 + m; linarith) tendsto_id
  have hst : stretch = fun m : ℝ => 1 + m := by
    funext m
    exact stretch_eq m
  rw [hst]
  exact h
/-- The firewall stress-energy density at proper distance `δr` from the
horizon, `ℏc/δr⁴`. -/
noncomputable def firewallDensity (hbar c δr : ℝ) : ℝ := hbar * c / δr ^ 4
theorem firewallDensity_pos {hbar c δr : ℝ} (hh : 0 < hbar) (hc : 0 < c) (hd : 0 < δr) :
    0 < firewallDensity hbar c δr := by
  unfold firewallDensity
  positivity
/-- The density falls off away from the horizon. -/
theorem firewallDensity_antitone {hbar c : ℝ} (hh : 0 ≤ hbar) (hc : 0 ≤ c) :
    AntitoneOn (firewallDensity hbar c) (Set.Ioi 0) := by
  intro a ha b hb hab
  unfold firewallDensity
  apply div_le_div_of_nonneg_left (mul_nonneg hh hc) (pow_pos ha 4)
  exact pow_le_pow_left₀ (le_of_lt ha) hab 4
/-- The density is bounded away from the horizon. -/
theorem firewallDensity_le_of_le {hbar c δr δr0 : ℝ} (hh : 0 ≤ hbar) (hc : 0 ≤ c)
    (h0 : 0 < δr0) (h : δr0 ≤ δr) :
    firewallDensity hbar c δr ≤ firewallDensity hbar c δr0 :=
  firewallDensity_antitone hh hc h0 (lt_of_lt_of_le h0 h) h
end Wavetime
