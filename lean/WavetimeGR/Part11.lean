import WavetimeGR.Part10

/-!
# Inhomogeneous weave-patch averaging, kinematic backreaction, and void–filament clock variance

This module formalizes the mathematical transition from local, patch-dependent
weave expansion to the smooth gigaparsec-scale statistical average (cf. Buchert
2000; Wiltshire 2007):
1. **Finite-patch volume averaging & variance:** for any finite weave domain
   partitioned into patches `p : P` with volumes `V p > 0`, the volume-weighted
   variance `volumeVar V H = ⟨H²⟩_V - ⟨H⟩_V²` equals
   `(∑_p V p (H p - ⟨H⟩_V)²) / (∑_p V p)` (`volumeVar_eq_sum_sq`), is
   nonnegative (`volumeVar_nonneg`), and is strictly positive whenever expansion
   varies across patches (`volumeVar_pos_of_inhomogeneous`).
2. **Exact Buchert kinematic backreaction identity:** the macro volume-averaged
   acceleration `macroAccel V H q = ä_D / a_D` satisfies
   `macroAccel V H q = volumeAvg V q + 2 * volumeVar V H` identically
   (`macroAccel_eq_avg_add_two_var`). Consequently, inhomogeneous expansion
   strictly boosts macro acceleration (`macroAccel_gt_avg_of_inhomogeneous`),
   can produce positive macro acceleration even when every local patch is
   decelerating (`apparent_macro_accel_of_variance`), and generates an effective
   macro cosmological constant `Λ_eff = 6 * volumeVar V H`
   (`effectiveLambda_of_variance`).
3. **Two-region void–filament weave & local Hubble contrast:** for void volume
   fraction `f_v ∈ (0, 1)` and expansion rates `H_f < H_v`, the variance is
   `f_v (1 - f_v) (H_v - H_f)²` (`twoRegion_var_eq_sub_sq`), the macro average
   strictly brackets the local rates `H_f < H_D < H_v` (`twoRegion_hubble_bracket`),
   the backreaction obeys the sharp upper bound `2 Var ≤ (H_v - H_f)² / 2`
   (`twoRegion_backreaction_le`, attained at `f_v = 1/2`), and low-cost void
   clocks tick strictly faster than high-cost filament clocks
   (`void_filament_tick_clock_ratio`).
-/

namespace Wavetime
open scoped BigOperators

/-! ## 31. Volume-weighted weave-patch averaging and variance -/

section PatchAveraging
variable {P : Type*} [Fintype P]

/-- Total volume of a finite weave domain `V_D = ∑_p V_p`. -/
noncomputable def domainVolume (V : P → ℝ) : ℝ := ∑ p, V p

/-- Volume-weighted macro average `⟨f⟩_V = (∑_p V_p f_p) / (∑_p V_p)`. -/
noncomputable def volumeAvg (V f : P → ℝ) : ℝ :=
  (∑ p, V p * f p) / domainVolume V

/-- Volume-weighted spatial variance `Var_V(f) = ⟨f²⟩_V - ⟨f⟩_V²`. -/
noncomputable def volumeVar (V f : P → ℝ) : ℝ :=
  volumeAvg V (fun p => (f p) ^ 2) - (volumeAvg V f) ^ 2

theorem volumeAvg_const {V : P → ℝ} (hV : domainVolume V ≠ 0) (c : ℝ) :
    volumeAvg V (fun _ => c) = c := by
  unfold volumeAvg domainVolume at *
  rw [← Finset.sum_mul, mul_div_cancel_left₀ c hV]

/-- Exact variance rewrite as weighted sum of squared deviations from the mean:
`Var_V(f) = (∑_p V_p (f_p - ⟨f⟩_V)²) / V_D`. -/
theorem volumeVar_eq_sum_sq {V : P → ℝ} (hV : domainVolume V ≠ 0) (f : P → ℝ) :
    volumeVar V f
      = (∑ p, V p * (f p - volumeAvg V f) ^ 2) / domainVolume V := by
  set μ : ℝ := volumeAvg V f with hμdef
  have hsum_dev : ∑ p, V p * (f p - μ) ^ 2
      = (∑ p, V p * (f p) ^ 2) - 2 * μ * (∑ p, V p * f p) + μ ^ 2 * domainVolume V := by
    have hpt : ∀ p : P, V p * (f p - μ) ^ 2
        = V p * (f p) ^ 2 - 2 * μ * (V p * f p) + μ ^ 2 * V p := by
      intro p
      ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, domainVolume]
  have hmean : ∑ p, V p * f p = μ * domainVolume V := by
    rw [hμdef, volumeAvg, div_mul_cancel₀ _ hV]
  rw [hsum_dev, hmean]
  unfold volumeVar
  rw [← hμdef]
  unfold volumeAvg
  dsimp only
  field_simp
  ring

/-- Spatial variance is always nonnegative on nonnegative patch volumes. -/
theorem volumeVar_nonneg {V : P → ℝ} (hVp : ∀ p, 0 ≤ V p) (hV : 0 < domainVolume V)
    (f : P → ℝ) : 0 ≤ volumeVar V f := by
  rw [volumeVar_eq_sum_sq hV.ne']
  apply div_nonneg _ hV.le
  apply Finset.sum_nonneg
  intro p _
  exact mul_nonneg (hVp p) (sq_nonneg _)

/-- **Strict positivity of inhomogeneous variance:** if every patch has positive
volume and two patches expand at different rates (`H p ≠ H q`), then `Var_V(H) > 0`. -/
theorem volumeVar_pos_of_inhomogeneous {V H : P → ℝ}
    (hVp : ∀ p, 0 < V p) {p q : P} (hne : H p ≠ H q) :
    0 < volumeVar V H := by
  have hVpos : 0 < domainVolume V := by
    unfold domainVolume
    exact Finset.sum_pos (fun r _ => hVp r) ⟨p, Finset.mem_univ p⟩
  rw [volumeVar_eq_sum_sq hVpos.ne']
  apply div_pos _ hVpos
  set μ : ℝ := volumeAvg V H
  have hne_mu : H p ≠ μ ∨ H q ≠ μ := by
    by_contra h
    push Not at h
    exact hne (h.1.trans h.2.symm)
  have hnn : ∀ r ∈ (Finset.univ : Finset P), 0 ≤ V r * (H r - μ) ^ 2 := fun r _ =>
    mul_nonneg (hVp r).le (sq_nonneg _)
  rcases hne_mu with hp | hq
  · have hpos_p : 0 < V p * (H p - μ) ^ 2 :=
      mul_pos (hVp p) (sq_pos_of_ne_zero (sub_ne_zero.mpr hp))
    exact Finset.sum_pos' hnn ⟨p, Finset.mem_univ p, hpos_p⟩
  · have hpos_q : 0 < V q * (H q - μ) ^ 2 :=
      mul_pos (hVp q) (sq_pos_of_ne_zero (sub_ne_zero.mpr hq))
    exact Finset.sum_pos' hnn ⟨q, Finset.mem_univ q, hpos_q⟩

/-! ## 32. Exact Buchert kinematic backreaction identity on a weave domain -/

/-- Macro volume-averaged acceleration `ä_D / a_D = (1/3) (V̈_D / V_D) - 2 H_D²`,
where each patch has local scale acceleration `q p = ä_p / a_p`, local Hubble
rate `H p = ȧ_p / a_p`, and local volume acceleration `V̈_p = (3 q_p + 6 H_p²) V_p`. -/
noncomputable def macroAccel (V H q : P → ℝ) : ℝ :=
  (1 / 3 : ℝ) * ((∑ p, (3 * q p + 6 * (H p) ^ 2) * V p) / domainVolume V)
    - 2 * (volumeAvg V H) ^ 2

/-- **Exact Buchert kinematic backreaction identity:**
`ä_D / a_D = ⟨ä_p / a_p⟩_V + 2 Var_V(H)`. -/
theorem macroAccel_eq_avg_add_two_var {V : P → ℝ} (hV : domainVolume V ≠ 0)
    (H q : P → ℝ) :
    macroAccel V H q = volumeAvg V q + 2 * volumeVar V H := by
  have hsum : ∑ p, (3 * q p + 6 * (H p) ^ 2) * V p
      = 3 * (∑ p, V p * q p) + 6 * (∑ p, V p * (H p) ^ 2) := by
    have hpt : ∀ p : P, (3 * q p + 6 * (H p) ^ 2) * V p
        = 3 * (V p * q p) + 6 * (V p * (H p) ^ 2) := by
      intro p
      ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  unfold macroAccel volumeVar volumeAvg
  rw [hsum]
  field_simp
  ring

/-- Inhomogeneous expansion strictly increases macro acceleration above the
volume-averaged local acceleration. -/
theorem macroAccel_gt_avg_of_inhomogeneous {V H q : P → ℝ}
    (hVp : ∀ p, 0 < V p) {p q₀ : P} (hne : H p ≠ H q₀) :
    volumeAvg V q < macroAccel V H q := by
  have hVpos : 0 < domainVolume V := by
    unfold domainVolume
    exact Finset.sum_pos (fun r _ => hVp r) ⟨p, Finset.mem_univ p⟩
  rw [macroAccel_eq_avg_add_two_var hVpos.ne']
  have hvar := volumeVar_pos_of_inhomogeneous hVp hne
  linarith

/-- **Apparent macro acceleration from variance alone:** even if every local
patch is decelerating or coasting (`q p ≤ 0`), whenever `2 Var_V(H) > -⟨q⟩_V`
the macro volume-averaged scale factor accelerates (`ä_D / a_D > 0`). -/
theorem apparent_macro_accel_of_variance {V H q : P → ℝ}
    (hV : domainVolume V ≠ 0)
    (hdom : -volumeAvg V q < 2 * volumeVar V H) :
    0 < macroAccel V H q := by
  rw [macroAccel_eq_avg_add_two_var hV]
  linarith

/-- Effective macro cosmological constant generated by spatial expansion variance:
`Λ_eff = 6 Var_V(H)`, so the backreaction term `2 Var_V(H)` equals `Λ_eff / 3`. -/
noncomputable def effectiveLambdaOfVar (V H : P → ℝ) : ℝ :=
  6 * volumeVar V H

theorem effectiveLambda_of_variance {V : P → ℝ} (hV : domainVolume V ≠ 0)
    (H q : P → ℝ) :
    macroAccel V H q = volumeAvg V q + effectiveLambdaOfVar V H / 3 := by
  rw [macroAccel_eq_avg_add_two_var hV, effectiveLambdaOfVar]
  ring

end PatchAveraging

/-! ## 33. Two-region void–filament weave and local-vs-global Hubble contrast -/

/-- Macro volume-averaged Hubble rate for a two-region weave with void volume
fraction `f_v`, void expansion rate `H_v`, and knotted-filament rate `H_f`. -/
noncomputable def twoRegionHubble (fv Hv Hf : ℝ) : ℝ :=
  fv * Hv + (1 - fv) * Hf

/-- Spatial expansion variance of a two-region void–filament weave. -/
noncomputable def twoRegionVar (fv Hv Hf : ℝ) : ℝ :=
  fv * (1 - fv) * (Hv - Hf) ^ 2

/-- Exact variance identity for a two-region void–filament weave:
`⟨H²⟩ - ⟨H⟩² = f_v (1 - f_v) (H_v - H_f)²`. -/
theorem twoRegion_var_eq_sub_sq (fv Hv Hf : ℝ) :
    (fv * Hv ^ 2 + (1 - fv) * Hf ^ 2) - (twoRegionHubble fv Hv Hf) ^ 2
      = twoRegionVar fv Hv Hf := by
  unfold twoRegionHubble twoRegionVar
  ring

/-- **Local-vs-global Hubble contrast:** whenever low-cost voids expand faster
than knotted filaments (`H_f < H_v`) with `0 < f_v < 1`, the macro statistical
average strictly brackets the two local rates: `H_f < H_D < H_v`. -/
theorem twoRegion_hubble_bracket {fv Hv Hf : ℝ}
    (hf0 : 0 < fv) (hf1 : fv < 1) (hH : Hf < Hv) :
    Hf < twoRegionHubble fv Hv Hf ∧ twoRegionHubble fv Hv Hf < Hv := by
  unfold twoRegionHubble
  constructor <;> nlinarith

/-- Exact local-vs-macro Hubble offsets for void and filament observers. -/
theorem twoRegion_hubble_gaps (fv Hv Hf : ℝ) :
    Hv - twoRegionHubble fv Hv Hf = (1 - fv) * (Hv - Hf) ∧
    twoRegionHubble fv Hv Hf - Hf = fv * (Hv - Hf) := by
  unfold twoRegionHubble
  constructor <;> ring

/-- **Sharp variance-backreaction ceiling:** for any `f_v ∈ [0, 1]`,
`2 Var ≤ (H_v - H_f)² / 2`, attained identically at `f_v = 1/2`. -/
theorem twoRegion_backreaction_le {fv Hv Hf : ℝ}
    (_hf0 : 0 ≤ fv) (_hf1 : fv ≤ 1) :
    2 * twoRegionVar fv Hv Hf ≤ (Hv - Hf) ^ 2 / 2 := by
  unfold twoRegionVar
  have hq : fv * (1 - fv) ≤ 1 / 4 := by
    have hsq : 0 ≤ (fv - 1 / 2) ^ 2 := sq_nonneg _
    linarith
  have hH : 0 ≤ (Hv - Hf) ^ 2 := sq_nonneg _
  nlinarith

theorem twoRegion_backreaction_max_at_half (Hv Hf : ℝ) :
    2 * twoRegionVar (1 / 2) Hv Hf = (Hv - Hf) ^ 2 / 2 := by
  unfold twoRegionVar
  ring

/-- **Void-vs-filament local tick ratio:** a low-mass-cost void (`m_v ≥ 0`)
ticks strictly faster than a denser knotted filament (`m_f > m_v`):
`τ(m_v) / τ(m_f) = (1 + m_f) / (1 + m_v) > 1`. -/
theorem void_filament_tick_clock_ratio {mv mf : ℝ} (hmv : 0 ≤ mv) (hlt : mv < mf) :
    tick mv / tick mf = (1 + mf) / (1 + mv) ∧ 1 < tick mv / tick mf := by
  have h1 : 0 < 1 + mv := by linarith
  have h2 : 0 < 1 + mf := by linarith
  have heq : tick mv / tick mf = (1 + mf) / (1 + mv) := by
    unfold tick
    field_simp
  refine ⟨heq, ?_⟩
  rw [heq, one_lt_div h1]
  linarith

/-- Total effective macro cosmological constant combining volume-averaged
monopole-cell containment `8π G ⟨ρ_cell⟩_V` and inhomogeneous kinematic
backreaction `6 Var_V(H)`. -/
noncomputable def effectiveLambdaTotal {P : Type*} [Fintype P]
    (G : ℝ) (V ρCell H : P → ℝ) : ℝ :=
  8 * Real.pi * G * volumeAvg V ρCell + effectiveLambdaOfVar V H

/-- **Unified macro acceleration law:** when every patch obeys the monopole-cell
acceleration law `q p = weaveAccel G (ρM p) (ρCell p) (a p)` (in units `c = 1`),
the volume-averaged acceleration combines diluted matter with the unified
effective constant `Λ_tot = 8π G ⟨ρ_cell⟩_V + 6 Var_V(H)`. -/
theorem macroAccel_with_monopoleCell {P : Type*} [Fintype P]
    {V : P → ℝ} (hV : domainVolume V ≠ 0)
    (G : ℝ) (ρM ρCell a H q : P → ℝ)
    (hq : ∀ p, q p = weaveAccel G (ρM p) (ρCell p) (a p)) :
    macroAccel V H q
      = -(4 * Real.pi * G / 3) * volumeAvg V (fun p => ρM p / (a p) ^ 3)
        + effectiveLambdaTotal G V ρCell H / 3 := by
  have hqavg : volumeAvg V q
      = (8 * Real.pi * G / 3) * volumeAvg V ρCell
        - (4 * Real.pi * G / 3) * volumeAvg V (fun p => ρM p / (a p) ^ 3) := by
    have hsum : ∑ p, V p * q p
        = (8 * Real.pi * G / 3) * (∑ p, V p * ρCell p)
          - (4 * Real.pi * G / 3) * (∑ p, V p * (ρM p / (a p) ^ 3)) := by
      have hpt : ∀ p : P, V p * q p
          = (8 * Real.pi * G / 3) * (V p * ρCell p)
            - (4 * Real.pi * G / 3) * (V p * (ρM p / (a p) ^ 3)) := by
        intro p
        rw [hq p, weaveAccel_eq]
        ring
      simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
    unfold volumeAvg
    rw [hsum]
    field_simp
  rw [effectiveLambda_of_variance hV, hqavg, effectiveLambdaTotal]
  ring

/-! ## 34. Axiom audit for Part 11 -/

#print axioms volumeAvg_const
#print axioms volumeVar_eq_sum_sq
#print axioms volumeVar_nonneg
#print axioms volumeVar_pos_of_inhomogeneous
#print axioms macroAccel_eq_avg_add_two_var
#print axioms macroAccel_gt_avg_of_inhomogeneous
#print axioms apparent_macro_accel_of_variance
#print axioms effectiveLambda_of_variance
#print axioms macroAccel_with_monopoleCell
#print axioms twoRegion_var_eq_sub_sq
#print axioms twoRegion_hubble_bracket
#print axioms twoRegion_hubble_gaps
#print axioms twoRegion_backreaction_le
#print axioms twoRegion_backreaction_max_at_half
#print axioms void_filament_tick_clock_ratio

end Wavetime
