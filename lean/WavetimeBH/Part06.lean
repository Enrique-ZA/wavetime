import WavetimeBH.Part05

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
/-- The Laplace integral `∫₀^∞ x^{a-1} e^{-r x} dx` for complex `r` in the right
half-plane equals `Γ(a) r^{-a}`. -/
lemma laplace_cpow_complex {a : ℂ} (ha : 0 < a.re) :
    ∀ r : ℂ, 0 < r.re →
      ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (a - 1) * Complex.exp (-(r * (x : ℂ)))
        = Complex.Gamma a * r ^ (-a) := by
  let F : ℂ → ℂ := fun r =>
    ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (a - 1) * Complex.exp (-(r * (x : ℂ)))
  let G : ℂ → ℂ := fun r => Complex.Gamma a * r ^ (-a)
  let U : Set ℂ := {r | 0 < r.re}
  have hUopen : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUpre : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  have hFdiff : DifferentiableOn ℂ F U := by
    intro r₀ hr₀
    have hr₀ : 0 < r₀.re := hr₀
    have hδ : 0 < r₀.re / 2 := by positivity
    have hball : Metric.ball r₀ (r₀.re / 2) ∈ 𝓝 r₀ := Metric.ball_mem_nhds r₀ hδ
    have hF_meas : ∀ᶠ r : ℂ in 𝓝 r₀, AEStronglyMeasurable
        (fun x : ℝ => (x : ℂ) ^ (a - 1) * Complex.exp (-(r * (x : ℂ))))
        (volume.restrict (Ioi (0 : ℝ))) := by
      filter_upwards with r
      apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
      intro x hx
      exact (ContinuousAt.mul
        (Complex.continuousAt_ofReal_cpow_const x (a - 1) (Or.inr (ne_of_gt hx)))
        (continuousAt_const.mul Complex.continuous_ofReal.continuousAt |>.neg |>.cexp)).continuousWithinAt
    have hF_int : Integrable
        (fun x : ℝ => (x : ℂ) ^ (a - 1) * Complex.exp (-(r₀ * (x : ℂ))))
        (volume.restrict (Ioi (0 : ℝ))) := by
      have hbase : IntegrableOn (fun x : ℝ => x ^ (a.re - 1) * Real.exp (-r₀.re * x))
          (Ioi (0 : ℝ)) := by
        simpa using integrableOn_rpow_mul_exp_neg_mul_rpow
          (by linarith : -1 < a.re - 1) one_pos hr₀
      refine (show Integrable _ (volume.restrict (Ioi (0 : ℝ))) from hbase).mono' ?_ ?_
      · apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
        intro x hx
        exact (ContinuousAt.mul
          (Complex.continuousAt_ofReal_cpow_const x (a - 1) (Or.inr (ne_of_gt hx)))
          (continuousAt_const.mul Complex.continuous_ofReal.continuousAt |>.neg |>.cexp)).continuousWithinAt
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.norm_exp]
        simp [Complex.neg_re, Complex.mul_re]
    have hF'_meas : AEStronglyMeasurable
        (fun x : ℝ => -((x : ℂ) ^ a * Complex.exp (-(r₀ * (x : ℂ)))))
        (volume.restrict (Ioi (0 : ℝ))) := by
      apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
      intro x hx
      exact (ContinuousAt.neg (ContinuousAt.mul
        (Complex.continuousAt_ofReal_cpow_const x a (Or.inr (ne_of_gt hx)))
        (continuousAt_const.mul Complex.continuous_ofReal.continuousAt |>.neg |>.cexp))).continuousWithinAt
    have hbound : ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))),
        ∀ r ∈ Metric.ball r₀ (r₀.re / 2),
          ‖-((x : ℂ) ^ a * Complex.exp (-(r * (x : ℂ))))‖
            ≤ x ^ a.re * Real.exp (-(r₀.re / 2) * x) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx r hr
      have hdist : ‖r - r₀‖ < r₀.re / 2 := by
        simpa [dist_eq_norm] using Metric.mem_ball.mp hr
      have hre : r₀.re / 2 ≤ r.re := by
        have habs : |r.re - r₀.re| ≤ ‖r - r₀‖ := by
          simpa [Complex.sub_re] using Complex.abs_re_le_norm (r - r₀)
        have hlt := abs_lt.mp (lt_of_le_of_lt habs hdist)
        linarith [hlt.1]
      rw [norm_neg, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.norm_exp]
      simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero]
      have hxle : 0 ≤ x := (mem_Ioi.mp hx).le
      have hexp : Real.exp (-(r.re * x)) ≤ Real.exp (-(r₀.re / 2) * x) := by
        apply Real.exp_le_exp.mpr
        nlinarith
      exact mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg hxle _)
    have hbound_int : Integrable
        (fun x : ℝ => x ^ a.re * Real.exp (-(r₀.re / 2) * x))
        (volume.restrict (Ioi (0 : ℝ))) := by
      have h : IntegrableOn (fun x : ℝ => x ^ a.re * Real.exp (-(r₀.re / 2) * x))
          (Ioi (0 : ℝ)) := by
        simpa using integrableOn_rpow_mul_exp_neg_mul_rpow
          (by linarith : -1 < a.re) one_pos hδ
      exact h
    have hdiff : ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))),
        ∀ r ∈ Metric.ball r₀ (r₀.re / 2),
          HasDerivAt
            (fun r : ℂ => (x : ℂ) ^ (a - 1) * Complex.exp (-(r * (x : ℂ))))
            (-((x : ℂ) ^ a * Complex.exp (-(r * (x : ℂ))))) r := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx r hr
      have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hx
      have hlin : HasDerivAt (fun r : ℂ => -(r * (x : ℂ))) (-(x : ℂ)) r := by
        have h := ((hasDerivAt_id r).mul_const (x : ℂ)).neg
        convert h using 1
        · ext y
          simp
        · ring
      have hexp : HasDerivAt (fun r : ℂ => Complex.exp (-(r * (x : ℂ))))
          (Complex.exp (-(r * (x : ℂ))) * (-(x : ℂ))) r := hlin.cexp
      have hmul := hexp.const_mul ((x : ℂ) ^ (a - 1))
      have hxa : (x : ℂ) ^ (a - 1) * (x : ℂ) = (x : ℂ) ^ a := by
        nth_rewrite 2 [← Complex.cpow_one (x : ℂ)]
        rw [← Complex.cpow_add _ _ hx0]
        congr 1
        ring
      convert hmul using 1
      rw [← hxa]
      ring
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := fun r x =>
        -((x : ℂ) ^ a * Complex.exp (-(r * (x : ℂ))))) hball hF_meas hF_int
      hF'_meas hbound hbound_int hdiff).2.differentiableAt.differentiableWithinAt
  have hF : AnalyticOnNhd ℂ F U := hFdiff.analyticOnNhd hUopen
  have hGdiff : DifferentiableOn ℂ G U := by
    intro r hr
    have hmem : r ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hr)
    exact ((differentiableAt_id.cpow_const hmem).const_mul (Complex.Gamma a)).differentiableWithinAt
  have hG : AnalyticOnNhd ℂ G U := hGdiff.analyticOnNhd hUopen
  have heq_real : ∀ r : ℝ, 0 < r → F (r : ℂ) = G (r : ℂ) := by
    intro r hr
    have h := Complex.integral_cpow_mul_exp_neg_mul_Ioi ha hr
    have h1 : (1 / (r : ℂ)) ^ a = (r : ℂ) ^ (-a) := by
      rw [show (1 : ℂ) / (r : ℂ) = ((r : ℂ)⁻¹) by ring]
      rw [Complex.inv_cpow_ofReal_nonneg hr.le, Complex.cpow_neg]
    simp only [F, G]
    rw [h, h1, mul_comm]
  have hclosure : (1 : ℂ) ∈ closure ({z : ℂ | F z = G z} \ {1}) := by
    rw [mem_closure_iff_seq_limit]
    refine ⟨fun n : ℕ => ((1 + 1 / (n + 1) : ℝ) : ℂ), ?_, ?_⟩
    · intro n
      rw [Set.mem_sdiff]
      constructor
      · apply heq_real
        positivity
      · intro h
        have hre := congrArg Complex.re h
        simp only [Complex.ofReal_re, Complex.one_re] at hre
        have hpos : (0 : ℝ) < 1 / (n + 1) := by positivity
        linarith
    · have hreal : Tendsto (fun n : ℕ => (1 + 1 / (n + 1) : ℝ)) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.add
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa using hreal.ofReal
  intro r hr
  exact hF.eqOn_of_preconnected_of_mem_closure hG hUpre (by simp [U]) hclosure hr
/-- Abel-regularized Euler Gamma integral at `Re s = 0`:
`lim_{δ→0+} ∫₀^∞ y^{s+δ-1} e^{-y} dy = Γ(s)`. -/
theorem abel_euler_gamma {s : ℂ} (hs : s.re = 0) (hs0 : s ≠ 0) :
    Tendsto (fun δ : ℝ => ∫ y in Ioi (0 : ℝ),
        Complex.exp (-(y : ℂ)) * (y : ℂ) ^ (s + (δ : ℂ) - 1))
      (𝓝[>] (0 : ℝ)) (𝓝 (Complex.Gamma s)) := by
  have hnotpole : ∀ m : ℕ, s ≠ -↑m := by
    intro m h
    have hre := congrArg Complex.re h
    simp only [Complex.neg_re, Complex.natCast_re] at hre
    have hm : (m : ℝ) = 0 := by linarith
    have hm0 : m = 0 := by exact_mod_cast hm
    apply hs0
    rw [h, hm0]
    simp
  have hδ : Tendsto (fun δ : ℝ => s + (δ : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 s) := by
    simpa using tendsto_const_nhds.add
      ((Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds)
  have hΓ : Tendsto (fun δ : ℝ => Complex.Gamma (s + (δ : ℂ))) (𝓝[>] (0 : ℝ))
      (𝓝 (Complex.Gamma s)) :=
    (Complex.continuousAt_Gamma s hnotpole).tendsto.comp hδ
  refine hΓ.congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with δ hδpos
  have hpos : 0 < (s + (δ : ℂ)).re := by simpa [hs]
  simpa only [Complex.GammaIntegral, Complex.ofReal_exp, Complex.ofReal_neg] using (Complex.Gamma_eq_integral hpos)
/-- Abel-regularized oscillatory Gamma integral at `Re s = 0`:
`lim_{δ→0+} ∫₀^∞ x^{s+δ-1} e^{-(δ-i)x} dx = Γ(s) e^{iπs/2}`. -/
theorem abel_oscillatory_gamma {s : ℂ} (hs : s.re = 0) (hs0 : s ≠ 0) :
    Tendsto (fun δ : ℝ => ∫ x in Ioi (0 : ℝ),
        (x : ℂ) ^ (s + (δ : ℂ) - 1) * Complex.exp (-(((δ : ℂ) - Complex.I) * (x : ℂ))))
      (𝓝[>] (0 : ℝ))
      (𝓝 (Complex.Gamma s * Complex.exp (Complex.I * (Real.pi : ℂ) * s / 2))) := by
  have hnotpole : ∀ m : ℕ, s ≠ -↑m := by
    intro m h
    have hre := congrArg Complex.re h
    simp only [Complex.neg_re, Complex.natCast_re] at hre
    have hm : (m : ℝ) = 0 := by linarith
    have hm0 : m = 0 := by exact_mod_cast hm
    apply hs0
    rw [h, hm0]
    simp
  have hδ : Tendsto (fun δ : ℝ => s + (δ : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 s) := by
    simpa using tendsto_const_nhds.add
      ((Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds)
  have hΓ : Tendsto (fun δ : ℝ => Complex.Gamma (s + (δ : ℂ))) (𝓝[>] (0 : ℝ))
      (𝓝 (Complex.Gamma s)) :=
    (Complex.continuousAt_Gamma s hnotpole).tendsto.comp hδ
  have hpow : Tendsto (fun δ : ℝ => ((δ : ℂ) - Complex.I) ^ (-(s + (δ : ℂ))))
      (𝓝[>] (0 : ℝ)) (𝓝 ((-Complex.I) ^ (-s))) := by
    have hb : Tendsto (fun δ : ℝ => (δ : ℂ) - Complex.I) (𝓝[>] (0 : ℝ))
        (𝓝 (-Complex.I)) := by
      simpa using ((Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds).sub
        tendsto_const_nhds
    have he : Tendsto (fun δ : ℝ => -(s + (δ : ℂ))) (𝓝[>] (0 : ℝ)) (𝓝 (-s)) := hδ.neg
    exact hb.cpow he (Complex.mem_slitPlane_iff.mpr (Or.inr (by simp)))
  have hmain : Tendsto (fun δ : ℝ =>
        Complex.Gamma (s + (δ : ℂ)) * ((δ : ℂ) - Complex.I) ^ (-(s + (δ : ℂ))))
      (𝓝[>] (0 : ℝ)) (𝓝 (Complex.Gamma s * Complex.exp (Complex.I * (Real.pi : ℂ) * s / 2))) := by
    simpa only [neg_I_cpow_neg] using hΓ.mul hpow
  refine hmain.congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with δ hδpos
  have ha : 0 < (s + (δ : ℂ)).re := by simpa [hs]
  have hr : 0 < ((δ : ℂ) - Complex.I).re := by simpa using hδpos
  exact (laplace_cpow_complex ha ((δ : ℂ) - Complex.I) hr).symm
end Wavetime
