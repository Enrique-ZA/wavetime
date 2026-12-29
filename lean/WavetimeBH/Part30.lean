import WavetimeBH.Part29

namespace Wavetime
open Filter Topology

/-! ## Mixed partial equality -/
/-- The `ψ = φ/r` reduction of the double-null Laplacian: if `φ = ψ/r`, then
`dnBox f r φ = -(2/(f r)) (ψ_uv - (r_uv/r) ψ)`. -/
theorem dnBox_div_eq {f r ψ : ℝ → ℝ → ℝ} {u v : ℝ} (hf : f u v ≠ 0)
    (hr : r u v ≠ 0)
    (hru : DifferentiableAt ℝ (fun u => r u v) u)
    (hrv : DifferentiableAt ℝ (fun v => r u v) v)
    (hrvu : DifferentiableAt ℝ (fun u => deriv (fun v => r u v) v) u)
    (hruv : DifferentiableAt ℝ (fun v => deriv (fun u => r u v) u) v)
    (hψu : DifferentiableAt ℝ (fun u => ψ u v) u)
    (hψv : DifferentiableAt ℝ (fun v => ψ u v) v)
    (hψvu : DifferentiableAt ℝ (fun u => deriv (fun v => ψ u v) v) u)
    (hψuv : DifferentiableAt ℝ (fun v => deriv (fun u => ψ u v) u) v)
    (hU : ∀ᶠ u' in 𝓝 u, r u' v ≠ 0 ∧ DifferentiableAt ℝ (fun v => r u' v) v
      ∧ DifferentiableAt ℝ (fun v => ψ u' v) v)
    (hV : ∀ᶠ v' in 𝓝 v, r u v' ≠ 0 ∧ DifferentiableAt ℝ (fun u => r u v') u
      ∧ DifferentiableAt ℝ (fun u => ψ u v') u)
    (hmixψ : deriv (fun u => deriv (fun v => ψ u v) v) u
      = deriv (fun v => deriv (fun u => ψ u v) u) v)
    (hmixr : deriv (fun u => deriv (fun v => r u v) v) u
      = deriv (fun v => deriv (fun u => r u v) u) v) :
    dnBox f r (fun u v => ψ u v / r u v) u v
      = -(2 / (f u v * r u v)) *
        (deriv (fun u => deriv (fun v => ψ u v) v) u
          - (deriv (fun u => deriv (fun v => r u v) v) u / r u v) * ψ u v) := by
  have hφv_ev : (fun u' => deriv (fun v => ψ u' v / r u' v) v) =ᶠ[𝓝 u]
      fun u' => deriv (fun v => ψ u' v) v / r u' v
        - ψ u' v * deriv (fun v => r u' v) v / (r u' v) ^ 2 := by
    filter_upwards [hU] with u' ⟨hr', hrv', hψv'⟩
    rw [show (fun v => ψ u' v / r u' v) = (fun v => ψ u' v) / (fun v => r u' v) by
      funext z; rfl]
    rw [deriv_div hψv' hrv' hr']
    field_simp [hr']
  have hφu_ev : (fun v' => deriv (fun u => ψ u v' / r u v') u) =ᶠ[𝓝 v]
      fun v' => deriv (fun u => ψ u v') u / r u v'
        - ψ u v' * deriv (fun u => r u v') u / (r u v') ^ 2 := by
    filter_upwards [hV] with v' ⟨hr', hru', hψu'⟩
    rw [show (fun u => ψ u v' / r u v') = (fun u => ψ u v') / (fun u => r u v') by
      funext z; rfl]
    rw [deriv_div hψu' hru' hr']
    field_simp [hr']
  have hφv_val : deriv (fun v => ψ u v / r u v) v
      = deriv (fun v => ψ u v) v / r u v
        - ψ u v * deriv (fun v => r u v) v / (r u v) ^ 2 := by
    simpa using hφv_ev.self_of_nhds
  have hφu_val : deriv (fun u => ψ u v / r u v) u
      = deriv (fun u => ψ u v) u / r u v
        - ψ u v * deriv (fun u => r u v) u / (r u v) ^ 2 := by
    simpa using hφu_ev.self_of_nhds
  have hφuv_val : deriv (fun u => deriv (fun v => ψ u v / r u v) v) u
      = deriv (fun u => deriv (fun v => ψ u v) v) u / r u v
        - deriv (fun v => ψ u v) v * deriv (fun u => r u v) u / (r u v) ^ 2
        - deriv (fun u => ψ u v) u * deriv (fun v => r u v) v / (r u v) ^ 2
        - ψ u v * deriv (fun u => deriv (fun v => r u v) v) u / (r u v) ^ 2
        + 2 * ψ u v * deriv (fun u => r u v) u * deriv (fun v => r u v) v / (r u v) ^ 3 := by
    rw [hφv_ev.deriv_eq]
    have hA : HasDerivAt (fun u' => deriv (fun v => ψ u' v) v)
        (deriv (fun u => deriv (fun v => ψ u v) v) u) u := hψvu.hasDerivAt
    have hR : HasDerivAt (fun u' => r u' v) (deriv (fun u => r u v) u) u := hru.hasDerivAt
    have h1 : HasDerivAt (fun u' => deriv (fun v => ψ u' v) v / r u' v)
        ((deriv (fun u => deriv (fun v => ψ u v) v) u * r u v
          - deriv (fun v => ψ u v) v * deriv (fun u => r u v) u) / (r u v) ^ 2) u :=
      hA.div hR hr
    have hΨ : HasDerivAt (fun u' => ψ u' v) (deriv (fun u => ψ u v) u) u := hψu.hasDerivAt
    have hRV : HasDerivAt (fun u' => deriv (fun v => r u' v) v)
        (deriv (fun u => deriv (fun v => r u v) v) u) u := hrvu.hasDerivAt
    have hR2 : HasDerivAt (fun u' => (r u' v) ^ 2) (2 * r u v * deriv (fun u => r u v) u) u := by
      have h := hR.pow 2
      convert h using 1
      ring
    have h2 : HasDerivAt (fun u' => ψ u' v * deriv (fun v => r u' v) v / (r u' v) ^ 2)
        (((deriv (fun u => ψ u v) u * deriv (fun v => r u v) v
            + ψ u v * deriv (fun u => deriv (fun v => r u v) v) u) * (r u v) ^ 2
          - ψ u v * deriv (fun v => r u v) v * (2 * r u v * deriv (fun u => r u v) u))
          / ((r u v) ^ 2) ^ 2) u :=
      (hΨ.mul hRV).div hR2 (pow_ne_zero 2 hr)
    have h := h1.sub h2
    convert h.deriv using 1
    · field_simp [hr]
      ring
  have hφvu_val : deriv (fun v => deriv (fun u => ψ u v / r u v) u) v
      = deriv (fun v => deriv (fun u => ψ u v) u) v / r u v
        - deriv (fun u => ψ u v) u * deriv (fun v => r u v) v / (r u v) ^ 2
        - deriv (fun v => ψ u v) v * deriv (fun u => r u v) u / (r u v) ^ 2
        - ψ u v * deriv (fun v => deriv (fun u => r u v) u) v / (r u v) ^ 2
        + 2 * ψ u v * deriv (fun v => r u v) v * deriv (fun u => r u v) u / (r u v) ^ 3 := by
    rw [hφu_ev.deriv_eq]
    have hA : HasDerivAt (fun v' => deriv (fun u => ψ u v') u)
        (deriv (fun v => deriv (fun u => ψ u v) u) v) v := hψuv.hasDerivAt
    have hR : HasDerivAt (fun v' => r u v') (deriv (fun v => r u v) v) v := hrv.hasDerivAt
    have h1 : HasDerivAt (fun v' => deriv (fun u => ψ u v') u / r u v')
        ((deriv (fun v => deriv (fun u => ψ u v) u) v * r u v
          - deriv (fun u => ψ u v) u * deriv (fun v => r u v) v) / (r u v) ^ 2) v :=
      hA.div hR hr
    have hΨ : HasDerivAt (fun v' => ψ u v') (deriv (fun v => ψ u v) v) v := hψv.hasDerivAt
    have hRU : HasDerivAt (fun v' => deriv (fun u => r u v') u)
        (deriv (fun v => deriv (fun u => r u v) u) v) v := hruv.hasDerivAt
    have hR2 : HasDerivAt (fun v' => (r u v') ^ 2) (2 * r u v * deriv (fun v => r u v) v) v := by
      have h := hR.pow 2
      convert h using 1
      ring
    have h2 : HasDerivAt (fun v' => ψ u v' * deriv (fun u => r u v') u / (r u v') ^ 2)
        (((deriv (fun v => ψ u v) v * deriv (fun u => r u v) u
            + ψ u v * deriv (fun v => deriv (fun u => r u v) u) v) * (r u v) ^ 2
          - ψ u v * deriv (fun u => r u v) u * (2 * r u v * deriv (fun v => r u v) v))
          / ((r u v) ^ 2) ^ 2) v :=
      (hΨ.mul hRU).div hR2 (pow_ne_zero 2 hr)
    have h := h1.sub h2
    convert h.deriv using 1
    · field_simp [hr]
      ring
  have hmixφ : deriv (fun u => deriv (fun v => ψ u v / r u v) v) u
      = deriv (fun v => deriv (fun u => ψ u v / r u v) u) v := by
    rw [hφuv_val, hφvu_val, hmixψ, hmixr]
    ring
  have hφvu : DifferentiableAt ℝ (fun u => deriv (fun v => ψ u v / r u v) v) u := by
    rw [hφv_ev.differentiableAt_iff]
    apply DifferentiableAt.sub
    · exact hψvu.div hru hr
    · apply DifferentiableAt.div
      · exact hψu.mul hrvu
      · exact hru.pow 2
      · exact pow_ne_zero 2 hr
  have hφuv : DifferentiableAt ℝ (fun v => deriv (fun u => ψ u v / r u v) u) v := by
    rw [hφu_ev.differentiableAt_iff]
    apply DifferentiableAt.sub
    · exact hψuv.div hrv hr
    · apply DifferentiableAt.div
      · exact hψv.mul hruv
      · exact hrv.pow 2
      · exact pow_ne_zero 2 hr
  rw [dnBox_eq (hr := hr) (hf := hf) (hru := hru) (hrv := hrv)
    (hφvu := hφvu) (hφuv := hφuv) (hmix := hmixφ)]
  rw [hφuv_val, hφv_val, hφu_val]
  field_simp [hr, hf]
  ring
end Wavetime
namespace Wavetime
open Filter Topology

/-! ## A double-null dust profile built from a dust mode -/
/-- The area radius of the double-null dust profile: `r(u,v) = dustF(k η)`
with `η = u - v`. -/
noncomputable def nullDustR (k : ℝ) (u v : ℝ) : ℝ := dustF (k * (u - v))
/-- The mode `dustG(k (u-v))` used for the exact matching. -/
noncomputable def nullDustS (k : ℝ) (u v : ℝ) : ℝ := dustG (k * (u - v))
/-- The metric function of the profile: `f = √2 r_u`. -/
noncomputable def nullDustF (k : ℝ) (u v : ℝ) : ℝ :=
  Real.sqrt 2 * (k * deriv dustF (k * (u - v)))
/-- The mass function of the profile: `m = r² r_uv / f`. It depends on
`η = u - v`, not on a single null coordinate, so this is a double-null dust
solution rather than the standard ingoing Vaidya metric `m(v)`. -/
noncomputable def nullDustM (k : ℝ) (u v : ℝ) : ℝ :=
  (nullDustR k u v) ^ 2 * (k ^ 2 * deriv (fun x => deriv dustF x) (k * (u - v)))
    / nullDustF k u v
theorem nullDust_r_u {k u v : ℝ} (hk : k ≠ 0) (hη : u - v ≠ 0) :
    deriv (fun u => nullDustR k u v) u = k * deriv dustF (k * (u - v)) := by
  have hx : k * (u - v) ≠ 0 := mul_ne_zero hk hη
  have h1 : HasDerivAt (fun u : ℝ => k * (u - v)) k u := by
    have h := (hasDerivAt_id u).sub_const v
    simpa using h.const_mul k
  have h := (dustF_hasDerivAt hx).comp u h1
  rw [← (dustF_hasDerivAt hx).deriv] at h
  simpa [Function.comp_def, nullDustR, mul_comm] using h.deriv
theorem nullDust_r_v {k u v : ℝ} (hk : k ≠ 0) (hη : u - v ≠ 0) :
    deriv (fun v => nullDustR k u v) v = -(k * deriv dustF (k * (u - v))) := by
  have hx : k * (u - v) ≠ 0 := mul_ne_zero hk hη
  have h1 : HasDerivAt (fun v : ℝ => k * (u - v)) (-k) v := by
    have h := (hasDerivAt_const v u).sub (hasDerivAt_id v)
    have h' := h.const_mul k
    simpa using h'
  have h := (dustF_hasDerivAt hx).comp v h1
  rw [← (dustF_hasDerivAt hx).deriv] at h
  have hd : deriv dustF (k * (u - v)) * (-k) = -(k * deriv dustF (k * (u - v))) := by ring
  simpa [Function.comp_def, nullDustR, hd] using h.deriv
theorem nullDust_s_u {k u v : ℝ} (hk : k ≠ 0) (hη : u - v ≠ 0) :
    deriv (fun u => nullDustS k u v) u = k * deriv dustG (k * (u - v)) := by
  have hx : k * (u - v) ≠ 0 := mul_ne_zero hk hη
  have h1 : HasDerivAt (fun u : ℝ => k * (u - v)) k u := by
    have h := (hasDerivAt_id u).sub_const v
    simpa using h.const_mul k
  have h := (dustG_hasDerivAt hx).comp u h1
  rw [← (dustG_hasDerivAt hx).deriv] at h
  simpa [Function.comp_def, nullDustS, mul_comm] using h.deriv
theorem nullDust_s_v {k u v : ℝ} (hk : k ≠ 0) (hη : u - v ≠ 0) :
    deriv (fun v => nullDustS k u v) v = -(k * deriv dustG (k * (u - v))) := by
  have hx : k * (u - v) ≠ 0 := mul_ne_zero hk hη
  have h1 : HasDerivAt (fun v : ℝ => k * (u - v)) (-k) v := by
    have h := (hasDerivAt_const v u).sub (hasDerivAt_id v)
    have h' := h.const_mul k
    simpa using h'
  have h := (dustG_hasDerivAt hx).comp v h1
  rw [← (dustG_hasDerivAt hx).deriv] at h
  have hd : deriv dustG (k * (u - v)) * (-k) = -(k * deriv dustG (k * (u - v))) := by ring
  simpa [Function.comp_def, nullDustS, hd] using h.deriv
/-- The first derivative of `dustF` is differentiable away from the origin. -/
theorem dustF'_differentiableAt {x : ℝ} (hx : x ≠ 0) :
    DifferentiableAt ℝ (fun x => deriv dustF x) x := by
  have hbase : DifferentiableAt ℝ
      (fun y : ℝ => Real.cos y / y - Real.sin y / y ^ 2 + Real.sin y) x := by
    apply DifferentiableAt.add
    · apply DifferentiableAt.sub
      · exact Real.differentiableAt_cos.div differentiableAt_id hx
      · exact Real.differentiableAt_sin.div (differentiableAt_pow 2) (pow_ne_zero 2 hx)
    · exact Real.differentiableAt_sin
  have heq : (fun x => deriv dustF x) =ᶠ[𝓝 x]
      fun y : ℝ => Real.cos y / y - Real.sin y / y ^ 2 + Real.sin y := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact (dustF_hasDerivAt hy).deriv
  exact hbase.congr_of_eventuallyEq heq
/-- The first derivative of `dustG` is differentiable away from the origin. -/
theorem dustG'_differentiableAt {x : ℝ} (hx : x ≠ 0) :
    DifferentiableAt ℝ (fun x => deriv dustG x) x := by
  have hbase : DifferentiableAt ℝ
      (fun y : ℝ => -Real.sin y / y - Real.cos y / y ^ 2 + Real.cos y) x := by
    apply DifferentiableAt.add
    · apply DifferentiableAt.sub
      · exact Real.differentiableAt_sin.neg.div differentiableAt_id hx
      · exact Real.differentiableAt_cos.div (differentiableAt_pow 2) (pow_ne_zero 2 hx)
    · exact Real.differentiableAt_cos
  have heq : (fun x => deriv dustG x) =ᶠ[𝓝 x]
      fun y : ℝ => -Real.sin y / y - Real.cos y / y ^ 2 + Real.cos y := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact (dustG_hasDerivAt hy).deriv
  exact hbase.congr_of_eventuallyEq heq
end Wavetime
namespace Wavetime
open Filter Topology

/-! ## Calculus of profiles depending on `η = u - v` -/
end Wavetime
