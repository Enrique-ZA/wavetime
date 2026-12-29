import WavetimeBH.Part30

namespace Wavetime
open Filter Topology

/-! ## Calculus of profiles depending on `η = u - v` -/
theorem deriv_sub_right {g : ℝ → ℝ} {u v : ℝ}
    (hg : DifferentiableAt ℝ g (u - v)) :
    deriv (fun v => g (u - v)) v = -deriv g (u - v) := by
  have h1 : HasDerivAt (fun v : ℝ => u - v) (-1) v := by
    have h := (hasDerivAt_const v u).sub (hasDerivAt_id v)
    have hfun : ((fun _ : ℝ => u) - id) = fun v : ℝ => u - v := by
      funext z; rfl
    rw [hfun] at h
    simpa using h
  have h := hg.hasDerivAt.comp v h1
  simpa [Function.comp_def] using h.deriv
theorem deriv_sub_left {g : ℝ → ℝ} {u v : ℝ}
    (hg : DifferentiableAt ℝ g (u - v)) :
    deriv (fun u => g (u - v)) u = deriv g (u - v) := by
  have h1 : HasDerivAt (fun u : ℝ => u - v) 1 u := by
    simpa using (hasDerivAt_id u).sub_const v
  have h := hg.hasDerivAt.comp u h1
  simpa [Function.comp_def] using h.deriv
theorem mixed_deriv_sub_eq {g : ℝ → ℝ} {u v : ℝ}
    (hg : ∀ᶠ y in 𝓝 (u - v), DifferentiableAt ℝ g y)
    (hg' : DifferentiableAt ℝ (deriv g) (u - v)) :
    deriv (fun u => deriv (fun v => g (u - v)) v) u
      = deriv (fun v => deriv (fun u => g (u - v)) u) v := by
  have ht_u : Tendsto (fun u' : ℝ => u' - v) (𝓝 u) (𝓝 (u - v)) := by
    simpa using tendsto_id.sub_const v
  have ht_v : Tendsto (fun v' : ℝ => u - v') (𝓝 v) (𝓝 (u - v)) := by
    simpa using tendsto_const_nhds.sub tendsto_id
  have hL : deriv (fun u => deriv (fun v => g (u - v)) v) u
      = -deriv (fun η => deriv g η) (u - v) := by
    have hev : (fun u' => deriv (fun v => g (u' - v)) v)
        =ᶠ[𝓝 u] fun u' => -deriv g (u' - v) := by
      filter_upwards [ht_u.eventually hg] with y hy
      exact deriv_sub_right hy
    rw [hev.deriv_eq]
    rw [show (fun u' => -deriv g (u' - v)) = -(fun u' => deriv g (u' - v)) by rfl]
    rw [deriv.neg, deriv_comp_sub_const]
  have hR : deriv (fun v => deriv (fun u => g (u - v)) u) v
      = -deriv (fun η => deriv g η) (u - v) := by
    have hev : (fun v' => deriv (fun u => g (u - v')) u)
        =ᶠ[𝓝 v] fun v' => deriv g (u - v') := by
      filter_upwards [ht_v.eventually hg] with y hy
      exact deriv_sub_left hy
    rw [hev.deriv_eq]
    exact deriv_comp_const_sub (f := deriv g) (a := u) (x := v)
  rw [hL, hR]
theorem differentiableAt_deriv_sub_right {g : ℝ → ℝ} {u v : ℝ}
    (hg : ∀ᶠ y in 𝓝 (u - v), DifferentiableAt ℝ g y)
    (hg' : DifferentiableAt ℝ (deriv g) (u - v)) :
    DifferentiableAt ℝ (fun u => deriv (fun v => g (u - v)) v) u := by
  have ht_u : Tendsto (fun u' : ℝ => u' - v) (𝓝 u) (𝓝 (u - v)) := by
    simpa using tendsto_id.sub_const v
  have hev : (fun u' => deriv (fun v => g (u' - v)) v)
      =ᶠ[𝓝 u] fun u' => -deriv g (u' - v) := by
    filter_upwards [ht_u.eventually hg] with y hy
    exact deriv_sub_right hy
  apply DifferentiableAt.congr_of_eventuallyEq _ hev
  exact ((hg'.comp u (by fun_prop : DifferentiableAt ℝ (fun u : ℝ => u - v) u)).neg)
theorem differentiableAt_deriv_sub_left {g : ℝ → ℝ} {u v : ℝ}
    (hg : ∀ᶠ y in 𝓝 (u - v), DifferentiableAt ℝ g y)
    (hg' : DifferentiableAt ℝ (deriv g) (u - v)) :
    DifferentiableAt ℝ (fun v => deriv (fun u => g (u - v)) u) v := by
  have ht_v : Tendsto (fun v' : ℝ => u - v') (𝓝 v) (𝓝 (u - v)) := by
    simpa using tendsto_const_nhds.sub tendsto_id
  have hev : (fun v' => deriv (fun u => g (u - v')) u)
      =ᶠ[𝓝 v] fun v' => deriv g (u - v') := by
    filter_upwards [ht_v.eventually hg] with y hy
    exact deriv_sub_left hy
  apply DifferentiableAt.congr_of_eventuallyEq _ hev
  exact (hg'.comp v (by fun_prop : DifferentiableAt ℝ (fun v : ℝ => u - v) v))
/-- Second mixed derivative of `g(k (u-v))`. -/
theorem second_deriv_sub {g : ℝ → ℝ} {k u v : ℝ}
    (hg : ∀ᶠ y in 𝓝 (k * (u - v)), DifferentiableAt ℝ g y)
    (hg' : DifferentiableAt ℝ (deriv g) (k * (u - v))) :
    deriv (fun u => deriv (fun v => g (k * (u - v))) v) u
      = -k ^ 2 * deriv (fun x => deriv g x) (k * (u - v)) := by
  have ht : Tendsto (fun u' : ℝ => k * (u' - v)) (𝓝 u) (𝓝 (k * (u - v))) := by
    have h : ContinuousAt (fun u' : ℝ => k * (u' - v)) u := by fun_prop
    exact h
  have hev : (fun u' => deriv (fun v => g (k * (u' - v))) v)
      =ᶠ[𝓝 u] fun u' => -(k * deriv g (k * (u' - v))) := by
    filter_upwards [ht.eventually hg] with u' hu'
    have hin : HasDerivAt (fun v : ℝ => k * (u' - v)) (-k) v := by
      have h := (hasDerivAt_const v u').sub (hasDerivAt_id v)
      have h' := h.const_mul k
      simpa using h'
    have h := hu'.hasDerivAt.comp v hin
    simpa [Function.comp_def, mul_comm] using h.deriv
  rw [hev.deriv_eq]
  have h1 : HasDerivAt (fun u : ℝ => k * (u - v)) k u := by
    have h := (hasDerivAt_id u).sub_const v
    simpa using h.const_mul k
  have h2 : HasDerivAt (fun x : ℝ => deriv g x)
      (deriv (fun x => deriv g x) (k * (u - v))) (k * (u - v)) := hg'.hasDerivAt
  have h3 := h2.comp u h1
  have h4 : HasDerivAt (fun u' => -(k * deriv g (k * (u' - v))))
      (-(k * (deriv (fun x => deriv g x) (k * (u - v)) * k))) u := by
    have hneg := h3.neg
    have hmul := hneg.const_mul k
    convert hmul using 1
    · funext y
      show -(k * deriv g (k * (y - v))) = k * (-(deriv g (k * (y - v))))
      ring
    · ring_nf
  rw [h4.deriv]
  ring
/-- If `g` solves the dust equation at `k (u-v)`, the second mixed derivative
of `g(k (u-v))` is the dust potential times `g`. -/
theorem second_deriv_sub_eq {g : ℝ → ℝ} {k u v : ℝ}
    (hk : k ≠ 0) (hη : u - v ≠ 0)
    (hg : ∀ᶠ y in 𝓝 (k * (u - v)), DifferentiableAt ℝ g y)
    (hg' : DifferentiableAt ℝ (deriv g) (k * (u - v)))
    (hode : deriv (fun x => deriv g x) (k * (u - v))
      + (1 - 2 / (k * (u - v)) ^ 2) * g (k * (u - v)) = 0) :
    deriv (fun u => deriv (fun v => g (k * (u - v))) v) u
      = (k ^ 2 - 2 / (u - v) ^ 2) * g (k * (u - v)) := by
  rw [second_deriv_sub hg hg']
  have h'' : deriv (fun x => deriv g x) (k * (u - v))
      = -(1 - 2 / (k * (u - v)) ^ 2) * g (k * (u - v)) := by linarith
  rw [h'']
  have hx : k * (u - v) ≠ 0 := mul_ne_zero hk hη
  field_simp
end Wavetime
namespace Wavetime
open Filter Topology
theorem nullDust_r_uv {k u v : ℝ} (hk : k ≠ 0) (hη : u - v ≠ 0) :
    deriv (fun u => deriv (fun v => nullDustR k u v) v) u
      = -k ^ 2 * deriv (fun x => deriv dustF x) (k * (u - v)) := by
  have hx : k * (u - v) ≠ 0 := mul_ne_zero hk hη
  have hg : ∀ᶠ y in 𝓝 (k * (u - v)), DifferentiableAt ℝ dustF y := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact (dustF_hasDerivAt hy).differentiableAt
  have hg' : DifferentiableAt ℝ (deriv dustF) (k * (u - v)) := dustF'_differentiableAt hx
  have h := second_deriv_sub (g := dustF) hg hg'
  simpa [nullDustR] using h
theorem nullDust_s_uv {k u v : ℝ} (hk : k ≠ 0) (hη : u - v ≠ 0) :
    deriv (fun u => deriv (fun v => nullDustS k u v) v) u
      = -k ^ 2 * deriv (fun x => deriv dustG x) (k * (u - v)) := by
  have hx : k * (u - v) ≠ 0 := mul_ne_zero hk hη
  have hg : ∀ᶠ y in 𝓝 (k * (u - v)), DifferentiableAt ℝ dustG y := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact (dustG_hasDerivAt hy).differentiableAt
  have hg' : DifferentiableAt ℝ (deriv dustG) (k * (u - v)) := dustG'_differentiableAt hx
  have h := second_deriv_sub (g := dustG) hg hg'
  simpa [nullDustS] using h
/-- The profile's radius satisfies the dust mode equation in the null
combination `η = u - v`: `r_uv = (k² - 2/η²) r`. -/
theorem nullDust_r_uv_potential {k u v : ℝ} (hk : k ≠ 0) (hη : u - v ≠ 0) :
    deriv (fun u => deriv (fun v => nullDustR k u v) v) u
      = (k ^ 2 - 2 / (u - v) ^ 2) * nullDustR k u v := by
  have hx : k * (u - v) ≠ 0 := mul_ne_zero hk hη
  have hg : ∀ᶠ y in 𝓝 (k * (u - v)), DifferentiableAt ℝ dustF y := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact (dustF_hasDerivAt hy).differentiableAt
  have hg' : DifferentiableAt ℝ (deriv dustF) (k * (u - v)) := dustF'_differentiableAt hx
  have h := second_deriv_sub_eq (g := dustF) hk hη hg hg' (dustF_ode hx)
  simpa [nullDustR] using h
/-- The matching mode `dustG(k η)` satisfies the same potential equation. -/
theorem nullDust_s_uv_potential {k u v : ℝ} (hk : k ≠ 0) (hη : u - v ≠ 0) :
    deriv (fun u => deriv (fun v => nullDustS k u v) v) u
      = (k ^ 2 - 2 / (u - v) ^ 2) * nullDustS k u v := by
  have hx : k * (u - v) ≠ 0 := mul_ne_zero hk hη
  have hg : ∀ᶠ y in 𝓝 (k * (u - v)), DifferentiableAt ℝ dustG y := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact (dustG_hasDerivAt hy).differentiableAt
  have hg' : DifferentiableAt ℝ (deriv dustG) (k * (u - v)) := dustG'_differentiableAt hx
  have h := second_deriv_sub_eq (g := dustG) hk hη hg hg' (dustG_ode hx)
  simpa [nullDustS] using h
/-- The eikonal relation of the profile: `r_u r_v = -f²/2`. -/
theorem nullDust_eikonal {k u v : ℝ} (hk : k ≠ 0) (hη : u - v ≠ 0) :
    deriv (fun u => nullDustR k u v) u * deriv (fun v => nullDustR k u v) v
      = -(nullDustF k u v) ^ 2 / 2 := by
  rw [nullDust_r_u hk hη, nullDust_r_v hk hη]
  unfold nullDustF
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring
/-- The mass-radius relation of the profile: `r_uv = -m f/r²`. -/
theorem nullDust_mass {k u v : ℝ} (hk : k ≠ 0) (hη : u - v ≠ 0)
    (hR : dustF (k * (u - v)) ≠ 0) (hF' : deriv dustF (k * (u - v)) ≠ 0) :
    deriv (fun u => deriv (fun v => nullDustR k u v) v) u
      = -(nullDustM k u v * nullDustF k u v) / (nullDustR k u v) ^ 2 := by
  rw [nullDust_r_uv hk hη]
  unfold nullDustM nullDustF nullDustR
  have hfz : Real.sqrt 2 * (k * deriv dustF (k * (u - v))) ≠ 0 :=
    mul_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne' (mul_ne_zero hk hF')
  field_simp [hR, hF', hfz]
end Wavetime
