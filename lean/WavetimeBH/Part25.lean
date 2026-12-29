import WavetimeBH.Part24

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
open Filter Topology
open Filter Topology Polynomial
open scoped BigOperators
open Filter Topology Polynomial
open scoped BigOperators
open Filter Topology Polynomial
open Filter Topology Polynomial
open Filter Topology Polynomial
open Filter Topology
open Filter Topology
open Filter Topology
open Filter Topology
open Filter Topology
open Filter Topology
open Filter Topology
open Filter Topology
open scoped Topology
open Filter Topology
/-- Equality in `matsubara_lowest` holds exactly for `m = 1`, so the
`βκ = 2π` assignment is the lowest positive regular mode. -/
theorem matsubara_lowest_eq {κ : ℝ} (hκ : 0 < κ) {m : ℤ} (hm : 1 ≤ m) :
    (m : ℝ) * κ * euclideanPeriod κ = 2 * Real.pi ↔ m = 1 := by
  rw [euclidean_mode_action hκ]
  constructor
  · intro h
    have : (m : ℝ) = 1 := by nlinarith [Real.pi_pos]
    exact_mod_cast this
  · intro h
    subst h
    norm_num
/-- **Selection of the `l < N` spectrum.** A horizon of winding `N` is the
top angular shell `l = N` of the tick field on the horizon sphere: the shell
has `2N+1` harmonics and carries the `N` periods of the defect phase. The
fluctuation space is the remaining modes with `l ≤ N`, which is exactly the
`l < N` spectrum with `N²` modes. -/
theorem horizon_fluctuation_count (N : ℕ) :
    (∑ l ∈ Finset.range (N + 1), (2 * l + 1)) - (2 * N + 1) = N ^ 2 := by
  have h : (∑ l ∈ Finset.range (N + 1), (2 * l + 1)) = (N + 1) ^ 2 := sum_odd_eq_sq (N + 1)
  rw [h]
  have hs : (N + 1) ^ 2 = N ^ 2 + (2 * N + 1) := by ring
  rw [hs]
  exact Nat.add_sub_cancel _ _
/-- A constant occupation `q` per polarization mode is forced to be `1` by
the area law: `2N²` polarization modes of action `2π q` must sum to `4πN²`. -/
theorem occupation_forced {q : ℝ} {N : ℕ} (hN : 0 < N)
    (h : (2 * N ^ 2 : ℝ) * q * (2 * Real.pi) = 4 * Real.pi * N ^ 2) : q = 1 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hN2 : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
  have h4 : (4 * Real.pi * (N : ℝ) ^ 2) * q = (4 * Real.pi * (N : ℝ) ^ 2) * 1 := by
    nlinarith
  exact mul_left_cancel₀ (by positivity : (4 * Real.pi * (N : ℝ) ^ 2) ≠ 0) h4
/-- Under the purification hypothesis `T i j k = χ i * ψ j k`, the `BR`
marginal is a pure-state projector `ρ_BR = (∑ᵢ|χᵢ|²) |ψ⟩⟨ψ|`. So the
factorization is not an extra assumption: it is exactly exterior purity of the
global pure state. Combined with `amps_purification_continuum` this gives the
operator-algebraic AMPS dichotomy: `BR` pure ⟹ no smooth horizon. -/
theorem rhoBR_pure_of_factor {d : ℕ} [NeZero d] {T : FieldAmp d}
    {χ : Fin d → ℂ} {ψ : Fin d → ℕ → ℂ}
    (hT : ∀ i j k, T i j k = χ i * ψ j k)
    (j : Fin d) (k : ℕ) (j' : Fin d) (k' : ℕ) :
    rhoBRI T j k j' k'
      = ((∑ i, Complex.normSq (χ i) : ℝ) : ℂ) * (ψ j k * star (ψ j' k')) := by
  unfold rhoBRI
  have hterm : ∀ i, T i j k * star (T i j' k')
      = ((Complex.normSq (χ i) : ℝ) : ℂ) * (ψ j k * star (ψ j' k')) := by
    intro i
    rw [hT, hT, star_mul]
    rw [show ((Complex.normSq (χ i) : ℝ) : ℂ) = χ i * star (χ i) from ofReal_normSq _]
    ring
  calc (∑ i, T i j k * star (T i j' k'))
      = ∑ i, ((Complex.normSq (χ i) : ℝ) : ℂ) * (ψ j k * star (ψ j' k')) :=
        Finset.sum_congr rfl (fun i _ => hterm i)
    _ = (∑ i, ((Complex.normSq (χ i) : ℝ) : ℂ)) * (ψ j k * star (ψ j' k')) :=
        (Finset.sum_mul ..).symm
    _ = ((∑ i, Complex.normSq (χ i) : ℝ) : ℂ) * (ψ j k * star (ψ j' k')) := by
        push_cast
        rfl
/-- Norm expansion used in the Cauchy-Schwarz equality case. -/
theorem normSq_sub_mul (b a lam : ℂ) :
    Complex.normSq (b - lam * a)
      = Complex.normSq b + Complex.normSq lam * Complex.normSq a
        - 2 * ((star lam * (b * star a)).re) := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
    Complex.add_re, Complex.add_im]
  ring
/-- **Rank-one `BR` implies factorization** (finite `A,B`, arbitrary `R` index
type, so also the `ℓ²(ℕ)` mode labels). If the `BR`
marginal is the pure projector `|v⟩⟨v|`, then the global amplitude factorizes
as `T i j k = χ i * ψ j k`: the exterior state is a product with a pure
`BR` state. This removes the factorization from the hypotheses of
`amps_purification_continuum` in the finite case. -/
theorem rank_one_factor_fin {d : ℕ} [NeZero d] {κ : Type*}
    (T : Fin d → Fin d → κ → ℂ) (v : Fin d → κ → ℂ)
    (h : ∀ j k j' k', (∑ i, T i j k * star (T i j' k')) = v j k * star (v j' k'))
    (j0 : Fin d) (k0 : κ) (hv : v j0 k0 ≠ 0) :
    ∃ χ : Fin d → ℂ, ∃ ψ : Fin d → κ → ℂ, ∀ i j k, T i j k = χ i * ψ j k := by
  refine ⟨fun i => T i j0 k0, fun j k => v j k / v j0 k0, ?_⟩
  intro i j k
  have h0 : (∑ n, Complex.normSq (T n j0 k0)) = Complex.normSq (v j0 k0) := by
    have hh := congrArg Complex.re (h j0 k0 j0 k0)
    rw [Complex.re_sum] at hh
    simpa [re_mul_star, Complex.normSq_apply] using hh
  have hbb : (∑ n, Complex.normSq (T n j k)) = Complex.normSq (v j k) := by
    have hh := congrArg Complex.re (h j k j k)
    rw [Complex.re_sum] at hh
    simpa [re_mul_star, Complex.normSq_apply] using hh
  have hab : (∑ n, T n j k * star (T n j0 k0)) = v j k * star (v j0 k0) := h j k j0 k0
  have hv0 : star (v j0 k0) ≠ 0 := by
    intro hh
    apply hv
    have := congrArg star hh
    simpa using this
  have hsum : (∑ n, Complex.normSq (T n j k - (v j k / v j0 k0) * T n j0 k0)) = 0 := by
    have hexp : ∀ n, Complex.normSq (T n j k - (v j k / v j0 k0) * T n j0 k0)
        = Complex.normSq (T n j k)
          + Complex.normSq (v j k / v j0 k0) * Complex.normSq (T n j0 k0)
          - 2 * ((star (v j k / v j0 k0) * (T n j k * star (T n j0 k0))).re) :=
      fun n => normSq_sub_mul _ _ _
    calc (∑ n, Complex.normSq (T n j k - (v j k / v j0 k0) * T n j0 k0))
        = ∑ n, (Complex.normSq (T n j k)
            + Complex.normSq (v j k / v j0 k0) * Complex.normSq (T n j0 k0)
            - 2 * ((star (v j k / v j0 k0) * (T n j k * star (T n j0 k0))).re)) :=
          Finset.sum_congr rfl (fun n _ => hexp n)
      _ = (∑ n, Complex.normSq (T n j k))
            + Complex.normSq (v j k / v j0 k0) * (∑ n, Complex.normSq (T n j0 k0))
            - 2 * ((star (v j k / v j0 k0)
                * (∑ n, T n j k * star (T n j0 k0))).re) := by
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
            ← Finset.mul_sum]
          congr 1
          have hfac : (star (v j k / v j0 k0) * (∑ n, T n j k * star (T n j0 k0))).re
              = ∑ n, (star (v j k / v j0 k0) * (T n j k * star (T n j0 k0))).re := by
            simp only [Finset.mul_sum, Complex.re_sum]
          rw [hfac]
      _ = Complex.normSq (v j k)
            + Complex.normSq (v j k / v j0 k0) * Complex.normSq (v j0 k0)
            - 2 * ((star (v j k / v j0 k0) * (v j k * star (v j0 k0))).re) := by
          rw [hbb, h0, hab]
      _ = 0 := by
          have hsp : star (v j k / v j0 k0) * (v j k * star (v j0 k0))
              = ((Complex.normSq (v j k) : ℝ) : ℂ) := by
            rw [star_div₀]
            field_simp
            rw [mul_comm (star (v j k))]
            exact (ofReal_normSq _).symm
          have hv0n : Complex.normSq (v j0 k0) ≠ 0 := by
            intro hh
            exact hv (Complex.normSq_eq_zero.mp hh)
          rw [hsp, Complex.ofReal_re, Complex.normSq_div]
          field_simp [hv0n]
          ring
  have hi := (Finset.sum_eq_zero_iff_of_nonneg
    (fun n _ => Complex.normSq_nonneg _)).mp hsum i (Finset.mem_univ i)
  have hz : T i j k - (v j k / v j0 k0) * T i j0 k0 = 0 := Complex.normSq_eq_zero.mp hi
  have hT : T i j k = (v j k / v j0 k0) * T i j0 k0 := sub_eq_zero.mp hz
  rw [hT]
  ring
/-- The Hartle-Hawking occupation of the lowest regular horizon mode
(`βκ = 2π`) is `1/(e^{2π}-1)`, which is strictly less than one. So the
"one quantum per polarization" rule is not selected by horizon thermality:
it is an independent principle. -/
theorem hh_occupation_lt_one :
    1 / (Real.exp (2 * Real.pi) - 1) < 1 := by
  have he : 1 + 2 * Real.pi ≤ Real.exp (2 * Real.pi) := by
    have h := Real.add_one_le_exp (2 * Real.pi)
    linarith
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hpos : 0 < Real.exp (2 * Real.pi) - 1 := by linarith
  rw [div_lt_one hpos]
  linarith
/-- Consequently the occupation is not `1`: the `βκ = 2π` thermal mode does
not carry one quantum. -/
theorem hh_occupation_ne_one :
    1 / (Real.exp (2 * Real.pi) - 1) ≠ 1 :=
  ne_of_lt hh_occupation_lt_one
/-- No regular horizon mode has unit thermal occupation: for every `m ≥ 1`,
the Hartle-Hawking occupation of the mode `βκ = 2πm` is `1/(e^{2πm}-1) < 1`.
Since regularity fixes the Matsubara spectrum (`euclidean_mode_frequency`) and
the Euclidean period fixes the horizon temperature, this holds for every UV
completion that keeps those two features. The one-quantum-per-polarization
rule therefore cannot be thermal. -/
theorem hh_occupation_lt_one_all {m : ℤ} (hm : 1 ≤ m) :
    1 / (Real.exp (2 * Real.pi * (m : ℝ)) - 1) < 1 := by
  have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hx : 0 < 2 * Real.pi * (m : ℝ) := by nlinarith
  have hmul : 6 < 2 * Real.pi * (m : ℝ) := by nlinarith
  have he : 1 + 2 * Real.pi * (m : ℝ) ≤ Real.exp (2 * Real.pi * (m : ℝ)) := by
    have h := Real.add_one_le_exp (2 * Real.pi * (m : ℝ))
    linarith
  have hpos : 0 < Real.exp (2 * Real.pi * (m : ℝ)) - 1 := by linarith
  rw [div_lt_one hpos]
  linarith
/-- Restated: the occupation is not one for any positive Matsubara mode. -/
theorem hh_occupation_ne_one_all {m : ℤ} (hm : 1 ≤ m) :
    1 / (Real.exp (2 * Real.pi * (m : ℝ)) - 1) ≠ 1 :=
  ne_of_lt (hh_occupation_lt_one_all hm)
/-- **No-go for the shell cutoff.** The Matsubara action of a regular horizon
mode is a function of `m` and `κ` only: `βω = 2πm` in every angular shell
`l`. Regularity at the Euclidean horizon and the tick balance are local
conditions in the `(τ, r)` plane and carry no angular label, so no theorem of
the horizon dynamics can single out a maximum `l`. The cutoff `l < N` is a UV
input, not a consequence of regularity or tick balance. -/
theorem matsubara_action_shell_independent {κ : ℝ} (hκ : 0 < κ) (m : ℝ) (l : ℕ) :
    (m * κ) * euclideanPeriod κ = 2 * Real.pi * m :=
  euclidean_mode_action hκ m
/-- The shell count with cutoff `L` is `(L+1)²`, and the area law with `4π`
per mode fixes `L = N-1`: the two statements are equivalent, so the cutoff
carries no independent information once the area law is imposed. -/
theorem cutoff_iff_area (L N : ℕ) :
    (L + 1) ^ 2 = N ^ 2 ↔ L + 1 = N := by
  constructor
  · intro h
    nlinarith [Nat.zero_le L, Nat.zero_le N]
  · intro h
    rw [h]
end Wavetime
