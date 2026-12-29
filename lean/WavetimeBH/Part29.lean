import WavetimeBH.Part28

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
#print axioms hh_occupation_ne_one
#print axioms hh_occupation_lt_one_all
#print axioms hh_occupation_ne_one_all
#print axioms matsubara_action_shell_independent
#print axioms cutoff_iff_area
#print axioms amps_firewall_rank
#print axioms HorizonUVCompletion.total_action
#print axioms HorizonUVCompletion.microstates_eq
#print axioms amps_firewall_rank_continuum
end Wavetime
namespace Wavetime
open Filter Topology

/-! ## Mixed partial equality -/
/-- Mixed partial derivatives commute for a `C²` function of two variables. -/
theorem mixed_partial_eq {φ : ℝ → ℝ → ℝ}
    (h : ContDiff ℝ 2 (fun p : ℝ × ℝ => φ p.1 p.2)) (u v : ℝ) :
    deriv (fun u => deriv (fun v => φ u v) v) u
      = deriv (fun v => deriv (fun u => φ u v) u) v := by
  set Φ : ℝ × ℝ → ℝ := fun p => φ p.1 p.2 with hΦ
  have hsymm : IsSymmSndFDerivAt ℝ Φ (u, v) :=
    h.contDiffAt.isSymmSndFDerivAt (by norm_num)
  have hmix := hsymm.eq (1, 0) (0, 1)
  have hsub1 : ∀ a b : ℝ, deriv (fun x => φ x b) a = fderiv ℝ Φ (a, b) (1, 0) := by
    intro a b
    have hg : HasDerivAt (fun x : ℝ => (x, b)) ((1 : ℝ), 0) a := by
      simpa using (hasDerivAt_id a).prodMk (hasDerivAt_const a b)
    have hF : HasFDerivAt Φ (fderiv ℝ Φ (a, b)) (a, b) :=
      (h.differentiable (by norm_num) (a, b)).hasFDerivAt
    have := hF.comp_hasDerivAt a hg
    simpa [hΦ, Function.comp_def] using this.deriv
  have hsub2 : ∀ a b : ℝ, deriv (fun y => φ a y) b = fderiv ℝ Φ (a, b) (0, 1) := by
    intro a b
    have hg : HasDerivAt (fun y : ℝ => (a, y)) ((0 : ℝ), 1) b := by
      simpa using (hasDerivAt_const b a).prodMk (hasDerivAt_id b)
    have hF : HasFDerivAt Φ (fderiv ℝ Φ (a, b)) (a, b) :=
      (h.differentiable (by norm_num) (a, b)).hasFDerivAt
    have := hF.comp_hasDerivAt b hg
    simpa [hΦ, Function.comp_def] using this.deriv
  have hfd : ContDiff ℝ 1 (fderiv ℝ Φ) := h.fderiv_right (m := 1) (by norm_num)
  have hL : HasDerivAt (fun x => fderiv ℝ Φ (x, v))
      ((fderiv ℝ (fderiv ℝ Φ) (u, v)) (1, 0)) u := by
    have hF : HasFDerivAt (fderiv ℝ Φ) (fderiv ℝ (fderiv ℝ Φ) (u, v)) (u, v) :=
      (hfd.differentiable (by norm_num) (u, v)).hasFDerivAt
    have hg : HasDerivAt (fun x : ℝ => (x, v)) ((1 : ℝ), 0) u := by
      simpa using (hasDerivAt_id u).prodMk (hasDerivAt_const u v)
    exact hF.comp_hasDerivAt u hg
  have hL' : HasDerivAt (fun x => (fderiv ℝ Φ (x, v)) (0, 1))
      (((fderiv ℝ (fderiv ℝ Φ) (u, v)) (1, 0)) (0, 1)) u := by
    have := hL.clm_apply (hasDerivAt_const u ((0, 1) : ℝ × ℝ))
    simpa using this
  have hleft : deriv (fun u => deriv (fun v => φ u v) v) u
      = ((fderiv ℝ (fderiv ℝ Φ) (u, v)) (1, 0)) (0, 1) := by
    have hfun : (fun u => deriv (fun v => φ u v) v) = fun u => (fderiv ℝ Φ (u, v)) (0, 1) := by
      funext x
      exact hsub2 x v
    rw [hfun]
    exact hL'.deriv
  have hR : HasDerivAt (fun x => fderiv ℝ Φ (u, x))
      ((fderiv ℝ (fderiv ℝ Φ) (u, v)) (0, 1)) v := by
    have hF : HasFDerivAt (fderiv ℝ Φ) (fderiv ℝ (fderiv ℝ Φ) (u, v)) (u, v) :=
      (hfd.differentiable (by norm_num) (u, v)).hasFDerivAt
    have hg : HasDerivAt (fun x : ℝ => (u, x)) ((0 : ℝ), 1) v := by
      simpa using (hasDerivAt_const v u).prodMk (hasDerivAt_id v)
    exact hF.comp_hasDerivAt v hg
  have hR' : HasDerivAt (fun x => (fderiv ℝ Φ (u, x)) (1, 0))
      (((fderiv ℝ (fderiv ℝ Φ) (u, v)) (0, 1)) (1, 0)) v := by
    have := hR.clm_apply (hasDerivAt_const v ((1, 0) : ℝ × ℝ))
    simpa using this
  have hright : deriv (fun v => deriv (fun u => φ u v) u) v
      = ((fderiv ℝ (fderiv ℝ Φ) (u, v)) (0, 1)) (1, 0) := by
    have hfun : (fun v => deriv (fun u => φ u v) u) = fun v => (fderiv ℝ Φ (u, v)) (1, 0) := by
      funext y
      exact hsub1 u y
    rw [hfun]
    exact hR'.deriv
  rw [hleft, hright]
  exact hmix

/-! ## The `ψ = φ/r` reduction of the double-null Laplacian -/
end Wavetime
