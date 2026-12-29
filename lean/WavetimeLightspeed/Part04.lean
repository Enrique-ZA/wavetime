import WavetimeLightspeed.Part03

namespace Wavetime
open Filter Topology
open scoped BigOperators

/-! ## 1. Riding and paddling -/
section WeaveEnergy
variable {P : Type*} [Fintype P]

/-! The symmetry of the neighbour relation, and the Dirichlet form of the
Laplacian, are the two algebraic facts behind energy conservation. -/
/-- **Energy balance of one tick.** The change in weave energy is the work
done by the residual of the wave equation, whatever that residual is. This is
the exact telescoping identity behind both conservation and the exchange with
a knot. -/
theorem weaveEnergy_step (W : Weave P) [DecidableRel W.adj] (c : ℝ)
    (φ : Field P) (n : ℕ) :
    weaveEnergy W c φ (n + 1) - weaveEnergy W c φ n
      = (1 / 2) * ∑ p, (φ p (n + 2) - 2 * φ p (n + 1) + φ p n
          - c ^ 2 * laplacian W (fun q => φ q (n + 1)) p)
        * (φ p (n + 2) - φ p n) := by
  have hD : ∑ p, (φ p (n + 2) - φ p (n + 1)) ^ 2
      - ∑ p, (φ p (n + 1) - φ p n) ^ 2
      = ∑ p, (φ p (n + 2) - 2 * φ p (n + 1) + φ p n)
          * (φ p (n + 2) - φ p n) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p _
    ring
  have hS : (∑ p, ∑ q, (if W.adj p q then
        (φ q (n + 1) - φ p (n + 1)) * (φ q (n + 2) - φ p (n + 2)) else 0))
      - (∑ p, ∑ q, (if W.adj p q then
        (φ q n - φ p n) * (φ q (n + 1) - φ p (n + 1)) else 0))
      = -2 * ∑ p, laplacian W (fun q => φ q (n + 1)) p * (φ p (n + 2) - φ p n) := by
    have h1 : (∑ p, ∑ q, (if W.adj p q then
          (φ q (n + 1) - φ p (n + 1)) * (φ q (n + 2) - φ p (n + 2)) else 0))
        = -2 * ∑ p, (φ p (n + 1)) * laplacian W (fun q => φ q (n + 2)) p := by
      rw [laplacian_dirichlet W (fun p => φ p (n + 1)) (fun p => φ p (n + 2))]
      ring
    have h2 : (∑ p, ∑ q, (if W.adj p q then
          (φ q n - φ p n) * (φ q (n + 1) - φ p (n + 1)) else 0))
        = -2 * ∑ p, (φ p n) * laplacian W (fun q => φ q (n + 1)) p := by
      rw [laplacian_dirichlet W (fun p => φ p n) (fun p => φ p (n + 1))]
      ring
    have h3 : ∑ p, (φ p (n + 1)) * laplacian W (fun q => φ q (n + 2)) p
        = ∑ p, (φ p (n + 2)) * laplacian W (fun q => φ q (n + 1)) p :=
      laplacian_self_adjoint W (fun p => φ p (n + 1)) (fun p => φ p (n + 2))
    have h4 : ∑ p, (φ p n) * laplacian W (fun q => φ q (n + 1)) p
        = ∑ p, (φ p (n + 1)) * laplacian W (fun q => φ q n) p :=
      laplacian_self_adjoint W (fun p => φ p n) (fun p => φ p (n + 1))
    have h5 : ∑ p, laplacian W (fun q => φ q (n + 1)) p * (φ p (n + 2) - φ p n)
        = (∑ p, (φ p (n + 2)) * laplacian W (fun q => φ q (n + 1)) p)
          - (∑ p, (φ p (n + 1)) * laplacian W (fun q => φ q n) p) := by
      have hz : ∑ p, laplacian W (fun q => φ q (n + 1)) p * (φ p (n + 2) - φ p n)
          = (∑ p, laplacian W (fun q => φ q (n + 1)) p * φ p (n + 2))
            - (∑ p, laplacian W (fun q => φ q (n + 1)) p * φ p n) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro p _
        rw [mul_sub]
      have hz' : ∑ p, laplacian W (fun q => φ q (n + 1)) p * φ p (n + 2)
          = ∑ p, φ p (n + 2) * laplacian W (fun q => φ q (n + 1)) p := by
        apply Finset.sum_congr rfl
        intro p _
        rw [mul_comm]
      have hx' : ∑ p, laplacian W (fun q => φ q (n + 1)) p * φ p n
          = ∑ p, φ p (n + 1) * laplacian W (fun q => φ q n) p := by
        have hcomm : ∑ p, laplacian W (fun q => φ q (n + 1)) p * φ p n
            = ∑ p, φ p n * laplacian W (fun q => φ q (n + 1)) p := by
          apply Finset.sum_congr rfl
          intro p _
          rw [mul_comm]
        rw [hcomm, laplacian_self_adjoint W (fun q => φ q n) (fun q => φ q (n + 1))]
      rw [hz, hz', hx']
    rw [h1, h2, h3, h4, h5]
    ring
  have hfac : weaveEnergy W c φ (n + 1) - weaveEnergy W c φ n
      = (1 / 2) * (∑ p, (φ p (n + 2) - φ p (n + 1)) ^ 2
            - ∑ p, (φ p (n + 1) - φ p n) ^ 2)
        + (1 / 4) * c ^ 2 *
          ((∑ p, ∑ q, (if W.adj p q then
            (φ q (n + 1) - φ p (n + 1)) * (φ q (n + 2) - φ p (n + 2)) else 0))
          - (∑ p, ∑ q, (if W.adj p q then
            (φ q n - φ p n) * (φ q (n + 1) - φ p (n + 1)) else 0))) := by
    simp only [weaveEnergy]
    ring
  rw [hfac, hD, hS]
  have hc : ∑ p, c ^ 2 * laplacian W (fun q => φ q (n + 1)) p * (φ p (n + 2) - φ p n)
      = c ^ 2 * ∑ p, laplacian W (fun q => φ q (n + 1)) p * (φ p (n + 2) - φ p n) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    ring
  have hsplit : ∑ p, (φ p (n + 2) - 2 * φ p (n + 1) + φ p n
        - c ^ 2 * laplacian W (fun q => φ q (n + 1)) p) * (φ p (n + 2) - φ p n)
      = ∑ p, ((φ p (n + 2) - 2 * φ p (n + 1) + φ p n) * (φ p (n + 2) - φ p n)
          - c ^ 2 * (laplacian W (fun q => φ q (n + 1)) p * (φ p (n + 2) - φ p n))) := by
    apply Finset.sum_congr rfl
    intro p _
    ring
  rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring
/-- **The weave conserves energy.** Oscillation plus neighbour propagation
(the wavetime wave equation) implies that the weave energy is constant in
tick. -/
theorem weaveEnergy_conserved (W : Weave P) [DecidableRel W.adj] (c : ℝ)
    (φ : Field P) (h : SatisfiesWavetimeEquation W c φ) (n : ℕ) :
    weaveEnergy W c φ (n + 1) = weaveEnergy W c φ n := by
  have hstep := weaveEnergy_step W c φ n
  have hres : ∀ p, φ p (n + 2) - 2 * φ p (n + 1) + φ p n
      - c ^ 2 * laplacian W (fun q => φ q (n + 1)) p = 0 := by
    intro p
    have hp := h p n
    linarith
  rw [← sub_eq_zero]
  rw [hstep]
  simp only [hres, zero_mul, Finset.sum_const_zero, mul_zero]
/-- **The energy exchange with a knot.** If the knot is a source `s` in the
weave equation, the weave energy gain is exactly the work done by the source.
This is where the exchange law comes from: it is the wave equation, not a
separate postulate. -/
theorem weaveEnergy_source (W : Weave P) [DecidableRel W.adj] (c : ℝ)
    (φ : Field P) (s : P → ℕ → ℝ)
    (h : ∀ p n, φ p (n + 2) - 2 * φ p (n + 1) + φ p n
      = c ^ 2 * laplacian W (fun q => φ q (n + 1)) p + s p n) (n : ℕ) :
    weaveEnergy W c φ (n + 1) - weaveEnergy W c φ n
      = (1 / 2) * ∑ p, s p n * (φ p (n + 2) - φ p n) := by
  have hstep := weaveEnergy_step W c φ n
  have hres : ∀ p, φ p (n + 2) - 2 * φ p (n + 1) + φ p n
      - c ^ 2 * laplacian W (fun q => φ q (n + 1)) p = s p n := by
    intro p
    have hp := h p n
    linarith
  rw [hstep]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  rw [hres p]
end WeaveEnergy

/-! ### 8.2 The shape of any coupling law -/

/-! ### The coupling law: general shape and classification -/
/-- A general one-tick coupling law between a knot and a weave mode: the
relative speed update, the weave energy update and the relative phase update. -/
structure GeneralCoupling where
  speed : ℝ → ℝ
  energy : ℝ → ℝ → ℝ
  phase : ℝ → ℝ → ℝ
/-- The exchange conserves the total energy: relative kinetic plus weave. -/
def ConservesEnergy (F : GeneralCoupling) : Prop :=
  ∀ w e, F.speed w ^ 2 / 2 + F.energy w e = w ^ 2 / 2 + e
/-- Reflection symmetry of the weave: reversing the relative speed reverses
the speed update. The neighbour relation is symmetric, so the weave has no
preferred direction. -/
def OddSpeed (F : GeneralCoupling) : Prop :=
  ∀ w, F.speed (-w) = -F.speed w
/-- Linear response with strength `κ`: the weave is a linear wave field, so
its backreaction on the knot is linear in the relative speed. -/
def LinearResponse (F : GeneralCoupling) (κ : ℝ) : Prop :=
  ∀ w, F.speed w = (1 - κ) * w
/-- The Doppler phase law: the phase slips by `ω w`, the relative frequency. -/
def DopplerPhase (F : GeneralCoupling) (ω : ℝ) : Prop :=
  ∀ w φ, F.phase w φ = φ + ω * w
/-- **Energy fixes the weave update.** Once the speed update is linear, the
energy update is not free: it is exactly the kinetic energy lost by the knot. -/
theorem energyMap_forced {F : GeneralCoupling} {κ : ℝ}
    (hE : ConservesEnergy F) (hL : LinearResponse F κ) :
    ∀ w e, F.energy w e = e + κ * (1 - κ / 2) * w ^ 2 := by
  intro w e
  have h := hE w e
  rw [hL w] at h
  linarith
/-- **Oddness kills the quadratic term.** An odd speed map that is a
polynomial of degree at most two is linear. This is the step that removes the
free coefficient of the linear-response expansion. -/
theorem odd_quadratic_is_linear {W : ℝ → ℝ} {a b : ℝ}
    (hW : ∀ w, W w = a * w + b * w ^ 2) (hodd : ∀ w, W (-w) = -W w) :
    ∀ w, W w = a * w := by
  have hb : b = 0 := by
    have h1 : W 1 + W (-1) = 2 * b := by
      rw [hW 1, hW (-1)]
      ring
    have h2 : W 1 + W (-1) = 0 := by
      rw [hodd 1]
      ring
    linarith
  intro w
  rw [hW w, hb]
  ring
/-- **The coupling law is forced.** An energy-conserving, reflection-symmetric
coupling whose speed update is a polynomial of degree at most two has no
quadratic term, and its energy update is fixed by the kinetic energy loss. The
only free parameter is the linear coefficient `a` (the coupling strength). -/
theorem couplingLaw_forced {W : ℝ → ℝ} {E : ℝ → ℝ → ℝ} {a b : ℝ}
    (hW : ∀ w, W w = a * w + b * w ^ 2)
    (hodd : ∀ w, W (-w) = -W w)
    (hE : ∀ w e, W w ^ 2 / 2 + E w e = w ^ 2 / 2 + e) :
    (∀ w, W w = a * w) ∧ (∀ w e, E w e = e + (1 - a ^ 2) * w ^ 2 / 2) := by
  have hlin := odd_quadratic_is_linear hW hodd
  refine ⟨hlin, ?_⟩
  intro w e
  have h := hE w e
  rw [hlin w] at h
  linarith
end Wavetime
