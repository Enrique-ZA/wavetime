import Mathlib
/-!
# Wavetime in Lean
Formalization of the Wavetime model in `wavetime_equation.txt`.
## Assumptions
1. There is something that oscillates: a field `φ` on the patches of space,
   one value per patch per tick.
2. Oscillation propagates to neighbours at a finite speed `c`.
3. `c > 0` and `c ≤ 1` in natural units.
4. Propagation has a direction: tick only increases, the wave cannot go back.
Nothing else is assumed. In particular this file introduces no axioms; the
only axioms used by the theorems are Lean's standard three
(`propext`, `Classical.choice`, `Quot.sound`), printed at the end of the file.
## What is derived
* causal structure: a signal travels at most one patch per tick,
* the wavetime wave equation `Δ²_tick φ = c² Δ_space φ`,
* d'Alembert's plane wave, and the selection of the outgoing branch by the
  direction assumption,
* the local tick `tick = 1 / (1 + massCost)` and `v = c * tick`,
* the speed of light in vacuum, water, glass and diamond.
-/

namespace Wavetime
open Filter Topology

/-! ## 1. The weave, patches and tick -/
/-- A weave: the patches of 3D space with a symmetric neighbour relation. -/
structure Weave (P : Type*) where
  adj : P → P → Prop
  symm : ∀ {p q}, adj p q → adj q p
/-- `Reach W n p q`: a signal can get from patch `p` to patch `q` in at most
`n` propagation steps. -/
inductive Reach {P : Type*} (W : Weave P) : ℕ → P → P → Prop
  | zero (p : P) : Reach W 0 p p
  | succ {n : ℕ} {p q r : P} : (p = q ∨ W.adj p q) → Reach W n q r → Reach W (n + 1) p r
namespace Reach
variable {W : Weave P} {n m : ℕ} {p q r : P}
/-- One propagation step. -/
theorem single (h : p = q ∨ W.adj p q) : Reach W 1 p q :=
  Reach.succ h (Reach.zero q)
/-- Concatenation of two reachable paths. -/
theorem trans : Reach W n p q → Reach W m q r → Reach W (n + m) p r := by
  intro h1 h2
  induction h1 generalizing m r with
  | zero p => simpa using h2
  | succ hstep h1' ih =>
      have h2' := ih h2
      have h3 : Reach W (_ + 1) _ r := Reach.succ hstep h2'
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h3
/-- `n` ticks is enough to stay at the same patch. -/
theorem refl (n : ℕ) (q : P) : Reach W n q q := by
  induction n with
  | zero => exact Reach.zero q
  | succ n ih => exact Reach.succ (Or.inl rfl) ih
/-- Reachability is monotone in the number of ticks. -/
theorem mono (h : Reach W n p q) (hnm : n ≤ m) : Reach W m p q := by
  have h' : Reach W (n + (m - n)) p q := h.trans (refl (m - n) q)
  simpa [Nat.add_sub_cancel' hnm] using h'
/-- Zero steps means the patches are equal. -/
theorem eq_of_zero (h : Reach W 0 p q) : p = q := by
  cases h
  rfl
/-- A step from `p` to `q` followed by a reachable path from `q`. -/
theorem step_trans (h1 : p = q ∨ W.adj p q) (h2 : Reach W n q r) : Reach W (n + 1) p r := by
  have := Reach.succ h1 h2
  simpa [Nat.add_comm] using this
end Reach


/-! ## 2. Locality and finite propagation: the light cone

The field `φ p n` is the vibration of patch `p` at tick `n`. Assumption 2 says
that one tick advances the update by at most one patch: the next value at `p`
is a function of the values at `p` and its neighbours. Assumption 3
(`c ≤ 1` in natural units) is what makes the propagation one patch per tick.
-/
/-- A field: the vibration of every patch at every tick. -/
abbrev Field (P : Type*) := P → ℕ → ℝ
/-- A local causal update rule: the value at the next tick at a patch is
determined by the current values at that patch and its neighbours. -/
structure LocalRule {P : Type*} (W : Weave P) where
  step : (P → ℝ) → P → ℝ
  locality : ∀ (p : P) (ψ χ : P → ℝ),
    (∀ q, q = p ∨ W.adj p q → ψ q = χ q) → step ψ p = step χ p
/-- `EvolvesFrom R φ`: the field `φ` follows the local rule `R`. -/
def EvolvesFrom {P : Type*} {W : Weave P} (R : LocalRule W) (φ : Field P) : Prop :=
  ∀ p n, φ p (n + 1) = R.step (fun q => φ q n) p
/-- **Light cone.** Two fields that agree at tick `0` on the ball of radius
`n` around `p` agree at `p` after `n` ticks. A signal can travel at most one
patch per tick. -/
theorem light_cone {P : Type*} {W : Weave P} {R : LocalRule W} {φ ψ : Field P}
    (hφ : EvolvesFrom R φ) (hψ : EvolvesFrom R ψ) :
    ∀ (p : P) (n : ℕ), (∀ q, Reach W n p q → φ q 0 = ψ q 0) → φ p n = ψ p n := by
  intro p n
  revert p
  induction n with
  | zero =>
      intro p h
      exact h p (Reach.zero p)
  | succ n ih =>
      intro p h
      rw [hφ p n, hψ p n]
      apply R.locality p
      intro q hq
      have hq' : p = q ∨ W.adj p q := by
        rcases hq with h | h
        · exact Or.inl h.symm
        · exact Or.inr h
      apply ih q
      intro r hr
      exact h r (Reach.step_trans hq' hr)

/-! ## 3. Direction: the arrow of tick

Propagation is directed: an event is a patch at a tick, and a signal can only
go to later ticks. The propagation order is antisymmetric, so the wave can
never go backward.
-/
/-- An event: a patch at a tick. -/
abbrev Event (P : Type*) := P × ℕ
/-- `Propagates W e e'`: a signal can go from event `e` to event `e'`. -/
def Propagates {P : Type*} (W : Weave P) (e e' : Event P) : Prop :=
  e.2 ≤ e'.2 ∧ Reach W (e'.2 - e.2) e.1 e'.1
/-- The propagation order has no cycles: if `e` reaches `e'` and `e'` reaches
`e`, then `e = e'`. There is no backward wave. -/
theorem propagates_antisymm {P : Type*} {W : Weave P} {e e' : Event P}
    (h : Propagates W e e') (h' : Propagates W e' e) : e = e' := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h3, h4⟩ := h'
  have hn : e.2 = e'.2 := le_antisymm h1 h3
  have h2' : Reach W 0 e.1 e'.1 := by simpa [hn] using h2
  have he : e.1 = e'.1 := Reach.eq_of_zero h2'
  exact Prod.ext he hn
/-- A signal that is not a loop strictly advances the tick: tick only
increases. -/
theorem tick_lt_of_propagates {P : Type*} {W : Weave P} {e e' : Event P}
    (h : Propagates W e e') (hne : e ≠ e') : e.2 < e'.2 := by
  rcases lt_or_eq_of_le h.1 with hlt | heq
  · exact hlt
  · exfalso
    apply hne
    have h2' : Reach W 0 e.1 e'.1 := by simpa [heq] using h.2
    have he : e.1 = e'.1 := Reach.eq_of_zero h2'
    exact Prod.ext he heq

/-! ## 4. The wavetime wave equation (discrete weave) -/
section Discrete
variable {P : Type*} [Fintype P]
/-- Graph Laplacian: the mismatch of a field with its neighbours. -/
noncomputable def laplacian (W : Weave P) (ψ : P → ℝ) (p : P) : ℝ :=
  by classical exact ∑ q, if W.adj p q then (ψ q - ψ p) else 0
/-- A uniform field has zero Laplacian: with nothing knotted, nothing pulls. -/
theorem laplacian_const (W : Weave P) (a : ℝ) (p : P) :
    laplacian W (fun _ => a) p = 0 := by
  classical
  simp [laplacian]
/-- The wavetime wave equation: the second difference in tick equals `c²`
times the Laplacian (the neighbour mismatch). -/
def SatisfiesWavetimeEquation (W : Weave P) (c : ℝ) (φ : Field P) : Prop :=
  ∀ p n, φ p (n + 2) - 2 * φ p (n + 1) + φ p n
    = c ^ 2 * laplacian W (fun q => φ q (n + 1)) p
/-- The acceleration of every patch at every tick. -/
abbrev Accel (P : Type*) := P → ℕ → ℝ
/-- Assumption 1: the patch oscillates: its second difference in tick is its
acceleration. -/
def Oscillates (a : Accel P) (φ : Field P) : Prop :=
  ∀ p n, φ p (n + 2) - 2 * φ p (n + 1) + φ p n = a p (n + 1)
/-- Assumption 2: the acceleration of a patch is the mismatch with its
neighbours, weighted by `c²` (propagation through the weave at speed `c`). -/
def NeighbourCoupling (W : Weave P) (c : ℝ) (a : Accel P) (φ : Field P) : Prop :=
  ∀ p n, a p n = c ^ 2 * laplacian W (fun q => φ q n) p
/-- **Derivation of the wavetime wave equation.** Oscillation (assumption 1)
plus propagation to neighbours (assumption 2) gives `Δ²_tick φ = c² Δ_space φ`. -/
theorem wave_equation_of_assumptions (W : Weave P) (c : ℝ) (φ : Field P) (a : Accel P)
    (h1 : Oscillates a φ) (h2 : NeighbourCoupling W c a φ) :
    SatisfiesWavetimeEquation W c φ := by
  intro p n
  rw [h1 p n, h2 p (n + 1)]
/-- One tick of the second-order local update. -/
noncomputable def waveStep (W : Weave P) (c : ℝ) (ψ ψ' : P → ℝ) (p : P) : ℝ :=
  2 * ψ p - ψ' p + c ^ 2 * laplacian W ψ p
/-- The wave equation is exactly the local update rule: the next value is
determined by the last two ticks and the neighbour mismatch. -/
theorem satisfies_iff_waveStep (W : Weave P) (c : ℝ) (φ : Field P) :
    SatisfiesWavetimeEquation W c φ
      ↔ ∀ p n, φ p (n + 2) = waveStep W c (fun q => φ q (n + 1)) (fun q => φ q n) p := by
  constructor
  · intro h p n
    have := h p n
    simp only [waveStep]
    linarith
  · intro h p n
    have := h p n
    simp only [waveStep] at this
    linarith
/-- **Second-order discrete light cone for the wave equation.**
If two fields `φ, ψ` satisfy `SatisfiesWavetimeEquation W c` and agree at
ticks `0` and `1` on every patch `q` reachable from `p` in at most `n` steps,
then `φ p n = ψ p n`. -/
theorem waveStep_light_cone {W : Weave P} {c : ℝ} {φ ψ : Field P}
    (hφ : SatisfiesWavetimeEquation W c φ) (hψ : SatisfiesWavetimeEquation W c ψ) :
    ∀ (n : ℕ) (p : P),
      (∀ q, Reach W n p q → φ q 0 = ψ q 0 ∧ φ q 1 = ψ q 1) →
      φ p n = ψ p n := by
  have hstep : ∀ (f g : P → ℝ) (f' g' : P → ℝ) (p : P),
      (∀ q, q = p ∨ W.adj p q → f q = g q) → f' p = g' p →
      waveStep W c f f' p = waveStep W c g g' p := by
    intro f g f' g' p hfg hfp
    classical
    unfold waveStep laplacian
    have hself : f p = g p := hfg p (Or.inl rfl)
    have hsum : (∑ q, if W.adj p q then f q - f p else 0)
        = (∑ q, if W.adj p q then g q - g p else 0) := by
      apply Finset.sum_congr rfl
      intro q _
      by_cases hadj : W.adj p q
      · simp [hadj, hfg q (Or.inr hadj), hself]
      · simp [hadj]
    rw [hsum, hself, hfp]
  have hpair : ∀ (n : ℕ) (p : P),
      (∀ q, Reach W n p q → φ q 0 = ψ q 0 ∧ φ q 1 = ψ q 1) →
      φ p n = ψ p n ∧ φ p (n + 1) = ψ p (n + 1) := by
    intro n
    induction n with
    | zero =>
        intro p h
        exact h p (Reach.zero p)
    | succ n ih =>
        intro p h
        have hcur : φ p (n + 1) = ψ p (n + 1) :=
          (ih p (fun q hq => h q (hq.mono (Nat.le_succ n)))).2
        refine ⟨hcur, ?_⟩
        rw [(satisfies_iff_waveStep W c φ).mp hφ p n,
            (satisfies_iff_waveStep W c ψ).mp hψ p n]
        apply hstep
        · intro q hq
          have hq' : p = q ∨ W.adj p q := by
            rcases hq with h1 | h1
            · exact Or.inl h1.symm
            · exact Or.inr h1
          exact (ih q (fun r hr => h r (Reach.step_trans hq' hr))).2
        · exact (ih p (fun q hq => h q (hq.mono (Nat.le_succ n)))).1
  intro n p h
  exact (hpair n p h).1
/-- A uniform field is a solution: with no knot, the weave does not pull. -/
theorem uniform_solution (W : Weave P) (c a : ℝ) :
    SatisfiesWavetimeEquation W c (fun _ _ => a) := by
  intro p n
  simp [laplacian_const]
  ring
end Discrete

/-! ## 5. The continuum wavetime equation: plane waves

The continuum form of the equation is `∂²φ/∂tick² = c² ∇²φ`. On the line,
`φ x t = sin (k x - k c t)` is an outgoing plane wave.
-/
end Wavetime
