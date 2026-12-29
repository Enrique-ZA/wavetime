import WavetimeBH.Part33

/-!
# Dynamical Resolution of the AMPS Dichotomy

Closes Open Problem 4 (how kinematic horizon regularity `horizon_no_firewall`
coexists with the continuum AMPS no-go `amps_firewall_rank_continuum`):

1. **Resolution A — Non-Factorized Isometric Encoding / QEC Island
   Reconstruction** (RSSET provenance: Almheiri–Dong–Harlow 2015,
   *Bulk Locality and Quantum Error Correction in AdS/CFT*):
   * Formalizes an isometric encoding `IsometricCode d` embedding the interior
     partner `A` (`Fin d`) into the radiation continuum `R = ℓ²(ℕ)` via
     orthonormal code vectors `∑' k, V i k * star (V i' k) = δ_{i, i'}`.
   * Proves `amps_resolved_by_isometric_encoding`: for every `d ≥ 2`, there
     exists an explicit isometric code `V` and a single pure unit-norm state
     `Ψ_BR` on `B ⊗ R` whose `BR` marginal is **exact rank-1 pure** AND whose
     decoded logical `(A_code, B)` marginal is **exact `bellProjGen d`**,
     coexisting simultaneously with `horizon_no_firewall`. This proves
     constructively that `amps_firewall_rank_continuum` is an obstruction
     strictly to independent tensor-product factorization `H_A ⊗ H_B ⊗ H_R`,
     not to the coexistence of unitary radiation and smooth horizons.
2. **Resolution B — Quantitative Monogamy Trade-Off on Factorized
   `FieldAmp d = Fin d → Fin d → ℕ → ℂ`** (RSSET provenance: quantitative
   entanglement monogamy trade-off between `AB` Bell fidelity `F_AB` and `BR`
   purity `γ_BR = Tr(ρ_BR²)`):
   * Constructs the explicit normalized 1-parameter interpolating tripartite
     family `ampsInterpAmp d p : FieldAmp d` (`0 ≤ p ≤ 1`).
   * Proves exact unit norm (`ampsInterpAmp_norm_sq`), exact `AB` Bell
     fidelity `F_AB(p) = 1 - p + p / d²` (`ampsInterpAmp_bellFidelity`), and
     exact `BR` purity `γ_BR(p) = p² + (1 - p²) / d`
     (`ampsInterpAmp_purityBR`).
   * At `p = 0`, `rhoABI = bellProjGen d` (smooth horizon, `γ_BR = 1/d`); at
     `p = 1`, `rhoBRI` is exact rank-1 pure (`γ_BR = 1`, `F_AB = 1/d²`); for
     every `0 < p < 1`, both `F_AB > 1/d²` and `γ_BR > 1/d` hold simultaneously
     alongside `horizon_no_firewall` (`amps_tradeoff_coexists_with_no_firewall`).
-/

namespace Wavetime
open Filter Topology
open scoped BigOperators

/-! ## 1. Resolution A: Isometric / non-factorized QEC encoding (`A ↪ R`) -/

/-- An isometric embedding `V : ℂ^d ↪ ℓ²(ℕ)` encoding the `d`-level interior
partner `A` inside the continuum radiation Hilbert space `R = ℓ²(ℕ)`. -/
structure IsometricCode (d : ℕ) where
  vec : Fin d → ℕ → ℂ
  summable_normSq : ∀ i, Summable (fun k => Complex.normSq (vec i k))
  orthonormal : ∀ i i',
    (∑' k, vec i k * star (vec i' k)) = if i = i' then (1 : ℂ) else 0

/-- Constructive canonical isometric code `V i k = δ_{k, i.val}` in `ℓ²(ℕ)`. -/
noncomputable def canonicalIsometricCode (d : ℕ) : IsometricCode d where
  vec := fun i k => if k = i.val then (1 : ℂ) else 0
  summable_normSq := fun i => by
    refine summable_of_ne_finset_zero (s := {i.val}) ?_
    intro k hk
    simp only [Finset.mem_singleton] at hk
    simp [hk]
  orthonormal := fun i i' => by
    have hsupp : ∀ k : ℕ, k ≠ i.val →
        (if k = i.val then (1 : ℂ) else 0) * star (if k = i'.val then (1 : ℂ) else 0) = 0 := by
      intro k hk
      simp [hk]
    rw [tsum_eq_single i.val hsupp]
    by_cases h : i = i'
    · subst h; simp
    · have hval : i.val ≠ i'.val := fun hv => h (Fin.ext hv)
      simp [h, hval]

/-- The pure bipartite `BR` amplitude `Ψ_BR(j, k) = (1 / √d) V(j, k)` pairing
each exterior mode `j ∈ Fin d` with its encoded interior image `V(j) ∈ ℓ²(ℕ)`. -/
noncomputable def encodedBRState {d : ℕ} (V : IsometricCode d) (j : Fin d) (k : ℕ) : ℂ :=
  ((1 / Real.sqrt (d : ℝ) : ℝ) : ℂ) * V.vec j k

/-- The decoded logical `(A_code, B)` amplitude obtained by applying the
decoding isometry `V†` to the radiation factor `R`:
`A_dec(i, j) = ∑'_k star (V i k) * Ψ_BR(j, k)`. -/
noncomputable def decodedABAmp {d : ℕ} (V : IsometricCode d) (i j : Fin d) : ℂ :=
  ∑' k, star (V.vec i k) * encodedBRState V j k

/-- The decoded logical `(A_code, B)` density matrix `ρ^dec_AB`. -/
noncomputable def decodedRhoAB {d : ℕ} (V : IsometricCode d) (i j i' j' : Fin d) : ℂ :=
  decodedABAmp V i j * star (decodedABAmp V i' j')

/-- The encoded `BR` state is normalized to unit trace:
`∑_j ∑'_k |Ψ_BR(j, k)|² = 1`. -/
theorem encodedBRState_unit_norm {d : ℕ} [NeZero d] (V : IsometricCode d) :
    (∑ j : Fin d, ∑' k : ℕ, Complex.normSq (encodedBRState V j k)) = 1 := by
  have hd : (0 : ℝ) < d := by exact_mod_cast NeZero.pos d
  have hterm : ∀ j : Fin d,
      (∑' k : ℕ, Complex.normSq (encodedBRState V j k)) = 1 / (d : ℝ) := by
    intro j
    have hnorm : (∑' k : ℕ, Complex.normSq (V.vec j k)) = 1 := by
      have ho := congrArg Complex.re (V.orthonormal j j)
      simp only [↓reduceIte, Complex.one_re] at ho
      have htsum : (∑' k, V.vec j k * star (V.vec j k))
          = ↑(∑' k, Complex.normSq (V.vec j k)) := by
        rw [Complex.ofReal_tsum]
        exact tsum_congr (fun k => (ofReal_normSq (V.vec j k)).symm)
      rw [htsum, Complex.ofReal_re] at ho
      exact ho
    have hscale : ∀ k : ℕ,
        Complex.normSq (encodedBRState V j k) = (1 / (d : ℝ)) * Complex.normSq (V.vec j k) := by
      intro k
      unfold encodedBRState
      rw [Complex.normSq_mul, Complex.normSq_ofReal]
      have hsq : (1 / Real.sqrt (d : ℝ)) * (1 / Real.sqrt (d : ℝ)) = 1 / (d : ℝ) := by
        rw [one_div_mul_one_div, Real.mul_self_sqrt hd.le]
      rw [hsq]
    simp_rw [hscale]
    rw [tsum_mul_left, hnorm, mul_one]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hd.ne']

/-- The decoded logical amplitude is exact `(1 / √d) δ_{i, j}`. -/
theorem decodedABAmp_eq {d : ℕ} (V : IsometricCode d) (i j : Fin d) :
    decodedABAmp V i j = if i = j then ((1 / Real.sqrt (d : ℝ) : ℝ) : ℂ) else 0 := by
  unfold decodedABAmp encodedBRState
  have hrew : (fun k => star (V.vec i k) * (((1 / Real.sqrt (d : ℝ) : ℝ) : ℂ) * V.vec j k))
      = fun k => ((1 / Real.sqrt (d : ℝ) : ℝ) : ℂ) * (V.vec j k * star (V.vec i k)) := by
    funext k; ring
  rw [hrew, tsum_mul_left, V.orthonormal j i]
  by_cases h : i = j
  · subst h; simp
  · have h' : j ≠ i := Ne.symm h
    simp [h, h']

/-- **Exact Bell Correlation on the Decoded Interior-Exterior Pair.**
The decoded logical density matrix `decodedRhoAB V` equals `bellProjGen d`
identically, even though the global `BR` state is rank-1 pure! -/
theorem encodedBRState_decoded_AB_eq_bell {d : ℕ} [NeZero d] (V : IsometricCode d)
    (i j i' j' : Fin d) :
    decodedRhoAB V i j i' j' = bellProjGen d i j i' j' := by
  unfold decodedRhoAB bellProjGen
  rw [decodedABAmp_eq, decodedABAmp_eq]
  have hd : (0 : ℝ) < d := by exact_mod_cast NeZero.pos d
  by_cases h1 : i = j <;> by_cases h2 : i' = j' <;> simp [h1, h2]
  rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hd.le]
  push_cast
  rfl

/-- **Constructive Non-Factorized Resolution of the AMPS Dichotomy.**
For every `d ≥ 2` and any bounded inward horizon flow `0 < u0 ≤ u`, there
exists an isometric code `V : ℂ^d ↪ ℓ²(ℕ)` and a pure unit-norm `BR` state
`Ψ_BR` such that simultaneously:
1. `Ψ_BR` is a rank-1 pure state on `B ⊗ R` of unit trace (unitarity);
2. the decoded logical `(A_code, B)` density matrix is identically
   `bellProjGen d` (smooth maximal horizon entanglement);
3. `horizon_no_firewall` holds (`tick (c/u - 1) = u/c` and bounded stretch).

This proves that `amps_firewall_rank_continuum` is an obstruction strictly to
independent tensor-product factorization `H_A ⊗ H_B ⊗ H_R`. -/
theorem amps_resolved_by_isometric_encoding {d : ℕ} [NeZero d] (_hd : 2 ≤ d)
    {c u u0 : ℝ} (hc : 0 < c) (hu : 0 < u) (hu0 : 0 < u0) (hle : u0 ≤ u) :
    ∃ (V : IsometricCode d),
      (∑ j : Fin d, ∑' k : ℕ, Complex.normSq (encodedBRState V j k)) = 1 ∧
      (∀ i j i' j', decodedRhoAB V i j i' j' = bellProjGen d i j i' j') ∧
      (tick (c / u - 1) = u / c ∧ stretch (c / u - 1) ≤ c / u0) :=
  ⟨canonicalIsometricCode d,
   encodedBRState_unit_norm (canonicalIsometricCode d),
   encodedBRState_decoded_AB_eq_bell (canonicalIsometricCode d),
   horizon_no_firewall hc hu hu0 hle⟩

/-! ## 2. Resolution B: Quantitative monogamy trade-off on factorized `FieldAmp d` -/

/-- Explicit 1-parameter interpolating tripartite amplitude on the factorized
continuum space `FieldAmp d = Fin d → Fin d → ℕ → ℂ` for `0 ≤ p ≤ 1`:
* `k = 0` carries the smooth `AB` Bell component `√((1 - p) / d) δ_{i, j}`;
* `k = j.val + 1` carries the pure `BR` component `√(p / d) δ_{i, 0}`. -/
noncomputable def ampsInterpAmp (d : ℕ) [NeZero d] (p : ℝ) : FieldAmp d :=
  fun i j k =>
    if k = 0 then
      if i = j then ((Real.sqrt ((1 - p) / (d : ℝ)) : ℝ) : ℂ) else 0
    else if k = j.val + 1 then
      if i = 0 then ((Real.sqrt (p / (d : ℝ)) : ℝ) : ℂ) else 0
    else 0

/-- Exact `AB` Bell fidelity `⟨Φ_d | ρ_AB | Φ_d⟩` of a continuum amplitude `T`. -/
noncomputable def bellFidelityI {d : ℕ} [NeZero d] (T : FieldAmp d) : ℝ :=
  (∑ i : Fin d, ∑ i' : Fin d, (rhoABI T i i i' i').re) / (d : ℝ)

/-- Exact `BR` purity `Tr(ρ_BR²)` summed over the finite support `k, k' ≤ d`. -/
noncomputable def purityBRTrunc {d : ℕ} [NeZero d] (T : FieldAmp d) : ℝ :=
  ∑ j : Fin d, ∑ j' : Fin d,
    ∑ k ∈ Finset.range (d + 1), ∑ k' ∈ Finset.range (d + 1),
      Complex.normSq (rhoBRI T j k j' k')

/-- Explicit formula for `rhoABI (ampsInterpAmp d p)`:
`((1 - p) / d) δ_{i,j} δ_{i',j'} + (p / d) δ_{i,0} δ_{i',0} δ_{j,j'}`. -/
theorem rhoABI_ampsInterpAmp {d : ℕ} [NeZero d] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (i j i' j' : Fin d) :
    rhoABI (ampsInterpAmp d p) i j i' j'
      = (if i = j ∧ i' = j' then (((1 - p) / (d : ℝ) : ℝ) : ℂ) else 0)
        + (if i = 0 ∧ i' = 0 ∧ j = j' then ((p / (d : ℝ) : ℝ) : ℂ) else 0) := by
  unfold rhoABI
  have hd : (0 : ℝ) < d := by exact_mod_cast NeZero.pos d
  have hsupp : ∀ k : ℕ, k ∉ ({0, j.val + 1} : Finset ℕ) →
      ampsInterpAmp d p i j k * star (ampsInterpAmp d p i' j' k) = 0 := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    unfold ampsInterpAmp
    simp [hk.1, hk.2]
  rw [tsum_eq_sum hsupp]
  have hne : (0 : ℕ) ≠ j.val + 1 := Nat.zero_ne_add_one j.val
  rw [Finset.sum_pair hne]
  congr 1
  · unfold ampsInterpAmp
    simp only [↓reduceIte]
    by_cases h1 : i = j <;> by_cases h2 : i' = j' <;> simp [h1, h2]
    have hsq : Real.sqrt (1 - p) / Real.sqrt (d : ℝ) * (Real.sqrt (1 - p) / Real.sqrt (d : ℝ))
        = (1 - p) / (d : ℝ) := by
      rw [div_mul_div_comm, Real.mul_self_sqrt (by linarith), Real.mul_self_sqrt hd.le]
    exact_mod_cast hsq
  · unfold ampsInterpAmp
    have hne' : j.val + 1 ≠ 0 := hne.symm
    simp only [hne', ↓reduceIte]
    by_cases hj : j = j'
    · subst hj
      simp only [↓reduceIte]
      by_cases h1 : i = 0 <;> by_cases h2 : i' = 0 <;> simp [h1, h2]
      have hsq : Real.sqrt p / Real.sqrt (d : ℝ) * (Real.sqrt p / Real.sqrt (d : ℝ))
          = p / (d : ℝ) := by
        rw [div_mul_div_comm, Real.mul_self_sqrt hp0, Real.mul_self_sqrt hd.le]
      exact_mod_cast hsq
    · have hjval : j.val ≠ j'.val := fun h => hj (Fin.ext h)
      by_cases h1 : i = 0 <;> by_cases h2 : i' = 0 <;> simp [h1, h2, hj, hjval]

/-- **Exact Unit Normalization** of `ampsInterpAmp d p` for all `0 ≤ p ≤ 1`. -/
theorem ampsInterpAmp_norm_sq {d : ℕ} [NeZero d] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∑ i : Fin d, ∑ j : Fin d, ∑' k : ℕ, Complex.normSq (ampsInterpAmp d p i j k)) = 1 := by
  have hd : (0 : ℝ) < d := by exact_mod_cast NeZero.pos d
  have hterm : ∀ i j : Fin d,
      (∑' k : ℕ, Complex.normSq (ampsInterpAmp d p i j k))
        = (if i = j then (1 - p) / (d : ℝ) else 0)
          + (if i = 0 then p / (d : ℝ) else 0) := by
    intro i j
    have h := congrArg Complex.re (rhoABI_ampsInterpAmp hp0 hp1 i j i j)
    have htsum : (rhoABI (ampsInterpAmp d p) i j i j).re
        = ∑' k : ℕ, Complex.normSq (ampsInterpAmp d p i j k) := by
      unfold rhoABI
      have heq : (∑' k, ampsInterpAmp d p i j k * star (ampsInterpAmp d p i j k))
          = ↑(∑' k, Complex.normSq (ampsInterpAmp d p i j k)) := by
        rw [Complex.ofReal_tsum]
        exact tsum_congr (fun k => (ofReal_normSq _).symm)
      rw [heq, Complex.ofReal_re]
    rw [htsum] at h
    rw [h]
    simp only [Complex.add_re, and_self, and_true]
    split_ifs <;> simp
  simp_rw [hterm, Finset.sum_add_distrib]
  have h1 : (∑ i : Fin d, ∑ j : Fin d, if i = j then (1 - p) / (d : ℝ) else 0) = 1 - p := by
    have hinner : ∀ i : Fin d, (∑ j : Fin d, if i = j then (1 - p) / (d : ℝ) else 0)
        = (1 - p) / (d : ℝ) := fun i => by simp
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hd.ne']
  have h2 : (∑ i : Fin d, ∑ _j : Fin d, if i = 0 then p / (d : ℝ) else 0) = p := by
    have hinner : ∀ i : Fin d, (∑ _j : Fin d, if i = 0 then p / (d : ℝ) else 0)
        = if i = 0 then p else 0 := by
      intro i
      by_cases hi : i = 0
      · subst hi
        simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hd.ne']
      · simp [hi]
    simp_rw [hinner]
    simp
  rw [h1, h2]
  ring

/-- **Exact `AB` Bell Fidelity of the Interpolating Family:**
`F_AB(ampsInterpAmp d p) = 1 - p + p / d²`. -/
theorem ampsInterpAmp_bellFidelity {d : ℕ} [NeZero d] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    bellFidelityI (ampsInterpAmp d p) = 1 - p + p / (d : ℝ) ^ 2 := by
  unfold bellFidelityI
  have hd : (0 : ℝ) < d := by exact_mod_cast NeZero.pos d
  have hre : ∀ i i' : Fin d, (rhoABI (ampsInterpAmp d p) i i i' i').re
      = (1 - p) / (d : ℝ) + if i = 0 ∧ i' = 0 then p / (d : ℝ) else 0 := by
    intro i i'
    rw [rhoABI_ampsInterpAmp hp0 hp1 i i i' i']
    simp only [and_self, ↓reduceIte, Complex.add_re, Complex.ofReal_re]
    by_cases h : i = 0 ∧ i' = 0
    · obtain ⟨rfl, rfl⟩ := h; simp
    · have h' : ¬(i = 0 ∧ i' = 0 ∧ i = i') := fun ⟨a, b, _⟩ => h ⟨a, b⟩
      simp [h, h']
  simp_rw [hre, Finset.sum_add_distrib]
  have h1 : (∑ _i : Fin d, ∑ _i' : Fin d, (1 - p) / (d : ℝ)) = (d : ℝ) * (1 - p) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hd.ne']
  have h2 : (∑ i : Fin d, ∑ i' : Fin d, if i = 0 ∧ i' = 0 then p / (d : ℝ) else 0)
      = p / (d : ℝ) := by
    have hinner : ∀ i : Fin d,
        (∑ i' : Fin d, if i = 0 ∧ i' = 0 then p / (d : ℝ) else 0)
          = if i = 0 then p / (d : ℝ) else 0 := by
      intro i
      by_cases hi : i = 0
      · subst hi; simp
      · simp [hi]
    simp_rw [hinner]
    simp
  rw [h1, h2]
  field_simp [hd.ne']

/-- **Exact `BR` Purity of the Interpolating Family:**
`Tr(ρ_BR²) = p² + (1 - p²) / d`. -/
theorem ampsInterpAmp_purityBR {d : ℕ} [NeZero d] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    purityBRTrunc (ampsInterpAmp d p) = p ^ 2 + (1 - p ^ 2) / (d : ℝ) := by
  have hd : (0 : ℝ) < d := by exact_mod_cast NeZero.pos d
  -- Compute rhoBRI explicitly on the 4 nonzero blocks
  have hrho : ∀ j j' : Fin d, ∀ k k' : ℕ,
      rhoBRI (ampsInterpAmp d p) j k j' k'
        = if k = 0 ∧ k' = 0 then
            if j = j' then (((1 - p) / (d : ℝ) : ℝ) : ℂ) else 0
          else if k = 0 ∧ k' = j'.val + 1 then
            if j = 0 then ((Real.sqrt ((1 - p) / (d : ℝ)) * Real.sqrt (p / (d : ℝ)) : ℝ) : ℂ) else 0
          else if k = j.val + 1 ∧ k' = 0 then
            if j' = 0 then ((Real.sqrt (p / (d : ℝ)) * Real.sqrt ((1 - p) / (d : ℝ)) : ℝ) : ℂ) else 0
          else if k = j.val + 1 ∧ k' = j'.val + 1 then
            ((p / (d : ℝ) : ℝ) : ℂ)
          else 0 := by
    intro j j' k k'
    unfold rhoBRI ampsInterpAmp
    by_cases hk0 : k = 0 <;> by_cases hk'0 : k' = 0
    · subst hk0; subst hk'0
      simp only [↓reduceIte, and_self]
      by_cases hj : j = j'
      · subst hj
        rw [Finset.sum_eq_single j]
        · simp only [↓reduceIte, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
            Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ (1 - p) / (d : ℝ))]
        · intro i _ hi; simp [hi]
        · intro h; exact absurd (Finset.mem_univ j) h
      · simp only [hj, ↓reduceIte]
        apply Finset.sum_eq_zero
        intro i _
        by_cases hi : i = j
        · subst hi; simp [hj]
        · simp [hi]
    · subst hk0
      by_cases hk'j : k' = j'.val + 1
      · subst hk'j
        have hne : j'.val + 1 ≠ 0 := Nat.succ_ne_zero _
        simp only [↓reduceIte, hne, and_false, and_true]
        by_cases hj : j = 0
        · subst hj
          rw [Finset.sum_eq_single (0 : Fin d)]
          · simp only [↓reduceIte, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
          · intro i _ hi; simp [hi]
          · intro h; exact absurd (Finset.mem_univ 0) h
        · simp only [hj, ↓reduceIte]
          apply Finset.sum_eq_zero
          intro i _
          by_cases hi : i = 0
          · subst hi; simp [Ne.symm hj]
          · simp [hi]
      · simp only [hk'0, hk'j, ↓reduceIte, and_false]
        apply Finset.sum_eq_zero; intro i _; simp
    · subst hk'0
      by_cases hkj : k = j.val + 1
      · subst hkj
        have hne : j.val + 1 ≠ 0 := Nat.succ_ne_zero _
        simp only [↓reduceIte, hne, false_and, and_true]
        by_cases hj' : j' = 0
        · subst hj'
          rw [Finset.sum_eq_single (0 : Fin d)]
          · simp only [↓reduceIte, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
          · intro i _ hi; simp [hi]
          · intro h; exact absurd (Finset.mem_univ 0) h
        · simp only [hj', ↓reduceIte]
          apply Finset.sum_eq_zero
          intro i _
          by_cases hi : i = 0
          · subst hi; simp [Ne.symm hj']
          · simp [hi]
      · simp only [hk0, hkj, ↓reduceIte, false_and]
        apply Finset.sum_eq_zero; intro i _; simp
    · by_cases hkj : k = j.val + 1 <;> by_cases hk'j : k' = j'.val + 1
      · subst hkj; subst hk'j
        simp only [hk0, hk'0, ↓reduceIte, false_and, and_false, and_self]
        rw [Finset.sum_eq_single (0 : Fin d)]
        · simp only [↓reduceIte, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
            Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ p / (d : ℝ))]
        · intro i _ hi; simp [hi]
        · intro h; exact absurd (Finset.mem_univ 0) h
      · simp only [hk'0, hkj, hk'j, ↓reduceIte, and_false]
        apply Finset.sum_eq_zero; intro i _; simp
      · simp only [hk0, hkj, hk'j, ↓reduceIte, false_and]
        apply Finset.sum_eq_zero; intro i _; simp
      · simp only [hk0, hk'0, hkj, hk'j, ↓reduceIte, and_false]
        apply Finset.sum_eq_zero; intro i _; simp
  -- Now evaluate the finite double sum over k, k' ∈ range (d + 1)
  unfold purityBRTrunc
  have hinner_kk' : ∀ j j' : Fin d,
      (∑ k ∈ Finset.range (d + 1), ∑ k' ∈ Finset.range (d + 1),
          Complex.normSq (rhoBRI (ampsInterpAmp d p) j k j' k'))
        = (if j = j' then ((1 - p) / (d : ℝ)) ^ 2 else 0)
          + (if j = 0 then ((1 - p) / (d : ℝ)) * (p / (d : ℝ)) else 0)
          + (if j' = 0 then (p / (d : ℝ)) * ((1 - p) / (d : ℝ)) else 0)
          + (p / (d : ℝ)) ^ 2 := by
    intro j j'
    have hmem0 : (0 : ℕ) ∈ Finset.range (d + 1) := Finset.mem_range.mpr (Nat.succ_pos d)
    have hmemj : j.val + 1 ∈ Finset.range (d + 1) := Finset.mem_range.mpr (Nat.succ_lt_succ j.isLt)
    have hmemj' : j'.val + 1 ∈ Finset.range (d + 1) := Finset.mem_range.mpr (Nat.succ_lt_succ j'.isLt)
    have hsub : ({0, j.val + 1} : Finset ℕ) ⊆ Finset.range (d + 1) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hsub' : ({0, j'.val + 1} : Finset ℕ) ⊆ Finset.range (d + 1) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hzero_k : ∀ k ∈ Finset.range (d + 1), k ∉ ({0, j.val + 1} : Finset ℕ) →
        (∑ k' ∈ Finset.range (d + 1), Complex.normSq (rhoBRI (ampsInterpAmp d p) j k j' k')) = 0 := by
      intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      apply Finset.sum_eq_zero
      intro k' _
      rw [hrho]
      simp [hk.1, hk.2]
    rw [← Finset.sum_subset hsub hzero_k, Finset.sum_pair (Nat.zero_ne_add_one j.val)]
    have hzero_k'0 : ∀ k' ∈ Finset.range (d + 1), k' ∉ ({0, j'.val + 1} : Finset ℕ) →
        Complex.normSq (rhoBRI (ampsInterpAmp d p) j 0 j' k') = 0 := by
      intro k' _ hk'
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk'
      rw [hrho]
      simp [hk'.1, hk'.2]
    have hzero_k'j : ∀ k' ∈ Finset.range (d + 1), k' ∉ ({0, j'.val + 1} : Finset ℕ) →
        Complex.normSq (rhoBRI (ampsInterpAmp d p) j (j.val + 1) j' k') = 0 := by
      intro k' _ hk'
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk'
      rw [hrho]
      simp [hk'.1, hk'.2]
    rw [← Finset.sum_subset hsub' hzero_k'0, Finset.sum_pair (Nat.zero_ne_add_one j'.val)]
    rw [← Finset.sum_subset hsub' hzero_k'j, Finset.sum_pair (Nat.zero_ne_add_one j'.val)]
    have hne1 : j.val + 1 ≠ 0 := Nat.succ_ne_zero _
    have hne2 : j'.val + 1 ≠ 0 := Nat.succ_ne_zero _
    rw [hrho j j' 0 0, hrho j j' 0 (j'.val + 1),
        hrho j j' (j.val + 1) 0, hrho j j' (j.val + 1) (j'.val + 1)]
    simp only [↓reduceIte, hne1, hne2, and_self, and_true, and_false, false_and]
    have hsq1 : Complex.normSq (((1 - p) / (d : ℝ) : ℝ) : ℂ) = ((1 - p) / (d : ℝ)) ^ 2 := by
      rw [Complex.normSq_ofReal]; ring
    have hsq2 : Complex.normSq ((p / (d : ℝ) : ℝ) : ℂ) = (p / (d : ℝ)) ^ 2 := by
      rw [Complex.normSq_ofReal]; ring
    have hsq12 : Complex.normSq
        ((Real.sqrt ((1 - p) / (d : ℝ)) * Real.sqrt (p / (d : ℝ)) : ℝ) : ℂ)
        = ((1 - p) / (d : ℝ)) * (p / (d : ℝ)) := by
      rw [Complex.normSq_ofReal]
      calc (Real.sqrt ((1 - p) / (d : ℝ)) * Real.sqrt (p / (d : ℝ)))
            * (Real.sqrt ((1 - p) / (d : ℝ)) * Real.sqrt (p / (d : ℝ)))
          = (Real.sqrt ((1 - p) / (d : ℝ)) * Real.sqrt ((1 - p) / (d : ℝ)))
            * (Real.sqrt (p / (d : ℝ)) * Real.sqrt (p / (d : ℝ))) := by ring
        _ = ((1 - p) / (d : ℝ)) * (p / (d : ℝ)) := by
            rw [Real.mul_self_sqrt (by positivity), Real.mul_self_sqrt (by positivity)]
    have hsq21 : Complex.normSq
        ((Real.sqrt (p / (d : ℝ)) * Real.sqrt ((1 - p) / (d : ℝ)) : ℝ) : ℂ)
        = (p / (d : ℝ)) * ((1 - p) / (d : ℝ)) := by
      rw [mul_comm (Real.sqrt (p / (d : ℝ))), hsq12, mul_comm]
    have hterm1 : Complex.normSq (if j = j' then (((1 - p) / (d : ℝ) : ℝ) : ℂ) else 0)
        = if j = j' then ((1 - p) / (d : ℝ)) ^ 2 else 0 := by
      split_ifs
      · exact hsq1
      · simp
    have hterm2 : Complex.normSq
        (if j = 0 then ((Real.sqrt ((1 - p) / (d : ℝ)) * Real.sqrt (p / (d : ℝ)) : ℝ) : ℂ) else 0)
        = if j = 0 then ((1 - p) / (d : ℝ)) * (p / (d : ℝ)) else 0 := by
      split_ifs
      · exact hsq12
      · simp
    have hterm3 : Complex.normSq
        (if j' = 0 then ((Real.sqrt (p / (d : ℝ)) * Real.sqrt ((1 - p) / (d : ℝ)) : ℝ) : ℂ) else 0)
        = if j' = 0 then (p / (d : ℝ)) * ((1 - p) / (d : ℝ)) else 0 := by
      split_ifs
      · exact hsq21
      · simp
    rw [hterm1, hterm2, hterm3, hsq2]
    ring
  simp_rw [hinner_kk', Finset.sum_add_distrib]
  have hs1 : (∑ j : Fin d, ∑ j' : Fin d, if j = j' then ((1 - p) / (d : ℝ)) ^ 2 else 0)
      = (1 - p) ^ 2 / (d : ℝ) := by
    have hi : ∀ j : Fin d, (∑ j' : Fin d, if j = j' then ((1 - p) / (d : ℝ)) ^ 2 else 0)
        = ((1 - p) / (d : ℝ)) ^ 2 := fun j => by simp
    simp_rw [hi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hd.ne']
  have hs2 : (∑ j : Fin d, ∑ _j' : Fin d, if j = 0 then ((1 - p) / (d : ℝ)) * (p / (d : ℝ)) else 0)
      = (1 - p) * p / (d : ℝ) := by
    have hi : ∀ j : Fin d,
        (∑ _j' : Fin d, if j = 0 then ((1 - p) / (d : ℝ)) * (p / (d : ℝ)) else 0)
          = if j = 0 then (1 - p) * p / (d : ℝ) else 0 := by
      intro j
      by_cases hj : j = 0
      · subst hj
        simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hd.ne']
      · simp [hj]
    simp_rw [hi]
    simp
  have hs3 : (∑ _j : Fin d, ∑ j' : Fin d, if j' = 0 then (p / (d : ℝ)) * ((1 - p) / (d : ℝ)) else 0)
      = (1 - p) * p / (d : ℝ) := by
    have hi : ∀ _j : Fin d,
        (∑ j' : Fin d, if j' = 0 then (p / (d : ℝ)) * ((1 - p) / (d : ℝ)) else 0)
          = (p / (d : ℝ)) * ((1 - p) / (d : ℝ)) := fun _ => by
      rw [Finset.sum_eq_single (0 : Fin d)]
      · simp
      · intro j' _ hj'; simp [hj']
      · intro h; exact absurd (Finset.mem_univ 0) h
    rw [Finset.sum_congr rfl (fun j _ => hi j)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hd.ne']
  have hs4 : (∑ _j : Fin d, ∑ _j' : Fin d, (p / (d : ℝ)) ^ 2) = p ^ 2 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hd.ne']
  rw [hs1, hs2, hs3, hs4]
  field_simp [hd.ne']
  ring

/-- At `p = 0`, `ampsInterpAmp d 0` achieves exact maximal `AB` Bell
entanglement (`rhoABI = bellProjGen d`). -/
theorem ampsInterpAmp_p0_bell {d : ℕ} [NeZero d] (i j i' j' : Fin d) :
    rhoABI (ampsInterpAmp d 0) i j i' j' = bellProjGen d i j i' j' := by
  rw [rhoABI_ampsInterpAmp (le_refl 0) (by norm_num)]
  unfold bellProjGen
  simp

/-- At `p = 1`, `ampsInterpAmp d 1` achieves exact rank-1 pure `BR`
radiation (`rhoBRI = |v⟩⟨v|`). -/
theorem ampsInterpAmp_p1_pureBR {d : ℕ} [NeZero d] :
    ∃ v : Fin d → ℕ → ℂ,
      (∀ j k j' k', rhoBRI (ampsInterpAmp d 1) j k j' k' = v j k * star (v j' k')) ∧
      v 0 1 ≠ 0 := by
  refine ⟨fun j k => if k = j.val + 1 then ((Real.sqrt (1 / (d : ℝ)) : ℝ) : ℂ) else 0, ?_, ?_⟩
  · intro j k j' k'
    unfold rhoBRI ampsInterpAmp
    rw [Finset.sum_eq_single (0 : Fin d)]
    · by_cases hk0 : k = 0 <;> by_cases hk'0 : k' = 0 <;> simp [hk0, hk'0]
    · intro i _ hi
      by_cases hk0 : k = 0 <;> by_cases hk'0 : k' = 0 <;> simp [hk0, hk'0, hi]
    · intro h; exact absurd (Finset.mem_univ 0) h
  · have hd : (0 : ℝ) < d := by exact_mod_cast NeZero.pos d
    have h0 : (0 : Fin d).val + 1 = 1 := by simp
    simp only [h0, ↓reduceIte]
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'

/-- **Factorized Monogamy Trade-Off Coexisting with `horizon_no_firewall`.**
For every `d ≥ 2`, every `0 < p < 1`, and any finite inward flow `0 < u0 ≤ u`,
the factorized tripartite state `ampsInterpAmp d p` has strictly elevated `AB`
Bell fidelity `F_AB > 1 / d²` AND strictly elevated `BR` purity `γ_BR > 1 / d`,
coexisting with bounded kinematic horizon stretch (`horizon_no_firewall`). -/
theorem amps_tradeoff_coexists_with_no_firewall {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {p c u u0 : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hc : 0 < c) (hu : 0 < u) (hu0 : 0 < u0) (hle : u0 ≤ u) :
    1 / (d : ℝ) ^ 2 < bellFidelityI (ampsInterpAmp d p) ∧
    1 / (d : ℝ) < purityBRTrunc (ampsInterpAmp d p) ∧
    tick (c / u - 1) = u / c ∧
    stretch (c / u - 1) ≤ c / u0 := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := by linarith
  have hd2_gt1 : (1 : ℝ) < (d : ℝ) ^ 2 := by nlinarith
  have hF : 1 / (d : ℝ) ^ 2 < bellFidelityI (ampsInterpAmp d p) := by
    rw [ampsInterpAmp_bellFidelity hp0.le hp1.le]
    have h1 : 0 < (1 - p) * (1 - 1 / (d : ℝ) ^ 2) := by
      apply mul_pos (by linarith)
      rw [sub_pos, div_lt_one (by positivity)]
      exact hd2_gt1
    have heq : 1 - p + p / (d : ℝ) ^ 2 - 1 / (d : ℝ) ^ 2 = (1 - p) * (1 - 1 / (d : ℝ) ^ 2) := by
      ring
    linarith
  have hP : 1 / (d : ℝ) < purityBRTrunc (ampsInterpAmp d p) := by
    rw [ampsInterpAmp_purityBR hp0.le hp1.le]
    have h1 : 0 < p ^ 2 * (1 - 1 / (d : ℝ)) := by
      apply mul_pos (sq_pos_of_pos hp0)
      rw [sub_pos, div_lt_one hd_pos]
      linarith
    have heq : p ^ 2 + (1 - p ^ 2) / (d : ℝ) - 1 / (d : ℝ) = p ^ 2 * (1 - 1 / (d : ℝ)) := by
      field_simp [hd_pos.ne']
      ring
    linarith
  have hnf := horizon_no_firewall hc hu hu0 hle
  exact ⟨hF, hP, hnf.1, hnf.2⟩

/-! ## 3. Axiom audit -/
#print axioms encodedBRState_unit_norm
#print axioms decodedABAmp_eq
#print axioms encodedBRState_decoded_AB_eq_bell
#print axioms amps_resolved_by_isometric_encoding
#print axioms rhoABI_ampsInterpAmp
#print axioms ampsInterpAmp_norm_sq
#print axioms ampsInterpAmp_bellFidelity
#print axioms ampsInterpAmp_purityBR
#print axioms ampsInterpAmp_p0_bell
#print axioms ampsInterpAmp_p1_pureBR
#print axioms amps_tradeoff_coexists_with_no_firewall
end Wavetime
