/-
Copyright (c) 2026 Truth Vector. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Truth Vector
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic

/-!
# TVE Time Layer 1: Flat-3D PV Phase-Budget Kinematics & Soft Noether Breaking
**File:** `TVE/Time/PhaseBudgetKinematics.lean`
**Framework:** Topological Vacuum Electrodynamics (TVE) — Zero-Axiom Module

## Scope
Establishes the reversible clock-rate kinematics of time in flat 3D Euclidean
space filled with a polarizable vacuum of refractive index `K(r, t) ≥ 1`:

1. **Pythagorean Phase Budget:** Translating a knotted EM soliton at speed `v`
   splits the local light speed `c_loc = c₀ / K` via `v² + v_clock² = c_loc²`,
   yielding the unified proper-time law `dτ/dt = K⁻¹/² √(1 - K² v² / c₀²)`.
2. **Monotonicity & Knot-Unwinding Speed Limit:** `dτ/dt` strictly decreases
   with `K` (gravitational slowing) and `v` (kinematic slowing), vanishing at
   `v = c₀ / K`.
3. **Exact PV Mass-Shell:** Canonical `(H, p)` satisfy `H² K - p² c₀² / K = m₀² c₀⁴`.
4. **Horizonless Exponential Clock:** For `K(u) = exp(2u)`, `dτ/dt = exp(-u) > 0`
   everywhere—no coordinate horizon freeze even at `u = 1/2`.
5. **Soft Noether Breaking:** Explicit `K̇ ≠ 0` gives the dimensionless drift law
   `(1/H)(dH/dt) = -((1 + β_loc²)/2)(K̇/K)` (`2×` radiation-vs.-matter coupling).
-/

set_option linter.style.longLine false

public section

namespace TVE.Time.PhaseBudgetKinematics

open Real

/-! ## Section 0: Core PV Kinematic Definitions -/

/-- Local electromagnetic propagation speed `c_loc = c₀ / K` in a PV medium. -/
@[expose] noncomputable def localLightSpeed (c0 K : ℝ) : ℝ :=
  c0 / K

/-- Dimensionless local velocity fraction `β_loc = K v / c₀`. -/
@[expose] noncomputable def localBeta (c0 K v : ℝ) : ℝ :=
  K * v / c0

/-- Orthogonal internal knot-winding speed `v_clock = (c₀ / K) √(1 - β_loc²)`. -/
@[expose] noncomputable def internalClockSpeed (c0 K v : ℝ) : ℝ :=
  (c0 / K) * Real.sqrt (1 - (K * v / c0) ^ 2)

/-- Unified flat-3D TVE proper-time rate `dτ / dt = K⁻¹/² √(1 - K² v² / c₀²)`. -/
@[expose] noncomputable def properTimeRate (c0 K v : ℝ) : ℝ :=
  (1 / Real.sqrt K) * Real.sqrt (1 - (K * v / c0) ^ 2)

/-- Canonical PV momentum `p = ∂L / ∂v = K^{3/2} m₀ v / √(1 - β_loc²)`. -/
@[expose] noncomputable def pvCanonicalMomentum (m0 c0 K v : ℝ) : ℝ :=
  K * Real.sqrt K * m0 * v / Real.sqrt (1 - (K * v / c0) ^ 2)

/-- Canonical PV Hamiltonian `H = p v - L = m₀ c₀² / (√K √(1 - β_loc²))`. -/
@[expose] noncomputable def pvHamiltonian (m0 c0 K v : ℝ) : ℝ :=
  m0 * c0 ^ 2 / (Real.sqrt K * Real.sqrt (1 - (K * v / c0) ^ 2))

/-- Explicit time-translation Noether drift `dH / dt = -(∂L / ∂K) K̇`. -/
@[expose] noncomputable def pvSoftNoetherDrift (m0 c0 K v Kdot : ℝ) : ℝ :=
  -(m0 * c0 ^ 2 * (1 + (K * v / c0) ^ 2)) /
  (2 * K * Real.sqrt K * Real.sqrt (1 - (K * v / c0) ^ 2)) * Kdot

/-- Puthoff exponential PV refractive index `K(u) = exp(2u)` for `u = GM / (r c₀²)`. -/
@[expose] noncomputable def pvExpRefractiveIndex (u : ℝ) : ℝ :=
  Real.exp (2 * u)

/-! ## Section 1: Pythagorean Phase Budget & Proper-Time Derivation -/

/-- Helper: `0 < 1 - (K v / c₀)²` whenever `c₀ > 0`, `K > 0`, `0 ≤ v`, and `K v < c₀`. -/
theorem one_sub_beta_sq_pos {c0 K v : ℝ}
    (hc : 0 < c0) (hK : 0 < K) (hv : 0 ≤ v) (hlim : K * v < c0) :
    0 < 1 - (K * v / c0) ^ 2 := by
  have hb_nn : 0 ≤ K * v / c0 := div_nonneg (mul_nonneg (le_of_lt hK) hv) (le_of_lt hc)
  have hb_lt : K * v / c0 < 1 := (div_lt_one hc).mpr hlim
  nlinarith

/-- Flat-3D Pythagorean Phase Budget:
    1. `v² + v_clock² = (c₀ / K)²` identically for all subluminal `0 ≤ v < c₀ / K`.
    2. Dividing `v_clock` by the contracted ruler `L_coord = L₀ / √K` and normalizing
       by the asymptotic vacuum clock `c₀ / L₀` recovers `properTimeRate c0 K v`. -/
theorem pythagorean_phase_budget (c0 K v L0 : ℝ)
    (hc : 0 < c0) (hK : 0 < K) (hL : 0 < L0) (hv : 0 ≤ v) (hlim : K * v < c0) :
    v ^ 2 + (internalClockSpeed c0 K v) ^ 2 = (localLightSpeed c0 K) ^ 2 ∧
    (internalClockSpeed c0 K v / (L0 / Real.sqrt K)) / (c0 / L0) =
      properTimeRate c0 K v := by
  have h1b : 0 < 1 - (K * v / c0) ^ 2 := one_sub_beta_sq_pos hc hK hv hlim
  have hsq : Real.sqrt (1 - (K * v / c0) ^ 2) ^ 2 = 1 - (K * v / c0) ^ 2 :=
    Real.sq_sqrt (le_of_lt h1b)
  have hsK_pos : 0 < Real.sqrt K := Real.sqrt_pos.mpr hK
  have hsqK : Real.sqrt K ^ 2 = K := Real.sq_sqrt (le_of_lt hK)
  unfold internalClockSpeed localLightSpeed properTimeRate
  constructor
  · rw [mul_pow, hsq]
    field_simp [ne_of_gt hc, ne_of_gt hK]
    ring
  · have h_sqrt_eq : Real.sqrt K / K = 1 / Real.sqrt K := by
      field_simp [ne_of_gt hK, ne_of_gt hsK_pos]
      linarith [hsqK]
    calc
      ((c0 / K) * Real.sqrt (1 - (K * v / c0) ^ 2) / (L0 / Real.sqrt K)) / (c0 / L0)
        = (Real.sqrt K / K) * Real.sqrt (1 - (K * v / c0) ^ 2) := by
          field_simp [ne_of_gt hc, ne_of_gt hK, ne_of_gt hL, ne_of_gt hsK_pos]
      _ = (1 / Real.sqrt K) * Real.sqrt (1 - (K * v / c0) ^ 2) := by
          rw [h_sqrt_eq]

/-! ## Section 2: Clock Slowing Monotonicity & Knot-Unwinding Speed Limit -/

/-- Unified Clock Slowing & Speed Limit:
    1. Strictly positive internal ticking for `0 ≤ v < c₀ / K`.
    2. Strictly slower clocks at higher vacuum refractive index `K₁ < K₂` (gravity).
    3. Strictly slower clocks at higher translation speed `v₁ < v₂` (kinematics).
    4. Exact knot-unwinding limit: `properTimeRate c0 K (c0 / K) = 0`. -/
theorem proper_time_rate_monotone_and_speed_limit
    (c0 K1 K2 v1 v2 : ℝ)
    (hc : 0 < c0) (hK1 : 0 < K1) (hKlt : K1 < K2)
    (hv1 : 0 ≤ v1) (hvlt : v1 < v2) (hlim2 : K2 * v2 < c0) :
    0 < properTimeRate c0 K1 v1 ∧
    properTimeRate c0 K2 v1 < properTimeRate c0 K1 v1 ∧
    properTimeRate c0 K1 v2 < properTimeRate c0 K1 v1 ∧
    properTimeRate c0 K1 (c0 / K1) = 0 := by
  have hK2 : 0 < K2 := lt_trans hK1 hKlt
  have hv2 : 0 < v2 := lt_of_le_of_lt hv1 hvlt
  have hlim11 : K1 * v1 < c0 := by nlinarith
  have hlim21 : K2 * v1 < c0 := by nlinarith
  have hlim12 : K1 * v2 < c0 := by nlinarith
  have h1b11 : 0 < 1 - (K1 * v1 / c0) ^ 2 := one_sub_beta_sq_pos hc hK1 hv1 hlim11
  have h1b21 : 0 < 1 - (K2 * v1 / c0) ^ 2 := one_sub_beta_sq_pos hc hK2 hv1 hlim21
  have h1b12 : 0 < 1 - (K1 * v2 / c0) ^ 2 := one_sub_beta_sq_pos hc hK1 (le_of_lt hv2) hlim12
  unfold properTimeRate
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact mul_pos (div_pos one_pos (Real.sqrt_pos.mpr hK1)) (Real.sqrt_pos.mpr h1b11)
  · have h_inv : 1 / Real.sqrt K2 < 1 / Real.sqrt K1 := by
      apply div_lt_div_of_pos_left one_pos (Real.sqrt_pos.mpr hK1)
      exact Real.sqrt_lt_sqrt (le_of_lt hK1) hKlt
    have h_rad : Real.sqrt (1 - (K2 * v1 / c0) ^ 2) ≤ Real.sqrt (1 - (K1 * v1 / c0) ^ 2) := by
      apply Real.sqrt_le_sqrt
      have hb_le : K1 * v1 / c0 ≤ K2 * v1 / c0 := by
        apply div_le_div_of_nonneg_right _ (le_of_lt hc)
        nlinarith
      have hb1_nn : 0 ≤ K1 * v1 / c0 := div_nonneg (mul_nonneg (le_of_lt hK1) hv1) (le_of_lt hc)
      nlinarith
    have h_s21 : 0 < Real.sqrt (1 - (K2 * v1 / c0) ^ 2) := Real.sqrt_pos.mpr h1b21
    have h_inv1 : 0 < 1 / Real.sqrt K1 := div_pos one_pos (Real.sqrt_pos.mpr hK1)
    calc
      1 / Real.sqrt K2 * Real.sqrt (1 - (K2 * v1 / c0) ^ 2)
        < 1 / Real.sqrt K1 * Real.sqrt (1 - (K2 * v1 / c0) ^ 2) :=
          mul_lt_mul_of_pos_right h_inv h_s21
      _ ≤ 1 / Real.sqrt K1 * Real.sqrt (1 - (K1 * v1 / c0) ^ 2) :=
          mul_le_mul_of_nonneg_left h_rad (le_of_lt h_inv1)
  · have h_inv1 : 0 < 1 / Real.sqrt K1 := div_pos one_pos (Real.sqrt_pos.mpr hK1)
    apply mul_lt_mul_of_pos_left _ h_inv1
    apply Real.sqrt_lt_sqrt (le_of_lt h1b12)
    have hb_lt : K1 * v1 / c0 < K1 * v2 / c0 := by
      apply div_lt_div_of_pos_right _ hc
      exact mul_lt_mul_of_pos_left hvlt hK1
    have hb1_nn : 0 ≤ K1 * v1 / c0 := div_nonneg (mul_nonneg (le_of_lt hK1) hv1) (le_of_lt hc)
    nlinarith
  · have hcancel : K1 * (c0 / K1) / c0 = 1 := by
      field_simp [ne_of_gt hc, ne_of_gt hK1]
    rw [hcancel]
    norm_num

/-! ## Section 3: Exact Flat-3D PV Mass-Shell Dispersion Relation -/

/-- Exact PV Mass-Shell: canonical `(H, p)` derived from flat-3D phase budgeting
    satisfy the isotropic optical dispersion identity `H² K - p² c₀² / K = m₀² c₀⁴`
    for all `K > 0` and `0 ≤ v < c₀ / K`. -/
theorem pv_exact_dispersion_relation (m0 c0 K v : ℝ)
    (hc : 0 < c0) (hK : 0 < K) (hv : 0 ≤ v) (hlim : K * v < c0) :
    (pvHamiltonian m0 c0 K v) ^ 2 * K -
    (pvCanonicalMomentum m0 c0 K v) ^ 2 * c0 ^ 2 / K =
    m0 ^ 2 * c0 ^ 4 := by
  have h1b : 0 < 1 - (K * v / c0) ^ 2 := one_sub_beta_sq_pos hc hK hv hlim
  have hKv : 0 ≤ K * v := mul_nonneg (le_of_lt hK) hv
  have h_denom : 0 < c0 ^ 2 - K ^ 2 * v ^ 2 := by
    have hprod : 0 < (c0 - K * v) * (c0 + K * v) := mul_pos (by linarith) (by linarith)
    linarith [show (c0 - K * v) * (c0 + K * v) = c0 ^ 2 - K ^ 2 * v ^ 2 by ring]
  have h1b_eq : 1 - (K * v / c0) ^ 2 = (c0 ^ 2 - K ^ 2 * v ^ 2) / c0 ^ 2 := by
    field_simp [ne_of_gt hc]
  unfold pvHamiltonian pvCanonicalMomentum
  set r := Real.sqrt K
  set s := Real.sqrt (1 - (K * v / c0) ^ 2)
  have hsqK : r ^ 2 = K := Real.sq_sqrt (le_of_lt hK)
  have hsqb : s ^ 2 = (c0 ^ 2 - K ^ 2 * v ^ 2) / c0 ^ 2 := by
    rw [Real.sq_sqrt (le_of_lt h1b), h1b_eq]
  simp only [div_pow, mul_pow]
  rw [hsqK, hsqb]
  field_simp [ne_of_gt hc, ne_of_gt hK, ne_of_gt h_denom]

/-! ## Section 4: Horizonless Exponential PV Clock (`K = exp(2u)`) -/

/-- Puthoff Exponential PV Clock (`K(u) = exp(2u)`):
    1. Static proper-time rate equals `exp(-u)` identically.
    2. Strictly positive for all finite gravitational potentials `u` (no horizon
       freeze, including at the Schwarzschild radius `u = 1/2`).
    3. Strictly decreasing with deeper potential `u₁ < u₂`. -/
theorem horizonless_exponential_pv_clock (c0 u1 u2 : ℝ) (_ : 0 < c0) (hlt : u1 < u2) :    properTimeRate c0 (pvExpRefractiveIndex u1) 0 = Real.exp (-u1) ∧
    0 < properTimeRate c0 (pvExpRefractiveIndex u1) 0 ∧
    0 < properTimeRate c0 (pvExpRefractiveIndex (1 / 2)) 0 ∧
    properTimeRate c0 (pvExpRefractiveIndex u2) 0 <
      properTimeRate c0 (pvExpRefractiveIndex u1) 0 := by
  have h_eval : ∀ u : ℝ, properTimeRate c0 (pvExpRefractiveIndex u) 0 = Real.exp (-u) := by
    intro u
    unfold properTimeRate pvExpRefractiveIndex
    have hsq : Real.exp (2 * u) = (Real.exp u) ^ 2 := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    rw [hsq, Real.sqrt_sq (le_of_lt (Real.exp_pos u))]
    simp [Real.exp_neg, one_div]
  rw [h_eval u1, h_eval u2, h_eval (1 / 2)]
  refine ⟨rfl, Real.exp_pos (-u1), Real.exp_pos (-(1 / 2)), ?_⟩
  exact Real.exp_lt_exp.mpr (neg_lt_neg hlt)

/-! ## Section 5: Soft Noether Breaking Law (`K̇ ≠ 0`) -/

/-- Exact Soft Noether Breaking Law:
    1. `(1/H)(dH/dt) = -((1 + β_loc²) / 2) * (K̇ / K)` identically.
    2. Static vacuum (`K̇ = 0`) restores exact Noether conservation (`dH/dt = 0`).
    3. Non-relativistic matter (`v = 0`) couples with factor `-1/2`.
    4. Any relativistic boost (`0 < β_loc < 1`) strictly increases the coupling
       factor inside `(1/2, 1)`, approaching `2×` stronger coupling as `β_loc → 1`. -/
theorem soft_noether_breaking_law (m0 c0 K v Kdot : ℝ)
    (hm : 0 < m0) (hc : 0 < c0) (hK : 0 < K) (hv : 0 ≤ v) (hlim : K * v < c0) :
    pvSoftNoetherDrift m0 c0 K v Kdot / pvHamiltonian m0 c0 K v =
      -((1 + (localBeta c0 K v) ^ 2) / 2) * (Kdot / K) ∧
    pvSoftNoetherDrift m0 c0 K v 0 = 0 ∧
    pvSoftNoetherDrift m0 c0 K 0 Kdot / pvHamiltonian m0 c0 K 0 =
      -(1 / 2 : ℝ) * (Kdot / K) ∧
    (0 < v → (1 / 2 : ℝ) < (1 + (localBeta c0 K v) ^ 2) / 2 ∧
      (1 + (localBeta c0 K v) ^ 2) / 2 < 1) := by
  have h1b : 0 < 1 - (K * v / c0) ^ 2 := one_sub_beta_sq_pos hc hK hv hlim
  have hsK_ne : Real.sqrt K ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hK)
  have hsb_ne : Real.sqrt (1 - (K * v / c0) ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h1b)
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold pvSoftNoetherDrift pvHamiltonian localBeta
    set r := Real.sqrt K
    set s := Real.sqrt (1 - (K * v / c0) ^ 2)
    have hr_ne : r ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hK)
    have hs_ne : s ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h1b)
    field_simp [ne_of_gt hm, ne_of_gt hc, ne_of_gt hK, hr_ne, hs_ne]
  · unfold pvSoftNoetherDrift
    ring
  · unfold pvSoftNoetherDrift pvHamiltonian
    have h0 : (K * 0 / c0) ^ 2 = 0 := by ring
    rw [h0]
    field_simp [ne_of_gt hm, ne_of_gt hc, ne_of_gt hK, hsK_ne]
    ring
  · intro hv_pos
    unfold localBeta
    have hb_pos : 0 < K * v / c0 := div_pos (mul_pos hK hv_pos) hc
    have hb_lt1 : K * v / c0 < 1 := (div_lt_one hc).mpr hlim
    constructor <;> nlinarith

end TVE.Time.PhaseBudgetKinematics
