/-
Copyright (c) 2026 Truth Vector. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Truth Vector
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic
public import TVE.FractalOperator
public import TVE.Time.CobordismUnitarity

/-!
# TVE Time Layer 3: Stinespring Arrow of Time, Inversion Wall & Nonlinear Bridge
**File:** `TVE/Time/ContractiveArrow.lean`
**Framework:** Topological Vacuum Electrodynamics (TVE) — Zero-Axiom Module

## Scope
Derives the macroscopic arrow of time strictly from unitary 3+1D microphysics
via IR–UV projection, closing the link between `CobordismUnitarity` and
`TVE.FractalOperator`:

1. **Stinespring UV Trace-Out (`r = cos²θ`):** Unitary IR–UV mixing yields
   strictly contractive survival `r ∈ (0, 1)`, exact `FractalOperator` resolvent
   `1 / sin²θ`, and positive entropy production `ΔS / k_B = ln(1/r) > 0`.
2. **Contractive Time–Scale Duality & Dual Inversion Wall:** Forward `r^N`
   decays while backward `(1/r)^N` diverges; for any `η_floor > 0` and
   `C_up > 0`, a finite horizon `N` exists where `C_up ≤ (1/r)^N η_floor`.
3. **Coherence-Checkpoint Theorem ("Back to `t₀`, No Further"):** Holding Dial 1
   (`θ = 0`, zero UV leakage) and Dial 2 (`E · B = 0`, zero 4D surgery) preserves
   exact unitary reversibility; any pre-`t₀` leakage (`sin²θ > 0`) breaks it.
4. **Nonlinear-to-Linear `FractalOperator` Bridge:** Quadratic positive feedback
   `X = 1 + r X²` has a stable fixed point for `0 < r < 1/4` whose tangent-space
   contraction `r_eff = 1 - √(1 - 4r)` hits the `FractalOperator` pole `r_eff = 1`
   at `r = 1/4` and loses all real solutions for `r > 1/4`; negative-feedback
   screening `X = 1 / (1 + r X)` stays bounded in `(0, 1)` for all `r > 0`.
-/

set_option linter.style.longLine false

public section

namespace TVE.Time.ContractiveArrow

open Real
open TVE.Time.CobordismUnitarity

/-! ## Section 0: Stinespring Channel & Nonlinear Bootstrap Definitions -/

/-- IR mode survival fraction `r = cos²θ` after tracing out a unitary UV mode. -/
@[expose] noncomputable def stinespringSurvival (theta : ℝ) : ℝ :=
  Real.cos theta ^ 2

/-- UV / high-order leakage fraction `1 - r = sin²θ`. -/
@[expose] noncomputable def stinespringLeakage (theta : ℝ) : ℝ :=
  Real.sin theta ^ 2

/-- Stepwise dimensionless entropy production `ΔS / k_B = ln(1 / r)`. -/
@[expose] noncomputable def stepwiseEntropy (r : ℝ) : ℝ :=
  Real.log (1 / r)

/-- Physical branch fixed point `X* = (1 - √(1 - 4r)) / (2r)` of `X = 1 + r X²`. -/
@[expose] noncomputable def quadFixedPoint (r : ℝ) : ℝ :=
  (1 - Real.sqrt (1 - 4 * r)) / (2 * r)

/-- Effective tangent-space linear contraction `r_eff = 2 r X* = 1 - √(1 - 4r)`. -/
@[expose] noncomputable def quadEffContraction (r : ℝ) : ℝ :=
  1 - Real.sqrt (1 - 4 * r)

/-- Unique positive fixed point `X_scr = (-1 + √(1 + 4r)) / (2r)` of `X = 1 / (1 + r X)`. -/
@[expose] noncomputable def screeningFixedPoint (r : ℝ) : ℝ :=
  (-1 + Real.sqrt (1 + 4 * r)) / (2 * r)

/-! ## Section 1: Stinespring UV Trace-Out Derives `r ∈ (0, 1)` & `FractalOperator` -/

/-- Stinespring UV Trace-Out Derivation:
    For any non-degenerate unitary mixing angle (`0 < cos²θ`, `0 < sin²θ`):
    1. Unitary probability conservation: `r + (1 - r) = 1` with `0 < r < 1`.
    2. Exact `FractalOperator` resolvent closure with `1 / (1 - r) = 1 / sin²θ`.
    3. Strictly positive stepwise entropy production `0 < ln(1 / r)`.
    4. Magic-angle trefoil check: `cos²θ = 2/3` yields `sin²θ = 1/3` and resolvent `3`. -/
theorem stinespring_uv_traceout_derives_contraction (theta : ℝ) (N : ℕ)
    (hcos : 0 < stinespringSurvival theta) (hsin : 0 < stinespringLeakage theta) :
    let r := stinespringSurvival theta
    (r + stinespringLeakage theta = 1 ∧ 0 < r ∧ r < 1) ∧
    (TVE.realGeomSum r N + r ^ (N + 1) / (1 - r) = 1 / stinespringLeakage theta) ∧
    0 < stepwiseEntropy r ∧
    (r = 2 / 3 → stinespringLeakage theta = 1 / 3 ∧ 1 / (1 - r) = 3) := by
  dsimp only
  have hsc : stinespringSurvival theta + stinespringLeakage theta = 1 := by
    unfold stinespringSurvival stinespringLeakage
    linarith [Real.sin_sq_add_cos_sq theta]
  have hr1 : stinespringSurvival theta < 1 := by linarith
  have h1r : 1 - stinespringSurvival theta = stinespringLeakage theta := by linarith
  have h_res := TVE.continuum_fractal_resolvent_and_remainder
    (stinespringSurvival theta) N hcos hr1
  have h_log : 0 < stepwiseEntropy (stinespringSurvival theta) := by
    unfold stepwiseEntropy
    exact Real.log_pos ((one_lt_div hcos).mpr hr1)
  refine ⟨⟨hsc, hcos, hr1⟩, ?_, h_log, ?_⟩
  · rw [h_res.2.1, h1r]
  · intro hm
    constructor
    · linarith
    · rw [hm]
      norm_num

/-! ## Section 2: Contractive Time–Scale Duality & The Dual Inversion Wall -/

/-- Contractive Time–Scale Duality & Dual Inversion Wall:
    For any `r ∈ (0, 1)`, noise floor `η_floor > 0`, and signal ceiling `C_up > 0`:
    1. Forward iteration `r^N` strictly decays while backward inversion `(1/r)^N`
       strictly diverges, with exact inverse pairing `r^N * (1/r)^N = 1`.
    2. There exists a finite horizon `N : ℕ` beyond which amplified noise exceeds
       the signal ceiling (`C_up ≤ (1/r)^N * η_floor`), blocking both macroscopic
       backward state-inversion and past-tail video decoding. -/
theorem dual_inversion_wall (r eta_floor C_up : ℝ) (M : ℕ)
    (hr0 : 0 < r) (hr1 : r < 1) (heta : 0 < eta_floor) (_ : 0 < C_up) :
    (r ^ (M + 1) < r ^ M ∧ (1 / r) ^ M < (1 / r) ^ (M + 1) ∧ r ^ M * (1 / r) ^ M = 1) ∧
    ∃ N : ℕ, C_up ≤ (1 / r) ^ N * eta_floor := by
  have hinv1 : 1 < 1 / r := (one_lt_div hr0).mpr hr1
  have hinv0 : 0 < 1 / r := div_pos one_pos hr0
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · calc
      r ^ (M + 1) = r ^ M * r := pow_succ r M
      _ < r ^ M * 1 := mul_lt_mul_of_pos_left hr1 (pow_pos hr0 M)
      _ = r ^ M := mul_one _
  · calc
      (1 / r) ^ M = (1 / r) ^ M * 1 := (mul_one _).symm
      _ < (1 / r) ^ M * (1 / r) := mul_lt_mul_of_pos_left hinv1 (pow_pos hinv0 M)
      _ = (1 / r) ^ (M + 1) := (pow_succ (1 / r) M).symm
  · rw [← mul_pow, mul_one_div_cancel (ne_of_gt hr0), one_pow]
  · set a : ℝ := 1 / r - 1
    have ha : 0 < a := by linarith
    obtain ⟨N, hN⟩ := exists_nat_gt ((C_up / eta_floor) / a)
    refine ⟨N, ?_⟩
    have hNa : C_up / eta_floor < (N : ℝ) * a := (div_lt_iff₀ ha).mp hN
    have hbern : 1 + (N : ℝ) * a ≤ (1 + a) ^ N := one_add_mul_le_pow (by linarith) N
    have h1a : 1 + a = 1 / r := by ring
    rw [h1a] at hbern
    have hle : C_up / eta_floor ≤ (1 / r) ^ N := by linarith
    exact (div_le_iff₀ heta).mp hle

/-! ## Section 3: Coherence-Checkpoint Theorem ("Back to `t₀`, No Further") -/

/-- Coherence-Checkpoint Theorem (Dial 1 + Dial 2):
    1. **Dial 1 (Isolation, `θ = 0`):** Zero UV leakage (`sin²0 = 0`), unit
       survival (`cos²0 = 1`), zero entropy production (`ln 1 = 0`), and exact
       reversible persistence `1^N = 1` across all steps `N`.
    2. **Dial 2 (No Surgery, `E · B = 0`):** Zero 4D instanton density.
    3. **Hard Pre-`t₀` Boundary:** Any prior interval with `0 < sin²θ` and
       `0 < cos²θ` suffers strict contraction (`r < 1`) and positive entropy
       production (`0 < ln(1/r)`). -/
theorem coherence_checkpoint_dials (f : EMField) (c0 theta_pre : ℝ) (N : ℕ)
    (hc : 0 < c0)
    (hcos_pre : 0 < stinespringSurvival theta_pre)
    (hsin_pre : 0 < stinespringLeakage theta_pre) :
    (stinespringSurvival 0 = 1 ∧
      stinespringLeakage 0 = 0 ∧
      stepwiseEntropy (stinespringSurvival 0) = 0 ∧
      (stinespringSurvival 0) ^ N = 1) ∧
    (emDot f = 0 → instantonDensity4D f c0 = 0) ∧
    (stinespringSurvival theta_pre < 1 ∧
      0 < stepwiseEntropy (stinespringSurvival theta_pre)) := by
  have hsc : stinespringSurvival theta_pre + stinespringLeakage theta_pre = 1 := by
    unfold stinespringSurvival stinespringLeakage
    linarith [Real.sin_sq_add_cos_sq theta_pre]
  have hr1 : stinespringSurvival theta_pre < 1 := by linarith
  refine ⟨?_, (instanton_helicity_law_and_force_free_null f c0 hc).2, hr1, ?_⟩
  · simp [stinespringSurvival, stinespringLeakage, stepwiseEntropy]
  · unfold stepwiseEntropy
    exact Real.log_pos ((one_lt_div hcos_pre).mpr hr1)

/-! ## Section 4: Nonlinear-to-Linear `FractalOperator` Bridge -/

/-- Quadratic Positive-Feedback Bootstrap (`X = 1 + r X²`) vs. Linear `FractalOperator`:
    1. **Subcritical (`0 < r < 1/4`):** `X*` solves `X* = 1 + r (X*)²` identically,
       and its tangent-space contraction `r_eff = 2 r X* = 1 - √(1 - 4r)` lies in
       `(0, 1)`, reducing local perturbations to linear `FractalOperator`.
    2. **Critical Branch Point (`r = 1/4`):** `X* = 2` and `r_eff = 1` (hits the
       exact `FractalOperator` resolvent pole).
    3. **Supercritical Collapse (`r > 1/4`):** `1 + r X² - X > 0` for all `X : ℝ`
       — no real fixed point exists. -/
theorem quadratic_bootstrap_branch_point_and_linearization
    (r_sub r_sup : ℝ)
    (hsub0 : 0 < r_sub) (hsub_lt : r_sub < 1 / 4)
    (hsup : 1 / 4 < r_sup) :
    (1 + r_sub * (quadFixedPoint r_sub) ^ 2 = quadFixedPoint r_sub ∧
      2 * r_sub * quadFixedPoint r_sub = quadEffContraction r_sub ∧
      0 < quadEffContraction r_sub ∧ quadEffContraction r_sub < 1) ∧
    (quadFixedPoint (1 / 4) = 2 ∧ quadEffContraction (1 / 4) = 1) ∧
    (∀ X : ℝ, 0 < 1 + r_sup * X ^ 2 - X) := by
  have hdisc : 0 < 1 - 4 * r_sub := by linarith
  set s := Real.sqrt (1 - 4 * r_sub)
  have hs0 : 0 < s := Real.sqrt_pos.mpr hdisc
  have hs_sq : s ^ 2 = 1 - 4 * r_sub := Real.sq_sqrt (le_of_lt hdisc)
  have hs_lt1 : s < 1 := by nlinarith
  have hsup0 : 0 < r_sup := by linarith
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · unfold quadFixedPoint
    change 1 + r_sub * ((1 - s) / (2 * r_sub)) ^ 2 = (1 - s) / (2 * r_sub)
    field_simp [ne_of_gt hsub0]
    nlinarith [hs_sq]
  · unfold quadFixedPoint quadEffContraction
    field_simp [ne_of_gt hsub0]
  · unfold quadEffContraction
    change 0 < 1 - s
    linarith
  · unfold quadEffContraction
    change 1 - s < 1
    linarith
  · unfold quadFixedPoint quadEffContraction
    norm_num
  · intro X
    have hsq_nn : 0 ≤ r_sup * (X - 1 / (2 * r_sup)) ^ 2 :=
      mul_nonneg (le_of_lt hsup0) (sq_nonneg _)
    have hrem_pos : 0 < (4 * r_sup - 1) / (4 * r_sup) :=
      div_pos (by linarith) (by linarith)
    have hid : 1 + r_sup * X ^ 2 - X =
        r_sup * (X - 1 / (2 * r_sup)) ^ 2 + (4 * r_sup - 1) / (4 * r_sup) := by
      field_simp [ne_of_gt hsup0]
      ring
    linarith

/-- Negative-Feedback Screening Bootstrap (`X = 1 / (1 + r X)`):
    For *every* positive coupling `r > 0` (including strong-coupling regimes like
    `r = 2/3` where positive feedback collapses), the screening fixed point
    `X_scr` remains strictly inside `(0, 1)` with no finite singularity. -/
theorem screening_bootstrap_globally_bounded (r : ℝ) (hr : 0 < r) :
    0 < screeningFixedPoint r ∧
    screeningFixedPoint r < 1 ∧
    screeningFixedPoint r = 1 / (1 + r * screeningFixedPoint r) := by
  have hdisc : 0 < 1 + 4 * r := by linarith
  set t := Real.sqrt (1 + 4 * r)
  have ht0 : 0 < t := Real.sqrt_pos.mpr hdisc
  have ht_sq : t ^ 2 = 1 + 4 * r := Real.sq_sqrt (le_of_lt hdisc)
  have ht_gt1 : 1 < t := by nlinarith
  have ht_lt : t < 1 + 2 * r := by nlinarith
  have hscr_pos : 0 < screeningFixedPoint r := by
    unfold screeningFixedPoint
    change 0 < (-1 + t) / (2 * r)
    exact div_pos (by linarith) (by linarith)
  have hscr_lt1 : screeningFixedPoint r < 1 := by
    unfold screeningFixedPoint
    change (-1 + t) / (2 * r) < 1
    exact (div_lt_one (by linarith)).mpr (by linarith)
  have hden : 0 < 1 + r * screeningFixedPoint r := by positivity
  refine ⟨hscr_pos, hscr_lt1, ?_⟩
  rw [eq_div_iff (ne_of_gt hden)]
  unfold screeningFixedPoint
  change ((-1 + t) / (2 * r)) * (1 + r * ((-1 + t) / (2 * r))) = 1
  field_simp [ne_of_gt hr]
  nlinarith [ht_sq]

end TVE.Time.ContractiveArrow
