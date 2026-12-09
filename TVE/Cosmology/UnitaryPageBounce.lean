/-
Copyright (c) 2026 Truth Vector. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Truth Vector
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import TVE.Cosmology.ErgoregionStability

/-!
# Unitary Hawking Page Curve & Topological Big Bang Bounce (Step 6)

Closes the full TVE cosmology loop downstream of
`TVE/Cosmology/ErgoregionStability.lean` with zero custom axioms:
1. Unitary Hawking evaporation & Page curve to the `13.20 μg` Bohr–Compton
   remnant floor: exact Page mass `M_Page = √((M_0² + M_rem²) / 2)`, exact
   entanglement peak `(c_S / 2)(M_0² - M_rem²)`, complete purification
   `S_ent(M_0) = S_ent(M_rem) = 0`, and asymptotic Stefan–Boltzmann Page-time
   fraction `1 - 1 / (2√2) ∈ (0.646, 0.647)`.
2. Nonsingular Topological Big Bang Bounce: regularized FLRW Friedmann rate
   `H²(ρ) = (8πG / 3) ρ (1 - ρ / ρ_max)` attaining its exact maximum
   `(2πG / 3) ρ_max` at `ρ_max / 2`, super-inflationary acceleration `Ḣ > 0`
   on `(ρ_max / 2, ρ_max]`, and strictly positive bounce acceleration
   `ä / a = +4πG (ρ_max + P_max) > 0` at `ρ = ρ_max` (`H = 0`).
3. Conformal-PV post-bounce slow-roll CMB predictions: `n_s(N) = 1 - 2 / N`
   and `r(N) = 12 / N²` certified strictly inside Planck 2018
   (`0.9607 < n_s < 0.9691`) and `> 7×` below the BICEP/Keck tensor bound
   (`r < 0.036`) across all `N ∈ [52, 60]` e-folds.
-/

set_option linter.style.whitespace false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.docString false
set_option linter.style.emptyLine false
set_option linter.unusedVariables false

public section

namespace TVE

/-! ## 1. Unitary Hawking Evaporation & Page Curve to the Remnant Floor -/

/-- Horizonless throat area entropy `S_BH(M) = c_S M²`. -/
def bhAreaEntropy (c_S M : ℝ) : ℝ :=
  c_S * M ^ 2

/-- Coarse-grained radiation entropy emitted during evaporation from `M_0` to `M`. -/
def radiationEntropy (c_S M_0 M : ℝ) : ℝ :=
  c_S * (M_0 ^ 2 - M ^ 2)

/-- Available remaining unknot entropy above the `13.20 μg` ground-state remnant `M_rem`. -/
def remainingThroatEntropy (c_S M_rem M : ℝ) : ℝ :=
  c_S * (M ^ 2 - M_rem ^ 2)

/-- Unitary Page entanglement entropy `S_ent(M) = min(S_rad(M), S_BH(M) - S_BH(M_rem))`. -/
noncomputable def unitaryPageEntropy (c_S M_0 M_rem M : ℝ) : ℝ :=
  min (radiationEntropy c_S M_0 M) (remainingThroatEntropy c_S M_rem M)

/-- Exact Page mass `M_Page = √((M_0² + M_rem²) / 2)` where radiation and remaining
    throat entropies cross. -/
noncomputable def pageMass (M_0 M_rem : ℝ) : ℝ :=
  Real.sqrt ((M_0 ^ 2 + M_rem ^ 2) / 2)

/-- Asymptotic Stefan–Boltzmann Page-time fraction `t_Page / t_evap = 1 - 1 / (2√2)`. -/
noncomputable def asymptoticPageTimeFraction : ℝ :=
  1 - 1 / (2 * Real.sqrt 2)

/-- Theorem (Unitary Page Curve Peak, Bounds & Exact Purification):
    For `c_S > 0` and `0 ≤ M_rem < M_0`:
    1. `M_rem < M_Page < M_0`;
    2. Exact crossing and peak value at `M = M_Page`:
       `S_rad(M_Page) = S_rem(M_Page) = S_ent(M_Page) = (c_S / 2)(M_0² - M_rem²)`;
    3. Global upper bound `S_ent(M) ≤ S_ent(M_Page)` for all `M ∈ ℝ`;
    4. Exact unitary boundary purification: `S_ent(M_0) = 0` and `S_ent(M_rem) = 0`. -/
theorem unitary_page_curve_peak_and_purification
    (c_S M_0 M_rem M : ℝ)
    (hcS : 0 < c_S) (hrem_nn : 0 ≤ M_rem) (hrem_lt : M_rem < M_0) :
    let Mp := pageMass M_0 M_rem
    M_rem < Mp ∧ Mp < M_0 ∧
      unitaryPageEntropy c_S M_0 M_rem Mp = (c_S / 2) * (M_0 ^ 2 - M_rem ^ 2) ∧
      unitaryPageEntropy c_S M_0 M_rem M ≤ unitaryPageEntropy c_S M_0 M_rem Mp ∧
      unitaryPageEntropy c_S M_0 M_rem M_0 = 0 ∧
      unitaryPageEntropy c_S M_0 M_rem M_rem = 0 := by
  intro Mp
  have hM0_pos : 0 < M_0 := lt_of_le_of_lt hrem_nn hrem_lt
  have h_sq_lt : M_rem ^ 2 < M_0 ^ 2 := by
    have h_diff : M_0 ^ 2 - M_rem ^ 2 = (M_0 - M_rem) * (M_0 + M_rem) := by ring
    have h_pos : 0 < (M_0 - M_rem) * (M_0 + M_rem) :=
      mul_pos (by linarith) (by linarith)
    linarith
  have h_mp_sq : Mp ^ 2 = (M_0 ^ 2 + M_rem ^ 2) / 2 := by
    dsimp [Mp, pageMass]
    exact Real.sq_sqrt (by positivity)
  have h_rem_lt_mp : M_rem < Mp := by
    dsimp [Mp, pageMass]
    have h1 : M_rem ^ 2 < (M_0 ^ 2 + M_rem ^ 2) / 2 := by linarith
    have h2 := Real.sqrt_lt_sqrt (sq_nonneg M_rem) h1
    rwa [Real.sqrt_sq hrem_nn] at h2
  have h_mp_lt_m0 : Mp < M_0 := by
    dsimp [Mp, pageMass]
    have h1 : (M_0 ^ 2 + M_rem ^ 2) / 2 < M_0 ^ 2 := by linarith
    have h2 := Real.sqrt_lt_sqrt (by positivity) h1
    rwa [Real.sqrt_sq (le_of_lt hM0_pos)] at h2
  have h_peak :
      unitaryPageEntropy c_S M_0 M_rem Mp = (c_S / 2) * (M_0 ^ 2 - M_rem ^ 2) := by
    dsimp [unitaryPageEntropy, radiationEntropy, remainingThroatEntropy]
    rw [h_mp_sq]
    have h1 : c_S * (M_0 ^ 2 - (M_0 ^ 2 + M_rem ^ 2) / 2) =
        (c_S / 2) * (M_0 ^ 2 - M_rem ^ 2) := by ring
    have h2 : c_S * ((M_0 ^ 2 + M_rem ^ 2) / 2 - M_rem ^ 2) =
        (c_S / 2) * (M_0 ^ 2 - M_rem ^ 2) := by ring
    rw [h1, h2, min_self]
  have h_le_peak :
      unitaryPageEntropy c_S M_0 M_rem M ≤ unitaryPageEntropy c_S M_0 M_rem Mp := by
    rw [h_peak]
    dsimp [unitaryPageEntropy, radiationEntropy, remainingThroatEntropy]
    have h_sum :
        c_S * (M_0 ^ 2 - M ^ 2) + c_S * (M ^ 2 - M_rem ^ 2) =
          c_S * (M_0 ^ 2 - M_rem ^ 2) := by ring
    rcases le_total (c_S * (M_0 ^ 2 - M ^ 2)) (c_S * (M ^ 2 - M_rem ^ 2)) with
      h_cmp | h_cmp
    · rw [min_eq_left h_cmp]
      linarith
    · rw [min_eq_right h_cmp]
      linarith
  have h_init_zero : unitaryPageEntropy c_S M_0 M_rem M_0 = 0 := by
    dsimp [unitaryPageEntropy, radiationEntropy, remainingThroatEntropy]
    have h0 : c_S * (M_0 ^ 2 - M_0 ^ 2) = 0 := by ring
    have hpos : 0 ≤ c_S * (M_0 ^ 2 - M_rem ^ 2) :=
      mul_nonneg (le_of_lt hcS) (by linarith)
    rw [h0]
    exact min_eq_left hpos
  have h_end_zero : unitaryPageEntropy c_S M_0 M_rem M_rem = 0 := by
    dsimp [unitaryPageEntropy, radiationEntropy, remainingThroatEntropy]
    have h0 : c_S * (M_rem ^ 2 - M_rem ^ 2) = 0 := by ring
    have hpos : 0 ≤ c_S * (M_0 ^ 2 - M_rem ^ 2) :=
      mul_nonneg (le_of_lt hcS) (by linarith)
    rw [h0]
    exact min_eq_right hpos
  exact ⟨h_rem_lt_mp, h_mp_lt_m0, h_peak, h_le_peak, h_init_zero, h_end_zero⟩

/-- Theorem (Stefan–Boltzmann Page-Time Fraction):
    The asymptotic Page-time fraction `1 - 1 / (2√2)` lies strictly inside
    `(0.646, 0.647)` (`64.64%` of total evaporation lifetime). -/
theorem asymptotic_page_time_fraction_bracket :
    (646 : ℝ) / 1000 < asymptoticPageTimeFraction ∧
      asymptoticPageTimeFraction < (647 : ℝ) / 1000 := by
  have hs_lo : (14142 : ℝ) / 10000 < Real.sqrt 2 := by
    have h_num : ((14142 : ℝ) / 10000) ^ 2 < 2 := by norm_num
    have h_rt := Real.sqrt_lt_sqrt (by positivity) h_num
    rwa [Real.sqrt_sq (by positivity)] at h_rt
  have hs_hi : Real.sqrt 2 < (14143 : ℝ) / 10000 := by
    have h_num : (2 : ℝ) < ((14143 : ℝ) / 10000) ^ 2 := by norm_num
    have h_rt := Real.sqrt_lt_sqrt (by positivity) h_num
    rwa [Real.sqrt_sq (by positivity)] at h_rt
  have hs_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by positivity)
  have h_inv_lo : 1 / (2 * ((14143 : ℝ) / 10000)) < 1 / (2 * Real.sqrt 2) :=
    div_lt_div_of_pos_left (by positivity) (by positivity) (by linarith)
  have h_inv_hi : 1 / (2 * Real.sqrt 2) < 1 / (2 * ((14142 : ℝ) / 10000)) :=
    div_lt_div_of_pos_left (by positivity) (by positivity) (by linarith)
  have h_n_lo : (646 : ℝ) / 1000 < 1 - 1 / (2 * ((14142 : ℝ) / 10000)) := by norm_num
  have h_n_hi : 1 - 1 / (2 * ((14143 : ℝ) / 10000)) < (647 : ℝ) / 1000 := by norm_num
  dsimp [asymptoticPageTimeFraction]
  exact ⟨by linarith, by linarith⟩

/-! ## 2. Topological Big Bang Bounce (Nonsingular FLRW Cosmology) -/

/-- Bohm/trefoil-melting regularized Friedmann squared Hubble rate:
    `H²(ρ) = (8πG / 3) ρ (1 - ρ / ρ_max)`. -/
noncomputable def bounceHubbleSq (G rho_max rho : ℝ) : ℝ :=
  (8 * Real.pi * G / 3) * rho * (1 - rho / rho_max)

/-- Regularized Raychaudhuri Hubble time derivative:
    `Ḣ(ρ, P) = -4πG (ρ + P) (1 - 2 ρ / ρ_max)`. -/
noncomputable def bounceHubbleDot (G rho_max rho P : ℝ) : ℝ :=
  -(4 * Real.pi * G) * (rho + P) * (1 - 2 * rho / rho_max)

/-- Cosmic acceleration ratio `ä / a = Ḣ + H²`. -/
noncomputable def bounceAccelRatio (G rho_max rho P : ℝ) : ℝ :=
  bounceHubbleDot G rho_max rho P + bounceHubbleSq G rho_max rho

/-- Theorem (Nonsingular Topological Big Bang Bounce & Hubble Ceiling):
    For `G > 0`, `ρ_max > 0`, `0 ≤ ρ ≤ ρ_max`, and `ρ + P > 0`:
    1. `0 ≤ H²(ρ) ≤ H²(ρ_max / 2) = (2πG / 3) ρ_max` (globally bounded Hubble rate);
    2. `H²(ρ_max) = 0` (turnaround at finite maximum density);
    3. Super-inflationary bounce phase: `ρ_max / 2 < ρ → 0 < Ḣ(ρ, P)`;
    4. Strictly positive acceleration at the bounce:
       `ä / a|_{ρ = ρ_max} = 4πG (ρ_max + P) > 0` (smooth minimum `a_min > 0`). -/
theorem topological_bounce_nonsingular_acceleration
    (G rho_max rho P : ℝ)
    (hG : 0 < G) (hrm : 0 < rho_max)
    (hrho0 : 0 ≤ rho) (hrho_le : rho ≤ rho_max)
    (h_nec : 0 < rho + P) (h_nec_max : 0 < rho_max + P) :
    0 ≤ bounceHubbleSq G rho_max rho ∧
      bounceHubbleSq G rho_max rho ≤ (2 * Real.pi * G / 3) * rho_max ∧
      bounceHubbleSq G rho_max rho_max = 0 ∧
      (rho_max / 2 < rho → 0 < bounceHubbleDot G rho_max rho P) ∧
      bounceAccelRatio G rho_max rho_max P = 4 * Real.pi * G * (rho_max + P) ∧
      0 < bounceAccelRatio G rho_max rho_max P := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hrm_ne : rho_max ≠ 0 := ne_of_gt hrm
  have h_fac_pos : 0 < 8 * Real.pi * G / 3 := by positivity
  have h_h2_nn : 0 ≤ bounceHubbleSq G rho_max rho := by
    dsimp [bounceHubbleSq]
    have h_one_sub : 0 ≤ 1 - rho / rho_max := by
      have h_div : rho / rho_max ≤ 1 := (div_le_one hrm).mpr hrho_le
      linarith
    exact mul_nonneg (mul_nonneg (le_of_lt h_fac_pos) hrho0) h_one_sub
  have h_h2_max : bounceHubbleSq G rho_max rho ≤ (2 * Real.pi * G / 3) * rho_max := by
    dsimp [bounceHubbleSq]
    have h_sq_id :
        rho_max / 4 - rho * (1 - rho / rho_max) =
          (rho - rho_max / 2) ^ 2 / rho_max := by
      field_simp [hrm_ne]
      ring
    have h_diff_nn : 0 ≤ rho_max / 4 - rho * (1 - rho / rho_max) := by
      rw [h_sq_id]
      positivity
    have h_core : rho * (1 - rho / rho_max) ≤ rho_max / 4 := by linarith
    have h_scaled := mul_le_mul_of_nonneg_left h_core (le_of_lt h_fac_pos)
    have h_rhs_eq : (8 * Real.pi * G / 3) * (rho_max / 4) =
        (2 * Real.pi * G / 3) * rho_max := by ring
    have h_lhs_eq : (8 * Real.pi * G / 3) * rho * (1 - rho / rho_max) =
        (8 * Real.pi * G / 3) * (rho * (1 - rho / rho_max)) := by ring
    linarith
  have h_h2_zero : bounceHubbleSq G rho_max rho_max = 0 := by
    dsimp [bounceHubbleSq]
    rw [div_self hrm_ne, sub_self, mul_zero]
  have h_acc_eq :
      bounceAccelRatio G rho_max rho_max P = 4 * Real.pi * G * (rho_max + P) := by
    dsimp [bounceAccelRatio, bounceHubbleDot]
    rw [h_h2_zero, add_zero]
    have h_ratio : 2 * rho_max / rho_max = 2 := by
      field_simp [hrm_ne]
    rw [h_ratio]
    ring
  have h_acc_pos : 0 < bounceAccelRatio G rho_max rho_max P := by
    rw [h_acc_eq]
    positivity
  refine ⟨h_h2_nn, h_h2_max, h_h2_zero, ?_, h_acc_eq, h_acc_pos⟩
  intro h_super
  dsimp [bounceHubbleDot]
  have h_gt1 : 1 < 2 * rho / rho_max := (lt_div_iff₀ hrm).mpr (by linarith)
  have h_pref_pos : 0 < 4 * Real.pi * G * (rho + P) := by positivity
  have h_eq : -(4 * Real.pi * G) * (rho + P) * (1 - 2 * rho / rho_max) =
      (4 * Real.pi * G * (rho + P)) * (2 * rho / rho_max - 1) := by ring
  rw [h_eq]
  exact mul_pos h_pref_pos (by linarith)

/-! ## 3. Conformal-PV Post-Bounce Slow-Roll CMB Observables `(n_s, r)` -/

/-- Conformal-PV plateau scalar spectral index `n_s(N) = 1 - 2 / N`. -/
noncomputable def conformalPVSpectralTilt (N : ℝ) : ℝ :=
  1 - 2 / N

/-- Conformal-PV plateau tensor-to-scalar ratio `r(N) = 12 / N²`. -/
noncomputable def conformalPVTensorRatio (N : ℝ) : ℝ :=
  12 / N ^ 2

/-- Theorem (Planck 2018 & BICEP/Keck CMB Certification Across `N ∈ [52, 60]`):
    For every post-bounce e-fold number `52 ≤ N ≤ 60`:
    1. `n_s(N)` lies strictly inside Planck 2018's `1σ` band `(0.9607, 0.9691)`;
    2. `r(N) < 0.005` and `7 * r(N) < 0.036` (`> 7×` below the BICEP/Keck bound);
    3. `n_s` is strictly increasing and `r` is strictly decreasing on `(0, ∞)`. -/
theorem conformal_pv_cmb_planck_bicep_brackets
    (N : ℝ) (hN_lo : 52 ≤ N) (hN_hi : N ≤ 60) :
    ((9607 : ℝ) / 10000 < conformalPVSpectralTilt N ∧
      conformalPVSpectralTilt N < (9691 : ℝ) / 10000) ∧
    (conformalPVTensorRatio N < (5 : ℝ) / 1000 ∧
      7 * conformalPVTensorRatio N < (36 : ℝ) / 1000) ∧
    (∀ N1 N2 : ℝ, 0 < N1 → N1 < N2 →
      conformalPVSpectralTilt N1 < conformalPVSpectralTilt N2 ∧
      conformalPVTensorRatio N2 < conformalPVTensorRatio N1) := by
  have hN_pos : 0 < N := by linarith
  have h_div_hi : 2 / N ≤ 2 / (52 : ℝ) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hN_lo
  have h_div_lo : 2 / (60 : ℝ) ≤ 2 / N :=
    div_le_div_of_nonneg_left (by positivity) hN_pos hN_hi
  have h_ns_lo : (9607 : ℝ) / 10000 < conformalPVSpectralTilt N := by
    dsimp [conformalPVSpectralTilt]
    have h_num : (9607 : ℝ) / 10000 < 1 - 2 / (52 : ℝ) := by norm_num
    linarith
  have h_ns_hi : conformalPVSpectralTilt N < (9691 : ℝ) / 10000 := by
    dsimp [conformalPVSpectralTilt]
    have h_num : 1 - 2 / (60 : ℝ) < (9691 : ℝ) / 10000 := by norm_num
    linarith
  have h_N2_ge : (52 : ℝ) ^ 2 ≤ N ^ 2 := by
    calc
      (52 : ℝ) ^ 2 = 52 * 52 := sq 52
      _ ≤ N * N := mul_le_mul hN_lo hN_lo (by positivity) (le_of_lt hN_pos)
      _ = N ^ 2 := (sq N).symm
  have h_r_le : conformalPVTensorRatio N ≤ 12 / (52 : ℝ) ^ 2 := by
    dsimp [conformalPVTensorRatio]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) h_N2_ge
  have h_r_lt : conformalPVTensorRatio N < (5 : ℝ) / 1000 := by
    have h_num : 12 / (52 : ℝ) ^ 2 < (5 : ℝ) / 1000 := by norm_num
    linarith
  have h_r_7x : 7 * conformalPVTensorRatio N < (36 : ℝ) / 1000 := by
    have h_num : 7 * (12 / (52 : ℝ) ^ 2) < (36 : ℝ) / 1000 := by norm_num
    linarith
  refine ⟨⟨h_ns_lo, h_ns_hi⟩, ⟨h_r_lt, h_r_7x⟩, ?_⟩
  intro N1 N2 h1 h12
  have h2 : 0 < N2 := lt_trans h1 h12
  have h_ns_mono : conformalPVSpectralTilt N1 < conformalPVSpectralTilt N2 := by
    dsimp [conformalPVSpectralTilt]
    have h_d := div_lt_div_of_pos_left (show (0 : ℝ) < 2 by positivity) h1 h12
    linarith
  have h_r_mono : conformalPVTensorRatio N2 < conformalPVTensorRatio N1 := by
    dsimp [conformalPVTensorRatio]
    have h_sq_lt : N1 ^ 2 < N2 ^ 2 := by
      have h_diff : N2 ^ 2 - N1 ^ 2 = (N2 - N1) * (N2 + N1) := by ring
      have h_pos : 0 < (N2 - N1) * (N2 + N1) := mul_pos (by linarith) (by linarith)
      linarith
    exact div_lt_div_of_pos_left (by positivity) (by positivity) h_sq_lt
  exact ⟨h_ns_mono, h_r_mono⟩

#print axioms unitary_page_curve_peak_and_purification
#print axioms asymptotic_page_time_fraction_bracket
#print axioms topological_bounce_nonsingular_acceleration
#print axioms conformal_pv_cmb_planck_bicep_brackets

end TVE
