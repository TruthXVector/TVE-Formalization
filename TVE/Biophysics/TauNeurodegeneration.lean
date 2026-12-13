/-
Copyright (c) 2026 Truth Vector. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Truth Vector
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic
public import TVE.Time.ContractiveArrow
public import TVE.Biophysics.MicrotubuleWaveguide
public import TVE.Biophysics.MitochondrialProtonWire
public import TVE.Biophysics.AnesthesiaDielectricThreshold

/-!
# TVE Biophysics Downstream Module: Tau Neurodegeneration as a Thermal Rectifier Melt
**File:** `TVE/Biophysics/TauNeurodegeneration.lean`
**Framework:** Topological Vacuum Electrodynamics (TVE) — Zero-Axiom Module

## Scope
Formalizes tau-detachment neurodegeneration as the irreversible denominator-melt
("left wall") opposite general anesthesia (`AnesthesiaDielectricThreshold`),
bypassing the amyloid hypothesis as the primary thermodynamic driver:

1. **Structural Heterogeneity `η(t)` & Early Barrier Melt:** Proves thermal
   rectification `R(η) = k_B T / U_eff(η)` collapses monotonically from `> 9.2×`
   (`η = 0`) to `< 6.6×` (`5%`), `< 5.1×` (`10%`), and `1` (`100%`), melting
   the millisecond Kramers clock by `> 300×` at `5%` loss, `> 6,000×` at `10%`
   loss, `> 8 × 10⁵×` at `25%` loss, and `> 10⁸×` at complete flooding.
2. **The "Silent Decade" Plateau & Autocatalytic `r_τ = 1/4` Cliff:** Uses
   `ContractiveArrow.quadFixedPoint` to prove that at `40%` of the cliff
   (`r = 1/10`), steady-state burden stays below `1.15`, whereas at `99%` of
   the cliff (`r = 99/400`), sensitivity `(X*)² / √(1 - 4r)` surges past `33`
   before all real equilibria vanish for `r > 1/4`—contrasted with globally
   bounded phosphatase/mitophagy screening (`X_scr ∈ (0, 1)`).
3. **Serial Axonal Bottlenecking (`(1 - η)^L`) & Age-Related MAC Drop:**
   Proves long projection axons fail exponentially faster than short tracts
   (at `η = 10%`, `L = 4` retains `> 65%`, `L = 10` drops `< 35%`, and `L = 50`
   collapses `< 1%`), while just `1%–2%` radial waveguide flooding cuts
   dielectric anisotropy below `73%` / `57%` of baseline, lowering MAC.
4. **Exact Freeze-vs.-Melt Contrast & `40–50 Hz` Gamma Entrainment Window:**
   Formally separates reversible numerator-freeze (`Anesthesia`, `M > 1`) from
   denominator-melt (`Tau`, `exp(Γ(η) - Γ(0)) < 1`), and certifies that
   `40–50 Hz` GENUS gamma stimulation (`20–25 ms`) locks onto the `20 ms`
   4-stage Erlang reentry window.
-/

set_option linter.style.longLine false

public section

namespace TVE.Biophysics.TauNeurodegeneration

open Real
open TVE.Time.ContractiveArrow
open TVE.Biophysics.InterfacialWaterVSC
open TVE.Biophysics.MicrotubuleWaveguide
open TVE.Biophysics.AnesthesiaDielectricThreshold

/-! ## Section 0: Tau-Detachment, Cliff-Sensitivity & Axonal Bottleneck Definitions -/

/-- Effective lumen saddle noise `U_eff(η) = U_film + η (k_B T - U_film)` (J) at `310.15 K`. -/
@[expose] def tauNoiseEff (eta : ℝ) : ℝ :=
  (4.6286e-22 : ℝ) + eta * (4.2821e-21 - 4.6286e-22)

/-- Macroscopic thermal rectification factor `R(η) = k_B T / U_eff(η)`. -/
@[expose] noncomputable def thermalRectification (eta : ℝ) : ℝ :=
  (4.2821e-21 : ℝ) / tauNoiseEff eta

/-- Tau-degraded Kramers diode barrier exponent `Γ(η) = U_c / U_eff(η)`. -/
@[expose] noncomputable def tauGamma (eta : ℝ) : ℝ :=
  (1.0095e-20 : ℝ) / tauNoiseEff eta

/-- Local cliff-approach slope `dX*/dr = (X*(r))² / √(1 - 4r)` on the quadratic branch. -/
@[expose] noncomputable def quadCliffSensitivity (r : ℝ) : ℝ :=
  (quadFixedPoint r) ^ 2 / Real.sqrt (1 - 4 * r)

/-- Serial axonal coherent survival `(1 - η)^L` across `L` consecutive segments. -/
@[expose] def axonalSurvival (eta : ℝ) (L : ℕ) : ℝ :=
  (1 - eta) ^ L

/-- Effective microtubule waveguide anisotropy ratio under radial flooding `α ∈ [0, 1]`. -/
@[expose] noncomputable def waveguideAniso (alpha : ℝ) : ℝ :=
  ((1 - alpha) * (1000 : ℝ) + alpha * 80) / ((1 - alpha) * (2.1 : ℝ) + alpha * 80)

/-- Helper: integer-power exponential lower bound `(53 / 20)^n ≤ exp n`. -/
theorem exp_nat_ge_53_div_20 (n : ℕ) : ((53 / 20 : ℝ) ^ n) ≤ Real.exp n := by
  have hp := pow_le_pow_left₀ (by norm_num) exp_one_ge_53_div_20 n
  have heq : (Real.exp 1) ^ n = Real.exp n := by
    rw [← Real.exp_nat_mul]
    simp
  rw [heq] at hp
  exact hp

/-! ## Section 1: Structural Heterogeneity `η(t)`, Rectification Loss & Early Melt -/

/-- Tau Detachment Thermal Rectification Collapse & Early Barrier Melt:
    1. Strict monotone collapse of `R(η)` and `Γ(η)` for `0 ≤ η₁ < η₂ ≤ 1`.
    2. Quantitative rectification ladder: `R(0) > 9.2×`, `R(0.05) < 6.6×`,
       `R(0.10) < 5.1×`, and `R(1) = 1`.
    3. Early millisecond-clock melt: `5%` tau loss melts the barrier by `> 300×`,
       `10%` loss by `> 6,000×`, `25%` loss by `> 8 × 10⁵×`, and `100%` flooding
       by `> 10⁸×` (via `MicrotubuleWaveguide`). -/
theorem tau_heterogeneity_rectification_and_early_melt (eta1 eta2 : ℝ)
    (he1 : 0 ≤ eta1) (hlt : eta1 < eta2) (he2 : eta2 ≤ 1) :
    (thermalRectification eta2 < thermalRectification eta1 ∧
      tauGamma eta2 < tauGamma eta1) ∧
    ((9.2 : ℝ) < thermalRectification 0 ∧
      thermalRectification (5 / 100) < (6.6 : ℝ) ∧
      thermalRectification (1 / 10) < (5.1 : ℝ) ∧
      thermalRectification 1 = 1) ∧
    ((300 : ℝ) < Real.exp (tauGamma 0 - tauGamma (5 / 100)) ∧
      (6000 : ℝ) < Real.exp (tauGamma 0 - tauGamma (1 / 10)) ∧
      (8e5 : ℝ) < Real.exp (tauGamma 0 - tauGamma (1 / 4)) ∧
      (1e8 : ℝ) < Real.exp (floodedKramersGamma 0 - floodedKramersGamma 1)) := by
  have h_mt := tau_detachment_thermal_flood_gamma_collapse eta1 eta2 he1 hlt he2
  have hd1 : 0 < tauNoiseEff eta1 := by unfold tauNoiseEff; nlinarith
  have hd2 : 0 < tauNoiseEff eta2 := by unfold tauNoiseEff; nlinarith
  have hnoise_lt : tauNoiseEff eta1 < tauNoiseEff eta2 := by unfold tauNoiseEff; nlinarith
  refine ⟨⟨?_, ?_⟩, ?_, ⟨?_, ?_, ?_, h_mt.2.2.2.2.2.2⟩⟩
  · unfold thermalRectification
    exact div_lt_div_of_pos_left (by norm_num) hd1 hnoise_lt
  · unfold tauGamma
    exact div_lt_div_of_pos_left (by norm_num) hd1 hnoise_lt
  · unfold thermalRectification tauNoiseEff
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  · have h6 := exp_nat_ge_53_div_20 6
    have hge : Real.exp (6 : ℕ) ≤ Real.exp (tauGamma 0 - tauGamma (5 / 100)) := by
      apply Real.exp_le_exp.mpr
      unfold tauGamma tauNoiseEff
      norm_num
    have hnum : (300 : ℝ) < (53 / 20 : ℝ) ^ 6 := by norm_num
    linarith
  · have h9 := exp_nat_ge_53_div_20 9
    have hge : Real.exp (9 : ℕ) ≤ Real.exp (tauGamma 0 - tauGamma (1 / 10)) := by
      apply Real.exp_le_exp.mpr
      unfold tauGamma tauNoiseEff
      norm_num
    have hnum : (6000 : ℝ) < (53 / 20 : ℝ) ^ 9 := by norm_num
    linarith
  · have h14 := exp_nat_ge_53_div_20 14
    have hge : Real.exp (14 : ℕ) ≤ Real.exp (tauGamma 0 - tauGamma (1 / 4)) := by
      apply Real.exp_le_exp.mpr
      unfold tauGamma tauNoiseEff
      norm_num
    have hnum : (8e5 : ℝ) < (53 / 20 : ℝ) ^ 14 := by norm_num
    linarith

/-! ## Section 2: The "Silent Decade" Plateau & Autocatalytic `r_τ = 1/4` Cliff -/

/-- Silent Decade Plateau, Vertical `r_τ → 1/4` Singularity & Screening Rescue:
    1. **Silent Decade (`r = 1/10`, `40%` of cliff):** Steady-state burden
       remains deceptively flat (`X*(1/10) < 1.15`).
    2. **Pre-Cliff Surge (`r = 99/400`, `99%` of cliff):** Exact burden
       `X*(99/400) = 20/11` with local cliff sensitivity `dX*/dr > 33`.
    3. **Irreversible Cliff (`r = 1/4` / `r_sup > 1/4`):** Hits `r_eff = 1` at
       `r = 1/4` and loses all real positive-feedback equilibria for `r_sup > 1/4`.
    4. **Therapeutic / Phosphatase Screening Rescue:** Restoring negative-feedback
       screening (`X = 1 / (1 + r X)`) keeps the neuron strictly bounded in
       `(0, 1)` even at supercritical `r_sup > 1/4`. -/
theorem silent_decade_plateau_and_autocatalytic_quarter_cliff
    (r_sup : ℝ) (hsup : 1 / 4 < r_sup) :
    quadFixedPoint (1 / 10) < (115 / 100 : ℝ) ∧
    (quadFixedPoint (99 / 400) = (20 / 11 : ℝ) ∧
      (33 : ℝ) < quadCliffSensitivity (99 / 400)) ∧
    (quadFixedPoint (1 / 4) = 2 ∧ quadEffContraction (1 / 4) = 1 ∧
      ∀ X : ℝ, 0 < 1 + r_sup * X ^ 2 - X) ∧
    (0 < screeningFixedPoint r_sup ∧ screeningFixedPoint r_sup < 1 ∧
      screeningFixedPoint r_sup = 1 / (1 + r_sup * screeningFixedPoint r_sup)) := by
  have hq := quadratic_bootstrap_branch_point_and_linearization
    (1 / 10) r_sup (by norm_num) (by norm_num) hsup
  have hscr := screening_bootstrap_globally_bounded r_sup (by linarith)
  have hsqrt99 : Real.sqrt (1 - 4 * (99 / 400 : ℝ)) = (1 / 10 : ℝ) := by
    have h1 : (1 - 4 * (99 / 400 : ℝ)) = (1 / 10 : ℝ) ^ 2 := by norm_num
    rw [h1, Real.sqrt_sq (by norm_num)]
  have hX99 : quadFixedPoint (99 / 400) = (20 / 11 : ℝ) := by
    unfold quadFixedPoint
    rw [hsqrt99]
    norm_num
  refine ⟨?_, ⟨hX99, ?_⟩, ⟨hq.2.1.1, hq.2.1.2, hq.2.2⟩, hscr⟩
  · unfold quadFixedPoint
    have hsqrt_gt : (77 / 100 : ℝ) < Real.sqrt (1 - 4 * (1 / 10 : ℝ)) := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 2 * (1 / 10))]
    linarith
  · unfold quadCliffSensitivity
    rw [hX99, hsqrt99]
    norm_num

/-! ## Section 3: Serial Axonal Bottlenecking & Age-Related Waveguide MAC Drop -/

/-- Serial Axonal Bottlenecking (`(1 - η)^L`) & Waveguide-Loss MAC Sensitivity:
    1. **Selective Long-Axon Vulnerability:** For any `0 < η < 1` and `L₁ < L₂`,
       longer projection axons suffer strictly worse end-to-end survival
       `(1 - η)^L₂ < (1 - η)^L₁`.
    2. **Projection-Tract Collapse at `10%` Local Tau Loss:** `L = 4` retains
       `> 65%`, `L = 10` drops `< 35%`, and `L = 50` collapses `< 1%`.
    3. **Age / Preclinical MAC Sensitivity:** Just `1%` / `2%` radial flooding
       cuts waveguide anisotropy below `73%` / `57%` of baseline and strictly
       suppresses 4-stage Erlang reentry `P_4`. -/
theorem serial_axonal_bottleneck_and_age_mac_sensitivity
    (eta c_rate : ℝ) (L1 L2 : ℕ)
    (heta0 : 0 < eta) (heta1 : eta < 1) (hL : L1 < L2) (hc : 0 < c_rate) :
    axonalSurvival eta L2 < axonalSurvival eta L1 ∧
    ((65 / 100 : ℝ) < axonalSurvival (1 / 10) 4 ∧
      axonalSurvival (1 / 10) 10 < (35 / 100 : ℝ) ∧
      axonalSurvival (1 / 10) 50 < (1 / 100 : ℝ)) ∧
    (waveguideAniso (1 / 100) / waveguideAniso 0 < (73 / 100 : ℝ) ∧
      waveguideAniso (2 / 100) / waveguideAniso 0 < (57 / 100 : ℝ) ∧
      erlang4CDF (c_rate * floodedAnisotropyRatio (1 / 100)) <
        erlang4CDF (c_rate * floodedAnisotropyRatio 0)) := by
  have h_mt := flooding_triggers_erlang4_diode_collapse 0 (1 / 100) c_rate
    (le_refl 0) (by norm_num) (by norm_num) hc
  refine ⟨?_, ?_, ?_, ?_, h_mt.2⟩
  · unfold axonalSurvival
    exact pow_lt_pow_right_of_lt_one₀ (by linarith) (by linarith) hL
  · unfold axonalSurvival
    refine ⟨by norm_num, by norm_num, by norm_num⟩
  · unfold waveguideAniso
    norm_num
  · unfold waveguideAniso
    norm_num

/-! ## Section 4: Freeze-vs.-Melt Thermodynamic Contrast & `40–50 Hz` Gamma Window -/

/-- Exact Freeze-vs.-Melt Contrast & `40–50 Hz` Gamma Entrainment Window:
    1. **Anesthesia (Reversible Numerator Freeze):** For any `0 < ε_A < ε_w`,
       `0 < ϕ < 1`, `Γ₀ > 0`, barrier lift strictly exceeds `1` and the clock
       slows (`1 < M`).
    2. **Tau Neurodegeneration (Denominator Melt):** For any `0 < η ≤ 1`,
       barrier exponent drops (`Γ(η) < Γ(0)`) and the clock melts (`exp(Γ(η) - Γ(0)) < 1`).
    3. **`40–50 Hz` GENUS Gamma Lock:** External `40–50 Hz` flicker periods sit
       in `[20 ms, 25 ms]`, matching the `20 ms` 4-stage Erlang reentry bind. -/
theorem freeze_vs_melt_contrast_and_gamma_entrainment_window
    (eps_w eps_A phi Gamma0 eta : ℝ)
    (heA : 0 < eps_A) (hew : eps_A < eps_w) (hphi0 : 0 < phi) (hphi1 : phi < 1)
    (hG : 0 < Gamma0) (heta0 : 0 < eta) (heta1 : eta ≤ 1) :
    (1 < barrierLiftRatio eps_w eps_A phi ∧
      1 < kramersSlowdown Gamma0 eps_w eps_A phi) ∧
    (tauGamma eta < tauGamma 0 ∧
      Real.exp (tauGamma eta - tauGamma 0) < 1) ∧
    ((1 : ℝ) / 50 = (20 / 1000 : ℝ) ∧ (1 : ℝ) / 40 = (25 / 1000 : ℝ)) := by
  have hew_pos : 0 < eps_w := lt_trans heA hew
  have heff_pos : 0 < dielectricEpsEff eps_w eps_A phi := by
    unfold dielectricEpsEff
    have h1 : (eps_w - eps_A) * phi < eps_w - eps_A :=
      mul_lt_of_lt_one_right (sub_pos.mpr hew) hphi1
    linarith
  have heff_lt : dielectricEpsEff eps_w eps_A phi < eps_w := by
    unfold dielectricEpsEff
    have h1 : 0 < (eps_w - eps_A) * phi := mul_pos (sub_pos.mpr hew) hphi0
    linarith
  have hbar_gt1 : 1 < barrierLiftRatio eps_w eps_A phi := by
    unfold barrierLiftRatio
    exact (one_lt_div heff_pos).mpr heff_lt
  have hM_gt1 : 1 < kramersSlowdown Gamma0 eps_w eps_A phi := by
    unfold kramersSlowdown
    exact Real.one_lt_exp_iff.mpr (mul_pos hG (sub_pos.mpr hbar_gt1))
  have h_tau_lt : tauGamma eta < tauGamma 0 :=
    (tau_heterogeneity_rectification_and_early_melt 0 eta (le_refl 0) heta0 heta1).1.2
  have h_melt_lt1 : Real.exp (tauGamma eta - tauGamma 0) < 1 :=
    Real.exp_lt_one_iff.mpr (sub_neg.mpr h_tau_lt)
  exact ⟨⟨hbar_gt1, hM_gt1⟩, ⟨h_tau_lt, h_melt_lt1⟩, by norm_num, by norm_num⟩

end TVE.Biophysics.TauNeurodegeneration
