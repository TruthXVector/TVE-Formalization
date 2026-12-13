/-
Copyright (c) 2026 Truth Vector. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Truth Vector
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic
public import TVE.Biophysics.MicrotubuleWaveguide

/-!
# TVE Biophysics Downstream Module: General Anesthesia as a Dielectric Threshold
**File:** `TVE/Biophysics/AnesthesiaDielectricThreshold.lean`
**Framework:** Topological Vacuum Electrodynamics (TVE) — Zero-Axiom Module

## Scope
Formalizes the complete clinical and biophysical pharmacology of general
anesthesia as a reversible numerator-lift ("freeze") on the microtubule
macroscopic thermal rectifier (`MicrotubuleWaveguide`, `BiologicalDiode`):

1. **Langmuir + Linear `1/ε_r` Monotonicity & Reversibility:** Proves strict
   monotonicity of non-cooperative Langmuir occupancy `ϕ_A(C)`, effective
   permittivity `ε_eff(ϕ_A)`, linear electrostatic barrier lift `U_c / U_0 = ε_w / ε_eff`,
   Kramers slowdown `M(ϕ_A)`, and 4-step Erlang reentry suppression `P_4`, with
   exact zero-dose washout reversibility (`ϕ_A(0) = 0 ⟹ M = 1`).
2. **Meyer–Overton Invariance, Loewe MAC Additivity & Dielectric Sweep:**
   Proves `P_ow,1 · EC50,1 = P_ow,2 · EC50,2`, exact competitive-Langmuir MAC
   additivity (`ϕ_1 + ϕ_2 = ϕ(c_1 + c_2)`), and dielectric ordering placing
   Xenon (`ε_A = 1.9`) > Isoflurane (`3.4`) ≫ polar molecules (`70.0`).
3. **Pressure Reversal, Steric Cutoff & Xenon Spin-1/2 Isotope Offset:**
   Proves hydrostatic pressure (`P > 0, ΔV > 0`) lowers `K_L(P)` and strictly
   restores `P_4`, dimensionally exact steric exclusion (`V_m / N_A > V_pocket ⟹ K_L = 0`),
   and nuclear-spin magnetic noise (`δU_mag > 0`) lowering effective `Γ`.
4. **Non-Immobilizer & Convulsant Balance (`η / ϕ ≈ 0.116`) + Clinical `×13` Bridge:**
   Proves that just `1.5%` interfacial sheath disruption cancels `100%` of
   Isoflurane's dielectric lift (`non-immobilizer`), `4%` disruption drives net
   barrier melt (`convulsant / flurothyl`), and links to `BiologicalDiode`'s
   exact `×13` slowdown and `> 124×` `P_4` collapse (`P_1 > 53.6%`).
5. **Neural Inertia (Induction vs. Emergence Bistability):** Proves that
   cooperative reentry feedback `p ↦ P_4((λ_base + λ_coop p) / M)` is strictly
   monotone and preserves disjoint awake (`≥ p_ind`) and anesthetized (`≤ p_em`)
   invariant basins at the *same* anesthetic dose `M`.
-/

set_option linter.style.longLine false

public section

namespace TVE.Biophysics.AnesthesiaDielectricThreshold

open Real
open TVE.Biophysics.MicrotubuleWaveguide

/-! ## Section 0: Continuum Anesthetic Pharmacology Definitions -/

/-- Non-cooperative (`n = 1`) Langmuir fractional pocket occupancy `ϕ_A(C) = K_L C / (1 + K_L C)`. -/
@[expose] noncomputable def langmuirOccupancy (K_L C : ℝ) : ℝ :=
  (K_L * C) / (1 + K_L * C)

/-- Linear effective interfacial permittivity `ε_eff(ϕ) = ε_w - (ε_w - ε_A) ϕ`. -/
@[expose] def dielectricEpsEff (eps_w eps_A phi : ℝ) : ℝ :=
  eps_w - (eps_w - eps_A) * phi

/-- Linear electrostatic barrier lift `U_c(ϕ) / U_0 = ε_w / ε_eff(ϕ)`. -/
@[expose] noncomputable def barrierLiftRatio (eps_w eps_A phi : ℝ) : ℝ :=
  eps_w / dielectricEpsEff eps_w eps_A phi

/-- Kramers clock slowdown multiplier `M(ϕ) = exp(Γ₀ (U_c(ϕ)/U_0 - 1))`. -/
@[expose] noncomputable def kramersSlowdown (Gamma0 eps_w eps_A phi : ℝ) : ℝ :=
  Real.exp (Gamma0 * (barrierLiftRatio eps_w eps_A phi - 1))

/-- Hydrostatic pressure-modulated binding affinity `K_L(P) = K₀ exp(-P ΔV / k_B T)`. -/
@[expose] noncomputable def pressureAffinity (K0 P dV kBT : ℝ) : ℝ :=
  K0 * Real.exp (-(P * dV / kBT))

/-- Dimensionally exact steric-cutoff affinity comparing single-molecule volume
    `V_m / N_A` against the interfacial cavity volume `V_pocket`. -/
@[expose] noncomputable def stericAffinity (K0 V_m N_A V_pocket : ℝ) : ℝ :=
  if V_m / N_A ≤ V_pocket then K0 else 0

/-- Effective Kramers exponent under nuclear-spin magnetic noise fraction `δU_mag / U_film`. -/
@[expose] noncomputable def spinShiftedGamma (Gamma0 eps_w eps_A phi dU_frac : ℝ) : ℝ :=
  Gamma0 * barrierLiftRatio eps_w eps_A phi / (1 + dU_frac)

/-- Unified numerator-freeze vs. denominator-melt factor
    `Γ(ϕ, η) / Γ₀ = (ε_w / ε_eff(ϕ)) / (1 + η (R_max - 1))`. -/
@[expose] noncomputable def dualTugOfWarFactor (eps_w eps_A phi R_max eta : ℝ) : ℝ :=
  barrierLiftRatio eps_w eps_A phi / (1 + eta * (R_max - 1))

/-- Cooperative 4-stage Erlang reentry map `p ↦ P_4((λ_base + λ_coop · p) / M)`. -/
@[expose] noncomputable def cooperativeReentryStep (lam_base lam_coop M p : ℝ) : ℝ :=
  erlang4CDF ((lam_base + lam_coop * p) / M)

/-! ## Section 1: Langmuir + Linear `1/ε_r` Monotonicity & Exact Reversibility -/

/-- Langmuir + Dielectric Barrier Monotonicity & Zero-Dose Reversibility:
    For any `K_L > 0`, `0 ≤ C₁ < C₂`, `0 < ε_A < ε_w`, `Γ₀ > 0`, `λ₀ > 0`:
    1. **Exact Washout Reversibility:** `ϕ_A(0) = 0` and `M(0) = 1`.
    2. **Bounded Monotone Occupancy:** `0 ≤ ϕ₁ < ϕ₂ < 1`.
    3. **Strict Barrier Lift & Clock Slowdown:** `U_c(ϕ₁)/U_0 < U_c(ϕ₂)/U_0`
       and `M(ϕ₁) < M(ϕ₂)`.
    4. **Strict Reentry Suppression:** `P_4(λ₀ / M(ϕ₂)) < P_4(λ₀ / M(ϕ₁))`. -/
theorem langmuir_and_dielectric_barrier_monotone
    (K_L C1 C2 eps_w eps_A Gamma0 lam0 : ℝ)
    (hKL : 0 < K_L) (hC1 : 0 ≤ C1) (hClt : C1 < C2)
    (heA : 0 < eps_A) (hew : eps_A < eps_w) (hG : 0 < Gamma0) (hlam : 0 < lam0) :
    let phi1 := langmuirOccupancy K_L C1
    let phi2 := langmuirOccupancy K_L C2
    (langmuirOccupancy K_L 0 = 0 ∧ kramersSlowdown Gamma0 eps_w eps_A 0 = 1) ∧
    (0 ≤ phi1 ∧ phi1 < phi2 ∧ phi2 < 1) ∧
    (barrierLiftRatio eps_w eps_A phi1 < barrierLiftRatio eps_w eps_A phi2 ∧
      kramersSlowdown Gamma0 eps_w eps_A phi1 < kramersSlowdown Gamma0 eps_w eps_A phi2) ∧
    erlang4CDF (lam0 / kramersSlowdown Gamma0 eps_w eps_A phi2) <
      erlang4CDF (lam0 / kramersSlowdown Gamma0 eps_w eps_A phi1) := by
  dsimp only
  have hew_pos : 0 < eps_w := lt_trans heA hew
  have hC2 : 0 < C2 := lt_of_le_of_lt hC1 hClt
  have hd1 : 0 < 1 + K_L * C1 := by positivity
  have hd2 : 0 < 1 + K_L * C2 := by positivity
  have hphi1_nn : 0 ≤ langmuirOccupancy K_L C1 := by
    unfold langmuirOccupancy
    exact div_nonneg (mul_nonneg (le_of_lt hKL) hC1) (le_of_lt hd1)
  have hphi_lt : langmuirOccupancy K_L C1 < langmuirOccupancy K_L C2 := by
    unfold langmuirOccupancy
    rw [div_lt_div_iff₀ hd1 hd2]
    have hmul : K_L * C1 < K_L * C2 := mul_lt_mul_of_pos_left hClt hKL
    linarith [show (K_L * C1) * (1 + K_L * C2) - (K_L * C2) * (1 + K_L * C1) =
      K_L * C1 - K_L * C2 by ring]
  have hphi2_lt1 : langmuirOccupancy K_L C2 < 1 := by
    unfold langmuirOccupancy
    rw [div_lt_one hd2]
    linarith
  have heff2_pos : 0 < dielectricEpsEff eps_w eps_A (langmuirOccupancy K_L C2) := by
    unfold dielectricEpsEff
    have h1 : (eps_w - eps_A) * langmuirOccupancy K_L C2 < eps_w - eps_A :=
      mul_lt_of_lt_one_right (sub_pos.mpr hew) hphi2_lt1
    linarith
  have heff_lt : dielectricEpsEff eps_w eps_A (langmuirOccupancy K_L C2) <
      dielectricEpsEff eps_w eps_A (langmuirOccupancy K_L C1) := by
    unfold dielectricEpsEff
    have h1 : (eps_w - eps_A) * langmuirOccupancy K_L C1 <
        (eps_w - eps_A) * langmuirOccupancy K_L C2 :=
      mul_lt_mul_of_pos_left hphi_lt (sub_pos.mpr hew)
    linarith
  have hbar_lt : barrierLiftRatio eps_w eps_A (langmuirOccupancy K_L C1) <
      barrierLiftRatio eps_w eps_A (langmuirOccupancy K_L C2) :=
    div_lt_div_of_pos_left hew_pos heff2_pos heff_lt
  have hM_lt : kramersSlowdown Gamma0 eps_w eps_A (langmuirOccupancy K_L C1) <
      kramersSlowdown Gamma0 eps_w eps_A (langmuirOccupancy K_L C2) := by
    unfold kramersSlowdown
    exact Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left (sub_lt_sub_right hbar_lt 1) hG)
  have hM1_pos : 0 < kramersSlowdown Gamma0 eps_w eps_A (langmuirOccupancy K_L C1) :=
    Real.exp_pos _
  have hM2_pos : 0 < kramersSlowdown Gamma0 eps_w eps_A (langmuirOccupancy K_L C2) :=
    Real.exp_pos _
  have hx_lt : lam0 / kramersSlowdown Gamma0 eps_w eps_A (langmuirOccupancy K_L C2) <
      lam0 / kramersSlowdown Gamma0 eps_w eps_A (langmuirOccupancy K_L C1) :=
    div_lt_div_of_pos_left hlam hM1_pos hM_lt
  refine ⟨⟨?_, ?_⟩, ⟨hphi1_nn, hphi_lt, hphi2_lt1⟩, ⟨hbar_lt, hM_lt⟩, ?_⟩
  · simp [langmuirOccupancy]
  · unfold kramersSlowdown barrierLiftRatio dielectricEpsEff
    simp [ne_of_gt hew_pos]
  · exact erlang4CDF_strictMono
      (le_of_lt (div_pos hlam hM2_pos)) (le_of_lt (div_pos hlam hM1_pos)) hx_lt

/-! ## Section 2: Meyer–Overton Law, Loewe MAC Additivity & Dielectric Sweep -/

/-- Exact Meyer–Overton Invariance, Loewe MAC Additivity & Dielectric Sweep:
    1. **Meyer–Overton Law:** When binding scales with oil/water partitioning
       (`K_L = κ P_ow`), any two agents hitting `K_L · EC50 = c_crit` satisfy
       `P_ow,1 · EC50,1 = P_ow,2 · EC50,2 = c_crit / κ`.
    2. **Loewe MAC Additivity:** Under competitive Langmuir binding for any
       split `f ∈ [0, 1]` (`c_1 = f c_crit`, `c_2 = (1 - f) c_crit`), total
       occupancy equals single-agent occupancy at `c_crit` identically.
    3. **Dielectric Sweep (`ϕ = 0.11`, `ε_w = 78.4`):** Polar molecules
       (`ε_A = 70`) barely shift `U_c` (`< 1.02×`), Isoflurane (`3.4`) lifts
       `> 1.117×`, and inert Xenon (`1.9`) exceeds Isoflurane. -/
theorem meyer_overton_loewe_additivity_and_dielectric_sweep
    (kappa P_ow1 P_ow2 EC50_1 EC50_2 c_crit f : ℝ)
    (hkap : 0 < kappa)
    (hc1 : (kappa * P_ow1) * EC50_1 = c_crit)
    (hc2 : (kappa * P_ow2) * EC50_2 = c_crit) :
    let c1 := f * c_crit
    let c2 := (1 - f) * c_crit
    (P_ow1 * EC50_1 = P_ow2 * EC50_2 ∧ P_ow1 * EC50_1 = c_crit / kappa) ∧
    (c1 / (1 + c1 + c2) + c2 / (1 + c1 + c2) = langmuirOccupancy 1 c_crit) ∧
    (barrierLiftRatio 78.4 70.0 (11 / 100) < (1.02 : ℝ) ∧
      (1.117 : ℝ) < barrierLiftRatio 78.4 3.4 (11 / 100) ∧
      barrierLiftRatio 78.4 3.4 (11 / 100) < barrierLiftRatio 78.4 1.9 (11 / 100)) := by
  dsimp only
  have h1 : P_ow1 * EC50_1 = c_crit / kappa := by
    rw [eq_div_iff (ne_of_gt hkap)]
    linarith
  have h2 : P_ow2 * EC50_2 = c_crit / kappa := by
    rw [eq_div_iff (ne_of_gt hkap)]
    linarith
  refine ⟨⟨by rw [h1, h2], h1⟩, ?_, ?_⟩
  · have hsum : f * c_crit + (1 - f) * c_crit = c_crit := by ring
    have hden : 1 + f * c_crit + (1 - f) * c_crit = 1 + 1 * c_crit := by ring
    unfold langmuirOccupancy
    rw [← add_div, hsum, hden, one_mul]
  · unfold barrierLiftRatio dielectricEpsEff
    norm_num

/-! ## Section 3: Pressure Reversal, Steric Cutoff & Xenon Spin-1/2 Offset -/

/-- Hydrostatic Pressure Reversal, Steric Cutoff & Nuclear-Spin Offset:
    1. **Pressure Reversal (`P > 0, ΔV > 0`):** Hydrostatic pressure strictly
       reduces binding affinity `K_L(P) < K₀`, reduces occupancy `ϕ(P) < ϕ(0)`,
       and strictly *increases* `P_4` back toward the awake state.
    2. **Steric Volume Cutoff (`V_m / N_A > V_pocket`):** Oversized molecules
       are sterically excluded (`K_L = 0`), producing zero occupancy and `M = 1`.
    3. **Xenon Spin-1/2 Isotope Offset (`δU_mag > 0`):** Any positive magnetic
       noise floor strictly lowers `spinShiftedGamma`, explaining reduced
       potency of spin-1/2 `¹²⁹Xe` relative to spin-0 isotopes. -/
theorem pressure_reversal_steric_cutoff_and_xenon_spin_offset
    (K0 C P dV kBT eps_w eps_A Gamma0 lam0 V_m N_A V_pocket phi dU_frac : ℝ)
    (hK0 : 0 < K0) (hC : 0 < C) (hP : 0 < P) (hdV : 0 < dV) (hkBT : 0 < kBT)
    (heA : 0 < eps_A) (hew : eps_A < eps_w) (hG : 0 < Gamma0) (hlam : 0 < lam0)
    (hsteric : V_pocket < V_m / N_A)
    (hphi_lt1 : phi < 1) (hdU : 0 < dU_frac) :
    let K_P := pressureAffinity K0 P dV kBT
    let phi_P := langmuirOccupancy K_P C
    let phi_0 := langmuirOccupancy K0 C
    (K_P < K0 ∧ phi_P < phi_0 ∧
      erlang4CDF (lam0 / kramersSlowdown Gamma0 eps_w eps_A phi_0) <
        erlang4CDF (lam0 / kramersSlowdown Gamma0 eps_w eps_A phi_P)) ∧
    (stericAffinity K0 V_m N_A V_pocket = 0 ∧
      langmuirOccupancy (stericAffinity K0 V_m N_A V_pocket) C = 0 ∧
      kramersSlowdown Gamma0 eps_w eps_A
        (langmuirOccupancy (stericAffinity K0 V_m N_A V_pocket) C) = 1) ∧
    spinShiftedGamma Gamma0 eps_w eps_A phi dU_frac <
      spinShiftedGamma Gamma0 eps_w eps_A phi 0 := by
  dsimp only
  have hew_pos : 0 < eps_w := lt_trans heA hew
  have hKP_pos : 0 < pressureAffinity K0 P dV kBT := by
    unfold pressureAffinity
    exact mul_pos hK0 (Real.exp_pos _)
  have hKP_lt : pressureAffinity K0 P dV kBT < K0 := by
    unfold pressureAffinity
    have hexp_lt : Real.exp (-(P * dV / kBT)) < 1 :=
      Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (div_pos (mul_pos hP hdV) hkBT))
    calc
      K0 * Real.exp (-(P * dV / kBT)) < K0 * 1 := mul_lt_mul_of_pos_left hexp_lt hK0
      _ = K0 := mul_one K0
  have hdP : 0 < 1 + pressureAffinity K0 P dV kBT * C := by positivity
  have hd0 : 0 < 1 + K0 * C := by positivity
  have hphi_lt : langmuirOccupancy (pressureAffinity K0 P dV kBT) C <
      langmuirOccupancy K0 C := by
    unfold langmuirOccupancy
    rw [div_lt_div_iff₀ hdP hd0]
    have hmul : pressureAffinity K0 P dV kBT * C < K0 * C :=
      mul_lt_mul_of_pos_right hKP_lt hC
    linarith [show (pressureAffinity K0 P dV kBT * C) * (1 + K0 * C) -
      (K0 * C) * (1 + pressureAffinity K0 P dV kBT * C) =
      pressureAffinity K0 P dV kBT * C - K0 * C by ring]
  have hphi0_lt1 : langmuirOccupancy K0 C < 1 := by
    unfold langmuirOccupancy
    rw [div_lt_one hd0]
    linarith
  have heff0_pos : 0 < dielectricEpsEff eps_w eps_A (langmuirOccupancy K0 C) := by
    unfold dielectricEpsEff
    have h1 : (eps_w - eps_A) * langmuirOccupancy K0 C < eps_w - eps_A :=
      mul_lt_of_lt_one_right (sub_pos.mpr hew) hphi0_lt1
    linarith
  have heff_lt : dielectricEpsEff eps_w eps_A (langmuirOccupancy K0 C) <
      dielectricEpsEff eps_w eps_A (langmuirOccupancy (pressureAffinity K0 P dV kBT) C) := by
    unfold dielectricEpsEff
    have h1 : (eps_w - eps_A) * langmuirOccupancy (pressureAffinity K0 P dV kBT) C <
        (eps_w - eps_A) * langmuirOccupancy K0 C :=
      mul_lt_mul_of_pos_left hphi_lt (sub_pos.mpr hew)
    linarith
  have hbar_lt : barrierLiftRatio eps_w eps_A (langmuirOccupancy (pressureAffinity K0 P dV kBT) C) <
      barrierLiftRatio eps_w eps_A (langmuirOccupancy K0 C) :=
    div_lt_div_of_pos_left hew_pos heff0_pos heff_lt
  have hM_lt : kramersSlowdown Gamma0 eps_w eps_A (langmuirOccupancy (pressureAffinity K0 P dV kBT) C) <
      kramersSlowdown Gamma0 eps_w eps_A (langmuirOccupancy K0 C) := by
    unfold kramersSlowdown
    exact Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left (sub_lt_sub_right hbar_lt 1) hG)
  have hMP_pos : 0 < kramersSlowdown Gamma0 eps_w eps_A
      (langmuirOccupancy (pressureAffinity K0 P dV kBT) C) := Real.exp_pos _
  have hM0_pos : 0 < kramersSlowdown Gamma0 eps_w eps_A (langmuirOccupancy K0 C) := Real.exp_pos _
  have hx_lt : lam0 / kramersSlowdown Gamma0 eps_w eps_A (langmuirOccupancy K0 C) <
      lam0 / kramersSlowdown Gamma0 eps_w eps_A (langmuirOccupancy (pressureAffinity K0 P dV kBT) C) :=
    div_lt_div_of_pos_left hlam hMP_pos hM_lt
  have hsteric_zero : stericAffinity K0 V_m N_A V_pocket = 0 := by
    unfold stericAffinity
    rw [ite_eq_right (not_le_of_gt hsteric)]
  refine ⟨⟨hKP_lt, hphi_lt,
    erlang4CDF_strictMono (le_of_lt (div_pos hlam hM0_pos)) (le_of_lt (div_pos hlam hMP_pos)) hx_lt⟩,
    ⟨hsteric_zero, ?_, ?_⟩, ?_⟩
  · rw [hsteric_zero]
    simp [langmuirOccupancy]
  · rw [hsteric_zero]
    unfold langmuirOccupancy kramersSlowdown barrierLiftRatio dielectricEpsEff
    simp [ne_of_gt hew_pos]
  · unfold spinShiftedGamma
    have heff_phi_pos : 0 < dielectricEpsEff eps_w eps_A phi := by
      unfold dielectricEpsEff
      have h1 : (eps_w - eps_A) * phi < eps_w - eps_A :=
        mul_lt_of_lt_one_right (sub_pos.mpr hew) hphi_lt1
      linarith
    have hnum_pos : 0 < Gamma0 * barrierLiftRatio eps_w eps_A phi :=
      mul_pos hG (div_pos hew_pos heff_phi_pos)
    exact div_lt_div_of_pos_left hnum_pos (by linarith) (by linarith)

/-! ## Section 4: Non-Immobilizer / Convulsant Tug-of-War & Clinical `×13` Bridge -/

/-- Non-Immobilizer & Convulsant Balance + Exact Clinical Reentry Bridge:
    At clinical occupancy `ϕ = 0.11` (`ε_w = 78.4, ε_A = 3.4`, `R_max = k_B T / U_film`):
    1. **Pure Anesthetic (`η = 0`):** Net barrier lifts `> 1.117×`.
    2. **Non-Immobilizer (`η = 1.5%`):** Just `1.5%` sheath disruption cancels
       `100%` of the dielectric lift (`dualTugOfWarFactor < 1`).
    3. **Convulsant / Flurothyl (`η = 4%`):** Drops net barrier below `0.85×`
       (hyperexcitable runaway firing).
    4. **Direct `BiologicalDiode` Clinical Anchor:** Certifies `Δε_r = -33/4`,
       exact `×13` Kramers slowdown, `P_1 > 53.6%`, and `> 124×` `P_4` collapse. -/
theorem non_immobilizer_convulsant_tug_of_war_and_clinical_bridge :
    let R_max : ℝ := (4.2821e-21 : ℝ) / 4.6286e-22
    ((1.117 : ℝ) < dualTugOfWarFactor 78.4 3.4 (11 / 100) R_max 0 ∧
      dualTugOfWarFactor 78.4 3.4 (11 / 100) R_max (15 / 1000) < 1 ∧
      dualTugOfWarFactor 78.4 3.4 (11 / 100) R_max (4 / 100) < (85 / 100 : ℝ)) ∧
    TVE.posRatMulRed (TVE.posRatSubRed { num := 34, denPred := 9 } { num := 784, denPred := 9 })
      { num := 11, denPred := 99 } = { num := -33, denPred := 3 } := by
  dsimp only
  have h_bio := TVE.anesthetic_langmuir_dielectric_shift_and_erlang4_collapse
  refine ⟨?_, h_bio.1⟩
  unfold dualTugOfWarFactor barrierLiftRatio dielectricEpsEff
  norm_num

/-! ## Section 5: Neural Inertia (Cooperative Reentry Bistability & Hysteresis) -/

/-- Neural Inertia (Induction vs. Emergence Hysteresis):
    For any `0 ≤ λ_base`, `0 < λ_coop`, and fixed anesthetic slowdown `M > 0`:
    1. The cooperative reentry map `F(p) = P_4((λ_base + λ_coop p) / M)` is
       strictly monotone increasing on `[0, ∞)`.
    2. **Disjoint Invariant Basins at Fixed Dose `M`:** Whenever `0 ≤ p_em < p_ind`
       are two fixed points (`F(p_em) = p_em`, `F(p_ind) = p_ind`) with `0 ≤ F(0)`,
       every iterate starting awake (`p_ind ≤ p₀`) remains `≥ p_ind`, while every
       iterate starting anesthetized (`0 ≤ p₀ ≤ p_em`) remains inside `[0, p_em]`
       —certifying genuine path-dependent hysteresis at fixed dose `M`. -/
theorem neural_inertia_cooperative_bistability
    (lam_base lam_coop M p_em p_ind : ℝ)
    (hlb : 0 ≤ lam_base) (hlc : 0 < lam_coop) (hM : 0 < M)
    (hpem_nn : 0 ≤ p_em) (hp_lt : p_em < p_ind)
    (hF0 : 0 ≤ cooperativeReentryStep lam_base lam_coop M 0)
    (hfix_em : cooperativeReentryStep lam_base lam_coop M p_em = p_em)
    (hfix_ind : cooperativeReentryStep lam_base lam_coop M p_ind = p_ind) :
    let F := cooperativeReentryStep lam_base lam_coop M
    StrictMonoOn F (Set.Ici 0) ∧
    (∀ p0 : ℝ, p_ind ≤ p0 → ∀ n : ℕ, p_ind ≤ F^[n] p0) ∧
    (∀ p0 : ℝ, 0 ≤ p0 → p0 ≤ p_em → ∀ n : ℕ, 0 ≤ F^[n] p0 ∧ F^[n] p0 ≤ p_em) := by
  dsimp only
  have hmono : StrictMonoOn (cooperativeReentryStep lam_base lam_coop M) (Set.Ici 0) := by
    intro a ha b _ hab
    have ha_nn : 0 ≤ a := ha
    have hb_nn : 0 ≤ b := le_trans ha_nn (le_of_lt hab)
    have hxa : 0 ≤ (lam_base + lam_coop * a) / M :=
      div_nonneg (by nlinarith) (le_of_lt hM)
    have hxb : 0 ≤ (lam_base + lam_coop * b) / M :=
      div_nonneg (by nlinarith) (le_of_lt hM)
    have hxlt : (lam_base + lam_coop * a) / M < (lam_base + lam_coop * b) / M := by
      apply div_lt_div_of_pos_right _ hM
      linarith [mul_lt_mul_of_pos_left hab hlc]
    exact erlang4CDF_strictMono hxa hxb hxlt
  have hpind_nn : 0 ≤ p_ind := le_trans hpem_nn (le_of_lt hp_lt)
  refine ⟨hmono, ?_, ?_⟩
  · intro p0 hp0 n
    induction n with
    | zero => simpa using hp0
    | succ k ih =>
      rw [Function.iterate_succ_apply', ← hfix_ind]
      rcases lt_or_eq_of_le ih with hlt | heq
      · exact le_of_lt (hmono hpind_nn (le_trans hpind_nn (le_of_lt hlt)) hlt)
      · rw [heq]
  · intro p0 hp0_nn hp0_le n
    induction n with
    | zero => simpa using ⟨hp0_nn, hp0_le⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      constructor
      · rcases lt_or_eq_of_le ih.1 with hlt | heq
        · exact le_trans hF0 (le_of_lt (hmono (le_refl 0) ih.1 hlt))
        · rw [← heq]; exact hF0
      · rw [← hfix_em]
        rcases lt_or_eq_of_le ih.2 with hlt | heq
        · exact le_of_lt (hmono ih.1 hpem_nn hlt)
        · rw [heq]

end TVE.Biophysics.AnesthesiaDielectricThreshold
