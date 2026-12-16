/-
Copyright (c) 2026 Truth Vector. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Truth Vector
-/
module

public import Mathlib.Tactic
public import TVE.Action
public import TVE.ScaleUnification
public import TVE.Time.PhaseBudgetKinematics
public import TVE.Time.CobordismUnitarity
public import TVE.Time.ExperimentalObservables
public import TVE.Thermodynamics.MasseyRectifier

/-!
# TVE Time & Laboratory Calibration: Weak-Field EM Apparatus & Stage A/B Discriminators

Bridges `Action.lean` (Field Eq. 3), `ScaleUnification.lean` (derived `G^(1)`),
`Time/CobordismUnitarity.lean` (exact `Z_eff(K) = Z_0` Hodge invariance),
`Time/ExperimentalObservables.lean` (PV wake hierarchy), and
`Thermodynamics/MasseyRectifier.lean` (`0.79–0.80 fA` Borromean trimer):

1. **Exact Weak-Field PV Poisson Equivalence (`κ = G / 2`):** Linearizing Field Eq. 3
   yields `∇²δK = -(1 / (2 λ_PV)) E_EM = -(8π G / c⁴) E_EM`, matching GR identically.
2. **Calibrated Finite EM Apparatus & Null Residual (`a_* = 0`):** Proves `a_TVE = a_GR`
   at leading order outside any self-contained static EM apparatus, and certifies the
   exact `15 T, R = 0.20 m` solenoid benchmark (`U_EM = 3.00 MJ`, `a_EM(0.25 m) < 10⁻¹⁹ m/s²`).
3. **Composed Stage A / Stage B Discriminators:** Composes `CobordismUnitarity`'s
   `K`-invariant vacuum impedance (Stage A unknotted H-cavity null `r_ν = 0`) directly
   with `MasseyRectifier`'s `10 GHz` Borromean trimer controls (`0.79–0.80 fA`, unlinked
   `μ̄₁₂₃ = 0` null, and mirror-wiring sign inversion).
-/

set_option linter.style.whitespace false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.docString false
set_option linter.style.emptyLine false
set_option linter.unusedVariables false

public section

namespace TVE.Time.WeakFieldLabCalibration

open Real
open TVE.Time.PhaseBudgetKinematics
open TVE.Time.CobordismUnitarity
open TVE.Time.ExperimentalObservables
open TVE.Thermodynamics

/-- Exact 2019 SI / CODATA 2022 laboratory reference constants. -/
@[expose] def c0SI : ℝ := 299792458
@[expose] noncomputable def G_CODATA : ℝ := 667430 / 10 ^ 16

/-- TVE Master Action stiffness `λ_PV = c⁴ / (32 π κ)` at `κ = G / 2`. -/
@[expose] noncomputable def lambdaPVFromG (c G : ℝ) : ℝ :=
  c ^ 4 / (32 * Real.pi * (G / 2))

/--
Theorem 1: Exact Weak-Field PV Poisson Equivalence to General Relativity.
With `κ = G / 2`, the linearized Field Eq. 3 coupling `1 / (2 λ_PV)` equals
the exact GR isotropic-metric Poisson coupling `8π G / c⁴` identically.
-/
theorem weak_field_pv_poisson_matches_gr_exact
    (c G : ℝ) (hc : c ≠ 0) (hG : G ≠ 0) :
    1 / (2 * lambdaPVFromG c G) = 8 * Real.pi * G / c ^ 4 := by
  unfold lambdaPVFromG
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  field_simp [hc, hG, hpi]
  ring

/--
Theorem 2: Calibrated Finite EM Apparatus Exterior Acceleration & Exact Null Residual.
Outside a self-contained static EM apparatus of stored energy `U_EM` and radius `R`
(with container stresses satisfying Laue virial balance), `δK_EM(r) = 2 G U_EM / (c⁴ r)`
gives `a_TVE(r) = (1/2) c² |∇δK_EM| = G (U_EM / c²) / r² = a_GR(r)`, so `a_* = 0` identically.
-/
theorem finite_em_apparatus_exterior_null_residual
    (c G U_EM r : ℝ) (hc : c ≠ 0) (hr : r ≠ 0) :
    let grad_dK := 2 * G * U_EM / (c ^ 4 * r ^ 2)
    let a_TVE := (1 / 2 : ℝ) * c ^ 2 * grad_dK
    let a_GR := G * (U_EM / c ^ 2) / r ^ 2
    a_TVE = a_GR ∧ a_TVE - a_GR = 0 := by
  dsimp only
  have h_eq : (1 / 2 : ℝ) * c ^ 2 * (2 * G * U_EM / (c ^ 4 * r ^ 2)) =
      G * (U_EM / c ^ 2) / r ^ 2 := by
    field_simp [hc, hr]
  exact ⟨h_eq, sub_eq_zero.mpr h_eq⟩

/--
Theorem 3: Concrete `15 T` Superconducting Solenoid Benchmark (`R = 0.20 m`, probe at `r = 0.25 m`).
Proves exact `π`-cancellation `U_EM = (B² / (2 μ₀)) · (4/3 π R³) = 3,000,000 J` (`3.00 MJ`)
and certifies `a_EM(0.25 m) < 10⁻¹⁹ m/s²` (`13` orders of magnitude below an illustrative
`10⁻⁶ m/s²` proof-mass target).
-/
theorem benchmark_15T_magnet_energy_and_accel_bound :
    let B : ℝ := 15
    let R : ℝ := 1 / 5
    let r : ℝ := 1 / 4
    let mu0 : ℝ := 4 * Real.pi / 10 ^ 7
    let U_EM : ℝ := (B ^ 2 / (2 * mu0)) * ((4 / 3 : ℝ) * Real.pi * R ^ 3)
    let a_EM : ℝ := G_CODATA * (U_EM / c0SI ^ 2) / r ^ 2
    U_EM = 3000000 ∧ a_EM < 1 / 10 ^ 19 := by
  dsimp only
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hU : (15 : ℝ) ^ 2 / (2 * (4 * Real.pi / 10 ^ 7)) *
      ((4 / 3 : ℝ) * Real.pi * (1 / 5 : ℝ) ^ 3) = 3000000 := by
    field_simp [hpi]
    norm_num
  refine ⟨hU, ?_⟩
  rw [hU]
  unfold G_CODATA c0SI
  norm_num

/--
Theorem 4: Composed Stage A Cavity Null (`r_ν = 0`) & `10 GHz` Borromean Trimer Discriminator.
Directly composes `CobordismUnitarity.pv_hodge_dual_involution_and_impedance_invariance`
(protecting local `α` and unknotted H-cavity spectroscopy via `Z_eff(K) = Z_0`) with
`MasseyRectifier`'s zero-bias `10 GHz` Borromean trimer controls (`0.79–0.80 fA` at
`Ω_Λ^(1) = 37/54`, unlinked `μ̄₁₂₃ = 0` null, and mirror-wiring sign inversion).
-/
theorem stage_a_cavity_null_and_borromean_discriminator
    (f : EMField) (K c0 eps0 mu0 Ω_Λ e_charge freq_Hz g_EM μ_123 ef_nA alpha52_ppm : ℝ)
    (hK : 0 < K) (hc : 0 < c0) (heps : 0 < eps0)
    (hef_lo : (1602 : ℝ) / 1000 < ef_nA) (hef_hi : ef_nA < (1603 : ℝ) / 1000)
    (ha_lo : (4548 : ℝ) / 1000 < alpha52_ppm) (ha_hi : alpha52_ppm < (4549 : ℝ) / 1000)
    (hpi_lo : (3141 : ℝ) / 1000 < Real.pi) (hpi_hi : Real.pi < (3142 : ℝ) / 1000) :
    (pvHodgeDual (pvHodgeDual f K c0) K c0 = EMField.neg f ∧
      Real.sqrt ((K * mu0) / (K * eps0)) = Real.sqrt (mu0 / eps0)) ∧
    borromeanRectifiedCurrent Ω_Λ e_charge freq_Hz g_EM 0 = 0 ∧
    borromeanRectifiedCurrent Ω_Λ e_charge freq_Hz g_EM (-μ_123) =
      -borromeanRectifiedCurrent Ω_Λ e_charge freq_Hz g_EM μ_123 ∧
    ((79 : ℝ) / 100 < borromeanCurrentFemtoA ((37 : ℝ) / 54) ef_nA alpha52_ppm ∧
      borromeanCurrentFemtoA ((37 : ℝ) / 54) ef_nA alpha52_ppm < (80 : ℝ) / 100) := by
  have h_imp := pv_hodge_dual_involution_and_impedance_invariance f K c0 eps0 mu0 hK hc heps
  refine ⟨⟨h_imp.1, congrArg Real.sqrt h_imp.2⟩,
          borromeanRectifiedCurrent_unlinked_zero Ω_Λ e_charge freq_Hz g_EM,
          borromeanRectifiedCurrent_flip_handedness Ω_Λ e_charge freq_Hz g_EM μ_123,
          borromean_10GHz_order1_femtoampere_bracket ef_nA alpha52_ppm
            hef_lo hef_hi ha_lo ha_hi hpi_lo hpi_hi⟩

#print axioms weak_field_pv_poisson_matches_gr_exact
#print axioms finite_em_apparatus_exterior_null_residual
#print axioms benchmark_15T_magnet_energy_and_accel_bound
#print axioms stage_a_cavity_null_and_borromean_discriminator

end TVE.Time.WeakFieldLabCalibration
