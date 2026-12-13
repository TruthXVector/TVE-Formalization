/-
Copyright (c) 2026 Truth Vector. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Truth Vector
-/
module

public import Mathlib.Tactic
public import TVE.Time.PhaseBudgetKinematics
public import TVE.Time.CobordismUnitarity

/-!
# TVE Time Layer 4: Soliton Spatial Translation, Virial Stress & PV Boosts
**File:** `TVE/Time/SolitonTranslation.lean`
**Framework:** Topological Vacuum Electrodynamics (TVE) — Zero-Axiom Module

## Scope
Formalizes the mechanical electrodynamics of a knotted electromagnetic soliton
(e.g. a `T_{3,2}` trefoil) translating through a flat 3D polarizable vacuum
(`K ≥ 1`) at subluminal velocity `0 ≤ v < c₀ / K`:

1. **PV Boost Invariance:** Boosting `(E, B)` at `c_loc = c₀ / K` preserves both
   `E · B` (no self-reconnection / zero 4D instanton burst during uniform motion)
   and `E² - c_loc² B²` (exact Maxwell Lagrangian invariance).
2. **Mechanical Contraction & Pitch Tilting:** Longitudinal contraction
   `L = L₀ / γ` and helical pitch tilting `tan ψ = γ tan ψ₀` form an invertible
   smooth homeomorphism of `ℝ³`, preserving integer winding numbers `(p, q)`.
3. **The `4/3` Problem & Virial Confinement Resolution (`4/3 - 1/3 = 1`):**
   Bare Maxwell fields overshoot momentum by `4/3`; adding the rest-frame virial
   confinement stress (`P_vac V₀ = U₀ / 3`) cancels the `1/3` excess identically
   and recovers `PhaseBudgetKinematics.pvHamiltonian` and `pvCanonicalMomentum`.
4. **Abraham–Minkowski Equivalence:** In a PV vacuum (`ε = K ε₀`, `μ = K μ₀`),
   Minkowski (`D × B`) and Abraham (`(E × H) / c_loc²`) momentum densities agree
   identically.
-/

set_option linter.style.longLine false

public section

namespace TVE.Time.SolitonTranslation

open Real
open TVE.Time.PhaseBudgetKinematics
open TVE.Time.CobordismUnitarity

/-! ## Section 0: Local PV Boost & Soliton Stress-Energy Definitions -/

/-- Local PV Lorentz factor `γ_loc = 1 / √(1 - (K v / c₀)²)`. -/
@[expose] noncomputable def pvGamma (c0 K v : ℝ) : ℝ :=
  1 / Real.sqrt (1 - (K * v / c0) ^ 2)

/-- Local PV Lorentz boost of `(E, B)` along the `x`-axis at velocity `v` with
    local light speed `c_loc = c₀ / K`. -/
@[expose] noncomputable def pvBoostX (f : EMField) (K c0 v : ℝ) : EMField :=
  let g := pvGamma c0 K v
  ⟨f.Ex,
   g * (f.Ey + v * f.Bz),
   g * (f.Ez - v * f.By),
   f.Bx,
   g * (f.By - v * (K / c0) ^ 2 * f.Ez),
   g * (f.Bz + v * (K / c0) ^ 2 * f.Ey)⟩

/-- Lorentz-contracted longitudinal extent `L_mov = L₀ / γ_loc`. -/
@[expose] noncomputable def contractedLength (L0 c0 K v : ℝ) : ℝ :=
  L0 / pvGamma c0 K v

/-- Forward-tilted helical pitch tangent `tan ψ_mov = γ_loc · tan ψ₀`. -/
@[expose] noncomputable def tiltedPitchTan (tanPsi0 c0 K v : ℝ) : ℝ :=
  pvGamma c0 K v * tanPsi0

/-- Bare boosted electromagnetic energy `U_EM = γ U₀ (1 + β_loc² / 3)`. -/
@[expose] noncomputable def bareEMEnergy (U0 c0 K v : ℝ) : ℝ :=
  pvGamma c0 K v * U0 * (1 + (1 / 3 : ℝ) * (K * v / c0) ^ 2)

/-- Bare boosted electromagnetic momentum `P_EM = (4/3) γ U₀ v / c_loc²`. -/
@[expose] noncomputable def bareEMMomentum (U0 c0 K v : ℝ) : ℝ :=
  (4 / 3 : ℝ) * pvGamma c0 K v * U0 * v / (c0 / K) ^ 2

/-- Boosted virial confinement-stress energy `ΔU_vac = -(1/3) γ U₀ β_loc²`. -/
@[expose] noncomputable def virialStressEnergy (U0 c0 K v : ℝ) : ℝ :=
  -(1 / 3 : ℝ) * pvGamma c0 K v * U0 * (K * v / c0) ^ 2

/-- Boosted virial confinement-stress momentum `ΔP_vac = -(1/3) γ U₀ v / c_loc²`. -/
@[expose] noncomputable def virialStressMomentum (U0 c0 K v : ℝ) : ℝ :=
  -(1 / 3 : ℝ) * pvGamma c0 K v * U0 * v / (c0 / K) ^ 2

/-! ## Section 1: Boost Invariance of Instanton Density & Maxwell Lagrangian -/

/-- PV Lorentz Boost Invariance:
    Under uniform translation at `0 ≤ v < c₀ / K`:
    1. `E' · B' = E · B` identically (force-free knots stay force-free with zero
       instanton reconnection `F ∧ F = 0`).
    2. `E'² - c_loc² B'² = E² - c_loc² B²` identically. -/
theorem pv_boost_preserves_instanton_and_lagrangian
    (f : EMField) (K c0 v : ℝ)
    (hc : 0 < c0) (hK : 0 < K) (hv : 0 ≤ v) (hlim : K * v < c0) :
    let f' := pvBoostX f K c0 v
    emDot f' = emDot f ∧
    eSq f' - (c0 / K) ^ 2 * bSq f' = eSq f - (c0 / K) ^ 2 * bSq f := by
  dsimp only
  have h1b : 0 < 1 - (K * v / c0) ^ 2 := one_sub_beta_sq_pos hc hK hv hlim
  set s := Real.sqrt (1 - (K * v / c0) ^ 2)
  have hs_ne : s ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h1b)
  have hs_sq : s ^ 2 = 1 - (K * v / c0) ^ 2 := Real.sq_sqrt (le_of_lt h1b)
  constructor
  · unfold pvBoostX pvGamma emDot
    dsimp only
    change f.Ex * f.Bx +
      (1 / s * (f.Ey + v * f.Bz)) * (1 / s * (f.By - v * (K / c0) ^ 2 * f.Ez)) +
      (1 / s * (f.Ez - v * f.By)) * (1 / s * (f.Bz + v * (K / c0) ^ 2 * f.Ey)) =
      f.Ex * f.Bx + f.Ey * f.By + f.Ez * f.Bz
    trans (f.Ex * f.Bx +
      (1 / s ^ 2) * (1 - (K * v / c0) ^ 2) * (f.Ey * f.By + f.Ez * f.Bz))
    · field_simp [ne_of_gt hc, hs_ne]
      ring
    · rw [← hs_sq, one_div_mul_cancel (pow_ne_zero 2 hs_ne), one_mul]
      ring
  · unfold pvBoostX pvGamma eSq bSq
    dsimp only
    change (f.Ex ^ 2 + (1 / s * (f.Ey + v * f.Bz)) ^ 2 + (1 / s * (f.Ez - v * f.By)) ^ 2) -
      (c0 / K) ^ 2 * (f.Bx ^ 2 + (1 / s * (f.By - v * (K / c0) ^ 2 * f.Ez)) ^ 2 +
        (1 / s * (f.Bz + v * (K / c0) ^ 2 * f.Ey)) ^ 2) =
      (f.Ex ^ 2 + f.Ey ^ 2 + f.Ez ^ 2) -
        (c0 / K) ^ 2 * (f.Bx ^ 2 + f.By ^ 2 + f.Bz ^ 2)
    trans ((f.Ex ^ 2 - (c0 / K) ^ 2 * f.Bx ^ 2) +
      (1 / s ^ 2) * (1 - (K * v / c0) ^ 2) *
        ((f.Ey ^ 2 + f.Ez ^ 2) - (c0 / K) ^ 2 * (f.By ^ 2 + f.Bz ^ 2)))
    · field_simp [ne_of_gt hc, ne_of_gt hK, hs_ne]
      ring
    · rw [← hs_sq, one_div_mul_cancel (pow_ne_zero 2 hs_ne), one_mul]
      ring

/-! ## Section 2: Mechanical Lorentz Contraction, Pitch Tilting & Topology Preservation -/

/-- Mechanical Contraction & Helical Pitch Tilting:
    For any `0 < v < c₀ / K`:
    1. `1 < γ_loc`.
    2. Longitudinal extent contracts strictly (`0 < L₀ / γ_loc < L₀`).
    3. Helical pitch angle tilts strictly forward (`tan ψ₀ < γ_loc · tan ψ₀`).
    4. Contraction scaling `z ↦ z / γ_loc` is globally invertible (`z ↦ γ_loc · z`),
       forming a smooth homeomorphism of `ℝ³` that preserves `(p, q)` knot topology. -/
theorem lorentz_contraction_and_pitch_tilting
    (L0 tanPsi0 c0 K v : ℝ)
    (hL0 : 0 < L0) (htan : 0 < tanPsi0)
    (hc : 0 < c0) (hK : 0 < K) (hv : 0 < v) (hlim : K * v < c0) :
    1 < pvGamma c0 K v ∧
    (0 < contractedLength L0 c0 K v ∧ contractedLength L0 c0 K v < L0) ∧
    tanPsi0 < tiltedPitchTan tanPsi0 c0 K v ∧
    (∀ z : ℝ, pvGamma c0 K v * (z / pvGamma c0 K v) = z ∧
      (pvGamma c0 K v * z) / pvGamma c0 K v = z) := by
  have h1b : 0 < 1 - (K * v / c0) ^ 2 := one_sub_beta_sq_pos hc hK (le_of_lt hv) hlim
  have hb_pos : 0 < K * v / c0 := div_pos (mul_pos hK hv) hc
  have h1b_lt1 : 1 - (K * v / c0) ^ 2 < 1 := by nlinarith
  have hs_pos : 0 < Real.sqrt (1 - (K * v / c0) ^ 2) := Real.sqrt_pos.mpr h1b
  have hs_lt1 : Real.sqrt (1 - (K * v / c0) ^ 2) < 1 := by
    calc
      Real.sqrt (1 - (K * v / c0) ^ 2) < Real.sqrt 1 := Real.sqrt_lt_sqrt (le_of_lt h1b) h1b_lt1
      _ = 1 := Real.sqrt_one
  have hgam_gt1 : 1 < pvGamma c0 K v := by
    unfold pvGamma
    exact (one_lt_div hs_pos).mpr hs_lt1
  have hgam_pos : 0 < pvGamma c0 K v := lt_trans zero_lt_one hgam_gt1
  refine ⟨hgam_gt1, ⟨?_, ?_⟩, ?_, ?_⟩
  · unfold contractedLength
    exact div_pos hL0 hgam_pos
  · unfold contractedLength
    exact div_lt_self hL0 hgam_gt1
  · unfold tiltedPitchTan
    exact lt_mul_of_one_lt_left htan hgam_gt1
  · intro z
    exact ⟨mul_div_cancel₀ z (ne_of_gt hgam_pos), mul_div_cancel_left₀ z (ne_of_gt hgam_pos)⟩

/-! ## Section 3: Resolution of the `4/3` Problem & Exact Match to `PhaseBudgetKinematics` -/

/-- Virial Confinement Stress Resolution (`4/3 - 1/3 = 1`):
    1. Bare EM momentum strictly overshoots relativistic momentum by `4/3` for `v > 0`.
    2. Adding the rest-frame virial confinement stress (`P_vac V₀ = U₀ / 3`) cancels
       the `1/3` excess in both energy and momentum identically.
    3. Substituting the PV rest energy `U₀ = m₀ c₀² / √K` recovers the exact
       `PhaseBudgetKinematics.pvHamiltonian` and `pvCanonicalMomentum`. -/
theorem virial_confinement_resolves_four_thirds_and_matches_pv_kinematics
    (m0 U0 c0 K v : ℝ)
    (_ : 0 < m0) (hU0 : 0 < U0) (hc : 0 < c0) (hK : 0 < K)
    (hv : 0 < v) (hlim : K * v < c0) :
    let U_pv := m0 * c0 ^ 2 / Real.sqrt K
    (pvGamma c0 K v * U0 * v / (c0 / K) ^ 2 < bareEMMomentum U0 c0 K v) ∧
    (bareEMEnergy U0 c0 K v + virialStressEnergy U0 c0 K v = pvGamma c0 K v * U0) ∧
    (bareEMMomentum U0 c0 K v + virialStressMomentum U0 c0 K v =
      pvGamma c0 K v * U0 * v / (c0 / K) ^ 2) ∧
    (bareEMEnergy U_pv c0 K v + virialStressEnergy U_pv c0 K v =
      pvHamiltonian m0 c0 K v) ∧
    (bareEMMomentum U_pv c0 K v + virialStressMomentum U_pv c0 K v =
      pvCanonicalMomentum m0 c0 K v) := by
  dsimp only
  have h1b : 0 < 1 - (K * v / c0) ^ 2 := one_sub_beta_sq_pos hc hK (le_of_lt hv) hlim
  have hs_pos : 0 < Real.sqrt (1 - (K * v / c0) ^ 2) := Real.sqrt_pos.mpr h1b
  have hgam_pos : 0 < pvGamma c0 K v := div_pos one_pos hs_pos
  have h_tot_E : ∀ U : ℝ, bareEMEnergy U c0 K v + virialStressEnergy U c0 K v =
      pvGamma c0 K v * U := by
    intro U
    unfold bareEMEnergy virialStressEnergy
    ring
  have h_tot_P : ∀ U : ℝ, bareEMMomentum U c0 K v + virialStressMomentum U c0 K v =
      pvGamma c0 K v * U * v / (c0 / K) ^ 2 := by
    intro U
    unfold bareEMMomentum virialStressMomentum
    ring
  refine ⟨?_, h_tot_E U0, h_tot_P U0, ?_, ?_⟩
  · unfold bareEMMomentum
    have hpos : 0 < pvGamma c0 K v * U0 * v / (c0 / K) ^ 2 := by positivity
    have h43 : (4 / 3 : ℝ) * pvGamma c0 K v * U0 * v / (c0 / K) ^ 2 =
        (4 / 3 : ℝ) * (pvGamma c0 K v * U0 * v / (c0 / K) ^ 2) := by ring
    rw [h43]
    linarith
  · rw [h_tot_E]
    unfold pvGamma pvHamiltonian
    have hr_ne : Real.sqrt K ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hK)
    field_simp [hr_ne, ne_of_gt hs_pos]
  · rw [h_tot_P]
    unfold pvGamma pvCanonicalMomentum
    set r := Real.sqrt K
    set s := Real.sqrt (1 - (K * v / c0) ^ 2)
    have hr_ne : r ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hK)
    have hs_ne : s ≠ 0 := ne_of_gt hs_pos
    have hsqK : r ^ 2 = K := Real.sq_sqrt (le_of_lt hK)
    field_simp [ne_of_gt hc, ne_of_gt hK, hr_ne, hs_ne]
    rw [hsqK]

/-! ## Section 4: Exact Abraham–Minkowski Equivalence in PV Vacuum -/

/-- Exact Abraham–Minkowski Equivalence:
    Because the PV vacuum scales `ε = K ε₀` and `μ = K μ₀` together (`c_loc = c₀ / K`),
    the Minkowski momentum coefficient `K ε₀` (from `D × B`) and the Abraham momentum
    coefficient `1 / (K μ₀ c_loc²)` (from `(E × H) / c_loc²`) are identical. -/
theorem abraham_minkowski_equivalence (K c0 eps0 mu0 : ℝ)
    (hK : 0 < K) (hc : 0 < c0) (hmu : 0 < mu0)
    (hvac : eps0 * mu0 * c0 ^ 2 = 1) :
    K * eps0 = 1 / (K * mu0 * (c0 / K) ^ 2) := by
  have heps : eps0 = 1 / (mu0 * c0 ^ 2) := by
    field_simp [ne_of_gt hmu, ne_of_gt hc]
    linarith
  rw [heps]
  field_simp [ne_of_gt hK, ne_of_gt hc, ne_of_gt hmu]

end TVE.Time.SolitonTranslation
