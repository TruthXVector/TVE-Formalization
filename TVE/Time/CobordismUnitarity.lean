/-
Copyright (c) 2026 Truth Vector. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Truth Vector
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic
public import TVE.Time.PhaseBudgetKinematics

/-!
# TVE Time Layer 2: 3+1D Optical Cobordism, Instanton Law & Hodge Duality
**File:** `TVE/Time/CobordismUnitarity.lean`
**Framework:** Topological Vacuum Electrodynamics (TVE) — Zero-Axiom Module

## Scope
Integrates time as a causally foliated 3+1D optical cobordism atop
`PhaseBudgetKinematics.lean` without sacrificing the flat 3D PV substrate:

1. **Optical Metric Equivalence:** `ds² = K⁻¹ c₀² dt² - K (dx² + dy² + dz²)`
   matches `PhaseBudgetKinematics.properTimeRate` identically and remains
   strictly timelike (`ds² > 0`) for `v < c₀ / K`, preventing 3D knots from
   untying via backward-in-time folds.
2. **Covariant Maxwell ≡ Puthoff PV:** `-(1/4μ₀) √(-g) F_μν F^μν` reduces
   identically to `(1/2)(K ε₀ E² - B² / (K μ₀))` for all `K > 0`.
3. **4D Instanton–Helicity Law:** `(1/4) ε^{μναβ} F_μν F_αβ · c₀ = -2 (E · B)`
   is strictly independent of `K` and vanishes on Order-1 force-free Beltrami
   modes (`E · B = 0`).
4. **Exact Hodge Duality (`⋆_g² = -1`) & Chirality Conservation:** Because
   vacuum wave impedance `Z = √((K μ₀)/(K ε₀)) = Z₀` is `K`-invariant, continuous
   duality rotations `F(θ) = cos θ · F + sin θ · (⋆_g F)` strictly preserve PV
   energy density and Poynting momentum for arbitrary `K(r, t) > 0`.
-/

set_option linter.style.longLine false

public section

namespace TVE.Time.CobordismUnitarity

open Real
open TVE.Time.PhaseBudgetKinematics

/-! ## Section 0: 3+1D Optical Metric & Electromagnetic Field Bundle -/

/-- Local electromagnetic field components `(E, B)` at a 3+1D point. -/
structure EMField where
  Ex : ℝ
  Ey : ℝ
  Ez : ℝ
  Bx : ℝ
  By : ℝ
  Bz : ℝ

/-- Negation of an electromagnetic field bundle. -/
@[expose] def EMField.neg (f : EMField) : EMField :=
  ⟨-f.Ex, -f.Ey, -f.Ez, -f.Bx, -f.By, -f.Bz⟩

/-- Electric squared norm `E²`. -/
@[expose] def eSq (f : EMField) : ℝ :=
  f.Ex ^ 2 + f.Ey ^ 2 + f.Ez ^ 2

/-- Magnetic squared norm `B²`. -/
@[expose] def bSq (f : EMField) : ℝ :=
  f.Bx ^ 2 + f.By ^ 2 + f.Bz ^ 2

/-- Instanton scalar `E · B`. -/
@[expose] def emDot (f : EMField) : ℝ :=
  f.Ex * f.Bx + f.Ey * f.By + f.Ez * f.Bz

/-- Poynting cross-product components `(E × B)`. -/
@[expose] def poyntingX (f : EMField) : ℝ := f.Ey * f.Bz - f.Ez * f.By
@[expose] def poyntingY (f : EMField) : ℝ := f.Ez * f.Bx - f.Ex * f.Bz
@[expose] def poyntingZ (f : EMField) : ℝ := f.Ex * f.By - f.Ey * f.Bx

/-- Diagonal entries of the 3+1D PV optical metric `g_μν = diag(K⁻¹, -K, -K, -K)`. -/
@[expose] noncomputable def pvMetricDiag (K : ℝ) : Fin 4 → ℝ
  | 0 => 1 / K
  | 1 => -K
  | 2 => -K
  | 3 => -K

/-- Diagonal entries of the inverse optical metric `g^{μν} = diag(K, -K⁻¹, -K⁻¹, -K⁻¹)`. -/
@[expose] noncomputable def pvInvMetricDiag (K : ℝ) : Fin 4 → ℝ
  | 0 => K
  | 1 => -(1 / K)
  | 2 => -(1 / K)
  | 3 => -(1 / K)

/-- 3+1D optical line element squared `ds² = K⁻¹ c₀² dt² - K (dx² + dy² + dz²)`. -/
@[expose] noncomputable def pvOpticalLineElementSq (K c0 dt dx dy dz : ℝ) : ℝ :=
  (1 / K) * c0 ^ 2 * dt ^ 2 - K * (dx ^ 2 + dy ^ 2 + dz ^ 2)

/-- 4D covariant Maxwell invariant `F_μν F^{μν}` in `g_μν = diag(K⁻¹, -K, -K, -K)`:
    `F_0i = E_i / c₀` contributes `2 * K * (-1/K) * (E² / c₀²) = -2 E² / c₀²`,
    `F_ij = -ε_ijk B_k` contributes `2 * (-1/K)² * B² = 2 B² / K²`. -/
@[expose] noncomputable def pvFieldInvariant (f : EMField) (K c0 : ℝ) : ℝ :=
  2 * (bSq f / K ^ 2 - eSq f / c0 ^ 2)

/-- 4D covariant Maxwell Lagrangian `-(1 / (4 μ₀)) √(-g) F_μν F^{μν}` with `√(-g) = K`. -/
@[expose] noncomputable def pvLagrangianCovariant (f : EMField) (K c0 mu0 : ℝ) : ℝ :=
  -(1 / (4 * mu0)) * K * pvFieldInvariant f K c0

/-- Flat-3D Puthoff PV constitutive Lagrangian `(1/2)(K ε₀ E² - B² / (K μ₀))`. -/
@[expose] noncomputable def pvLagrangianConstitutive (f : EMField) (K eps0 mu0 : ℝ) : ℝ :=
  (1 / 2) * (K * eps0 * eSq f - bSq f / (K * mu0))

/-- 4D Pontryagin / instanton density `(1/4) ε^{μναβ} F_μν F_αβ = -2 (E · B) / c₀`. -/
@[expose] noncomputable def instantonDensity4D (f : EMField) (c0 : ℝ) : ℝ :=
  -(2 * emDot f) / c0

/-- 4D Hodge dual `⋆_g F` in `g_μν = diag(K⁻¹, -K, -K, -K)`:
    maps `(E, B) ↦ (-c₀ B / K, K E / c₀)`. -/
@[expose] noncomputable def pvHodgeDual (f : EMField) (K c0 : ℝ) : EMField :=
  ⟨-(c0 / K) * f.Bx, -(c0 / K) * f.By, -(c0 / K) * f.Bz,
   (K / c0) * f.Ex,  (K / c0) * f.Ey,  (K / c0) * f.Ez⟩

/-- Continuous 4D electromagnetic duality rotation `F(θ) = cos θ · F + sin θ · (⋆_g F)`. -/
@[expose] noncomputable def pvDualityRotate (f : EMField) (K c0 theta : ℝ) : EMField :=
  let g := pvHodgeDual f K c0
  ⟨Real.cos theta * f.Ex + Real.sin theta * g.Ex,
   Real.cos theta * f.Ey + Real.sin theta * g.Ey,
   Real.cos theta * f.Ez + Real.sin theta * g.Ez,
   Real.cos theta * f.Bx + Real.sin theta * g.Bx,
   Real.cos theta * f.By + Real.sin theta * g.By,
   Real.cos theta * f.Bz + Real.sin theta * g.Bz⟩

/-! ## Section 1: 3+1D Optical Metric ≡ Flat-3D Phase Budget & Causal Foliation -/

/-- Metric Inverse & Volume Element:
    `g_μμ g^{μμ} = 1` for every coordinate index, and `√(-det g) = K`. -/
theorem pv_metric_inverse_and_volume_element (K : ℝ) (hK : 0 < K) :
    (∀ μ : Fin 4, pvMetricDiag K μ * pvInvMetricDiag K μ = 1) ∧
    Real.sqrt (-(pvMetricDiag K 0 * pvMetricDiag K 1 *
      pvMetricDiag K 2 * pvMetricDiag K 3)) = K := by
  constructor
  · intro μ
    fin_cases μ <;> simp [pvMetricDiag, pvInvMetricDiag, ne_of_gt hK]
  · unfold pvMetricDiag
    have hdet : -((1 / K) * (-K) * (-K) * (-K)) = K ^ 2 := by
      field_simp [ne_of_gt hK]
    rw [hdet, Real.sqrt_sq (le_of_lt hK)]

/-- Causal Foliation Equivalence:
    Along any trajectory with `dx² + dy² + dz² = v² dt²`, the 3+1D optical line
    element satisfies `ds² = c₀² (dτ/dt)² dt²` identically, and is strictly
    timelike (`ds² > 0`) for all `0 ≤ v < c₀ / K` (preventing backward-in-time
    folds that would untie 3D knots in unconstrained `ℝ⁴`). -/
theorem optical_metric_matches_phase_budget
    (K c0 dt dx dy dz v : ℝ)
    (hK : 0 < K) (hc : 0 < c0) (hdt : 0 < dt)
    (hv : 0 ≤ v) (hlim : K * v < c0)
    (hpath : dx ^ 2 + dy ^ 2 + dz ^ 2 = v ^ 2 * dt ^ 2) :
    pvOpticalLineElementSq K c0 dt dx dy dz =
      c0 ^ 2 * (properTimeRate c0 K v) ^ 2 * dt ^ 2 ∧
    0 < pvOpticalLineElementSq K c0 dt dx dy dz := by
  have h1b : 0 < 1 - (K * v / c0) ^ 2 := one_sub_beta_sq_pos hc hK hv hlim
  have hsqK : Real.sqrt K ^ 2 = K := Real.sq_sqrt (le_of_lt hK)
  have hsqb : Real.sqrt (1 - (K * v / c0) ^ 2) ^ 2 = 1 - (K * v / c0) ^ 2 :=
    Real.sq_sqrt (le_of_lt h1b)
  have h_eq : pvOpticalLineElementSq K c0 dt dx dy dz =
      c0 ^ 2 * (properTimeRate c0 K v) ^ 2 * dt ^ 2 := by
    unfold pvOpticalLineElementSq properTimeRate
    rw [hpath, mul_pow, div_pow, one_pow, hsqK, hsqb]
    field_simp [ne_of_gt hK, ne_of_gt hc]
  refine ⟨h_eq, ?_⟩
  rw [h_eq]
  have htau : 0 < properTimeRate c0 K v := by
    unfold properTimeRate
    exact mul_pos (div_pos one_pos (Real.sqrt_pos.mpr hK)) (Real.sqrt_pos.mpr h1b)
  positivity

/-! ## Section 2: Exact Equivalence of 4D Covariant Maxwell & Puthoff PV -/

/-- For any `K > 0` and vacuum constants satisfying `ε₀ μ₀ c₀² = 1`, the 4D
    covariant Maxwell action in `g_μν = diag(K⁻¹, -K, -K, -K)` equals the flat-3D
    Puthoff PV constitutive Lagrangian identically. -/
theorem covariant_maxwell_equals_pv_constitutive
    (f : EMField) (K c0 eps0 mu0 : ℝ)
    (hK : 0 < K) (hc : 0 < c0) (hmu : 0 < mu0)
    (hvac : eps0 * mu0 * c0 ^ 2 = 1) :
    pvLagrangianCovariant f K c0 mu0 = pvLagrangianConstitutive f K eps0 mu0 := by
  unfold pvLagrangianCovariant pvFieldInvariant pvLagrangianConstitutive
  have heps : eps0 = 1 / (mu0 * c0 ^ 2) := by
    field_simp [ne_of_gt hmu, ne_of_gt hc]
    linarith
  rw [heps]
  field_simp [ne_of_gt hK, ne_of_gt hc, ne_of_gt hmu]
  all_goals ring

/-! ## Section 3: 4D Instanton–Helicity Law & Metric Independence -/

/-- 4D Instanton–Helicity Law:
    1. `(1/4) ε^{μναβ} F_μν F_αβ · c₀ = -2 (E · B)`, strictly independent of `K`.
    2. On any Order-1 force-free Beltrami / null mode (`E · B = 0`), the 4D
       instanton density vanishes identically (`ΔH_m = 0`). -/
theorem instanton_helicity_law_and_force_free_null
    (f : EMField) (c0 : ℝ) (hc : 0 < c0) :
    instantonDensity4D f c0 * c0 = -(2 * emDot f) ∧
    (emDot f = 0 → instantonDensity4D f c0 = 0) := by
  unfold instantonDensity4D
  constructor
  · field_simp [ne_of_gt hc]
  · intro h0
    rw [h0]
    ring

/-! ## Section 4: Exact Hodge Involution (`⋆_g² = -1`) & Chirality Conservation -/

/-- Exact 4D Hodge Involution & Constant Vacuum Impedance:
    1. `⋆_g (⋆_g F) = -F` identically for arbitrary `K(r, t) > 0`.
    2. Vacuum wave impedance squared `(K μ₀) / (K ε₀) = μ₀ / ε₀` is strictly
       independent of `K`, preventing gravitational mixing of chiral helicities. -/
theorem pv_hodge_dual_involution_and_impedance_invariance
    (f : EMField) (K c0 eps0 mu0 : ℝ)
    (hK : 0 < K) (hc : 0 < c0) (heps : 0 < eps0) :
    pvHodgeDual (pvHodgeDual f K c0) K c0 = EMField.neg f ∧
    (K * mu0) / (K * eps0) = mu0 / eps0 := by
  constructor
  · unfold pvHodgeDual EMField.neg
    congr 1 <;> field_simp [ne_of_gt hK, ne_of_gt hc]
  · field_simp [ne_of_gt hK, ne_of_gt heps]

/-- Continuous 4D Duality Rotation Conservation:
    For arbitrary `K > 0`, `c₀ > 0`, and rotation angle `θ : ℝ`, the duality
    rotation `F(θ) = cos θ · F + sin θ · (⋆_g F)` strictly preserves:
    1. PV electromagnetic energy density `K E² + c₀² B² / K`.
    2. All three Poynting momentum components `(E × B)_x, (E × B)_y, (E × B)_z`. -/
theorem pv_duality_rotation_preserves_energy_and_poynting
    (f : EMField) (K c0 theta : ℝ) (hK : 0 < K) (hc : 0 < c0) :
    let f' := pvDualityRotate f K c0 theta
    K * eSq f' + c0 ^ 2 * bSq f' / K = K * eSq f + c0 ^ 2 * bSq f / K ∧
    poyntingX f' = poyntingX f ∧
    poyntingY f' = poyntingY f ∧
    poyntingZ f' = poyntingZ f := by
  dsimp only
  have hsc : Real.sin theta ^ 2 + Real.cos theta ^ 2 = 1 := Real.sin_sq_add_cos_sq theta
  have hK_ne : K ≠ 0 := ne_of_gt hK
  have hc_ne : c0 ≠ 0 := ne_of_gt hc
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold pvDualityRotate pvHodgeDual eSq bSq
    dsimp only
    trans ((Real.sin theta ^ 2 + Real.cos theta ^ 2) *
      (K * (f.Ex ^ 2 + f.Ey ^ 2 + f.Ez ^ 2) +
       c0 ^ 2 * (f.Bx ^ 2 + f.By ^ 2 + f.Bz ^ 2) / K))
    · field_simp [hK_ne, hc_ne]; all_goals ring
    · rw [hsc, one_mul]
  · unfold pvDualityRotate pvHodgeDual poyntingX
    dsimp only
    trans ((Real.sin theta ^ 2 + Real.cos theta ^ 2) * (f.Ey * f.Bz - f.Ez * f.By))
    · field_simp [hK_ne, hc_ne]; all_goals ring
    · rw [hsc, one_mul]
  · unfold pvDualityRotate pvHodgeDual poyntingY
    dsimp only
    trans ((Real.sin theta ^ 2 + Real.cos theta ^ 2) * (f.Ez * f.Bx - f.Ex * f.Bz))
    · field_simp [hK_ne, hc_ne]; all_goals ring
    · rw [hsc, one_mul]
  · unfold pvDualityRotate pvHodgeDual poyntingZ
    dsimp only
    trans ((Real.sin theta ^ 2 + Real.cos theta ^ 2) * (f.Ex * f.By - f.Ey * f.Bx))
    · field_simp [hK_ne, hc_ne]; all_goals ring
    · rw [hsc, one_mul]

end TVE.Time.CobordismUnitarity
