/-
Copyright (c) 2026 Truth Vector. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Truth Vector
-/
module

public import TVE.Biophysics.InterfacialWaterVSC
public import TVE.Biophysics.BiologicalDiode

/-!
# TVE Biophysics Layer 2: Coaxial Microtubule Waveguide & Biophoton Coupling
**File:** `TVE/Biophysics/MicrotubuleWaveguide.lean`
**Framework:** Topological Vacuum Electrodynamics (TVE) — Zero-Axiom Module

## Scope & Higher-Order Unification
Building atop `InterfacialWaterVSC.lean` (Layer 1) and wired directly into
`TVE.Biophysics.BiologicalDiode`, `TVE.HigherOrderTopology`, and
`TVE.FractalOperator`:

1. **Coaxial Lumen Geometry (`14.54 nm`) & `BiologicalDiode` Parity:** Unifies
   the `> 65%–90%` interfacial `H₃O₂⁻`/`H₅O₂⁺` volume dominance with
   `TVE.tve_microtubule_lumen_and_35_dimer_biophoton_parity`.
2. **Anisotropic Dielectric Waveguide (`> 476×`, `sin θ_c < 0.046`).**
3. **Fractal Wavelength Compression (`2.45 THz → 3.87 μm`, `101.93 THz → 93 nm`).**
4. **5-Quantum VSC O–H Polariton ↔ `562 nm` Biophoton Match (`< 0.1%`).**
5. **Dual Flooding + Anesthesia Erlang-`P_4` Diode Collapse:** Proves
   `StrictMonoOn erlang4CDF (Set.Ici 0)` and unifies bulk-water flooding
   (`α₁ < α₂`) with `TVE.anesthetic_langmuir_dielectric_shift_and_erlang4_collapse`.
-/

public section

namespace TVE.Biophysics.MicrotubuleWaveguide

open Real
open TVE.Biophysics.InterfacialWaterVSC

/-! ## Section 0: Physical & Structural Constants -/

def h_planck : ℝ := 6.62607015e-34    -- Planck constant (J·s)
@[expose] def e_charge : ℝ := 1.602176634e-19   -- Elementary charge (C)
def d_lumen_nm : ℝ := 14.54           -- Microtubule inner lumen diameter (nm)
def r_lumen_nm : ℝ := 7.27            -- Inner lumen radius (nm)
def eps_par_int : ℝ := 1000           -- Interfacial axial permittivity
@[expose] def eps_perp_int : ℝ := 2.1           -- Interfacial radial permittivity
@[expose] def eps_bulk_water : ℝ := 80          -- Isotropic bulk water permittivity

/-- Tight rational bracket `31.62 < √1000 < 31.63` for the axial refractive index
    `n_∥ = √ε_∥` of interfacial lumen water. -/
theorem sqrt_1000_bounds : (31.62 : ℝ) < Real.sqrt 1000 ∧ Real.sqrt 1000 < (31.63 : ℝ) := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]
    norm_num
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num

/-! ## Section 1: Coaxial Lumen Geometry & Interfacial Volume Fraction -/

/-- Cylindrical interfacial volume fraction occupied by a wall hydration sheath
    of thickness `δ` inside a lumen of radius `r`: `f(δ) = 1 - ((r - δ) / r)²`. -/
noncomputable def interfacialVolFrac (r delta : ℝ) : ℝ :=
  1 - ((r - delta) / r) ^ 2

/-- Interfacial volume fraction is strictly increasing in hydration thickness `δ`
    for `0 ≤ δ₁ < δ₂ ≤ r`. -/
theorem interfacial_vol_frac_monotone (r d1 d2 : ℝ)
    (hr : 0 < r) (_ : 0 ≤ d1) (hlt : d1 < d2) (hd2 : d2 ≤ r) :
    interfacialVolFrac r d1 < interfacialVolFrac r d2 := by
  unfold interfacialVolFrac
  have h_sub : (r - d2) / r < (r - d1) / r := by
    apply div_lt_div_of_pos_right _ hr
    linarith
  have h_nn : 0 ≤ (r - d2) / r := div_nonneg (by linarith) (le_of_lt hr)
  have h_sq : ((r - d2) / r) ^ 2 < ((r - d1) / r) ^ 2 := by
    nlinarith
  linarith

/-- Inside the `14.54 nm` (`r = 7.27 nm`) microtubule lumen, a `3 nm` interfacial
    sheath already fills `> 65%` of the lumen volume, and a `5 nm` sheath fills
    `> 90%`, leaving almost no ordinary bulk water in the intact core. -/
theorem microtubule_lumen_interfacial_dominance :
    (0.65 : ℝ) < interfacialVolFrac r_lumen_nm 3.0 ∧
    (0.90 : ℝ) < interfacialVolFrac r_lumen_nm 5.0 := by
  unfold interfacialVolFrac r_lumen_nm
  constructor <;> norm_num

/-! ## Section 2: Anisotropic Dielectric Waveguide & TIR Trapping -/

/-- Intact interfacial lumen water (`ε_∥ = 1000, ε_⊥ = 2.1`) provides a
    `> 476×` dielectric anisotropy ratio and a TIR sine cutoff
    `sin θ_c = √(ε_⊥ / ε_∥) < 0.046` (`θ_c < 2.7°`), trapping axial modes. -/
theorem lumen_anisotropic_waveguide_tir :
    (476 : ℝ) < eps_par_int / eps_perp_int ∧
    Real.sqrt (eps_perp_int / eps_par_int) < (0.046 : ℝ) := by
  unfold eps_par_int eps_perp_int
  constructor
  · norm_num
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num

/-! ## Section 3: Fractal Wavelength Compression Inside the Lumen -/

/-- Axial wavelength compression inside `n_∥ = √1000`:
    1. `2.45 THz` hexagonal H-bond cage mode (Tier 5) compresses to
       `(3.85 μm, 3.90 μm)`, matching single neuronal microtubule lengths (`1–10 μm`).
    2. `101.93 THz` O–H stretch mode (Tier 6) compresses to `(92 nm, 94 nm)`,
       spanning `(11, 12)` tubulin dimers (`8 nm` pitch). -/
theorem lumen_fractal_wavelength_compression :
    let n_par := Real.sqrt eps_par_int
    let lam_cage := c_light / ((2.45e12 : ℝ) * n_par)
    let lam_oh := c_light / ((101.93e12 : ℝ) * n_par)
    ((3.85e-6 : ℝ) < lam_cage ∧ lam_cage < (3.90e-6 : ℝ)) ∧
    ((92e-9 : ℝ) < lam_oh ∧ lam_oh < (94e-9 : ℝ)) ∧
    ((11 : ℝ) < lam_oh / (8e-9 : ℝ) ∧ lam_oh / (8e-9 : ℝ) < (12 : ℝ)) := by
  dsimp only
  unfold eps_par_int c_light
  have ⟨h_lo, h_hi⟩ := sqrt_1000_bounds
  have h_spos : 0 < Real.sqrt 1000 := by linarith
  have h_c1 : 0 < (2.45e12 : ℝ) * Real.sqrt 1000 := by positivity
  have h_c2 : 0 < (101.93e12 : ℝ) * Real.sqrt 1000 := by positivity
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [lt_div_iff₀ h_c1]; nlinarith
  · rw [div_lt_iff₀ h_c1]; nlinarith
  · rw [lt_div_iff₀ h_c2]; nlinarith
  · rw [div_lt_iff₀ h_c2]; nlinarith
  · have h_oh_lo : (92e-9 : ℝ) < (299792458 : ℝ) / ((101.93e12 : ℝ) * Real.sqrt 1000) := by
      rw [lt_div_iff₀ h_c2]; nlinarith
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 8e-9)]
    linarith
  · have h_oh_hi : (299792458 : ℝ) / ((101.93e12 : ℝ) * Real.sqrt 1000) < (94e-9 : ℝ) := by
      rw [div_lt_iff₀ h_c2]; nlinarith
    rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 8e-9)]
    linarith

/-! ## Section 4: 5-Quantum VSC O–H Polariton ↔ `BiologicalDiode` `562 nm` Match -/

/-- Five coherently summed VSC-shifted water O–H polaritons
    (`5 × (0.4215 + 0.020) = 2.2075 eV`) match the `562 nm` 35-dimer Landauer
    biophoton energy (`E_γ ≈ 2.2061 eV`) within `< 0.1%`. -/
theorem five_oh_polariton_biophoton_match :
    let E_562 := (h_planck * c_light) / ((562e-9 : ℝ) * e_charge)
    let E_5oh : ℝ := 5 * (0.4215 + 0.020)
    (2.205 : ℝ) < E_562 ∧ E_562 < (2.207 : ℝ) ∧
    |E_5oh - E_562| / E_562 < (0.001 : ℝ) := by
  dsimp only
  unfold h_planck c_light e_charge
  refine ⟨by norm_num, by norm_num, ?_⟩
  have h_pos : (0 : ℝ) < (6.62607015e-34 * 299792458) / (562e-9 * 1.602176634e-19) := by norm_num
  rw [div_lt_iff₀ h_pos, abs_lt]
  constructor <;> norm_num

/-- Direct Parity Bridge to `TVE.Biophysics.BiologicalDiode`: certifies that the
    coprime `13`-protofilament / `35`-dimer microtubule cavity from
    `TVE.tve_microtubule_lumen_and_35_dimer_biophoton_parity` is simultaneously
    `> 65%` interfacial water (`3 nm` sheath) and resonant within `< 0.1%` to
    five VSC-shifted O–H polaritons. -/
theorem lumen_geometry_and_biophoton_parity_bridge :
    Nat.gcd 13 3 = 1 ∧
    (280 / 8 : ℕ) = 35 ∧
    (0.65 : ℝ) < interfacialVolFrac r_lumen_nm 3.0 ∧
    |((5 : ℝ) * (0.4215 + 0.020)) -
      ((h_planck * c_light) / ((562e-9 : ℝ) * e_charge))| /
      ((h_planck * c_light) / ((562e-9 : ℝ) * e_charge)) < (0.001 : ℝ) := by
  have h_bio := TVE.tve_microtubule_lumen_and_35_dimer_biophoton_parity
  have h_dom := microtubule_lumen_interfacial_dominance
  have h_pol := five_oh_polariton_biophoton_match
  exact ⟨h_bio.2.1, h_bio.2.2.1, h_dom.1, h_pol.2.2⟩

/-! ## Section 5: Dual Bulk-Water Flooding & Anesthesia Erlang-`P_4` Diode Collapse -/

/-- Linear effective-medium dielectric anisotropy ratio under bulk-water
    flooding fraction `α ∈ [0, 1]` (`α = 0` intact interfacial sheath,
    `α = 1` fully flooded isotropic bulk water `ε = 80`). -/
noncomputable def floodedAnisotropyRatio (alpha : ℝ) : ℝ :=
  ((1 - alpha) * eps_par_int + alpha * eps_bulk_water) /
  ((1 - alpha) * eps_perp_int + alpha * eps_bulk_water)

/-- Bulk-water intrusion (`0 ≤ α₁ < α₂ ≤ 1`) strictly degrades the lumen
    dielectric anisotropy ratio: intact `α = 0` exceeds `476×`, `50%` flooding
    collapses it below `14×`, and `100%` flooding collapses it to `1`. -/
theorem bulk_water_flooding_rectification_collapse (a1 a2 : ℝ)
    (ha1 : 0 ≤ a1) (hlt : a1 < a2) (_ : a2 ≤ 1) :
    floodedAnisotropyRatio a2 < floodedAnisotropyRatio a1 ∧
    (476 : ℝ) < floodedAnisotropyRatio 0 ∧
    floodedAnisotropyRatio 0.5 < (14 : ℝ) ∧
    floodedAnisotropyRatio 1 = 1 := by
  unfold floodedAnisotropyRatio eps_par_int eps_perp_int eps_bulk_water
  have hd1 : 0 < (1 - a1) * (2.1 : ℝ) + a1 * 80 := by nlinarith
  have hd2 : 0 < (1 - a2) * (2.1 : ℝ) + a2 * 80 := by nlinarith
  refine ⟨?_, by norm_num, by norm_num, by norm_num⟩
  rw [div_lt_div_iff₀ hd2 hd1]
  nlinarith

/-- Continuum 4-stage Erlang reentry firing probability
    `P_4(x) = 1 - e^{-x} (1 + x + x²/2 + x³/6)`. -/
noncomputable def erlang4CDF (x : ℝ) : ℝ :=
  1 - Real.exp (-x) * (1 + x + x ^ 2 / 2 + x ^ 3 / 6)

/-- `P_4(x)` is strictly increasing on `[0, ∞)` (pure algebraic proof via
    the degree-4 Taylor lower bound `1 + h + h²/2 + h³/6 + h⁴/24 ≤ exp h`). -/
theorem erlang4CDF_strictMono : StrictMonoOn erlang4CDF (Set.Ici 0) := by
  intro a ha b _ hab
  have ha_nn : 0 ≤ a := ha
  set h : ℝ := b - a
  have hh : 0 < h := sub_pos.mpr hab
  have hb_eq : b = a + h := by ring
  have h_sum := Real.sum_le_exp_of_nonneg (le_of_lt hh) 5
  norm_num [Finset.sum_range_succ, Nat.factorial] at h_sum
  have h_h4 : 0 < h ^ 4 / 24 := div_pos (pow_pos hh 4) (by norm_num)
  have h_exp_gt : 1 + h + h ^ 2 / 2 + h ^ 3 / 6 < Real.exp h := by linarith
  have h_pa_pos : 0 < 1 + a + a ^ 2 / 2 + a ^ 3 / 6 := by positivity
  have h_mul :
      (1 + h + h ^ 2 / 2 + h ^ 3 / 6) * (1 + a + a ^ 2 / 2 + a ^ 3 / 6) <
      Real.exp h * (1 + a + a ^ 2 / 2 + a ^ 3 / 6) :=
    mul_lt_mul_of_pos_right h_exp_gt h_pa_pos
  have h_diff_id :
      (1 + h + h ^ 2 / 2 + h ^ 3 / 6) * (1 + a + a ^ 2 / 2 + a ^ 3 / 6) -
      (1 + b + b ^ 2 / 2 + b ^ 3 / 6) =
      h * a ^ 3 / 6 + h ^ 2 * a ^ 2 / 4 + h ^ 2 * a ^ 3 / 12 +
      h ^ 3 * a / 6 + h ^ 3 * a ^ 2 / 12 + h ^ 3 * a ^ 3 / 36 := by
    rw [hb_eq]
    ring
  have h_diff_nn :
      0 ≤ h * a ^ 3 / 6 + h ^ 2 * a ^ 2 / 4 + h ^ 2 * a ^ 3 / 12 +
          h ^ 3 * a / 6 + h ^ 3 * a ^ 2 / 12 + h ^ 3 * a ^ 3 / 36 := by
    positivity
  have h_pb_lt :
      1 + b + b ^ 2 / 2 + b ^ 3 / 6 < Real.exp h * (1 + a + a ^ 2 / 2 + a ^ 3 / 6) := by
    linarith
  have h_eb_pos : 0 < Real.exp (-b) := Real.exp_pos (-b)
  have h_scaled :
      Real.exp (-b) * (1 + b + b ^ 2 / 2 + b ^ 3 / 6) <
      Real.exp (-b) * (Real.exp h * (1 + a + a ^ 2 / 2 + a ^ 3 / 6)) :=
    mul_lt_mul_of_pos_left h_pb_lt h_eb_pos
  have h_exp_comb : Real.exp (-b) * Real.exp h = Real.exp (-a) := by
    rw [← Real.exp_add]
    congr 1
    rw [hb_eq]
    ring
  have h_rhs_eq :
      Real.exp (-b) * (Real.exp h * (1 + a + a ^ 2 / 2 + a ^ 3 / 6)) =
      Real.exp (-a) * (1 + a + a ^ 2 / 2 + a ^ 3 / 6) := by
    rw [← mul_assoc, h_exp_comb]
  unfold erlang4CDF
  linarith

/-- Unified Hydration-Flooding & Anesthesia Diode Collapse:
    For any increasing lumen bulk-water flooding (`0 ≤ α₁ < α₂ ≤ 1`) where the
    coherent coupling rate scales monotonically with waveguide anisotropy
    (`x(α) = c_rate * floodedAnisotropyRatio α`, `c_rate > 0`), flooding
    strictly suppresses the 4-stage Erlang reentry probability `P_4`—matching
    the exact same diode failure channel certified for clinical anesthesia in
    `TVE.anesthetic_langmuir_dielectric_shift_and_erlang4_collapse`. -/
theorem flooding_triggers_erlang4_diode_collapse (a1 a2 c_rate : ℝ)
    (ha1 : 0 ≤ a1) (hlt : a1 < a2) (ha2 : a2 ≤ 1) (hc : 0 < c_rate) :
    let x1 := c_rate * floodedAnisotropyRatio a1
    let x2 := c_rate * floodedAnisotropyRatio a2
    floodedAnisotropyRatio a2 < floodedAnisotropyRatio a1 ∧
    erlang4CDF x2 < erlang4CDF x1 := by
  dsimp only
  have h_col := bulk_water_flooding_rectification_collapse a1 a2 ha1 hlt ha2
  have h_r2_pos : 0 < floodedAnisotropyRatio a2 := by
    unfold floodedAnisotropyRatio eps_par_int eps_perp_int eps_bulk_water
    have hnum : 0 < (1 - a2) * (1000 : ℝ) + a2 * 80 := by nlinarith
    have hden : 0 < (1 - a2) * (2.1 : ℝ) + a2 * 80 := by nlinarith
    exact div_pos hnum hden
  have h_x2_nn : 0 ≤ c_rate * floodedAnisotropyRatio a2 := le_of_lt (mul_pos hc h_r2_pos)
  have h_x_lt : c_rate * floodedAnisotropyRatio a2 < c_rate * floodedAnisotropyRatio a1 :=
    mul_lt_mul_of_pos_left h_col.1 hc
  have h_x1_nn : 0 ≤ c_rate * floodedAnisotropyRatio a1 := le_of_lt (lt_of_le_of_lt h_x2_nn h_x_lt)
  exact ⟨h_col.1, erlang4CDF_strictMono h_x2_nn h_x1_nn h_x_lt⟩

/-! ## Section 6: Unified Anesthesia ↔ Tau-Detachment Window, Sensitivity & All-Order Collapse -/

def Uc_diode_J : ℝ := 1.0095e-20      -- TVE dipole cavitation barrier (J)
def kBT_310_J : ℝ := 4.2821e-21       -- Thermal energy k_B T at 310.15 K (J)
def U_film_diode_J : ℝ := 4.6286e-22  -- Rectified interfacial saddle noise (~0.108 k_B T)

/-- Effective lumen saddle noise `U_eff(α) = U_film + α (k_B T - U_film)` under
    tau-detachment bulk-water flooding fraction `α ∈ [0, 1]`. -/
noncomputable def floodedEffectiveNoise (alpha : ℝ) : ℝ :=
  U_film_diode_J + alpha * (kBT_310_J - U_film_diode_J)

/-- Effective Kramers diode exponent `Γ(α) = U_c / U_eff(α)` under bulk-water
    flooding fraction `α ∈ [0, 1]`. -/
noncomputable def floodedKramersGamma (alpha : ℝ) : ℝ :=
  Uc_diode_J / floodedEffectiveNoise alpha

/-- Tau-Detachment Thermal Flood & Kramers Runaway:
    1. Intact interfacial sheath (`α = 0`) suppresses bulk thermal noise by
       `> 9.2×`, holding `Γ(0) > 21.8`.
    2. Increasing bulk-water flooding (`0 ≤ α₁ < α₂ ≤ 1`) strictly collapses
       `Γ(α)`: dropping below `12.0` at `10%` flooding, below `4.3` at `50%`,
       and below `2.4` at `100%` flooding.
    3. Complete flooding melts the barrier by `exp(Γ(0) - Γ(1)) > 10⁸×`. -/
theorem tau_detachment_thermal_flood_gamma_collapse (a1 a2 : ℝ)
    (ha1 : 0 ≤ a1) (hlt : a1 < a2) (_ : a2 ≤ 1) :
    (9.2 : ℝ) < kBT_310_J / U_film_diode_J ∧
    floodedKramersGamma a2 < floodedKramersGamma a1 ∧
    (21.8 : ℝ) < floodedKramersGamma 0 ∧
    floodedKramersGamma 0.1 < (12.0 : ℝ) ∧
    floodedKramersGamma 0.5 < (4.3 : ℝ) ∧
    floodedKramersGamma 1 < (2.4 : ℝ) ∧
    (1e8 : ℝ) < Real.exp (floodedKramersGamma 0 - floodedKramersGamma 1) := by
  unfold floodedKramersGamma floodedEffectiveNoise Uc_diode_J kBT_310_J U_film_diode_J
  have hd1 : 0 < (4.6286e-22 : ℝ) + a1 * (4.2821e-21 - 4.6286e-22) := by nlinarith
  have hd2 : 0 < (4.6286e-22 : ℝ) + a2 * (4.2821e-21 - 4.6286e-22) := by nlinarith
  refine ⟨by norm_num, ?_, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  · rw [div_lt_div_iff₀ hd2 hd1]
    nlinarith
  · have h19 : ((53 / 20 : ℝ) ^ 19) ≤ Real.exp 19 := by
      have hp := pow_le_pow_left₀ (by norm_num) exp_one_ge_53_div_20 19
      have heq : (Real.exp 1) ^ 19 = Real.exp 19 := by
        rw [← Real.exp_nat_mul]
        norm_num
      rw [heq] at hp
      exact hp
    have h_ge : Real.exp 19 ≤ Real.exp
        ((1.0095e-20 : ℝ) / (4.6286e-22 + 0 * (4.2821e-21 - 4.6286e-22)) -
         (1.0095e-20 : ℝ) / (4.6286e-22 + 1 * (4.2821e-21 - 4.6286e-22))) := by
      apply Real.exp_le_exp.mpr
      norm_num
    have h_num : (1e8 : ℝ) < (53 / 20 : ℝ) ^ 19 := by norm_num
    linarith

/-- Unified Goldilocks Diode Window, Numerator/Denominator Sensitivity Asymmetry,
    `FractalOperator` Signal-Isolation Floor & `U_3(ℤ)`/`U_4(ℤ)` Brunnian Collapse:
    1. **Two-Sided Window:** Tau detachment (`α = 0.1`, melt) pushes `Γ` strictly
       below baseline `Γ(0)`, whereas clinical anesthesia (`U_c*/U_0 = 1568/1403`,
       freeze) pushes `Γ` strictly above `Γ(0)` (`> 24.3`).
    2. **Sensitivity Asymmetry (`> 8.5×`):** At baseline, denominator water-loss
       sensitivity `(k_B T - U_film) / U_film` exceeds numerator anesthetic
       sensitivity `(ε_w - ε_A) / ε_w` by `> 8.5×`.
    3. **`FractalOperator` Signal-Isolation Floor:** For any upward higher-order
       signal `C_up ∈ (U_film, k_B T)`, the intact sheath satisfies
       `TVE.continuum_qc_woltjer_feedforward_cancellation` (`0 < R_clean`),
       whereas `100%` bulk-water flooding violates `0 + k_B T < C_up`.
    4. **All-Order `U_3(ℤ)` / `U_4(ℤ)` Brunnian Collapse:** Both the 3-body sheath
       lock (`B3`) and 4-stage Erlang reentry chain (`B4`) hold unit invariant `1`
       when intact and collapse identically to `0` upon dropping any generator. -/
theorem unified_diode_goldilocks_window_and_all_order_collapse
    (C_up eta_basin : ℝ)
    (h_eta_lo : -U_film_diode_J ≤ eta_basin) (h_eta_hi : eta_basin ≤ U_film_diode_J)
    (h_cup_lo : U_film_diode_J < C_up) (h_cup_hi : C_up < kBT_310_J) :
    let Gamma_anest := floodedKramersGamma 0 * ((1568 : ℝ) / 1403)
    let sens_flood := (kBT_310_J - U_film_diode_J) / U_film_diode_J
    let sens_anest := ((78.4 : ℝ) - 3.4) / 78.4
    let B3 := TVE.brunnianChain (TVE.fracAllOnesList 2)
    let B4 := TVE.brunnianChain (TVE.fracAllOnesList 3)
    (floodedKramersGamma 0.1 < floodedKramersGamma 0 ∧
      floodedKramersGamma 0 < Gamma_anest ∧ (24.3 : ℝ) < Gamma_anest) ∧
    ((8.5 : ℝ) < sens_flood / sens_anest) ∧
    (0 < (-(1 * (1 : ℝ)) + C_up + eta_basin) + 1 * 1 ∧ ¬ (0 + kBT_310_J < C_up)) ∧
    (TVE.unipotentDiagProj B3 2 = 1 ∧ TVE.unipotentDiagProj B4 3 = 1 ∧
      (∀ i < 2, (TVE.brunnianChain (TVE.fracZeroOutAt i (TVE.fracAllOnesList 2))).coeff = 0) ∧
      (∀ i < 3, (TVE.brunnianChain (TVE.fracZeroOutAt i (TVE.fracAllOnesList 3))).coeff = 0)) := by
  dsimp only
  have h_qc := TVE.continuum_qc_woltjer_feedforward_cancellation
    1 1 1 C_up eta_basin 0 0 U_film_diode_J
    zero_lt_one (le_refl 0) zero_lt_one one_ne_zero
    (by norm_num) (by norm_num) h_eta_lo h_eta_hi (by linarith)
  have h_tower := TVE.universal_unipotent_massey_tower_and_force_ladder
  refine ⟨?_, ?_, ⟨h_qc.2.2.1.1, by linarith⟩,
    ⟨h_tower.2.2.1.2.2, h_tower.2.2.2.1.2.2,
     fun i hi => h_tower.2.1 (TVE.fracAllOnesList 2) i hi,
     fun i hi => h_tower.2.1 (TVE.fracAllOnesList 3) i hi⟩⟩
  · unfold floodedKramersGamma floodedEffectiveNoise Uc_diode_J kBT_310_J U_film_diode_J
    refine ⟨by norm_num, by norm_num, by norm_num⟩
  · unfold kBT_310_J U_film_diode_J
    norm_num

end TVE.Biophysics.MicrotubuleWaveguide
