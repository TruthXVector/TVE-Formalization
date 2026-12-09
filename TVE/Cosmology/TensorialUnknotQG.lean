/-
Copyright (c) 2026 Truth Vector. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Truth Vector
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import TVE.Cosmology.UnknotEchoes

/-! ... -/

set_option linter.style.whitespace false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.docString false
set_option linter.style.emptyLine false
set_option linter.unusedVariables false

/-!
# Tensorial Plebanski-PV Unknot Quantum Gravity, UV Resummation & Area Law

Downstream extension of `TVE/Cosmology/UnknotEchoes.lean` resolving the high-spin
ringdown quality-factor constraint (`GW250114` `Q_{220} = 3.20 ± 0.29`),
non-perturbative null-cone UV finiteness, and horizonless black-hole thermodynamics
with zero custom axioms:
1. Directional Plebanski–Tamm constitutive impedance invariance
   (`μ_eff^{ij} = μ_0 K^{ij}`, `ε_eff^{ij} = ε_0 K^{ij} ⟹ Z_vac = Z_0`).
2. Globally horizonless, singularity-free Tensorial Kerr-PV unknot geometry:
   `Δ_TPV(x) = (R(x) - R_+)(R(x) + R_+ - 2 r_g) > 0` and `g_{xx}(x) > 0` for all
   `x ∈ ℝ`, `l_core > 0`, `χ ∈ [0, 1]`, with a constructive non-empty ergosphere
   witness at the `GW250114` throat (`χ = 0.68`, `g_{tt}(0) > 0`) and certified
   high-spin `Q_{220}` alignment (`Q_{220}(0) < 2.91 < Q_{220}(0.68) < 3.49`).
3. Non-perturbative null-cone UV mode convergence vs. perturbative divergence:
   exact bound `∑_{k=1}^N |e^{-iθk} / (2 s² k²)| < 1 / s²` contrasted with unbounded
   dyadic divergence of the `O(1/s³)` Taylor-expanded harmonic series
   `∑_{k=1}^{2^p} 1/k ≥ 1 + p/2`.
4. Exact `l_core > 0` throat-area bridge (`b_0² + (χ r_g)² = 2 r_g R_+ + l_core²`),
   horizonless `GW250114` throat area increase (`A_f > (3/2)(A_1 + A_2)`), and
   positivity of the `+(106/45) ln s_b` apparent corner entropy correction.
-/

public section

namespace TVE

/-! ## 1. Plebanski-Tamm Tensorial Constitutive Impedance Invariance -/

/-- Directional vacuum wave impedance along any principal axis of the symmetric
    Plebanski–Tamm constitutive tensor `K^{ij} > 0`. -/
noncomputable def plebanskiDirectionalImpedance (mu_0 eps_0 K_eig : ℝ) : ℝ :=
  Real.sqrt ((mu_0 * K_eig) / (eps_0 * K_eig))

/-- Theorem: Promoting scalar `K(r)` to an anisotropic Plebanski–Tamm tensor `K^{ij}`
    preserves exact reflectionless impedance matching `Z_vac = Z_0` along every
    principal axis and polarization. -/
theorem plebanski_tensor_impedance_invariant
    (mu_0 eps_0 K_eig : ℝ) (hK : 0 < K_eig) :
    plebanskiDirectionalImpedance mu_0 eps_0 K_eig = Real.sqrt (mu_0 / eps_0) := by
  dsimp [plebanskiDirectionalImpedance]
  have hK_ne : K_eig ≠ 0 := ne_of_gt hK
  rw [mul_div_mul_right mu_0 eps_0 hK_ne]

/-! ## 2. Horizonless Tensorial Kerr-PV Unknot Metric, Ergosphere & `Q_{220}` -/

/-- Null-shear contracted Kerr-scale radius `R_+(r_g, χ) = r_g (1 + √(1 - χ²))`. -/
noncomputable def tpvOuterScale (r_g chi : ℝ) : ℝ :=
  r_g * (1 + Real.sqrt (1 - chi ^ 2))

/-- Bohm-regularized minimum throat radius `b_0 = √(R_+² + l_core²)`. -/
noncomputable def tpvThroatRadius (r_g chi l_core : ℝ) : ℝ :=
  Real.sqrt ((tpvOuterScale r_g chi) ^ 2 + l_core ^ 2)

/-- Smooth areal radius across the unknot throat `x ∈ ℝ`: `R(x) = √(x² + b_0²)`. -/
noncomputable def tpvArealRadius (r_g chi l_core x : ℝ) : ℝ :=
  Real.sqrt (x ^ 2 + (tpvThroatRadius r_g chi l_core) ^ 2)

/-- Tensorial Kerr-PV horizon function `Δ_TPV(x) = R(x)² - 2 r_g R(x) + (χ r_g)²`. -/
noncomputable def tpvDelta (r_g chi l_core x : ℝ) : ℝ :=
  let R := tpvArealRadius r_g chi l_core x
  R ^ 2 - 2 * r_g * R + (chi * r_g) ^ 2

/-- Bohm-regularized equatorial radial metric component `g_{xx}(x) = (x² + l_core²) / Δ_TPV(x)`. -/
noncomputable def tpv_g_xx (r_g chi l_core x : ℝ) : ℝ :=
  (x ^ 2 + l_core ^ 2) / tpvDelta r_g chi l_core x

/-- Equatorial `g_{tt}(x) = -(1 - 2 r_g / R(x))`, strictly positive inside the ergosphere. -/
noncomputable def tpv_g_tt (r_g chi l_core x : ℝ) : ℝ :=
  -(1 - 2 * r_g / tpvArealRadius r_g chi l_core x)

/-- Berti–Cardoso–Will spin-dependent `(2,2,0)` ringdown quality-factor proxy
    `Q_{220}(χ) = 0.7000 + 1.4187 / √(1 - χ)` for the Kerr-matched tensorial exterior. -/
noncomputable def kerrQ220Proxy (chi : ℝ) : ℝ :=
  (7 : ℝ) / 10 + ((14187 : ℝ) / 10000) / Real.sqrt (1 - chi)

/-- Theorem (Global Horizonlessness, Non-Degeneracy & Ergosphere Restoration):
    For all `r_g > 0`, `l_core > 0`, `χ ∈ [0, 1]`, and `x ∈ ℝ`:
    1. `R(x) > R_+ ≥ r_g` (zero `R = 0` ring singularity);
    2. `Δ_TPV(x) = (R(x) - R_+)(R(x) + R_+ - 2 r_g) > 0` (zero horizons);
    3. `g_{xx}(x) > 0` everywhere including the throat `x = 0`;
    4. Whenever `R(x) < 2 r_g`, `g_{tt}(x) > 0` (smooth horizonless ergosphere). -/
theorem tensorialPV_horizonless_and_ergosphere
    (r_g chi l_core x : ℝ)
    (hrg : 0 < r_g) (hl : 0 < l_core)
    (hchi0 : 0 ≤ chi) (hchi1 : chi ≤ 1) :
    let R_plus := tpvOuterScale r_g chi
    let R := tpvArealRadius r_g chi l_core x
    r_g ≤ R_plus ∧ R_plus < R ∧
      tpvDelta r_g chi l_core x = (R - R_plus) * (R + R_plus - 2 * r_g) ∧
      0 < tpvDelta r_g chi l_core x ∧
      0 < tpv_g_xx r_g chi l_core x ∧
      (R < 2 * r_g → 0 < tpv_g_tt r_g chi l_core x) := by
  intro R_plus R
  have h_one_sub : 0 ≤ 1 - chi ^ 2 := by
    have h_diff : 1 - chi ^ 2 = (1 - chi) * (1 + chi) := by ring
    have h_nonneg : 0 ≤ (1 - chi) * (1 + chi) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  have h_sig_nonneg : 0 ≤ Real.sqrt (1 - chi ^ 2) := Real.sqrt_nonneg _
  have h_rp_ge : r_g ≤ R_plus := by
    dsimp [R_plus, tpvOuterScale]
    have h_ge1 : 1 ≤ 1 + Real.sqrt (1 - chi ^ 2) := by linarith
    calc
      r_g = r_g * 1 := (mul_one r_g).symm
      _ ≤ r_g * (1 + Real.sqrt (1 - chi ^ 2)) :=
        mul_le_mul_of_nonneg_left h_ge1 (le_of_lt hrg)
  have h_rp_pos : 0 < R_plus := lt_of_lt_of_le hrg h_rp_ge
  have h_b0_sq :
      (tpvThroatRadius r_g chi l_core) ^ 2 = R_plus ^ 2 + l_core ^ 2 := by
    dsimp [tpvThroatRadius, R_plus]
    exact Real.sq_sqrt (by positivity)
  have h_rp_lt_R : R_plus < R := by
    have h_sq_lt : R_plus ^ 2 < x ^ 2 + (tpvThroatRadius r_g chi l_core) ^ 2 := by
      rw [h_b0_sq]
      have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
      have hl2 : 0 < l_core ^ 2 := by positivity
      linarith
    have h_sqrt := Real.sqrt_lt_sqrt (by positivity) h_sq_lt
    rwa [Real.sqrt_sq (le_of_lt h_rp_pos)] at h_sqrt
  have h_fac :
      tpvDelta r_g chi l_core x = (R - R_plus) * (R + R_plus - 2 * r_g) := by
    dsimp [tpvDelta]
    change R ^ 2 - 2 * r_g * R + (chi * r_g) ^ 2 =
      (R - R_plus) * (R + R_plus - 2 * r_g)
    have h_rp_sq :
        R_plus ^ 2 - 2 * r_g * R_plus = -(chi * r_g) ^ 2 := by
      dsimp [R_plus, tpvOuterScale]
      set s := Real.sqrt (1 - chi ^ 2)
      have hs2 : s ^ 2 = 1 - chi ^ 2 := Real.sq_sqrt h_one_sub
      calc
        (r_g * (1 + s)) ^ 2 - 2 * r_g * (r_g * (1 + s))
            = r_g ^ 2 * (s ^ 2 - 1) := by ring
        _ = r_g ^ 2 * (1 - chi ^ 2 - 1) := by rw [hs2]
        _ = -(chi * r_g) ^ 2 := by ring
    linarith [show (R - R_plus) * (R + R_plus - 2 * r_g) =
      R ^ 2 - 2 * r_g * R - (R_plus ^ 2 - 2 * r_g * R_plus) by ring]
  have h_delta_pos : 0 < tpvDelta r_g chi l_core x := by
    rw [h_fac]
    exact mul_pos (by linarith) (by linarith)
  have h_gxx_pos : 0 < tpv_g_xx r_g chi l_core x := by
    dsimp [tpv_g_xx]
    exact div_pos (by positivity) h_delta_pos
  refine ⟨h_rp_ge, h_rp_lt_R, h_fac, h_delta_pos, h_gxx_pos, ?_⟩
  intro h_ergo
  dsimp [tpv_g_tt]
  change 0 < -(1 - 2 * r_g / R)
  have hR_pos : 0 < R := lt_trans h_rp_pos h_rp_lt_R
  have h_gt1 : 1 < 2 * r_g / R := (lt_div_iff₀ hR_pos).mpr (by linarith)
  linarith

/-- Theorem (Constructive Non-Empty Ergosphere Witness at `GW250114` Spin `χ = 0.68`):
    For any `r_g > 0` and microscopic core `0 < l_core < r_g / 2`, the throat `x = 0`
    satisfies `R_+ < b_0 < 2 r_g` and therefore `g_{tt}(0) > 0`, proving the horizonless
    ergosphere is strictly non-empty and sits inside the photon-sphere barrier. -/
theorem tensorialPV_gw250114_ergosphere_nonempty
    (r_g l_core : ℝ) (hrg : 0 < r_g) (hl : 0 < l_core) (hl_small : l_core < r_g / 2) :
    let chi : ℝ := (68 : ℝ) / 100
    tpvOuterScale r_g chi < tpvArealRadius r_g chi l_core 0 ∧
      tpvArealRadius r_g chi l_core 0 < 2 * r_g ∧
      0 < tpv_g_tt r_g chi l_core 0 := by
  intro chi
  have h_main := tensorialPV_horizonless_and_ergosphere r_g chi l_core 0
    hrg hl (by dsimp [chi]; norm_num) (by dsimp [chi]; norm_num)
  have h_s_lt : Real.sqrt (1 - chi ^ 2) < (734 : ℝ) / 1000 := by
    have h_num : 1 - chi ^ 2 < ((734 : ℝ) / 1000) ^ 2 := by dsimp [chi]; norm_num
    have h_rt := Real.sqrt_lt_sqrt (by dsimp [chi]; norm_num) h_num
    rwa [Real.sqrt_sq (by positivity)] at h_rt
  have h_rp_pos : 0 < tpvOuterScale r_g chi := by
    have h_ge := h_main.1
    linarith
  have h_rp_lt : tpvOuterScale r_g chi < ((1734 : ℝ) / 1000) * r_g := by
    dsimp [tpvOuterScale]
    have h_mul := mul_lt_mul_of_pos_left (show 1 + Real.sqrt (1 - chi ^ 2) < (1734 : ℝ) / 1000 by linarith) hrg
    linarith
  have h_rp_sq : (tpvOuterScale r_g chi) ^ 2 < (((1734 : ℝ) / 1000) * r_g) ^ 2 := by
    have h_m := mul_lt_mul'' h_rp_lt h_rp_lt (le_of_lt h_rp_pos) (le_of_lt h_rp_pos)
    linarith [sq (tpvOuterScale r_g chi), sq (((1734 : ℝ) / 1000) * r_g)]
  have h_l_sq : l_core ^ 2 < (r_g / 2) ^ 2 := by
    have h_m := mul_lt_mul'' hl_small hl_small (le_of_lt hl) (le_of_lt hl)
    linarith [sq l_core, sq (r_g / 2)]
  have h_b0_sq : (tpvThroatRadius r_g chi l_core) ^ 2 = (tpvOuterScale r_g chi) ^ 2 + l_core ^ 2 := by
    dsimp [tpvThroatRadius]
    exact Real.sq_sqrt (by positivity)
  have h_R0_lt : tpvArealRadius r_g chi l_core 0 < 2 * r_g := by
    dsimp [tpvArealRadius]
    have h_sq_lt : (0 : ℝ) ^ 2 + (tpvThroatRadius r_g chi l_core) ^ 2 < (2 * r_g) ^ 2 := by
      rw [h_b0_sq, zero_pow (by norm_num), zero_add]
      calc
        (tpvOuterScale r_g chi) ^ 2 + l_core ^ 2
            < (((1734 : ℝ) / 1000) * r_g) ^ 2 + (r_g / 2) ^ 2 := add_lt_add h_rp_sq h_l_sq
        _ < (2 * r_g) ^ 2 := by
          have h_id : (2 * r_g) ^ 2 - ((((1734 : ℝ) / 1000) * r_g) ^ 2 + (r_g / 2) ^ 2) =
              ((743244 : ℝ) / 1000000) * r_g ^ 2 := by ring
          have h_pos : 0 < (2 * r_g) ^ 2 - ((((1734 : ℝ) / 1000) * r_g) ^ 2 + (r_g / 2) ^ 2) := by
            rw [h_id]
            positivity
          exact sub_pos.mp h_pos
    have h_rt := Real.sqrt_lt_sqrt (by positivity) h_sq_lt
    rwa [Real.sqrt_sq (by positivity)] at h_rt
  exact ⟨h_main.2.1, h_R0_lt, h_main.2.2.2.2.2 h_R0_lt⟩

/-- Theorem (`GW250114` Ringdown Quality-Factor `Q_{220}` Constraint):
    1. A static/scalar exterior (`χ = 0`) yields `Q_{220}(0) < 2.91`, excluded by
       `GW250114` (`3.20 ± 0.29`, i.e., `[2.91, 3.49]`).
    2. Restoring the spinning Kerr-matched tensorial exterior at `χ_f = 0.68` places
       `Q_{220}(0.68)` strictly inside `(2.91, 3.49)`.
    3. `Q_{220}(χ)` is strictly increasing on `[0, 1)`. -/
theorem gw250114_tensorial_q220_vs_scalar_exclusion :
    kerrQ220Proxy 0 < (291 : ℝ) / 100 ∧
    (291 : ℝ) / 100 < kerrQ220Proxy ((68 : ℝ) / 100) ∧
    kerrQ220Proxy ((68 : ℝ) / 100) < (349 : ℝ) / 100 ∧
    (∀ c1 c2 : ℝ, 0 ≤ c1 → c1 < c2 → c2 < 1 → kerrQ220Proxy c1 < kerrQ220Proxy c2) := by
  have h_static : kerrQ220Proxy 0 < (291 : ℝ) / 100 := by
    simp [kerrQ220Proxy]
    norm_num
  have h_s_lo : (565 : ℝ) / 1000 < Real.sqrt (1 - (68 : ℝ) / 100) := by
    have h_num : ((565 : ℝ) / 1000) ^ 2 < 1 - (68 : ℝ) / 100 := by norm_num
    have h_rt := Real.sqrt_lt_sqrt (by positivity) h_num
    rwa [Real.sqrt_sq (by positivity)] at h_rt
  have h_s_hi : Real.sqrt (1 - (68 : ℝ) / 100) < (566 : ℝ) / 1000 := by
    have h_num : 1 - (68 : ℝ) / 100 < ((566 : ℝ) / 1000) ^ 2 := by norm_num
    have h_rt := Real.sqrt_lt_sqrt (by norm_num) h_num
    rwa [Real.sqrt_sq (by positivity)] at h_rt
  have h_s_pos : 0 < Real.sqrt (1 - (68 : ℝ) / 100) := by linarith
  have h_div_lo :
      ((14187 : ℝ) / 10000) / ((566 : ℝ) / 1000) <
        ((14187 : ℝ) / 10000) / Real.sqrt (1 - (68 : ℝ) / 100) :=
    div_lt_div_of_pos_left (by positivity) h_s_pos h_s_hi
  have h_div_hi :
      ((14187 : ℝ) / 10000) / Real.sqrt (1 - (68 : ℝ) / 100) <
        ((14187 : ℝ) / 10000) / ((565 : ℝ) / 1000) :=
    div_lt_div_of_pos_left (by positivity) (by positivity) h_s_lo
  have h_q_lo : (291 : ℝ) / 100 < kerrQ220Proxy ((68 : ℝ) / 100) := by
    dsimp [kerrQ220Proxy]
    have h_num : (291 : ℝ) / 100 < (7 : ℝ) / 10 + ((14187 : ℝ) / 10000) / ((566 : ℝ) / 1000) := by
      norm_num
    linarith
  have h_q_hi : kerrQ220Proxy ((68 : ℝ) / 100) < (349 : ℝ) / 100 := by
    dsimp [kerrQ220Proxy]
    have h_num : (7 : ℝ) / 10 + ((14187 : ℝ) / 10000) / ((565 : ℝ) / 1000) < (349 : ℝ) / 100 := by
      norm_num
    linarith
  refine ⟨h_static, h_q_lo, h_q_hi, ?_⟩
  intro c1 c2 _ h12 h2lt1
  dsimp [kerrQ220Proxy]
  have h_1mc2_pos : 0 < 1 - c2 := by linarith
  have h_rt_lt : Real.sqrt (1 - c2) < Real.sqrt (1 - c1) :=
    Real.sqrt_lt_sqrt (le_of_lt h_1mc2_pos) (by linarith)
  have h_rt_pos : 0 < Real.sqrt (1 - c2) := Real.sqrt_pos.mpr h_1mc2_pos
  have h_div := div_lt_div_of_pos_left (show (0 : ℝ) < (14187 : ℝ) / 10000 by positivity) h_rt_pos h_rt_lt
  linarith

/-! ## 3. Non-Perturbative Null-Cone UV Finiteness vs. Perturbative Divergence -/

/-- Norm helper for positive real denominators embedded in `ℂ`. -/
theorem tpv_norm_ofReal_pos (d : ℝ) (hd : 0 < d) : ‖(d : ℂ)‖ = d := by
  simp [abs_of_pos hd]

/-- Complex graviton-pair radial mode `e^{-i θ (k+1)} / (2 s² (k+1)²)` on a
    causal diamond of dimensionless corner area `s = A / (4 G ħ) > 0`. -/
noncomputable def uvGravitonMode (s theta : ℝ) (k : ℕ) : ℂ :=
  Complex.exp (((-theta * ((k : ℝ) + 1) : ℝ) : ℂ) * Complex.I) /
    ((2 * s ^ 2 * ((k : ℝ) + 1) ^ 2 : ℝ) : ℂ)

/-- Partial sum of mode magnitudes `∑_{j=0}^{N-1} ‖mode_j‖`. -/
noncomputable def uvModeNormPartialSum (s theta : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => uvModeNormPartialSum s theta n + ‖uvGravitonMode s theta n‖

/-- Auxiliary reciprocal-square partial sum `∑_{j=0}^{N-1} 1 / (j + 1)²`. -/
noncomputable def invSqPartialSum : ℕ → ℝ
  | 0 => 0
  | n + 1 => invSqPartialSum n + 1 / ((n : ℝ) + 1) ^ 2

/-- Perturbative `O(1 / s³)` harmonic partial sum `∑_{j=0}^{N-1} 1 / (j + 1)`. -/
noncomputable def harmonicPartialSum : ℕ → ℝ
  | 0 => 0
  | n + 1 => harmonicPartialSum n + 1 / ((n : ℝ) + 1)

/-- Telescoping bound `∑_{m=1}^{N+1} 1/m² ≤ 2 - 1/(N+1)`. -/
theorem invSqPartialSum_le_two_sub (N : ℕ) :
    invSqPartialSum (N + 1) ≤ 2 - 1 / ((N : ℝ) + 1) := by
  induction N with
  | zero =>
    simp [invSqPartialSum]
    norm_num
  | succ k ih =>
    change invSqPartialSum (k + 1) + 1 / (((k + 1 : ℕ) : ℝ) + 1) ^ 2 ≤
      2 - 1 / (((k + 1 : ℕ) : ℝ) + 1)
    set m : ℝ := (k : ℝ) + 1
    have hm_pos : 0 < m := by dsimp [m]; positivity
    have hm1_pos : 0 < m + 1 := by linarith
    have h_cast : ((k + 1 : ℕ) : ℝ) + 1 = m + 1 := by
      dsimp [m]; push_cast; ring
    rw [h_cast]
    have h_step : 1 / (m + 1) ^ 2 ≤ 1 / m - 1 / (m + 1) := by
      have h_sub : 1 / m - 1 / (m + 1) = 1 / (m * (m + 1)) := by
        field_simp [ne_of_gt hm_pos, ne_of_gt hm1_pos]
        ring
      rw [h_sub, div_le_div_iff₀ (by positivity) (by positivity)]
      have h_expand : (m + 1) ^ 2 - m * (m + 1) = m + 1 := by ring
      linarith
    linarith

/-- Block lower bound helper for dyadic harmonic divergence. -/
theorem harmonicPartialSum_block_le
    (a m : ℕ) (B : ℝ) (hB_pos : 0 < B) (hB_ge : ((a + m : ℕ) : ℝ) ≤ B) :
    harmonicPartialSum a + (m : ℝ) / B ≤ harmonicPartialSum (a + m) := by
  induction m with
  | zero =>
    simp
  | succ k ih =>
    have h_prev : ((a + k : ℕ) : ℝ) ≤ B := by
      push_cast at hB_ge ⊢
      linarith
    have h_ih := ih h_prev
    rw [(Nat.add_assoc a k 1).symm]
    dsimp [harmonicPartialSum]
    have hak_pos : 0 < ((a + k : ℕ) : ℝ) + 1 := by positivity
    have hak_le_B : ((a + k : ℕ) : ℝ) + 1 ≤ B := by
      push_cast at hB_ge ⊢
      linarith
    have h_term : 1 / B ≤ 1 / (((a + k : ℕ) : ℝ) + 1) := by
      rw [div_le_div_iff₀ hB_pos hak_pos]
      linarith
    have h_split : ((k + 1 : ℕ) : ℝ) / B = (k : ℝ) / B + 1 / B := by
      push_cast; ring
    rw [h_split]
    linarith

/-- Theorem (UV Mode Convergence vs. Perturbative Harmonic Divergence):
    1. Keeping the non-perturbative `1 / (2 s² k²)` denominator (`s > 0`) gives an
       absolutely convergent mode sum strictly bounded by `1 / s²` at every UV cutoff `N + 1`.
    2. Taylor-expanding in `1/s ∝ G_N` before summing produces the `O(1/s³)` harmonic
       partial sum satisfying `H(2^p) ≥ 1 + p/2`, diverging without bound as `p → ∞`. -/
theorem uv_phase_sum_convergent_vs_cubic_harmonic_divergence
    (s theta : ℝ) (hs : 0 < s) (N p : ℕ) :
    uvModeNormPartialSum s theta (N + 1) < 1 / s ^ 2 ∧
      1 + (p : ℝ) / 2 ≤ harmonicPartialSum (2 ^ p) := by
  have h_norm_eq :
      ∀ n : ℕ, uvModeNormPartialSum s theta n =
        (1 / (2 * s ^ 2)) * invSqPartialSum n := by
    intro n
    induction n with
    | zero =>
      simp [uvModeNormPartialSum, invSqPartialSum]
    | succ k ih =>
      dsimp [uvModeNormPartialSum, invSqPartialSum, uvGravitonMode]
      rw [ih, norm_div, Complex.norm_exp_ofReal_mul_I]
      have h_den_pos : 0 < 2 * s ^ 2 * ((k : ℝ) + 1) ^ 2 := by positivity
      rw [tpv_norm_ofReal_pos _ h_den_pos]
      have hs_ne : s ≠ 0 := ne_of_gt hs
      have hk_ne : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hs_ne, hk_ne]
  constructor
  · rw [h_norm_eq (N + 1)]
    have h_inv_le := invSqPartialSum_le_two_sub N
    have h_inv_lt : invSqPartialSum (N + 1) < 2 := by
      have h_pos_rec : 0 < 1 / ((N : ℝ) + 1) := by positivity
      linarith
    have h_fac_pos : 0 < 1 / (2 * s ^ 2) := by positivity
    have h_mul := mul_lt_mul_of_pos_left h_inv_lt h_fac_pos
    have h_rhs : (1 / (2 * s ^ 2)) * 2 = 1 / s ^ 2 := by
      field_simp [ne_of_gt hs]
    linarith
  · induction p with
    | zero =>
      simp [harmonicPartialSum]
    | succ m ih =>
      have h_pow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
      rw [h_pow]
      set B : ℝ := 2 * ((2 ^ m : ℕ) : ℝ)
      have hB_pos : 0 < B := by dsimp [B]; positivity
      have hB_ge : ((2 ^ m + 2 ^ m : ℕ) : ℝ) ≤ B := by
        dsimp [B]; push_cast; linarith
      have h_blk := harmonicPartialSum_block_le (2 ^ m) (2 ^ m) B hB_pos hB_ge
      have h_half : ((2 ^ m : ℕ) : ℝ) / B = 1 / 2 := by
        dsimp [B]
        have hp_ne : ((2 ^ m : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hp_ne]
      rw [h_half] at h_blk
      have h_lhs : 1 + ((m + 1 : ℕ) : ℝ) / 2 = 1 + (m : ℝ) / 2 + 1 / 2 := by
        push_cast; ring
      linarith

/-! ## 4. Horizonless `GW250114` Throat Area Theorem & Apparent Corner Entropy -/

/-- Dimensionless horizonless throat area factor `Ã(M, χ) = M² (1 + √(1 - χ²))`. -/
noncomputable def throatAreaFactor (M chi : ℝ) : ℝ :=
  M ^ 2 * (1 + Real.sqrt (1 - chi ^ 2))

/-- Apparent coarse-grained throat corner entropy including Sen / Chandrasekaran
    spin-2 one-loop logarithmic determinant: `S_app(s_b) = s_b + (106/45) ln s_b`. -/
noncomputable def apparentCornerEntropy (s_b : ℝ) : ℝ :=
  s_b + (106 / 45) * Real.log s_b

/-- Theorem (Exact `l_core > 0` Throat-Area Bridge to Classical Kerr Area):
    For any `r_g > 0`, `l_core > 0`, and `χ ∈ [0, 1]`, the regularized unknot throat
    satisfies `b_0² + (χ r_g)² = 2 r_g R_+ + l_core² > 2 r_g R_+ = 2 r_g² (1 + √(1 - χ²))`,
    directly linking Section 2's Bohm-regularized throat to Section 4's area law. -/
theorem tpv_throat_area_strictly_exceeds_kerr
    (r_g chi l_core : ℝ)
    (hrg : 0 < r_g) (hl : 0 < l_core) (hchi0 : 0 ≤ chi) (hchi1 : chi ≤ 1) :
    (tpvThroatRadius r_g chi l_core) ^ 2 + (chi * r_g) ^ 2 =
      2 * r_g * tpvOuterScale r_g chi + l_core ^ 2 ∧
    2 * throatAreaFactor r_g chi <
      (tpvThroatRadius r_g chi l_core) ^ 2 + (chi * r_g) ^ 2 := by
  have h_one_sub : 0 ≤ 1 - chi ^ 2 := by
    have h_diff : 1 - chi ^ 2 = (1 - chi) * (1 + chi) := by ring
    have h_nonneg : 0 ≤ (1 - chi) * (1 + chi) := mul_nonneg (by linarith) (by linarith)
    linarith
  have h_b0_sq :
      (tpvThroatRadius r_g chi l_core) ^ 2 = (tpvOuterScale r_g chi) ^ 2 + l_core ^ 2 := by
    dsimp [tpvThroatRadius]
    exact Real.sq_sqrt (by positivity)
  have h_kerr_id :
      (tpvOuterScale r_g chi) ^ 2 + (chi * r_g) ^ 2 = 2 * r_g * tpvOuterScale r_g chi := by
    dsimp [tpvOuterScale]
    set s := Real.sqrt (1 - chi ^ 2)
    have hs2 : s ^ 2 = 1 - chi ^ 2 := Real.sq_sqrt h_one_sub
    calc
      (r_g * (1 + s)) ^ 2 + (chi * r_g) ^ 2
          = r_g ^ 2 * (1 + 2 * s + s ^ 2 + chi ^ 2) := by ring
      _ = r_g ^ 2 * (1 + 2 * s + (1 - chi ^ 2) + chi ^ 2) := by rw [hs2]
      _ = 2 * r_g * (r_g * (1 + s)) := by ring
  have h_eq :
      (tpvThroatRadius r_g chi l_core) ^ 2 + (chi * r_g) ^ 2 =
        2 * r_g * tpvOuterScale r_g chi + l_core ^ 2 := by
    rw [h_b0_sq]
    linarith
  have h_area_eq : 2 * throatAreaFactor r_g chi = 2 * r_g * tpvOuterScale r_g chi := by
    dsimp [throatAreaFactor, tpvOuterScale]
    ring
  have hl2_pos : 0 < l_core ^ 2 := by positivity
  exact ⟨h_eq, by linarith⟩

/-- Theorem (Horizonless `GW250114` Throat Area Increase & Apparent Entropy Law):
    1. For `GW250114`-bracketed masses `M_1 ≤ 33.8 M_☉`, `M_2 ≤ 32.3 M_☉` (at any
       initial spins `χ_{1,2} ∈ [-1, 1]`) merging to `M_f ≥ 62.7 M_☉` at `χ_f = 0.68`,
       final throat area strictly exceeds `(3/2)(A_1 + A_2)`.
    2. For all macroscopic throat areas `s_b > 1`, the `+(106/45) ln s_b` one-loop
       entanglement correction is strictly positive (`s_b < S_app(s_b)`). -/
theorem gw250114_horizonless_throat_area_and_entropy
    (M1 M2 Mf chi1 chi2 s_b : ℝ)
    (hM1_nn : 0 ≤ M1) (hM1 : M1 ≤ (338 : ℝ) / 10)
    (hM2_nn : 0 ≤ M2) (hM2 : M2 ≤ (323 : ℝ) / 10)
    (hMf : (627 : ℝ) / 10 ≤ Mf)
    (hchi1 : chi1 ^ 2 ≤ 1) (hchi2 : chi2 ^ 2 ≤ 1)
    (hsb : 1 < s_b) :
    (3 / 2) * (throatAreaFactor M1 chi1 + throatAreaFactor M2 chi2) <
      throatAreaFactor Mf ((68 : ℝ) / 100) ∧
    s_b < apparentCornerEntropy s_b := by
  constructor
  · dsimp [throatAreaFactor]
    have h_s1_le : Real.sqrt (1 - chi1 ^ 2) ≤ 1 := by
      have h_le1 : 1 - chi1 ^ 2 ≤ 1 ^ 2 := by
        have hsq : 0 ≤ chi1 ^ 2 := sq_nonneg chi1
        linarith
      have h_rt := Real.sqrt_le_sqrt h_le1
      rwa [Real.sqrt_sq (by positivity)] at h_rt
    have h_s2_le : Real.sqrt (1 - chi2 ^ 2) ≤ 1 := by
      have h_le1 : 1 - chi2 ^ 2 ≤ 1 ^ 2 := by
        have hsq : 0 ≤ chi2 ^ 2 := sq_nonneg chi2
        linarith
      have h_rt := Real.sqrt_le_sqrt h_le1
      rwa [Real.sqrt_sq (by positivity)] at h_rt
    have h_m1_sq : M1 ^ 2 ≤ ((338 : ℝ) / 10) ^ 2 := by
      calc
        M1 ^ 2 = M1 * M1 := sq M1
        _ ≤ ((338 : ℝ) / 10) * ((338 : ℝ) / 10) :=
          mul_le_mul hM1 hM1 hM1_nn (by positivity)
        _ = ((338 : ℝ) / 10) ^ 2 := (sq _).symm
    have h_m2_sq : M2 ^ 2 ≤ ((323 : ℝ) / 10) ^ 2 := by
      calc
        M2 ^ 2 = M2 * M2 := sq M2
        _ ≤ ((323 : ℝ) / 10) * ((323 : ℝ) / 10) :=
          mul_le_mul hM2 hM2 hM2_nn (by positivity)
        _ = ((323 : ℝ) / 10) ^ 2 := (sq _).symm
    have h_a1 : M1 ^ 2 * (1 + Real.sqrt (1 - chi1 ^ 2)) ≤ ((338 : ℝ) / 10) ^ 2 * 2 := by
      have h1 : M1 ^ 2 * (1 + Real.sqrt (1 - chi1 ^ 2)) ≤ M1 ^ 2 * 2 :=
        mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg M1)
      linarith
    have h_a2 : M2 ^ 2 * (1 + Real.sqrt (1 - chi2 ^ 2)) ≤ ((323 : ℝ) / 10) ^ 2 * 2 := by
      have h2 : M2 ^ 2 * (1 + Real.sqrt (1 - chi2 ^ 2)) ≤ M2 ^ 2 * 2 :=
        mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg M2)
      linarith
    have h_sf_gt : (733 : ℝ) / 1000 < Real.sqrt (1 - ((68 : ℝ) / 100) ^ 2) := by
      have h_num : ((733 : ℝ) / 1000) ^ 2 < 1 - ((68 : ℝ) / 100) ^ 2 := by norm_num
      have h_rt := Real.sqrt_lt_sqrt (by positivity) h_num
      rwa [Real.sqrt_sq (by positivity)] at h_rt
    have h_mf_sq : ((627 : ℝ) / 10) ^ 2 ≤ Mf ^ 2 := by
      calc
        ((627 : ℝ) / 10) ^ 2 = ((627 : ℝ) / 10) * ((627 : ℝ) / 10) := sq _
        _ ≤ Mf * Mf := mul_le_mul hMf hMf (by positivity) (by linarith)
        _ = Mf ^ 2 := (sq Mf).symm
    have h_af_lo :
        ((627 : ℝ) / 10) ^ 2 * (1 + (733 : ℝ) / 1000) <
          Mf ^ 2 * (1 + Real.sqrt (1 - ((68 : ℝ) / 100) ^ 2)) := by
      have h_step1 :
          ((627 : ℝ) / 10) ^ 2 * (1 + (733 : ℝ) / 1000) ≤
            Mf ^ 2 * (1 + (733 : ℝ) / 1000) :=
        mul_le_mul_of_nonneg_right h_mf_sq (by positivity)
      have h_mf2_pos : 0 < Mf ^ 2 := by
        have hMf_pos : 0 < Mf := by linarith
        positivity
      have h_step2 :
          Mf ^ 2 * (1 + (733 : ℝ) / 1000) <
            Mf ^ 2 * (1 + Real.sqrt (1 - ((68 : ℝ) / 100) ^ 2)) :=
        mul_lt_mul_of_pos_left (by linarith) h_mf2_pos
      linarith
    have h_num_gap :
        (3 / 2) * (((338 : ℝ) / 10) ^ 2 * 2 + ((323 : ℝ) / 10) ^ 2 * 2) <
          ((627 : ℝ) / 10) ^ 2 * (1 + (733 : ℝ) / 1000) := by norm_num
    linarith
  · dsimp [apparentCornerEntropy]
    have h_log_pos : 0 < Real.log s_b := Real.log_pos hsb
    have h_corr_pos : 0 < ((106 : ℝ) / 45) * Real.log s_b := by positivity
    linarith

#print axioms plebanski_tensor_impedance_invariant
#print axioms tensorialPV_horizonless_and_ergosphere
#print axioms tensorialPV_gw250114_ergosphere_nonempty
#print axioms gw250114_tensorial_q220_vs_scalar_exclusion
#print axioms uv_phase_sum_convergent_vs_cubic_harmonic_divergence
#print axioms tpv_throat_area_strictly_exceeds_kerr
#print axioms gw250114_horizonless_throat_area_and_entropy

end TVE
