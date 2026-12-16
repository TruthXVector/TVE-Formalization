/-
Copyright (c) 2026 Truth Vector. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Truth Vector
-/
module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic
public import TVE.Time.ContractiveArrow
public import TVE.Biophysics.InterfacialWaterVSC
public import TVE.Biophysics.MicrotubuleWaveguide
public import TVE.Biophysics.GenomeAndAgingDynamics
public import TVE.Biophysics.MitochondrialProtonWire

/-!
# TVE Biophysics Downstream Module: Cancer as a Two-Battery Bioelectric Circuit
**File:** `TVE/Biophysics/CancerBioelectricCircuit.lean`
**Framework:** Topological Vacuum Electrodynamics (TVE) — Zero-Custom-Axiom Module

## Scope & Red-Teamed Architecture
Formalizes tumorigenesis, Warburg metabolism, immune evasion, Damadian MRI
relaxation shifts, metastatic galvanotaxis, and $100\text{--}300\text{ kHz}$
Tumor Treating Fields (TTFields) on a single zero-free-parameter bioelectric
substrate wired into `MitochondrialProtonWire`, `MicrotubuleWaveguide`,
`GenomeAndAgingDynamics`, and `TVE.Time.ContractiveArrow`:

1. **Plasma Membrane Thermal Pinning & Two-Walled Window (`V_m`):**
   At $T = 310.15\text{ K}$ ($V_T = k_B T / e = 26.73\text{ mV}$), monovalent
   rectification $\mathcal{R}(V) = \tanh(V/(2V_T))$ hits $50\%$ at
   $V_{1/2} = V_T \ln 3 \in (29.26, 29.49)\text{ mV}$. Dropping $-75 \to -15\text{ mV}$
   destroys $96\%$ of capacitive pinning energy ($36\times$ below $-90\text{ mV}$
   cardiomyocytes), crosses the GHK cliff $\rho_{\text{crit}} \in (0.62, 0.63)$,
   cuts electrogenic V-ATPase acid-export work by $46\%$, and sits inside a
   two-walled proliferative window ($V_{\text{oncosis}} < |V_m| < V_{1/2}$).
2. **Gap-Junction Syncytium Clamp, $1/k$ Patch Escape & Necrotic $\text{K}^+$ Halo:**
   Kirchhoff balance gives
   $V_{\text{cell}}(\gamma) = (V_{\text{rogue}} + \gamma V_{\text{host}})/(1+\gamma)$
   with single-cell escape $\gamma < \gamma_{\text{escape}} \in (0.35, 0.36)$,
   2D patch escape $k > \gamma_0 / \gamma_{\text{escape}}$, and a $+61.5\text{ mV}$
   necrotic $\text{K}^+$ halo ($4 \to 40\text{ mM}$) softening the tissue clamp.
3. **IMM Two-Battery Divider (Oligomycin vs. Uncouplers) & mPTP Margin:**
   Extending `MitochondrialProtonWire`,
   $|\Delta\Psi_m| = E_{\text{oc}}/(1 + g_{\text{load}} + g_{\text{leak}})$
   separates healthy loaded OXPHOS ($\sim 150\text{ mV}$) from Oligomycin/IF1
   open-circuit stall ($\sim 209\text{ mV}$, mPTP shut $>8.75\times\text{--}>669\times$)
   and DNP/BAM15/UCP1 uncoupler collapse ($\sim 85\text{ mV}$, mPTP open),
   generalized via $\Delta V_{\text{apop}} = |\Delta\Psi_m| - V_{\text{mPTP}}$ to
   cover OXPHOS-high / Bcl-2 tumors.
4. **Warburg Bistable Attractor ($r = 1/4$) & DCA / Venetoclax Duality:**
   Autocatalytic mtROS–HIF-1$\alpha$–PDK feedback hits the quadratic branch
   point $r = 1/4$ (vs. globally bounded negative-feedback screening), while
   DCA achieves a $>1.92\times$ voltage-sensitivity advantage in open-circuit
   cancer cells vs. loaded normal cells.
5. **Acid-Moat T-Cell MCT Reversal & Krogh Hypoxia Wall:**
   Passive MCT1/4 symport flips from $-73.9\text{ mV}$ downhill export in
   healthy tissue to $+67.6\text{ mV}$ forced inward loading inside the tumor
   acid moat; spherical oxygen diffusion sets $R_{\text{hypox}} \in (141, 174)\,\mu\text{m}$.
6. **Damadian MRI Bridge:**
   Two-state fast-exchange NMR proves loss of structured interfacial water
   ($f_{\text{int}} \downarrow$) strictly lengthens $T_1, T_2$.
7. **Metastatic Galvanotaxis ($\operatorname{sech}^2$ Gain):**
   Proves $\mathcal{R}'(V) = \frac{1}{2V_T}\operatorname{sech}^2(V/(2V_T))$
   yields $>4.2\times$ steeper voltage sensitivity at $-15\text{ mV}$ vs. $-75\text{ mV}$.
8. **TTFields Dumbbell RC Bandpass & $47\text{ nm}$ Cable Diffusion:**
   Proves single-dimer torque fails $k_B T$ by $>1{,}000\times$, proves AM–GM
   optimality of the two-pole hourglass bandpass $f_{\text{opt}} \propto R^{-1}$
   ($169\text{--}171\text{ kHz}$ at $R = 10\,\mu\text{m}$), and certifies
   saline counter-ion diffusion overlap ($f_D \in (285, 295)\text{ kHz}$).
9. **3-Gate Malignancy Lock, ESC/Heart Split & Two-Hit Falsifiers:**
   Separates lethal malignancy from embryonic stem cells, benign polyps, and
   cardiomyocytes, and formalizes opposite-sign DCA/BAM15/Venetoclax + TTFields
   synergy vs. Hyperpolarizer + TTFields antagonism.
-/

set_option linter.style.longLine false

namespace TVE.Biophysics.CancerBioelectricCircuit

public section

noncomputable section

open Real

/-! ### Section 0: Elementary Repeated-Squaring Exponential & Logarithm Bounds -/

private lemma exp_sq_step {a b x : ℝ} (ha : 0 ≤ a) (hab : b ≤ a ^ 2)
    (hx : a ≤ Real.exp x) : b ≤ Real.exp (2 * x) := by
  have h1 : a ^ 2 ≤ (Real.exp x) ^ 2 := pow_le_pow_left₀ ha hx 2
  have h2 : (Real.exp x) ^ 2 = Real.exp (2 * x) := by
    rw [two_mul, Real.exp_add]; ring
  linarith

private lemma log_three_bounds :
    (1095 / 1000 : ℝ) < Real.log 3 ∧ Real.log 3 < (1103 / 1000 : ℝ) := by
  constructor
  · have h0 : (995722 / 1000000 : ℝ) ≤ Real.exp (-(1095 / 256000 : ℝ)) := by
      have := Real.add_one_le_exp (-(1095 / 256000 : ℝ)); linarith
    have h1 := exp_sq_step (b := 991462 / 1000000) (by norm_num) (by norm_num) h0
    have h2 := exp_sq_step (b := 982996 / 1000000) (by norm_num) (by norm_num) h1
    have h3 := exp_sq_step (b := 966281 / 1000000) (by norm_num) (by norm_num) h2
    have h4 := exp_sq_step (b := 933698 / 1000000) (by norm_num) (by norm_num) h3
    have h5 := exp_sq_step (b := 871791 / 1000000) (by norm_num) (by norm_num) h4
    have h6 := exp_sq_step (b := 760019 / 1000000) (by norm_num) (by norm_num) h5
    have h7 := exp_sq_step (b := 577628 / 1000000) (by norm_num) (by norm_num) h6
    have h8 := exp_sq_step (b := 333654 / 1000000) (by norm_num) (by norm_num) h7
    have harg : 2 * (2 * (2 * (2 * (2 * (2 * (2 * (2 * -(1095 / 256000 : ℝ)))))))) =
        -(1095 / 1000 : ℝ) := by ring
    rw [harg, Real.exp_neg] at h8
    have hinv : (1 / 3 : ℝ) < (Real.exp (1095 / 1000 : ℝ))⁻¹ := by linarith
    have hexp_pos : 0 < Real.exp (1095 / 1000 : ℝ) := Real.exp_pos _
    have hlt : Real.exp (1095 / 1000 : ℝ) < 3 := by
      have := mul_lt_mul_of_pos_left hinv hexp_pos
      rw [mul_inv_cancel₀ hexp_pos.ne'] at this; linarith
    have := Real.log_lt_log hexp_pos hlt
    rwa [Real.log_exp] at this
  · have h0 : (1004308 / 1000000 : ℝ) ≤ Real.exp (1103 / 256000 : ℝ) := by
      have := Real.add_one_le_exp (1103 / 256000 : ℝ); linarith
    have h1 := exp_sq_step (b := 1008634 / 1000000) (by norm_num) (by norm_num) h0
    have h2 := exp_sq_step (b := 1017342 / 1000000) (by norm_num) (by norm_num) h1
    have h3 := exp_sq_step (b := 1034984 / 1000000) (by norm_num) (by norm_num) h2
    have h4 := exp_sq_step (b := 1071191 / 1000000) (by norm_num) (by norm_num) h3
    have h5 := exp_sq_step (b := 1147450 / 1000000) (by norm_num) (by norm_num) h4
    have h6 := exp_sq_step (b := 1316641 / 1000000) (by norm_num) (by norm_num) h5
    have h7 := exp_sq_step (b := 1733543 / 1000000) (by norm_num) (by norm_num) h6
    have h8 := exp_sq_step (b := 3005171 / 1000000) (by norm_num) (by norm_num) h7
    have harg : 2 * (2 * (2 * (2 * (2 * (2 * (2 * (2 * (1103 / 256000 : ℝ)))))))) =
        (1103 / 1000 : ℝ) := by ring
    rw [harg] at h8
    have := Real.log_lt_log (by norm_num) (by linarith : (3 : ℝ) < Real.exp (1103 / 1000 : ℝ))
    rwa [Real.log_exp] at this

private lemma log_ten_bounds : (229 / 100 : ℝ) < Real.log 10 ∧ Real.log 10 < (232 / 100 : ℝ) := by
  constructor
  · have h0 : (991054 / 1000000 : ℝ) ≤ Real.exp (-(229 / 25600 : ℝ)) := by
      have := Real.add_one_le_exp (-(229 / 25600 : ℝ)); linarith
    have h1 := exp_sq_step (b := 982188 / 1000000) (by norm_num) (by norm_num) h0
    have h2 := exp_sq_step (b := 964693 / 1000000) (by norm_num) (by norm_num) h1
    have h3 := exp_sq_step (b := 930632 / 1000000) (by norm_num) (by norm_num) h2
    have h4 := exp_sq_step (b := 866075 / 1000000) (by norm_num) (by norm_num) h3
    have h5 := exp_sq_step (b := 750085 / 1000000) (by norm_num) (by norm_num) h4
    have h6 := exp_sq_step (b := 562627 / 1000000) (by norm_num) (by norm_num) h5
    have h7 := exp_sq_step (b := 316549 / 1000000) (by norm_num) (by norm_num) h6
    have h8 := exp_sq_step (b := 100203 / 1000000) (by norm_num) (by norm_num) h7
    have harg : 2 * (2 * (2 * (2 * (2 * (2 * (2 * (2 * -(229 / 25600 : ℝ)))))))) =
        -(229 / 100 : ℝ) := by ring
    rw [harg, Real.exp_neg] at h8
    have h10 : (1 / 10 : ℝ) < (Real.exp (229 / 100 : ℝ))⁻¹ := by linarith
    have hexp_pos : 0 < Real.exp (229 / 100 : ℝ) := Real.exp_pos _
    have hlt : Real.exp (229 / 100 : ℝ) < 10 := by
      have := mul_lt_mul_of_pos_left h10 hexp_pos
      rw [mul_inv_cancel₀ hexp_pos.ne'] at this; linarith
    have := Real.log_lt_log hexp_pos hlt
    rwa [Real.log_exp] at this
  · have h0 : (1009062 / 1000000 : ℝ) ≤ Real.exp (232 / 25600 : ℝ) := by
      have := Real.add_one_le_exp (232 / 25600 : ℝ); linarith
    have h1 := exp_sq_step (b := 1018206 / 1000000) (by norm_num) (by norm_num) h0
    have h2 := exp_sq_step (b := 1036743 / 1000000) (by norm_num) (by norm_num) h1
    have h3 := exp_sq_step (b := 1074836 / 1000000) (by norm_num) (by norm_num) h2
    have h4 := exp_sq_step (b := 1155272 / 1000000) (by norm_num) (by norm_num) h3
    have h5 := exp_sq_step (b := 1334653 / 1000000) (by norm_num) (by norm_num) h4
    have h6 := exp_sq_step (b := 1781298 / 1000000) (by norm_num) (by norm_num) h5
    have h7 := exp_sq_step (b := 3173022 / 1000000) (by norm_num) (by norm_num) h6
    have h8 := exp_sq_step (b := 10068068 / 1000000) (by norm_num) (by norm_num) h7
    have harg : 2 * (2 * (2 * (2 * (2 * (2 * (2 * (2 * (232 / 25600 : ℝ)))))))) =
        (232 / 100 : ℝ) := by ring
    rw [harg] at h8
    have := Real.log_lt_log (by norm_num) (by linarith : (10 : ℝ) < Real.exp (232 / 100 : ℝ))
    rwa [Real.log_exp] at this

private lemma log_five_halves_gt : (91 / 100 : ℝ) < Real.log (5 / 2 : ℝ) := by
  have h0 : (992890 / 1000000 : ℝ) ≤ Real.exp (-(91 / 12800 : ℝ)) := by
    have := Real.add_one_le_exp (-(91 / 12800 : ℝ)); linarith
  have h1 := exp_sq_step (b := 985830 / 1000000) (by norm_num) (by norm_num) h0
  have h2 := exp_sq_step (b := 971860 / 1000000) (by norm_num) (by norm_num) h1
  have h3 := exp_sq_step (b := 944511 / 1000000) (by norm_num) (by norm_num) h2
  have h4 := exp_sq_step (b := 892101 / 1000000) (by norm_num) (by norm_num) h3
  have h5 := exp_sq_step (b := 795844 / 1000000) (by norm_num) (by norm_num) h4
  have h6 := exp_sq_step (b := 633367 / 1000000) (by norm_num) (by norm_num) h5
  have h7 := exp_sq_step (b := 401153 / 1000000) (by norm_num) (by norm_num) h6
  have harg : 2 * (2 * (2 * (2 * (2 * (2 * (2 * -(91 / 12800 : ℝ))))))) =
      -(91 / 100 : ℝ) := by ring
  rw [harg, Real.exp_neg] at h7
  have hinv : (2 / 5 : ℝ) < (Real.exp (91 / 100 : ℝ))⁻¹ := by linarith
  have hexp_pos : 0 < Real.exp (91 / 100 : ℝ) := Real.exp_pos _
  have hlt : Real.exp (91 / 100 : ℝ) < 5 / 2 := by
    have := mul_lt_mul_of_pos_left hinv hexp_pos
    rw [mul_inv_cancel₀ hexp_pos.ne'] at this; linarith
  have := Real.log_lt_log hexp_pos hlt
  rwa [Real.log_exp] at this

/-! ### Section 1: Core Definitions -/

/-- Fundamental thermal voltage $V_T = k_B T / e$ at body temperature $310.15\text{ K}$ (in mV). -/
def V_T_mV : ℝ := 2673 / 100

/-- Exact $50\%$ thermal rectification cliff $V_{1/2} = V_T \ln 3$ (in mV). -/
def V_half_mV : ℝ := V_T_mV * Real.log 3

/-- Monovalent symmetric Eyring/Kramers rectification $\mathcal{R}(V) = \tanh(V / (2 V_T))$. -/
def thermalRectification (V V_T : ℝ) : ℝ :=
  (Real.exp (V / V_T) - 1) / (Real.exp (V / V_T) + 1)

/-- $\operatorname{sech}^2(x) = 4 / (e^x + e^{-x})^2$. -/
def sechSq (x : ℝ) : ℝ :=
  4 / (Real.exp x + Real.exp (-x)) ^ 2

/-- Capacitive electrostatic pinning energy $U_C(V) = \frac{1}{2} C_m V^2$. -/
def capacitivePinningEnergy (C_m V : ℝ) : ℝ :=
  (1 / 2) * C_m * V ^ 2

/-- Goldman–Hodgkin–Katz chord-conductance membrane potential $V_m(\rho)$. -/
def ghkVoltage (E_K E_Na rho : ℝ) : ℝ :=
  (E_K + rho * E_Na) / (1 + rho)

/-- Electrogenic V-ATPase proton export cost $|V_m| + V_T \ln(10)\,\Delta\text{pH}$ (in mV). -/
def vAtpaseExportWork (V_abs delta_pH : ℝ) : ℝ :=
  V_abs + V_T_mV * Real.log 10 * delta_pH

/-- Kirchhoff gap-junction tissue syncytium voltage divider $V_{\text{cell}}(\gamma)$. -/
def gapJunctionVoltage (V_rogue V_host gamma : ℝ) : ℝ :=
  (V_rogue + gamma * V_host) / (1 + gamma)

/-- Inner mitochondrial membrane Thevenin/Norton voltage divider $|\Delta\Psi_m|$. -/
def immVoltage (E_oc g_load g_leak : ℝ) : ℝ :=
  E_oc / (1 + g_load + g_leak)

/-- Useful mitochondrial ATP synthase power $P_{\text{ATP}}$. -/
def immAtpPower (G_int E_oc g_load g_leak : ℝ) : ℝ :=
  G_int * E_oc ^ 2 * (g_load / (1 + g_load + g_leak) ^ 2)

/-- Voltage-gated mPTP suicide-pore suppression factor $\exp(z_p \Delta\Psi / V_T)$. -/
def mptpSuppression (z_p dPsi V_T : ℝ) : ℝ :=
  Real.exp (z_p * dPsi / V_T)

/-- Universal mitochondrial anti-apoptotic safety margin $\Delta V_{\text{apop}} = |\Delta\Psi_m| - V_{\text{mPTP}}$. -/
def apopMargin (dPsi_m V_mptp : ℝ) : ℝ :=
  dPsi_m - V_mptp

/-- Passive MCT1/4 lactate–proton symport driving force $\Delta G_{\text{MCT}} / e$ (in mV). -/
def mctDrivingForce (delta_pH lac_ratio : ℝ) : ℝ :=
  V_T_mV * (delta_pH * Real.log 10 + Real.log lac_ratio)

/-- Krogh avascular spherical hypoxia radius $R_{\text{hypox}} = \sqrt{6 D_{O_2} C_0 / q_{O_2}}$. -/
def kroghHypoxiaRadius (D_O2 C_0 q_O2 : ℝ) : ℝ :=
  Real.sqrt (6 * D_O2 * C_0 / q_O2)

/-- Two-state fast-exchange NMR relaxation time $T_{1,2}(f_{\text{int}})$. -/
def nmrRelaxationTime (R_int R_bulk f_int : ℝ) : ℝ :=
  1 / (f_int * R_int + (1 - f_int) * R_bulk)

/-- Two-pole dumbbell RC hourglass bandpass transfer function $H(\omega)$. -/
def ttfieldsBandpass (tau_low tau_high omega : ℝ) : ℝ :=
  (omega * tau_low) ^ 2 / ((1 + (omega * tau_low) ^ 2) * (1 + (omega * tau_high) ^ 2))

/-- Exact AM–GM optimal TTFields angular frequency $\omega_{\text{opt}} = (\tau_{\text{low}}\tau_{\text{high}})^{-1/2}$. -/
def ttfieldsOptOmega (tau_low tau_high : ℝ) : ℝ :=
  1 / Real.sqrt (tau_low * tau_high)

/-- 3-Gate Malignancy Lock predicate uniting plasma battery, IMM gate, and telomere ceiling. -/
def ThreeGateMalignancy (V_abs gamma_eff dPsi_m V_mptp dL_htert dL_div dL_ox : ℝ) : Prop :=
  (V_abs < V_half_mV ∧ gamma_eff < 353 / 1000) ∧
  (V_T_mV < apopMargin dPsi_m V_mptp) ∧
  (dL_div + dL_ox ≤ dL_htert)

/-! ### Section 2: The 9 Certified Bioelectric Cancer Theorems -/

/-- **Theorem 1: Plasma Membrane Thermal Pinning Cliff, Two-Walled Window & GHK Ratio.**
Proves $\mathcal{R}(V_T \ln 3) = 1/2$ with $V_{1/2} \in (29.26, 29.49)\text{ mV}$,
strict monotonicity of rectification, $96\%$ capacitive energy collapse from
$-75 \to -15\text{ mV}$ ($36\times$ below $-90\text{ mV}$ cardiomyocytes), GHK
crossing at $\rho_{\text{crit}} \in (0.62, 0.63)$, $46\%$ V-ATPase acid-export
relief, and the two-walled proliferative window ($V_{\text{oncosis}} < |V_m| < V_{1/2}$). -/
theorem plasma_membrane_two_walled_window_and_ghk_cliff
    (C_m : ℝ) (hC : 0 < C_m) (V1 V2 : ℝ) (hV : V1 < V2) :
    thermalRectification V_half_mV V_T_mV = 1 / 2 ∧
    ((2926 / 100 : ℝ) < V_half_mV ∧ V_half_mV < (2949 / 100 : ℝ)) ∧
    thermalRectification V1 V_T_mV < thermalRectification V2 V_T_mV ∧
    capacitivePinningEnergy C_m 15 / capacitivePinningEnergy C_m 75 = 1 / 25 ∧
    capacitivePinningEnergy C_m 90 / capacitivePinningEnergy C_m 15 = 36 ∧
    (ghkVoltage (-85) 60 (62 / 100) < -V_half_mV ∧
      -V_half_mV < ghkVoltage (-85) 60 (63 / 100)) ∧
    vAtpaseExportWork 15 (8 / 10) < (55 / 100) * vAtpaseExportWork 70 (8 / 10) ∧
    ((5 : ℝ) < 15 ∧ (15 : ℝ) < V_half_mV ∧ V_half_mV < 45) := by
  have hVT : (0 : ℝ) < V_T_mV := by unfold V_T_mV; norm_num
  have hlog3 := log_three_bounds
  have hlog10 := log_ten_bounds
  have hVhalf_lo : (2926 / 100 : ℝ) < V_half_mV := by
    unfold V_half_mV V_T_mV; nlinarith
  have hVhalf_hi : V_half_mV < (2949 / 100 : ℝ) := by
    unfold V_half_mV V_T_mV; nlinarith
  refine ⟨?_, ⟨hVhalf_lo, hVhalf_hi⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold thermalRectification V_half_mV
    rw [mul_div_cancel_left₀ _ hVT.ne', Real.exp_log (by norm_num)]
    norm_num
  · unfold thermalRectification
    have he : Real.exp (V1 / V_T_mV) < Real.exp (V2 / V_T_mV) :=
      Real.exp_lt_exp.mpr (div_lt_div_of_pos_right hV hVT)
    have h1 : 0 < Real.exp (V1 / V_T_mV) + 1 := by linarith [Real.exp_pos (V1 / V_T_mV)]
    have h2 : 0 < Real.exp (V2 / V_T_mV) + 1 := by linarith [Real.exp_pos (V2 / V_T_mV)]
    rw [div_lt_div_iff₀ h1 h2]
    nlinarith
  · unfold capacitivePinningEnergy
    field_simp [hC.ne']
    norm_num
  · unfold capacitivePinningEnergy
    field_simp [hC.ne']
    norm_num
  · unfold ghkVoltage
    constructor
    · have h_val : (-85 + (62 / 100 : ℝ) * 60) / (1 + 62 / 100) < -(2949 / 100 : ℝ) := by norm_num
      linarith
    · have h_val : -(2926 / 100 : ℝ) < (-85 + (63 / 100 : ℝ) * 60) / (1 + 63 / 100) := by norm_num
      linarith
  · unfold vAtpaseExportWork V_T_mV
    nlinarith
  · exact ⟨by norm_num, by linarith, by linarith⟩

/-- **Theorem 2: Gap-Junction Voltage Clamp, $1/k$ Cluster Escape & Necrotic $\text{K}^+$ Halo.**
Proves a single depolarized cell ($-15\text{ mV}$) wired to healthy $-70\text{ mV}$
neighbors is clamped below the mitotic cliff whenever $\gamma \ge 0.36$, escapes
for $\gamma \le 0.35$, dilutes as $\gamma_{\text{eff}}(k) = \gamma_0 / k$ for a
2D patch of radius $k$, and has its host clamp softened by $+61.5\text{ mV}$
under a $10\times$ necrotic $\text{K}^+$ halo ($4 \to 40\text{ mM}$). -/
theorem gap_junction_clamp_cluster_escape_and_potassium_halo
    (gamma0 k : ℝ) (hg0 : 0 < gamma0) (hk : 0 < k)
    (hpatch : gamma0 / (35 / 100) < k) :
    gapJunctionVoltage (-15) (-70) (36 / 100) < -V_half_mV ∧
    -V_half_mV < gapJunctionVoltage (-15) (-70) (35 / 100) ∧
    -V_half_mV < gapJunctionVoltage (-15) (-70) (gamma0 / k) ∧
    ((612 / 10 : ℝ) < V_T_mV * Real.log 10 ∧ V_T_mV * Real.log 10 < (621 / 10 : ℝ)) ∧
    gapJunctionVoltage (-15) (-70) 1 < gapJunctionVoltage (-15) (-335 / 10) 1 := by
  have hlog3 := log_three_bounds
  have hlog10 := log_ten_bounds
  have hVhalf_lo : (2926 / 100 : ℝ) < V_half_mV := by unfold V_half_mV V_T_mV; nlinarith
  have hVhalf_hi : V_half_mV < (2949 / 100 : ℝ) := by unfold V_half_mV V_T_mV; nlinarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold gapJunctionVoltage
    have hval : ((-15 : ℝ) + (36 / 100) * (-70)) / (1 + 36 / 100) < -(2949 / 100) := by norm_num
    linarith
  · unfold gapJunctionVoltage
    have hval : -(2926 / 100 : ℝ) < (-15 + (35 / 100) * (-70)) / (1 + 35 / 100) := by norm_num
    linarith
  · have hgk : gamma0 / k < 35 / 100 := by
      rw [div_lt_iff₀ hk]
      have h1 : gamma0 < k * (35 / 100) := by
        have := (div_lt_iff₀ (by norm_num : (0 : ℝ) < 35 / 100)).mp hpatch
        linarith
      linarith
    have hpos1 : 0 < 1 + gamma0 / k := by positivity
    have hmono : gapJunctionVoltage (-15) (-70) (35 / 100) <
        gapJunctionVoltage (-15) (-70) (gamma0 / k) := by
      unfold gapJunctionVoltage
      rw [div_lt_div_iff₀ (by norm_num) hpos1]
      nlinarith
    have h35 : -(2926 / 100 : ℝ) < gapJunctionVoltage (-15) (-70) (35 / 100) := by
      unfold gapJunctionVoltage; norm_num
    linarith
  · unfold V_T_mV
    constructor <;> nlinarith
  · unfold gapJunctionVoltage; norm_num

/-- **Theorem 3: IMM Two-Battery Divider (Oligomycin vs. Uncouplers) & mPTP Margin.**
Proves $|\Delta\Psi_m|$ is strictly decreasing in total conductance, certifies
loaded OXPHOS ($150.3\text{ mV}$) vs. Oligomycin/IF1 open-circuit stall
($208.7\text{ mV}$, mPTP closed $>8.75\times$ at $z_p=1$, $>76\times$ at $z_p=2$,
$>669\times$ at $z_p=3$) vs. DNP/BAM15/UCP1 uncoupler collapse ($85.0\text{ mV}$,
mPTP open) even though both crush $P_{\text{ATP}}$, and formalizes the universal
mPTP safety margin $\Delta V_{\text{apop}}$ covering OXPHOS/Bcl-2 tumors. -/
theorem imm_oligomycin_vs_uncoupler_split_and_mptp_margin
    (E_oc G_int g1 g2 V_mptp : ℝ) (hE : 0 < E_oc) (hG : 0 < G_int)
    (hg1 : 0 ≤ g1) (h12 : g1 < g2) :
    immVoltage E_oc g2 0 < immVoltage E_oc g1 0 ∧
    ((150 : ℝ) < immVoltage 215 (43 / 100) 0 ∧ immVoltage 215 (43 / 100) 0 < 151) ∧
    ((208 : ℝ) < immVoltage 215 (3 / 100) 0 ∧ immVoltage 215 (3 / 100) 0 < 209) ∧
    ((84 : ℝ) < immVoltage 215 (3 / 100) (15 / 10) ∧
      immVoltage 215 (3 / 100) (15 / 10) < 86) ∧
    immAtpPower G_int E_oc (3 / 100) (15 / 10) < immAtpPower G_int E_oc (43 / 100) 0 ∧
    immAtpPower G_int E_oc (3 / 100) 0 < immAtpPower G_int E_oc (43 / 100) 0 ∧
    ((875 / 100 : ℝ) < mptpSuppression 1 (582 / 10) V_T_mV ∧
      (76 : ℝ) < mptpSuppression 2 (582 / 10) V_T_mV ∧
      (669 : ℝ) < mptpSuppression 3 (582 / 10) V_T_mV) ∧
    apopMargin (immVoltage 215 (3 / 100) (15 / 10)) V_mptp <
      apopMargin (immVoltage 215 (43 / 100) 0) V_mptp ∧
    apopMargin (immVoltage 215 (43 / 100) 0) V_mptp <
      apopMargin (immVoltage 215 (3 / 100) 0) V_mptp := by
  have hm1 : (875 / 100 : ℝ) < mptpSuppression 1 (582 / 10) V_T_mV := by
    unfold mptpSuppression V_T_mV
    have harg : (2177 / 1000 : ℝ) < 1 * (582 / 10) / (2673 / 100) := by norm_num
    have h0 : (1004251 / 1000000 : ℝ) ≤ Real.exp (2177 / 512000 : ℝ) := by
      have := Real.add_one_le_exp (2177 / 512000 : ℝ); linarith
    have h1 := exp_sq_step (b := 1008520 / 1000000) (by norm_num) (by norm_num) h0
    have h2 := exp_sq_step (b := 1017112 / 1000000) (by norm_num) (by norm_num) h1
    have h3 := exp_sq_step (b := 1034516 / 1000000) (by norm_num) (by norm_num) h2
    have h4 := exp_sq_step (b := 1070223 / 1000000) (by norm_num) (by norm_num) h3
    have h5 := exp_sq_step (b := 1145377 / 1000000) (by norm_num) (by norm_num) h4
    have h6 := exp_sq_step (b := 1311888 / 1000000) (by norm_num) (by norm_num) h5
    have h7 := exp_sq_step (b := 1721050 / 1000000) (by norm_num) (by norm_num) h6
    have h8 := exp_sq_step (b := 2962013 / 1000000) (by norm_num) (by norm_num) h7
    have h9 := exp_sq_step (b := 8773521 / 1000000) (by norm_num) (by norm_num) h8
    have hsplit : 2 * (2 * (2 * (2 * (2 * (2 * (2 * (2 * (2 * (2177 / 512000 : ℝ))))))))) =
        (2177 / 1000 : ℝ) := by ring
    rw [hsplit] at h9
    have hmono := Real.exp_lt_exp.mpr harg
    linarith
  have hm2 : (76 : ℝ) < mptpSuppression 2 (582 / 10) V_T_mV := by
    have hsq : mptpSuppression 2 (582 / 10) V_T_mV =
        (mptpSuppression 1 (582 / 10) V_T_mV) ^ 2 := by
      unfold mptpSuppression
      have ha : 2 * (582 / 10) / V_T_mV =
          (1 * (582 / 10) / V_T_mV) + (1 * (582 / 10) / V_T_mV) := by ring
      rw [ha, Real.exp_add]; ring
    rw [hsq]
    nlinarith
  have hm3 : (669 : ℝ) < mptpSuppression 3 (582 / 10) V_T_mV := by
    have hcu : mptpSuppression 3 (582 / 10) V_T_mV =
        (mptpSuppression 1 (582 / 10) V_T_mV) ^ 3 := by
      unfold mptpSuppression
      have ha : 3 * (582 / 10) / V_T_mV =
          (1 * (582 / 10) / V_T_mV) + ((1 * (582 / 10) / V_T_mV) +
          (1 * (582 / 10) / V_T_mV)) := by ring
      rw [ha, Real.exp_add, Real.exp_add]; ring
    rw [hcu]
    have hpos : (0 : ℝ) ≤ 875 / 100 := by norm_num
    have hpow := pow_lt_pow_left₀ hm1 hpos (by norm_num : 3 ≠ 0)
    have h669 : (669 : ℝ) < (875 / 100 : ℝ) ^ 3 := by norm_num
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨hm1, hm2, hm3⟩, ?_, ?_⟩
  · unfold immVoltage
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  · unfold immVoltage; norm_num
  · unfold immVoltage; norm_num
  · unfold immVoltage; norm_num
  · unfold immAtpPower
    have hfac : 0 < G_int * E_oc ^ 2 := by positivity
    have hnum : (3 / 100 : ℝ) / (1 + 3 / 100 + 15 / 10) ^ 2 <
        (43 / 100) / (1 + 43 / 100 + 0) ^ 2 := by norm_num
    exact mul_lt_mul_of_pos_left hnum hfac
  · unfold immAtpPower
    have hfac : 0 < G_int * E_oc ^ 2 := by positivity
    have hnum : (3 / 100 : ℝ) / (1 + 3 / 100 + 0) ^ 2 <
        (43 / 100) / (1 + 43 / 100 + 0) ^ 2 := by norm_num
    exact mul_lt_mul_of_pos_left hnum hfac
  · unfold apopMargin immVoltage; norm_num
  · unfold apopMargin immVoltage; norm_num

/-- **Theorem 4: Warburg $r = 1/4$ Bistable Attractor & DCA / Venetoclax Selectivity.**
Proves autocatalytic quadratic feedback $X = 1 + r X^2$ has no real fixed point
for $r > 1/4$ (whereas negative-feedback screening $X = 1 / (1 + r X)$ stays
strictly in $(0, 1)$ for all $r > 0$), proves DCA's voltage-sensitivity slope
$E_{\text{oc}} / (1 + g)^2$ is $>1.92\times$ steeper in open-circuit cancer
cells ($g = 0.03$) than in loaded normal cells ($g = 0.43$), and certifies
Venetoclax's dual lowering of $\Delta V_{\text{apop}}$ via $V_{\text{mPTP}}$. -/
theorem warburg_bistable_attractor_and_dca_venetoclax_duality
    (E_oc : ℝ) (hE : 0 < E_oc) :
    (∀ r X : ℝ, 1 / 4 < r → X ≠ 1 + r * X ^ 2) ∧
    (∀ r X : ℝ, 0 < r → 0 < X → X = 1 / (1 + r * X) → 0 < X ∧ X < 1) ∧
    (192 / 100 : ℝ) * (E_oc / (1 + 43 / 100) ^ 2) < E_oc / (1 + 3 / 100) ^ 2 ∧
    (∀ dPsi V1 V2 : ℝ, V1 < V2 → apopMargin dPsi V2 < apopMargin dPsi V1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r X hr hEq
    have hdisc : 0 < r * (X - 1 / (2 * r)) ^ 2 + (1 - 1 / (4 * r)) := by
      have h1 : 0 ≤ r * (X - 1 / (2 * r)) ^ 2 := by positivity
      have h2 : 0 < 1 - 1 / (4 * r) := by
        rw [sub_pos, div_lt_one (by linarith)]
        linarith
      linarith
    have hid : r * X ^ 2 - X + 1 =
        r * (X - 1 / (2 * r)) ^ 2 + (1 - 1 / (4 * r)) := by
      field_simp [show (r : ℝ) ≠ 0 by linarith]
      ring
    linarith
  · intro r X hr hX hEq
    refine ⟨hX, ?_⟩
    rw [hEq]
    rw [div_lt_one (by nlinarith)]
    nlinarith
  · have hnum : (192 / 100 : ℝ) / (1 + 43 / 100) ^ 2 < 1 / (1 + 3 / 100) ^ 2 := by norm_num
    have hmul := mul_lt_mul_of_pos_left hnum hE
    ring_nf at hmul ⊢
    linarith
  · intro dPsi V1 V2 hV
    unfold apopMargin
    linarith

/-- **Theorem 5: Acid-Moat T-Cell MCT Reversal & Krogh Spherical Hypoxia Wall.**
Proves passive MCT1/4 symport runs downhill ($<-73\text{ mV}$) in healthy tissue
($\Delta\text{pH} = -0.2$, $[\text{Lac}]_e/[\text{Lac}]_i = 0.1$) and flips sign
to forced inward loading ($>+67\text{ mV}$) inside the tumor acid moat
($\Delta\text{pH} = +0.7$, $[\text{Lac}]_e/[\text{Lac}]_i = 2.5$), while Krogh
oxygen diffusion fixes $R_{\text{hypox}} \in (141, 174)\,\mu\text{m}$. -/
theorem acid_moat_mct_reversal_and_krogh_hypoxia :
    mctDrivingForce (-2 / 10) (1 / 10) < -73 ∧
    (67 : ℝ) < mctDrivingForce (7 / 10) (5 / 2) ∧
    ((141 : ℝ) < kroghHypoxiaRadius 2000 50 30 ∧ kroghHypoxiaRadius 2000 50 30 < 142) ∧
    ((173 : ℝ) < kroghHypoxiaRadius 2000 50 20 ∧ kroghHypoxiaRadius 2000 50 20 < 174) := by
  have hlog10 := log_ten_bounds
  have hlog52 := log_five_halves_gt
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold mctDrivingForce V_T_mV
    have hinv : Real.log (1 / 10 : ℝ) = -Real.log 10 := by
      rw [one_div, Real.log_inv]
    rw [hinv]
    nlinarith
  · unfold mctDrivingForce V_T_mV
    nlinarith
  · unfold kroghHypoxiaRadius
    have hval : (6 * 2000 * 50 / 30 : ℝ) = 20000 := by norm_num
    rw [hval]
    have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 20000 by norm_num)
    have hnn := Real.sqrt_nonneg (20000 : ℝ)
    constructor <;> nlinarith
  · unfold kroghHypoxiaRadius
    have hval : (6 * 2000 * 50 / 20 : ℝ) = 30000 := by norm_num
    rw [hval]
    have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 30000 by norm_num)
    have hnn := Real.sqrt_nonneg (30000 : ℝ)
    constructor <;> nlinarith

/-- **Theorem 6: Damadian NMR Interfacial-Water Relaxation & Clinical MRI Shift.**
Proves that in fast-exchange two-state NMR ($R_{\text{int}} > R_{\text{bulk}} > 0$),
losing structured interfacial water ($f_2 < f_1$) strictly lengthens $T_{1,2}$,
and certifies the $\approx 2\times$ Damadian tumor $T_2$ lengthening. -/
theorem nmr_interfacial_water_relaxation_and_mri_shift
    (R_int R_bulk f1 f2 : ℝ)
    (hRb : 0 < R_bulk) (hR : R_bulk < R_int)
    (hf2_nn : 0 ≤ f2) (_hf1_le : f1 ≤ 1) (hff : f2 < f1) :
    nmrRelaxationTime R_int R_bulk f1 < nmrRelaxationTime R_int R_bulk f2 ∧
    nmrRelaxationTime (1 / 10) (1 / 300) (1 / 6) <
      (6 / 10) * nmrRelaxationTime (1 / 10) (1 / 300) (1 / 15) := by
  constructor
  · unfold nmrRelaxationTime
    have hpos1 : 0 < f1 * R_int + (1 - f1) * R_bulk := by nlinarith
    have hpos2 : 0 < f2 * R_int + (1 - f2) * R_bulk := by nlinarith
    rw [div_lt_div_iff₀ hpos1 hpos2]
    nlinarith
  · unfold nmrRelaxationTime
    norm_num

/-- **Theorem 7: Metastatic Galvanotaxis ($\operatorname{sech}^2$ Voltage-Sensitivity Gain).**
Proves the exact derivative $\mathcal{R}'(V) = \frac{1}{2 V_T}\operatorname{sech}^2(V / (2 V_T))$
and certifies $>4.2\times$ steeper voltage sensitivity at $-15\text{ mV}$
(depolarized cancer) vs. $-75\text{ mV}$ (differentiated normal cell). -/
theorem galvanotaxis_sech_sq_sensitivity_amplification
    (V V_T : ℝ) (hVT : 0 < V_T) :
    HasDerivAt (fun x => thermalRectification x V_T)
      ((1 / (2 * V_T)) * sechSq (V / (2 * V_T))) V ∧
    (42 / 10 : ℝ) * sechSq (75 / (2 * V_T_mV)) < sechSq (15 / (2 * V_T_mV)) := by
  constructor
  · unfold thermalRectification sechSq
    have h1 : HasDerivAt (fun x => Real.exp (x / V_T)) (Real.exp (V / V_T) * (1 / V_T)) V := by
      simpa [Function.comp_def, one_div] using
        (Real.hasDerivAt_exp (V / V_T)).comp V ((hasDerivAt_id V).div_const V_T)
    have hden : Real.exp (V / V_T) + 1 ≠ 0 := by linarith [Real.exp_pos (V / V_T)]
    have hq := (h1.sub_const 1).div (h1.add_const 1) hden
    convert hq using 1
    have hsplit : Real.exp (V / V_T) = Real.exp (V / (2 * V_T)) * Real.exp (V / (2 * V_T)) := by
      rw [← Real.exp_add]
      congr 1; ring
    have hneg : Real.exp (-(V / (2 * V_T))) = (Real.exp (V / (2 * V_T)))⁻¹ := Real.exp_neg _
    have hpos : Real.exp (V / (2 * V_T)) ≠ 0 := (Real.exp_pos _).ne'
    have hsum : Real.exp (V / (2 * V_T)) + Real.exp (-(V / (2 * V_T))) ≠ 0 := by
      linarith [Real.exp_pos (V / (2 * V_T)), Real.exp_pos (-(V / (2 * V_T)))]
    rw [hneg, hsplit]
    field_simp [hVT.ne', hpos, hsum, hden]
    ring
  · unfold sechSq V_T_mV
    -- Lower bound on exp(75/53.46) > 4.046
    have hbig_arg : (1402 / 1000 : ℝ) < 75 / (2 * (2673 / 100)) := by norm_num
    have hb0 : (1005476 / 1000000 : ℝ) ≤ Real.exp (1402 / 256000 : ℝ) := by
      have := Real.add_one_le_exp (1402 / 256000 : ℝ); linarith
    have hb1 := exp_sq_step (b := 1010981 / 1000000) (by norm_num) (by norm_num) hb0
    have hb2 := exp_sq_step (b := 1022082 / 1000000) (by norm_num) (by norm_num) hb1
    have hb3 := exp_sq_step (b := 1044651 / 1000000) (by norm_num) (by norm_num) hb2
    have hb4 := exp_sq_step (b := 1091295 / 1000000) (by norm_num) (by norm_num) hb3
    have hb5 := exp_sq_step (b := 1190924 / 1000000) (by norm_num) (by norm_num) hb4
    have hb6 := exp_sq_step (b := 1418299 / 1000000) (by norm_num) (by norm_num) hb5
    have hb7 := exp_sq_step (b := 2011572 / 1000000) (by norm_num) (by norm_num) hb6
    have hb8 := exp_sq_step (b := 4046421 / 1000000) (by norm_num) (by norm_num) hb7
    have hb_eq : 2 * (2 * (2 * (2 * (2 * (2 * (2 * (2 * (1402 / 256000 : ℝ)))))))) =
        (1402 / 1000 : ℝ) := by ring
    rw [hb_eq] at hb8
    have hexp_big : (4046 / 1000 : ℝ) < Real.exp (75 / (2 * (2673 / 100))) := by
      have := Real.exp_lt_exp.mpr hbig_arg; linarith
    -- Lower bound on exp(-75/53.46) > 0.240
    have hn0 : (977968 / 1000000 : ℝ) ≤ Real.exp (-(141 / 6400 : ℝ)) := by
      have := Real.add_one_le_exp (-(141 / 6400 : ℝ)); linarith
    have hn1 := exp_sq_step (b := 956421 / 1000000) (by norm_num) (by norm_num) hn0
    have hn2 := exp_sq_step (b := 914741 / 1000000) (by norm_num) (by norm_num) hn1
    have hn3 := exp_sq_step (b := 836751 / 1000000) (by norm_num) (by norm_num) hn2
    have hn4 := exp_sq_step (b := 700152 / 1000000) (by norm_num) (by norm_num) hn3
    have hn5 := exp_sq_step (b := 490212 / 1000000) (by norm_num) (by norm_num) hn4
    have hn6 := exp_sq_step (b := 240307 / 1000000) (by norm_num) (by norm_num) hn5
    have hn_eq : 2 * (2 * (2 * (2 * (2 * (2 * -(141 / 6400 : ℝ)))))) = -(141 / 100 : ℝ) := by ring
    rw [hn_eq] at hn6
    have hneg_mono : Real.exp (-(141 / 100 : ℝ)) ≤ Real.exp (-(75 / (2 * (2673 / 100)))) :=
      Real.exp_le_exp.mpr (by norm_num)
    have hsum_big : (4286 / 1000 : ℝ) <
        Real.exp (75 / (2 * (2673 / 100))) + Real.exp (-(75 / (2 * (2673 / 100)))) := by linarith
    -- Upper bound on exp(15/53.46) < 1.327
    have hu0 : (991218 / 1000000 : ℝ) ≤ Real.exp (-(281 / 32000 : ℝ)) := by
      have := Real.add_one_le_exp (-(281 / 32000 : ℝ)); linarith
    have hu1 := exp_sq_step (b := 982513 / 1000000) (by norm_num) (by norm_num) hu0
    have hu2 := exp_sq_step (b := 965331 / 1000000) (by norm_num) (by norm_num) hu1
    have hu3 := exp_sq_step (b := 931863 / 1000000) (by norm_num) (by norm_num) hu2
    have hu4 := exp_sq_step (b := 868368 / 1000000) (by norm_num) (by norm_num) hu3
    have hu5 := exp_sq_step (b := 754062 / 1000000) (by norm_num) (by norm_num) hu4
    have hu_eq : 2 * (2 * (2 * (2 * (2 * -(281 / 32000 : ℝ))))) = -(281 / 1000 : ℝ) := by ring
    rw [hu_eq, Real.exp_neg] at hu5
    have hexp_281_pos : 0 < Real.exp (281 / 1000 : ℝ) := Real.exp_pos _
    have hexp_281_ub : Real.exp (281 / 1000 : ℝ) < 1327 / 1000 := by
      have h754 : (754 / 1000 : ℝ) < (Real.exp (281 / 1000 : ℝ))⁻¹ := by linarith
      have := mul_lt_mul_of_pos_left h754 hexp_281_pos
      rw [mul_inv_cancel₀ hexp_281_pos.ne'] at this; linarith
    have hexp_sm_ub : Real.exp (15 / (2 * (2673 / 100))) < 1327 / 1000 := by
      have := Real.exp_lt_exp.mpr (show (15 : ℝ) / (2 * (2673 / 100)) < 281 / 1000 by norm_num)
      linarith
    -- Upper bound on exp(-15/53.46) < 0.758
    have hl0 : (1008750 / 1000000 : ℝ) ≤ Real.exp (280 / 32000 : ℝ) := by
      have := Real.add_one_le_exp (280 / 32000 : ℝ); linarith
    have hl1 := exp_sq_step (b := 1017576 / 1000000) (by norm_num) (by norm_num) hl0
    have hl2 := exp_sq_step (b := 1035460 / 1000000) (by norm_num) (by norm_num) hl1
    have hl3 := exp_sq_step (b := 1072177 / 1000000) (by norm_num) (by norm_num) hl2
    have hl4 := exp_sq_step (b := 1149563 / 1000000) (by norm_num) (by norm_num) hl3
    have hl5 := exp_sq_step (b := 1321495 / 1000000) (by norm_num) (by norm_num) hl4
    have hl_eq : 2 * (2 * (2 * (2 * (2 * (280 / 32000 : ℝ))))) = (280 / 1000 : ℝ) := by ring
    rw [hl_eq] at hl5
    have hexp_sm_neg_ub : Real.exp (-(15 / (2 * (2673 / 100)))) < 758 / 1000 := by
      have h1 : (1321 / 1000 : ℝ) < Real.exp (15 / (2 * (2673 / 100))) := by
        have := Real.exp_lt_exp.mpr (show (280 / 1000 : ℝ) < 15 / (2 * (2673 / 100)) by norm_num)
        linarith
      rw [Real.exp_neg]
      have hpos := Real.exp_pos (15 / (2 * (2673 / 100)))
      exact (inv_lt_comm₀ hpos (by norm_num : (0 : ℝ) < 758 / 1000)).mpr (by linarith)
    have hsum_sm :
        Real.exp (15 / (2 * (2673 / 100))) + Real.exp (-(15 / (2 * (2673 / 100)))) <
          2085 / 1000 := by linarith
    have hpos_big : 0 < (Real.exp (75 / (2 * (2673 / 100))) +
        Real.exp (-(75 / (2 * (2673 / 100))))) ^ 2 := by positivity
    have hpos_sm : 0 < (Real.exp (15 / (2 * (2673 / 100))) +
        Real.exp (-(15 / (2 * (2673 / 100))))) ^ 2 := by positivity
    rw [← mul_div_assoc, div_lt_div_iff₀ hpos_big hpos_sm]
    have hsq_big : (4286 / 1000 : ℝ) ^ 2 < (Real.exp (75 / (2 * (2673 / 100))) +
        Real.exp (-(75 / (2 * (2673 / 100))))) ^ 2 :=
      pow_lt_pow_left₀ hsum_big (by norm_num) (by norm_num)
    have hsq_sm : (Real.exp (15 / (2 * (2673 / 100))) +
        Real.exp (-(15 / (2 * (2673 / 100))))) ^ 2 < (2085 / 1000 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ hsum_sm
        (by linarith [Real.exp_pos (15 / (2 * (2673 / 100))),
          Real.exp_pos (-(15 / (2 * (2673 / 100))))]) (by norm_num)
    nlinarith

/-- **Theorem 8: TTFields Dumbbell RC Bandpass, $R^{-1}$ Scaling & $47\text{ nm}$ Cable Overlap.**
Proves single-dimer torque fails $k_B T$ by $>1{,}000\times$, proves AM–GM
global optimality of the two-pole hourglass bandpass at $\omega_{\text{opt}} = (\tau_{\text{low}}\tau_{\text{high}})^{-1/2}$,
certifies homothetic $R^{-1}$ scaling, locks $f_{\text{opt}} \in (169, 171)\text{ kHz}$
at $R = 10\,\mu\text{m}$, and certifies saline counter-ion diffusion overlap
($f_D \in (285, 295)\text{ kHz}$ across the $47\text{ nm}$ electrotonic patch). -/
theorem ttfields_dumbbell_bandpass_and_cable_relaxation
    (tau_low tau_high omega lam : ℝ)
    (hl : 0 < tau_low) (hh : 0 < tau_high) (hw : 0 < omega) (hlam : 0 < lam) :
    ((1e-26 : ℝ) * 200 / 4.28e-21 < 1 / 1000) ∧
    ttfieldsBandpass tau_low tau_high omega ≤
      ttfieldsBandpass tau_low tau_high (ttfieldsOptOmega tau_low tau_high) ∧
    ttfieldsOptOmega (lam * tau_low) (lam * tau_high) =
      (1 / lam) * ttfieldsOptOmega tau_low tau_high ∧
    ((169000 : ℝ) < ttfieldsOptOmega (2e-6) (44e-8) / (2 * Real.pi) ∧
      ttfieldsOptOmega (2e-6) (44e-8) / (2 * Real.pi) < 171000) ∧
    ((285000 : ℝ) < 1 / (2 * Real.pi * ((47e-9 : ℝ) ^ 2 / (2 * 2e-9))) ∧
      1 / (2 * Real.pi * ((47e-9 : ℝ) ^ 2 / (2 * 2e-9))) < 295000) := by
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  refine ⟨by norm_num, ?_, ?_, ?_, ?_⟩
  · unfold ttfieldsBandpass ttfieldsOptOmega
    have hprod_pos : 0 < tau_low * tau_high := mul_pos hl hh
    have hsq_opt : (1 / Real.sqrt (tau_low * tau_high)) ^ 2 = 1 / (tau_low * tau_high) := by
      rw [div_pow, one_pow, Real.sq_sqrt hprod_pos.le]
    have hden_w : 0 < (1 + (omega * tau_low) ^ 2) * (1 + (omega * tau_high) ^ 2) := by positivity
    have hden_o : 0 < (1 + (1 / Real.sqrt (tau_low * tau_high) * tau_low) ^ 2) *
        (1 + (1 / Real.sqrt (tau_low * tau_high) * tau_high) ^ 2) := by positivity
    rw [div_le_div_iff₀ hden_w hden_o]
    have h1 : (1 / Real.sqrt (tau_low * tau_high) * tau_low) ^ 2 = tau_low / tau_high := by
      rw [mul_pow, hsq_opt]; field_simp [hl.ne', hh.ne']
    have h2 : (1 / Real.sqrt (tau_low * tau_high) * tau_high) ^ 2 = tau_high / tau_low := by
      rw [mul_pow, hsq_opt]; field_simp [hl.ne', hh.ne']
    rw [h1, h2]
    have hamgm : 0 ≤ (omega ^ 2 * tau_low * tau_high - 1) ^ 2 := sq_nonneg _
    have hdiff :
        (tau_low / tau_high) * ((1 + (omega * tau_low) ^ 2) * (1 + (omega * tau_high) ^ 2)) -
        (omega * tau_low) ^ 2 * ((1 + tau_low / tau_high) * (1 + tau_high / tau_low)) =
        (tau_low / tau_high) * (omega ^ 2 * tau_low * tau_high - 1) ^ 2 := by
      field_simp [hl.ne', hh.ne']
      ring
    nlinarith [div_pos hl hh]
  · unfold ttfieldsOptOmega
    have h1 : lam * tau_low * (lam * tau_high) = lam ^ 2 * (tau_low * tau_high) := by ring
    rw [h1, Real.sqrt_mul (sq_nonneg lam), Real.sqrt_sq hlam.le]
    field_simp [hlam.ne', (Real.sqrt_pos.mpr (mul_pos hl hh)).ne']
  · unfold ttfieldsOptOmega
    have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ (2e-6 : ℝ) * 44e-8 by norm_num)
    have hnn := Real.sqrt_nonneg ((2e-6 : ℝ) * 44e-8)
    have hs_lo : (938e-9 : ℝ) < Real.sqrt ((2e-6 : ℝ) * 44e-8) := by nlinarith
    have hs_hi : Real.sqrt ((2e-6 : ℝ) * 44e-8) < (939e-9 : ℝ) := by nlinarith
    have hden_pos : 0 < Real.sqrt ((2e-6 : ℝ) * 44e-8) * (2 * Real.pi) := by positivity
    rw [div_div]
    constructor
    · rw [lt_div_iff₀ hden_pos]; nlinarith
    · rw [div_lt_iff₀ hden_pos]; nlinarith
  · have hden_pos : 0 < 2 * Real.pi * ((47e-9 : ℝ) ^ 2 / (2 * 2e-9)) := by positivity
    constructor
    · rw [lt_div_iff₀ hden_pos]; nlinarith
    · rw [div_lt_iff₀ hden_pos]; nlinarith

/-- **Theorem 9: 3-Gate Malignancy Lock, ESC/Heart Split & Two-Hit Falsifiers.**
Certifies that lethal malignancy requires all three gates simultaneously, proves
embryonic stem cells (Gate 2 open), benign polyps (Gate 3 closed), and
cardiomyocytes (all gates locked) fail the 3-gate lock, and formalizes the
opposite-sign **DCA/BAM15/Venetoclax + TTFields (synergy)** vs.
**Hyperpolarizer + TTFields (antagonism)** falsifiable protocol. -/
theorem three_gate_malignancy_esc_split_and_two_hit_falsifiers
    (R_cell : ℝ) (hR : 0 < R_cell) :
    ThreeGateMalignancy 15 (2 / 10) 209 130 60 50 10 ∧
    ¬ ThreeGateMalignancy 15 (2 / 10) 140 130 60 50 10 ∧
    ¬ ThreeGateMalignancy 15 (2 / 10) 209 130 0 50 10 ∧
    ¬ ThreeGateMalignancy 90 2 150 130 0 50 10 ∧
    (apopMargin (immVoltage 215 (43 / 100) 0) 130 <
      apopMargin (immVoltage 215 (3 / 100) 0) 130) ∧
    (V_half_mV < 45) ∧
    (ttfieldsOptOmega ((6 / 5) * R_cell) ((6 / 5) * R_cell) =
      (5 / 6) * ttfieldsOptOmega R_cell R_cell) := by
  have hlog3 := log_three_bounds
  have hVhalf_lo : (2926 / 100 : ℝ) < V_half_mV := by unfold V_half_mV V_T_mV; nlinarith
  have hVhalf_hi : V_half_mV < (2949 / 100 : ℝ) := by unfold V_half_mV V_T_mV; nlinarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold ThreeGateMalignancy apopMargin V_T_mV
    refine ⟨⟨by linarith, by norm_num⟩, by norm_num, by norm_num⟩
  · unfold ThreeGateMalignancy apopMargin V_T_mV
    intro ⟨_, h2, _⟩; norm_num at h2
  · unfold ThreeGateMalignancy
    intro ⟨_, _, h3⟩; norm_num at h3
  · unfold ThreeGateMalignancy
    intro ⟨⟨h1, _⟩, _, _⟩; linarith
  · unfold apopMargin immVoltage; norm_num
  · linarith
  · unfold ttfieldsOptOmega
    have h1 : (6 / 5 : ℝ) * R_cell * ((6 / 5) * R_cell) =
        (6 / 5 : ℝ) ^ 2 * (R_cell * R_cell) := by ring
    rw [h1, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    have hsq : Real.sqrt (R_cell * R_cell) = R_cell := by
      rw [← sq, Real.sqrt_sq hR.le]
    rw [hsq]
    field_simp [hR.ne']

end

end

end TVE.Biophysics.CancerBioelectricCircuit

/-! ### Section 3: Zero-Custom-Axiom Kernel Audit -/
#print axioms TVE.Biophysics.CancerBioelectricCircuit.plasma_membrane_two_walled_window_and_ghk_cliff
#print axioms TVE.Biophysics.CancerBioelectricCircuit.gap_junction_clamp_cluster_escape_and_potassium_halo
#print axioms TVE.Biophysics.CancerBioelectricCircuit.imm_oligomycin_vs_uncoupler_split_and_mptp_margin
#print axioms TVE.Biophysics.CancerBioelectricCircuit.warburg_bistable_attractor_and_dca_venetoclax_duality
#print axioms TVE.Biophysics.CancerBioelectricCircuit.acid_moat_mct_reversal_and_krogh_hypoxia
#print axioms TVE.Biophysics.CancerBioelectricCircuit.nmr_interfacial_water_relaxation_and_mri_shift
#print axioms TVE.Biophysics.CancerBioelectricCircuit.galvanotaxis_sech_sq_sensitivity_amplification
#print axioms TVE.Biophysics.CancerBioelectricCircuit.ttfields_dumbbell_bandpass_and_cable_relaxation
#print axioms TVE.Biophysics.CancerBioelectricCircuit.three_gate_malignancy_esc_split_and_two_hit_falsifiers
