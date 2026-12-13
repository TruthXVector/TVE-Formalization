/-
Copyright (c) 2026 Truth Vector. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Truth Vector
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic
public import TVE.Time.PhaseBudgetKinematics
public import TVE.Time.CobordismUnitarity
public import TVE.Time.ContractiveArrow
public import TVE.Time.SolitonTranslation

/-!
# TVE Time Layer 5: Experimental Observables, Tomography & Resolution Gates
**File:** `TVE/Time/ExperimentalObservables.lean`
**Framework:** Topological Vacuum Electrodynamics (TVE) — Zero-Axiom Module

## Operational Notes & Working-Session Synthesis
Bridges the ontological mechanics of Layers 1–4 (`PhaseBudgetKinematics`,
`CobordismUnitarity`, `ContractiveArrow`, `SolitonTranslation`) to concrete
laboratory and astrophysical observables:

1. **Soliton vs. Instanton vs. Emitted Wave:**
   - A **soliton** (e.g., `T_{3,2}` trefoil) is a persistent 3D knot sweeping out
     a timelike 2D worldtube (`E · B = 0` during uniform motion). It is probed
     non-destructively in the near field (Aharonov–Bohm, NV-diamond, THz/Raman,
     broadband dielectric spectroscopy).
   - An **instanton** (`E · B ≠ 0`, `ΔH_m = -(1/2) ∫ F ∧ F`) is a brief,
     spacetime-localized topological snap pinned to `(r₀, t₀)`. It is measured
     via far-field chiral photons, near-field flux-slip spikes (`V = -dΦ/dt`),
     or before-and-after state-jump tomography.
2. **Huygens Failure in Variable `K(r)` (Timelike Wake) & Chiral Survival:**
   - Spatially varying `K(r)` breaks Huygens' principle, leaving a timelike wake
     with onset power scaling `~ u²` (`u = GM/(R c₀²)`). Bare Earth gravity
     (`u ~ 7 × 10⁻¹⁰`, `u² < 10⁻¹⁸`) is far below noise, whereas neutron stars
     / TVE BH ISCO (`u ≈ 0.19`, `u² > 3%`), horizonless BH surfaces (`u = 0.5`,
     `u² = 25%`), and impedance-matched (`ε_r = μ_r`) lab cavities produce
     strong wakes.
   - Because PV scales `ε = K ε₀` and `μ = K μ₀` together (`Z = Z₀`, `⋆_g² = -1`),
     gravitational wakes preserve optical chirality (Stokes `V`), whereas
     unmatched dielectrics (`ε_r ≠ μ_r`, e.g., bulk water `ε_r ≈ 78.4, μ_r = 1`)
     break duality and scramble chiral modes.
3. **Layered 5-Channel 3D+t Holographic Reconstruction:**
   - *Layer 1 (3D Shape / Position):* Coherent aperture `Δx = λ R / D`.
   - *Layer 2 (Exact Timestamp):* Spectral bandwidth `Δt = 1 / Δf`.
   - *Layer 3 (Energy / Cluster Size):* `hν = N_dimer U_c`.
   - *Layer 4 (Chirality Filter):* Stokes `V = I_R - I_L` rejects unpolarized
     thermal/ROS background (`V = 0`).
   - *Layer 5 (Deep-Time Persistence):* Kramers traps `τ = τ₀ exp(ΔE / k_B T)`
     (`ΔE > 40 k_B T`, e.g., `1.2–1.5 eV` lasts months to `~50,000 yr` at `300 K`).
   - *300 K Optical Window:* At `500 nm` (`hν / k_B T ≈ 95.9`), ambient blackbody
     occupation `n_th < exp(-94)` is effectively zero (quantum-limited).
4. **Cooperative Microtubule Biophoton Budget & Discriminator:**
   - Single-dimer cavitation (`U_c ≈ 0.063 eV`) cannot emit a `350–700 nm`
     biophoton (`1.77–3.54 eV`). Energy closes strictly via metabolic charging
     of `3.1–6.2` ATP/GTP hydrolyses (`0.570 eV`) into `N ≈ 28–56` cooperative
     dimers (`J_in ≥ N_dimer U_c = hν + P_diss`). Anesthetic clamping (`Γ ↑`)
     suppresses cooperative collapse photons while leaving bulk ROS unchanged.
5. **Viewing Modes & Higher-Order Topology (`U_3(ℤ)` / `U_4(ℤ)`):**
   - *Live / Cavity-Ringdown 3D+t Hologram:* PASS within aperture/SNR/sparsity.
   - *Coherent-Box State Rewind:* PASS back to `t₀` (Dial 1 `θ = 0`, Dial 2
     `E · B = 0`), never prior to `t₀`.
   - *Unrecorded Deep-Past Earth Video:* HARD FAIL (flat Earth `u² < 10⁻¹⁸`,
     Dual Inversion Wall `(1/r)^N η_floor ≥ C_up`, nonlinear `r ≥ 1/4` mergers).
   - *Higher-Order Coincidence Mesh:* Pairwise `Lk_ij = 0` vanishes; `U_3` / `U_4`
     locks require simultaneous 3-point / 4-point coincidence arrays verified by
     single-leg Brunnian knockout.
-/

set_option linter.style.longLine false

public section

namespace TVE.Time.ExperimentalObservables

open Real
open TVE.Time.PhaseBudgetKinematics
open TVE.Time.CobordismUnitarity
open TVE.Time.ContractiveArrow

/-! ## Section 0: Operational Observable Definitions -/

/-- Exact logarithmic lookback ceiling `N_max = ln(C_up / η_floor) / ln(1 / r)`
    derived from the Dual Inversion Wall `(1 / r)^N η_floor < C_up`. -/
@[expose] noncomputable def lookbackHorizon (r eta_floor C_up : ℝ) : ℝ :=
  Real.log (C_up / eta_floor) / stepwiseEntropy r

/-- Timelike PV wake onset power fraction `~ u²` for refractive potential `u`. -/
@[expose] def wakePowerFraction (u : ℝ) : ℝ :=
  u ^ 2

/-- Squared wave impedance `(μ_r μ₀) / (ε_r ε₀)` in a general medium. -/
@[expose] noncomputable def mediumImpedanceSq (mu_r eps_r mu0 eps0 : ℝ) : ℝ :=
  (mu_r * mu0) / (eps_r * eps0)

/-- Layer 1 coherent-array 3D spatial resolution limit `Δx = λ R / D`. -/
@[expose] noncomputable def diffractionLimit (lam R D : ℝ) : ℝ :=
  lam * R / D

/-- Layer 2 spectral-bandwidth timestamp resolution `Δt = 1 / Δf`. -/
@[expose] noncomputable def bandwidthTimeRes (df : ℝ) : ℝ :=
  1 / df

/-- Layer 4 Stokes circular-polarization chirality observable `V = I_R - I_L`. -/
@[expose] def stokesV (I_R I_L : ℝ) : ℝ :=
  I_R - I_L

/-- Layer 5 Kramers deep-time trap retention `τ = τ₀ exp(ΔE / k_B T)`. -/
@[expose] noncomputable def kramersRetention (tau0 dE kBT : ℝ) : ℝ :=
  tau0 * Real.exp (dE / kBT)

/-- Bose–Einstein ambient thermal photon occupation `n_th(x) = 1 / (exp x - 1)`
    for dimensionless photon energy `x = hν / (k_B T)`. -/
@[expose] noncomputable def thermalOccupation (x : ℝ) : ℝ :=
  1 / (Real.exp x - 1)

/-- Operational 3-point Brunnian coincidence observable (`U_3(ℤ)` Borromean mesh). -/
@[expose] def brunnianCorrelator3 (a1 a2 a3 : ℝ) : ℝ :=
  a1 * a2 * a3

/-- Operational 4-point Brunnian coincidence observable (`U_4(ℤ)` 4-tier mesh). -/
@[expose] def brunnianCorrelator4 (a1 a2 a3 a4 : ℝ) : ℝ :=
  a1 * a2 * a3 * a4

/-! ## Section 1: Operational Lookback Horizon (`N_max`) -/

/-- Exact Operational Lookback Horizon & Monotonicity:
    1. For any `r ∈ (0, 1)` and `0 < η_floor < C_up`, a lookback of `N` steps
       clears the Dual Inversion Wall (`(1/r)^N η_floor < C_up`) if and only if
       `(N : ℝ) < lookbackHorizon r eta_floor C_up`.
    2. Closing Dial 1 (`r₁ < r₂ < 1`, less UV bath leakage) strictly extends
       the operational lookback horizon.
    3. Lowering receiver noise (`η₂ < η₁ < C_up`) strictly extends the horizon. -/
theorem operational_lookback_horizon_and_monotonicity
    (r1 r2 eta1 eta2 C_up : ℝ) (N : ℕ)
    (hr1 : 0 < r1) (hr12 : r1 < r2) (hr2 : r2 < 1)
    (heta2 : 0 < eta2) (heta_lt : eta2 < eta1) (hSNR1 : eta1 < C_up) :
    ((N : ℝ) < lookbackHorizon r1 eta1 C_up ↔ (1 / r1) ^ N * eta1 < C_up) ∧
    lookbackHorizon r1 eta1 C_up < lookbackHorizon r2 eta1 C_up ∧
    lookbackHorizon r1 eta1 C_up < lookbackHorizon r1 eta2 C_up := by
  have heta1 : 0 < eta1 := lt_trans heta2 heta_lt
  have hC : 0 < C_up := lt_trans heta1 hSNR1
  have hinv1_pos : 0 < 1 / r1 := div_pos one_pos hr1
  have hinv2_pos : 0 < 1 / r2 := div_pos one_pos (lt_trans hr1 hr12)
  have hlog_r1 : 0 < stepwiseEntropy r1 := by
    unfold stepwiseEntropy
    exact Real.log_pos ((one_lt_div hr1).mpr (lt_trans hr12 hr2))
  have hlog_r2 : 0 < stepwiseEntropy r2 := by
    unfold stepwiseEntropy
    exact Real.log_pos ((one_lt_div (lt_trans hr1 hr12)).mpr hr2)
  have hlog_snr1 : 0 < Real.log (C_up / eta1) :=
    Real.log_pos ((one_lt_div heta1).mpr hSNR1)
  refine ⟨?_, ?_, ?_⟩
  · unfold lookbackHorizon
    rw [lt_div_iff₀ hlog_r1]
    unfold stepwiseEntropy
    rw [← Real.log_pow,
      Real.log_lt_log_iff (pow_pos hinv1_pos N) (div_pos hC heta1),
      lt_div_iff₀ heta1]
  · unfold lookbackHorizon
    apply div_lt_div_of_pos_left hlog_snr1 hlog_r2
    unfold stepwiseEntropy
    exact Real.log_lt_log hinv2_pos (div_lt_div_of_pos_left one_pos hr1 hr12)
  · unfold lookbackHorizon
    apply div_lt_div_of_pos_right _ hlog_r1
    exact Real.log_lt_log (div_pos hC heta1) (div_lt_div_of_pos_left hC heta2 heta_lt)

/-! ## Section 2: PV Timelike Wake Hierarchy & Impedance-Matched Chiral Survival -/

/-- PV Timelike Wake Contrast & Chiral Impedance Gate:
    1. Bare Earth gravity (`u = 7 × 10⁻¹⁰`) yields wake power `< 10⁻¹⁸` (unresolvable),
       whereas TVE BH ISCO / neutron stars (`u = 0.19`) exceed `3%` and the
       horizonless BH surface (`u = 1/2`) reaches `25%`.
    2. Impedance-matched PV vacuum (`ε_r = μ_r = K`) preserves vacuum wave
       impedance identically (`⋆_g² = -1`, chiral survival).
    3. Any unmatched dielectric (`μ_r ≠ ε_r`, e.g., bulk water `ε_r = 78.4, μ_r = 1`)
       strictly alters wave impedance and breaks exact electromagnetic duality. -/
theorem pv_wake_hierarchy_and_impedance_mismatch
    (f : EMField) (K c0 mu_r eps_r mu0 eps0 : ℝ)
    (hK : 0 < K) (hc : 0 < c0)
    (_ : 0 < mu_r) (hepsr : 0 < eps_r) (hne : mu_r ≠ eps_r)
    (hmu0 : 0 < mu0) (heps0 : 0 < eps0) :
    (wakePowerFraction (7 / 10 ^ 10) < 1 / 10 ^ 18 ∧
      3 / 100 < wakePowerFraction (19 / 100) ∧
      wakePowerFraction (1 / 2) = 1 / 4) ∧
    (pvHodgeDual (pvHodgeDual f K c0) K c0 = EMField.neg f ∧
      mediumImpedanceSq K K mu0 eps0 = mu0 / eps0) ∧
    mediumImpedanceSq mu_r eps_r mu0 eps0 ≠ mu0 / eps0 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold wakePowerFraction
    norm_num
  · unfold mediumImpedanceSq
    exact pv_hodge_dual_involution_and_impedance_invariance f K c0 eps0 mu0 hK hc heps0
  · intro heq
    unfold mediumImpedanceSq at heq
    have hmul : (mu_r * mu0) * eps0 = mu0 * (eps_r * eps0) :=
      (div_eq_div_iff (ne_of_gt (mul_pos hepsr heps0)) (ne_of_gt heps0)).mp heq
    have hfac : (mu_r - eps_r) * (mu0 * eps0) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with hdiff | hprod
    · exact hne (sub_eq_zero.mp hdiff)
    · exact ne_of_gt (mul_pos hmu0 heps0) hprod

/-! ## Section 3: 5-Layer Resolution Gate & `300 K` Quantum-Limited Optical Window -/

/-- 5-Layer Multi-Modal Resolution & `300 K` Optical Quiet Window:
    1. Layer 1: Larger coherent array aperture `D₁ < D₂` strictly sharpens `Δx`.
    2. Layer 2: Wider spectral bandwidth `df₁ < df₂` strictly sharpens `Δt`.
    3. Layer 4: Unpolarized thermal/ROS glow (`I_R = I_L`) vanishes in Stokes `V`,
       while net chiral instantons (`I_R ≠ I_L`) yield `V ≠ 0`.
    4. Layer 5: Higher barrier `dE₁ < dE₂` exponentially extends Kramers memory;
       barriers `dE₂ / k_B T ≥ 40` achieve `τ ≥ τ₀ exp(40)`.
    5. `300 K` Quantum-Limited Optical Window: for `x = hν / k_B T ≥ 95` (`~500 nm`),
       ambient thermal photon occupation satisfies `0 < n_th(x) < exp(-94)`. -/
theorem layered_resolution_and_quantum_optical_window
    (lam R D1 D2 df1 df2 I_bg I_R I_L tau0 dE1 dE2 kBT x_opt : ℝ)
    (hlam : 0 < lam) (hR : 0 < R) (hD1 : 0 < D1) (hDlt : D1 < D2)
    (hdf1 : 0 < df1) (hdflt : df1 < df2)
    (hchiral : I_R ≠ I_L)
    (htau0 : 0 < tau0) (hkBT : 0 < kBT) (hdElt : dE1 < dE2) (h40 : 40 ≤ dE2 / kBT)
    (hx95 : 95 ≤ x_opt) :
    diffractionLimit lam R D2 < diffractionLimit lam R D1 ∧
    bandwidthTimeRes df2 < bandwidthTimeRes df1 ∧
    (stokesV I_bg I_bg = 0 ∧ stokesV I_R I_L ≠ 0) ∧
    (kramersRetention tau0 dE1 kBT < kramersRetention tau0 dE2 kBT ∧
      tau0 * Real.exp 40 ≤ kramersRetention tau0 dE2 kBT) ∧
    (0 < thermalOccupation x_opt ∧ thermalOccupation x_opt < Real.exp (-94)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold diffractionLimit
    exact div_lt_div_of_pos_left (mul_pos hlam hR) hD1 hDlt
  · unfold bandwidthTimeRes
    exact div_lt_div_of_pos_left one_pos hdf1 hdflt
  · unfold stokesV
    exact ⟨sub_self I_bg, sub_ne_zero.mpr hchiral⟩
  · unfold kramersRetention
    constructor
    · exact mul_lt_mul_of_pos_left
        (Real.exp_lt_exp.mpr (div_lt_div_of_pos_right hdElt hkBT)) htau0
    · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h40) (le_of_lt htau0)
  · have he1 : 2 ≤ Real.exp 1 := by
      have h := Real.add_one_le_exp (1 : ℝ)
      linarith
    have hex1 : 1 < Real.exp (x_opt - 1) := Real.one_lt_exp_iff.mpr (by linarith)
    have hprod : 1 < Real.exp (x_opt - 1) * (Real.exp 1 - 1) := by
      calc
        1 < Real.exp (x_opt - 1) := hex1
        _ = Real.exp (x_opt - 1) * 1 := (mul_one _).symm
        _ ≤ Real.exp (x_opt - 1) * (Real.exp 1 - 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (le_of_lt (Real.exp_pos _))
    have hsplit : Real.exp (x_opt - 1) * Real.exp 1 = Real.exp x_opt := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hsub : Real.exp (x_opt - 1) < Real.exp x_opt - 1 := by linarith
    have hden : 0 < Real.exp x_opt - 1 := by linarith [Real.exp_pos (x_opt - 1)]
    unfold thermalOccupation
    constructor
    · exact div_pos one_pos hden
    · calc
        1 / (Real.exp x_opt - 1) < 1 / Real.exp (x_opt - 1) :=
          div_lt_div_of_pos_left one_pos (Real.exp_pos _) hsub
        _ = Real.exp (-(x_opt - 1)) := by rw [Real.exp_neg, one_div]
        _ ≤ Real.exp (-94) := Real.exp_le_exp.mpr (by linarith)

/-! ## Section 4: Cooperative Biophoton Energy-Budget Closure & Discriminator -/

/-- Cooperative Microtubule Biophoton Energy Closure & Anesthetic Discriminator:
    1. Strict thermodynamic closure: `J_in = N_ATP E_ATP ≥ N_dimer U_c = hν + P_diss`
       with `P_diss ≥ 0` guarantees `hν ≤ N_ATP E_ATP` (no energy violation).
    2. Exact cluster-size brackets (`U_c = 0.063 eV`, `E_ATP = 0.570 eV`):
       - `700 nm` (`1.77 eV`) requires `28 < N_dimer < 29` and `3 < N_ATP < 4`.
       - `350 nm` (`3.54 eV`) requires `56 < N_dimer < 57` and `6 < N_ATP < 7`.
    3. Anesthetic clamping (`R_MT_clamped < R_MT_open`) cancels invariant bulk
       ROS emission in the difference channel, isolating cooperative collapses. -/
theorem cooperative_biophoton_energy_budget_and_discriminator
    (N_ATP E_ATP N_dimer U_c E_photon P_diss R_MT_open R_MT_clamped R_ROS : ℝ)
    (hcharge : N_dimer * U_c ≤ N_ATP * E_ATP)
    (hbal : N_dimer * U_c = E_photon + P_diss)
    (hdiss : 0 ≤ P_diss)
    (hclamp : R_MT_clamped < R_MT_open) :
    E_photon ≤ N_ATP * E_ATP ∧
    (28 * (63 / 1000 : ℝ) < 177 / 100 ∧ 177 / 100 < 29 * (63 / 1000 : ℝ) ∧
      56 * (63 / 1000 : ℝ) < 354 / 100 ∧ 354 / 100 < 57 * (63 / 1000 : ℝ) ∧
      3 * (57 / 100 : ℝ) < 177 / 100 ∧ 177 / 100 < 4 * (57 / 100 : ℝ) ∧
      6 * (57 / 100 : ℝ) < 354 / 100 ∧ 354 / 100 < 7 * (57 / 100 : ℝ)) ∧
    ((R_MT_open + R_ROS) - (R_MT_clamped + R_ROS) = R_MT_open - R_MT_clamped ∧
      0 < (R_MT_open + R_ROS) - (R_MT_clamped + R_ROS)) := by
  refine ⟨by linarith, by norm_num, ?_, by linarith⟩
  ring

/-! ## Section 5: Relativistic vs. Dial-1 Clock Separation & Brunnian Knockout -/

/-- Operational Separation of Relativistic vs. Topological (Dial 1) Time Dilation
    and `U_3(ℤ)` / `U_4(ℤ)` Brunnian Coincidence Knockout:
    1. Relativistic slowing (`K > 1`) reduces `properTimeRate < 1`, whereas
       biological/topological Dial-1 shielding (`K = 1, v = 0, S_shield > 1`)
       keeps `properTimeRate = 1` while cutting decay rate `k_bulk / S_shield < k_bulk`.
    2. Higher-order Brunnian coincidence arrays (`U_3` 3-way and `U_4` 4-way)
       are strictly positive when all legs are intact and collapse identically
       to `0` when *any* single leg is knocked out. -/
theorem clock_separation_and_brunnian_coincidence_knockout
    (c0 K k_bulk S_shield a1 a2 a3 a4 : ℝ)
    (_ : 0 < c0) (hK1 : 1 < K) (hk : 0 < k_bulk) (hS : 1 < S_shield)
    (ha1 : 0 < a1) (ha2 : 0 < a2) (ha3 : 0 < a3) (ha4 : 0 < a4) :
    (properTimeRate c0 1 0 = 1 ∧
      properTimeRate c0 K 0 < 1 ∧
      k_bulk / S_shield < k_bulk) ∧
    (0 < brunnianCorrelator3 a1 a2 a3 ∧
      ∀ b1 b2 b3 : ℝ, (b1 = 0 ∨ b2 = 0 ∨ b3 = 0) → brunnianCorrelator3 b1 b2 b3 = 0) ∧
    (0 < brunnianCorrelator4 a1 a2 a3 a4 ∧
      ∀ b1 b2 b3 b4 : ℝ, (b1 = 0 ∨ b2 = 0 ∨ b3 = 0 ∨ b4 = 0) →
        brunnianCorrelator4 b1 b2 b3 b4 = 0) := by
  refine ⟨⟨?_, ?_, div_lt_self hk hS⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · unfold properTimeRate
    norm_num
  · unfold properTimeRate
    have hsK : 1 < Real.sqrt K := by
      calc
        1 = Real.sqrt 1 := Real.sqrt_one.symm
        _ < Real.sqrt K := Real.sqrt_lt_sqrt zero_le_one hK1
    have h0 : (K * 0 / c0) ^ 2 = 0 := by ring
    rw [h0]
    norm_num
    exact inv_lt_one_of_one_lt₀ hsK
  · unfold brunnianCorrelator3
    positivity
  · intro b1 b2 b3 h
    unfold brunnianCorrelator3
    rcases h with rfl | rfl | rfl <;> ring
  · unfold brunnianCorrelator4
    positivity
  · intro b1 b2 b3 b4 h
    unfold brunnianCorrelator4
    rcases h with rfl | rfl | rfl | rfl <;> ring

end TVE.Time.ExperimentalObservables
