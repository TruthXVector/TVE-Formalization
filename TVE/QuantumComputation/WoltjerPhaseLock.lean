/-
Copyright (c) 2026 Truth Vector. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Truth Vector
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import TVE.Vacuum
public import TVE.CircularKernel
public import TVE.VacuumPolarization
public import TVE.FractalOperator

/-!
# TVE Quantum Computation — Woltjer Feed-Forward & Shor Diophantine Phase-Lock

First module of `TVE/QuantumComputation/`, directly composing `CircularKernel.lean`'s
Diophantine uniqueness repulsion (`diophantine_dyadic_repulsion`) with
`FractalOperator.lean`'s proactive Woltjer feed-forward residual cancellation
(`continuum_qc_woltjer_feedforward_cancellation`):

1. **Coherent Quadratic vs. Incoherent Linear Accumulation (`[]` & `ℝ`):**
   Proves that unmitigated coherent global phase drift accumulates quadratically
   `(N · ε_c)²` vs. linear stochastic Pauli variance `N · ε_s²`, derives the exact
   crossover depth `N_crit = ε_s² / ε_c²`, and proves that Woltjer feed-forward
   extends the coherent depth budget quadratically by `(ε_c / ε_ff)² > 1`.
2. **Shor Continued-Fraction Phase-Lock & Unmitigated Failure (`[]` & `ℝ`):**
   Certifies in constructive `PosRat` (`[]`) and over `ℝ` that on a standard Shor
   register (`2 Q_blk² ≤ 2^m`), keeping post-feed-forward drift plus basin thermal
   floor strictly below `1 / (4 Q_blk²)` locks the measured QFT phase `φ_obs` inside
   the unique Diophantine continued-fraction ball `((s/r - φ_obs)²) Q_blk⁴ < 1/4`,
   excluding every distinct fraction `p₂/q₂`. Conversely, unmitigated Woltjer drift
   `|Γ_W ΔE| ≥ 1 / (2 Q_blk²)` breaks period recovery even at zero thermal noise.
-/

set_option linter.style.whitespace false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.docString false
set_option linter.style.emptyLine false
set_option linter.unusedVariables false

public section

namespace TVE

/-! ## Part 1: Zero-Axiom Constructive Coherent-Drift & Phase-Lock Kernel (`[]`) -/

/-- Squared phase-lock metric `(err)² · Q_blk⁴` in GMP-reduced `PosRat` (lock iff `< 1/4`). -/
@[expose]
def wplDiophantineMetricPosRat (err Q_blk : PosRat) : PosRat :=
  let err2 := posRatMulRed err err
  let q2 := posRatMulRed Q_blk Q_blk
  let q4 := posRatMulRed q2 q2
  posRatMulRed err2 q4

/-- Shor phase-lock coherence budget `1 / (4 Q_blk²)` in GMP-reduced `PosRat`. -/
@[expose]
def wplCoherenceBudgetPosRat (Q_blk : PosRat) : PosRat :=
  let fourQ2 := posRatMulRed (posRatOfInt 4) (posRatMulRed Q_blk Q_blk)
  posRatDivRed (posRatOfInt 1) (vpPosRatToNzOrOne fourQ2)

/-- Dyadic ECC order scale `Q_blk = 2^n` in GMP-reduced `PosRat`. -/
@[expose]
def wplDyadicOrderPosRat (nBits : ℕ) : PosRat :=
  vpPowPosRat (posRatOfInt 2) nBits

/--
Theorem (Zero Axioms): Universal Coherent Quadratic vs. Incoherent Linear Accumulation (`ℕ`).
Proves for EVERY gate depth `N = n + 2 ≥ 2` and EVERY positive per-gate phase error
`E = e + 1 ≥ 1` that coherent squared error `(N · E)²` decomposes as linear variance
`N · E²` plus a strictly positive quadratic excess `((n + 1) · N) · E² > 0`.
-/
theorem wpl_coherent_quadratic_vs_incoherent_linear_nat (n e : ℕ) :
    let N := n + 2
    let E := e + 1
    (N * E) * (N * E) = N * (E * E) + ((n + 1) * N) * (E * E) ∧
    vacIsPosNat (((n + 1) * N) * (E * E)) = true :=
  let N := n + 2
  let E := e + 1
  have h_swap : (N * E) * (N * E) = (N * N) * (E * E) :=
    vac_mul_four_swap N E N E
  have h_N2 : N * N = N + (n + 1) * N :=
    Eq.trans (vac_succ_mul (n + 1) N) (vac_add_comm ((n + 1) * N) N)
  have h_split : (N * N) * (E * E) = N * (E * E) + ((n + 1) * N) * (E * E) :=
    Eq.trans (congrArg (fun t => t * (E * E)) h_N2) (vac_add_mul N ((n + 1) * N) (E * E))
  ⟨Eq.trans h_swap h_split, rfl⟩

/--
Theorem (Zero Axioms): Constructive `PosRat` Shor Continued-Fraction Phase-Lock & Dyadic Budgets.
Certifies via `rfl` that:
1. On a `Q_blk = 16` Shor register (`1 / (4 Q_blk²) = 1 / 1024`) with quantization `1 / 1024`
   and basin floor `1 / 8192`:
   - Unmitigated Woltjer drift (`1 / 256`) yields `err_raw = 41 / 8192` and
     `(err_raw)² · 16⁴ = 1681 / 1024 > 1 / 4` (breaks continued-fraction uniqueness).
   - Feed-forward canceled drift (`1 / 16384`, 64× suppression) satisfies
     `drift_clean + eta_floor = 3 / 16384 < 1 / 1024` and yields
     `err_clean = 19 / 16384` with `(err_clean)² · 16⁴ = 361 / 4096 < 1 / 4` (locked!).
2. For `n ∈ {8, 16, 32}`-bit dyadic orders `Q_blk = 2^n`, the exact phase-lock tolerance
   equals `1 / 2^(2n + 2)`.
-/
theorem wpl_shor_diophantine_lock_posRat :
    let Q16 : PosRat := posRatOfInt 16
    let epsQuant : PosRat := { num := 1, denPred := 1023 }
    let driftRaw : PosRat := { num := 1, denPred := 255 }
    let driftClean : PosRat := { num := 1, denPred := 16383 }
    let etaFloor : PosRat := { num := 1, denPred := 8191 }
    let errRaw := posRatAddRed epsQuant (posRatAddRed driftRaw etaFloor)
    let errClean := posRatAddRed epsQuant (posRatAddRed driftClean etaFloor)
    let budget16 := wplCoherenceBudgetPosRat Q16
    let inv4 : PosRat := { num := 1, denPred := 3 }
    budget16 = { num := 1, denPred := 1023 } ∧
    errRaw = { num := 41, denPred := 8191 } ∧
    wplDiophantineMetricPosRat errRaw Q16 = { num := 1681, denPred := 1023 } ∧
    posRatLt inv4 (wplDiophantineMetricPosRat errRaw Q16) = true ∧
    posRatLt (posRatAddRed driftClean etaFloor) budget16 = true ∧
    errClean = { num := 19, denPred := 16383 } ∧
    wplDiophantineMetricPosRat errClean Q16 = { num := 361, denPred := 4095 } ∧
    posRatLt (wplDiophantineMetricPosRat errClean Q16) inv4 = true ∧
    wplCoherenceBudgetPosRat (wplDyadicOrderPosRat 8) =
      posRatDivRed (posRatOfInt 1) (vpPosRatToNzOrOne (wplDyadicOrderPosRat 18)) ∧
    wplCoherenceBudgetPosRat (wplDyadicOrderPosRat 16) =
      posRatDivRed (posRatOfInt 1) (vpPosRatToNzOrOne (wplDyadicOrderPosRat 34)) ∧
    wplCoherenceBudgetPosRat (wplDyadicOrderPosRat 32) =
      posRatDivRed (posRatOfInt 1) (vpPosRatToNzOrOne (wplDyadicOrderPosRat 66)) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Part 2: Continuum `ℝ` Coherent Crossover & Shor Diophantine Phase-Lock -/

/--
Theorem (Continuum `ℝ`): Coherent-vs-Incoherent Gate-Depth Crossover & Quadratic Feed-Forward Gain.
For any gate depth `N > 1`, per-gate coherent drift `ε_c > 0`, feed-forward residual `ε_ff ∈ (0, ε_c)`,
and per-gate stochastic Pauli variance `ε_s² > 0`:
1. Coherent infidelity `(N · ε_c)²` strictly exceeds linear scaling `N · ε_c²`.
2. Beyond the crossover depth `N_crit = ε_s² / ε_c²`, coherent drift strictly dominates
   stochastic noise: `N > N_crit → N · ε_s² < (N · ε_c)²`.
3. Suppressing coherent drift from `ε_c` to `ε_ff` multiplies the coherent crossover depth
   quadratically: `N_crit_ff / N_crit = (ε_c / ε_ff)² > 1`.
-/
theorem continuum_coherent_vs_incoherent_depth_crossover
    (N eps_c eps_ff eps_s : ℝ)
    (hN : 1 < N) (hc : 0 < eps_c) (hff_pos : 0 < eps_ff) (hff_lt : eps_ff < eps_c)
    (hs : 0 < eps_s) :
    let N_crit := eps_s ^ 2 / eps_c ^ 2
    let N_crit_ff := eps_s ^ 2 / eps_ff ^ 2
    (N * eps_c ^ 2 < (N * eps_c) ^ 2) ∧
    (N_crit < N → N * eps_s ^ 2 < (N * eps_c) ^ 2) ∧
    (N_crit_ff / N_crit = (eps_c / eps_ff) ^ 2) ∧
    (1 < (eps_c / eps_ff) ^ 2) ∧
    (N_crit < N_crit_ff) := by
  have hN_pos : 0 < N := by linarith
  have hc2_pos : 0 < eps_c ^ 2 := pow_pos hc 2
  have hff2_pos : 0 < eps_ff ^ 2 := pow_pos hff_pos 2
  have hs2_pos : 0 < eps_s ^ 2 := pow_pos hs 2
  have h_quad : N * eps_c ^ 2 < (N * eps_c) ^ 2 := by
    have h_diff : 0 < N * (N - 1) * eps_c ^ 2 := by
      have hNm1 : 0 < N - 1 := by linarith
      positivity
    linarith [show (N * eps_c) ^ 2 - N * eps_c ^ 2 = N * (N - 1) * eps_c ^ 2 by ring]
  have h_cross : eps_s ^ 2 / eps_c ^ 2 < N → N * eps_s ^ 2 < (N * eps_c) ^ 2 := by
    intro h_gt
    have h_mul := mul_lt_mul_of_pos_right h_gt hc2_pos
    rw [div_mul_cancel₀ (eps_s ^ 2) (ne_of_gt hc2_pos)] at h_mul
    have h_mulN := mul_lt_mul_of_pos_left h_mul hN_pos
    linarith [show N * (N * eps_c ^ 2) = (N * eps_c) ^ 2 by ring]
  have h_ratio : (eps_s ^ 2 / eps_ff ^ 2) / (eps_s ^ 2 / eps_c ^ 2) = (eps_c / eps_ff) ^ 2 := by
    have hc_ne : eps_c ≠ 0 := ne_of_gt hc
    have hff_ne : eps_ff ≠ 0 := ne_of_gt hff_pos
    have hs_ne : eps_s ≠ 0 := ne_of_gt hs
    field_simp [hc_ne, hff_ne, hs_ne]
  have h_gt1 : 1 < (eps_c / eps_ff) ^ 2 := by
    have h_num : 0 < (eps_c - eps_ff) * (eps_c + eps_ff) :=
      mul_pos (by linarith) (by linarith)
    have h_sq_lt : eps_ff ^ 2 < eps_c ^ 2 := by
      linarith [show (eps_c - eps_ff) * (eps_c + eps_ff) = eps_c ^ 2 - eps_ff ^ 2 by ring]
    have h_div := div_lt_div_of_pos_right h_sq_lt hff2_pos
    rw [div_self (ne_of_gt hff2_pos)] at h_div
    linarith [show eps_c ^ 2 / eps_ff ^ 2 = (eps_c / eps_ff) ^ 2 by ring]
  have h_N_lt : eps_s ^ 2 / eps_c ^ 2 < eps_s ^ 2 / eps_ff ^ 2 := by
    have h_Ncrit_pos : 0 < eps_s ^ 2 / eps_c ^ 2 := div_pos hs2_pos hc2_pos
    have h_mul := mul_lt_mul_of_pos_right h_gt1 h_Ncrit_pos
    rw [one_mul, ← h_ratio, div_mul_cancel₀ _ (ne_of_gt h_Ncrit_pos)] at h_mul
    exact h_mul
  exact ⟨h_quad, h_cross, h_ratio, h_gt1, h_N_lt⟩

/--
Theorem (Continuum `ℝ`): Woltjer-to-Shor Diophantine Phase-Lock & Unmitigated Drift Failure.
Directly composes `continuum_qc_woltjer_feedforward_cancellation` (`FractalOperator.lean`)
with `diophantine_dyadic_repulsion` (`CircularKernel.lean`):
1. **Strict Drift Suppression:** `(err_G * dE)² < (Gamma_W * dE)²`.
2. **Continued-Fraction Lock:** With standard Shor register size `2 Q_blk² ≤ twoPowM` and
   post-feed-forward residual budget `drift_bound + eta_floor < 1 / (4 Q_blk²)`, the measured
   phase `phi_obs = s / r + eps_quant + (-(Gamma_W - Gamma_hat) * dE + eta_basin)` lies
   strictly inside Legendre's uniqueness ball `((s / r - phi_obs)²) Q_blk⁴ < 1 / 4`.
3. **Uniqueness of Period Recovery:** Every distinct fraction `p2 / q2` (`0 < q2 ≤ Q_blk`,
   `s * q2 - p2 * r ≠ 0`) is strictly excluded from the ball (`¬ (((p2/q2 - phi_obs)²) Q_blk⁴ < 1/4)`).
4. **Unmitigated Drift Failure:** Without feed-forward (`Gamma_hat = 0`), any coherent global
   drift `|Gamma_W * dE| ≥ 1 / (2 Q_blk²)` pushes `phi_unmit = s / r - Gamma_W * dE` strictly
   outside the uniqueness ball (`1 / 4 ≤ ((s / r - phi_unmit)²) Q_blk⁴`), even at zero
   quantization error and zero thermal noise.
-/
theorem continuum_woltjer_shor_diophantine_phase_lock
    (s r Q_blk twoPowM eps_quant Gamma_W Gamma_hat dE eta_basin err_G drift_bound eta_floor : ℝ)
    (hr : 0 < r) (hr_le : r ≤ Q_blk)
    (h_reg : 2 * Q_blk ^ 2 ≤ twoPowM)
    (h_qlo : -(1 / (2 * twoPowM)) ≤ eps_quant)
    (h_qhi : eps_quant ≤ 1 / (2 * twoPowM))
    (hGW_pos : 0 < Gamma_W) (herr_nn : 0 ≤ err_G) (herr_lt : err_G < Gamma_W)
    (hdE_ne : dE ≠ 0)
    (h_drift_lo : -drift_bound ≤ -((Gamma_W - Gamma_hat) * dE))
    (h_drift_hi : -((Gamma_W - Gamma_hat) * dE) ≤ drift_bound)
    (h_eta_lo : -eta_floor ≤ eta_basin) (h_eta_hi : eta_basin ≤ eta_floor)
    (h_budget : drift_bound + eta_floor < 1 / (4 * Q_blk ^ 2)) :
    let R_phase := -((Gamma_W - Gamma_hat) * dE) + eta_basin
    let phi_obs := s / r + eps_quant + R_phase
    let phi_unmit := s / r - Gamma_W * dE
    ((err_G * dE) ^ 2 < (Gamma_W * dE) ^ 2) ∧
    (((s / r - phi_obs) ^ 2) * (Q_blk ^ 4) < 1 / 4) ∧
    (∀ (p2 q2 : ℝ) (cross_int : ℤ),
      0 < q2 → q2 ≤ Q_blk → cross_int ≠ 0 →
      (cross_int : ℝ) = s * q2 - p2 * r →
      ¬ (((p2 / q2 - phi_obs) ^ 2) * (Q_blk ^ 4) < 1 / 4)) ∧
    ((1 / (2 * Q_blk ^ 2) ≤ Gamma_W * dE ∨ Gamma_W * dE ≤ -(1 / (2 * Q_blk ^ 2))) →
      1 / 4 ≤ ((s / r - phi_unmit) ^ 2) * (Q_blk ^ 4)) := by
  have hQ_pos : 0 < Q_blk := lt_of_lt_of_le hr hr_le
  have hQ2_pos : 0 < Q_blk ^ 2 := pow_pos hQ_pos 2
  have hQ4_pos : 0 < Q_blk ^ 4 := pow_pos hQ_pos 4
  have h4Q2_pos : 0 < 4 * Q_blk ^ 2 := by positivity
  have h4Q4_ne : 4 * Q_blk ^ 4 ≠ 0 := ne_of_gt (by positivity)
  -- 1. Pull strict squared drift suppression directly from FractalOperator.lean
  have h_ff := continuum_qc_woltjer_feedforward_cancellation
    Gamma_W Gamma_hat dE (1 / (4 * Q_blk ^ 2)) eta_basin err_G drift_bound eta_floor
    hGW_pos herr_nn herr_lt hdE_ne h_drift_lo h_drift_hi h_eta_lo h_eta_hi h_budget
  have h_drift_sq : (err_G * dE) ^ 2 < (Gamma_W * dE) ^ 2 := h_ff.2.1
  -- 2. Bound quantization error by 1 / (4 Q_blk²) and total phase error by 1 / (2 Q_blk²)
  have h_qbound : 1 / (2 * twoPowM) ≤ 1 / (4 * Q_blk ^ 2) :=
    one_div_le_one_div_of_le h4Q2_pos (by linarith)
  let delta : ℝ := s / r - (s / r + eps_quant + (-((Gamma_W - Gamma_hat) * dE) + eta_basin))
  let B : ℝ := 1 / (2 * Q_blk ^ 2)
  have h_half_sum : 1 / (4 * Q_blk ^ 2) + 1 / (4 * Q_blk ^ 2) = B := by
    dsimp [B]
    field_simp [ne_of_gt hQ2_pos]
    ring
  have h_delta_lo : -B < delta := by
    dsimp [delta]
    linarith
  have h_delta_hi : delta < B := by
    dsimp [delta]
    linarith
  have h_sq_lt : delta ^ 2 < B ^ 2 := by
    have h_prod : 0 < (B - delta) * (B + delta) :=
      mul_pos (by linarith) (by linarith)
    linarith [show (B - delta) * (B + delta) = B ^ 2 - delta ^ 2 by ring]
  have h_B2_mul : B ^ 2 * Q_blk ^ 4 = 1 / 4 := by
    dsimp [B]
    field_simp [ne_of_gt hQ_pos]
    ring
  have h_ball : delta ^ 2 * Q_blk ^ 4 < 1 / 4 := by
    have h_mul := mul_lt_mul_of_pos_right h_sq_lt hQ4_pos
    linarith
  -- 3. Uniqueness of period recovery directly via CircularKernel.lean
  have h_unique :
      ∀ (p2 q2 : ℝ) (cross_int : ℤ),
        0 < q2 → q2 ≤ Q_blk → cross_int ≠ 0 →
        (cross_int : ℝ) = s * q2 - p2 * r →
        ¬ (((p2 / q2 - (s / r + eps_quant + (-((Gamma_W - Gamma_hat) * dE) + eta_basin))) ^ 2) *
            (Q_blk ^ 4) < 1 / 4) := by
    intro p2 q2 cross_int hq2 hq2_le h_cne h_ceq h_in2
    have h_rep := (diophantine_dyadic_repulsion s r p2 q2 Q_blk
      (s / r + eps_quant + (-((Gamma_W - Gamma_hat) * dE) + eta_basin))
      cross_int hr hq2 hr_le hq2_le h_cne h_ceq).2
    exact h_rep ⟨h_ball, h_in2⟩
  -- 4. Unmitigated drift failure criterion (even at zero thermal noise)
  have h_fail :
      (1 / (2 * Q_blk ^ 2) ≤ Gamma_W * dE ∨ Gamma_W * dE ≤ -(1 / (2 * Q_blk ^ 2))) →
      1 / 4 ≤ ((s / r - (s / r - Gamma_W * dE)) ^ 2) * (Q_blk ^ 4) := by
    intro h_big
    have h_diff : s / r - (s / r - Gamma_W * dE) = Gamma_W * dE := by ring
    rw [h_diff]
    have hB_pos : 0 < B := by dsimp [B]; positivity
    have h_sq_ge : B ^ 2 ≤ (Gamma_W * dE) ^ 2 := by
      rcases h_big with h_ge | h_le
      · have h_prod : 0 ≤ (Gamma_W * dE - B) * (Gamma_W * dE + B) :=
          mul_nonneg (by dsimp [B]; linarith) (by dsimp [B]; linarith)
        linarith [show (Gamma_W * dE - B) * (Gamma_W * dE + B) = (Gamma_W * dE) ^ 2 - B ^ 2 by ring]
      · have h_prod : 0 ≤ (-(Gamma_W * dE) - B) * (-(Gamma_W * dE) + B) :=
          mul_nonneg (by dsimp [B]; linarith) (by dsimp [B]; linarith)
        linarith [show (-(Gamma_W * dE) - B) * (-(Gamma_W * dE) + B) = (Gamma_W * dE) ^ 2 - B ^ 2 by ring]
    have h_mul := mul_le_mul_of_nonneg_right h_sq_ge (le_of_lt hQ4_pos)
    linarith
  exact ⟨h_drift_sq, h_ball, h_unique, h_fail⟩

#print axioms wpl_coherent_quadratic_vs_incoherent_linear_nat
#print axioms wpl_shor_diophantine_lock_posRat

end TVE
