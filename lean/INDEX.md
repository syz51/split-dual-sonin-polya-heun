# 1-to-1 Theorem Index (Printed PDF ↔ Lean 4 Declarations)

Every numbered theorem, proposition, lemma, and corollary in [`paper/split-dual-sonin-polya-heun.pdf`](../paper/split-dual-sonin-polya-heun.pdf) maps directly to one or more comparator-verified Lean 4 declarations below (`40` comparator-checked declarations across three parallel shards plus `5` raw-Mathlib flagship corollaries in [`Headline.lean`](Headline.lean)). All `45` declarations are checked in [`SplitDualSoninPolya/VerifyAxioms.lean`](SplitDualSoninPolya/VerifyAxioms.lean) to depend strictly on `[propext, Classical.choice, Quot.sound]`.

## Shard 1 — Scalar Split-DSP, Confluent & General Heun, Jacobi, Darboux (`comparator-scalar.json`, 19 theorems)

| Printed PDF Result | Lean 4 Declaration (`SplitDualSoninPolya.*`) | Spec File | Proof Module |
| :--- | :--- | :--- | :--- |
| **Theorem 1** (Scalar Split-DSP) | `sonin_polya_split_Icc_bound` | `StatementScalar.lean` | `Foundations/VolterraGronwall.lean` |
| **Theorem 2(1)** (Confluent Heun Frobenius limit) | `heun_frobenius_regularity_and_E0_limit` | `StatementScalar.lean` | `Closure/ScalarConfluentHeunClosure.lean` |
| **Theorem 2(1)** (Confluent Heun Stage-1 $E_0 \le \psi(1)^2$) | `heun_stage1_E0_le` | `StatementScalar.lean` | `Closure/ScalarConfluentHeunClosure.lean` |
| **Theorem 2(2)** (Confluent Heun global decay) | `heun_sdsp_exterior_decay_c2` | `StatementScalar.lean` | `Closure/ScalarConfluentHeunClosure.lean` |
| **Theorem 2(3)** (Simple & double TP ceilings) | `heun_tp_ceilings_c2` | `StatementScalar.lean` | `Closure/ScalarConfluentHeunClosure.lean` |
| **Theorem 2(4)** ($\Delta < 0$ strict-increase obstruction) | `heun_gamow_strict_increase_near_one` | `StatementScalar.lean` | `Closure/ScalarConfluentHeunClosure.lean` |
| **Corollary 3(1)** (1D PSWF $C_{\mathrm{DSP}}$ & $2.116/t$) | `dual_sonin_polya_exterior_decay_c2` | `StatementScalar.lean` | `Closure/ScalarConfluentHeunClosure.lean` |
| **Corollary 3(2)** (Ball Slepian GPSWF, dimension $d$) | `slepian_ball_gpswf_exterior_decay_c2` | `StatementScalar.lean` | `Closure/ScalarConfluentHeunClosure.lean` |
| **Corollary 3(3)** (Clifford PSWF) | `clifford_pswf_exterior_decay_c2` | `StatementScalar.lean` | `Closure/ScalarConfluentHeunClosure.lean` |
| **Corollary 3(4)** (Two-Center Coulomb $H_2^+$) | `two_center_coulomb_h2plus_exterior_decay_c2` | `StatementScalar.lean` | `Closure/ScalarConfluentHeunClosure.lean` |
| **Theorem 4** (Elementary Liouville–Green 1D PSWF) | `lg_exterior_decay_c2` | `StatementScalar.lean` | `Closure/LiouvilleGreenClosure.lean` |
| **Theorem 5(1)** (Asymmetric Jacobi Stage-1 $E_0$) | `jacobi_stage1_E0_le` | `StatementScalar.lean` | `Closure/AsymJacobiClosure.lean` |
| **Theorem 5(2)** (Sharp $\alpha < -1/2$ obstruction) | `jacobi_stage1_alpha_obstruction` | `StatementScalar.lean` | `Core/GeneralHeunAndGamow.lean` |
| **Theorem 5(3)** (Asymmetric Jacobi global decay) | `jacobi_sdsp_exterior_decay_c2` | `StatementScalar.lean` | `Closure/AsymJacobiClosure.lean` |
| **Theorem 6(1)** (General Heun $s = \log x$ decay) | `general_heun_exterior_decay_c2` | `StatementScalar.lean` | `Closure/GeneralHeunDarbouxClosure.lean` |
| **Theorem 6(2)** (Inter-singularity obstruction) | `general_heun_inter_singularity_obstruction` | `StatementScalar.lean` | `Core/GeneralHeunAndGamow.lean` |
| **Proposition 7(1)** (Whittaker–Hill envelope) | `whittaker_hill_sdsp_bound_c2` | `StatementScalar.lean` | `Closure/GeneralHeunDarbouxClosure.lean` |
| **Proposition 7(2)** (Darboux–Heun $\operatorname{sn}^2$ pullback) | `darboux_heun_sn2_ode_pullback` | `StatementScalar.lean` | `Closure/GeneralHeunDarbouxClosure.lean` |
| **Proposition 7(2)** (Exact Lamé specialization) | `darboux_lame_ode_pullback` | `StatementScalar.lean` | `Closure/GeneralHeunDarbouxClosure.lean` |

## Shard 2 — Hyperbolic Split-DSP & Shifted Langer–$I_0$ Gamow (`comparator-gamow.json`, 6 theorems)

| Printed PDF Result | Lean 4 Declaration (`SplitDualSoninPolya.*`) | Spec File | Proof Module |
| :--- | :--- | :--- | :--- |
| **Theorem 8** (Two-Sided Hyperbolic Split-DSP) | `hyperbolic_sdsp_two_sided_bounds` | `StatementGamow.lean` | `Closure/HyperbolicAndGamowClosure.lean` |
| **Proposition 9** (Constant-Cap linear $M = 0$ bridge) | `constant_cap_linear_bridge` | `StatementGamow.lean` | `Closure/HyperbolicAndGamowClosure.lean` |
| **Proposition 9** (Constant-Cap Airy/linear bridge) | `constant_cap_airy_bridge` | `StatementGamow.lean` | `Closure/HyperbolicAndGamowClosure.lean` |
| **Theorem 10(1)** (Two-Sided Shifted Langer–$I_0$) | `gamow_langer_two_sided_c2` | `StatementGamow.lean` | `Closure/HyperbolicAndGamowClosure.lean` |
| **Theorem 10(2)** (Sharp unweighted $I_0(\Phi)$ bound) | `gamow_langer_sharp_I0_c2` | `StatementGamow.lean` | `Closure/GamowSharpAndSlepianPhaseClosure.lean` |
| **Theorem 11** (Closed-Form Slepian Gamow phase) | `slepian_phase_closed_form_bounds` | `StatementGamow.lean` | `Closure/GamowSharpAndSlepianPhaseClosure.lean` |

## Shard 3 — Matrix Canonical Systems, Matrix Heun & Matrix Schrödinger (`comparator-matrix.json`, 15 theorems)

| Printed PDF Result | Lean 4 Declaration (`SplitDualSoninPolya.*`) | Spec File | Proof Module |
| :--- | :--- | :--- | :--- |
| **Proposition 12(1)** (Local Lyapunov commutator iff) | `local_lyapunov_commutator_obstruction` | `StatementMatrix.lean` | `Core/MatrixSplitDualSoninPolya.lean` |
| **Proposition 12(2)** (Naive symmetrization failure) | `naive_symmetrized_offdiag_obstruction` | `StatementMatrix.lean` | `Core/MatrixSplitDualSoninPolya.lean` |
| **Proposition 12(3)** (PSD congruence trace dominance) | `posSemidef_congruence_trace_bound` | `StatementMatrix.lean` | `Core/MatrixSplitDualSoninPolya.lean` |
| **Lemma 13** (Matrix-inverse derivative on positive-definite matrices) | `hasDerivAt_matrix_inv_of_posDef` | `StatementMatrix.lean` | `Closure/MatrixCanonicalClosure.lean` |
| **Theorem 14(1)** (Primal canonical det Split-DSP) | `matrix_sdsp_determinant_monotonicity_unconditional` | `StatementMatrix.lean` | `Closure/MatrixCanonicalClosure.lean` |
| **Theorem 14(2)** (Dual canonical det Split-DSP) | `matrix_sdsp_dual_det_monotonicity_unconditional` | `StatementMatrix.lean` | `Closure/MatrixCanonicalClosure.lean` |
| **Theorem 14(3)** (Primal eigenvalue-product bound) | `matrix_sdsp_primal_det_eigenvalue_bound` | `StatementMatrix.lean` | `Closure/MatrixCanonicalClosure.lean` |
| **Corollary 15(1)** (Weighted matrix SL, $A' \succeq 0$) | `weighted_sl_primal_monotonicity_A_nondecreasing` | `StatementMatrix.lean` | `Closure/MatrixCanonicalClosure.lean` |
| **Corollary 15(2)** (Weighted matrix SL, $A' \preceq 0$) | `weighted_sl_primal_monotonicity_A_nonincreasing` | `StatementMatrix.lean` | `Closure/MatrixCanonicalClosure.lean` |
| **Theorem 16(1)** (Schur-complement dominance) | `psd_mul_inv_mul_le_self` | `StatementMatrix.lean` | `Closure/MatrixHeunStage1Closure.lean` |
| **Theorem 16(2)** (Matrix Heun Frobenius $E_0$ limit) | `matrix_heun_frobenius_E0_limit` | `StatementMatrix.lean` | `Closure/MatrixHeunStage1Closure.lean` |
| **Theorem 16(2)** (Matrix Heun Stage-1 $E_0 \le \lVert \Psi(1) \rVert^2$) | `matrix_heun_stage1_E0_le` | `StatementMatrix.lean` | `Closure/MatrixHeunStage1Closure.lean` |
| **Theorem 16(3)** (Dimension-free Matrix Heun decay) | `matrix_heun_sdsp_exterior_decay_c2` | `StatementMatrix.lean` | `Closure/MatrixHeunDecayClosure.lean` |
| **Theorem 17(1)** (Matrix Schrödinger envelope Jost) | `matrix_schrodinger_jost_envelope_bound_c2` | `StatementMatrix.lean` | `Closure/MatrixSchrodingerClosure.lean` |
| **Theorem 17(2)** (Matrix Schrödinger det Jost) | `matrix_schrodinger_jost_det_bound_c2` | `StatementMatrix.lean` | `Closure/MatrixSchrodingerClosure.lean` |

## Five-Minute Raw-Mathlib Showcase (`Headline.lean`, 5 theorems)

| Printed PDF Result | Raw-Mathlib Declaration (`SplitDualSoninPolya.Headline.*`) | Zero Custom Defs? |
| :--- | :--- | :---: |
| **Corollary 3(1) + Theorem 4** (1D PSWF $2.116/t$ & LG) | `elementary_pswf_exterior_decay` | Yes |
| **Theorem 2(3)** (Confluent Heun simple & double TP ceilings) | `elementary_confluent_heun_tp_ceilings` | Yes |
| **Theorem 11** (Closed-Form Slepian Gamow phase) | `elementary_slepian_gamow_phase_bounds` | Yes |
| **Theorem 14(1)** (Matrix Canonical Determinant Split-DSP) | `elementary_matrix_canonical_det_sdsp` | Yes |
| **Theorem 17(2)** (Matrix Schrödinger Determinant Jost) | `elementary_matrix_schrodinger_jost_det_bound` | Yes |
