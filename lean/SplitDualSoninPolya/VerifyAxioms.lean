/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Solution
import Headline

/-!
# Axiom Closure Audit (`VerifyAxioms.lean`)

Prints the exact kernel axiom dependencies of all 40 comparator-verified theorems across all
three shards (`scalar`, `gamow`, `matrix`) plus all 5 raw-Mathlib headline theorems in `Headline.lean`.
Every declaration must depend ONLY on standard Lean axioms `{propext, Classical.choice, Quot.sound}`.
-/

-- Shard 1: Scalar Split-DSP, Confluent & General Heun, Jacobi, Darboux (19)
#print axioms SplitDualSoninPolya.sonin_polya_split_Icc_bound
#print axioms SplitDualSoninPolya.heun_frobenius_regularity_and_E0_limit
#print axioms SplitDualSoninPolya.heun_stage1_E0_le
#print axioms SplitDualSoninPolya.heun_sdsp_exterior_decay_c2
#print axioms SplitDualSoninPolya.heun_tp_ceilings_c2
#print axioms SplitDualSoninPolya.dual_sonin_polya_exterior_decay_c2
#print axioms SplitDualSoninPolya.heun_gamow_strict_increase_near_one
#print axioms SplitDualSoninPolya.slepian_ball_gpswf_exterior_decay_c2
#print axioms SplitDualSoninPolya.clifford_pswf_exterior_decay_c2
#print axioms SplitDualSoninPolya.two_center_coulomb_h2plus_exterior_decay_c2
#print axioms SplitDualSoninPolya.lg_exterior_decay_c2
#print axioms SplitDualSoninPolya.jacobi_stage1_E0_le
#print axioms SplitDualSoninPolya.jacobi_stage1_alpha_obstruction
#print axioms SplitDualSoninPolya.jacobi_sdsp_exterior_decay_c2
#print axioms SplitDualSoninPolya.general_heun_exterior_decay_c2
#print axioms SplitDualSoninPolya.general_heun_inter_singularity_obstruction
#print axioms SplitDualSoninPolya.whittaker_hill_sdsp_bound_c2
#print axioms SplitDualSoninPolya.darboux_heun_sn2_ode_pullback
#print axioms SplitDualSoninPolya.darboux_lame_ode_pullback

-- Shard 2: Hyperbolic Split-DSP & Shifted Langer–I₀ Gamow (6)
#print axioms SplitDualSoninPolya.hyperbolic_sdsp_two_sided_bounds
#print axioms SplitDualSoninPolya.constant_cap_linear_bridge
#print axioms SplitDualSoninPolya.constant_cap_airy_bridge
#print axioms SplitDualSoninPolya.gamow_langer_two_sided_c2
#print axioms SplitDualSoninPolya.gamow_langer_sharp_I0_c2
#print axioms SplitDualSoninPolya.slepian_phase_closed_form_bounds

-- Shard 3: Matrix Canonical Systems, Matrix Heun & Matrix Schrödinger (15)
#print axioms SplitDualSoninPolya.local_lyapunov_commutator_obstruction
#print axioms SplitDualSoninPolya.naive_symmetrized_offdiag_obstruction
#print axioms SplitDualSoninPolya.posSemidef_congruence_trace_bound
#print axioms SplitDualSoninPolya.hasDerivAt_matrix_inv_of_posDef
#print axioms SplitDualSoninPolya.matrix_sdsp_determinant_monotonicity_unconditional
#print axioms SplitDualSoninPolya.matrix_sdsp_dual_det_monotonicity_unconditional
#print axioms SplitDualSoninPolya.matrix_sdsp_primal_det_eigenvalue_bound
#print axioms SplitDualSoninPolya.weighted_sl_primal_monotonicity_A_nondecreasing
#print axioms SplitDualSoninPolya.weighted_sl_primal_monotonicity_A_nonincreasing
#print axioms SplitDualSoninPolya.psd_mul_inv_mul_le_self
#print axioms SplitDualSoninPolya.matrix_heun_frobenius_E0_limit
#print axioms SplitDualSoninPolya.matrix_heun_stage1_E0_le
#print axioms SplitDualSoninPolya.matrix_heun_sdsp_exterior_decay_c2
#print axioms SplitDualSoninPolya.matrix_schrodinger_jost_envelope_bound_c2
#print axioms SplitDualSoninPolya.matrix_schrodinger_jost_det_bound_c2

-- Headline 5-Minute Referee Showcase (5)
#print axioms SplitDualSoninPolya.Headline.elementary_pswf_exterior_decay
#print axioms SplitDualSoninPolya.Headline.elementary_confluent_heun_tp_ceilings
#print axioms SplitDualSoninPolya.Headline.elementary_slepian_gamow_phase_bounds
#print axioms SplitDualSoninPolya.Headline.elementary_matrix_canonical_det_sdsp
#print axioms SplitDualSoninPolya.Headline.elementary_matrix_schrodinger_jost_det_bound
