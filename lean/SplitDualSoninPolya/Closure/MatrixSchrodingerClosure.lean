/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic
import SplitDualSoninPolya.Core.MatrixSplitDualSoninPolya
import SplitDualSoninPolya.Foundations.JacobiDetDeriv
import SplitDualSoninPolya.Closure.MatrixCanonicalClosure

import SplitDualSoninPolya.Defs
/-!
# End-to-End C² Closure for Matrix Schrödinger Jost Scattering (Theorem 17)

Complete pure-Mathlib proof: directly from a `C²([x₀, ∞))` solution `w` of the Matrix Schrödinger equation
`-w''(x) + (V_att(x) + V_rep(x)) w(x) = k² w(x)` (`k > 0`) with `Filter.atTop` Jost asymptotics
`E_dual(s) = ‖w(s)‖² + Re(w'(s)ᴴ P(s)⁻¹ w'(s)) → 2 ‖v‖²` (NO commutativity between `V_att` and
`V_rep`!):

1. **Dimension-Free Repulsive-Barrier Bound (`matrix_schrodinger_jost_envelope_bound_c2`):**
   With `V_rep(x) = φ(x) B` (`0 ⪯ B ⪯ I`, `φ(x) < k²`, `φ'(x) ≤ 0`, `φ(s) → 0` as `s → +∞`),
   proves `‖w(x)‖² ≤ 2 / (1 - φ(x) / k²) * ‖v‖²` for every `x ≥ x₀`.
2. **Determinant Repulsive-Barrier Bound (`matrix_schrodinger_jost_det_bound_c2`):**
   For general non-commuting `V_rep'(x) ⪯ 0` with `G_rep(x) = k² I - V_rep(x) ≻ 0` and
   `(det G_rep(s)).re → k^{2n}` as `s → +∞`, proves
   `‖w(x)‖² ≤ 2 * k ^ (2 * Fintype.card n) / (det (k² I - V_rep(x))).re * ‖v‖²`.
-/

set_option autoImplicit false

open scoped Matrix BigOperators ComplexOrder
open Set Filter Topology Matrix

namespace SplitDualSoninPolya

section MatrixSchrodingerJost

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Helper: exact derivative of the dual Schrödinger energy
`K(s) = ‖w(s)‖² + Re(w'(s)ᴴ P(s)⁻¹ w'(s))` for `w''(s) = -P(s) w(s)` (`P(s) ≻ 0`):
`K'(s) = -Re((P(s)⁻¹ w'(s))ᴴ P'(s) (P(s)⁻¹ w'(s)))`. -/
lemma schrodinger_dual_energy_deriv
    {P P' : ℝ → Matrix n n ℂ} {w w' : ℝ → n → ℂ} {s : ℝ}
    (hP_pd : (P s).PosDef)
    (hP_d : ∀ i j, HasDerivAt (fun u => P u i j) (P' s i j) s)
    (hw_d : ∀ i, HasDerivAt (fun u => w u i) (w' s i) s)
    (hw'_d : ∀ i, HasDerivAt (fun u => w' u i) ((-(P s *ᵥ w s)) i) s) :
    HasDerivAt (fun u => sdspQuadFormRe 1 (w u) + sdspQuadFormRe (P u)⁻¹ (w' u))
      (-(sdspQuadFormRe (P' s) ((P s)⁻¹ *ᵥ w' s))) s := by
  have hPinv_d := hasDerivAt_matrix_inv_of_posDef hP_pd hP_d
  have hd1 := dotProduct_mulVec_deriv (M := fun _ => (1 : Matrix n n ℂ)) (M' := fun _ => 0)
    (y := w) (y' := w') (fun i j => hasDerivAt_const s _) hw_d
  have hd2 := dotProduct_mulVec_deriv (M := fun u => (P u)⁻¹)
    (M' := fun u => -((P u)⁻¹ * P' u * (P u)⁻¹)) (y := w') (y' := fun u => -(P u *ᵥ w u))
    hPinv_d hw'_d
  refine (hd1.fun_add hd2).congr_deriv ?_
  have hP_unit : IsUnit (P s).det := isUnit_iff_ne_zero.mpr (ne_of_gt hP_pd.det_pos)
  have hPh : (P s)ᴴ = P s := hP_pd.isHermitian.eq
  have hPinvh : ((P s)⁻¹)ᴴ = (P s)⁻¹ := by rw [Matrix.conjTranspose_nonsing_inv, hPh]
  have hc1 : star (-(P s *ᵥ w s)) ⬝ᵥ (P s)⁻¹ *ᵥ w' s = -(star (w s) ⬝ᵥ w' s) := by
    rw [star_neg, neg_dotProduct, Matrix.star_mulVec, hPh, vecMul_dotProduct_mulVec,
      Matrix.mul_nonsing_inv _ hP_unit, Matrix.one_mulVec]
  have hc2 : star (w' s) ⬝ᵥ (P s)⁻¹ *ᵥ (-(P s *ᵥ w s)) = -(star (w' s) ⬝ᵥ w s) := by
    rw [Matrix.mulVec_neg, dotProduct_neg, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hP_unit, Matrix.one_mulVec]
  have hmain : star (w' s) ⬝ᵥ (-((P s)⁻¹ * P' s * (P s)⁻¹)) *ᵥ w' s =
      -(star ((P s)⁻¹ *ᵥ w' s) ⬝ᵥ P' s *ᵥ ((P s)⁻¹ *ᵥ w' s)) := by
    rw [Matrix.neg_mulVec, dotProduct_neg, Matrix.star_mulVec, hPinvh,
      Matrix.mulVec_mulVec, vecMul_dotProduct_mulVec, Matrix.mul_assoc]
  simp only [Matrix.one_mulVec, Matrix.zero_mulVec, dotProduct_zero, Complex.zero_re,
    hc1, hc2, hmain, Complex.neg_re]
  unfold sdspQuadFormRe
  ring

/-- Helper: `sdspQuadFormRe P⁻¹ w' = sdspQuadFormRe P (P⁻¹ *ᵥ w')` for `P.PosDef`. -/
lemma quadFormRe_inv_eq_push {P : Matrix n n ℂ} (hP : P.PosDef) (w' : n → ℂ) :
    sdspQuadFormRe P⁻¹ w' = sdspQuadFormRe P (P⁻¹ *ᵥ w') := by
  unfold sdspQuadFormRe
  congr 1
  have hP_unit : IsUnit P.det := isUnit_iff_ne_zero.mpr (ne_of_gt hP.det_pos)
  have hPinvh : (P⁻¹)ᴴ = P⁻¹ := by rw [Matrix.conjTranspose_nonsing_inv, hP.isHermitian.eq]
  rw [Matrix.star_mulVec, hPinvh, Matrix.mulVec_mulVec, vecMul_dotProduct_mulVec,
    Matrix.mul_nonsing_inv _ hP_unit, Matrix.mul_one]

/-- **Theorem 4.2a (Matrix Schrödinger Jost Dimension-Free Repulsive-Barrier Bound):**
For ANY `C²([x₀, ∞))` solution `w` of `-w'' + (V_att + φ B) w = k² w` (`k > 0`) with `V_att ⪯ 0`,
`V_att' ⪰ 0`, `0 ⪯ B ⪯ I`, `φ(s) < k²`, `φ'(s) ≤ 0` on `[x₀, ∞)`, `φ(s) → 0` as `s → +∞`,
and Jost dual-energy asymptotics `‖w(s)‖² + Re(w'(s)ᴴ P(s)⁻¹ w'(s)) → 2 ‖v‖²` as `s → +∞`,
every `x ≥ x₀` satisfies:
`‖w(x)‖² ≤ 2 / (1 - φ(x) / k²) * ‖v‖²`. -/
theorem matrix_schrodinger_jost_envelope_bound_c2
    {B : Matrix n n ℂ} {Vatt Vatt' : ℝ → Matrix n n ℂ} {φ φ' : ℝ → ℝ}
    {w w' : ℝ → n → ℂ} {v : n → ℂ} {k x₀ x : ℝ}
    (hk : 0 < k) (hx : x₀ ≤ x)
    (hB_psd : B.PosSemidef) (hB_ub : ((1 : Matrix n n ℂ) - B).PosSemidef)
    (hVatt_neg : ∀ s ∈ Set.Ici x₀, (-(Vatt s)).PosSemidef)
    (hVatt'_ge : ∀ s ∈ Set.Ici x₀, (Vatt' s).PosSemidef)
    (hVatt_d : ∀ s ∈ Set.Ici x₀, ∀ i j, HasDerivAt (fun u => Vatt u i j) (Vatt' s i j) s)
    (hφ_lt : ∀ s ∈ Set.Ici x₀, φ s < k ^ 2)
    (hφ'_le : ∀ s ∈ Set.Ici x₀, φ' s ≤ 0)
    (hφ_d : ∀ s ∈ Set.Ici x₀, HasDerivAt φ (φ' s) s)
    (hφ_lim : Tendsto φ atTop (𝓝 0))
    (hw_d : ∀ s ∈ Set.Ici x₀, ∀ i, HasDerivAt (fun u => w u i) (w' s i) s)
    (hw'_d : ∀ s ∈ Set.Ici x₀, ∀ i,
      HasDerivAt (fun u => w' u i)
        ((-(((k ^ 2) • (1 : Matrix n n ℂ) - Vatt s - φ s • B) *ᵥ w s)) i) s)
    (hjost : Tendsto
      (fun s => sdspQuadFormRe 1 (w s) +
        sdspQuadFormRe ((k ^ 2) • (1 : Matrix n n ℂ) - Vatt s - φ s • B)⁻¹ (w' s))
      atTop (𝓝 (2 * sdspQuadFormRe 1 v))) :
    sdspQuadFormRe 1 (w x) ≤ 2 / (1 - φ x / k ^ 2) * sdspQuadFormRe 1 v := by
  let P : ℝ → Matrix n n ℂ := fun s => (k ^ 2) • (1 : Matrix n n ℂ) - Vatt s - φ s • B
  let P' : ℝ → Matrix n n ℂ := fun s => -(Vatt' s) - φ' s • B
  let α : ℝ → ℝ := fun s => 1 - φ s / k ^ 2
  let K : ℝ → ℝ := fun s => sdspQuadFormRe 1 (w s) + sdspQuadFormRe (P s)⁻¹ (w' s)
  let N : ℝ → ℝ := fun s => α s * K s
  have hP_pd : ∀ s ∈ Set.Ici x₀, (P s).PosDef := by
    intro s hs
    by_cases hφnn : 0 ≤ φ s
    · have hαs : 0 < k ^ 2 - φ s := by linarith [hφ_lt s hs]
      have h1 : (P s - (k ^ 2 - φ s) • (1 : Matrix n n ℂ)).PosSemidef := by
        have heq : P s - (k ^ 2 - φ s) • (1 : Matrix n n ℂ) =
            (-(Vatt s)) + (φ s) • ((1 : Matrix n n ℂ) - B) := by
          dsimp only [P]; ext i j
          simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, Complex.real_smul]
          push_cast; ring
        rw [heq]; exact (hVatt_neg s hs).add (posSemidef_smul_real hφnn hB_ub)
      have heq2 : P s = (k ^ 2 - φ s) • (1 : Matrix n n ℂ) + (P s - (k ^ 2 - φ s) • (1 : Matrix n n ℂ)) := by abel
      rw [heq2]; exact (Matrix.PosDef.smul Matrix.PosDef.one hαs).add_posSemidef h1
    · have h1 : (P s - (k ^ 2) • (1 : Matrix n n ℂ)).PosSemidef := by
        have heq : P s - (k ^ 2) • (1 : Matrix n n ℂ) = (-(Vatt s)) + (-φ s) • B := by
          dsimp only [P]; ext i j
          simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, Complex.real_smul]
          push_cast; ring
        rw [heq]; exact (hVatt_neg s hs).add (posSemidef_smul_real (by linarith) hB_psd)
      have heq2 : P s = (k ^ 2) • (1 : Matrix n n ℂ) + (P s - (k ^ 2) • (1 : Matrix n n ℂ)) := by abel
      rw [heq2]; exact (Matrix.PosDef.smul Matrix.PosDef.one (sq_pos_of_pos hk)).add_posSemidef h1
  have hN_deriv : ∀ s ∈ Set.Ici x₀, ∃ d : ℝ, HasDerivAt N d s ∧ 0 ≤ d := by
    intro s hs
    have hP_d : ∀ i j : n, HasDerivAt (fun u => P u i j) (P' s i j) s := by
      intro i j
      have hφ_c : HasDerivAt (fun u : ℝ => (φ u : ℂ)) ((φ' s : ℝ) : ℂ) s := (hφ_d s hs).ofReal_comp
      have htot := ((hasDerivAt_const s (((k ^ 2) • (1 : Matrix n n ℂ)) i j)).sub (hVatt_d s hs i j)).sub
        (hφ_c.mul_const (B i j))
      refine htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => by
        simp [P, Complex.real_smul]) |>.congr_deriv ?_
      simp only [P', Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, Complex.real_smul]
      ring
    have hK_d := schrodinger_dual_energy_deriv (hP_pd s hs) hP_d (hw_d s hs) (hw'_d s hs)
    have hα_d : HasDerivAt α (-(φ' s / k ^ 2)) s := by
      have hd := ((hφ_d s hs).div_const (k ^ 2)).const_sub 1
      refine hd.congr_deriv ?_; ring
    have hNd := hα_d.fun_mul hK_d
    refine ⟨_, hNd, ?_⟩
    set z : n → ℂ := (P s)⁻¹ *ᵥ w' s
    have hKz : sdspQuadFormRe (P s)⁻¹ (w' s) = sdspQuadFormRe (P s) z :=
      quadFormRe_inv_eq_push (hP_pd s hs) (w' s)
    have hα_pos : 0 < α s := by
      dsimp only [α]; rw [sub_pos, div_lt_one (sq_pos_of_pos hk)]; exact hφ_lt s hs
    have hα'_nn : 0 ≤ -(φ' s / k ^ 2) := by
      have : φ' s / k ^ 2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (hφ'_le s hs) (sq_nonneg k)
      linarith
    have hmat_psd : ((-(φ' s / k ^ 2)) • P s - α s • P' s).PosSemidef := by
      have heq : (-(φ' s / k ^ 2)) • P s - α s • P' s =
          (-φ' s) • ((1 : Matrix n n ℂ) - B) +
          (-(φ' s / k ^ 2)) • (-(Vatt s)) + α s • Vatt' s := by
        dsimp only [P, P', α]; ext i j
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, Complex.real_smul]
        have hk_c : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hk)
        push_cast; field_simp [hk_c]; ring
      rw [heq]
      exact ((posSemidef_smul_real (by linarith [hφ'_le s hs]) hB_ub).add
        (posSemidef_smul_real hα'_nn (hVatt_neg s hs))).add
        (posSemidef_smul_real (le_of_lt hα_pos) (hVatt'_ge s hs))
    have hq_nn := quadFormRe_nonneg hmat_psd z
    rw [quadFormRe_sub, quadFormRe_smul_real, quadFormRe_smul_real] at hq_nn
    have hw_nn : 0 ≤ sdspQuadFormRe 1 (w s) := quadFormRe_one_nonneg (w s)
    rw [hKz]
    nlinarith [mul_nonneg hα'_nn hw_nn]
  have hmono : MonotoneOn N (Set.Ici x₀) :=
    monotoneOn_of_deriv_nonneg (convex_Ici x₀)
      (fun s hs => by obtain ⟨_, hd, _⟩ := hN_deriv s hs; exact hd.continuousAt.continuousWithinAt)
      (fun s hs => by obtain ⟨_, hd, _⟩ := hN_deriv s (interior_subset hs); exact hd.differentiableAt.differentiableWithinAt)
      (fun s hs => by obtain ⟨d, hd, hge⟩ := hN_deriv s (interior_subset hs); rw [hd.deriv]; exact hge)
  have hα_lim : Tendsto α atTop (𝓝 1) := by
    have h := (hφ_lim.div_const (k ^ 2)).const_sub 1
    simpa [α] using h
  have hN_lim : Tendsto N atTop (𝓝 (2 * sdspQuadFormRe 1 v)) := by
    simpa [N, K, P] using hα_lim.mul hjost
  have hNx_le : N x ≤ 2 * sdspQuadFormRe 1 v := by
    refine ge_of_tendsto hN_lim ?_
    filter_upwards [Filter.eventually_ge_atTop x] with s hs
    exact hmono hx (le_trans hx hs) hs
  have hαx_pos : 0 < α x := by
    dsimp only [α]; rw [sub_pos, div_lt_one (sq_pos_of_pos hk)]; exact hφ_lt x hx
  have hK_ge : sdspQuadFormRe 1 (w x) ≤ K x := by
    have hnn : 0 ≤ sdspQuadFormRe (P x)⁻¹ (w' x) :=
      quadFormRe_nonneg (Matrix.posDef_inv_iff.mpr (hP_pd x hx)).posSemidef (w' x)
    dsimp only [K]; linarith
  have hstep : α x * sdspQuadFormRe 1 (w x) ≤ 2 * sdspQuadFormRe 1 v :=
    le_trans (mul_le_mul_of_nonneg_left hK_ge (le_of_lt hαx_pos)) hNx_le
  have hdiv := div_le_div_of_nonneg_right hstep (le_of_lt hαx_pos)
  have hlhs : α x * sdspQuadFormRe 1 (w x) / α x = sdspQuadFormRe 1 (w x) :=
    mul_div_cancel_left₀ _ (ne_of_gt hαx_pos)
  have hrhs : 2 * sdspQuadFormRe 1 v / α x = 2 / (1 - φ x / k ^ 2) * sdspQuadFormRe 1 v := by
    dsimp only [α]; ring
  linarith

/-- **Theorem 4.2b (Matrix Schrödinger Jost Determinant Repulsive-Barrier Bound):**
For ANY `C²([x₀, ∞))` solution `w` of `-w'' + (V_att + V_rep) w = k² w` (`k > 0`) with `V_att ⪯ 0`,
`V_att' ⪰ 0`, `V_rep' ⪯ 0`, `G_rep(s) = k² I - V_rep(s) ≻ 0` (ZERO commutativity!),
`(det G_rep(s)).re → k^{2n}` and Jost dual energy `→ 2 ‖v‖²` as `s → +∞`, every `x ≥ x₀` satisfies:
`‖w(x)‖² ≤ 2 * k ^ (2 * Fintype.card n) / ((k² I - V_rep(x)).det).re * ‖v‖²`. -/
theorem matrix_schrodinger_jost_det_bound_c2
    {Vatt Vatt' Vrep Vrep' : ℝ → Matrix n n ℂ} {w w' : ℝ → n → ℂ} {v : n → ℂ} {k x₀ x : ℝ}
    (_hk : 0 < k) (hx : x₀ ≤ x)
    (hVatt_neg : ∀ s ∈ Set.Ici x₀, (-(Vatt s)).PosSemidef)
    (hVatt'_ge : ∀ s ∈ Set.Ici x₀, (Vatt' s).PosSemidef)
    (hVrep'_le : ∀ s ∈ Set.Ici x₀, (-(Vrep' s)).PosSemidef)
    (hGrep_pd : ∀ s ∈ Set.Ici x₀, ((k ^ 2) • (1 : Matrix n n ℂ) - Vrep s).PosDef)
    (hVatt_d : ∀ s ∈ Set.Ici x₀, ∀ i j, HasDerivAt (fun u => Vatt u i j) (Vatt' s i j) s)
    (hVrep_d : ∀ s ∈ Set.Ici x₀, ∀ i j, HasDerivAt (fun u => Vrep u i j) (Vrep' s i j) s)
    (hdet_lim : Tendsto (fun s => (((k ^ 2) • (1 : Matrix n n ℂ) - Vrep s).det).re)
      atTop (𝓝 (k ^ (2 * Fintype.card n))))
    (hw_d : ∀ s ∈ Set.Ici x₀, ∀ i, HasDerivAt (fun u => w u i) (w' s i) s)
    (hw'_d : ∀ s ∈ Set.Ici x₀, ∀ i,
      HasDerivAt (fun u => w' u i)
        ((-(((k ^ 2) • (1 : Matrix n n ℂ) - Vatt s - Vrep s) *ᵥ w s)) i) s)
    (hjost : Tendsto
      (fun s => sdspQuadFormRe 1 (w s) +
        sdspQuadFormRe ((k ^ 2) • (1 : Matrix n n ℂ) - Vatt s - Vrep s)⁻¹ (w' s))
      atTop (𝓝 (2 * sdspQuadFormRe 1 v))) :
    sdspQuadFormRe 1 (w x) ≤
      2 * k ^ (2 * Fintype.card n) / ((((k ^ 2) • (1 : Matrix n n ℂ) - Vrep x).det).re) *
        sdspQuadFormRe 1 v := by
  let Grep : ℝ → Matrix n n ℂ := fun s => (k ^ 2) • (1 : Matrix n n ℂ) - Vrep s
  let P : ℝ → Matrix n n ℂ := fun s => (k ^ 2) • (1 : Matrix n n ℂ) - Vatt s - Vrep s
  let P' : ℝ → Matrix n n ℂ := fun s => -(Vatt' s) - Vrep' s
  let detG : ℝ → ℝ := fun s => ((Grep s).det).re
  let K : ℝ → ℝ := fun s => sdspQuadFormRe 1 (w s) + sdspQuadFormRe (P s)⁻¹ (w' s)
  let N : ℝ → ℝ := fun s => detG s * K s
  have hP_pd : ∀ s ∈ Set.Ici x₀, (P s).PosDef := by
    intro s hs
    have heq : P s = Grep s + (-(Vatt s)) := by dsimp only [P, Grep]; abel
    rw [heq]; exact (hGrep_pd s hs).add_posSemidef (hVatt_neg s hs)
  have hN_deriv : ∀ s ∈ Set.Ici x₀, ∃ d : ℝ, HasDerivAt N d s ∧ 0 ≤ d := by
    intro s hs
    have hG_d : ∀ i j, HasDerivAt (fun u => Grep u i j) ((-(Vrep' s)) i j) s := fun i j => by
      have hd := (hasDerivAt_const s (((k ^ 2) • (1 : Matrix n n ℂ)) i j)).fun_sub (hVrep_d s hs i j)
      refine hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => by simp [Grep]) |>.congr_deriv ?_
      simp
    have hP_d : ∀ i j, HasDerivAt (fun u => P u i j) (P' s i j) s := fun i j => by
      have hd := ((hasDerivAt_const s (((k ^ 2) • (1 : Matrix n n ℂ)) i j)).sub (hVatt_d s hs i j)).sub
        (hVrep_d s hs i j)
      refine hd.congr_deriv ?_
      simp [P', sub_eq_add_neg]
    have hjac := hasDerivAt_re_det_posDef (hGrep_pd s hs) hG_d
    have hcong := posSemidef_congruence_trace_bound (hGrep_pd s hs) (hVrep'_le s hs)
    set τ : ℝ := (((Grep s)⁻¹ * (-(Vrep' s))).trace).re
    have hK_d := schrodinger_dual_energy_deriv (hP_pd s hs) hP_d (hw_d s hs) (hw'_d s hs)
    have hNd := hjac.2.2.fun_mul hK_d
    refine ⟨_, hNd, ?_⟩
    set z : n → ℂ := (P s)⁻¹ *ᵥ w' s
    have hKz : sdspQuadFormRe (P s)⁻¹ (w' s) = sdspQuadFormRe (P s) z :=
      quadFormRe_inv_eq_push (hP_pd s hs) (w' s)
    have hmat_psd : (τ • P s - P' s).PosSemidef := by
      have heq : τ • P s - P' s =
          (τ • Grep s - (-(Vrep' s))) + τ • (-(Vatt s)) + Vatt' s := by
        dsimp only [P, P', Grep]; ext i j
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, Complex.real_smul]
        ring
      rw [heq]
      exact (hcong.2.add (posSemidef_smul_real hcong.1 (hVatt_neg s hs))).add (hVatt'_ge s hs)
    have hq_nn := quadFormRe_nonneg hmat_psd z
    rw [quadFormRe_sub, quadFormRe_smul_real] at hq_nn
    have hw_nn : 0 ≤ sdspQuadFormRe 1 (w s) := quadFormRe_one_nonneg (w s)
    have hdet_pos : 0 < detG s := hjac.1
    rw [hKz]
    nlinarith [mul_nonneg hcong.1 hw_nn]
  have hmono : MonotoneOn N (Set.Ici x₀) :=
    monotoneOn_of_deriv_nonneg (convex_Ici x₀)
      (fun s hs => by obtain ⟨_, hd, _⟩ := hN_deriv s hs; exact hd.continuousAt.continuousWithinAt)
      (fun s hs => by obtain ⟨_, hd, _⟩ := hN_deriv s (interior_subset hs); exact hd.differentiableAt.differentiableWithinAt)
      (fun s hs => by obtain ⟨d, hd, hge⟩ := hN_deriv s (interior_subset hs); rw [hd.deriv]; exact hge)
  have hN_lim : Tendsto N atTop (𝓝 (k ^ (2 * Fintype.card n) * (2 * sdspQuadFormRe 1 v))) :=
    hdet_lim.mul hjost
  have hNx_le : N x ≤ k ^ (2 * Fintype.card n) * (2 * sdspQuadFormRe 1 v) := by
    refine ge_of_tendsto hN_lim ?_
    filter_upwards [Filter.eventually_ge_atTop x] with s hs
    exact hmono hx (le_trans hx hs) hs
  have hdetx_pos : 0 < detG x := (Complex.lt_def.mp (hGrep_pd x hx).det_pos).1
  have hK_ge : sdspQuadFormRe 1 (w x) ≤ K x := by
    have hnn : 0 ≤ sdspQuadFormRe (P x)⁻¹ (w' x) :=
      quadFormRe_nonneg (Matrix.posDef_inv_iff.mpr (hP_pd x hx)).posSemidef (w' x)
    dsimp only [K]; linarith
  have hstep : detG x * sdspQuadFormRe 1 (w x) ≤ k ^ (2 * Fintype.card n) * (2 * sdspQuadFormRe 1 v) :=
    le_trans (mul_le_mul_of_nonneg_left hK_ge (le_of_lt hdetx_pos)) hNx_le
  have hdiv := div_le_div_of_nonneg_right hstep (le_of_lt hdetx_pos)
  have hlhs : detG x * sdspQuadFormRe 1 (w x) / detG x = sdspQuadFormRe 1 (w x) :=
    mul_div_cancel_left₀ _ (ne_of_gt hdetx_pos)
  have hrhs : k ^ (2 * Fintype.card n) * (2 * sdspQuadFormRe 1 v) / detG x =
      2 * k ^ (2 * Fintype.card n) / detG x * sdspQuadFormRe 1 v := by ring
  dsimp only [detG, Grep] at hlhs hrhs hdiv
  linarith

end MatrixSchrodingerJost

/-! ## Concrete Non-Vacuity Witness -/

/-- **Witness (Free Matrix Schrödinger Plane Wave `w(x) = exp(i k x) v`, `V_att = V_rep = 0`):**
Certifies `matrix_schrodinger_jost_envelope_bound_c2` at `k = 1, B = I₂, φ ≡ 0, v = (1, 0)`. -/
example :
    let w : ℝ → Fin 2 → ℂ := fun x => ![Complex.exp (Complex.I * (x : ℂ)), 0]
    let v : Fin 2 → ℂ := ![1, 0]
    sdspQuadFormRe 1 (w 0) ≤ 2 / (1 - (0 : ℝ) / (1 : ℝ) ^ 2) * sdspQuadFormRe 1 v := by
  let w : ℝ → Fin 2 → ℂ := fun x => ![Complex.exp (Complex.I * (x : ℂ)), 0]
  let w' : ℝ → Fin 2 → ℂ := fun x => ![Complex.I * Complex.exp (Complex.I * (x : ℂ)), 0]
  let v : Fin 2 → ℂ := ![1, 0]
  have hnorm_w : ∀ s : ℝ, sdspQuadFormRe 1 (w s) = 1 := fun s => by
    unfold sdspQuadFormRe
    simp only [w, Matrix.one_mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Pi.star_apply, star_mul_self_eq_norm_sq]
    have hnorm1 : ‖Complex.exp (Complex.I * (s : ℂ))‖ = 1 := by
      rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I s
    simp [hnorm1]
  have hnorm_w' : ∀ s : ℝ, sdspQuadFormRe 1 (w' s) = 1 := fun s => by
    unfold sdspQuadFormRe
    simp only [w', Matrix.one_mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Pi.star_apply, star_mul_self_eq_norm_sq, norm_mul, Complex.norm_I, one_mul]
    have hnorm1 : ‖Complex.exp (Complex.I * (s : ℂ))‖ = 1 := by
      rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I s
    simp [hnorm1]
  have hnorm_v : sdspQuadFormRe 1 v = 1 := by
    unfold sdspQuadFormRe
    simp [v, dotProduct, Fin.sum_univ_two]
  exact matrix_schrodinger_jost_envelope_bound_c2
    (B := (1 : Matrix (Fin 2) (Fin 2) ℂ)) (Vatt := fun _ => 0) (Vatt' := fun _ => 0)
    (φ := fun _ => 0) (φ' := fun _ => 0) (w := w) (w' := w') (v := v)
    (k := 1) (x₀ := 0) (x := 0) zero_lt_one le_rfl
    Matrix.PosSemidef.one (by simp [Matrix.PosSemidef.zero])
    (fun _ _ => by simp [Matrix.PosSemidef.zero])
    (fun _ _ => Matrix.PosSemidef.zero)
    (fun s _ i j => by simpa using hasDerivAt_const s ((0 : Matrix (Fin 2) (Fin 2) ℂ) i j))
    (fun _ _ => by norm_num) (fun _ _ => le_rfl)
    (fun s _ => hasDerivAt_const s 0) tendsto_const_nhds
    (fun s _ i => by
      fin_cases i
      · have hlin : HasDerivAt (fun u : ℝ => Complex.I * (u : ℂ)) Complex.I s := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul Complex.I
        refine hlin.cexp.congr_deriv ?_; simp [w', mul_comm]
      · simpa [w, w'] using hasDerivAt_const s (0 : ℂ))
    (fun s _ i => by
      fin_cases i
      · have hlin : HasDerivAt (fun u : ℝ => Complex.I * (u : ℂ)) Complex.I s := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul Complex.I
        refine (hlin.cexp.const_mul Complex.I).congr_deriv ?_
        simp only [w, Pi.neg_apply, Matrix.one_mulVec, sub_zero, zero_smul, one_pow, one_smul]
        change Complex.I * (Complex.exp (Complex.I * (s : ℂ)) * Complex.I) =
          -(Complex.exp (Complex.I * (s : ℂ)))
        linear_combination Complex.exp (Complex.I * (s : ℂ)) * Complex.I_sq
      · simpa [w, w'] using hasDerivAt_const s (0 : ℂ))
    (by
      have h1inv : ((1 : Matrix (Fin 2) (Fin 2) ℂ))⁻¹ = 1 :=
        Matrix.inv_eq_left_inv (Matrix.one_mul 1)
      have heq : (fun s => sdspQuadFormRe 1 (w s) +
          sdspQuadFormRe ((1 ^ 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - 0 - (0 : ℝ) • 1)⁻¹ (w' s)) =
          fun _ => 2 * sdspQuadFormRe 1 v := by
        funext s
        simp only [one_pow, one_smul, sub_zero, zero_smul, h1inv, hnorm_w s, hnorm_w' s, hnorm_v]
        norm_num
      rw [heq]; exact tendsto_const_nhds)

end SplitDualSoninPolya
