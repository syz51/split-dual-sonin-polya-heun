/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
import SplitDualSoninPolya.Core.MatrixSplitDualSoninPolya
import SplitDualSoninPolya.Closure.MatrixCanonicalClosure
import SplitDualSoninPolya.Closure.MatrixHeunStage1Closure

import SplitDualSoninPolya.Defs
/-!
# End-to-End C² Closure for Matrix Confluent Heun Exterior Decay (Theorem 16(3))

Combines Stage-1 Matrix Lyapunov monotonicity (`MatrixHeunStage1Closure.matrix_heun_stage1_E0_le`),
`Q(t₀)`-eigenbasis matching (`MatrixSplitDualSoninPolya.matrix_Q0_eigenbasis_matching`), and
Stage-2 zero-commutativity envelope monotonicity to prove end-to-end `C²([1, ∞))` Matrix
Confluent Heun exterior decay (`matrix_heun_sdsp_exterior_decay_c2`).
-/

set_option autoImplicit false

open scoped Matrix BigOperators ComplexOrder
open Set Filter Topology Matrix

namespace SplitDualSoninPolya

section MatrixConfluentHeunDecay

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma isHermitian_smul_real {n : Type*} [Fintype n] {M : Matrix n n ℂ}
    (hM : M.IsHermitian) (r : ℝ) : (r • M).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hM.eq]

/-- **Theorem 4.1 (End-to-End `C²` Matrix Confluent Heun Exterior Decay):**
For ANY `C²([1, ∞))` solution `Ψ` of `((t^2 - 1) Ψ')' + Q(t) Ψ = 0` (`C^2 ⪰ cmin^2 I`, `Δ ⪰ 0`,
`Γ₋ ⪯ 2 β_Γ C^2`, `K₊ ⪯ β_K C^2`, `1 - β_Γ - β_K ≥ 0`, ZERO commutativity!), ANY `t₀ > 1` with
`Q(t₀) ⪯ qmax I`, and ANY `t > 1`:
`‖Ψ(t)‖² ≤ (heunLmax (t₀^2 - 1) qmax / (matHeunAlpha βΓ βK t₀ * cmin^2)) / (t^2 - 1) * ‖Ψ(1)‖²`. -/
theorem matrix_heun_sdsp_exterior_decay_c2
    {C X Γp Γm Kp Km : Matrix n n ℂ} {cmin βΓ βK t₀ qmax t : ℝ} {Ψ : ℝ → n → ℂ}
    (hcmin : 0 < cmin) (hC_lb : (C * C - (cmin ^ 2) • (1 : Matrix n n ℂ)).PosSemidef)
    (hβΓ : 0 ≤ βΓ) (hβK : 0 ≤ βK) (hσ : 0 ≤ 1 - βΓ - βK)
    (hΔ : (C * C + (Γp - Γm) - X + (Kp - Km)).PosSemidef)
    (hΓp : Γp.PosSemidef) (hKp : Kp.PosSemidef) (hKm : Km.PosSemidef)
    (hΓm_ub : ((2 * βΓ) • (C * C) - Γm).PosSemidef)
    (hKp_ub : (βK • (C * C) - Kp).PosSemidef)
    (ht₀ : 1 < t₀) (ht : 1 < t)
    (hsol : SolvesMatrixConfluentHeunODE C X (Γp - Γm) (Kp - Km) Ψ)
    (hqmax_psd : (qmax • (1 : Matrix n n ℂ) - matHeunQ C X (Γp - Γm) (Kp - Km) t₀).PosSemidef) :
    sdspQuadFormRe 1 (Ψ t) ≤
      (heunLmax (t₀ ^ 2 - 1) qmax / (matHeunAlpha βΓ βK t₀ * cmin ^ 2)) / (t ^ 2 - 1) *
        sdspQuadFormRe 1 (Ψ 1) := by
  let Ψ' : ℝ → n → ℂ := fun s i => derivWithin (fun u => Ψ u i) (Set.Ici 1) s
  set Γ := Γp - Γm
  set K := Kp - Km
  set Δ := C * C + Γ - X + K
  have hE0 := matrix_heun_stage1_E0_le hcmin hC_lb hβΓ hβK hσ hΔ hΓp hKp hKm hΓm_ub hKp_ub hsol
  have hα0_pos : 0 < matHeunAlpha βΓ βK t₀ := matHeunAlpha_pos hβΓ hβK hσ ht₀
  have hu0_pos : 0 < t₀ ^ 2 - 1 := by nlinarith
  have hut_pos : 0 < t ^ 2 - 1 := by nlinarith
  by_cases hne : IsEmpty n
  · have hz : ∀ v : n → ℂ, sdspQuadFormRe 1 v = 0 := fun v => by
      unfold sdspQuadFormRe; simp [dotProduct]
    rw [hz, hz, mul_zero]
  have hnonempty : Nonempty n := not_isEmpty_iff.mp hne
  have hQ0_pd := (matHeun_Q_and_Qderiv_props hcmin hC_lb hβΓ hβK hσ ht₀ hΔ hΓp hKp hKm hΓm_ub hKp_ub).2.1
  have hqmax : ∀ i : n, hQ0_pd.isHermitian.eigenvalues i ≤ qmax := by
    intro i
    have hv := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hqmax_psd).2 (hQ0_pd.isHermitian.eigenvectorBasis i)
    have hev := hQ0_pd.isHermitian.mulVec_eigenvectorBasis i
    have hnorm : star (hQ0_pd.isHermitian.eigenvectorBasis i) ⬝ᵥ
        (hQ0_pd.isHermitian.eigenvectorBasis i) = 1 := by
      have h1 := hQ0_pd.isHermitian.eigenvectorBasis.orthonormal.1 i
      rw [EuclideanSpace.norm_eq] at h1
      have hsq : ∑ j : n, ‖hQ0_pd.isHermitian.eigenvectorBasis i j‖ ^ 2 = 1 := by
        have := congrArg (· ^ 2) h1
        rwa [Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _), one_pow] at this
      have hdot : star (hQ0_pd.isHermitian.eigenvectorBasis i) ⬝ᵥ
          (hQ0_pd.isHermitian.eigenvectorBasis i) =
          ((∑ j : n, ‖hQ0_pd.isHermitian.eigenvectorBasis i j‖ ^ 2 : ℝ) : ℂ) := by
        simp only [dotProduct, Pi.star_apply, star_mul_self_eq_norm_sq, Complex.ofReal_sum]
      rw [hdot, hsq, Complex.ofReal_one]
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hev, dotProduct_sub,
      dotProduct_smul, dotProduct_smul, hnorm] at hv
    simp only [Complex.real_smul, mul_one, sub_nonneg] at hv
    exact (Complex.le_def.mp hv).1
  by_cases hle : t ≤ t₀
  · -- Regime 1 (`1 < t ≤ t₀`): directly from Stage-1 `‖Ψ(t)‖² ≤ E₀(t) ≤ ‖Ψ(1)‖²`
    have hQt_pd := (matHeun_Q_and_Qderiv_props hcmin hC_lb hβΓ hβK hσ ht hΔ hΓp hKp hKm hΓm_ub hKp_ub).2.1
    have hrem_nn : 0 ≤ (t ^ 2 - 1) * sdspQuadFormRe (matHeunQ C X Γ K t)⁻¹ (Ψ' t) :=
      mul_nonneg (le_of_lt hut_pos) (quadFormRe_nonneg (Matrix.posDef_inv_iff.mpr hQt_pd).posSemidef _)
    have hnorm_le : sdspQuadFormRe 1 (Ψ t) ≤ sdspQuadFormRe 1 (Ψ 1) := by linarith [hE0 t ht]
    have hQ0_lb : (matHeunQ C X Γ K t₀ - (matHeunAlpha βΓ βK t₀ * (t₀ ^ 2 - 1) * cmin ^ 2) • (1 : Matrix n n ℂ)).PosSemidef := by
      have henv := (matrix_heun_envelope_loewner_ineq hβΓ hβK hσ ht₀ hΓm_ub hKp_ub).1
      have hP_id : matHeunQ C X Γ K t₀ =
          (t₀ ^ 2 - 1 : ℝ) • (C * C - (1 / (t₀ + 1) : ℝ) • Γm - (1 / t₀ ^ 2 : ℝ) • Kp) +
          Δ + (t₀ - 1 : ℝ) • Γp + ((t₀ ^ 2 - 1) / t₀ ^ 2 : ℝ) • Km := by
        dsimp only [matHeunQ, Δ, Γ, K]; ext i j
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
        have ht0_c : (t₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
        have htp_c : ((t₀ + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
        push_cast; field_simp [ht0_c, htp_c]; ring
      have hstep1 : (matHeunQ C X Γ K t₀ - (matHeunAlpha βΓ βK t₀ * (t₀ ^ 2 - 1)) • (C * C)).PosSemidef := by
        have heq : matHeunQ C X Γ K t₀ - (matHeunAlpha βΓ βK t₀ * (t₀ ^ 2 - 1)) • (C * C) =
            (t₀ ^ 2 - 1 : ℝ) • ((C * C - (1 / (t₀ + 1) : ℝ) • Γm - (1 / t₀ ^ 2 : ℝ) • Kp) -
              matHeunAlpha βΓ βK t₀ • (C * C)) +
            Δ + (t₀ - 1 : ℝ) • Γp + ((t₀ ^ 2 - 1) / t₀ ^ 2 : ℝ) • Km := by
          rw [hP_id]; ext i j
          simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
          push_cast; ring
        rw [heq]
        exact (((posSemidef_smul_real (le_of_lt hu0_pos) henv).add hΔ).add
          (posSemidef_smul_real (by linarith) hΓp)).add
          (posSemidef_smul_real (by positivity) hKm)
      have heq2 : matHeunQ C X Γ K t₀ - (matHeunAlpha βΓ βK t₀ * (t₀ ^ 2 - 1) * cmin ^ 2) • (1 : Matrix n n ℂ) =
          (matHeunQ C X Γ K t₀ - (matHeunAlpha βΓ βK t₀ * (t₀ ^ 2 - 1)) • (C * C)) +
          (matHeunAlpha βΓ βK t₀ * (t₀ ^ 2 - 1)) • (C * C - (cmin ^ 2) • (1 : Matrix n n ℂ)) := by
        rw [smul_sub, smul_smul]; abel
      rw [heq2]
      exact hstep1.add (posSemidef_smul_real (by positivity) hC_lb)
    obtain ⟨i₀⟩ := hnonempty
    have hv := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hQ0_lb).2 (hQ0_pd.isHermitian.eigenvectorBasis i₀)
    have hev := hQ0_pd.isHermitian.mulVec_eigenvectorBasis i₀
    have hnorm : star (hQ0_pd.isHermitian.eigenvectorBasis i₀) ⬝ᵥ
        (hQ0_pd.isHermitian.eigenvectorBasis i₀) = 1 := by
      have h1 := hQ0_pd.isHermitian.eigenvectorBasis.orthonormal.1 i₀
      rw [EuclideanSpace.norm_eq] at h1
      have hsq : ∑ j : n, ‖hQ0_pd.isHermitian.eigenvectorBasis i₀ j‖ ^ 2 = 1 := by
        have := congrArg (· ^ 2) h1
        rwa [Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _), one_pow] at this
      have hdot : star (hQ0_pd.isHermitian.eigenvectorBasis i₀) ⬝ᵥ
          (hQ0_pd.isHermitian.eigenvectorBasis i₀) =
          ((∑ j : n, ‖hQ0_pd.isHermitian.eigenvectorBasis i₀ j‖ ^ 2 : ℝ) : ℂ) := by
        simp only [dotProduct, Pi.star_apply, star_mul_self_eq_norm_sq, Complex.ofReal_sum]
      rw [hdot, hsq, Complex.ofReal_one]
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hev, dotProduct_sub,
      dotProduct_smul, dotProduct_smul, hnorm] at hv
    simp only [Complex.real_smul, mul_one, sub_nonneg] at hv
    have hq_ge : matHeunAlpha βΓ βK t₀ * (t₀ ^ 2 - 1) * cmin ^ 2 ≤ qmax :=
      le_trans (Complex.le_def.mp hv).1 (hqmax i₀)
    have hL_ge : matHeunAlpha βΓ βK t₀ * (t₀ ^ 2 - 1) * cmin ^ 2 ≤ heunLmax (t₀ ^ 2 - 1) qmax := by
      unfold heunLmax
      have hsq : 0 ≤ Real.sqrt ((1 + 2 / (t₀ ^ 2 - 1)) ^ 2 + 4 * (1 + 1 / (t₀ ^ 2 - 1)) * qmax) :=
        Real.sqrt_nonneg _
      have hpos : 0 < 1 + 2 / (t₀ ^ 2 - 1) := by positivity
      linarith
    have hfac_ge1 : 1 ≤ (heunLmax (t₀ ^ 2 - 1) qmax / (matHeunAlpha βΓ βK t₀ * cmin ^ 2)) / (t ^ 2 - 1) := by
      rw [one_le_div hut_pos, le_div_iff₀ (by positivity)]
      have ht_le : t ^ 2 - 1 ≤ t₀ ^ 2 - 1 := by nlinarith
      nlinarith [mul_pos hα0_pos (sq_pos_of_pos hcmin)]
    have hΨ1_nn : 0 ≤ sdspQuadFormRe 1 (Ψ 1) := quadFormRe_one_nonneg (Ψ 1)
    nlinarith
  · -- Regime 2 (`t₀ ≤ t`): Stage-2 Liouville reduction + Envelope Monotonicity + Q(t₀)-Eigenbasis Matching
    have hge : t₀ ≤ t := le_of_not_ge hle
    let w : ℝ → n → ℂ := fun s => (Real.sqrt (s ^ 2 - 1) : ℝ) • Ψ s
    let w' : ℝ → n → ℂ := fun s =>
      ((s / Real.sqrt (s ^ 2 - 1) : ℝ) : ℝ) • Ψ s + (Real.sqrt (s ^ 2 - 1) : ℝ) • Ψ' s
    let Pm : ℝ → Matrix n n ℂ := fun s =>
      C * C + (1 / (s + 1) : ℝ) • Γp + (1 / (s ^ 2 - 1) : ℝ) • Δ +
        (1 / (s ^ 2 - 1) ^ 2 : ℝ) • (1 : Matrix n n ℂ) + (1 / s ^ 2 : ℝ) • Km
    let Pp : ℝ → Matrix n n ℂ := fun s =>
      -((1 / (s + 1) : ℝ) • Γm) - (1 / s ^ 2 : ℝ) • Kp
    let Pm' : ℝ → Matrix n n ℂ := fun s =>
      -((1 / (s + 1) ^ 2 : ℝ) • Γp + (2 * s / (s ^ 2 - 1) ^ 2 : ℝ) • Δ +
        (4 * s / (s ^ 2 - 1) ^ 3 : ℝ) • (1 : Matrix n n ℂ) + (2 / s ^ 3 : ℝ) • Km)
    let Pp' : ℝ → Matrix n n ℂ := fun s =>
      (1 / (s + 1) ^ 2 : ℝ) • Γm + (2 / s ^ 3 : ℝ) • Kp
    have hP_sum : ∀ s : ℝ, 1 < s →
        Pm s + Pp s = (1 / (s ^ 2 - 1) : ℝ) • matHeunQ C X Γ K s +
          (1 / (s ^ 2 - 1) ^ 2 : ℝ) • (1 : Matrix n n ℂ) := by
      intro s hs
      dsimp only [Pm, Pp, matHeunQ, Δ, Γ, K]; ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, Complex.real_smul]
      have hs_c : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
      have hsp_c : ((s : ℂ) + 1) ≠ 0 := by exact_mod_cast (show s + 1 ≠ 0 by linarith)
      have hu_c : ((s : ℂ) ^ 2 - 1) ≠ 0 := by exact_mod_cast (show s ^ 2 - 1 ≠ 0 by nlinarith)
      push_cast; field_simp [hs_c, hsp_c, hu_c]; ring
    let J : Matrix (n ⊕ n) (n ⊕ n) ℂ := Matrix.fromBlocks 0 1 (-1) 0
    let Hm : ℝ → Matrix (n ⊕ n) (n ⊕ n) ℂ := fun s => Matrix.fromBlocks (Pm s) 0 0 1
    let Hp : ℝ → Matrix (n ⊕ n) (n ⊕ n) ℂ := fun s => Matrix.fromBlocks (Pp s) 0 0 0
    let Hm' : ℝ → Matrix (n ⊕ n) (n ⊕ n) ℂ := fun s => Matrix.fromBlocks (Pm' s) 0 0 0
    let Hp' : ℝ → Matrix (n ⊕ n) (n ⊕ n) ℂ := fun s => Matrix.fromBlocks (Pp' s) 0 0 0
    let ΛM : Matrix (n ⊕ n) (n ⊕ n) ℂ := Matrix.fromBlocks (C * C) 0 0 0
    let y : ℝ → (n ⊕ n) → ℂ := fun s => Sum.elim (w s) (w' s)
    let y' : ℝ → (n ⊕ n) → ℂ := fun s => Sum.elim (w' s) (-((Pm s + Pp s) *ᵥ w s))
    let ω : ℝ → ℝ := fun s => matHeunAlpha βΓ βK t₀ / matHeunAlpha βΓ βK s
    let M : ℝ → ℝ := fun s => ω s * sdspQuadFormRe (Hm s + Hp s) (y s)
    have hM_deriv : ∀ s ∈ Icc t₀ t, ∃ d : ℝ, HasDerivAt M d s ∧ d ≤ 0 := by
      intro s hs
      have hs1 : 1 < s := lt_of_lt_of_le ht₀ hs.1
      have hs_pos : 0 < s := by linarith
      have hu_pos : 0 < s ^ 2 - 1 := by nlinarith
      have hsq_pos : 0 < Real.sqrt (s ^ 2 - 1) := Real.sqrt_pos.mpr hu_pos
      have hαs_pos : 0 < matHeunAlpha βΓ βK s := matHeunAlpha_pos hβΓ hβK hσ hs1
      have hα_d := matHeunAlpha_hasDerivAt (βΓ := βΓ) (βK := βK) hs1
      set τ : ℝ := matHeunAlphaDeriv βΓ βK s / matHeunAlpha βΓ βK s
      have hτ_nn : 0 ≤ τ := div_nonneg (by unfold matHeunAlphaDeriv; positivity) (le_of_lt hαs_pos)
      have hω_pos : 0 < ω s := div_pos hα0_pos hαs_pos
      have h1inv : ((1 : Matrix n n ℂ))⁻¹ = 1 := Matrix.inv_eq_left_inv (Matrix.one_mul 1)
      have hω_d : HasDerivAt ω (-(τ * ω s)) s := by
        have hd := (hα_d.inv (ne_of_gt hαs_pos)).const_mul (matHeunAlpha βΓ βK t₀)
        refine hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => by simp [ω, div_eq_mul_inv])
          |>.congr_deriv ?_
        dsimp only [ω, τ]; field_simp [ne_of_gt hαs_pos]
      -- Entrywise derivatives of Pm, Pp, w, w'
      have hPm_d : ∀ i j : n, HasDerivAt (fun u => Pm u i j) (Pm' s i j) s := by
        intro i j
        have d1 : HasDerivAt (fun u : ℝ => ((1 / (u + 1) : ℝ) : ℂ)) (((-(1 / (s + 1) ^ 2) : ℝ) : ℂ)) s := by
          have hd : HasDerivAt (fun u : ℝ => (u + 1)⁻¹) (-(1 / (s + 1) ^ 2)) s :=
            (((hasDerivAt_id' s).add_const (1 : ℝ)).inv (by linarith : s + 1 ≠ 0)).congr_deriv
              (by field_simp [show s + 1 ≠ 0 by linarith])
          simpa [one_div] using hd.ofReal_comp
        have d2 : HasDerivAt (fun u : ℝ => ((1 / (u ^ 2 - 1) : ℝ) : ℂ)) (((-(2 * s / (s ^ 2 - 1) ^ 2) : ℝ) : ℂ)) s := by
          have hd : HasDerivAt (fun u : ℝ => (u ^ 2 - 1)⁻¹) (-(2 * s / (s ^ 2 - 1) ^ 2)) s :=
            (((hasDerivAt_pow 2 s).sub_const (1 : ℝ)).inv (ne_of_gt hu_pos)).congr_deriv
              (by field_simp [ne_of_gt hu_pos]; ring)
          simpa [one_div] using hd.ofReal_comp
        have d3 : HasDerivAt (fun u : ℝ => ((1 / (u ^ 2 - 1) ^ 2 : ℝ) : ℂ)) (((-(4 * s / (s ^ 2 - 1) ^ 3) : ℝ) : ℂ)) s := by
          have hd : HasDerivAt (fun u : ℝ => ((u ^ 2 - 1) ^ 2)⁻¹) (-(4 * s / (s ^ 2 - 1) ^ 3)) s :=
            ((((hasDerivAt_pow 2 s).sub_const (1 : ℝ)).pow 2).inv (pow_ne_zero 2 (ne_of_gt hu_pos))).congr_deriv
              (by simp only [Pi.pow_apply]; field_simp [ne_of_gt hu_pos]; ring)
          simpa [one_div] using hd.ofReal_comp
        have d4 : HasDerivAt (fun u : ℝ => ((1 / u ^ 2 : ℝ) : ℂ)) (((-(2 / s ^ 3) : ℝ) : ℂ)) s := by
          have hd : HasDerivAt (fun u : ℝ => (u ^ 2)⁻¹) (-(2 / s ^ 3)) s :=
            ((hasDerivAt_pow 2 s).inv (pow_ne_zero 2 (ne_of_gt hs_pos))).congr_deriv
              (by field_simp [ne_of_gt hs_pos]; ring)
          simpa [one_div] using hd.ofReal_comp
        have htot := ((((hasDerivAt_const s ((C * C) i j)).add (d1.mul_const (Γp i j))).add
          (d2.mul_const (Δ i j))).add (d3.mul_const ((1 : Matrix n n ℂ) i j))).add (d4.mul_const (Km i j))
        refine htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => by simp [Pm, Complex.real_smul])
          |>.congr_deriv ?_
        simp only [Pm', Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
        push_cast; ring
      have hPp_d : ∀ i j : n, HasDerivAt (fun u => Pp u i j) (Pp' s i j) s := by
        intro i j
        have d1 : HasDerivAt (fun u : ℝ => ((1 / (u + 1) : ℝ) : ℂ)) (((-(1 / (s + 1) ^ 2) : ℝ) : ℂ)) s := by
          have hd : HasDerivAt (fun u : ℝ => (u + 1)⁻¹) (-(1 / (s + 1) ^ 2)) s :=
            (((hasDerivAt_id' s).add_const (1 : ℝ)).inv (by linarith : s + 1 ≠ 0)).congr_deriv
              (by field_simp [show s + 1 ≠ 0 by linarith])
          simpa [one_div] using hd.ofReal_comp
        have d4 : HasDerivAt (fun u : ℝ => ((1 / u ^ 2 : ℝ) : ℂ)) (((-(2 / s ^ 3) : ℝ) : ℂ)) s := by
          have hd : HasDerivAt (fun u : ℝ => (u ^ 2)⁻¹) (-(2 / s ^ 3)) s :=
            ((hasDerivAt_pow 2 s).inv (pow_ne_zero 2 (ne_of_gt hs_pos))).congr_deriv
              (by field_simp [ne_of_gt hs_pos]; ring)
          simpa [one_div] using hd.ofReal_comp
        have htot := (d1.mul_const (Γm i j)).neg.sub (d4.mul_const (Kp i j))
        refine htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => by simp [Pp, Complex.real_smul])
          |>.congr_deriv ?_
        simp only [Pp', Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
        push_cast; ring
      have hw_d : ∀ i : n, HasDerivAt (fun u => w u i) (w' s i) s := by
        intro i
        have hsq_d : HasDerivAt (fun u : ℝ => ((Real.sqrt (u ^ 2 - 1) : ℝ) : ℂ))
            (((s / Real.sqrt (s ^ 2 - 1) : ℝ) : ℂ)) s := by
          have hd : HasDerivAt (fun u : ℝ => Real.sqrt (u ^ 2 - 1)) (s / Real.sqrt (s ^ 2 - 1)) s :=
            (((hasDerivAt_pow 2 s).sub_const (1 : ℝ)).sqrt (ne_of_gt hu_pos)).congr_deriv
              (by field_simp [ne_of_gt hsq_pos]; ring)
          exact hd.ofReal_comp
        have hΨi := ((contDiffOn_Ici_two_complex (hsol.1 i)).2.2.2.2 s hs1).1
        refine (hsq_d.fun_mul hΨi).congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => by
          simp [w, Complex.real_smul]) |>.congr_deriv ?_
        simp only [w', Ψ', Pi.add_apply, Pi.smul_apply, Complex.real_smul]
      have hw'_d : ∀ i : n, HasDerivAt (fun u => w' u i) ((-((Pm s + Pp s) *ᵥ w s)) i) s := by
        intro i
        have hsqR : HasDerivAt (fun u : ℝ => Real.sqrt (u ^ 2 - 1)) (s / Real.sqrt (s ^ 2 - 1)) s :=
          (((hasDerivAt_pow 2 s).sub_const (1 : ℝ)).sqrt (ne_of_gt hu_pos)).congr_deriv
            (by field_simp [ne_of_gt hsq_pos]; ring)
        have hsq_d : HasDerivAt (fun u : ℝ => ((Real.sqrt (u ^ 2 - 1) : ℝ) : ℂ))
            (((s / Real.sqrt (s ^ 2 - 1) : ℝ) : ℂ)) s := hsqR.ofReal_comp
        have hq_d : HasDerivAt (fun u : ℝ => ((u / Real.sqrt (u ^ 2 - 1) : ℝ) : ℂ))
            (((-(1 / ((s ^ 2 - 1) * Real.sqrt (s ^ 2 - 1))) : ℝ) : ℂ)) s := by
          have hd : HasDerivAt (fun u : ℝ => u / Real.sqrt (u ^ 2 - 1))
              (-(1 / ((s ^ 2 - 1) * Real.sqrt (s ^ 2 - 1)))) s :=
            ((hasDerivAt_id' s).fun_div hsqR (ne_of_gt hsq_pos)).congr_deriv (by
              have hsq2 : Real.sqrt (s ^ 2 - 1) ^ 2 = s ^ 2 - 1 := Real.sq_sqrt (le_of_lt hu_pos)
              field_simp [ne_of_gt hsq_pos, ne_of_gt hu_pos]; rw [hsq2]; ring)
          exact hd.ofReal_comp
        have ⟨hΨi, hΨ'i⟩ := (contDiffOn_Ici_two_complex (hsol.1 i)).2.2.2.2 s hs1
        have htot := (hq_d.fun_mul hΨi).fun_add (hsq_d.fun_mul hΨ'i)
        refine htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => by
          simp [w', Ψ', Complex.real_smul]) |>.congr_deriv ?_
        rw [hP_sum s hs1]
        have hode := congrFun (hsol.2 s (le_of_lt hs1)) i
        simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, Pi.neg_apply, Matrix.add_mulVec,
          Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_smul, w, Complex.real_smul] at hode ⊢
        have hsq2 : ((Real.sqrt (s ^ 2 - 1) : ℝ) : ℂ) ^ 2 = (s : ℂ) ^ 2 - 1 := by
          rw [← Complex.ofReal_pow, Real.sq_sqrt (le_of_lt hu_pos)]; push_cast; rfl
        have hsq_c : ((Real.sqrt (s ^ 2 - 1) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hsq_pos)
        have hu_c : (s : ℂ) ^ 2 - 1 ≠ 0 := by exact_mod_cast ne_of_gt hu_pos
        have hΨ'' : derivWithin (fun u => derivWithin (fun u => Ψ u i) (Set.Ici 1) u) (Set.Ici 1) s =
            -(((2 * s : ℝ) : ℂ) * derivWithin (fun u => Ψ u i) (Set.Ici 1) s + (matHeunQ C X Γ K s *ᵥ Ψ s) i) /
              ((s : ℂ) ^ 2 - 1) := by
          rw [eq_div_iff hu_c]; push_cast at hode ⊢; linear_combination hode
        rw [hΨ'']
        push_cast
        field_simp [hsq_c, hu_c]
        rw [hsq2]
        ring
      have henv := (matrix_heun_envelope_loewner_ineq hβΓ hβK hσ hs1 hΓm_ub hKp_ub).2
      have hGp_bound : (τ • (Pp s + C * C) - Pp' s).PosSemidef := by
        have hsm := posSemidef_smul_real (inv_nonneg.mpr (le_of_lt hαs_pos)) henv
        have heq : (matHeunAlpha βΓ βK s)⁻¹ •
            (matHeunAlphaDeriv βΓ βK s • (C * C - (1 / (s + 1)) • Γm - (1 / s ^ 2) • Kp) -
              matHeunAlpha βΓ βK s • ((1 / (s + 1) ^ 2) • Γm + (2 / s ^ 3) • Kp)) =
            τ • (Pp s + C * C) - Pp' s := by
          dsimp only [τ, Pp, Pp']; ext i j
          simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, Complex.real_smul]
          have hα_c : (matHeunAlpha βΓ βK s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hαs_pos)
          push_cast; field_simp [hα_c]; ring
        rwa [heq] at hsm
      have hC2_h : (C * C).IsHermitian := by
        have h1 := hC_lb.add (posSemidef_smul_real (sq_nonneg cmin) Matrix.PosSemidef.one)
        simpa [sub_add_cancel] using h1.isHermitian
      have hΓm_h : Γm.IsHermitian := by
        have h1 : Γm = (2 * βΓ) • (C * C) - ((2 * βΓ) • (C * C) - Γm) := by abel
        rw [h1]
        exact (isHermitian_smul_real hC2_h _).sub hΓm_ub.isHermitian
      have hPm_h : (Pm s).IsHermitian := by
        dsimp only [Pm]
        exact ((((hC2_h.add (isHermitian_smul_real hΓp.isHermitian _)).add (isHermitian_smul_real hΔ.isHermitian _)).add
          (isHermitian_smul_real Matrix.isHermitian_one _)).add (isHermitian_smul_real hKm.isHermitian _))
      have hPp_h : (Pp s).IsHermitian := by
        dsimp only [Pp]
        exact (isHermitian_smul_real hΓm_h _).neg.sub (isHermitian_smul_real hKp.isHermitian _)
      have hemb := weighted_sl_canonical_embedding (P := Pm s + Pp s) Matrix.PosDef.one (w s) (w' s) (-((Pm s + Pp s) *ᵥ w s))
      have hH_sum : Hm s + Hp s = Matrix.fromBlocks (Pm s + Pp s) 0 0 1⁻¹ := by
        dsimp only [Hm, Hp]; rw [Matrix.fromBlocks_add, h1inv]; simp
      have hstep := canonical_primal_split_dsp_deriv (J := J) (Λm := ΛM)
        (Hm := Hm) (Hp := Hp) (Hm' := Hm') (Hp' := Hp') (y := y) (y' := y') (ω := ω) (τ := τ)
        hemb.1
        (by dsimp only [Hm]; rw [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose,
              Matrix.conjTranspose_zero, hPm_h.eq, Matrix.conjTranspose_one])
        (by dsimp only [Hp]; rw [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose,
              Matrix.conjTranspose_zero, hPp_h.eq])
        (fun i j => by cases i <;> cases j <;> simp [Hm, Hm', hPm_d, hasDerivAt_const])
        (fun i j => by cases i <;> cases j <;> simp [Hp, Hp', hPp_d, hasDerivAt_const])
        (fun i => by cases i with | inl k => exact hw_d k | inr k => exact hw'_d k)
        (by rw [hH_sum]; simpa [Matrix.one_mulVec] using hemb.2.1.mpr rfl)
        hω_pos hω_d hτ_nn
        (by
          have heq : -(Hm' s) = Matrix.fromBlocks (-(Pm' s)) 0 0 0 := by
            dsimp only [Hm']; rw [Matrix.fromBlocks_neg]; simp
          rw [heq]
          have hPmn : (-(Pm' s)).PosSemidef := by
            dsimp only [Pm']; rw [neg_neg]
            exact (((posSemidef_smul_real (by positivity) hΓp).add
              (posSemidef_smul_real (by positivity) hΔ)).add
              (posSemidef_smul_real (by positivity) Matrix.PosSemidef.one)).add
              (posSemidef_smul_real (by positivity) hKm)
          exact fromBlocks_posSemidef_diag hPmn Matrix.PosSemidef.zero)
        (by
          have heq : τ • (Hp s + ΛM) - Hp' s = Matrix.fromBlocks (τ • (Pp s + C * C) - Pp' s) 0 0 0 := by
            dsimp only [Hp, ΛM, Hp']; ext i j; cases i <;> cases j <;> simp
          rw [heq]; exact fromBlocks_posSemidef_diag hGp_bound Matrix.PosSemidef.zero)
        (by
          have heq : Hm s - ΛM = Matrix.fromBlocks (Pm s - C * C) 0 0 1 := by
            dsimp only [Hm, ΛM]; ext i j; cases i <;> cases j <;> simp
          rw [heq]
          have hPmg : (Pm s - C * C).PosSemidef := by
            have h1 : Pm s - C * C = (1 / (s + 1) : ℝ) • Γp + (1 / (s ^ 2 - 1) : ℝ) • Δ +
                (1 / (s ^ 2 - 1) ^ 2 : ℝ) • (1 : Matrix n n ℂ) + (1 / s ^ 2 : ℝ) • Km := by
              dsimp only [Pm]; abel
            rw [h1]
            exact (((posSemidef_smul_real (by positivity) hΓp).add
              (posSemidef_smul_real (by positivity) hΔ)).add
              (posSemidef_smul_real (by positivity) Matrix.PosSemidef.one)).add
              (posSemidef_smul_real (by positivity) hKm)
          exact fromBlocks_posSemidef_diag hPmg Matrix.PosSemidef.one)
      exact ⟨_, hstep.1, hstep.2⟩
    have hanti : AntitoneOn M (Icc t₀ t) :=
      antitoneOn_of_deriv_nonpos (convex_Icc t₀ t)
        (fun s hs => by obtain ⟨_, hd, _⟩ := hM_deriv s hs; exact hd.continuousAt.continuousWithinAt)
        (fun s hs => by obtain ⟨_, hd, _⟩ := hM_deriv s (interior_subset hs); exact hd.differentiableAt.differentiableWithinAt)
        (fun s hs => by obtain ⟨d, hd, hle⟩ := hM_deriv s (interior_subset hs); rw [hd.deriv]; exact hle)
    have hmono := hanti ⟨le_rfl, hge⟩ ⟨hge, le_rfl⟩ hge
    have h1inv : ((1 : Matrix n n ℂ))⁻¹ = 1 := Matrix.inv_eq_left_inv (Matrix.one_mul 1)
    have hEt : sdspQuadFormRe (Hm t + Hp t) (y t) =
        sdspQuadFormRe (Pm t + Pp t) (w t) + sdspQuadFormRe 1 (w' t) := by
      have h1 := (weighted_sl_canonical_embedding (P := Pm t + Pp t) Matrix.PosDef.one (w t) (w' t) 0).2.2.1
      have hH : Hm t + Hp t = Matrix.fromBlocks (Pm t + Pp t) 0 0 1⁻¹ := by
        dsimp only [Hm, Hp]; rw [Matrix.fromBlocks_add, h1inv]; simp
      rw [hH]; simpa [y, Matrix.one_mulVec] using h1
    have hE0_w : sdspQuadFormRe (Hm t₀ + Hp t₀) (y t₀) =
        sdspQuadFormRe (Pm t₀ + Pp t₀) (w t₀) + sdspQuadFormRe 1 (w' t₀) := by
      have h1 := (weighted_sl_canonical_embedding (P := Pm t₀ + Pp t₀) Matrix.PosDef.one (w t₀) (w' t₀) 0).2.2.1
      have hH : Hm t₀ + Hp t₀ = Matrix.fromBlocks (Pm t₀ + Pp t₀) 0 0 1⁻¹ := by
        dsimp only [Hm, Hp]; rw [Matrix.fromBlocks_add, h1inv]; simp
      rw [hH]; simpa [y, Matrix.one_mulVec] using h1
    dsimp only [M, ω] at hmono
    rw [hEt, hE0_w, div_self (ne_of_gt hα0_pos), one_mul] at hmono
    have hαt_pos : 0 < matHeunAlpha βΓ βK t := matHeunAlpha_pos hβΓ hβK hσ ht
    have hPt_lb : ((Pm t + Pp t) - (matHeunAlpha βΓ βK t * cmin ^ 2) • (1 : Matrix n n ℂ)).PosSemidef := by
      have henv := (matrix_heun_envelope_loewner_ineq hβΓ hβK hσ ht hΓm_ub hKp_ub).1
      have hPmg : (Pm t - C * C).PosSemidef := by
        have h1 : Pm t - C * C = (1 / (t + 1) : ℝ) • Γp + (1 / (t ^ 2 - 1) : ℝ) • Δ +
            (1 / (t ^ 2 - 1) ^ 2 : ℝ) • (1 : Matrix n n ℂ) + (1 / t ^ 2 : ℝ) • Km := by
          dsimp only [Pm]; abel
        rw [h1]
        exact (((posSemidef_smul_real (by positivity) hΓp).add
          (posSemidef_smul_real (by positivity) hΔ)).add
          (posSemidef_smul_real (by positivity) Matrix.PosSemidef.one)).add
          (posSemidef_smul_real (by positivity) hKm)
      have heq : (Pm t + Pp t) - (matHeunAlpha βΓ βK t * cmin ^ 2) • (1 : Matrix n n ℂ) =
          (Pm t - C * C) +
          ((C * C - (1 / (t + 1) : ℝ) • Γm - (1 / t ^ 2 : ℝ) • Kp) - matHeunAlpha βΓ βK t • (C * C)) +
          matHeunAlpha βΓ βK t • (C * C - (cmin ^ 2) • (1 : Matrix n n ℂ)) := by
        dsimp only [Pp]; rw [smul_sub, smul_smul]; abel
      rw [heq]
      exact (hPmg.add henv).add (posSemidef_smul_real (le_of_lt hαt_pos) hC_lb)
    have hamp := matrix_sdsp_amplitude_bound_primal hαt_pos hα0_pos hcmin hPt_lb hmono
    have hmatch := matrix_Q0_eigenbasis_matching hQ0_pd ht₀ hqmax (Ψ t₀) (Ψ' t₀)
    have hmatch_le : sdspQuadFormRe (Pm t₀ + Pp t₀) (w t₀) + sdspQuadFormRe 1 (w' t₀) ≤
        heunLmax (t₀ ^ 2 - 1) qmax * sdspQuadFormRe 1 (Ψ 1) := by
      rw [hP_sum t₀ ht₀]
      have hL_nn : 0 ≤ heunLmax (t₀ ^ 2 - 1) qmax := by
        obtain ⟨i₀⟩ := hnonempty
        have hqi : 0 < hQ0_pd.isHermitian.eigenvalues i₀ := hQ0_pd.eigenvalues_pos i₀
        have hq_pos : 0 < qmax := lt_of_lt_of_le hqi (hqmax i₀)
        unfold heunLmax
        have : 0 ≤ Real.sqrt ((1 + 2 / (t₀ ^ 2 - 1)) ^ 2 + 4 * (1 + 1 / (t₀ ^ 2 - 1)) * qmax) :=
          Real.sqrt_nonneg _
        have : 0 < 1 + 2 / (t₀ ^ 2 - 1) := by positivity
        linarith
      exact le_trans hmatch (mul_le_mul_of_nonneg_left (hE0 t₀ ht₀) hL_nn)
    have hw_sq : sdspQuadFormRe 1 (w t) = (t ^ 2 - 1) * sdspQuadFormRe 1 (Ψ t) := by
      dsimp only [w]
      unfold sdspQuadFormRe
      have hstep : star ((Real.sqrt (t ^ 2 - 1) : ℝ) • Ψ t) ⬝ᵥ
          (1 : Matrix n n ℂ) *ᵥ ((Real.sqrt (t ^ 2 - 1) : ℝ) • Ψ t) =
          ((t ^ 2 - 1 : ℝ) : ℂ) * (star (Ψ t) ⬝ᵥ (1 : Matrix n n ℂ) *ᵥ Ψ t) := by
        rw [star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul]
        simp only [Complex.real_smul, star_trivial]
        have hsq : ((Real.sqrt (t ^ 2 - 1) : ℝ) : ℂ) * ((Real.sqrt (t ^ 2 - 1) : ℝ) : ℂ) =
            ((t ^ 2 - 1 : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt hut_pos)]
        linear_combination (star (Ψ t) ⬝ᵥ (1 : Matrix n n ℂ) *ᵥ Ψ t) * hsq
      rw [hstep, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
    have hcomb := le_trans hamp (div_le_div_of_nonneg_right hmatch_le (by positivity))
    rw [hw_sq] at hcomb
    have hdiv := div_le_div_of_nonneg_right hcomb (le_of_lt hut_pos)
    have hlhs : (t ^ 2 - 1) * sdspQuadFormRe 1 (Ψ t) / (t ^ 2 - 1) = sdspQuadFormRe 1 (Ψ t) :=
      mul_div_cancel_left₀ _ (ne_of_gt hut_pos)
    have hrhs : heunLmax (t₀ ^ 2 - 1) qmax * sdspQuadFormRe 1 (Ψ 1) /
        (matHeunAlpha βΓ βK t₀ * cmin ^ 2) / (t ^ 2 - 1) =
        (heunLmax (t₀ ^ 2 - 1) qmax / (matHeunAlpha βΓ βK t₀ * cmin ^ 2)) / (t ^ 2 - 1) *
          sdspQuadFormRe 1 (Ψ 1) := by ring
    linarith




end MatrixConfluentHeunDecay

/-! ## Concrete Non-Vacuity Witness -/

/-- **Witness (End-to-End `C²` Matrix Confluent Heun Exterior Decay on `Ψ ≡ 0`):**
Certifies `matrix_heun_sdsp_exterior_decay_c2` for `C = 2 I₂, X = 0, Γ = 0, K = 0, t₀ = 2, t = 3`. -/
example :
    sdspQuadFormRe (1 : Matrix (Fin 2) (Fin 2) ℂ) (fun _ => 0) ≤
      (heunLmax ((2 : ℝ) ^ 2 - 1) 16 / (matHeunAlpha 0 0 2 * (2 : ℝ) ^ 2)) / ((3 : ℝ) ^ 2 - 1) *
        sdspQuadFormRe (1 : Matrix (Fin 2) (Fin 2) ℂ) (fun _ => 0) := by
  have hsol : SolvesMatrixConfluentHeunODE
      ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 0 (0 - 0) (0 - 0) (fun _ _ => 0) := by
    refine ⟨fun _ => contDiffOn_const, fun t _ => ?_⟩
    ext i
    simp [Matrix.mulVec, dotProduct]
  have hC2 : ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Complex.real_smul] <;> norm_num
  have hClb : (((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) -
      (2 ^ 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).PosSemidef := by
    rw [hC2]; norm_num [Matrix.PosSemidef.zero]
  have hΔ : (((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) +
      (0 - 0) - 0 + (0 - 0)).PosSemidef := by
    rw [hC2]; simpa using posSemidef_smul_real (by norm_num : (0 : ℝ) ≤ 4) (Matrix.PosSemidef.one (n := Fin 2) (R := ℂ))
  exact matrix_heun_sdsp_exterior_decay_c2 (n := Fin 2)
    (C := (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) (X := 0) (Γp := 0) (Γm := 0) (Kp := 0) (Km := 0)
    (cmin := 2) (βΓ := 0) (βK := 0) (t₀ := 2) (qmax := 16) (t := 3) (Ψ := fun _ _ => 0)
    (by norm_num) hClb le_rfl le_rfl (by norm_num) hΔ Matrix.PosSemidef.zero Matrix.PosSemidef.zero
    Matrix.PosSemidef.zero (by simp [Matrix.PosSemidef.zero]) (by simp [Matrix.PosSemidef.zero])
    (by norm_num) (by norm_num) hsol (by
      have hQ : matHeunQ ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 0 (0 - 0) (0 - 0) 2 =
          (16 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        unfold matHeunQ; rw [hC2]; ext r c; fin_cases r <;> fin_cases c <;> simp [Complex.real_smul] <;> norm_num
      rw [hQ, sub_self]; exact Matrix.PosSemidef.zero)

end SplitDualSoninPolya
