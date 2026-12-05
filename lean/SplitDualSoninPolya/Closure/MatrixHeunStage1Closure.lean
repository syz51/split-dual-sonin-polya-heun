/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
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
import SplitDualSoninPolya.Foundations.JacobiDetDeriv
import SplitDualSoninPolya.Closure.ScalarConfluentHeunClosure
import SplitDualSoninPolya.Closure.MatrixCanonicalClosure

import SplitDualSoninPolya.Defs
/-!
# End-to-End C² Closure for Matrix Confluent Heun Stage 1 (Theorem 16(1)–(2))

Proves the zero-commutativity Matrix Confluent Heun Stage-1 regularity and Lyapunov foundation
directly from `SolvesMatrixConfluentHeunODE` (`ContDiffOn ℝ 2` on `[1, ∞)`):

1. `psd_mul_inv_mul_le_self`: Schur-complement matrix dominance `0 ⪯ Δ ⪯ Q, Q ≻ 0 ⟹ Δ Q⁻¹ Δ ⪯ Δ`.
2. `matHeun_Q_and_Qderiv_props`: Admissibility lower bounds `Q(t) ⪰ Δ + (t - 1)² C²`, `Q(t) ≻ 0`,
   and `Q'(t) ⪰ 0` for all `t > 1`.
3. `matrix_heun_frobenius_E0_limit`: Unified three-regime Frobenius limit
   `lim_{t → 1⁺} E₀(t) = ‖Ψ(1)‖²` with zero commutativity across bulk, simple TP, and anisotropic
   double TP.
4. `matrix_heun_stage1_E0_le`: Stage-1 Lyapunov monotonicity `E₀(x) ≤ ‖Ψ(1)‖²` on `(1, ∞)` via
   `hasDerivAt_matrix_inv_of_posDef`.

Stage-2 Matrix Confluent Heun exterior decay (`matrix_heun_sdsp_exterior_decay_c2`) lives in
`MatrixHeunDecayClosure.lean`, and Matrix Schrödinger Jost bounds live in
`MatrixSchrodingerClosure.lean`.
-/

set_option autoImplicit false

open scoped Matrix BigOperators ComplexOrder
open Set Filter Topology Matrix

namespace SplitDualSoninPolya

section MatrixConfluentHeun

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Complex `ContDiffOn ℝ 2` derivative extraction on `Set.Ici a` (entrywise). -/
lemma contDiffOn_Ici_two_complex {a : ℝ} {f : ℝ → ℂ} (hf : ContDiffOn ℝ 2 f (Set.Ici a)) :
    let f' : ℝ → ℂ := derivWithin f (Set.Ici a)
    let f'' : ℝ → ℂ := derivWithin f' (Set.Ici a)
    ContinuousOn f (Set.Ici a) ∧
    ContinuousOn f' (Set.Ici a) ∧
    HasDerivWithinAt f (f' a) (Set.Ici a) a ∧
    HasDerivWithinAt f' (f'' a) (Set.Ici a) a ∧
    (∀ t : ℝ, a < t → HasDerivAt f (f' t) t ∧ HasDerivAt f' (f'' t) t) := by
  intro f' f''
  have hdiff1 : DifferentiableOn ℝ f (Set.Ici a) := hf.differentiableOn (by norm_num)
  have hc1 : ContDiffOn ℝ 1 f' (Set.Ici a) := hf.derivWithin (uniqueDiffOn_Ici a) (by norm_num)
  have hdiff2 : DifferentiableOn ℝ f' (Set.Ici a) := hc1.differentiableOn (by norm_num)
  refine ⟨hf.continuousOn, hc1.continuousOn,
    (hdiff1 a (Set.mem_Ici.mpr le_rfl)).hasDerivWithinAt,
    (hdiff2 a (Set.mem_Ici.mpr le_rfl)).hasDerivWithinAt, ?_⟩
  intro t ht
  have hmem : Set.Ici a ∈ 𝓝 t := Ici_mem_nhds ht
  exact ⟨((hdiff1 t (le_of_lt ht)).hasDerivWithinAt).hasDerivAt hmem,
    ((hdiff2 t (le_of_lt ht)).hasDerivWithinAt).hasDerivAt hmem⟩

/-- **Schur-Complement Dominance (`0 ⪯ Δ ⪯ Q, Q ≻ 0 ⟹ Δ Q⁻¹ Δ ⪯ Δ`):**
Key 10-line lemma enabling the unified zero-commutativity Matrix Frobenius limit across all
three turning-point regimes simultaneously. -/
theorem psd_mul_inv_mul_le_self {Δ Q : Matrix n n ℂ}
    (hΔ : Δ.PosSemidef) (hQ : Q.PosDef) (hle : (Q - Δ).PosSemidef) :
    (Δ - Δ * Q⁻¹ * Δ).PosSemidef := by
  set S := posDefSqrt hQ
  set K := posDefInvSqrt hQ
  have hSh : Sᴴ = S := (posDefSqrt_isHermitian hQ).eq
  have hKh : Kᴴ = K := (posDefInvSqrt_isHermitian hQ).eq
  set B : Matrix n n ℂ := K * Δ * K
  have hB_psd : B.PosSemidef := by
    have : B = Kᴴ * Δ * K := by rw [hKh]
    rw [this]; exact hΔ.conjTranspose_mul_mul_same K
  have h1mB : ((1 : Matrix n n ℂ) - B).PosSemidef := by
    have h1 : (1 : Matrix n n ℂ) - B = Kᴴ * (Q - Δ) * K := by
      rw [hKh, Matrix.mul_sub, Matrix.sub_mul]
      have hKQK : K * Q * K = 1 := by
        rw [← posDefSqrt_mul_self hQ, Matrix.mul_assoc K (S * S) K, Matrix.mul_assoc S S K,
          ← Matrix.mul_assoc K S (S * K),
          posDefInvSqrt_mul_sqrt hQ, Matrix.one_mul, posDefSqrt_mul_invSqrt hQ]
      rw [hKQK]
    rw [h1]; exact hle.conjTranspose_mul_mul_same K
  have hBmB2 : (B - B * B).PosSemidef := by
    set U := hB_psd.isHermitian.eigenvectorUnitary
    set μ : n → ℝ := hB_psd.isHermitian.eigenvalues
    have hμ_le1 : ∀ i : n, μ i ≤ 1 := by
      intro i
      have hv : star (hB_psd.isHermitian.eigenvectorBasis i) ⬝ᵥ
          ((1 : Matrix n n ℂ) - B) *ᵥ (hB_psd.isHermitian.eigenvectorBasis i) ≥ 0 :=
        (Matrix.posSemidef_iff_dotProduct_mulVec.mp h1mB).2 _
      have hev : B *ᵥ (hB_psd.isHermitian.eigenvectorBasis i) =
          (μ i : ℂ) • (hB_psd.isHermitian.eigenvectorBasis i) :=
        hB_psd.isHermitian.mulVec_eigenvectorBasis i
      have hnorm : star (hB_psd.isHermitian.eigenvectorBasis i) ⬝ᵥ
          (hB_psd.isHermitian.eigenvectorBasis i) = 1 := by
        have h1 := hB_psd.isHermitian.eigenvectorBasis.orthonormal.1 i
        rw [EuclideanSpace.norm_eq] at h1
        have hsq : ∑ j : n, ‖hB_psd.isHermitian.eigenvectorBasis i j‖ ^ 2 = 1 := by
          have := congrArg (· ^ 2) h1
          rwa [Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _), one_pow] at this
        have hdot : star (hB_psd.isHermitian.eigenvectorBasis i) ⬝ᵥ
            (hB_psd.isHermitian.eigenvectorBasis i) =
            ((∑ j : n, ‖hB_psd.isHermitian.eigenvectorBasis i j‖ ^ 2 : ℝ) : ℂ) := by
          simp only [dotProduct, Pi.star_apply, star_mul_self_eq_norm_sq, Complex.ofReal_sum]
        rw [hdot, hsq, Complex.ofReal_one]
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, hev, dotProduct_sub, dotProduct_smul, hnorm,
        smul_eq_mul, mul_one, ge_iff_le, sub_nonneg] at hv
      exact (Complex.le_def.mp hv).1
    have hdiag : (Matrix.diagonal (fun i : n => ((μ i - μ i ^ 2 : ℝ) : ℂ))).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro i
      rw [Complex.zero_le_real]
      have hnn := hB_psd.eigenvalues_nonneg i
      nlinarith [hμ_le1 i]
    have hconj : (Unitary.conjStarAlgAut ℂ _ U
        (Matrix.diagonal (fun i : n => ((μ i - μ i ^ 2 : ℝ) : ℂ)))).PosSemidef := by
      rw [Unitary.conjStarAlgAut_apply]; exact hdiag.mul_mul_conjTranspose_same _
    have heq : Unitary.conjStarAlgAut ℂ _ U
        (Matrix.diagonal (fun i : n => ((μ i - μ i ^ 2 : ℝ) : ℂ))) = B - B * B := by
      have hsplit : Matrix.diagonal (fun i : n => ((μ i - μ i ^ 2 : ℝ) : ℂ)) =
          Matrix.diagonal (RCLike.ofReal ∘ μ) -
            Matrix.diagonal (RCLike.ofReal ∘ μ) * Matrix.diagonal (RCLike.ofReal ∘ μ) := by
        ext i j
        by_cases hij : i = j
        · subst hij; simp [sq, Complex.ofReal_sub, Complex.ofReal_mul]
        · simp [hij, Matrix.diagonal_mul_diagonal]
      rw [hsplit, map_sub, map_mul, ← hB_psd.isHermitian.spectral_theorem]
    rwa [heq] at hconj
  have hcong := hBmB2.conjTranspose_mul_mul_same S
  have heq : Sᴴ * (B - B * B) * S = Δ - Δ * Q⁻¹ * Δ := by
    rw [hSh, Matrix.mul_sub, Matrix.sub_mul]
    have hSBS : S * B * S = Δ := by
      dsimp only [B]
      calc S * (K * Δ * K) * S = (S * K) * Δ * (K * S) := by simp [Matrix.mul_assoc]
        _ = 1 * Δ * 1 := by rw [posDefSqrt_mul_invSqrt hQ, posDefInvSqrt_mul_sqrt hQ]
        _ = Δ := by simp
    have hSB2S : S * (B * B) * S = Δ * Q⁻¹ * Δ := by
      dsimp only [B]
      calc S * (K * Δ * K * (K * Δ * K)) * S
          = (S * K) * Δ * (K * K) * Δ * (K * S) := by simp [Matrix.mul_assoc]
        _ = 1 * Δ * Q⁻¹ * Δ * 1 := by
            rw [posDefSqrt_mul_invSqrt hQ, posDefInvSqrt_mul_sqrt hQ, posDefInvSqrt_mul_self hQ]
        _ = Δ * Q⁻¹ * Δ := by simp [Matrix.mul_assoc]
    rw [hSBS, hSB2S]
  rwa [heq] at hcong

/-- Loewner inversion reversal for `0 ≺ (a • I) ⪯ Q`: `(a⁻¹ • I - Q⁻¹).PosSemidef`. -/
lemma inv_le_inv_smul_one_of_le {Q : Matrix n n ℂ} {a : ℝ}
    (ha : 0 < a) (hQ : Q.PosDef) (hle : (Q - a • (1 : Matrix n n ℂ)).PosSemidef) :
    (a⁻¹ • (1 : Matrix n n ℂ) - Q⁻¹).PosSemidef := by
  set K := posDefInvSqrt hQ
  have hKh : Kᴴ = K := (posDefInvSqrt_isHermitian hQ).eq
  have hcong := hle.conjTranspose_mul_mul_same K
  have heq : Kᴴ * (Q - a • (1 : Matrix n n ℂ)) * K = (1 : Matrix n n ℂ) - a • Q⁻¹ := by
    rw [hKh, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      posDefInvSqrt_mul_self hQ]
    have hKQK : K * Q * K = 1 := by
      set S := posDefSqrt hQ
      rw [← posDefSqrt_mul_self hQ, Matrix.mul_assoc K (S * S) K, Matrix.mul_assoc S S K,
        ← Matrix.mul_assoc K S (S * K),
        posDefInvSqrt_mul_sqrt hQ, Matrix.one_mul, posDefSqrt_mul_invSqrt hQ]
    rw [hKQK]
  rw [heq] at hcong
  have hsm := posSemidef_smul_real (inv_nonneg.mpr (le_of_lt ha)) hcong
  have hrew : a⁻¹ • ((1 : Matrix n n ℂ) - a • Q⁻¹) = a⁻¹ • (1 : Matrix n n ℂ) - Q⁻¹ := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ (ne_of_gt ha), one_smul]
  rwa [hrew] at hsm

omit [DecidableEq n] in
/-- Quadratic triangle bound `(a + b)ᴴ M (a + b) ≤ 2 aᴴ M a + 2 bᴴ M b` for `M.PosSemidef`. -/
lemma quadFormRe_add_le_two {M : Matrix n n ℂ} (hM : M.PosSemidef) (a b : n → ℂ) :
    sdspQuadFormRe M (a + b) ≤ 2 * sdspQuadFormRe M a + 2 * sdspQuadFormRe M b := by
  have hnn : 0 ≤ sdspQuadFormRe M (a - b) := quadFormRe_nonneg hM (a - b)
  have hpar : sdspQuadFormRe M (a + b) + sdspQuadFormRe M (a - b) =
      2 * sdspQuadFormRe M a + 2 * sdspQuadFormRe M b := by
    unfold sdspQuadFormRe
    have h1 : star (a + b) ⬝ᵥ M *ᵥ (a + b) + star (a - b) ⬝ᵥ M *ᵥ (a - b) =
        2 * (star a ⬝ᵥ M *ᵥ a) + 2 * (star b ⬝ᵥ M *ᵥ b) := by
      simp only [star_add, star_sub, Matrix.mulVec_add, Matrix.mulVec_sub,
        add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub]
      ring
    have hre := congrArg Complex.re h1
    simpa [Complex.add_re, Complex.mul_re] using hre
  linarith

/-- Matrix Confluent Heun admissibility lower bounds on `Q(t)` and `Q'(t)` for `t > 1`:
under `C ≻ 0` (`C^2 ⪰ cmin^2 I`), `Δ = C^2 + Γ - X + K ⪰ 0`, `Γ = Γ₊ - Γ₋`, `K = K₊ - K₋`
with `Γ₊, Γ₋, K₊, K₋ ⪰ 0`, `Γ₋ ⪯ 2 β_Γ C^2`, `K₊ ⪯ β_K C^2`, `1 - β_Γ - β_K ≥ 0`:
1. `Q(t) ⪰ Δ + (t - 1)^2 C^2` and `Q(t).PosDef`;
2. `Q'(t).PosSemidef` and `(2 t Q(t) + (t^2 - 1) Q'(t)).PosSemidef`. -/
lemma matHeun_Q_and_Qderiv_props
    {C X Γp Γm Kp Km : Matrix n n ℂ} {cmin βΓ βK t : ℝ}
    (hcmin : 0 < cmin) (hC_lb : (C * C - (cmin ^ 2) • (1 : Matrix n n ℂ)).PosSemidef)
    (_hβΓ : 0 ≤ βΓ) (_hβK : 0 ≤ βK) (hσ : 0 ≤ 1 - βΓ - βK) (ht : 1 < t)
    (hΔ : (C * C + (Γp - Γm) - X + (Kp - Km)).PosSemidef)
    (hΓp : Γp.PosSemidef) (hKp : Kp.PosSemidef) (hKm : Km.PosSemidef)
    (hΓm_ub : ((2 * βΓ) • (C * C) - Γm).PosSemidef)
    (hKp_ub : (βK • (C * C) - Kp).PosSemidef) :
    let Γ := Γp - Γm
    let K := Kp - Km
    let Δ := C * C + Γ - X + K
    (matHeunQ C X Γ K t - (Δ + ((t - 1) ^ 2 : ℝ) • (C * C))).PosSemidef ∧
      (matHeunQ C X Γ K t).PosDef ∧
      (matHeunQDeriv C Γ K t).PosSemidef := by
  intro Γ K Δ
  have ht_pos : 0 < t := by linarith
  have ht_ne : t ≠ 0 := ne_of_gt ht_pos
  have hC2_psd : (C * C).PosSemidef := by
    have h1 := hC_lb.add (posSemidef_smul_real (sq_nonneg cmin) Matrix.PosSemidef.one)
    simpa [sub_add_cancel] using h1
  have hQ'1_psd : ((2 : ℝ) • (C * C) + Γ - (2 : ℝ) • Kp).PosSemidef := by
    have heq : (2 : ℝ) • (C * C) + Γ - (2 : ℝ) • Kp =
        (2 * (1 - βΓ - βK)) • (C * C) + ((2 * βΓ) • (C * C) - Γm) +
          (2 : ℝ) • (βK • (C * C) - Kp) + Γp := by
      dsimp only [Γ]; ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
      push_cast; ring
    rw [heq]
    exact (((posSemidef_smul_real (by linarith) hC2_psd).add hΓm_ub).add
      (posSemidef_smul_real (by norm_num) hKp_ub)).add hΓp
  have hQ_sub : (matHeunQ C X Γ K t - (Δ + ((t - 1) ^ 2 : ℝ) • (C * C))).PosSemidef := by
    have heq : matHeunQ C X Γ K t - (Δ + ((t - 1) ^ 2 : ℝ) • (C * C)) =
        (t - 1) • ((2 : ℝ) • (C * C) + Γ - (2 : ℝ) • Kp) +
          ((t - 1) ^ 2 * (2 * t + 1) / t ^ 2) • Kp + (1 - 1 / t ^ 2) • Km := by
      dsimp only [matHeunQ, Δ, Γ, K]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
      have ht_c : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_ne
      push_cast; field_simp [ht_c]; ring
    rw [heq]
    have h1 : 0 ≤ t - 1 := by linarith
    have h2 : 0 ≤ (t - 1) ^ 2 * (2 * t + 1) / t ^ 2 := by positivity
    have h3 : 0 ≤ 1 - 1 / t ^ 2 := by
      rw [sub_nonneg, div_le_one (sq_pos_of_pos ht_pos)]; nlinarith
    exact ((posSemidef_smul_real h1 hQ'1_psd).add (posSemidef_smul_real h2 hKp)).add
      (posSemidef_smul_real h3 hKm)
  have hC2_pd : (C * C).PosDef := by
    have hI : ((cmin ^ 2) • (1 : Matrix n n ℂ)).PosDef :=
      Matrix.PosDef.smul Matrix.PosDef.one (sq_pos_of_pos hcmin)
    have heq : C * C = (cmin ^ 2) • (1 : Matrix n n ℂ) + (C * C - (cmin ^ 2) • (1 : Matrix n n ℂ)) := by
      abel
    rw [heq]; exact hI.add_posSemidef hC_lb
  have hQ_pd : (matHeunQ C X Γ K t).PosDef := by
    have hbase : (Δ + ((t - 1) ^ 2 : ℝ) • (C * C)).PosDef := by
      rw [add_comm]
      exact (hC2_pd.smul (sq_pos_of_pos (by linarith : 0 < t - 1))).add_posSemidef hΔ
    have heq : matHeunQ C X Γ K t =
        (Δ + ((t - 1) ^ 2 : ℝ) • (C * C)) + (matHeunQ C X Γ K t - (Δ + ((t - 1) ^ 2 : ℝ) • (C * C))) := by
      abel
    rw [heq]; exact hbase.add_posSemidef hQ_sub
  have hQ'_psd : (matHeunQDeriv C Γ K t).PosSemidef := by
    have heq : matHeunQDeriv C Γ K t =
        (2 * t - 2) • (C * C) + ((2 : ℝ) • (C * C) + Γ - (2 : ℝ) • Kp) +
          (2 - 2 / t ^ 3) • Kp + (2 / t ^ 3) • Km := by
      dsimp only [matHeunQDeriv, Γ, K]; ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
      have ht_c : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_ne
      push_cast; field_simp [ht_c]; ring
    rw [heq]
    have h1 : 0 ≤ 2 * t - 2 := by linarith
    have h2 : 0 ≤ 2 - 2 / t ^ 3 := by
      have ht3 : 1 ≤ t ^ 3 := by nlinarith [sq_nonneg (t - 1)]
      rw [sub_nonneg, div_le_iff₀ (pow_pos ht_pos 3)]; linarith
    have h3 : 0 ≤ 2 / t ^ 3 := by positivity
    exact (((posSemidef_smul_real h1 hC2_psd).add hQ'1_psd).add
      (posSemidef_smul_real h2 hKp)).add (posSemidef_smul_real h3 hKm)
  exact ⟨hQ_sub, hQ_pd, hQ'_psd⟩

private lemma tendsto_sum_real {α : Type*} {ι : Type*} [DecidableEq ι] {l : Filter α}
    (s : Finset ι) {f : ι → α → ℝ} {a : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x => ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- **Unified Three-Regime Matrix Frobenius Limit (`E₀(1⁺) = ‖Ψ(1)‖²`):**
Proves `lim_{t → 1⁺} (‖Ψ(t)‖² + (t^2 - 1) Re(Ψ'(t)ᴴ Q(t)⁻¹ Ψ'(t))) = ‖Ψ(1)‖²` simultaneously
across bulk, simple TP, and anisotropic double TP with ZERO commutativity. -/
theorem matrix_heun_frobenius_E0_limit
    {C X Γp Γm Kp Km : Matrix n n ℂ} {cmin βΓ βK : ℝ} {Ψ : ℝ → n → ℂ}
    (hcmin : 0 < cmin) (hC_lb : (C * C - (cmin ^ 2) • (1 : Matrix n n ℂ)).PosSemidef)
    (hβΓ : 0 ≤ βΓ) (hβK : 0 ≤ βK) (hσ : 0 ≤ 1 - βΓ - βK)
    (hΔ : (C * C + (Γp - Γm) - X + (Kp - Km)).PosSemidef)
    (hΓp : Γp.PosSemidef) (hKp : Kp.PosSemidef) (hKm : Km.PosSemidef)
    (hΓm_ub : ((2 * βΓ) • (C * C) - Γm).PosSemidef)
    (hKp_ub : (βK • (C * C) - Kp).PosSemidef)
    (hsol : SolvesMatrixConfluentHeunODE C X (Γp - Γm) (Kp - Km) Ψ) :
    let Ψ' : ℝ → n → ℂ := fun s i => derivWithin (fun u => Ψ u i) (Set.Ici 1) s
    Tendsto (fun t : ℝ => sdspQuadFormRe 1 (Ψ t) +
        (t ^ 2 - 1) * sdspQuadFormRe (matHeunQ C X (Γp - Γm) (Kp - Km) t)⁻¹ (Ψ' t))
      (𝓝[>] (1 : ℝ)) (𝓝 (sdspQuadFormRe 1 (Ψ 1))) := by
  intro Ψ'
  set Γ := Γp - Γm
  set K := Kp - Km
  set Δ := C * C + Γ - X + K
  have hQ1 : matHeunQ C X Γ K 1 = Δ := by
    dsimp only [matHeunQ, Δ]; simp
  have hreg : (2 : ℝ) • Ψ' 1 + Δ *ᵥ Ψ 1 = 0 := by
    have h1 := hsol.2 1 (Set.mem_Ici.mpr le_rfl)
    rw [hQ1] at h1
    simpa using h1
  have hΨ'1_eq : Ψ' 1 = (-(1 / 2 : ℝ)) • (Δ *ᵥ Ψ 1) := by
    ext i
    have hi := congrFun hreg i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, Complex.real_smul] at hi ⊢
    push_cast at hi ⊢
    linear_combination hi / 2
  have hsub_nhds : 𝓝[>] (1 : ℝ) ≤ 𝓝[Set.Ici 1] 1 := nhdsWithin_mono 1 Ioi_subset_Ici_self
  have hΨ_lim : ∀ i : n, Tendsto (fun t => Ψ t i) (𝓝[>] (1 : ℝ)) (𝓝 (Ψ 1 i)) := fun i =>
    ((contDiffOn_Ici_two_complex (hsol.1 i)).1 1 (Set.mem_Ici.mpr le_rfl)).mono_left hsub_nhds
  have hΨ'_lim : ∀ i : n, Tendsto (fun t => Ψ' t i) (𝓝[>] (1 : ℝ)) (𝓝 (Ψ' 1 i)) := fun i =>
    ((contDiffOn_Ici_two_complex (hsol.1 i)).2.1 1 (Set.mem_Ici.mpr le_rfl)).mono_left hsub_nhds
  have hnorm_lim : Tendsto (fun t => sdspQuadFormRe 1 (Ψ t)) (𝓝[>] (1 : ℝ)) (𝓝 (sdspQuadFormRe 1 (Ψ 1))) := by
    have heq : ∀ t : ℝ, sdspQuadFormRe 1 (Ψ t) = ∑ i : n, ‖Ψ t i‖ ^ 2 := fun t => by
      unfold sdspQuadFormRe
      simp only [Matrix.one_mulVec, dotProduct, Complex.re_sum, Pi.star_apply,
        star_mul_self_eq_norm_sq, Complex.ofReal_re]
    simp_rw [heq]
    exact tendsto_sum_real Finset.univ fun i _ => ((hΨ_lim i).norm).pow 2
  -- Show the remainder `(t^2 - 1) Re(Ψ'(t)ᴴ Q(t)⁻¹ Ψ'(t)) → 0` via squeeze theorem
  let rem : ℝ → ℝ := fun t => (t ^ 2 - 1) * sdspQuadFormRe (matHeunQ C X Γ K t)⁻¹ (Ψ' t)
  let r : ℝ → n → ℂ := fun t => Ψ' t - Ψ' 1
  let upper : ℝ → ℝ := fun t =>
    ((t ^ 2 - 1) / 2) * sdspQuadFormRe Δ (Ψ 1) +
      (2 * (t + 1) / cmin ^ 2) * (∑ i : n, ‖r t i / ((t - 1 : ℝ) : ℂ)‖ * ‖r t i‖)
  have hupper_lim : Tendsto upper (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    have hid : Tendsto (fun t : ℝ => t) (𝓝[>] (1 : ℝ)) (𝓝 1) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have ht1 : Tendsto (fun t : ℝ => ((t ^ 2 - 1) / 2) * sdspQuadFormRe Δ (Ψ 1)) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
      have h := (((hid.pow 2).sub_const 1).div_const 2).mul_const (sdspQuadFormRe Δ (Ψ 1))
      simpa using h
    have hsum_lim : Tendsto (fun t : ℝ => ∑ i : n, ‖r t i / ((t - 1 : ℝ) : ℂ)‖ * ‖r t i‖) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
      have h0 : (0 : ℝ) = ∑ _i : n, (0 : ℝ) := by simp
      rw [h0]
      refine tendsto_sum_real Finset.univ fun i _ => ?_
      have hhd := (contDiffOn_Ici_two_complex (hsol.1 i)).2.2.2.1
      have hslope : Tendsto (fun t : ℝ => r t i / ((t - 1 : ℝ) : ℂ)) (𝓝[>] (1 : ℝ))
          (𝓝 (derivWithin (fun u => Ψ' u i) (Set.Ici 1) 1)) := by
        have hs := (hasDerivWithinAt_iff_tendsto_slope.mp hhd).mono_left
          (nhdsWithin_mono (1 : ℝ) (fun x (hx : x ∈ Set.Ioi (1 : ℝ)) =>
            ⟨Set.mem_Ici.mpr (le_of_lt (Set.mem_Ioi.mp hx)),
             Set.mem_compl_singleton_iff.mpr (ne_of_gt (Set.mem_Ioi.mp hx))⟩))
        refine hs.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        dsimp only [r, slope, vsub_eq_sub, Pi.sub_apply]
        rw [Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul]
      have hr0 : Tendsto (fun t : ℝ => r t i) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
        simpa [r] using (hΨ'_lim i).sub_const (Ψ' 1 i)
      simpa using hslope.norm.mul hr0.norm
    have hfac : Tendsto (fun t : ℝ => 2 * (t + 1) / cmin ^ 2) (𝓝[>] (1 : ℝ)) (𝓝 (2 * (1 + 1) / cmin ^ 2)) :=
      ((hid.add_const 1).const_mul 2).div_const (cmin ^ 2)
    have ht2 : Tendsto (fun t : ℝ => (2 * (t + 1) / cmin ^ 2) *
        (∑ i : n, ‖r t i / ((t - 1 : ℝ) : ℂ)‖ * ‖r t i‖)) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
      simpa using hfac.mul hsum_lim
    simpa [upper] using ht1.add ht2
  have hrem_lim : Tendsto rem (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht1 : 1 < t := Set.mem_Ioi.mp ht
      have hQ := (matHeun_Q_and_Qderiv_props hcmin hC_lb hβΓ hβK hσ ht1 hΔ hΓp hKp hKm hΓm_ub hKp_ub).2.1
      have hQinv : (matHeunQ C X Γ K t)⁻¹.PosSemidef := (Matrix.posDef_inv_iff.mpr hQ).posSemidef
      exact mul_nonneg (by nlinarith) (quadFormRe_nonneg hQinv (Ψ' t))
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht1 : 1 < t := Set.mem_Ioi.mp ht
      have hprops := matHeun_Q_and_Qderiv_props hcmin hC_lb hβΓ hβK hσ ht1 hΔ hΓp hKp hKm hΓm_ub hKp_ub
      have hQ_pd := hprops.2.1
      have hQinv_psd : (matHeunQ C X Γ K t)⁻¹.PosSemidef := (Matrix.posDef_inv_iff.mpr hQ_pd).posSemidef
      have hsplit : Ψ' t = Ψ' 1 + r t := by dsimp only [r]; abel
      have htri : sdspQuadFormRe (matHeunQ C X Γ K t)⁻¹ (Ψ' t) ≤
          2 * sdspQuadFormRe (matHeunQ C X Γ K t)⁻¹ (Ψ' 1) +
            2 * sdspQuadFormRe (matHeunQ C X Γ K t)⁻¹ (r t) := by
        rw [hsplit]; exact quadFormRe_add_le_two hQinv_psd (Ψ' 1) (r t)
      -- Bound 1: Δ Q(t)⁻¹ Δ ⪯ Δ
      have hQ_ge_Δ : (matHeunQ C X Γ K t - Δ).PosSemidef := by
        have hC2_psd : (C * C).PosSemidef := by
          have h1 := hC_lb.add (posSemidef_smul_real (sq_nonneg cmin) Matrix.PosSemidef.one)
          simpa [sub_add_cancel] using h1
        have heq : matHeunQ C X Γ K t - Δ =
            (matHeunQ C X Γ K t - (Δ + ((t - 1) ^ 2 : ℝ) • (C * C))) + ((t - 1) ^ 2 : ℝ) • (C * C) := by
          abel
        rw [heq]; exact hprops.1.add (posSemidef_smul_real (sq_nonneg _) hC2_psd)
      have hschur := psd_mul_inv_mul_le_self hΔ hQ_pd hQ_ge_Δ
      have hb1 : sdspQuadFormRe (matHeunQ C X Γ K t)⁻¹ (Ψ' 1) ≤ (1 / 4) * sdspQuadFormRe Δ (Ψ 1) := by
        have hq := quadFormRe_nonneg hschur (Ψ 1)
        rw [quadFormRe_sub] at hq
        have hrew : sdspQuadFormRe (matHeunQ C X Γ K t)⁻¹ (Ψ' 1) =
            (1 / 4) * sdspQuadFormRe (Δ * (matHeunQ C X Γ K t)⁻¹ * Δ) (Ψ 1) := by
          rw [hΨ'1_eq]
          unfold sdspQuadFormRe
          have hΔh : Δᴴ = Δ := hΔ.isHermitian.eq
          have hstep : star ((-(1 / 2 : ℝ)) • (Δ *ᵥ Ψ 1)) ⬝ᵥ (matHeunQ C X Γ K t)⁻¹ *ᵥ
              ((-(1 / 2 : ℝ)) • (Δ *ᵥ Ψ 1)) =
              ((1 / 4 : ℝ) : ℂ) * (star (Ψ 1) ⬝ᵥ (Δ * (matHeunQ C X Γ K t)⁻¹ * Δ) *ᵥ Ψ 1) := by
            rw [star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
              Matrix.star_mulVec, hΔh, Matrix.mulVec_mulVec, vecMul_dotProduct_mulVec,
              Matrix.mul_assoc]
            simp only [Complex.real_smul, star_trivial]
            push_cast; ring
          rw [hstep, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
          ring
        linarith
      -- Bound 2: Q(t) ⪰ (t - 1)^2 cmin^2 I ⟹ Q(t)⁻¹ ⪯ ((t - 1)^2 cmin^2)⁻¹ I
      have ha_pos : 0 < (t - 1) ^ 2 * cmin ^ 2 := by positivity
      have hQ_ge_a : (matHeunQ C X Γ K t - ((t - 1) ^ 2 * cmin ^ 2) • (1 : Matrix n n ℂ)).PosSemidef := by
        have heq : matHeunQ C X Γ K t - ((t - 1) ^ 2 * cmin ^ 2) • (1 : Matrix n n ℂ) =
            (matHeunQ C X Γ K t - (Δ + ((t - 1) ^ 2 : ℝ) • (C * C))) + Δ +
              ((t - 1) ^ 2 : ℝ) • (C * C - (cmin ^ 2) • (1 : Matrix n n ℂ)) := by
          rw [smul_sub, smul_smul]; abel
        rw [heq]
        exact (hprops.1.add hΔ).add (posSemidef_smul_real (sq_nonneg _) hC_lb)
      have hQinv_ub := inv_le_inv_smul_one_of_le ha_pos hQ_pd hQ_ge_a
      have hb2 : sdspQuadFormRe (matHeunQ C X Γ K t)⁻¹ (r t) ≤
          ((t - 1) ^ 2 * cmin ^ 2)⁻¹ * sdspQuadFormRe 1 (r t) := by
        have hq := quadFormRe_nonneg hQinv_ub (r t)
        rw [quadFormRe_sub, quadFormRe_smul_real] at hq
        linarith
      have hsum_eq : (t ^ 2 - 1) * (((t - 1) ^ 2 * cmin ^ 2)⁻¹ * sdspQuadFormRe 1 (r t)) =
          ((t + 1) / cmin ^ 2) * (∑ i : n, ‖r t i / ((t - 1 : ℝ) : ℂ)‖ * ‖r t i‖) := by
        have htm1_pos : 0 < t - 1 := by linarith
        have h1 : sdspQuadFormRe 1 (r t) = ∑ i : n, ‖r t i‖ ^ 2 := by
          unfold sdspQuadFormRe
          simp only [Matrix.one_mulVec, dotProduct, Complex.re_sum, Pi.star_apply,
            star_mul_self_eq_norm_sq, Complex.ofReal_re]
        have h2 : ∑ i : n, ‖r t i / ((t - 1 : ℝ) : ℂ)‖ * ‖r t i‖ =
            (t - 1)⁻¹ * ∑ i : n, ‖r t i‖ ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (le_of_lt htm1_pos)]
          ring
        rw [h1, h2]
        field_simp [ne_of_gt htm1_pos, ne_of_gt hcmin]
        ring
      have hu_nn : 0 ≤ t ^ 2 - 1 := by nlinarith
      have h1 := mul_le_mul_of_nonneg_left htri hu_nn
      have h2 := mul_le_mul_of_nonneg_left hb1 hu_nn
      have h3 := mul_le_mul_of_nonneg_left hb2 hu_nn
      calc rem t
          ≤ (t ^ 2 - 1) * (2 * sdspQuadFormRe (matHeunQ C X Γ K t)⁻¹ (Ψ' 1) +
              2 * sdspQuadFormRe (matHeunQ C X Γ K t)⁻¹ (r t)) := h1
        _ = 2 * ((t ^ 2 - 1) * sdspQuadFormRe (matHeunQ C X Γ K t)⁻¹ (Ψ' 1)) +
              2 * ((t ^ 2 - 1) * sdspQuadFormRe (matHeunQ C X Γ K t)⁻¹ (r t)) := by ring
        _ ≤ 2 * ((t ^ 2 - 1) * (1 / 4 * sdspQuadFormRe Δ (Ψ 1))) +
              2 * ((t ^ 2 - 1) * (((t - 1) ^ 2 * cmin ^ 2)⁻¹ * sdspQuadFormRe 1 (r t))) := by linarith [h2, h3]
        _ = upper t := by rw [hsum_eq]; dsimp only [upper]; ring
  simpa using hnorm_lim.add hrem_lim

/-- **Matrix Confluent Heun Stage-1 Lyapunov Bound (`E₀(x) ≤ ‖Ψ(1)‖²` for ALL `x > 1`):**
Derived unconditionally from `SolvesMatrixConfluentHeunODE` via `hasDerivAt_matrix_inv_of_posDef`,
`antitoneOn_of_deriv_nonpos`, and `matrix_heun_frobenius_E0_limit`. -/
theorem matrix_heun_stage1_E0_le
    {C X Γp Γm Kp Km : Matrix n n ℂ} {cmin βΓ βK : ℝ} {Ψ : ℝ → n → ℂ}
    (hcmin : 0 < cmin) (hC_lb : (C * C - (cmin ^ 2) • (1 : Matrix n n ℂ)).PosSemidef)
    (hβΓ : 0 ≤ βΓ) (hβK : 0 ≤ βK) (hσ : 0 ≤ 1 - βΓ - βK)
    (hΔ : (C * C + (Γp - Γm) - X + (Kp - Km)).PosSemidef)
    (hΓp : Γp.PosSemidef) (hKp : Kp.PosSemidef) (hKm : Km.PosSemidef)
    (hΓm_ub : ((2 * βΓ) • (C * C) - Γm).PosSemidef)
    (hKp_ub : (βK • (C * C) - Kp).PosSemidef)
    (hsol : SolvesMatrixConfluentHeunODE C X (Γp - Γm) (Kp - Km) Ψ) :
    let Ψ' : ℝ → n → ℂ := fun s i => derivWithin (fun u => Ψ u i) (Set.Ici 1) s
    ∀ x : ℝ, 1 < x →
      sdspQuadFormRe 1 (Ψ x) +
        (x ^ 2 - 1) * sdspQuadFormRe (matHeunQ C X (Γp - Γm) (Kp - Km) x)⁻¹ (Ψ' x) ≤
      sdspQuadFormRe 1 (Ψ 1) := by
  intro Ψ'
  set Γ := Γp - Γm
  set K := Kp - Km
  let W : ℝ → Matrix n n ℂ := fun t => (t ^ 2 - 1 : ℝ) • matHeunQ C X Γ K t
  let W' : ℝ → Matrix n n ℂ := fun t =>
    (2 * t : ℝ) • matHeunQ C X Γ K t + (t ^ 2 - 1 : ℝ) • matHeunQDeriv C Γ K t
  let v : ℝ → n → ℂ := fun t => (t ^ 2 - 1 : ℝ) • Ψ' t
  let E0 : ℝ → ℝ := fun t => sdspQuadFormRe 1 (Ψ t) + sdspQuadFormRe (W t)⁻¹ (v t)
  have hE0_eq : ∀ t : ℝ, 1 < t →
      E0 t = sdspQuadFormRe 1 (Ψ t) + (t ^ 2 - 1) * sdspQuadFormRe (matHeunQ C X Γ K t)⁻¹ (Ψ' t) := by
    intro t ht
    have hu_pos : 0 < t ^ 2 - 1 := by nlinarith
    have hQ := (matHeun_Q_and_Qderiv_props hcmin hC_lb hβΓ hβK hσ ht hΔ hΓp hKp hKm hΓm_ub hKp_ub).2.1
    have hWinv : (W t)⁻¹ = ((t ^ 2 - 1)⁻¹ : ℝ) • (matHeunQ C X Γ K t)⁻¹ := by
      have hmul : (((t ^ 2 - 1)⁻¹ : ℝ) • (matHeunQ C X Γ K t)⁻¹) * W t = 1 := by
        dsimp only [W]
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ (ne_of_gt hu_pos), one_smul,
          Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (ne_of_gt hQ.det_pos))]
      exact Matrix.inv_eq_left_inv hmul
    dsimp only [E0, v]
    rw [hWinv]
    congr 1
    unfold sdspQuadFormRe
    have hstep : star ((t ^ 2 - 1 : ℝ) • Ψ' t) ⬝ᵥ
        (((t ^ 2 - 1)⁻¹ : ℝ) • (matHeunQ C X Γ K t)⁻¹) *ᵥ ((t ^ 2 - 1 : ℝ) • Ψ' t) =
        ((t ^ 2 - 1 : ℝ) : ℂ) * (star (Ψ' t) ⬝ᵥ (matHeunQ C X Γ K t)⁻¹ *ᵥ Ψ' t) := by
      rw [star_smul, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, dotProduct_smul]
      simp only [Complex.real_smul, star_trivial]
      have hu_c : ((t ^ 2 - 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hu_pos)
      push_cast; field_simp [hu_c]
    rw [hstep, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hE0_d : ∀ x ∈ Set.Ioi (1 : ℝ), ∃ d : ℝ, HasDerivAt E0 d x ∧ d ≤ 0 := by
    intro x hx
    have hx1 : 1 < x := Set.mem_Ioi.mp hx
    have hu_pos : 0 < x ^ 2 - 1 := by nlinarith
    have hprops := matHeun_Q_and_Qderiv_props hcmin hC_lb hβΓ hβK hσ hx1 hΔ hΓp hKp hKm hΓm_ub hKp_ub
    have hQ_pd := hprops.2.1
    have hW_pd : (W x).PosDef := hQ_pd.smul hu_pos
    have hW'_psd : (W' x).PosSemidef :=
      (posSemidef_smul_real (by linarith) hQ_pd.posSemidef).add
        (posSemidef_smul_real (le_of_lt hu_pos) hprops.2.2)
    have hQ_d : ∀ i j : n, HasDerivAt (fun s => matHeunQ C X Γ K s i j) (matHeunQDeriv C Γ K x i j) x := by
      intro i j
      have ht2 : HasDerivAt (fun s : ℝ => ((s ^ 2 : ℝ) : ℂ)) (((2 * x : ℝ) : ℂ)) x :=
        ((hasDerivAt_pow 2 x).congr_deriv (by ring)).ofReal_comp
      have ht1 : HasDerivAt (fun s : ℝ => (s : ℂ)) ((1 : ℝ) : ℂ) x :=
        (hasDerivAt_id' x).ofReal_comp
      have htinv : HasDerivAt (fun s : ℝ => ((1 / s ^ 2 : ℝ) : ℂ)) (((-(2 / x ^ 3) : ℝ) : ℂ)) x := by
        have hd : HasDerivAt (fun s : ℝ => (s ^ 2)⁻¹) (-(2 / x ^ 3)) x :=
          ((hasDerivAt_pow 2 x).inv (pow_ne_zero 2 (by linarith : x ≠ 0))).congr_deriv (by
            field_simp [show x ≠ 0 by linarith]; ring)
        simpa [one_div] using hd.ofReal_comp
      have htot := (((ht2.mul_const ((C * C) i j)).add (ht1.mul_const (Γ i j))).sub_const (X i j)).add
        (htinv.mul_const (K i j))
      refine htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_) |>.congr_deriv ?_
      · simp [matHeunQ, Complex.real_smul]
      · simp only [matHeunQDeriv, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
        push_cast; ring
    have hW_d : ∀ i j : n, HasDerivAt (fun s => W s i j) (W' x i j) x := by
      intro i j
      have hu_d : HasDerivAt (fun s : ℝ => ((s ^ 2 - 1 : ℝ) : ℂ)) (((2 * x : ℝ) : ℂ)) x :=
        (((hasDerivAt_pow 2 x).sub_const 1).congr_deriv (by ring)).ofReal_comp
      have hm := hu_d.fun_mul (hQ_d i j)
      refine hm.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by simp [W, Complex.real_smul])
        |>.congr_deriv ?_
      simp only [W', Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
    have hWinv_d := hasDerivAt_matrix_inv_of_posDef hW_pd hW_d
    have hΨ_d : ∀ i : n, HasDerivAt (fun s => Ψ s i) (Ψ' x i) x := fun i =>
      ((contDiffOn_Ici_two_complex (hsol.1 i)).2.2.2.2 x hx1).1
    have hv_d : ∀ i : n, HasDerivAt (fun s => v s i) ((-(matHeunQ C X Γ K x *ᵥ Ψ x)) i) x := by
      intro i
      have hΨ'i := ((contDiffOn_Ici_two_complex (hsol.1 i)).2.2.2.2 x hx1).2
      have hu_d : HasDerivAt (fun s : ℝ => ((s ^ 2 - 1 : ℝ) : ℂ)) (((2 * x : ℝ) : ℂ)) x :=
        (((hasDerivAt_pow 2 x).sub_const 1).congr_deriv (by ring)).ofReal_comp
      refine (hu_d.fun_mul hΨ'i).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by
        simp [v, Ψ', Complex.real_smul]) |>.congr_deriv ?_
      have hode := congrFun (hsol.2 x (le_of_lt hx1)) i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, Pi.neg_apply, Complex.real_smul] at hode ⊢
      linear_combination hode
    have hd1 := dotProduct_mulVec_deriv (M := fun _ => (1 : Matrix n n ℂ)) (M' := fun _ => 0)
      (y := Ψ) (y' := Ψ') (fun i j => hasDerivAt_const x _) hΨ_d
    have hd2 := dotProduct_mulVec_deriv (M := fun s => (W s)⁻¹)
      (M' := fun s => -((W s)⁻¹ * W' s * (W s)⁻¹)) (y := v) (y' := fun s => -(matHeunQ C X Γ K s *ᵥ Ψ s))
      hWinv_d hv_d
    refine ⟨-(sdspQuadFormRe (W' x) ((W x)⁻¹ *ᵥ v x)), ?_, ?_⟩
    · refine (hd1.fun_add hd2).congr_deriv ?_
      have hW_unit : IsUnit (W x).det := isUnit_iff_ne_zero.mpr (ne_of_gt hW_pd.det_pos)
      have hWinv_h : ((W x)⁻¹)ᴴ = (W x)⁻¹ := by
        rw [Matrix.conjTranspose_nonsing_inv, hW_pd.isHermitian.eq]
      have hWv : (W x)⁻¹ *ᵥ v x = (matHeunQ C X Γ K x)⁻¹ *ᵥ Ψ' x := by
        have hWinv : (W x)⁻¹ = ((x ^ 2 - 1)⁻¹ : ℝ) • (matHeunQ C X Γ K x)⁻¹ := by
          have hmul : (((x ^ 2 - 1)⁻¹ : ℝ) • (matHeunQ C X Γ K x)⁻¹) * W x = 1 := by
            dsimp only [W]
            rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ (ne_of_gt hu_pos), one_smul,
              Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (ne_of_gt hQ_pd.det_pos))]
          exact Matrix.inv_eq_left_inv hmul
        dsimp only [v]
        rw [hWinv, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, inv_mul_cancel₀ (ne_of_gt hu_pos), one_smul]
      have hQ_unit : IsUnit (matHeunQ C X Γ K x).det := isUnit_iff_ne_zero.mpr (ne_of_gt hQ_pd.det_pos)
      have hQh : (matHeunQ C X Γ K x)ᴴ = matHeunQ C X Γ K x := hQ_pd.isHermitian.eq
      have hcancel1 : star (-(matHeunQ C X Γ K x *ᵥ Ψ x)) ⬝ᵥ (W x)⁻¹ *ᵥ v x = -(star (Ψ x) ⬝ᵥ Ψ' x) := by
        rw [hWv, star_neg, neg_dotProduct, Matrix.star_mulVec, hQh, vecMul_dotProduct_mulVec,
          Matrix.mul_nonsing_inv _ hQ_unit, Matrix.one_mulVec]
      have hcancel2 : star (v x) ⬝ᵥ (W x)⁻¹ *ᵥ (-(matHeunQ C X Γ K x *ᵥ Ψ x)) = -(star (Ψ' x) ⬝ᵥ Ψ x) := by
        have h1 : star (v x) ⬝ᵥ (W x)⁻¹ *ᵥ (-(matHeunQ C X Γ K x *ᵥ Ψ x)) =
            -(star ((W x)⁻¹ *ᵥ v x) ⬝ᵥ (matHeunQ C X Γ K x *ᵥ Ψ x)) := by
          rw [Matrix.mulVec_neg, dotProduct_neg, Matrix.star_mulVec, hWinv_h, vecMul_dotProduct_mulVec,
            Matrix.mulVec_mulVec]
        rw [h1, hWv, Matrix.star_mulVec, Matrix.conjTranspose_nonsing_inv, hQh,
          vecMul_dotProduct_mulVec, Matrix.nonsing_inv_mul _ hQ_unit, Matrix.one_mulVec]
      have hmain : star (v x) ⬝ᵥ (-((W x)⁻¹ * W' x * (W x)⁻¹)) *ᵥ v x =
          -(star ((W x)⁻¹ *ᵥ v x) ⬝ᵥ W' x *ᵥ ((W x)⁻¹ *ᵥ v x)) := by
        rw [Matrix.neg_mulVec, dotProduct_neg, Matrix.star_mulVec, hWinv_h,
          Matrix.mulVec_mulVec, vecMul_dotProduct_mulVec, Matrix.mul_assoc]
      simp only [Matrix.one_mulVec, Matrix.zero_mulVec, dotProduct_zero, Complex.zero_re,
        hcancel1, hcancel2, hmain, Complex.neg_re]
      unfold sdspQuadFormRe
      ring
    · linarith [quadFormRe_nonneg hW'_psd ((W x)⁻¹ *ᵥ v x)]
  have hanti : AntitoneOn E0 (Set.Ioi 1) :=
    antitoneOn_of_deriv_nonpos (convex_Ioi 1)
      (fun x hx => by obtain ⟨_, hd, _⟩ := hE0_d x hx; exact hd.continuousAt.continuousWithinAt)
      (fun x hx => by obtain ⟨_, hd, _⟩ := hE0_d x (by simpa [interior_Ioi] using hx); exact hd.differentiableAt.differentiableWithinAt)
      (fun x hx => by obtain ⟨d, hd, hle⟩ := hE0_d x (by simpa [interior_Ioi] using hx); rw [hd.deriv]; exact hle)
  have hlim_E0 : Tendsto E0 (𝓝[>] (1 : ℝ)) (𝓝 (sdspQuadFormRe 1 (Ψ 1))) := by
    have hlim := matrix_heun_frobenius_E0_limit hcmin hC_lb hβΓ hβK hσ hΔ hΓp hKp hKm hΓm_ub hKp_ub hsol
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hE0_eq t (Set.mem_Ioi.mp ht)).symm
  intro x hx
  rw [← hE0_eq x hx]
  refine ge_of_tendsto hlim_E0 ?_
  filter_upwards [Ioo_mem_nhdsGT hx] with s hs
  exact hanti hs.1 hx (le_of_lt hs.2)

end MatrixConfluentHeun

/-! ## Concrete Non-Vacuity Witness -/

/-- **Witness (Schur-Complement Dominance `Δ Q⁻¹ Δ ⪯ Δ` on `2 × 2` Matrices):**
Certifies `psd_mul_inv_mul_le_self` for `Δ = diag(1, 0) ⪯ Q = diag(2, 1)`. -/
example :
    let Δ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
    let Q : Matrix (Fin 2) (Fin 2) ℂ := !![2, 0; 0, 1]
    (Δ - Δ * Q⁻¹ * Δ).PosSemidef := by
  intro Δ Q
  have hΔ : Δ.PosSemidef := by
    have heq : Δ = Matrix.diagonal ![((1 : ℝ) : ℂ), ((0 : ℝ) : ℂ)] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Δ]
    rw [heq, Matrix.posSemidef_diagonal_iff]; intro i; fin_cases i <;> simp
  have hQ : Q.PosDef := by
    have heq : Q = Matrix.diagonal ![((2 : ℝ) : ℂ), ((1 : ℝ) : ℂ)] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Q]
    rw [heq, Matrix.posDef_diagonal_iff]; intro i; fin_cases i <;> simp
  have hle : (Q - Δ).PosSemidef := by
    have heq : Q - Δ = Matrix.diagonal ![((1 : ℝ) : ℂ), ((1 : ℝ) : ℂ)] := by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [Q, Δ]
    rw [heq, Matrix.posSemidef_diagonal_iff]; intro i; fin_cases i <;> simp
  exact psd_mul_inv_mul_le_self hΔ hQ hle

end SplitDualSoninPolya
