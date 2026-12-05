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
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
import SplitDualSoninPolya.Core.GeneralHeunAndGamow
import SplitDualSoninPolya.Foundations.VolterraGronwall
import SplitDualSoninPolya.Closure.ScalarConfluentHeunClosure

import SplitDualSoninPolya.Defs
/-!
# End-to-End C² ODE Closure for Asymmetric Jacobi GPSWFs (Theorem 5)

Proves the Asymmetric Jacobi GPSWF exterior-decay theorem end-to-end from `ContDiffOn ℝ 2`, establishing
the full `ContDiffOn ℝ 2` ODE exterior-decay theorem for Asymmetric Jacobi GPSWFs directly from
Karoui–Souabni eq. `(1)` and `sonin_polya_split_Icc_bound`:

1. `jacobi_stage1_E0_le`: Frobenius limit `E₀(1⁺) = φ(1)²` and Stage-1 monotonicity `E₀(x) ≤ φ(1)²`
   for `α ≥ -1/2` (sharp threshold — obstruction proved in `jacobi_stage1_alpha_obstruction`).
2. `jacobi_sdsp_exterior_decay_c2`: Liouville `w = (t-1)^{(α+1)/2} (t+1)^{(β+1)/2} φ` ODE reduction,
   exact `2 × 2` matching at `t₀ > 1`, and global decay
   `|φ(t)| ≤ jacobiSDSPConst c χ α β t₀ * (t - 1)^{-(α+1)/2} * (t + 1)^{-(β+1)/2} * |φ(1)|`.
-/

set_option autoImplicit false

open Set Filter Topology

namespace SplitDualSoninPolya

/-- **Asymmetric Jacobi Frobenius Limit & Stage-1 Energy Bound (`E₀(x) ≤ φ(1)²` for ALL `x > 1`):**
Under `c > 0`, `Δ = c^2 - χ ≥ 0`, `α ≥ -1/2`, and (`β ≥ -1/2` or (`β > -1 ∧ χ ≥ 0`)), any
`C²([1, ∞))` solution `φ` obeys `E₀(x) = φ(x)^2 + ((x^2 - 1)/(c^2 x^2 - χ)) φ'(x)^2 ≤ φ(1)^2`. -/
theorem jacobi_stage1_E0_le {c χ α β : ℝ} {φ : ℝ → ℝ}
    (hc : 0 < c) (hΔ : 0 ≤ c ^ 2 - χ) (hα : -1 / 2 ≤ α)
    (hβ : (-1 / 2 ≤ β) ∨ (-1 < β ∧ 0 ≤ χ))
    (hsol : SolvesAsymJacobiODE c χ α β φ) :
    let φ' : ℝ → ℝ := derivWithin φ (Set.Ici 1)
    ∀ x : ℝ, 1 < x → (φ x) ^ 2 + (x ^ 2 - 1) / (c ^ 2 * x ^ 2 - χ) * (φ' x) ^ 2 ≤ (φ 1) ^ 2 := by
  intro φ'
  have ⟨hφ_cont, hφ'_cont, _, _, hderiv_gt⟩ := contDiffOn_Ici_two_props hsol.1
  have hα1 : 0 < α + 1 := by linarith
  have hreg : 2 * (α + 1) * φ' 1 + (c ^ 2 - χ) * φ 1 = 0 := by
    have h1 := hsol.2 1 (Set.mem_Ici.mpr le_rfl)
    norm_num at h1
    linarith
  let E0 : ℝ → ℝ := fun x => (φ x) ^ 2 + (x ^ 2 - 1) / (c ^ 2 * x ^ 2 - χ) * (φ' x) ^ 2
  have hE0_d : ∀ x ∈ Set.Ioi (1 : ℝ), ∃ d : ℝ, HasDerivAt E0 d x ∧ d ≤ 0 := by
    intro x hx
    have hx1 : 1 < x := Set.mem_Ioi.mp hx
    have hQ_pos : 0 < c ^ 2 * x ^ 2 - χ := by
      have hx2 : 1 < x ^ 2 := by nlinarith
      nlinarith [sq_pos_of_pos hc]
    have hu_pos : 0 < x ^ 2 - 1 := by nlinarith
    have ⟨hφx, hφ'x⟩ := hderiv_gt x hx1
    have hode_x := hsol.2 x (le_of_lt hx1)
    have hφ''_eq : derivWithin φ' (Set.Ici 1) x =
        -(((α + 1) * (x + 1) + (β + 1) * (x - 1)) * φ' x + (c ^ 2 * x ^ 2 - χ) * φ x) /
          (x ^ 2 - 1) := by
      rw [eq_div_iff (ne_of_gt hu_pos)]
      linarith
    have hu_d : HasDerivAt (fun s : ℝ => s ^ 2 - 1) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).sub_const (1 : ℝ)
    have hQ_d : HasDerivAt (fun s : ℝ => c ^ 2 * s ^ 2 - χ) (c ^ 2 * (2 * x)) x := by
      simpa using ((hasDerivAt_pow 2 x).const_mul (c ^ 2)).sub_const χ
    have hfrac_d := hu_d.fun_div hQ_d (ne_of_gt hQ_pos)
    have hE_d := (hφx.fun_pow 2).fun_add (hfrac_d.fun_mul (hφ'x.fun_pow 2))
    let logd : ℝ := (2 * α + 1) / (x - 1) + (2 * β + 1) / (x + 1) +
      2 * c ^ 2 * x / (c ^ 2 * x ^ 2 - χ)
    have hlogd_pos : 0 < logd := jacobi_stage1_log_deriv_pos hc hΔ hα hβ hx1
    refine ⟨-((x ^ 2 - 1) / (c ^ 2 * x ^ 2 - χ) * logd * (φ' x) ^ 2), ?_, ?_⟩
    · refine hE_d.congr_deriv ?_
      dsimp only [φ', logd] at hφ''_eq ⊢
      rw [hφ''_eq]
      have hxm : x - 1 ≠ 0 := by linarith
      have hxp : x + 1 ≠ 0 := by linarith
      have hQ_ne : c ^ 2 * x ^ 2 - χ ≠ 0 := ne_of_gt hQ_pos
      have hu_ne : x ^ 2 - 1 ≠ 0 := ne_of_gt hu_pos
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
      have halg : ∀ (Q p p' : ℝ), Q ≠ 0 →
          2 * p * p' +
            ((2 * x * Q - ((x - 1) * (x + 1)) * (c ^ 2 * (2 * x))) / Q ^ 2 * p' ^ 2 +
              ((x - 1) * (x + 1)) / Q *
                (2 * p' * (-(((α + 1) * (x + 1) + (β + 1) * (x - 1)) * p' + Q * p) / ((x - 1) * (x + 1))))) =
          -(((x - 1) * (x + 1)) / Q *
            ((2 * α + 1) / (x - 1) + (2 * β + 1) / (x + 1) + 2 * c ^ 2 * x / Q) * p' ^ 2) := by
        intro Q p p' hQ
        field_simp [hQ, hxm, hxp]
        ring
      have hfac : x ^ 2 - 1 = (x - 1) * (x + 1) := by ring
      rw [hfac]
      exact halg (c ^ 2 * x ^ 2 - χ) (φ x) (derivWithin φ (Set.Ici 1) x) hQ_ne
    · have hnn : 0 ≤ (x ^ 2 - 1) / (c ^ 2 * x ^ 2 - χ) * logd * (φ' x) ^ 2 := by positivity
      linarith
  have hanti : AntitoneOn E0 (Set.Ioi 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi 1) ?_ ?_ ?_
    · intro x hx; obtain ⟨_, hd, _⟩ := hE0_d x hx; exact hd.continuousAt.continuousWithinAt
    · intro x hx; obtain ⟨_, hd, _⟩ := hE0_d x (by simpa [interior_Ioi] using hx)
      exact hd.differentiableAt.differentiableWithinAt
    · intro x hx; obtain ⟨d, hd, hle⟩ := hE0_d x (by simpa [interior_Ioi] using hx)
      rw [hd.deriv]; exact hle
  have hsub_nhds : 𝓝[>] (1 : ℝ) ≤ 𝓝[Set.Ici 1] 1 := nhdsWithin_mono 1 Ioi_subset_Ici_self
  have hφ_lim : Tendsto φ (𝓝[>] (1 : ℝ)) (𝓝 (φ 1)) := (hφ_cont 1 (Set.mem_Ici.mpr le_rfl)).mono_left hsub_nhds
  have hφ'_lim : Tendsto φ' (𝓝[>] (1 : ℝ)) (𝓝 (φ' 1)) := (hφ'_cont 1 (Set.mem_Ici.mpr le_rfl)).mono_left hsub_nhds
  have hid_lim : Tendsto (fun t : ℝ => t) (𝓝[>] (1 : ℝ)) (𝓝 1) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hterm_lim : Tendsto (fun t : ℝ => (t ^ 2 - 1) / (c ^ 2 * t ^ 2 - χ) * (φ' t) ^ 2)
      (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    by_cases hΔp : 0 < c ^ 2 - χ
    · have hQ_lim : Tendsto (fun t : ℝ => c ^ 2 * t ^ 2 - χ) (𝓝[>] (1 : ℝ)) (𝓝 (c ^ 2 - χ)) := by
        simpa using ((hid_lim.pow 2).const_mul (c ^ 2)).sub_const χ
      have hu_lim : Tendsto (fun t : ℝ => t ^ 2 - 1) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
        simpa using (hid_lim.pow 2).sub_const 1
      simpa using (hu_lim.div hQ_lim (ne_of_gt hΔp)).mul (hφ'_lim.pow 2)
    · have hΔ0 : c ^ 2 - χ = 0 := le_antisymm (le_of_not_gt hΔp) hΔ
      have hχ : χ = c ^ 2 := by linarith
      have hφ'1 : φ' 1 = 0 := by
        rw [hΔ0, zero_mul, add_zero] at hreg
        exact (mul_eq_zero.mp hreg).resolve_left (by linarith)
      have hφ'_lim0 : Tendsto φ' (𝓝[>] (1 : ℝ)) (𝓝 0) := by rwa [hφ'1] at hφ'_lim
      have hbase : Tendsto (fun t : ℝ => (1 / c ^ 2) * (φ' t) ^ 2) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
        have h := (hφ'_lim0.pow 2).const_mul (1 / c ^ 2)
        rwa [zero_pow two_ne_zero, mul_zero] at h
      refine hbase.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hu_ne : t ^ 2 - 1 ≠ 0 := by nlinarith [Set.mem_Ioi.mp ht]
      rw [hχ]
      field_simp [hu_ne, ne_of_gt hc]
  have hE0_lim : Tendsto E0 (𝓝[>] (1 : ℝ)) (𝓝 ((φ 1) ^ 2)) := by
    simpa using (hφ_lim.pow 2).add hterm_lim
  intro x hx
  refine ge_of_tendsto hE0_lim ?_
  filter_upwards [Ioo_mem_nhdsGT hx] with s hs
  exact hanti hs.1 hx (le_of_lt hs.2)

/-- **Theorem 2.1 (End-to-End `C²` Asymmetric Jacobi GPSWF Exterior Decay):**
For ANY `C²([1, ∞))` solution `φ` of the Asymmetric Jacobi GPSWF equation (`c > 0`, `Δ = c^2 - χ ≥ 0`,
`α ≥ -1/2`, `β ≥ -1/2` or (`β > -1 ∧ χ ≥ 0`)), ANY matching point `t₀ > 1` with
`jacobiPplus c χ α β t₀ + c^2 > 0`, and ANY `t > 1`:
`|φ(t)| ≤ jacobiSDSPConst c χ α β t₀ * (t - 1)^{-(α+1)/2} * (t + 1)^{-(β+1)/2} * |φ(1)|`. -/
theorem jacobi_sdsp_exterior_decay_c2 {c χ α β t₀ t : ℝ} {φ : ℝ → ℝ}
    (hc : 0 < c) (hΔ : 0 ≤ c ^ 2 - χ) (hα : -1 / 2 ≤ α)
    (hβ : (-1 / 2 ≤ β) ∨ (-1 < β ∧ 0 ≤ χ))
    (ht₀ : 1 < t₀) (hD0 : 0 < jacobiPplus c χ α β t₀ + c ^ 2) (ht : 1 < t)
    (hsol : SolvesAsymJacobiODE c χ α β φ) :
    |φ t| ≤ jacobiSDSPConst c χ α β t₀ *
      (t - 1) ^ (-((α + 1) / 2)) * (t + 1) ^ (-((β + 1) / 2)) * |φ 1| := by
  let φ' : ℝ → ℝ := derivWithin φ (Set.Ici 1)
  have hE0 := jacobi_stage1_E0_le hc hΔ hα hβ hsol
  have ⟨_, _, _, _, hderiv_gt⟩ := contDiffOn_Ici_two_props hsol.1
  have hα1 : 0 < α + 1 := by linarith
  have hβ1 : 0 < β + 1 := by rcases hβ with h | ⟨h, _⟩ <;> linarith
  let p_half : ℝ → ℝ := fun x => (x - 1) ^ ((α + 1) / 2) * (x + 1) ^ ((β + 1) / 2)
  let r : ℝ → ℝ := fun x => (α + 1) / (x - 1) + (β + 1) / (x + 1)
  let w : ℝ → ℝ := fun x => p_half x * φ x
  let w' : ℝ → ℝ := fun x => p_half x * (r x / 2 * φ x + φ' x)
  have hp_pos : ∀ x : ℝ, 1 < x → 0 < p_half x := fun x hx =>
    mul_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_pos_of_pos (by linarith) _)
  have hp_sq : ∀ x : ℝ, 1 < x → (p_half x) ^ 2 = (x - 1) ^ (α + 1) * (x + 1) ^ (β + 1) := by
    intro x hx
    dsimp only [p_half]
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_mul (by linarith : 0 ≤ x - 1), ← Real.rpow_mul (by linarith : 0 ≤ x + 1)]
    norm_num
  have hp_d : ∀ x : ℝ, 1 < x → HasDerivAt p_half (r x / 2 * p_half x) x := by
    intro x hx
    have hxm : 0 < x - 1 := by linarith
    have hxp : 0 < x + 1 := by linarith
    have h1 := ((hasDerivAt_id' x).sub_const 1).rpow_const (p := (α + 1) / 2) (Or.inl (ne_of_gt hxm))
    have h2 := ((hasDerivAt_id' x).add_const 1).rpow_const (p := (β + 1) / 2) (Or.inl (ne_of_gt hxp))
    refine (h1.fun_mul h2).congr_deriv ?_
    have hr1 : (x - 1) ^ ((α + 1) / 2 - 1) = (x - 1) ^ ((α + 1) / 2) / (x - 1) := by
      rw [Real.rpow_sub hxm, Real.rpow_one]
    have hr2 : (x + 1) ^ ((β + 1) / 2 - 1) = (x + 1) ^ ((β + 1) / 2) / (x + 1) := by
      rw [Real.rpow_sub hxp, Real.rpow_one]
    rw [hr1, hr2]
    dsimp only [r, p_half]
    field_simp [ne_of_gt hxm, ne_of_gt hxp]
  have hw_ode : ∀ x : ℝ, 1 < x →
      HasDerivAt w (w' x) x ∧ HasDerivAt w' (-(jacobiP c χ α β x) * w x) x := by
    intro x hx
    have hxm : 0 < x - 1 := by linarith
    have hxp : 0 < x + 1 := by linarith
    have hu : 0 < x ^ 2 - 1 := by nlinarith
    have ⟨hφx, hφ'x⟩ := hderiv_gt x hx
    have hpd := hp_d x hx
    have hw_d : HasDerivAt w (w' x) x := by
      refine (hpd.fun_mul hφx).congr_deriv ?_
      dsimp only [w']; ring
    have hr_d : HasDerivAt r (-((α + 1) / (x - 1) ^ 2) - (β + 1) / (x + 1) ^ 2) x := by
      have d1 := (hasDerivAt_const x (α + 1)).fun_div ((hasDerivAt_id' x).sub_const 1) (ne_of_gt hxm)
      have d2 := (hasDerivAt_const x (β + 1)).fun_div ((hasDerivAt_id' x).add_const 1) (ne_of_gt hxp)
      refine (d1.fun_add d2).congr_deriv ?_
      field_simp [ne_of_gt hxm, ne_of_gt hxp]; ring
    have hφ''_eq : derivWithin φ' (Set.Ici 1) x =
        -(((α + 1) * (x + 1) + (β + 1) * (x - 1)) * φ' x + (c ^ 2 * x ^ 2 - χ) * φ x) /
          (x ^ 2 - 1) := by
      rw [eq_div_iff (ne_of_gt hu)]
      linarith [hsol.2 x (le_of_lt hx)]
    have hinner_d := ((hr_d.div_const 2).fun_mul hφx).fun_add hφ'x
    have hw'_d : HasDerivAt w' (-(jacobiP c χ α β x) * w x) x := by
      refine (hpd.fun_mul hinner_d).congr_deriv ?_
      rw [hφ''_eq]
      dsimp only [w, r, jacobiP, jacobiDeltaAB]
      have hfac : x ^ 2 - 1 = (x - 1) * (x + 1) := by ring
      rw [hfac]
      field_simp [ne_of_gt hxm, ne_of_gt hxp]
      ring
    exact ⟨hw_d, hw'_d⟩
  set p0 : ℝ := (t₀ - 1) ^ (α + 1) * (t₀ + 1) ^ (β + 1)
  set D0 : ℝ := (c ^ 2 * t₀ ^ 2 - χ) / (t₀ ^ 2 - 1)
  set δ0 : ℝ := (α + 1) / (2 * (t₀ - 1) ^ 2) + (β + 1) / (2 * (t₀ + 1) ^ 2)
  set r0 : ℝ := (α + 1) / (t₀ - 1) + (β + 1) / (t₀ + 1)
  set lam0 : ℝ := D0 + (δ0 + Real.sqrt (δ0 ^ 2 + r0 ^ 2 * D0)) / 2
  have hQ0_pos : 0 < c ^ 2 * t₀ ^ 2 - χ := by
    have : 1 < t₀ ^ 2 := by nlinarith
    nlinarith [sq_pos_of_pos hc]
  have hD0_pos : 0 < D0 := div_pos hQ0_pos (by nlinarith)
  have hD0_ge_c2 : c ^ 2 ≤ D0 := by
    dsimp only [D0]
    rw [le_div_iff₀ (by nlinarith : 0 < t₀ ^ 2 - 1)]
    linarith
  have hPplus_le0 : jacobiPplus c χ α β t₀ ≤ 0 := by
    unfold jacobiPplus
    have h1 : 0 ≤ max (-jacobiDeltaAB c χ α β) 0 / (t₀ ^ 2 - 1) :=
      div_nonneg (le_max_right _ _) (by nlinarith)
    have h2 : 0 ≤ max (-(1 - α ^ 2)) 0 / (4 * (t₀ - 1) ^ 2) :=
      div_nonneg (le_max_right _ _) (by positivity)
    have h3 : 0 ≤ max (-(1 - β ^ 2)) 0 / (4 * (t₀ + 1) ^ 2) :=
      div_nonneg (le_max_right _ _) (by positivity)
    linarith
  have hlam0_ge_D0 : D0 ≤ lam0 := by
    dsimp only [lam0]
    have hδ0_nn : 0 ≤ δ0 := by dsimp only [δ0]; positivity
    have hsr_nn : 0 ≤ Real.sqrt (δ0 ^ 2 + r0 ^ 2 * D0) := Real.sqrt_nonneg _
    linarith
  have hp0_pos : 0 < p0 := mul_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_pos_of_pos (by linarith) _)
  have hC_sq_ge_p0 : p0 ≤ p0 * lam0 / (jacobiPplus c χ α β t₀ + c ^ 2) := by
    rw [le_div_iff₀ hD0]
    exact mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hp0_pos)
  have hC_nn : 0 ≤ jacobiSDSPConst c χ α β t₀ := Real.sqrt_nonneg _
  have hneg_p : (t - 1) ^ (-((α + 1) / 2)) * (t + 1) ^ (-((β + 1) / 2)) = (p_half t)⁻¹ := by
    dsimp only [p_half]
    rw [Real.rpow_neg (by linarith), Real.rpow_neg (by linarith), mul_inv]
  rw [mul_assoc (jacobiSDSPConst c χ α β t₀), hneg_p]
  by_cases hle : t ≤ t₀
  · have hE := hE0 t ht
    have hQt : 0 < c ^ 2 * t ^ 2 - χ := by
      have : 1 < t ^ 2 := by nlinarith
      nlinarith [sq_pos_of_pos hc]
    have hφ_sq : (φ t) ^ 2 ≤ (φ 1) ^ 2 := by
      have ht2 : 0 ≤ t ^ 2 - 1 := by nlinarith
      have : 0 ≤ (t ^ 2 - 1) / (c ^ 2 * t ^ 2 - χ) * (φ' t) ^ 2 := by positivity
      linarith
    have hφ_abs : |φ t| ≤ |φ 1| := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hφ_sq
    have hp_le : (p_half t) ^ 2 ≤ p0 := by
      rw [hp_sq t ht]
      exact mul_le_mul
        (Real.rpow_le_rpow (by linarith) (by linarith) (le_of_lt hα1))
        (Real.rpow_le_rpow (by linarith) (by linarith) (le_of_lt hβ1))
        (le_of_lt (Real.rpow_pos_of_pos (by linarith) _))
        (le_of_lt (Real.rpow_pos_of_pos (by linarith) _))
    have hp_le_C : p_half t ≤ jacobiSDSPConst c χ α β t₀ := by
      unfold jacobiSDSPConst
      have h1 : (p_half t) ^ 2 ≤ p0 * lam0 / (jacobiPplus c χ α β t₀ + c ^ 2) :=
        le_trans hp_le hC_sq_ge_p0
      rw [← Real.sqrt_sq (le_of_lt (hp_pos t ht))]
      exact Real.sqrt_le_sqrt h1
    have hfac : 1 ≤ jacobiSDSPConst c χ α β t₀ * (p_half t)⁻¹ := by
      rw [← div_eq_mul_inv, one_le_div (hp_pos t ht)]
      exact hp_le_C
    calc |φ t| ≤ |φ 1| := hφ_abs
      _ = 1 * |φ 1| := (one_mul _).symm
      _ ≤ jacobiSDSPConst c χ α β t₀ * (p_half t)⁻¹ * |φ 1| :=
        mul_le_mul_of_nonneg_right hfac (abs_nonneg _)
  · have hge : t₀ ≤ t := le_of_not_ge hle
    have hPplus_mono : MonotoneOn (jacobiPplus c χ α β) (Set.Icc t₀ t) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc t₀ t) ?_ ?_ ?_
      · intro s hs; exact (jacobi_split_monotonicity (lt_of_lt_of_le ht₀ hs.1)).2.2.2.1.continuousAt.continuousWithinAt
      · intro s hs; exact (jacobi_split_monotonicity (lt_of_lt_of_le ht₀ (interior_subset hs).1)).2.2.2.1.differentiableAt.differentiableWithinAt
      · intro s hs
        have hm := jacobi_split_monotonicity (c := c) (χ := χ) (α := α) (β := β)
          (lt_of_lt_of_le ht₀ (interior_subset hs).1)
        rw [hm.2.2.2.1.deriv]; exact hm.2.2.2.2
    have hD_all : ∀ s ∈ Set.Icc t₀ t, 0 < jacobiPplus c χ α β s + c ^ 2 := by
      intro s hs
      have := hPplus_mono ⟨le_rfl, hge⟩ hs hs.1
      linarith
    have hbd := (sonin_polya_split_Icc_bound hge
      (Pminus := jacobiPminus c χ α β) (Pplus := jacobiPplus c χ α β)
      (w := w) (w' := w') (Λ := c ^ 2)
      (fun s hs => (jacobi_split_monotonicity (lt_of_lt_of_le ht₀ hs.1)).2.1)
      (fun s hs => (jacobi_split_monotonicity (lt_of_lt_of_le ht₀ hs.1)).2.2.2.1)
      (fun s hs => (hw_ode s (lt_of_lt_of_le ht₀ hs.1)).1)
      (fun s hs => by
        have h1 := (hw_ode s (lt_of_lt_of_le ht₀ hs.1)).2
        rwa [jacobi_P_eq_split (lt_of_lt_of_le ht₀ hs.1)] at h1)
      (fun s hs => (jacobi_split_monotonicity (lt_of_lt_of_le ht₀ hs.1)).2.2.1)
      (fun s hs => (jacobi_split_monotonicity (lt_of_lt_of_le ht₀ hs.1)).2.2.2.2)
      (fun s hs => (jacobi_split_monotonicity (lt_of_lt_of_le ht₀ hs.1)).1)
      hD_all t ⟨hge, le_rfl⟩).2
    rw [← jacobi_P_eq_split ht₀] at hbd
    have hmatch : jacobiP c χ α β t₀ * (w t₀) ^ 2 + (w' t₀) ^ 2 ≤ p0 * lam0 * (φ 1) ^ 2 := by
      have hcanc := jacobi_matching_cancellation (c := c) (χ := χ) (α := α) (β := β) ht₀
      set x0 : ℝ := φ t₀
      set y0 : ℝ := (1 / Real.sqrt D0) * φ' t₀
      have hsqD : (Real.sqrt D0) ^ 2 = D0 := Real.sq_sqrt (le_of_lt hD0_pos)
      have hquad_id : jacobiP c χ α β t₀ * (w t₀) ^ 2 + (w' t₀) ^ 2 =
          p0 * ((D0 + δ0) * x0 ^ 2 + r0 * Real.sqrt D0 * x0 * y0 + D0 * y0 ^ 2) := by
        have h1 : jacobiP c χ α β t₀ * (w t₀) ^ 2 + (w' t₀) ^ 2 =
            (p_half t₀) ^ 2 * ((jacobiP c χ α β t₀ + (r t₀ / 2) ^ 2) * (φ t₀) ^ 2 +
              r t₀ * φ t₀ * φ' t₀ + (φ' t₀) ^ 2) := by
          dsimp only [w, w']; ring
        rw [h1, hp_sq t₀ ht₀]
        have hcanc' : jacobiP c χ α β t₀ + (r t₀ / 2) ^ 2 = D0 + δ0 := by
          dsimp only [r, D0, δ0]; linarith [hcanc]
        rw [hcanc']
        dsimp only [p0, x0, y0, r0, r]
        congr 1
        have hne : Real.sqrt D0 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hD0_pos)
        field_simp [hne]
        rw [hsqD]
        ring
      have h2x2 := jacobi_2x2_quadratic_bound (D := D0) (δ₀ := δ0) (r₀ := r0) (x := x0) (y := y0) hD0_pos
      have hxy_le : x0 ^ 2 + y0 ^ 2 ≤ (φ 1) ^ 2 := by
        have hE := hE0 t₀ ht₀
        have hy_sq : y0 ^ 2 = (t₀ ^ 2 - 1) / (c ^ 2 * t₀ ^ 2 - χ) * (φ' t₀) ^ 2 := by
          dsimp only [y0, D0]
          rw [mul_pow, div_pow, one_pow, hsqD, one_div_div]
        dsimp only [x0]; linarith
      have hlam0_nn : 0 ≤ lam0 := le_trans (le_of_lt hD0_pos) hlam0_ge_D0
      rw [hquad_id, mul_assoc p0]
      exact mul_le_mul_of_nonneg_left (le_trans h2x2 (mul_le_mul_of_nonneg_left hxy_le hlam0_nn))
        (le_of_lt hp0_pos)
    have hw_sq_le : (w t) ^ 2 ≤ (jacobiSDSPConst c χ α β t₀ * |φ 1|) ^ 2 := by
      have hstep : (w t) ^ 2 ≤ p0 * lam0 / (jacobiPplus c χ α β t₀ + c ^ 2) * (φ 1) ^ 2 := by
        have h1 := le_trans hbd (div_le_div_of_nonneg_right hmatch (le_of_lt hD0))
        linarith [show p0 * lam0 * (φ 1) ^ 2 / (jacobiPplus c χ α β t₀ + c ^ 2) =
          p0 * lam0 / (jacobiPplus c χ α β t₀ + c ^ 2) * (φ 1) ^ 2 by ring]
      have hinner_nn : 0 ≤ p0 * lam0 / (jacobiPplus c χ α β t₀ + c ^ 2) :=
        div_nonneg (mul_nonneg (le_of_lt hp0_pos) (le_trans (le_of_lt hD0_pos) hlam0_ge_D0)) (le_of_lt hD0)
      rw [mul_pow (jacobiSDSPConst c χ α β t₀), sq_abs]
      unfold jacobiSDSPConst
      rwa [Real.sq_sqrt hinner_nn]
    have hw_abs : |w t| ≤ jacobiSDSPConst c χ α β t₀ * |φ 1| := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (mul_nonneg hC_nn (abs_nonneg _))]
      exact Real.sqrt_le_sqrt hw_sq_le
    have hw_eq : |w t| = p_half t * |φ t| := by
      dsimp only [w]; rw [abs_mul, abs_of_pos (hp_pos t ht)]
    rw [hw_eq] at hw_abs
    have hmul := mul_le_mul_of_nonneg_right hw_abs (le_of_lt (inv_pos.mpr (hp_pos t ht)))
    have hcancel : p_half t * |φ t| * (p_half t)⁻¹ = |φ t| := by
      field_simp [ne_of_gt (hp_pos t ht)]
    have hrhs : jacobiSDSPConst c χ α β t₀ * |φ 1| * (p_half t)⁻¹ =
        jacobiSDSPConst c χ α β t₀ * (p_half t)⁻¹ * |φ 1| := by ring
    linarith

/-! ## Concrete Non-Vacuity Witness -/

/-- **Witness (Asymmetric Jacobi `C²` Exterior Decay at `c = 15, χ = 225, α = 3/2, β = -1/4`, `t₀ = 2`):**
Certifies `jacobi_sdsp_exterior_decay_c2` end-to-end with `jacobiPplus + c^2 > 0`. -/
example :
    |(0 : ℝ)| ≤ jacobiSDSPConst 15 225 (3 / 2) (-1 / 4) 2 *
      ((3 : ℝ) - 1) ^ (-(((3 / 2 : ℝ) + 1) / 2)) * ((3 : ℝ) + 1) ^ (-(((-1 / 4 : ℝ) + 1) / 2)) * |(0 : ℝ)| := by
  have hsol : SolvesAsymJacobiODE 15 225 (3 / 2) (-1 / 4) (fun _ => 0) := by
    refine ⟨contDiffOn_const, fun t _ => ?_⟩
    simp
  exact jacobi_sdsp_exterior_decay_c2 (c := 15) (χ := 225) (α := 3 / 2) (β := -1 / 4) (t₀ := 2) (t := 3)
    (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num)) (by norm_num)
    (by unfold jacobiPplus jacobiDeltaAB; norm_num) (by norm_num) hsol

end SplitDualSoninPolya
