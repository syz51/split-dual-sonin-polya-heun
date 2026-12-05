import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
import SplitDualSoninPolya.Core.SplitDualSoninPolya

import SplitDualSoninPolya.Defs
/-!
# Asymmetric Jacobi, 5-Parameter General Heun / Darboux–Lamé Split-DSP & Gamow Tunneling Bounds

Establishes the analytic core for Asymmetric Jacobi, General Heun, Darboux–Lamé, and Gamow tunneling bounds:

1. **Part 1 (Asymmetric Jacobi GPSWF Split-DSP & Sharp `α ≥ -1/2` Threshold — Theorem 1.1):**
   - `jacobi_P_eq_split`: Exact algebraic split `P_{α,β}(t) = P₋(t) + P₊(t)` on `t > 1`.
   - `jacobi_matching_cancellation`: Exact `2 × 2` matching cancellation
     `P_{α,β}(t) + (p'(t) / (2 p(t)))^2 = Q(t) / (t^2 - 1) + (α + 1) / (2 (t - 1)^2) + (β + 1) / (2 (t + 1)^2)`.
   - `jacobi_stage1_log_deriv_pos` & `jacobi_stage1_alpha_obstruction`: Positivity of
     `W'_{α,β} / W_{α,β}` on `(1, ∞)` under `α ≥ -1/2` (and `β ≥ -1/2`, or `β > -1 ∧ χ ≥ 0`),
     plus sharp obstruction `W'_{α,β} < 0` near `1⁺` whenever `α < -1/2` and `Δ > 0`.
   - `jacobi_split_monotonicity` & `jacobi_2x2_quadratic_bound`: Split-DSP admissibility and exact
     `2 × 2` spectral matching ceiling.

2. **Part 2 (5-Parameter General Heun Euler–Liouville Rescue & Darboux–Lamé / Whittaker–Hill — Theorem 1.2):**
   - `general_heun_euler_liouville_split`: Exact identity `x^2 P_Heun(x) - 1/4 = μ^2 + (B₁ + 2 A₁)/(x-1) + A₁/(x-1)^2 + (a^2 B_a + 2 a A_a)/(x-a) + a^2 A_a/(x-a)^2`.
   - `general_heun_inter_singularity_obstruction`: `ε ∉ [0, 2] → A_a < 0` drives `P₋ → -∞` at `a⁻`.
   - `darboux_heun_sn2_potential_identity` & `darboux_recovers_lame`: Exact Darboux–Heun `sn^2`
     potential coefficients `(h_D, C₀, C₁, C_a, C_∞)` and exact Lamé recovery (`γ = δ = ε = 1/2`).
   - `whittaker_hill_trig_split`: Exact trigonometric split `a + b cos(2v) + c cos(4v) = (a+b+c) - (2b+8c) sin^2 v + 8c sin^4 v`.

3. **Part 3 (Abstract Hyperbolic Split-DSP — Theorem 1.3):**
   - `hyperbolic_sdsp_upper_deriv` (`ℰ_up' ≤ 0`) and `hyperbolic_sdsp_lower_deriv` (`ℰ_lo' ≥ 0`)
     for `w'' - (Q₋ + Q₊) w = 0`.

4. **Part 4 (Two-Sided Shifted Langer-`I₀` Gamow Inequalities & Slepian Phase Bounds — Theorem 1.4):**
   - `sinh_sq_shift_ineq`: `1/4 - 1/(4 sinh^2 θ) ≤ 1/3 - 1/(4 θ^2)` for all `θ > 0`.
   - `coth_le_inv_add_third`: `cosh θ / sinh θ ≤ 1/θ + θ/3` for all `θ > 0`.
   - `langer_upper_schwarzian_ineq`, `langer_lower_uncond_riccati_ineq`, and `langer_lower_sharp_I0_ineq`.
   - `slepian_phase_integrand_lower` and `slepian_phase_integrand_upper`.
-/

namespace SplitDualSoninPolya

/-! ## Part 1: Asymmetric Jacobi GPSWF Split-DSP & Sharp `α ≥ -1/2` Threshold -/

private lemma pos_sub_neg_eq (x : ℝ) : max x 0 - max (-x) 0 = x := by
  by_cases h : 0 ≤ x
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  · rw [max_eq_right (le_of_not_ge h), max_eq_left (by linarith)]; ring

/-- **Theorem 1.1a (Asymmetric Jacobi Canonical Split Identity):**
For all `c, χ, α, β : ℝ` and `t > 1`, `P_{α,β}(t) = P₋(t) + P₊(t)`. -/
theorem jacobi_P_eq_split {c χ α β t : ℝ} (ht : 1 < t) :
    jacobiP c χ α β t = jacobiPminus c χ α β t + jacobiPplus c χ α β t := by
  have hm : t - 1 ≠ 0 := by linarith
  have hp : t + 1 ≠ 0 := by linarith
  have hu : t ^ 2 - 1 ≠ 0 := by nlinarith
  unfold jacobiP jacobiPminus jacobiPplus
  have h1 := pos_sub_neg_eq (jacobiDeltaAB c χ α β)
  have h2 := pos_sub_neg_eq (1 - α ^ 2)
  have h3 := pos_sub_neg_eq (1 - β ^ 2)
  have hterm1 : jacobiDeltaAB c χ α β / (t ^ 2 - 1) =
      max (jacobiDeltaAB c χ α β) 0 / (t ^ 2 - 1) - max (-jacobiDeltaAB c χ α β) 0 / (t ^ 2 - 1) := by
    rw [← sub_div, h1]
  have hterm2 : (1 - α ^ 2) / (4 * (t - 1) ^ 2) =
      max (1 - α ^ 2) 0 / (4 * (t - 1) ^ 2) - max (-(1 - α ^ 2)) 0 / (4 * (t - 1) ^ 2) := by
    rw [← sub_div, h2]
  have hterm3 : (1 - β ^ 2) / (4 * (t + 1) ^ 2) =
      max (1 - β ^ 2) 0 / (4 * (t + 1) ^ 2) - max (-(1 - β ^ 2)) 0 / (4 * (t + 1) ^ 2) := by
    rw [← sub_div, h3]
  linarith

/-- **Theorem 1.1b (Exact `2 × 2` Matching Cancellation Identity):**
With `r(t) = (α + 1)/(t - 1) + (β + 1)/(t + 1) = p'(t)/p(t)`, adding `(r(t)/2)^2` to `P_{α,β}(t)`
cancels the cross-term and `α^2, β^2` terms identically:
`P_{α,β}(t) + (r(t)/2)^2 = (c^2 t^2 - χ)/(t^2 - 1) + (α + 1)/(2(t - 1)^2) + (β + 1)/(2(t + 1)^2)`. -/
theorem jacobi_matching_cancellation {c χ α β t : ℝ} (ht : 1 < t) :
    let r : ℝ := (α + 1) / (t - 1) + (β + 1) / (t + 1)
    jacobiP c χ α β t + (r / 2) ^ 2 =
      (c ^ 2 * t ^ 2 - χ) / (t ^ 2 - 1) + (α + 1) / (2 * (t - 1) ^ 2) +
        (β + 1) / (2 * (t + 1) ^ 2) := by
  intro r
  have hm : t - 1 ≠ 0 := by linarith
  have hp : t + 1 ≠ 0 := by linarith
  have hu : t ^ 2 - 1 ≠ 0 := by nlinarith
  unfold jacobiP jacobiDeltaAB
  simp only [r]
  have hfac : t ^ 2 - 1 = (t - 1) * (t + 1) := by ring
  rw [hfac]
  field_simp [hm, hp]
  ring

/-- **Theorem 1.1c (Stage-1 Log-Derivative Positivity under `α ≥ -1/2`):**
For `c > 0`, `Δ = c^2 - χ ≥ 0`, `α ≥ -1/2`, and (`β ≥ -1/2` or (`β > -1 ∧ χ ≥ 0`)),
`W'_{α,β}(t)/W_{α,β}(t) = (2α + 1)/(t - 1) + (2β + 1)/(t + 1) + 2 c^2 t / (c^2 t^2 - χ) > 0`
for all `t > 1`. -/
theorem jacobi_stage1_log_deriv_pos {c χ α β t : ℝ}
    (hc : 0 < c) (hΔ : 0 ≤ c ^ 2 - χ) (hα : -1 / 2 ≤ α)
    (hβ : (-1 / 2 ≤ β) ∨ (-1 < β ∧ 0 ≤ χ)) (ht : 1 < t) :
    0 < (2 * α + 1) / (t - 1) + (2 * β + 1) / (t + 1) + 2 * c ^ 2 * t / (c ^ 2 * t ^ 2 - χ) := by
  have hm : 0 < t - 1 := by linarith
  have hp : 0 < t + 1 := by linarith
  have ht_pos : 0 < t := by linarith
  have hc2 : 0 < c ^ 2 := by positivity
  have hQ : 0 < c ^ 2 * t ^ 2 - χ := by
    have ht2 : 1 < t ^ 2 := by nlinarith
    have : c ^ 2 < c ^ 2 * t ^ 2 := by nlinarith
    linarith
  have hterm1 : 0 ≤ (2 * α + 1) / (t - 1) := div_nonneg (by linarith) (le_of_lt hm)
  rcases hβ with hβ1 | ⟨hβ2, hχ⟩
  · have hterm2 : 0 ≤ (2 * β + 1) / (t + 1) := div_nonneg (by linarith) (le_of_lt hp)
    have hterm3 : 0 < 2 * c ^ 2 * t / (c ^ 2 * t ^ 2 - χ) := by positivity
    linarith
  · have hQ_le : c ^ 2 * t ^ 2 - χ ≤ c ^ 2 * t ^ 2 := by linarith
    have hterm3_ge : 2 / t ≤ 2 * c ^ 2 * t / (c ^ 2 * t ^ 2 - χ) := by
      rw [div_le_div_iff₀ ht_pos hQ]
      nlinarith
    have hterm2_gt : -1 / (t + 1) < (2 * β + 1) / (t + 1) :=
      div_lt_div_of_pos_right (by linarith) hp
    have hsum_pos : 0 < -1 / (t + 1) + 2 / t := by
      have : -1 / (t + 1) + 2 / t = (t + 2) / (t * (t + 1)) := by
        field_simp [ne_of_gt ht_pos, ne_of_gt hp]
        ring
      rw [this]
      positivity
    linarith

/-- **Theorem 1.1d (Sharp `α < -1/2` Stage-1 Obstruction):**
Whenever `α < -1/2`, `c > 0`, and `Δ = c^2 - χ > 0`, there exists `t > 1` close to `1⁺` where
`W'_{α,β}(t)/W_{α,β}(t) < 0`, breaking Stage-1 `E₀` monotonicity. -/
theorem jacobi_stage1_alpha_obstruction {c χ α β : ℝ}
    (hc : 0 < c) (hΔ : 0 < c ^ 2 - χ) (hα : α < -1 / 2) :
    ∃ t : ℝ, 1 < t ∧
      (2 * α + 1) / (t - 1) + (2 * β + 1) / (t + 1) + 2 * c ^ 2 * t / (c ^ 2 * t ^ 2 - χ) < 0 := by
  set M : ℝ := max (2 * β + 1) 0 / 2 + 4 * c ^ 2 / (c ^ 2 - χ) + 1 with hM_def
  have hM_pos : 0 < M := by
    have h1 : 0 ≤ max (2 * β + 1) 0 / 2 := by positivity
    have h2 : 0 < 4 * c ^ 2 / (c ^ 2 - χ) := by positivity
    linarith
  have hneg : 0 < -(2 * α + 1) := by linarith
  set ε : ℝ := min (1 / 2) (-(2 * α + 1) / (2 * M)) with hε_def
  have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos hneg (by linarith))
  have hε_le_half : ε ≤ 1 / 2 := min_le_left _ _
  have hε_le_ratio : ε ≤ -(2 * α + 1) / (2 * M) := min_le_right _ _
  refine ⟨1 + ε, by linarith, ?_⟩
  have htm1 : (1 + ε) - 1 = ε := by ring
  have htp1 : 2 < (1 + ε) + 1 := by linarith
  have hQ_ge : c ^ 2 - χ < c ^ 2 * (1 + ε) ^ 2 - χ := by
    have hsq : 1 < (1 + ε) ^ 2 := by nlinarith
    have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
    nlinarith
  have hQ_pos : 0 < c ^ 2 * (1 + ε) ^ 2 - χ := lt_trans hΔ hQ_ge
  have hb1 : (2 * α + 1) / ((1 + ε) - 1) ≤ -(2 * M) := by
    rw [htm1, div_le_iff₀ hε_pos]
    have hmul : ε * (2 * M) ≤ -(2 * α + 1) := (le_div_iff₀ (by linarith)).mp hε_le_ratio
    linarith
  have hb2 : (2 * β + 1) / ((1 + ε) + 1) ≤ max (2 * β + 1) 0 / 2 := by
    have hle : (2 * β + 1) / ((1 + ε) + 1) ≤ max (2 * β + 1) 0 / ((1 + ε) + 1) :=
      div_le_div_of_nonneg_right (le_max_left _ _) (by linarith)
    have hden : max (2 * β + 1) 0 / ((1 + ε) + 1) ≤ max (2 * β + 1) 0 / 2 := by
      by_cases h0 : max (2 * β + 1) 0 = 0
      · simp [h0]
      · have hpos : 0 < max (2 * β + 1) 0 := lt_of_le_of_ne (le_max_right _ _) (Ne.symm h0)
        exact div_le_div_of_nonneg_left (le_of_lt hpos) (by norm_num) (le_of_lt htp1)
    exact le_trans hle hden
  have hb3 : 2 * c ^ 2 * (1 + ε) / (c ^ 2 * (1 + ε) ^ 2 - χ) ≤ 4 * c ^ 2 / (c ^ 2 - χ) := by
    have hnum : 2 * c ^ 2 * (1 + ε) ≤ 4 * c ^ 2 := by nlinarith [sq_pos_of_pos hc]
    calc
      2 * c ^ 2 * (1 + ε) / (c ^ 2 * (1 + ε) ^ 2 - χ)
          ≤ 4 * c ^ 2 / (c ^ 2 * (1 + ε) ^ 2 - χ) :=
            div_le_div_of_nonneg_right hnum (le_of_lt hQ_pos)
      _ ≤ 4 * c ^ 2 / (c ^ 2 - χ) :=
            div_le_div_of_nonneg_left (by positivity) hΔ (le_of_lt hQ_ge)
  linarith

/-- **Theorem 1.1e (Asymmetric Jacobi Split-DSP Monotonicity & Lower Bound `P₋ ≥ c^2`):**
For all `t > 1`, `P₋(t) ≥ c^2`, `P₋'(t) ≤ 0`, and `P₊'(t) ≥ 0`. -/
theorem jacobi_split_monotonicity {c χ α β t : ℝ} (ht : 1 < t) :
    let dP := max (jacobiDeltaAB c χ α β) 0
    let dN := max (-jacobiDeltaAB c χ α β) 0
    let aP := max (1 - α ^ 2) 0
    let aN := max (-(1 - α ^ 2)) 0
    let bP := max (1 - β ^ 2) 0
    let bN := max (-(1 - β ^ 2)) 0
    let Pm' := -(2 * t * dP / (t ^ 2 - 1) ^ 2 + aP / (2 * (t - 1) ^ 3) + bP / (2 * (t + 1) ^ 3))
    let Pp' := 2 * t * dN / (t ^ 2 - 1) ^ 2 + aN / (2 * (t - 1) ^ 3) + bN / (2 * (t + 1) ^ 3)
    c ^ 2 ≤ jacobiPminus c χ α β t ∧
      HasDerivAt (jacobiPminus c χ α β) Pm' t ∧ Pm' ≤ 0 ∧
      HasDerivAt (jacobiPplus c χ α β) Pp' t ∧ 0 ≤ Pp' := by
  intro dP dN aP aN bP bN Pm' Pp'
  have hm : 0 < t - 1 := by linarith
  have hp : 0 < t + 1 := by linarith
  have hu : 0 < t ^ 2 - 1 := by nlinarith
  have hm_ne : t - 1 ≠ 0 := ne_of_gt hm
  have hp_ne : t + 1 ≠ 0 := ne_of_gt hp
  have hu_ne : t ^ 2 - 1 ≠ 0 := ne_of_gt hu
  have hPm_ge : c ^ 2 ≤ jacobiPminus c χ α β t := by
    unfold jacobiPminus
    have h1 : 0 ≤ dP / (t ^ 2 - 1) := div_nonneg (le_max_right _ _) (le_of_lt hu)
    have h2 : 0 ≤ aP / (4 * (t - 1) ^ 2) := div_nonneg (le_max_right _ _) (by positivity)
    have h3 : 0 ≤ bP / (4 * (t + 1) ^ 2) := div_nonneg (le_max_right _ _) (by positivity)
    linarith
  have hd_u : HasDerivAt (fun x : ℝ => x ^ 2 - 1) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).sub_const (1 : ℝ)
  have hd_m2 : HasDerivAt (fun x : ℝ => 4 * (x - 1) ^ 2) (8 * (t - 1)) t := by
    have h1 : HasDerivAt (fun x : ℝ => x - 1) 1 t := (hasDerivAt_id t).sub_const 1
    refine ((h1.pow 2).const_mul 4).congr_deriv ?_
    ring
  have hd_p2 : HasDerivAt (fun x : ℝ => 4 * (x + 1) ^ 2) (8 * (t + 1)) t := by
    have h1 : HasDerivAt (fun x : ℝ => x + 1) 1 t := (hasDerivAt_id t).add_const 1
    refine ((h1.pow 2).const_mul 4).congr_deriv ?_
    ring
  have hPm_d : HasDerivAt (jacobiPminus c χ α β) Pm' t := by
    unfold jacobiPminus
    have t1 : HasDerivAt (fun x => dP / (x ^ 2 - 1)) (-(dP * (2 * t)) / (t ^ 2 - 1) ^ 2) t := by
      refine ((hasDerivAt_const t dP).fun_div hd_u hu_ne).congr_deriv ?_; ring
    have t2 : HasDerivAt (fun x => aP / (4 * (x - 1) ^ 2))
        (-(aP * (8 * (t - 1))) / (4 * (t - 1) ^ 2) ^ 2) t := by
      refine ((hasDerivAt_const t aP).fun_div hd_m2 (by positivity)).congr_deriv ?_; ring
    have t3 : HasDerivAt (fun x => bP / (4 * (x + 1) ^ 2))
        (-(bP * (8 * (t + 1))) / (4 * (t + 1) ^ 2) ^ 2) t := by
      refine ((hasDerivAt_const t bP).fun_div hd_p2 (by positivity)).congr_deriv ?_; ring
    refine ((((hasDerivAt_const t (c ^ 2)).fun_add t1).fun_add t2).fun_add t3).congr_deriv ?_
    simp only [Pm']
    field_simp [hm_ne, hp_ne, hu_ne]
    ring
  have hPp_d : HasDerivAt (jacobiPplus c χ α β) Pp' t := by
    unfold jacobiPplus
    have t1 : HasDerivAt (fun x => -(dN / (x ^ 2 - 1))) (dN * (2 * t) / (t ^ 2 - 1) ^ 2) t := by
      refine (((hasDerivAt_const t dN).fun_div hd_u hu_ne).neg).congr_deriv ?_; ring
    have t2 : HasDerivAt (fun x => aN / (4 * (x - 1) ^ 2))
        (-(aN * (8 * (t - 1))) / (4 * (t - 1) ^ 2) ^ 2) t := by
      refine ((hasDerivAt_const t aN).fun_div hd_m2 (by positivity)).congr_deriv ?_; ring
    have t3 : HasDerivAt (fun x => bN / (4 * (x + 1) ^ 2))
        (-(bN * (8 * (t + 1))) / (4 * (t + 1) ^ 2) ^ 2) t := by
      refine ((hasDerivAt_const t bN).fun_div hd_p2 (by positivity)).congr_deriv ?_; ring
    refine ((t1.fun_sub t2).fun_sub t3).congr_deriv ?_
    simp only [Pp']
    field_simp [hm_ne, hp_ne, hu_ne]
    ring
  have hPm'_le : Pm' ≤ 0 := by
    simp only [Pm']
    have h1 : 0 ≤ 2 * t * dP / (t ^ 2 - 1) ^ 2 := div_nonneg (mul_nonneg (by linarith) (le_max_right _ _)) (sq_nonneg _)
    have h2 : 0 ≤ aP / (2 * (t - 1) ^ 3) := div_nonneg (le_max_right _ _) (by positivity)
    have h3 : 0 ≤ bP / (2 * (t + 1) ^ 3) := div_nonneg (le_max_right _ _) (by positivity)
    linarith
  have hPp'_ge : 0 ≤ Pp' := by
    simp only [Pp']
    have h1 : 0 ≤ 2 * t * dN / (t ^ 2 - 1) ^ 2 := div_nonneg (mul_nonneg (by linarith) (le_max_right _ _)) (sq_nonneg _)
    have h2 : 0 ≤ aN / (2 * (t - 1) ^ 3) := div_nonneg (le_max_right _ _) (by positivity)
    have h3 : 0 ≤ bN / (2 * (t + 1) ^ 3) := div_nonneg (le_max_right _ _) (by positivity)
    linarith
  exact ⟨hPm_ge, hPm_d, hPm'_le, hPp_d, hPp'_ge⟩

/-- **Theorem 1.1f (Exact `2 × 2` Spectral Matching Inequality):**
For any `D > 0`, `δ₀ ≥ 0`, `r₀, x, y : ℝ`, setting
`λ = D + (δ₀ + √(δ₀^2 + r₀^2 D)) / 2`, we have
`(D + δ₀) x^2 + r₀ √D x y + D y^2 ≤ λ (x^2 + y^2)`. -/
theorem jacobi_2x2_quadratic_bound {D δ₀ r₀ x y : ℝ} (hD : 0 < D) :
    let lam : ℝ := D + (δ₀ + Real.sqrt (δ₀ ^ 2 + r₀ ^ 2 * D)) / 2
    (D + δ₀) * x ^ 2 + r₀ * Real.sqrt D * x * y + D * y ^ 2 ≤ lam * (x ^ 2 + y ^ 2) := by
  intro lam
  set s : ℝ := Real.sqrt (δ₀ ^ 2 + r₀ ^ 2 * D) with hs_def
  have hrad : 0 ≤ δ₀ ^ 2 + r₀ ^ 2 * D := by positivity
  have hs_sq : s ^ 2 = δ₀ ^ 2 + r₀ ^ 2 * D := Real.sq_sqrt hrad
  have hsd_ge : 0 ≤ s - δ₀ := by
    have : δ₀ ^ 2 ≤ s ^ 2 := by rw [hs_sq]; nlinarith [sq_nonneg r₀]
    have hle : |δ₀| ≤ s := by
      rw [← Real.sqrt_sq_eq_abs, hs_def]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg r₀])
    linarith [le_abs_self δ₀]
  have hsp_ge : 0 ≤ s + δ₀ := by
    have hle : |δ₀| ≤ s := by
      rw [← Real.sqrt_sq_eq_abs, hs_def]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg r₀])
    linarith [neg_le_abs δ₀]
  have hdiff :
      lam * (x ^ 2 + y ^ 2) - ((D + δ₀) * x ^ 2 + r₀ * Real.sqrt D * x * y + D * y ^ 2) =
        ((s - δ₀) / 2) * x ^ 2 - r₀ * Real.sqrt D * x * y + ((s + δ₀) / 2) * y ^ 2 := by
    simp only [lam]
    ring
  rw [← sub_nonneg, hdiff]
  have hprod : (s - δ₀) * (s + δ₀) = r₀ ^ 2 * D := by nlinarith [hs_sq]
  have hD_sq : (Real.sqrt D) ^ 2 = D := Real.sq_sqrt (le_of_lt hD)
  by_cases h1 : s + δ₀ = 0
  · have hr0 : r₀ = 0 := by
      have : r₀ ^ 2 * D = 0 := by rw [← hprod, h1, mul_zero]
      have : r₀ ^ 2 = 0 := (mul_eq_zero.mp this).resolve_right (ne_of_gt hD)
      exact sq_eq_zero_iff.mp this
    rw [hr0, h1]
    have : 0 ≤ ((s - δ₀) / 2) * x ^ 2 := mul_nonneg (by linarith) (sq_nonneg x)
    linarith
  · have hsp_pos : 0 < s + δ₀ := lt_of_le_of_ne hsp_ge (Ne.symm h1)
    have hcomp :
        ((s - δ₀) / 2) * x ^ 2 - r₀ * Real.sqrt D * x * y + ((s + δ₀) / 2) * y ^ 2 =
          ((s + δ₀) / 2) * (y - r₀ * Real.sqrt D / (s + δ₀) * x) ^ 2 := by
      have hprod' : (s - δ₀) * (s + δ₀) = r₀ ^ 2 * (Real.sqrt D) ^ 2 := by
        rw [hD_sq]; exact hprod
      field_simp [ne_of_gt hsp_pos]
      linear_combination x ^ 2 * hprod'
    rw [hcomp]
    positivity

/-! ## Part 2: 5-Parameter General Heun Euler–Liouville & Darboux–Lamé / Whittaker–Hill -/

/-- **Theorem 1.2a (5-Parameter General Heun Euler–Liouville 4-Term Identity):**
Under Fuchs' relation `ε = α + β - γ - δ + 1` and oscillatory exponents `α - β = 2 i μ`
(`α β = (α + β)^2 / 4 + μ^2`), `x^2 P_Heun(x) - 1/4` equals
`μ^2 + (B₁ + 2 A₁)/(x - 1) + A₁/(x - 1)^2 + (a^2 B_a + 2 a A_a)/(x - a) + a^2 A_a/(x - a)^2`. -/
theorem general_heun_euler_liouville_split
    {a q apb μ γ δ x : ℝ} (ha0 : a ≠ 0) (ha1 : a - 1 ≠ 0)
    (hx0 : x ≠ 0) (hx1 : x - 1 ≠ 0) (hxa : x - a ≠ 0) :
    let ε : ℝ := apb - γ - δ + 1
    let ab : ℝ := apb ^ 2 / 4 + μ ^ 2
    let A0 : ℝ := γ * (2 - γ) / 4
    let A1 : ℝ := δ * (2 - δ) / 4
    let Aa : ℝ := ε * (2 - ε) / 4
    let B0 : ℝ := -q / a + γ * δ / 2 + γ * ε / (2 * a)
    let B1 : ℝ := (q - ab) / (a - 1) - γ * δ / 2 + δ * ε / (2 * (a - 1))
    let Ba : ℝ := (ab * a - q) / (a * (a - 1)) - γ * ε / (2 * a) - δ * ε / (2 * (a - 1))
    let P_heun : ℝ := A0 / x ^ 2 + A1 / (x - 1) ^ 2 + Aa / (x - a) ^ 2 + B0 / x + B1 / (x - 1) + Ba / (x - a)
    x ^ 2 * P_heun - 1 / 4 =
      μ ^ 2 + (B1 + 2 * A1) / (x - 1) + A1 / (x - 1) ^ 2 +
        (a ^ 2 * Ba + 2 * a * Aa) / (x - a) + a ^ 2 * Aa / (x - a) ^ 2 := by
  intro ε ab A0 A1 Aa B0 B1 Ba P_heun
  simp only [P_heun, B0, B1, Ba, A0, A1, Aa, ab, ε]
  field_simp [ha0, ha1, hx0, hx1, hxa]
  ring

/-- **Theorem 1.2b (Inter-Singularity `(1, a)` Sharp `ε ∉ [0, 2]` Obstruction):**
Whenever `ε < 0` or `2 < ε`, `A_a = ε(2 - ε)/4 < 0`, so `A_a / (a - x)^2` is unbounded below on `(1, a)`. -/
theorem general_heun_inter_singularity_obstruction {a ε : ℝ} (ha : 1 < a)
    (hε : ε < 0 ∨ 2 < ε) (M : ℝ) :
    ∃ x : ℝ, 1 < x ∧ x < a ∧ ε * (2 - ε) / 4 / (a - x) ^ 2 < M := by
  have hAa : ε * (2 - ε) / 4 < 0 := by
    rcases hε with h1 | h2 <;> nlinarith
  have hpos : 0 < -(ε * (2 - ε) / 4) := by linarith
  set B : ℝ := max (-M) 0 + 1 with hB_def
  have hB_pos : 0 < B := by positivity
  set d : ℝ := min ((a - 1) / 2) (Real.sqrt (-(ε * (2 - ε) / 4) / B)) with hd_def
  have hd_pos : 0 < d := lt_min (by linarith) (Real.sqrt_pos.mpr (div_pos hpos hB_pos))
  have hd_lt : d < a - 1 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hd_sq : d ^ 2 ≤ -(ε * (2 - ε) / 4) / B := by
    have hle : d ≤ Real.sqrt (-(ε * (2 - ε) / 4) / B) := min_le_right _ _
    have hsq := mul_self_le_mul_self (le_of_lt hd_pos) hle
    rw [Real.mul_self_sqrt (le_of_lt (div_pos hpos hB_pos))] at hsq
    simpa [sq] using hsq
  refine ⟨a - d, by linarith, by linarith, ?_⟩
  have hax : a - (a - d) = d := by ring
  rw [hax]
  have hbound : B ≤ -(ε * (2 - ε) / 4) / d ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hd_pos)]
    have := (le_div_iff₀ hB_pos).mp hd_sq
    linarith
  have hM : -M < B := by
    have : -M ≤ max (-M) 0 := le_max_left _ _
    linarith
  have hneg : ε * (2 - ε) / 4 / d ^ 2 = -(-(ε * (2 - ε) / 4) / d ^ 2) := by ring
  linarith

/-- **Theorem 1.2c (Darboux–Heun `x = sn^2(v | m)` Exact 4-Term Potential Identity):**
Under `x = sn^2(v | m)` (`m = 1/a ∈ (0, 1)`) and Fuchs' relation `ε = α + β - γ - δ + 1`, the
Liouville-transformed Heun potential `4 m (α β x - q) - f''(v)/f(v)` equals
`h_D + C₀ / x + C₁ / (1 - x) + C_a / (1 - m x) + C_∞ x` with exact symmetric exponent coefficients. -/
theorem darboux_heun_sn2_potential_identity
    {m q α β γ δ x : ℝ} (hx0 : x ≠ 0) (hx1 : 1 - x ≠ 0) (hxm : 1 - m * x ≠ 0) :
    let ε : ℝ := α + β - γ - δ + 1
    let g : ℝ := γ - 1 / 2
    let d0 : ℝ := δ - 1 / 2
    let e : ℝ := ε - 1 / 2
    let L : ℝ := g / (2 * x) + d0 / (2 * (x - 1)) + e * m / (2 * (m * x - 1))
    let dL : ℝ := -(g / (2 * x ^ 2)) - d0 / (2 * (x - 1) ^ 2) - e * m ^ 2 / (2 * (m * x - 1) ^ 2)
    let xpp_ratio : ℝ := (1 / x + 1 / (x - 1) + m / (m * x - 1)) / 2
    let xp2 : ℝ := 4 * x * (1 - x) * (1 - m * x)
    let P_darboux : ℝ := 4 * m * (α * β * x - q) - xp2 * (dL + L ^ 2 + L * xpp_ratio)
    let C0 : ℝ := 1 / 4 - (γ - 1) ^ 2
    let C1 : ℝ := (1 - m) * (1 / 4 - (δ - 1) ^ 2)
    let Ca : ℝ := -(1 - m) * (1 / 4 - (ε - 1) ^ 2)
    let Cinf : ℝ := m * (1 / 4 - (α - β) ^ 2)
    let hD : ℝ := -(4 * δ ^ 2 * m - 4 * δ ^ 2 - 8 * δ * γ - 8 * δ * m + 8 * δ -
        4 * ε ^ 2 * m + 4 * ε ^ 2 - 8 * ε * γ * m + 8 * ε * m - 8 * ε -
        4 * γ ^ 2 * m - 4 * γ ^ 2 + 8 * γ * m + 8 * γ + 16 * m * q - m - 1) / 4
    P_darboux = hD + C0 / x + C1 / (1 - x) + Ca / (1 - m * x) + Cinf * x := by
  intro ε g d0 e L dL xpp_ratio xp2 P_darboux C0 C1 Ca Cinf hD
  have hx1' : x - 1 ≠ 0 := by intro h; apply hx1; linarith
  have hxm' : m * x - 1 ≠ 0 := by intro h; apply hxm; linarith
  simp only [P_darboux, xp2, dL, L, xpp_ratio, g, d0, e, hD, C0, C1, Ca, Cinf, ε]
  field_simp [hx0, hx1, hx1', hxm, hxm']
  ring

/-- **Corollary 1.2d (Exact Lamé Recovery at `γ = δ = ε = 1/2`):**
At `γ = δ = 1/2`, `α = -ν/2`, `β = (ν + 1)/2`, Fuchs yields `ε = 1/2`, the singular coefficients
`C₀ = C₁ = C_a = 0` vanish identically, and `C_∞ = -m ν (ν + 1)`. -/
theorem darboux_recovers_lame {m ν q : ℝ} :
    let α : ℝ := -ν / 2
    let β : ℝ := (ν + 1) / 2
    let γ : ℝ := 1 / 2
    let δ : ℝ := 1 / 2
    let ε : ℝ := α + β - γ - δ + 1
    ε = 1 / 2 ∧
      (1 / 4 - (γ - 1) ^ 2 = 0) ∧
      ((1 - m) * (1 / 4 - (δ - 1) ^ 2) = 0) ∧
      (-(1 - m) * (1 / 4 - (ε - 1) ^ 2) = 0) ∧
      (m * (1 / 4 - (α - β) ^ 2) = -m * ν * (ν + 1)) ∧
      (-(4 * δ ^ 2 * m - 4 * δ ^ 2 - 8 * δ * γ - 8 * δ * m + 8 * δ -
          4 * ε ^ 2 * m + 4 * ε ^ 2 - 8 * ε * γ * m + 8 * ε * m - 8 * ε -
          4 * γ ^ 2 * m - 4 * γ ^ 2 + 8 * γ * m + 8 * γ + 16 * m * q - m - 1) / 4 =
        -4 * m * q) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- **Theorem 1.2e (Whittaker–Hill Exact Trigonometric Split & `a - b - 7 c > 0` Admissibility):**
`a + b cos(2 v) + c cos(4 v) = (a + b + c) - (2 b + 8 c) sin^2 v + 8 c sin^4 v`;
when `b ≥ 0`, `c ≥ 0`, and `a - b - 7 c > 0`, `P₋(v) = (a + b + c) - (2 b + 8 c) sin^2 v ≥ a - b - 7 c`
and `P₊(v) + (a - b - 7 c) > 0` for all `v ∈ ℝ`. -/
theorem whittaker_hill_trig_split (a b c v : ℝ) :
    a + b * Real.cos (2 * v) + c * Real.cos (4 * v) =
      (a + b + c) - (2 * b + 8 * c) * (Real.sin v) ^ 2 + 8 * c * (Real.sin v) ^ 4 := by
  have h2 : Real.cos (2 * v) = 1 - 2 * (Real.sin v) ^ 2 := by
    rw [Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq v]
  have h4 : Real.cos (4 * v) = 1 - 8 * (Real.sin v) ^ 2 + 8 * (Real.sin v) ^ 4 := by
    have h4a : Real.cos (4 * v) = 2 * (Real.cos (2 * v)) ^ 2 - 1 := by
      have : (4 : ℝ) * v = 2 * (2 * v) := by ring
      rw [this, Real.cos_two_mul]
    rw [h4a, h2]
    ring
  rw [h2, h4]
  ring

theorem whittaker_hill_split_admissible {a b c v : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hΛ : 0 < a - b - 7 * c) :
    a - b - 7 * c ≤ (a + b + c) - (2 * b + 8 * c) * (Real.sin v) ^ 2 ∧
      0 < 8 * c * (Real.sin v) ^ 4 + (a - b - 7 * c) := by
  have hs2 : (Real.sin v) ^ 2 ≤ 1 := Real.sin_sq_le_one v
  have hs4 : 0 ≤ (Real.sin v) ^ 4 := by positivity
  constructor
  · nlinarith
  · nlinarith

/-! ## Part 3: Abstract Hyperbolic Split-DSP (`w'' - Q w = 0`, Theorem 1.3) -/

/-- **Theorem 1.3a (Abstract Hyperbolic Split-DSP Upper Monotonicity `ℰ_up'(t) ≤ 0`):**
For any solution of `w''(t) = (Q₋(t) + Q₊(t)) w(t)` with `Q₋' ≤ 0 ≤ Q₊'`, `Λ₊ ≤ Q₋(t)`,
`Q₊(t) + Λ₊ > 0`, `Q₊(a) + Λ₊ > 0`, and `Φ'(t) ≥ √(Q₋(t) + Q₊(t))`, we have `ℰ_up'(t) ≤ 0`. -/
theorem hyperbolic_sdsp_upper_deriv
    {Qminus Qplus Φ w w' : ℝ → ℝ} {Qm' Qp' Φ' Λp a t : ℝ}
    (hQm : HasDerivAt Qminus Qm' t) (hQp : HasDerivAt Qplus Qp' t)
    (hΦ : HasDerivAt Φ Φ' t)
    (hw : HasDerivAt w (w' t) t) (hw' : HasDerivAt w' ((Qminus t + Qplus t) * w t) t)
    (hQm'_le : Qm' ≤ 0) (hQp'_ge : 0 ≤ Qp')
    (hΛp_le : Λp ≤ Qminus t) (hDp_pos : 0 < Qplus t + Λp) (hDpa_pos : 0 < Qplus a + Λp)
    (hΦ'_ge : Real.sqrt (Qminus t + Qplus t) ≤ Φ') :
    let Q : ℝ → ℝ := fun x => Qminus x + Qplus x
    let H : ℝ := Q t * (w t) ^ 2 + (w' t) ^ 2
    let derivVal : ℝ :=
      Real.exp (-2 * Φ t) * ((Qplus a + Λp) / (Qplus t + Λp) ^ 2) *
        ((-2 * Φ' * H + 4 * Q t * w t * w' t) * (Qplus t + Λp) +
          (Qm' * (Qplus t + Λp) - (Qminus t - Λp) * Qp') * (w t) ^ 2 - Qp' * (w' t) ^ 2)
    HasDerivAt (hypUpperEnergy Q Qplus Φ Λp a w w') derivVal t ∧ derivVal ≤ 0 := by
  intro Q H derivVal
  have hQ_pos : 0 < Q t := by simp only [Q]; linarith
  have hDp_ne : Qplus t + Λp ≠ 0 := ne_of_gt hDp_pos
  have hQ_d : HasDerivAt Q (Qm' + Qp') t := hQm.fun_add hQp
  have hw2 : HasDerivAt (fun x => (w x) ^ 2) (2 * w t * w' t) t := by
    refine (hw.fun_pow 2).congr_deriv ?_; ring
  have hw'2 : HasDerivAt (fun x => (w' x) ^ 2) (2 * w' t * (Q t * w t)) t := by
    refine (hw'.fun_pow 2).congr_deriv ?_; simp only [Q]; ring
  have hH_d : HasDerivAt (fun x => Q x * (w x) ^ 2 + (w' x) ^ 2)
      ((Qm' + Qp') * (w t) ^ 2 + 4 * Q t * w t * w' t) t := by
    refine ((hQ_d.fun_mul hw2).fun_add hw'2).congr_deriv ?_; ring
  have hD_d : HasDerivAt (fun x => Qplus x + Λp) Qp' t := by simpa using hQp.add_const Λp
  have hExp_d : HasDerivAt (fun x => Real.exp (-2 * Φ x))
      (Real.exp (-2 * Φ t) * (-2 * Φ')) t := by
    have h1 : HasDerivAt (fun x => -2 * Φ x) (-2 * Φ') t := hΦ.const_mul (-2)
    simpa using h1.exp
  have hQuot_d : HasDerivAt (fun x => (Q x * (w x) ^ 2 + (w' x) ^ 2) / (Qplus x + Λp))
      ((((Qm' + Qp') * (w t) ^ 2 + 4 * Q t * w t * w' t) * (Qplus t + Λp) - H * Qp') /
        (Qplus t + Λp) ^ 2) t :=
    hH_d.fun_div hD_d hDp_ne
  have hEq : hypUpperEnergy Q Qplus Φ Λp a w w' =
      fun x => (Qplus a + Λp) * (Real.exp (-2 * Φ x) *
        ((Q x * (w x) ^ 2 + (w' x) ^ 2) / (Qplus x + Λp))) := by
    funext x; unfold hypUpperEnergy; ring
  have hDeriv : HasDerivAt (hypUpperEnergy Q Qplus Φ Λp a w w') derivVal t := by
    rw [hEq]
    refine ((hExp_d.fun_mul hQuot_d).const_mul (Qplus a + Λp)).congr_deriv ?_
    simp only [derivVal, H, Q]
    field_simp [hDp_ne]
    ring
  have hNonpos : derivVal ≤ 0 := by
    simp only [derivVal]
    have hfac : 0 ≤ Real.exp (-2 * Φ t) * ((Qplus a + Λp) / (Qplus t + Λp) ^ 2) := by positivity
    have hH_ge : 0 ≤ H := by simp only [H]; positivity
    have hAMGM : 2 * Real.sqrt (Q t) * w t * w' t ≤ H := by
      have hsq : 0 ≤ (Real.sqrt (Q t) * w t - w' t) ^ 2 := sq_nonneg _
      have hsqQ : (Real.sqrt (Q t)) ^ 2 = Q t := Real.sq_sqrt (le_of_lt hQ_pos)
      simp only [H]
      nlinarith
    have h4Q : 4 * Q t * w t * w' t ≤ 2 * Real.sqrt (Q t) * H := by
      have hsqQ : (Real.sqrt (Q t)) ^ 2 = Q t := Real.sq_sqrt (le_of_lt hQ_pos)
      have hmul := mul_le_mul_of_nonneg_left hAMGM (by positivity : 0 ≤ 2 * Real.sqrt (Q t))
      have hrew : 2 * Real.sqrt (Q t) * (2 * Real.sqrt (Q t) * w t * w' t) = 4 * Q t * w t * w' t := by
        calc
          2 * Real.sqrt (Q t) * (2 * Real.sqrt (Q t) * w t * w' t) =
              4 * (Real.sqrt (Q t)) ^ 2 * w t * w' t := by ring
          _ = 4 * Q t * w t * w' t := by rw [hsqQ]
      linarith
    have ht1 : (-2 * Φ' * H + 4 * Q t * w t * w' t) * (Qplus t + Λp) ≤ 0 := by
      have hsub : -2 * Φ' * H + 4 * Q t * w t * w' t ≤ 0 := by
        have hphi : 2 * Real.sqrt (Q t) * H ≤ 2 * Φ' * H := by
          have : Real.sqrt (Q t) ≤ Φ' := hΦ'_ge
          nlinarith
        linarith
      exact mul_nonpos_of_nonpos_of_nonneg hsub (le_of_lt hDp_pos)
    have ht2 : (Qm' * (Qplus t + Λp) - (Qminus t - Λp) * Qp') * (w t) ^ 2 ≤ 0 := by
      have hc1 : Qm' * (Qplus t + Λp) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hQm'_le (le_of_lt hDp_pos)
      have hc2 : 0 ≤ (Qminus t - Λp) * Qp' := mul_nonneg (by linarith) hQp'_ge
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
    have ht3 : 0 ≤ Qp' * (w' t) ^ 2 := mul_nonneg hQp'_ge (sq_nonneg _)
    exact mul_nonpos_of_nonneg_of_nonpos hfac (by linarith)
  exact ⟨hDeriv, hNonpos⟩

/-- **Theorem 1.3b (Abstract Hyperbolic Split-DSP Lower Monotonicity `ℰ_lo'(t) ≥ 0`):**
Under `Q₋' ≤ 0 ≤ Q₊'`, `Λ₋ ≤ Q₊(t)`, `Q₋(t) + Λ₋ > 0`, `Q₋(a) + Λ₋ > 0`, and
`Φ'(t) ≥ √(Q₋(t) + Q₊(t))`, we have `ℰ_lo'(t) ≥ 0`. -/
theorem hyperbolic_sdsp_lower_deriv
    {Qminus Qplus Φ w w' : ℝ → ℝ} {Qm' Qp' Φ' Λm a t : ℝ}
    (hQm : HasDerivAt Qminus Qm' t) (hQp : HasDerivAt Qplus Qp' t)
    (hΦ : HasDerivAt Φ Φ' t)
    (hw : HasDerivAt w (w' t) t) (hw' : HasDerivAt w' ((Qminus t + Qplus t) * w t) t)
    (hQm'_le : Qm' ≤ 0) (hQp'_ge : 0 ≤ Qp')
    (hΛm_le : Λm ≤ Qplus t) (hDm_pos : 0 < Qminus t + Λm) (hDma_pos : 0 < Qminus a + Λm)
    (hΦ'_ge : Real.sqrt (Qminus t + Qplus t) ≤ Φ') :
    let Q : ℝ → ℝ := fun x => Qminus x + Qplus x
    let H : ℝ := Q t * (w t) ^ 2 + (w' t) ^ 2
    let derivVal : ℝ :=
      Real.exp (2 * Φ t) * ((Qminus a + Λm) / (Qminus t + Λm) ^ 2) *
        ((2 * Φ' * H + 4 * Q t * w t * w' t) * (Qminus t + Λm) +
          (Qp' * (Qminus t + Λm) + (Λm - Qplus t) * Qm') * (w t) ^ 2 - Qm' * (w' t) ^ 2)
    HasDerivAt (hypLowerEnergy Q Qminus Φ Λm a w w') derivVal t ∧ 0 ≤ derivVal := by
  intro Q H derivVal
  have hQ_pos : 0 < Q t := by simp only [Q]; linarith
  have hDm_ne : Qminus t + Λm ≠ 0 := ne_of_gt hDm_pos
  have hQ_d : HasDerivAt Q (Qm' + Qp') t := hQm.fun_add hQp
  have hw2 : HasDerivAt (fun x => (w x) ^ 2) (2 * w t * w' t) t := by
    refine (hw.fun_pow 2).congr_deriv ?_; ring
  have hw'2 : HasDerivAt (fun x => (w' x) ^ 2) (2 * w' t * (Q t * w t)) t := by
    refine (hw'.fun_pow 2).congr_deriv ?_; simp only [Q]; ring
  have hH_d : HasDerivAt (fun x => Q x * (w x) ^ 2 + (w' x) ^ 2)
      ((Qm' + Qp') * (w t) ^ 2 + 4 * Q t * w t * w' t) t := by
    refine ((hQ_d.fun_mul hw2).fun_add hw'2).congr_deriv ?_; ring
  have hD_d : HasDerivAt (fun x => Qminus x + Λm) Qm' t := by simpa using hQm.add_const Λm
  have hExp_d : HasDerivAt (fun x => Real.exp (2 * Φ x))
      (Real.exp (2 * Φ t) * (2 * Φ')) t := by
    have h1 : HasDerivAt (fun x => 2 * Φ x) (2 * Φ') t := hΦ.const_mul 2
    simpa using h1.exp
  have hQuot_d : HasDerivAt (fun x => (Q x * (w x) ^ 2 + (w' x) ^ 2) / (Qminus x + Λm))
      ((((Qm' + Qp') * (w t) ^ 2 + 4 * Q t * w t * w' t) * (Qminus t + Λm) - H * Qm') /
        (Qminus t + Λm) ^ 2) t :=
    hH_d.fun_div hD_d hDm_ne
  have hEq : hypLowerEnergy Q Qminus Φ Λm a w w' =
      fun x => (Qminus a + Λm) * (Real.exp (2 * Φ x) *
        ((Q x * (w x) ^ 2 + (w' x) ^ 2) / (Qminus x + Λm))) := by
    funext x; unfold hypLowerEnergy; ring
  have hDeriv : HasDerivAt (hypLowerEnergy Q Qminus Φ Λm a w w') derivVal t := by
    rw [hEq]
    refine ((hExp_d.fun_mul hQuot_d).const_mul (Qminus a + Λm)).congr_deriv ?_
    simp only [derivVal, H, Q]
    field_simp [hDm_ne]
    ring
  have hNonneg : 0 ≤ derivVal := by
    simp only [derivVal]
    have hfac : 0 ≤ Real.exp (2 * Φ t) * ((Qminus a + Λm) / (Qminus t + Λm) ^ 2) := by positivity
    have hH_ge : 0 ≤ H := by simp only [H]; positivity
    have hAMGM : -(H) ≤ 2 * Real.sqrt (Q t) * w t * w' t := by
      have hsq : 0 ≤ (Real.sqrt (Q t) * w t + w' t) ^ 2 := sq_nonneg _
      have hsqQ : (Real.sqrt (Q t)) ^ 2 = Q t := Real.sq_sqrt (le_of_lt hQ_pos)
      simp only [H]
      nlinarith
    have h4Q : -(2 * Real.sqrt (Q t) * H) ≤ 4 * Q t * w t * w' t := by
      have hsqQ : (Real.sqrt (Q t)) ^ 2 = Q t := Real.sq_sqrt (le_of_lt hQ_pos)
      have hmul := mul_le_mul_of_nonneg_left hAMGM (by positivity : 0 ≤ 2 * Real.sqrt (Q t))
      have hrew : 2 * Real.sqrt (Q t) * (2 * Real.sqrt (Q t) * w t * w' t) = 4 * Q t * w t * w' t := by
        calc
          2 * Real.sqrt (Q t) * (2 * Real.sqrt (Q t) * w t * w' t) =
              4 * (Real.sqrt (Q t)) ^ 2 * w t * w' t := by ring
          _ = 4 * Q t * w t * w' t := by rw [hsqQ]
      linarith
    have ht1 : 0 ≤ (2 * Φ' * H + 4 * Q t * w t * w' t) * (Qminus t + Λm) := by
      have hsum : 0 ≤ 2 * Φ' * H + 4 * Q t * w t * w' t := by
        have hphi : 2 * Real.sqrt (Q t) * H ≤ 2 * Φ' * H := by
          have : Real.sqrt (Q t) ≤ Φ' := hΦ'_ge
          nlinarith
        linarith
      exact mul_nonneg hsum (le_of_lt hDm_pos)
    have ht2 : 0 ≤ (Qp' * (Qminus t + Λm) + (Λm - Qplus t) * Qm') * (w t) ^ 2 := by
      have hc1 : 0 ≤ Qp' * (Qminus t + Λm) := mul_nonneg hQp'_ge (le_of_lt hDm_pos)
      have hc2 : 0 ≤ (Λm - Qplus t) * Qm' := mul_nonneg_of_nonpos_of_nonpos (by linarith) hQm'_le
      exact mul_nonneg (by linarith) (sq_nonneg _)
    have ht3 : 0 ≤ -(Qm' * (w' t) ^ 2) := by
      have : Qm' * (w' t) ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hQm'_le (sq_nonneg _)
      linarith
    exact mul_nonneg hfac (by linarith)
  exact ⟨hDeriv, hNonneg⟩

/-! ## Part 4: Two-Sided Shifted Langer-`I₀` Gamow Inequalities & Slepian Phase Bounds -/

private lemma sinh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.sinh x := by
  rw [Real.sinh_eq]
  have h1 : Real.exp (-x) < Real.exp x := Real.exp_lt_exp.mpr (by linarith)
  linarith

private lemma sinh_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.sinh x := by
  rw [Real.sinh_eq]
  have h1 : Real.exp (-x) ≤ Real.exp x := Real.exp_le_exp.mpr (by linarith)
  linarith

private lemma sinh_gt_self {θ : ℝ} (hθ : 0 < θ) : θ < Real.sinh θ := by
  have hmono : StrictMonoOn (fun x => Real.sinh x - x) (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ ?_
    · exact (Real.continuous_sinh.sub continuous_id).continuousOn
    · intro x hx
      have hx' : 0 < x := by simpa [interior_Ici] using hx
      have hd : HasDerivAt (fun u => Real.sinh u - u) (Real.cosh x - 1) x :=
        (Real.hasDerivAt_sinh x).sub (hasDerivAt_id x)
      rw [hd.deriv]
      have h1 : 1 < Real.cosh x := by
        have hch : Real.cosh x = (Real.exp x + Real.exp (-x)) / 2 := Real.cosh_eq x
        rw [hch]
        have he : 1 < Real.exp x := Real.one_lt_exp_iff.mpr hx'
        have hinv : Real.exp (-x) = (Real.exp x)⁻¹ := Real.exp_neg x
        rw [hinv]
        have hexp_pos : 0 < Real.exp x := Real.exp_pos x
        have : 0 < (Real.exp x - 1) ^ 2 := sq_pos_of_pos (by linarith)
        field_simp [ne_of_gt hexp_pos]
        nlinarith
      linarith
  have hlt := hmono (by simp : (0 : ℝ) ∈ Set.Ici 0) (le_of_lt hθ) hθ
  simp only [Real.sinh_zero, sub_zero] at hlt
  linarith

private lemma nonneg_of_deriv_nonneg {f f' : ℝ → ℝ}
    (hf : ∀ x ≥ 0, HasDerivAt f (f' x) x) (h0 : 0 ≤ f 0) (hd : ∀ x ≥ 0, 0 ≤ f' x) :
    ∀ x ≥ 0, 0 ≤ f x := by
  intro x hx
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · intro y hy; exact (hf y hy).continuousAt.continuousWithinAt
    · intro y hy
      have hy' : 0 ≤ y := le_of_lt (by simpa [interior_Ici] using hy)
      exact (hf y hy').differentiableAt.differentiableWithinAt
    · intro y hy
      have hy' : 0 ≤ y := le_of_lt (by simpa [interior_Ici] using hy)
      rw [(hf y hy').deriv]
      exact hd y hy'
  exact le_trans h0 (hmono (by simp : (0 : ℝ) ∈ Set.Ici 0) hx hx)

private lemma hasDerivAt_cosh_two_mul (x : ℝ) :
    HasDerivAt (fun u => Real.cosh (2 * u)) (2 * Real.sinh (2 * x)) x := by
  have hlin : HasDerivAt (fun u : ℝ => 2 * u) 2 x := by
    simpa using (hasDerivAt_id x).const_mul 2
  have hcomp := (Real.hasDerivAt_cosh (2 * x)).comp x hlin
  refine hcomp.congr_deriv ?_
  ring

private lemma hasDerivAt_sinh_two_mul (x : ℝ) :
    HasDerivAt (fun u => Real.sinh (2 * u)) (2 * Real.cosh (2 * x)) x := by
  have hlin : HasDerivAt (fun u : ℝ => 2 * u) 2 x := by
    simpa using (hasDerivAt_id x).const_mul 2
  have hcomp := (Real.hasDerivAt_sinh (2 * x)).comp x hlin
  refine hcomp.congr_deriv ?_
  ring

/-- **Theorem 1.4a (Elementary Shifted Langer Potential Inequality):**
For all `θ > 0`, `1/4 - 1/(4 sinh^2 θ) ≤ 1/3 - 1/(4 θ^2)`.
Proved via the 4th derivative `g''''(θ) = 8 θ^2 cosh(2 θ) + 32 θ sinh(2 θ) ≥ 0`. -/
theorem sinh_sq_shift_ineq {θ : ℝ} (hθ : 0 < θ) :
    1 / 4 - 1 / (4 * (Real.sinh θ) ^ 2) ≤ 1 / 3 - 1 / (4 * θ ^ 2) := by
  let g3 : ℝ → ℝ := fun x => 12 * x * Real.cosh (2 * x) + (4 * x ^ 2 - 6) * Real.sinh (2 * x)
  let g2 : ℝ → ℝ := fun x => (2 * x ^ 2 - 5) * Real.cosh (2 * x) + 4 * x * Real.sinh (2 * x) + 5
  let g1 : ℝ → ℝ := fun x => 2 * x * (Real.sinh x) ^ 2 + (x ^ 2 - 3) * Real.sinh (2 * x) + 6 * x
  let g0 : ℝ → ℝ := fun x => (x ^ 2 - 3) * (Real.sinh x) ^ 2 + 3 * x ^ 2
  have hg3 : ∀ x ≥ 0, 0 ≤ g3 x := by
    refine nonneg_of_deriv_nonneg (f' := fun x => 8 * x ^ 2 * Real.cosh (2 * x) + 32 * x * Real.sinh (2 * x)) ?_ ?_ ?_
    · intro x _
      have hc := hasDerivAt_cosh_two_mul x
      have hs := hasDerivAt_sinh_two_mul x
      have h1 : HasDerivAt (fun u => 12 * u) 12 x := by simpa using (hasDerivAt_id x).const_mul 12
      have h2 : HasDerivAt (fun u => 4 * u ^ 2 - 6) (8 * x) x := by
        refine (((hasDerivAt_pow 2 x).const_mul 4).sub_const 6).congr_deriv ?_; ring
      refine ((h1.fun_mul hc).fun_add (h2.fun_mul hs)).congr_deriv ?_
      ring
    · simp [g3]
    · intro x hx
      have hc : 0 ≤ Real.cosh (2 * x) := le_of_lt (Real.cosh_pos _)
      have hs : 0 ≤ Real.sinh (2 * x) := sinh_nonneg_of_nonneg (by linarith)
      positivity
  have hg2 : ∀ x ≥ 0, 0 ≤ g2 x := by
    refine nonneg_of_deriv_nonneg (f' := g3) ?_ ?_ hg3
    · intro x _
      have hc := hasDerivAt_cosh_two_mul x
      have hs := hasDerivAt_sinh_two_mul x
      have h1 : HasDerivAt (fun u => 2 * u ^ 2 - 5) (4 * x) x := by
        refine (((hasDerivAt_pow 2 x).const_mul 2).sub_const 5).congr_deriv ?_; ring
      have h2 : HasDerivAt (fun u => 4 * u) 4 x := by simpa using (hasDerivAt_id x).const_mul 4
      refine (((h1.fun_mul hc).fun_add (h2.fun_mul hs)).add_const 5).congr_deriv ?_
      simp only [g3]; ring
    · simp [g2]
  have hg1 : ∀ x ≥ 0, 0 ≤ g1 x := by
    refine nonneg_of_deriv_nonneg (f' := g2) ?_ ?_ hg2
    · intro x _
      have hs2 : HasDerivAt (fun u => (Real.sinh u) ^ 2) (Real.sinh (2 * x)) x := by
        have h1 : HasDerivAt (fun u => (Real.sinh u) ^ 2) (2 * Real.sinh x * Real.cosh x) x := by
          refine ((Real.hasDerivAt_sinh x).pow 2).congr_deriv ?_; ring
        refine h1.congr_deriv ?_
        rw [Real.sinh_two_mul]
      have hs2x := hasDerivAt_sinh_two_mul x
      have h1 : HasDerivAt (fun u => 2 * u) 2 x := by simpa using (hasDerivAt_id x).const_mul 2
      have h2 : HasDerivAt (fun u => u ^ 2 - 3) (2 * x) x := by
        refine ((hasDerivAt_pow 2 x).sub_const 3).congr_deriv ?_; ring
      have h3 : HasDerivAt (fun u => 6 * u) 6 x := by simpa using (hasDerivAt_id x).const_mul 6
      refine (((h1.fun_mul hs2).fun_add (h2.fun_mul hs2x)).fun_add h3).congr_deriv ?_
      simp only [g2]
      have hch2 : Real.cosh (2 * x) = 2 * (Real.sinh x) ^ 2 + 1 := by
        rw [Real.cosh_two_mul]
        have hsq := Real.cosh_sq_sub_sinh_sq x
        linarith
      linarith
    · simp [g1]
  have hg0 : ∀ x ≥ 0, 0 ≤ g0 x := by
    refine nonneg_of_deriv_nonneg (f' := g1) ?_ ?_ hg1
    · intro x _
      have hs2 : HasDerivAt (fun u => (Real.sinh u) ^ 2) (Real.sinh (2 * x)) x := by
        have h1 : HasDerivAt (fun u => (Real.sinh u) ^ 2) (2 * Real.sinh x * Real.cosh x) x := by
          refine ((Real.hasDerivAt_sinh x).pow 2).congr_deriv ?_; ring
        refine h1.congr_deriv ?_
        rw [Real.sinh_two_mul]
      have h1 : HasDerivAt (fun u => u ^ 2 - 3) (2 * x) x := by
        refine ((hasDerivAt_pow 2 x).sub_const 3).congr_deriv ?_; ring
      have h2 : HasDerivAt (fun u => 3 * u ^ 2) (6 * x) x := by
        refine ((hasDerivAt_pow 2 x).const_mul 3).congr_deriv ?_; ring
      refine ((h1.fun_mul hs2).fun_add h2).congr_deriv ?_
      simp only [g1]
    · simp [g0]
  have hmain : 0 ≤ (θ ^ 2 - 3) * (Real.sinh θ) ^ 2 + 3 * θ ^ 2 := hg0 θ (le_of_lt hθ)
  have hsh_pos : 0 < Real.sinh θ := sinh_pos_of_pos hθ
  have hsh_ne : Real.sinh θ ≠ 0 := ne_of_gt hsh_pos
  have hθ_ne : θ ≠ 0 := ne_of_gt hθ
  rw [← sub_nonneg]
  have hrew :
      (1 / 3 - 1 / (4 * θ ^ 2)) - (1 / 4 - 1 / (4 * (Real.sinh θ) ^ 2)) =
        ((θ ^ 2 - 3) * (Real.sinh θ) ^ 2 + 3 * θ ^ 2) / (12 * θ ^ 2 * (Real.sinh θ) ^ 2) := by
    field_simp [hsh_ne, hθ_ne]
    ring
  rw [hrew]
  exact div_nonneg hmain (by positivity)

/-- **Theorem 1.4b (Elementary `coth` Upper Bound):**
For all `θ > 0`, `cosh θ / sinh θ ≤ 1 / θ + θ / 3`. -/
theorem coth_le_inv_add_third {θ : ℝ} (hθ : 0 < θ) :
    Real.cosh θ / Real.sinh θ ≤ 1 / θ + θ / 3 := by
  have hinner : ∀ x ≥ 0, 0 ≤ x * Real.cosh x - Real.sinh x := by
    refine nonneg_of_deriv_nonneg (f' := fun x => x * Real.sinh x) ?_ (by simp) ?_
    · intro x _
      refine (((hasDerivAt_id x).fun_mul (Real.hasDerivAt_cosh x)).fun_sub (Real.hasDerivAt_sinh x)).congr_deriv ?_
      simp only [id_eq]; ring
    · intro x hx
      exact mul_nonneg hx (sinh_nonneg_of_nonneg hx)
  have hmain : ∀ x ≥ 0, 0 ≤ x ^ 2 * Real.sinh x - 3 * x * Real.cosh x + 3 * Real.sinh x := by
    refine nonneg_of_deriv_nonneg (f' := fun x => x * (x * Real.cosh x - Real.sinh x)) ?_ (by simp) ?_
    · intro x _
      have h1 : HasDerivAt (fun u => u ^ 2 * Real.sinh u) (2 * x * Real.sinh x + x ^ 2 * Real.cosh x) x := by
        refine ((hasDerivAt_pow 2 x).fun_mul (Real.hasDerivAt_sinh x)).congr_deriv ?_; ring
      have h2 : HasDerivAt (fun u => 3 * u * Real.cosh u) (3 * Real.cosh x + 3 * x * Real.sinh x) x := by
        have ha : HasDerivAt (fun u => 3 * u) 3 x := by simpa using (hasDerivAt_id x).const_mul 3
        refine (ha.fun_mul (Real.hasDerivAt_cosh x)).congr_deriv ?_; ring
      have h3 : HasDerivAt (fun u => 3 * Real.sinh u) (3 * Real.cosh x) x :=
        (Real.hasDerivAt_sinh x).const_mul 3
      refine ((h1.fun_sub h2).fun_add h3).congr_deriv ?_; ring
    · intro x hx
      exact mul_nonneg hx (hinner x hx)
  have h0 := hmain θ (le_of_lt hθ)
  have hsh_pos : 0 < Real.sinh θ := sinh_pos_of_pos hθ
  have hsh_ne : Real.sinh θ ≠ 0 := ne_of_gt hsh_pos
  have hθ_ne : θ ≠ 0 := ne_of_gt hθ
  rw [← sub_nonneg]
  have hrew :
      (1 / θ + θ / 3) - Real.cosh θ / Real.sinh θ =
        (θ ^ 2 * Real.sinh θ - 3 * θ * Real.cosh θ + 3 * Real.sinh θ) / (3 * θ * Real.sinh θ) := by
    field_simp [hsh_ne, hθ_ne]
    ring
  rw [hrew]
  exact div_nonneg h0 (by positivity)

/-- **Theorem 1.4c (WKB-Riccati / Schwarzian Upper Differential Inequality):**
For `S = R + 1/3 > 0`, `S'' ≤ 0`, `θ > 0`, and `Θ̂ ≥ θ √S > 0`, the Shifted Langer-`I₀` comparison
potential dominates `R + 1/4 - 1/(4 sinh^2 θ)`. -/
theorem langer_upper_schwarzian_ineq {S S' S'' θ Th : ℝ}
    (hS : 0 < S) (hS'' : S'' ≤ 0) (hθ : 0 < θ) (hTh : θ * Real.sqrt S ≤ Th) :
    (S - 1 / 3) + 1 / 4 - 1 / (4 * (Real.sinh θ) ^ 2) ≤
      S - S / (4 * Th ^ 2) + 5 * S' ^ 2 / (16 * S ^ 2) - S'' / (4 * S) := by
  have hshift := sinh_sq_shift_ineq hθ
  have hsqS : (Real.sqrt S) ^ 2 = S := Real.sq_sqrt (le_of_lt hS)
  have hTh_pos : 0 < Th := lt_of_lt_of_le (mul_pos hθ (Real.sqrt_pos.mpr hS)) hTh
  have hTh_sq : θ ^ 2 * S ≤ Th ^ 2 := by
    have hmul := mul_self_le_mul_self (le_of_lt (mul_pos hθ (Real.sqrt_pos.mpr hS))) hTh
    nlinarith [hsqS]
  have hfrac : S / (4 * Th ^ 2) ≤ 1 / (4 * θ ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hsch1 : 0 ≤ 5 * S' ^ 2 / (16 * S ^ 2) := by positivity
  have hsch2 : 0 ≤ -(S'' / (4 * S)) := by
    have : S'' / (4 * S) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hS'' (by linarith)
    linarith
  linarith

/-- **Theorem 1.4d (Unconditional `cosh`/`sinh` Riccati Lower Differential Inequality):**
For concave decreasing `g > 0` (`g' ≤ 0`, `θ g ≤ Φ ≤ θ g - (1/2) θ^2 g'`, `r_I ≥ 0`),
the exact Liouville potential `R + 1/4 - 1/(4 sinh^2 θ)` dominates the lower Langer comparison potential
`R - g^2/(4 Φ^2) + (1/(2 Φ) + r_I) g'`. -/
theorem langer_lower_uncond_riccati_ineq {g g' θ Φ rI : ℝ}
    (hg : 0 < g) (hg' : g' ≤ 0) (hθ : 0 < θ) (hΦ_lo : θ * g ≤ Φ)
    (hΦ_hi : Φ ≤ θ * g - (1 / 2) * θ ^ 2 * g') (hrI : 0 ≤ rI) :
    -(g ^ 2 / (4 * Φ ^ 2)) + (1 / (2 * Φ) + rI) * g' ≤ 1 / 4 - 1 / (4 * (Real.sinh θ) ^ 2) := by
  have hΦ_pos : 0 < Φ := lt_of_lt_of_le (mul_pos hθ hg) hΦ_lo
  have hsh_gt : θ < Real.sinh θ := sinh_gt_self hθ
  have hsh_sq : θ ^ 2 < (Real.sinh θ) ^ 2 := by nlinarith
  have hsinh_term : -(1 / (4 * θ ^ 2)) ≤ 1 / 4 - 1 / (4 * (Real.sinh θ) ^ 2) := by
    have : 1 / (4 * (Real.sinh θ) ^ 2) ≤ 1 / (4 * θ ^ 2) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    linarith
  have halg : Φ ^ 2 ≤ θ ^ 2 * (g ^ 2 - 2 * Φ * g') := by
    have h1 : 4 * Φ * (Φ - θ * g) ≤ -2 * θ ^ 2 * Φ * g' := by nlinarith
    have h2 : 0 ≤ (Φ - θ * g) * (3 * Φ - θ * g) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hcore : -(g ^ 2 / (4 * Φ ^ 2)) + g' / (2 * Φ) ≤ -(1 / (4 * θ ^ 2)) := by
    rw [← sub_nonneg]
    have hrew :
        -(1 / (4 * θ ^ 2)) - (-(g ^ 2 / (4 * Φ ^ 2)) + g' / (2 * Φ)) =
          (θ ^ 2 * (g ^ 2 - 2 * Φ * g') - Φ ^ 2) / (4 * θ ^ 2 * Φ ^ 2) := by
      field_simp [ne_of_gt hθ, ne_of_gt hΦ_pos]
      ring
    rw [hrew]
    exact div_nonneg (by linarith) (by positivity)
  have hrI_term : rI * g' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hrI hg'
  have hsplit : (1 / (2 * Φ) + rI) * g' = g' / (2 * Φ) + rI * g' := by ring
  linarith

/-- **Theorem 1.4e (Sharp `I₀(Φ)` Riccati Lower Inequality under `|Δ| ≤ Q'(1)`):**
Whenever `0 < Φ ≤ θ g - (1/3) θ^2 g'` (`g''' ≤ 0`) and `θ g^2 + 2 g g' ≤ 0` (`θ R + R' ≤ 0`,
automatic for `|Δ| ≤ Q'(1)`), we have `cosh θ / sinh θ + g'/g ≤ g / Φ`. -/
theorem langer_lower_sharp_I0_ineq {g g' θ Φ : ℝ}
    (hg : 0 < g) (hg' : g' ≤ 0) (hθ : 0 < θ) (hΦ_pos : 0 < Φ)
    (hΦ_hi : Φ ≤ θ * g - (1 / 3) * θ ^ 2 * g') (hK : θ * g ^ 2 + 2 * g * g' ≤ 0) :
    Real.cosh θ / Real.sinh θ + g' / g ≤ g / Φ := by
  have hcoth := coth_le_inv_add_third hθ
  have hbr : 1 / θ + θ / 3 + g' / g ≤ g / Φ := by
    by_cases hsign : 1 / θ + θ / 3 + g' / g ≤ 0
    · have : 0 < g / Φ := div_pos hg hΦ_pos
      linarith
    · have hpos : 0 < 1 / θ + θ / 3 + g' / g := lt_of_not_ge hsign
      rw [le_div_iff₀ hΦ_pos]
      have hmul : Φ * (1 / θ + θ / 3 + g' / g) ≤
          (θ * g - (1 / 3) * θ ^ 2 * g') * (1 / θ + θ / 3 + g' / g) :=
        mul_le_mul_of_nonneg_right hΦ_hi (le_of_lt hpos)
      have hid :
          (θ * g - (1 / 3) * θ ^ 2 * g') * (1 / θ + θ / 3 + g' / g) - g =
            (θ / (3 * g)) * (θ * g ^ 2 + 2 * g * g') -
              (θ ^ 2 * g' / (9 * g ^ 2)) * (θ * g ^ 2 + 3 * g * g') := by
        field_simp [ne_of_gt hθ, ne_of_gt hg]
        ring
      have hK3 : θ * g ^ 2 + 3 * g * g' ≤ 0 := by nlinarith [mul_nonpos_of_nonneg_of_nonpos (le_of_lt hg) hg']
      have ht1 : (θ / (3 * g)) * (θ * g ^ 2 + 2 * g * g') ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hK
      have ht2 : 0 ≤ -(θ ^ 2 * g' / (9 * g ^ 2)) := by
        have : θ ^ 2 * g' / (9 * g ^ 2) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hg') (by positivity)
        linarith
      have ht3 : -(θ ^ 2 * g' / (9 * g ^ 2)) * (θ * g ^ 2 + 3 * g * g') ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos ht2 hK3
      linarith
  linarith

/-- **Theorem 1.4f (Slepian Phase Lower Integrand Bound — Convexity of `sinh`):**
For `0 ≤ θ ≤ θ_*` (`θ_* > 0`), `sinh θ / sinh θ_* ≤ θ / θ_*`, yielding the closed-form lower bound
`Φ(θ_*) ≥ (π / 4) √|Δ| θ_*`. -/
theorem slepian_phase_integrand_lower {θ θs : ℝ} (hθ : 0 ≤ θ) (hθs : 0 < θs) (hle : θ ≤ θs) :
    Real.sinh θ / Real.sinh θs ≤ θ / θs := by
  have hshs : 0 < Real.sinh θs := sinh_pos_of_pos hθs
  rw [div_le_div_iff₀ hshs hθs]
  -- Show f(x) = sinh(x) / x is nondecreasing on (0, ∞), equivalently x sinh'(x) - sinh(x) ≥ 0
  by_cases h0 : θ = 0
  · simp [h0]
  · have hθ_pos : 0 < θ := lt_of_le_of_ne hθ (Ne.symm h0)
    have hinner : ∀ x ≥ 0, 0 ≤ x * Real.cosh x - Real.sinh x := by
      refine nonneg_of_deriv_nonneg (f' := fun x => x * Real.sinh x) ?_ (by simp) ?_
      · intro x _
        refine (((hasDerivAt_id x).fun_mul (Real.hasDerivAt_cosh x)).fun_sub (Real.hasDerivAt_sinh x)).congr_deriv ?_
        simp only [id_eq]; ring
      · intro x hx
        exact mul_nonneg hx (sinh_nonneg_of_nonneg hx)
    have hmono : MonotoneOn (fun x => Real.sinh x / x) (Set.Ioi 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) ?_ ?_ ?_
      · intro x hx
        have hx' : 0 < x := by simpa using hx
        exact (Real.continuous_sinh.continuousAt.div continuousAt_id (ne_of_gt hx')).continuousWithinAt
      · intro x hx
        have hx' : 0 < x := by simpa [interior_Ioi] using hx
        exact ((Real.hasDerivAt_sinh x).fun_div (hasDerivAt_id x) (ne_of_gt hx')).differentiableAt.differentiableWithinAt
      · intro x hx
        have hx' : 0 < x := by simpa [interior_Ioi] using hx
        have hd : HasDerivAt (fun u => Real.sinh u / u) ((x * Real.cosh x - Real.sinh x) / x ^ 2) x := by
          refine ((Real.hasDerivAt_sinh x).fun_div (hasDerivAt_id x) (ne_of_gt hx')).congr_deriv ?_
          simp only [id_eq]; ring
        rw [hd.deriv]
        exact div_nonneg (hinner x (le_of_lt hx')) (sq_nonneg x)
    have hdiv := hmono hθ_pos hθs hle
    have hmul := (div_le_div_iff₀ hθ_pos hθs).mp hdiv
    linarith

/-- **Theorem 1.4g (Slepian Phase Upper Integrand Bound):**
For `1 ≤ s ≤ t_*^2` (`t_* > 1`), `1 / (2 √s) ≤ (t_* + 1) / (2 (s + t_*))`, yielding the closed-form
upper bound `Φ(θ_*) ≤ (π / 2) c (t_*^2 - 1) / (√t_* + 1)`. -/
theorem slepian_phase_integrand_upper {s ts : ℝ} (hts : 1 < ts) (hs1 : 1 ≤ s) (hs2 : s ≤ ts ^ 2) :
    1 / (2 * Real.sqrt s) ≤ (ts + 1) / (2 * (s + ts)) := by
  have hs_pos : 0 < s := by linarith
  have hsq_ge : 1 ≤ Real.sqrt s := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hs1
  have hsq_le : Real.sqrt s ≤ ts := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ ts)]
    exact Real.sqrt_le_sqrt hs2
  have hsq_pos : 0 < Real.sqrt s := by linarith
  have hsq2 : (Real.sqrt s) ^ 2 = s := Real.sq_sqrt (le_of_lt hs_pos)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hfac : 0 ≤ (Real.sqrt s - 1) * (ts - Real.sqrt s) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith [hsq2]

/-! ## Part 4b: Auxiliary Hyperbolic Split-DSP & Langer–`I₀` Identities -/

/-! ## Part 5: Concrete Non-Vacuity `example` Witnesses -/

/-- Witness 1 (Theorem 1.1): Asymmetric Jacobi `(c=15, χ=225, α=3/2, β=-1/4)` at `t = 2` satisfies
exact split identity, matching cancellation, and Stage-1 positivity. -/
example :
    jacobiP 15 225 (3 / 2) (-1 / 4) 2 =
      jacobiPminus 15 225 (3 / 2) (-1 / 4) 2 + jacobiPplus 15 225 (3 / 2) (-1 / 4) 2 ∧
    0 < (2 * (3 / 2 : ℝ) + 1) / ((2 : ℝ) - 1) + (2 * (-1 / 4 : ℝ) + 1) / ((2 : ℝ) + 1) +
        2 * (15 : ℝ) ^ 2 * 2 / ((15 : ℝ) ^ 2 * 2 ^ 2 - 225) :=
  ⟨jacobi_P_eq_split (by norm_num),
   jacobi_stage1_log_deriv_pos (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num)) (by norm_num)⟩

/-- Witness 2 (Theorem 1.1): Sharp `α = -3/4 < -1/2` obstruction at `c = 10, χ = 10` (`Δ = 90 > 0`). -/
example :
    ∃ t : ℝ, 1 < t ∧
      (2 * (-3 / 4 : ℝ) + 1) / (t - 1) + (2 * (0 : ℝ) + 1) / (t + 1) +
        2 * (10 : ℝ) ^ 2 * t / ((10 : ℝ) ^ 2 * t ^ 2 - 10) < 0 :=
  jacobi_stage1_alpha_obstruction (by norm_num) (by norm_num) (by norm_num)

/-- Witness 3 (Theorem 1.2): Whittaker–Hill non-monotone split `(a = 30, b = 2, c = 2)` (`Λ = 14 > 0`). -/
example :
    (30 : ℝ) - 2 - 7 * 2 ≤ (30 + 2 + 2) - (2 * 2 + 8 * 2) * (Real.sin 1) ^ 2 ∧
      0 < 8 * 2 * (Real.sin 1) ^ 4 + (30 - 2 - 7 * 2) :=
  whittaker_hill_split_admissible (by norm_num) (by norm_num) (by norm_num)

/-- Witness 4 (Theorem 1.3): Hyperbolic Split-DSP on constant potential `Q₋ = 8, Q₊ = 4` (`w(t) = exp(√12 t)`). -/
example :
    ∃ d : ℝ, HasDerivAt
      (hypUpperEnergy (fun _ => (8 : ℝ) + 4) (fun _ => (4 : ℝ)) (fun x => Real.sqrt 12 * x) 7 0
        (fun x => Real.exp (Real.sqrt 12 * x)) (fun x => Real.sqrt 12 * Real.exp (Real.sqrt 12 * x)))
      d 1 ∧ d ≤ 0 := by
  have h := hyperbolic_sdsp_upper_deriv
    (Qminus := fun _ => (8 : ℝ)) (Qplus := fun _ => (4 : ℝ))
    (Φ := fun x => Real.sqrt 12 * x) (Λp := 7) (a := 0) (t := 1)
    (w := fun x => Real.exp (Real.sqrt 12 * x))
    (w' := fun x => Real.sqrt 12 * Real.exp (Real.sqrt 12 * x))
    (hasDerivAt_const 1 8) (hasDerivAt_const 1 4)
    (by simpa using (hasDerivAt_id (1 : ℝ)).const_mul (Real.sqrt 12))
    (by
      have h1 : HasDerivAt (fun x => Real.sqrt 12 * x) (Real.sqrt 12) 1 := by
        simpa using (hasDerivAt_id (1 : ℝ)).const_mul (Real.sqrt 12)
      refine h1.exp.congr_deriv ?_; ring)
    (by
      have h1 : HasDerivAt (fun x => Real.sqrt 12 * x) (Real.sqrt 12) 1 := by
        simpa using (hasDerivAt_id (1 : ℝ)).const_mul (Real.sqrt 12)
      refine (h1.exp.const_mul (Real.sqrt 12)).congr_deriv ?_
      have hsq : Real.sqrt 12 * Real.sqrt 12 = 12 := Real.mul_self_sqrt (by norm_num)
      calc
        Real.sqrt 12 * (Real.exp (Real.sqrt 12 * 1) * Real.sqrt 12) =
            (Real.sqrt 12 * Real.sqrt 12) * Real.exp (Real.sqrt 12 * 1) := by ring
        _ = (8 + 4) * Real.exp (Real.sqrt 12 * 1) := by rw [hsq]; ring)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  exact ⟨_, h.1, h.2⟩

/-- Witness 5 (Theorem 1.4): Shifted Langer potential inequality & Slepian upper integrand bound. -/
example :
    1 / 4 - 1 / (4 * (Real.sinh 1) ^ 2) ≤ 1 / 3 - 1 / (4 * (1 : ℝ) ^ 2) ∧
      1 / (2 * Real.sqrt 2) ≤ ((2 : ℝ) + 1) / (2 * (2 + 2)) :=
  ⟨sinh_sq_shift_ineq (by norm_num),
   slepian_phase_integrand_upper (by norm_num) (by norm_num) (by norm_num)⟩

end SplitDualSoninPolya
