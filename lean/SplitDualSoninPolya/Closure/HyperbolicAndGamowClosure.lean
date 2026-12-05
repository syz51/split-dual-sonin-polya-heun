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
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic
import SplitDualSoninPolya.Core.GeneralHeunAndGamow
import SplitDualSoninPolya.Foundations.BesselI0
import SplitDualSoninPolya.Foundations.SturmWronskian
import SplitDualSoninPolya.Closure.ScalarConfluentHeunClosure

import SplitDualSoninPolya.Defs
/-!
# End-to-End C² Closure for Hyperbolic Split-DSP & Shifted Langer–`I₀` Gamow Bounds (Theorems 8, 10(1), Proposition 9)

Eliminates every pure-Mathlib and pre-integrated assumption in Parts 3–4 of
`GeneralHeunAndGamow.lean`:

1. **Standalone Pure-Mathlib Two-Sided Hyperbolic Split-DSP (`hyperbolic_sdsp_two_sided_bounds`):**
   Proves finite-interval two-sided monotonicity and the explicit amplitude envelope
   `w(t)^2 ≤ exp(2 (Φ t - Φ a)) H(a) / (Q₊(a) + Λ₊)`.
2. **Unified Constant-Cap Airy Bridge (`constant_cap_linear_bridge`, `constant_cap_airy_bridge`):**
   Extends `constant_cap_hyperbolic_bridge` (`M > 0`) to the degenerate linear `M = 0` limit.
3. **End-to-End `C²` Two-Sided Shifted Langer–`I₀` Gamow Theorem (`gamow_langer_two_sided_c2`):**
   Directly from pointwise `HasDerivAt` (`ψ, ψ'`) and `𝓝[>] 0` boundary-limit hypotheses for
   `((t^2 - 1) ψ')' - R(t) ψ = 0` on `(1, cosh θs]` with `ψ 1 = 1` and concave decreasing
   `R̃ = R ∘ cosh > 0`, derives the Liouville ODE, concavity phase bounds, exact `0⁺` ratio/Wronskian
   limits, and full two-sided Shifted Langer–`I₀` bounds.
-/

set_option autoImplicit false

open Set Filter Topology

namespace SplitDualSoninPolya

lemma sinh_pos_of_pos_p1 {x : ℝ} (hx : 0 < x) : 0 < Real.sinh x := by
  rw [Real.sinh_eq]
  have h1 : Real.exp (-x) < Real.exp x := Real.exp_lt_exp.mpr (by linarith)
  linarith

private lemma tendsto_sinh_div_id_nhdsGT_p1 :
    Tendsto (fun θ : ℝ => Real.sinh θ / θ) (𝓝[>] 0) (𝓝 1) := by
  have hd : HasDerivAt Real.sinh 1 0 := by simpa using Real.hasDerivAt_sinh 0
  simpa [smul_eq_mul, div_eq_inv_mul] using hd.tendsto_slope_zero_right

lemma tendsto_besselI1_nhdsGT_zero : Tendsto besselI1 (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hslope := (hasDerivAt_mul_besselI1 0).tendsto_slope_zero_right
  have h1 : Tendsto (fun x : ℝ => x⁻¹ * (x * besselI1 x)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [smul_eq_mul, zero_mul, sub_zero] using hslope
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hxne : x ≠ 0 := ne_of_gt (Set.mem_Ioi.mp hx)
  field_simp [hxne]

lemma continuous_besselI0 : Continuous besselI0 :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_besselI0 x).continuousAt

/-! ## Part 1: Standalone pure-Mathlib Two-Sided Hyperbolic Split-DSP -/

/-- **Theorem 3.1 (Standalone pure-Mathlib Two-Sided Hyperbolic Split-DSP):**
For ANY `C¹` hyperbolic ODE trajectory `w'' = (Q₋ + Q₊) w` on `[a, b]` with `Q₋' ≤ 0 ≤ Q₊'`,
`Λ₊ ≤ Q₋`, `Q₊ + Λ₊ > 0`, `Λ₋ ≤ Q₊`, `Q₋ + Λ₋ > 0`, and `Φ' ≥ √(Q₋ + Q₊)`, every `t ∈ [a, b]`
satisfies:
1. `ℰ_up(t) ≤ ℰ_up(a)`;
2. `ℰ_lo(a) ≤ ℰ_lo(t)`;
3. `w(t)^2 ≤ exp(2 (Φ t - Φ a)) * ((Q₋ a + Q₊ a) w(a)^2 + w'(a)^2) / (Q₊ a + Λ₊)`. -/
theorem hyperbolic_sdsp_two_sided_bounds
    {Qminus Qplus Qminus' Qplus' Φ Φ' w w' : ℝ → ℝ} {a b Λp Λm : ℝ}
    (hab : a ≤ b)
    (hQm : ∀ t ∈ Icc a b, HasDerivAt Qminus (Qminus' t) t)
    (hQp : ∀ t ∈ Icc a b, HasDerivAt Qplus (Qplus' t) t)
    (hΦ : ∀ t ∈ Icc a b, HasDerivAt Φ (Φ' t) t)
    (hw : ∀ t ∈ Icc a b, HasDerivAt w (w' t) t)
    (hw' : ∀ t ∈ Icc a b, HasDerivAt w' ((Qminus t + Qplus t) * w t) t)
    (hQm'_le : ∀ t ∈ Icc a b, Qminus' t ≤ 0)
    (hQp'_ge : ∀ t ∈ Icc a b, 0 ≤ Qplus' t)
    (hΛp_le : ∀ t ∈ Icc a b, Λp ≤ Qminus t)
    (hDp_pos : ∀ t ∈ Icc a b, 0 < Qplus t + Λp)
    (hΛm_le : ∀ t ∈ Icc a b, Λm ≤ Qplus t)
    (hDm_pos : ∀ t ∈ Icc a b, 0 < Qminus t + Λm)
    (hΦ'_ge : ∀ t ∈ Icc a b, Real.sqrt (Qminus t + Qplus t) ≤ Φ' t) :
    let Q : ℝ → ℝ := fun x => Qminus x + Qplus x
    ∀ t ∈ Icc a b,
      hypUpperEnergy Q Qplus Φ Λp a w w' t ≤ hypUpperEnergy Q Qplus Φ Λp a w w' a ∧
      hypLowerEnergy Q Qminus Φ Λm a w w' a ≤ hypLowerEnergy Q Qminus Φ Λm a w w' t ∧
      (w t) ^ 2 ≤ Real.exp (2 * (Φ t - Φ a)) * (Q a * (w a) ^ 2 + (w' a) ^ 2) / (Qplus a + Λp) := by
  intro Q
  have ha_mem : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hup_d := fun t (ht : t ∈ Icc a b) =>
    hyperbolic_sdsp_upper_deriv (hQm t ht) (hQp t ht) (hΦ t ht) (hw t ht) (hw' t ht)
      (hQm'_le t ht) (hQp'_ge t ht) (hΛp_le t ht) (hDp_pos t ht) (hDp_pos a ha_mem) (hΦ'_ge t ht)
  have hlo_d := fun t (ht : t ∈ Icc a b) =>
    hyperbolic_sdsp_lower_deriv (hQm t ht) (hQp t ht) (hΦ t ht) (hw t ht) (hw' t ht)
      (hQm'_le t ht) (hQp'_ge t ht) (hΛm_le t ht) (hDm_pos t ht) (hDm_pos a ha_mem) (hΦ'_ge t ht)
  have hup_anti : AntitoneOn (hypUpperEnergy Q Qplus Φ Λp a w w') (Icc a b) :=
    antitoneOn_of_deriv_nonpos (convex_Icc a b)
      (fun t ht => (hup_d t ht).1.continuousAt.continuousWithinAt)
      (fun t ht => (hup_d t (interior_subset ht)).1.differentiableAt.differentiableWithinAt)
      (fun t ht => by rw [(hup_d t (interior_subset ht)).1.deriv]; exact (hup_d t (interior_subset ht)).2)
  have hlo_mono : MonotoneOn (hypLowerEnergy Q Qminus Φ Λm a w w') (Icc a b) :=
    monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (fun t ht => (hlo_d t ht).1.continuousAt.continuousWithinAt)
      (fun t ht => (hlo_d t (interior_subset ht)).1.differentiableAt.differentiableWithinAt)
      (fun t ht => by rw [(hlo_d t (interior_subset ht)).1.deriv]; exact (hlo_d t (interior_subset ht)).2)
  intro t ht
  have hup := hup_anti ha_mem ht ht.1
  have hlo := hlo_mono ha_mem ht ht.1
  refine ⟨hup, hlo, ?_⟩
  have hDpa : 0 < Qplus a + Λp := hDp_pos a ha_mem
  have hDpt : 0 < Qplus t + Λp := hDp_pos t ht
  have hQt_ge : Qplus t + Λp ≤ Q t := by dsimp only [Q]; linarith [hΛp_le t ht]
  have hH_ge : (Qplus t + Λp) * (w t) ^ 2 ≤ Q t * (w t) ^ 2 + (w' t) ^ 2 := by
    nlinarith [sq_nonneg (w t), sq_nonneg (w' t)]
  have hE_ge : Real.exp (-2 * Φ t) * (Qplus a + Λp) * (w t) ^ 2 ≤
      hypUpperEnergy Q Qplus Φ Λp a w w' t := by
    unfold hypUpperEnergy
    have h1 := mul_le_mul_of_nonneg_left hH_ge
      (mul_nonneg (le_of_lt (Real.exp_pos (-2 * Φ t))) (div_nonneg (le_of_lt hDpa) (le_of_lt hDpt)))
    have hlhs : Real.exp (-2 * Φ t) * ((Qplus a + Λp) / (Qplus t + Λp)) * ((Qplus t + Λp) * (w t) ^ 2) =
        Real.exp (-2 * Φ t) * (Qplus a + Λp) * (w t) ^ 2 := by
      field_simp [ne_of_gt hDpt]
    linarith
  have hEa_eq : hypUpperEnergy Q Qplus Φ Λp a w w' a =
      Real.exp (-2 * Φ a) * (Q a * (w a) ^ 2 + (w' a) ^ 2) := by
    unfold hypUpperEnergy
    rw [div_self (ne_of_gt hDpa), mul_one]
  have hcomb : Real.exp (-2 * Φ t) * (Qplus a + Λp) * (w t) ^ 2 ≤
      Real.exp (-2 * Φ a) * (Q a * (w a) ^ 2 + (w' a) ^ 2) := by linarith
  have hmul := mul_le_mul_of_nonneg_left hcomb (le_of_lt (Real.exp_pos (2 * Φ t)))
  have hexp1 : Real.exp (2 * Φ t) * (Real.exp (-2 * Φ t) * (Qplus a + Λp) * (w t) ^ 2) =
      (Qplus a + Λp) * (w t) ^ 2 := by
    rw [← mul_assoc, ← mul_assoc, ← Real.exp_add]
    have : 2 * Φ t + -2 * Φ t = 0 := by ring
    rw [this, Real.exp_zero, one_mul]
  have hexp2 : Real.exp (2 * Φ t) * (Real.exp (-2 * Φ a) * (Q a * (w a) ^ 2 + (w' a) ^ 2)) =
      Real.exp (2 * (Φ t - Φ a)) * (Q a * (w a) ^ 2 + (w' a) ^ 2) := by
    rw [← mul_assoc, ← Real.exp_add]
    congr 2; ring
  rw [hexp1, hexp2] at hmul
  rw [le_div_iff₀ hDpa]
  linarith

/-! ## Part 2: Linear `M = 0` Limit & Unified Constant-Cap Airy Bridge -/

/-- **Constant-Cap Linear Bridge (`M = 0` Limit of Proposition 9):**
If `u > 0` solves `u''(t) = P_u(t) u(t)` with `P_u(t) ≤ 0` on `[θ₁, θ₂]` and
`u'(θ₁) / u(θ₁) ≤ λ₁` (`0 ≤ λ₁`), then `u(θ₂) ≤ u(θ₁) * (1 + λ₁ * (θ₂ - θ₁))`. -/
theorem constant_cap_linear_bridge
    {u u' Pu : ℝ → ℝ} {θ₁ θ₂ lam₁ : ℝ}
    (hθ : θ₁ ≤ θ₂) (hlam : 0 ≤ lam₁)
    (hu_pos : ∀ t ∈ Icc θ₁ θ₂, 0 < u t)
    (hu : ∀ t ∈ Icc θ₁ θ₂, HasDerivAt u (u' t) t)
    (hu' : ∀ t ∈ Icc θ₁ θ₂, HasDerivAt u' (Pu t * u t) t)
    (hP_le : ∀ t ∈ Icc θ₁ θ₂, Pu t ≤ 0)
    (hinit : u' θ₁ / u θ₁ ≤ lam₁) :
    u θ₂ ≤ u θ₁ * (1 + lam₁ * (θ₂ - θ₁)) := by
  let v : ℝ → ℝ := fun t => u θ₁ * (1 + lam₁ * (t - θ₁))
  let v' : ℝ → ℝ := fun _ => u θ₁ * lam₁
  have hu1_pos : 0 < u θ₁ := hu_pos θ₁ ⟨le_rfl, hθ⟩
  have hv_pos : ∀ t ∈ Icc θ₁ θ₂, 0 < v t := fun t ht =>
    mul_pos hu1_pos (by nlinarith [ht.1])
  have hv : ∀ t ∈ Icc θ₁ θ₂, HasDerivAt v (v' t) t := fun t _ => by
    have h1 : HasDerivAt (fun s => 1 + lam₁ * (s - θ₁)) lam₁ t := by
      simpa using (((hasDerivAt_id' t).sub_const θ₁).const_mul lam₁).const_add 1
    exact h1.const_mul (u θ₁)
  have hv' : ∀ t ∈ Icc θ₁ θ₂, HasDerivAt v' (0 * v t) t := fun t _ => by
    simpa using hasDerivAt_const t (u θ₁ * lam₁)
  have hv1 : v θ₁ = u θ₁ := by simp [v]
  have hW0 : 0 ≤ wronskian u u' v v' θ₁ := by
    unfold wronskian
    rw [hv1]
    dsimp only [v']
    have hmul : u' θ₁ ≤ lam₁ * u θ₁ := (div_le_iff₀ hu1_pos).mp hinit
    nlinarith
  have hcomp := sturm_wronskian_comparison_Icc hθ hu_pos hv_pos hu hu' hv hv' hP_le hW0 θ₂ ⟨hθ, le_rfl⟩
  have hratio : u θ₂ / v θ₂ ≤ 1 := by
    have h1 := hcomp.2.2
    rw [hv1, div_self (ne_of_gt hu1_pos)] at h1
    exact h1
  exact (div_le_one (hv_pos θ₂ ⟨hθ, le_rfl⟩)).mp hratio

/-- **Unified Constant-Cap Airy Bridge (`M ≥ 0`):**
Unifies `constant_cap_hyperbolic_bridge` (`M > 0`) and `constant_cap_linear_bridge` (`M = 0`). -/
theorem constant_cap_airy_bridge
    {u u' Pu : ℝ → ℝ} {θ₁ θ₂ M lam₁ : ℝ}
    (hθ : θ₁ ≤ θ₂) (hM : 0 ≤ M) (hlam : 0 ≤ lam₁)
    (hu_pos : ∀ t ∈ Icc θ₁ θ₂, 0 < u t)
    (hu : ∀ t ∈ Icc θ₁ θ₂, HasDerivAt u (u' t) t)
    (hu' : ∀ t ∈ Icc θ₁ θ₂, HasDerivAt u' (Pu t * u t) t)
    (hP_le : ∀ t ∈ Icc θ₁ θ₂, Pu t ≤ M ^ 2)
    (hinit : u' θ₁ / u θ₁ ≤ lam₁) :
    u θ₂ ≤ if M = 0 then u θ₁ * (1 + lam₁ * (θ₂ - θ₁))
      else u θ₁ * (Real.cosh (M * (θ₂ - θ₁)) + (lam₁ / M) * Real.sinh (M * (θ₂ - θ₁))) := by
  by_cases h0 : M = 0
  · simp only [h0, ↓reduceIte]
    exact constant_cap_linear_bridge hθ hlam hu_pos hu hu' (fun t ht => by simpa [h0] using hP_le t ht) hinit
  · simp only [h0, ↓reduceIte]
    exact constant_cap_hyperbolic_bridge hθ (lt_of_le_of_ne hM (Ne.symm h0)) hlam hu_pos hu hu' hP_le hinit

/-! ## Part 3: End-to-End `C²` Shifted Langer–`I₀` Two-Sided Gamow Theorem -/

/-- Concavity phase inequalities from `Φ 0 = 0`, `Φ' = g`, `g' ≤ 0`, `g'' ≤ 0` on `[0, θs]`:
`θ * g θ ≤ Φ θ ≤ θ * g θ - (1 / 2) * θ ^ 2 * g' θ`. -/
lemma phase_bounds_of_concave_decreasing
    {Φ g g' g'' : ℝ → ℝ} {θs : ℝ} (hθs : 0 < θs)
    (hΦ0 : Φ 0 = 0)
    (hΦ : ∀ θ ∈ Icc 0 θs, HasDerivAt Φ (g θ) θ)
    (hg : ∀ θ ∈ Icc 0 θs, HasDerivAt g (g' θ) θ)
    (hg' : ∀ θ ∈ Icc 0 θs, HasDerivAt g' (g'' θ) θ)
    (hg'_le : ∀ θ ∈ Icc 0 θs, g' θ ≤ 0)
    (hg''_le : ∀ θ ∈ Icc 0 θs, g'' θ ≤ 0) :
    ∀ θ ∈ Icc 0 θs, θ * g θ ≤ Φ θ ∧ Φ θ ≤ θ * g θ - (1 / 2) * θ ^ 2 * g' θ := by
  have hlo_mono : MonotoneOn (fun θ => Φ θ - θ * g θ) (Icc 0 θs) := by
    have hd : ∀ θ ∈ Icc 0 θs, HasDerivAt (fun x => Φ x - x * g x) (-(θ * g' θ)) θ := fun θ hθ => by
      refine ((hΦ θ hθ).fun_sub ((hasDerivAt_id' θ).fun_mul (hg θ hθ))).congr_deriv ?_; ring
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 θs)
      (fun θ hθ => (hd θ hθ).continuousAt.continuousWithinAt)
      (fun θ hθ => (hd θ (interior_subset hθ)).differentiableAt.differentiableWithinAt)
      (fun θ hθ => by
        have hmem := interior_subset hθ
        rw [(hd θ hmem).deriv]
        nlinarith [hmem.1, hg'_le θ hmem])
  have hhi_mono : MonotoneOn (fun θ => θ * g θ - (1 / 2) * θ ^ 2 * g' θ - Φ θ) (Icc 0 θs) := by
    have hd : ∀ θ ∈ Icc 0 θs,
        HasDerivAt (fun x => x * g x - (1 / 2) * x ^ 2 * g' x - Φ x) (-(1 / 2) * θ ^ 2 * g'' θ) θ := by
      intro θ hθ
      have ht1 := (hasDerivAt_id' θ).fun_mul (hg θ hθ)
      have ht2 := ((hasDerivAt_pow 2 θ).const_mul (1 / 2 : ℝ)).fun_mul (hg' θ hθ)
      refine ((ht1.fun_sub ht2).fun_sub (hΦ θ hθ)).congr_deriv ?_; ring
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 θs)
      (fun θ hθ => (hd θ hθ).continuousAt.continuousWithinAt)
      (fun θ hθ => (hd θ (interior_subset hθ)).differentiableAt.differentiableWithinAt)
      (fun θ hθ => by
        have hmem := interior_subset hθ
        rw [(hd θ hmem).deriv]
        nlinarith [sq_nonneg θ, hg''_le θ hmem])
  intro θ hθ
  have h1 := hlo_mono ⟨le_rfl, le_of_lt hθs⟩ hθ hθ.1
  have h2 := hhi_mono ⟨le_rfl, le_of_lt hθs⟩ hθ hθ.1
  simp only [hΦ0, zero_mul, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero] at h1 h2
  exact ⟨by linarith, by linarith⟩

/-- Liouville reduction `u(θ) = √(sinh θ) * ψ(cosh θ)` of `((t^2 - 1) ψ')' - R(t) ψ = 0`:
proves `u''(θ) = (R(cosh θ) + 1/4 - 1/(4 sinh^2 θ)) u(θ)` on `(0, θs]`. -/
lemma gamow_liouville_ode {R ψ ψ' ψ'' : ℝ → ℝ} {θ : ℝ} (hθ : 0 < θ)
    (hψ : HasDerivAt ψ (ψ' (Real.cosh θ)) (Real.cosh θ))
    (hψ' : HasDerivAt ψ' (ψ'' (Real.cosh θ)) (Real.cosh θ))
    (hode : ((Real.cosh θ) ^ 2 - 1) * ψ'' (Real.cosh θ) + 2 * Real.cosh θ * ψ' (Real.cosh θ) -
      R (Real.cosh θ) * ψ (Real.cosh θ) = 0) :
    let u : ℝ → ℝ := fun x => Real.sqrt (Real.sinh x) * ψ (Real.cosh x)
    let u' : ℝ → ℝ := fun x =>
      Real.cosh x / (2 * Real.sqrt (Real.sinh x)) * ψ (Real.cosh x) +
        Real.sqrt (Real.sinh x) * Real.sinh x * ψ' (Real.cosh x)
    HasDerivAt u (u' θ) θ ∧
      HasDerivAt u' ((R (Real.cosh θ) + 1 / 4 - 1 / (4 * (Real.sinh θ) ^ 2)) * u θ) θ := by
  intro u u'
  have hsh_pos : 0 < Real.sinh θ := sinh_pos_of_pos_p1 hθ
  have hsq_pos : 0 < Real.sqrt (Real.sinh θ) := Real.sqrt_pos.mpr hsh_pos
  have hsq_sq : (Real.sqrt (Real.sinh θ)) ^ 2 = Real.sinh θ := Real.sq_sqrt (le_of_lt hsh_pos)
  have hch_sq : Real.cosh θ ^ 2 - 1 = Real.sinh θ ^ 2 := by linarith [Real.cosh_sq_sub_sinh_sq θ]
  have hsq_d : HasDerivAt (fun x => Real.sqrt (Real.sinh x))
      (Real.cosh θ / (2 * Real.sqrt (Real.sinh θ))) θ :=
    (Real.hasDerivAt_sinh θ).sqrt (ne_of_gt hsh_pos)
  have hψc : HasDerivAt (fun x => ψ (Real.cosh x)) (ψ' (Real.cosh θ) * Real.sinh θ) θ :=
    hψ.comp θ (Real.hasDerivAt_cosh θ)
  have hψ'c : HasDerivAt (fun x => ψ' (Real.cosh x)) (ψ'' (Real.cosh θ) * Real.sinh θ) θ :=
    hψ'.comp θ (Real.hasDerivAt_cosh θ)
  have hu_d : HasDerivAt u (u' θ) θ := by
    refine (hsq_d.fun_mul hψc).congr_deriv ?_
    dsimp only [u']; ring
  have hq_d : HasDerivAt (fun x => Real.cosh x / (2 * Real.sqrt (Real.sinh x)))
      ((Real.sinh θ * (2 * Real.sqrt (Real.sinh θ)) -
          Real.cosh θ * (2 * (Real.cosh θ / (2 * Real.sqrt (Real.sinh θ))))) /
        (2 * Real.sqrt (Real.sinh θ)) ^ 2) θ :=
    (Real.hasDerivAt_cosh θ).fun_div (hsq_d.const_mul 2) (by positivity)
  have hterm1 := hq_d.fun_mul hψc
  have hterm2 := (hsq_d.fun_mul (Real.hasDerivAt_sinh θ)).fun_mul hψ'c
  have hψ''_eq : ψ'' (Real.cosh θ) =
      (R (Real.cosh θ) * ψ (Real.cosh θ) - 2 * Real.cosh θ * ψ' (Real.cosh θ)) / (Real.sinh θ) ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 (ne_of_gt hsh_pos))]
    rw [hch_sq] at hode
    linarith
  have hu'_d : HasDerivAt u' ((R (Real.cosh θ) + 1 / 4 - 1 / (4 * (Real.sinh θ) ^ 2)) * u θ) θ := by
    refine (hterm1.fun_add hterm2).congr_deriv ?_
    rw [hψ''_eq]
    dsimp only [u]
    have hch2 : Real.cosh θ ^ 2 = 1 + Real.sinh θ ^ 2 := by linarith [Real.cosh_sq_sub_sinh_sq θ]
    have hsq4 : Real.sqrt (Real.sinh θ) ^ 4 = Real.sinh θ ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq_sq]
    field_simp [ne_of_gt hsh_pos, ne_of_gt hsq_pos]
    ring_nf
    rw [hsq4, hsq_sq, hch2]
    ring
  exact ⟨hu_d, hu'_d⟩

/-- **Theorem 3.2 (End-to-End `C²` Two-Sided Shifted Langer–`I₀` Gamow Theorem):**
For ANY `C²` Gamow solution `ψ` of `((t^2 - 1) ψ')' - R(t) ψ = 0` on `[1, cosh θs]` (`θs > 0`,
`ψ 1 = 1`, `ψ > 0` on `(1, cosh θs]`) with positive decreasing concave `R̃(θ) = R(cosh θ)` on `[0, θs]`,
and WKB phases `Φ' = √R̃`, `Θ' = √(R̃ + 1/3)` (`Φ 0 = Θ 0 = 0`), every `θ ∈ (0, θs]` satisfies:
1. Lower: `√(Φ θ / (√(R̃ 0) * sinh θ)) * I₀(Φ θ) ≤ ψ (cosh θ)`;
2. Upper: `ψ (cosh θ) ≤ (R̃ θ + 1/3)^{-1/4} * √(Θ θ / sinh θ) * I₀(Θ θ)`. -/
private theorem gamow_langer_two_sided_of_antideriv
    {R Rtilde Rtilde' Rtilde'' Φ Θ ψ ψ' ψ'' : ℝ → ℝ} {θs : ℝ}
    (hθs : 0 < θs) (hR_eq : ∀ θ ∈ Icc 0 θs, Rtilde θ = R (Real.cosh θ))
    (hR_pos : ∀ θ ∈ Icc 0 θs, 0 < Rtilde θ)
    (hR_d : ∀ θ ∈ Icc 0 θs, HasDerivAt Rtilde (Rtilde' θ) θ)
    (hR'_d : ∀ θ ∈ Icc 0 θs, HasDerivAt Rtilde' (Rtilde'' θ) θ)
    (hR'_le : ∀ θ ∈ Icc 0 θs, Rtilde' θ ≤ 0)
    (hR''_le : ∀ θ ∈ Icc 0 θs, Rtilde'' θ ≤ 0)
    (hΦ0 : Φ 0 = 0) (hΦ_d : ∀ θ ∈ Icc 0 θs, HasDerivAt Φ (Real.sqrt (Rtilde θ)) θ)
    (hΘ0 : Θ 0 = 0) (hΘ_d : ∀ θ ∈ Icc 0 θs, HasDerivAt Θ (Real.sqrt (Rtilde θ + 1 / 3)) θ)
    (hψ1 : ψ 1 = 1)
    (hψ_cont0 : Tendsto (fun θ => ψ (Real.cosh θ)) (𝓝[>] 0) (𝓝 (ψ 1)))
    (hψ'_cont0 : Tendsto (fun θ => ψ' (Real.cosh θ)) (𝓝[>] 0) (𝓝 (ψ' 1)))
    (hψ_pos : ∀ θ ∈ Ioc 0 θs, 0 < ψ (Real.cosh θ))
    (hψ_d : ∀ θ ∈ Ioc 0 θs, HasDerivAt ψ (ψ' (Real.cosh θ)) (Real.cosh θ))
    (hψ'_d : ∀ θ ∈ Ioc 0 θs, HasDerivAt ψ' (ψ'' (Real.cosh θ)) (Real.cosh θ))
    (hode : ∀ θ ∈ Ioc 0 θs,
      ((Real.cosh θ) ^ 2 - 1) * ψ'' (Real.cosh θ) + 2 * Real.cosh θ * ψ' (Real.cosh θ) -
        R (Real.cosh θ) * ψ (Real.cosh θ) = 0) :
    ∀ θ ∈ Ioc 0 θs,
      Real.sqrt (Φ θ / (Real.sqrt (Rtilde 0) * Real.sinh θ)) * besselI0 (Φ θ) ≤ ψ (Real.cosh θ) ∧
      ψ (Real.cosh θ) ≤
        lgAmp (fun x => Rtilde x + 1 / 3) θ * Real.sqrt (Θ θ / Real.sinh θ) * besselI0 (Θ θ) := by
  let g : ℝ → ℝ := fun θ => Real.sqrt (Rtilde θ)
  let g' : ℝ → ℝ := fun θ => Rtilde' θ / (2 * Real.sqrt (Rtilde θ))
  let g'' : ℝ → ℝ := fun θ =>
    (2 * Rtilde θ * Rtilde'' θ - Rtilde' θ ^ 2) / (4 * Rtilde θ * Real.sqrt (Rtilde θ))
  let S : ℝ → ℝ := fun θ => Rtilde θ + 1 / 3
  let S' : ℝ → ℝ := Rtilde'
  let S'' : ℝ → ℝ := Rtilde''
  let u : ℝ → ℝ := fun θ => Real.sqrt (Real.sinh θ) * ψ (Real.cosh θ)
  let u' : ℝ → ℝ := fun θ =>
    Real.cosh θ / (2 * Real.sqrt (Real.sinh θ)) * ψ (Real.cosh θ) +
      Real.sqrt (Real.sinh θ) * Real.sinh θ * ψ' (Real.cosh θ)
  have hg_pos : ∀ θ ∈ Icc 0 θs, 0 < g θ := fun θ hθ => Real.sqrt_pos.mpr (hR_pos θ hθ)
  have hg_d : ∀ θ ∈ Icc 0 θs, HasDerivAt g (g' θ) θ := fun θ hθ =>
    (hR_d θ hθ).sqrt (ne_of_gt (hR_pos θ hθ))
  have hg'_d : ∀ θ ∈ Icc 0 θs, HasDerivAt g' (g'' θ) θ := fun θ hθ => by
    have hRp : 0 < Rtilde θ := hR_pos θ hθ
    have hsqp : 0 < Real.sqrt (Rtilde θ) := hg_pos θ hθ
    have hsq2 : Real.sqrt (Rtilde θ) ^ 2 = Rtilde θ := Real.sq_sqrt (le_of_lt hRp)
    have hden_d := (hg_d θ hθ).const_mul 2
    refine ((hR'_d θ hθ).fun_div hden_d (by positivity)).congr_deriv ?_
    dsimp only [g'', g', g]
    field_simp [ne_of_gt hRp, ne_of_gt hsqp]
    ring_nf
    rw [hsq2]; ring
  have hg'_le : ∀ θ ∈ Icc 0 θs, g' θ ≤ 0 := fun θ hθ =>
    div_nonpos_of_nonpos_of_nonneg (hR'_le θ hθ) (by positivity)
  have hg''_le : ∀ θ ∈ Icc 0 θs, g'' θ ≤ 0 := fun θ hθ => by
    have hRp := hR_pos θ hθ
    have hsqp := hg_pos θ hθ
    have hnum : 2 * Rtilde θ * Rtilde'' θ - Rtilde' θ ^ 2 ≤ 0 := by
      nlinarith [hR''_le θ hθ, sq_nonneg (Rtilde' θ)]
    exact div_nonpos_of_nonpos_of_nonneg hnum (by positivity)
  have hΦ_bds := phase_bounds_of_concave_decreasing hθs hΦ0 hΦ_d hg_d hg'_d hg'_le hg''_le
  have hS_pos : ∀ θ ∈ Icc 0 θs, 0 < S θ := fun θ hθ => by dsimp only [S]; linarith [hR_pos θ hθ]
  have hS_d : ∀ θ ∈ Icc 0 θs, HasDerivAt S (S' θ) θ := fun θ hθ => (hR_d θ hθ).add_const (1 / 3 : ℝ)
  have hS'_d : ∀ θ ∈ Icc 0 θs, HasDerivAt S' (S'' θ) θ := hR'_d
  have hΘ_ge : ∀ θ ∈ Icc 0 θs, θ * Real.sqrt (S θ) ≤ Θ θ := by
    have hmono : MonotoneOn (fun θ => Θ θ - θ * Real.sqrt (S θ)) (Icc 0 θs) := by
      have hd : ∀ θ ∈ Icc 0 θs,
          HasDerivAt (fun x => Θ x - x * Real.sqrt (S x)) (-(θ * (S' θ / (2 * Real.sqrt (S θ))))) θ := by
        intro θ hθ
        have hsqd := (hS_d θ hθ).sqrt (ne_of_gt (hS_pos θ hθ))
        refine ((hΘ_d θ hθ).fun_sub ((hasDerivAt_id' θ).fun_mul hsqd)).congr_deriv ?_; ring
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 θs)
        (fun θ hθ => (hd θ hθ).continuousAt.continuousWithinAt)
        (fun θ hθ => (hd θ (interior_subset hθ)).differentiableAt.differentiableWithinAt)
        (fun θ hθ => by
          have hmem := interior_subset hθ
          rw [(hd θ hmem).deriv]
          have hq : S' θ / (2 * Real.sqrt (S θ)) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (hR'_le θ hmem) (by positivity)
          nlinarith [hmem.1])
    intro θ hθ
    have h1 := hmono ⟨le_rfl, le_of_lt hθs⟩ hθ hθ.1
    simp only [hΘ0, zero_mul, sub_zero] at h1
    linarith
  -- Common 0⁺ limits
  have h0_mem : (0 : ℝ) ∈ Icc 0 θs := ⟨le_rfl, le_of_lt hθs⟩
  have hsh_div : Tendsto (fun θ : ℝ => Real.sinh θ / θ) (𝓝[>] 0) (𝓝 1) := tendsto_sinh_div_id_nhdsGT_p1
  have hsq_sh_div : Tendsto (fun θ : ℝ => Real.sqrt (Real.sinh θ / θ)) (𝓝[>] 0) (𝓝 1) := by
    simpa [Function.comp_def, Real.sqrt_one] using (Real.continuous_sqrt.tendsto 1).comp hsh_div
  have hch_lim : Tendsto Real.cosh (𝓝[>] 0) (𝓝 1) := by
    simpa [Real.cosh_zero] using (Real.continuous_cosh.tendsto 0).mono_left nhdsWithin_le_nhds
  have hsh_lim : Tendsto Real.sinh (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.sinh_zero] using (Real.continuous_sinh.tendsto 0).mono_left nhdsWithin_le_nhds
  have hψ_lim1 : Tendsto (fun θ => ψ (Real.cosh θ)) (𝓝[>] 0) (𝓝 1) := by rwa [hψ1] at hψ_cont0
  have hΦ_div : Tendsto (fun θ : ℝ => Φ θ / θ) (𝓝[>] 0) (𝓝 (g 0)) := by
    have hslope := (hΦ_d 0 h0_mem).tendsto_slope_zero_right
    simpa [smul_eq_mul, div_eq_inv_mul, hΦ0] using hslope
  have hΦ_lim0 : Tendsto Φ (𝓝[>] 0) (𝓝 0) := by
    simpa [hΦ0] using (hΦ_d 0 h0_mem).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hΦ_limGT : Tendsto Φ (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨hΦ_lim0, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hθs] with θ hθ
    exact lt_of_lt_of_le (mul_pos hθ.1 (hg_pos θ ⟨le_of_lt hθ.1, le_of_lt hθ.2⟩))
      (hΦ_bds θ ⟨le_of_lt hθ.1, le_of_lt hθ.2⟩).1
  have hg_lim : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) :=
    (hg_d 0 h0_mem).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hI0_Φ : Tendsto (fun θ => besselI0 (Φ θ)) (𝓝[>] 0) (𝓝 1) := by
    simpa [Function.comp_def, besselI0_zero] using (continuous_besselI0.tendsto 0).comp hΦ_lim0
  have hI1_Φ : Tendsto (fun θ => besselI1 (Φ θ)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Function.comp_def] using tendsto_besselI1_nhdsGT_zero.comp hΦ_limGT
  have hΘ_div : Tendsto (fun θ : ℝ => Θ θ / θ) (𝓝[>] 0) (𝓝 (Real.sqrt (S 0))) := by
    have hslope := (hΘ_d 0 h0_mem).tendsto_slope_zero_right
    simpa [S, smul_eq_mul, div_eq_inv_mul, hΘ0] using hslope
  have hΘ_lim0 : Tendsto Θ (𝓝[>] 0) (𝓝 0) := by
    simpa [hΘ0] using (hΘ_d 0 h0_mem).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hΘ_limGT : Tendsto Θ (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨hΘ_lim0, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hθs] with θ hθ
    exact lt_of_lt_of_le (mul_pos hθ.1 (Real.sqrt_pos.mpr (hS_pos θ ⟨le_of_lt hθ.1, le_of_lt hθ.2⟩)))
      (hΘ_ge θ ⟨le_of_lt hθ.1, le_of_lt hθ.2⟩)
  have hS_lim : Tendsto S (𝓝[>] 0) (𝓝 (S 0)) :=
    (hS_d 0 h0_mem).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hS'_lim : Tendsto S' (𝓝[>] 0) (𝓝 (S' 0)) :=
    (hS'_d 0 h0_mem).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hsqS_lim : Tendsto (fun θ => Real.sqrt (S θ)) (𝓝[>] 0) (𝓝 (Real.sqrt (S 0))) :=
    (Real.continuous_sqrt.tendsto (S 0)).comp hS_lim
  have hI0_Θ : Tendsto (fun θ => besselI0 (Θ θ)) (𝓝[>] 0) (𝓝 1) := by
    simpa [Function.comp_def, besselI0_zero] using (continuous_besselI0.tendsto 0).comp hΘ_lim0
  have hI1_Θ : Tendsto (fun θ => besselI1 (Θ θ)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Function.comp_def] using tendsto_besselI1_nhdsGT_zero.comp hΘ_limGT
  have hg0_pos : 0 < g 0 := hg_pos 0 h0_mem
  have hS0_pos : 0 < S 0 := hS_pos 0 h0_mem
  have hsqg0_pos : 0 < Real.sqrt (g 0) := Real.sqrt_pos.mpr hg0_pos
  -- Lower bound via `langer_gamow_lower_bound`
  have hu_pos : ∀ θ ∈ Ioc 0 θs, 0 < u θ := fun θ hθ =>
    mul_pos (Real.sqrt_pos.mpr (sinh_pos_of_pos_p1 hθ.1)) (hψ_pos θ hθ)
  have hu_ode : ∀ θ ∈ Ioc 0 θs,
      HasDerivAt u (u' θ) θ ∧
        HasDerivAt u' ((g θ ^ 2 + 1 / 4 - 1 / (4 * (Real.sinh θ) ^ 2)) * u θ) θ := by
    intro θ hθ
    have h1 := gamow_liouville_ode hθ.1 (hψ_d θ hθ) (hψ'_d θ hθ) (hode θ hθ)
    have hR : R (Real.cosh θ) = g θ ^ 2 := by
      rw [← hR_eq θ (Ioc_subset_Icc_self hθ)]
      exact (Real.sq_sqrt (le_of_lt (hR_pos θ (Ioc_subset_Icc_self hθ)))).symm
    rw [hR] at h1
    exact h1
  have hlo_ratio : Tendsto (fun θ => langerLowerFun Φ (g 0) θ / u θ) (𝓝[>] 0) (𝓝 1) := by
    have hsq_Φ : Tendsto (fun θ => Real.sqrt (Φ θ / θ)) (𝓝[>] 0) (𝓝 (Real.sqrt (g 0))) :=
      (Real.continuous_sqrt.tendsto (g 0)).comp hΦ_div
    have hbase : Tendsto (fun θ =>
        (Real.sqrt (g 0))⁻¹ * Real.sqrt (Φ θ / θ) * besselI0 (Φ θ) /
          (Real.sqrt (Real.sinh θ / θ) * ψ (Real.cosh θ))) (𝓝[>] 0) (𝓝 1) := by
      have h := ((((hsq_Φ.const_mul (Real.sqrt (g 0))⁻¹).mul hI0_Φ).div
        (hsq_sh_div.mul hψ_lim1) (by norm_num)))
      have hval : (Real.sqrt (g 0))⁻¹ * Real.sqrt (g 0) * 1 / (1 * 1) = 1 := by
        rw [inv_mul_cancel₀ (ne_of_gt hsqg0_pos)]; ring
      rwa [hval] at h
    refine hbase.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hθs] with θ hθ
    have hθp : 0 < θ := hθ.1
    have hsqθ : 0 < Real.sqrt θ := Real.sqrt_pos.mpr hθp
    have hΦp : 0 < Φ θ := lt_of_lt_of_le (mul_pos hθp (hg_pos θ ⟨le_of_lt hθp, le_of_lt hθ.2⟩))
      (hΦ_bds θ ⟨le_of_lt hθp, le_of_lt hθ.2⟩).1
    have hshp : 0 < Real.sinh θ := sinh_pos_of_pos_p1 hθp
    dsimp only [langerLowerFun, besselLiouville, u]
    rw [Real.sqrt_div (le_of_lt hΦp), Real.sqrt_div (le_of_lt hshp)]
    field_simp [ne_of_gt hsqθ, ne_of_gt (Real.sqrt_pos.mpr hshp), ne_of_gt (hψ_pos θ ⟨hθp, le_of_lt hθ.2⟩)]
  have hlo_W : Tendsto (wronskian (langerLowerFun Φ (g 0))
      (fun s => (Real.sqrt (g 0))⁻¹ * besselLiouvilleDeriv (Φ s) * g s) u u') (𝓝[>] 0) (𝓝 0) := by
    have hsq_Φ : Tendsto (fun θ => Real.sqrt (Φ θ / θ)) (𝓝[>] 0) (𝓝 (Real.sqrt (g 0))) :=
      (Real.continuous_sqrt.tendsto (g 0)).comp hΦ_div
    have ht1 : Tendsto (fun θ =>
        ((Φ θ / θ) * Real.cosh θ - g θ * (Real.sinh θ / θ)) /
          (2 * Real.sqrt (g 0) * Real.sqrt (Φ θ / θ) * Real.sqrt (Real.sinh θ / θ)) *
          besselI0 (Φ θ) * ψ (Real.cosh θ)) (𝓝[>] 0) (𝓝 0) := by
      have hnum : Tendsto (fun θ => (Φ θ / θ) * Real.cosh θ - g θ * (Real.sinh θ / θ)) (𝓝[>] 0) (𝓝 0) := by
        have h := (hΦ_div.mul hch_lim).sub (hg_lim.mul hsh_div)
        simpa using h
      have hden : Tendsto (fun θ => 2 * Real.sqrt (g 0) * Real.sqrt (Φ θ / θ) * Real.sqrt (Real.sinh θ / θ))
          (𝓝[>] 0) (𝓝 (2 * Real.sqrt (g 0) * Real.sqrt (g 0) * 1)) :=
        ((hsq_Φ.const_mul (2 * Real.sqrt (g 0))).mul hsq_sh_div)
      have hden_ne : 2 * Real.sqrt (g 0) * Real.sqrt (g 0) * 1 ≠ 0 := by positivity
      simpa using ((hnum.div hden hden_ne).mul hI0_Φ).mul hψ_lim1
    have ht2 : Tendsto (fun θ =>
        (Real.sqrt (g 0))⁻¹ * Real.sqrt (Φ θ) * besselI0 (Φ θ) *
          (Real.sqrt (Real.sinh θ) * Real.sinh θ * ψ' (Real.cosh θ))) (𝓝[>] 0) (𝓝 0) := by
      have hsqΦ0 : Tendsto (fun θ => Real.sqrt (Φ θ)) (𝓝[>] 0) (𝓝 0) := by
        simpa [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hΦ_lim0
      have hsqsh0 : Tendsto (fun θ => Real.sqrt (Real.sinh θ)) (𝓝[>] 0) (𝓝 0) := by
        simpa [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hsh_lim
      simpa using (((hsqΦ0.const_mul (Real.sqrt (g 0))⁻¹).mul hI0_Φ).mul ((hsqsh0.mul hsh_lim).mul hψ'_cont0))
    have ht3 : Tendsto (fun θ =>
        (Real.sqrt (g 0))⁻¹ * Real.sqrt (Φ θ) * besselI1 (Φ θ) * g θ *
          (Real.sqrt (Real.sinh θ) * ψ (Real.cosh θ))) (𝓝[>] 0) (𝓝 0) := by
      have hsqΦ0 : Tendsto (fun θ => Real.sqrt (Φ θ)) (𝓝[>] 0) (𝓝 0) := by
        simpa [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hΦ_lim0
      have hsqsh0 : Tendsto (fun θ => Real.sqrt (Real.sinh θ)) (𝓝[>] 0) (𝓝 0) := by
        simpa [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hsh_lim
      simpa using ((((hsqΦ0.const_mul (Real.sqrt (g 0))⁻¹).mul hI1_Φ).mul hg_lim).mul (hsqsh0.mul hψ_lim1))
    have htot := (ht1.add ht2).sub ht3
    simp only [add_zero, sub_zero] at htot
    refine htot.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hθs] with θ hθ
    have hθp : 0 < θ := hθ.1
    have hΦp : 0 < Φ θ := lt_of_lt_of_le (mul_pos hθp (hg_pos θ ⟨le_of_lt hθp, le_of_lt hθ.2⟩))
      (hΦ_bds θ ⟨le_of_lt hθp, le_of_lt hθ.2⟩).1
    have hshp : 0 < Real.sinh θ := sinh_pos_of_pos_p1 hθp
    have hsqθ : 0 < Real.sqrt θ := Real.sqrt_pos.mpr hθp
    have hsqΦ : 0 < Real.sqrt (Φ θ) := Real.sqrt_pos.mpr hΦp
    have hsqsh : 0 < Real.sqrt (Real.sinh θ) := Real.sqrt_pos.mpr hshp
    unfold wronskian langerLowerFun besselLiouville besselLiouvilleDeriv
    dsimp only [u, u']
    rw [Real.sqrt_div (le_of_lt hΦp), Real.sqrt_div (le_of_lt hshp)]
    have hsqΦ2 : Real.sqrt (Φ θ) ^ 2 = Φ θ := Real.sq_sqrt (le_of_lt hΦp)
    have hsqsh2 : Real.sqrt (Real.sinh θ) ^ 2 = Real.sinh θ := Real.sq_sqrt (le_of_lt hshp)
    have hsqθ2 : Real.sqrt θ ^ 2 = θ := Real.sq_sqrt (le_of_lt hθp)
    field_simp [ne_of_gt hθp, ne_of_gt hsqθ, ne_of_gt hsqΦ, ne_of_gt hsqsh, ne_of_gt hsqg0_pos]
    ring_nf
    rw [hsqΦ2, hsqsh2, hsqθ2]
    ring
  have hlower := langer_gamow_lower_bound hg0_pos hu_pos (fun θ hθ => (hu_ode θ hθ).1)
    (fun θ hθ => (hu_ode θ hθ).2) (fun θ hθ => hg_pos θ (Ioc_subset_Icc_self hθ))
    (fun θ hθ => hg'_le θ (Ioc_subset_Icc_self hθ))
    (fun θ hθ => hΦ_d θ (Ioc_subset_Icc_self hθ))
    (fun θ hθ => hg_d θ (Ioc_subset_Icc_self hθ))
    (fun θ hθ => (hΦ_bds θ (Ioc_subset_Icc_self hθ)).1)
    (fun θ hθ => (hΦ_bds θ (Ioc_subset_Icc_self hθ)).2)
    hlo_W hlo_ratio
  -- Upper bound via `langer_gamow_upper_bound`
  have hlgAmp_lim : Tendsto (lgAmp S) (𝓝[>] 0) (𝓝 (lgAmp S 0)) := by
    have h1 : Tendsto (fun θ => Real.sqrt (Real.sqrt (S θ))) (𝓝[>] 0) (𝓝 (Real.sqrt (Real.sqrt (S 0)))) :=
      (Real.continuous_sqrt.tendsto (Real.sqrt (S 0))).comp hsqS_lim
    exact h1.inv₀ (ne_of_gt (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hS0_pos)))
  have hlgAmp_pos : ∀ θ : ℝ, 0 < S θ → 0 < lgAmp S θ := fun θ hSθ => by
    unfold lgAmp; exact inv_pos.mpr (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hSθ))
  have hup_ratio : Tendsto (fun θ => u θ / langerUpperFun Θ S θ) (𝓝[>] 0) (𝓝 1) := by
    have hsq_Θ : Tendsto (fun θ => Real.sqrt (Θ θ / θ)) (𝓝[>] 0) (𝓝 (Real.sqrt (Real.sqrt (S 0)))) :=
      (Real.continuous_sqrt.tendsto (Real.sqrt (S 0))).comp hΘ_div
    have hbase : Tendsto (fun θ =>
        (Real.sqrt (Real.sinh θ / θ) * ψ (Real.cosh θ)) /
          (Real.sqrt (Θ θ / θ) * besselI0 (Θ θ) * lgAmp S θ)) (𝓝[>] 0) (𝓝 1) := by
      have hden_val : Real.sqrt (Real.sqrt (S 0)) * 1 * lgAmp S 0 = 1 := by
        unfold lgAmp; rw [mul_one, mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hS0_pos)))]
      have h := (hsq_sh_div.mul hψ_lim1).div ((hsq_Θ.mul hI0_Θ).mul hlgAmp_lim) (by rw [hden_val]; norm_num)
      rw [hden_val] at h; simpa [Pi.div_def] using h
    refine hbase.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hθs] with θ hθ
    have hθp : 0 < θ := hθ.1
    have hsqθ : 0 < Real.sqrt θ := Real.sqrt_pos.mpr hθp
    have hΘp : 0 < Θ θ := lt_of_lt_of_le (mul_pos hθp (Real.sqrt_pos.mpr (hS_pos θ ⟨le_of_lt hθp, le_of_lt hθ.2⟩)))
      (hΘ_ge θ ⟨le_of_lt hθp, le_of_lt hθ.2⟩)
    have hshp : 0 < Real.sinh θ := sinh_pos_of_pos_p1 hθp
    dsimp only [langerUpperFun, besselLiouville, u]
    rw [Real.sqrt_div (le_of_lt hΘp), Real.sqrt_div (le_of_lt hshp)]
    field_simp [ne_of_gt hsqθ, ne_of_gt (Real.sqrt_pos.mpr hΘp), ne_of_gt (besselI0_pos (Θ θ)),
      ne_of_gt (hlgAmp_pos θ (hS_pos θ ⟨le_of_lt hθp, le_of_lt hθ.2⟩))]
  have hup_W : Tendsto (wronskian u u' (langerUpperFun Θ S)
      (fun t => (-(S' t / (4 * S t)) * besselLiouville (Θ t) +
        Real.sqrt (S t) * besselLiouvilleDeriv (Θ t)) * lgAmp S t)) (𝓝[>] 0) (𝓝 0) := by
    have hsq_Θ : Tendsto (fun θ => Real.sqrt (Θ θ / θ)) (𝓝[>] 0) (𝓝 (Real.sqrt (Real.sqrt (S 0)))) :=
      (Real.continuous_sqrt.tendsto (Real.sqrt (S 0))).comp hΘ_div
    have hsqΘ0 : Tendsto (fun θ => Real.sqrt (Θ θ)) (𝓝[>] 0) (𝓝 0) := by
      simpa [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hΘ_lim0
    have hsqsh0 : Tendsto (fun θ => Real.sqrt (Real.sinh θ)) (𝓝[>] 0) (𝓝 0) := by
      simpa [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hsh_lim
    have ht1 : Tendsto (fun θ =>
        ((Real.sinh θ / θ) * Real.sqrt (S θ) - Real.cosh θ * (Θ θ / θ)) /
          (2 * Real.sqrt (Real.sinh θ / θ) * Real.sqrt (Θ θ / θ)) *
          besselI0 (Θ θ) * ψ (Real.cosh θ) * lgAmp S θ) (𝓝[>] 0) (𝓝 0) := by
      have hnum : Tendsto (fun θ => (Real.sinh θ / θ) * Real.sqrt (S θ) - Real.cosh θ * (Θ θ / θ)) (𝓝[>] 0) (𝓝 0) := by
        simpa using (hsh_div.mul hsqS_lim).sub (hch_lim.mul hΘ_div)
      have hden := (hsq_sh_div.const_mul 2).mul hsq_Θ
      have hden_ne : 2 * 1 * Real.sqrt (Real.sqrt (S 0)) ≠ 0 := by positivity
      simpa using (((hnum.div hden hden_ne).mul hI0_Θ).mul hψ_lim1).mul hlgAmp_lim
    have ht2 : Tendsto (fun θ =>
        Real.sqrt (Real.sinh θ) * ψ (Real.cosh θ) *
          (-(S' θ / (4 * S θ)) * (Real.sqrt (Θ θ) * besselI0 (Θ θ)) +
            Real.sqrt (S θ) * (Real.sqrt (Θ θ) * besselI1 (Θ θ))) * lgAmp S θ) (𝓝[>] 0) (𝓝 0) := by
      have hrat := hS'_lim.div (hS_lim.const_mul 4) (by positivity)
      have hbr := ((hrat.neg.mul (hsqΘ0.mul hI0_Θ)).add (hsqS_lim.mul (hsqΘ0.mul hI1_Θ)))
      simpa using (((hsqsh0.mul hψ_lim1).mul hbr).mul hlgAmp_lim)
    have ht3 : Tendsto (fun θ =>
        Real.sqrt (Real.sinh θ) * Real.sinh θ * ψ' (Real.cosh θ) *
          (Real.sqrt (Θ θ) * besselI0 (Θ θ) * lgAmp S θ)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (((hsqsh0.mul hsh_lim).mul hψ'_cont0).mul ((hsqΘ0.mul hI0_Θ).mul hlgAmp_lim))
    have htot := (ht1.add ht2).sub ht3
    simp only [add_zero, sub_zero] at htot
    refine htot.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hθs] with θ hθ
    have hθp : 0 < θ := hθ.1
    have hΘp : 0 < Θ θ := lt_of_lt_of_le (mul_pos hθp (Real.sqrt_pos.mpr (hS_pos θ ⟨le_of_lt hθp, le_of_lt hθ.2⟩)))
      (hΘ_ge θ ⟨le_of_lt hθp, le_of_lt hθ.2⟩)
    have hshp : 0 < Real.sinh θ := sinh_pos_of_pos_p1 hθp
    have hsqθ : 0 < Real.sqrt θ := Real.sqrt_pos.mpr hθp
    have hsqΘ : 0 < Real.sqrt (Θ θ) := Real.sqrt_pos.mpr hΘp
    have hsqsh : 0 < Real.sqrt (Real.sinh θ) := Real.sqrt_pos.mpr hshp
    unfold wronskian langerUpperFun besselLiouville besselLiouvilleDeriv
    dsimp only [u, u']
    rw [Real.sqrt_div (le_of_lt hΘp), Real.sqrt_div (le_of_lt hshp)]
    have hsqΘ2 : Real.sqrt (Θ θ) ^ 2 = Θ θ := Real.sq_sqrt (le_of_lt hΘp)
    have hsqsh2 : Real.sqrt (Real.sinh θ) ^ 2 = Real.sinh θ := Real.sq_sqrt (le_of_lt hshp)
    have hsqθ2 : Real.sqrt θ ^ 2 = θ := Real.sq_sqrt (le_of_lt hθp)
    field_simp [ne_of_gt hθp, ne_of_gt hsqθ, ne_of_gt hsqΘ, ne_of_gt hsqsh,
      ne_of_gt (hS_pos θ ⟨le_of_lt hθp, le_of_lt hθ.2⟩)]
    ring_nf
    rw [hsqΘ2, hsqsh2, hsqθ2]
    ring
  have hupper := langer_gamow_upper_bound hu_pos (fun θ hθ => (hu_ode θ hθ).1)
    (fun θ hθ => by
      have h1 := (hu_ode θ hθ).2
      have hSsub : S θ - 1 / 3 = g θ ^ 2 := by
        dsimp only [S, g]
        rw [Real.sq_sqrt (le_of_lt (hR_pos θ (Ioc_subset_Icc_self hθ)))]
        ring
      rwa [hSsub])
    (fun θ hθ => hS_pos θ (Ioc_subset_Icc_self hθ))
    (fun θ hθ => hR''_le θ (Ioc_subset_Icc_self hθ))
    (fun θ hθ => hS_d θ (Ioc_subset_Icc_self hθ))
    (fun θ hθ => hS'_d θ (Ioc_subset_Icc_self hθ))
    (fun θ hθ => hΘ_d θ (Ioc_subset_Icc_self hθ))
    (fun θ hθ => hΘ_ge θ (Ioc_subset_Icc_self hθ))
    hup_W hup_ratio
  intro θ hθ
  have hsh_pos : 0 < Real.sinh θ := sinh_pos_of_pos_p1 hθ.1
  have hsqsh_pos : 0 < Real.sqrt (Real.sinh θ) := Real.sqrt_pos.mpr hsh_pos
  have hΦ_nn : 0 ≤ Φ θ := le_trans (mul_nonneg (le_of_lt hθ.1) (le_of_lt (hg_pos θ (Ioc_subset_Icc_self hθ))))
    (hΦ_bds θ (Ioc_subset_Icc_self hθ)).1
  have hΘ_nn : 0 ≤ Θ θ := le_trans (mul_nonneg (le_of_lt hθ.1) (Real.sqrt_nonneg _))
    (hΘ_ge θ (Ioc_subset_Icc_self hθ))
  constructor
  · have h1 := hlower θ hθ
    dsimp only [langerLowerFun, besselLiouville, u] at h1
    have hdiv := div_le_div_of_nonneg_right h1 (le_of_lt hsqsh_pos)
    have hrhs : Real.sqrt (Real.sinh θ) * ψ (Real.cosh θ) / Real.sqrt (Real.sinh θ) = ψ (Real.cosh θ) :=
      mul_div_cancel_left₀ _ (ne_of_gt hsqsh_pos)
    have hlhs : (Real.sqrt (g 0))⁻¹ * (Real.sqrt (Φ θ) * besselI0 (Φ θ)) / Real.sqrt (Real.sinh θ) =
        Real.sqrt (Φ θ / (Real.sqrt (Rtilde 0) * Real.sinh θ)) * besselI0 (Φ θ) := by
      rw [Real.sqrt_div hΦ_nn, Real.sqrt_mul (le_of_lt hg0_pos)]
      dsimp only [g]
      field_simp [ne_of_gt hsqg0_pos, ne_of_gt hsqsh_pos]
    linarith
  · have h2 := hupper θ hθ
    dsimp only [langerUpperFun, besselLiouville, u] at h2
    have hdiv := div_le_div_of_nonneg_right h2 (le_of_lt hsqsh_pos)
    have hlhs : Real.sqrt (Real.sinh θ) * ψ (Real.cosh θ) / Real.sqrt (Real.sinh θ) = ψ (Real.cosh θ) :=
      mul_div_cancel_left₀ _ (ne_of_gt hsqsh_pos)
    have hrhs : lgAmp S θ * (Real.sqrt (Θ θ) * besselI0 (Θ θ)) / Real.sqrt (Real.sinh θ) =
        lgAmp S θ * Real.sqrt (Θ θ / Real.sinh θ) * besselI0 (Θ θ) := by
      rw [Real.sqrt_div hΘ_nn]
      field_simp [ne_of_gt hsqsh_pos]
    linarith

private lemma intervalIntegral_clamped_hasDerivAt {f : ℝ → ℝ} {θs : ℝ}
    (hθs : 0 < θs) (hf : ContinuousOn f (Icc 0 θs)) :
    ∃ Φ : ℝ → ℝ, Φ 0 = 0 ∧
      (∀ θ ∈ Icc 0 θs, Φ θ = ∫ s in (0 : ℝ)..θ, f s) ∧
      (∀ θ ∈ Icc 0 θs, HasDerivAt Φ (f θ) θ) := by
  let clamp : ℝ → ℝ := fun s => max 0 (min s θs)
  have hclamp_cont : Continuous clamp :=
    continuous_const.max (continuous_id.min continuous_const)
  have hclamp_mem : ∀ s : ℝ, clamp s ∈ Icc 0 θs := fun s =>
    ⟨le_max_left _ _, max_le (le_of_lt hθs) (min_le_right _ _)⟩
  have hclamp_id : ∀ s ∈ Icc 0 θs, clamp s = s := fun s hs => by
    dsimp only [clamp]
    rw [min_eq_left hs.2, max_eq_right hs.1]
  let fext : ℝ → ℝ := fun s => f (clamp s)
  have hfext_cont : Continuous fext := hf.comp_continuous hclamp_cont hclamp_mem
  refine ⟨fun θ => ∫ s in (0 : ℝ)..θ, fext s, intervalIntegral.integral_same, ?_, ?_⟩
  · intro θ hθ
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le hθ.1] at hs
    dsimp only [fext]
    rw [hclamp_id s ⟨hs.1, le_trans hs.2 hθ.2⟩]
  · intro θ hθ
    have hd := intervalIntegral.integral_hasDerivAt_right
      (hfext_cont.intervalIntegrable 0 θ)
      (hfext_cont.stronglyMeasurableAtFilter _ _)
      hfext_cont.continuousAt
    dsimp only [fext] at hd
    rwa [hclamp_id θ hθ] at hd

/-- **Theorem 10(1) (End-to-End `C²` Two-Sided Shifted Langer–`I₀` Gamow Enclosure with Literal `intervalIntegral`):**
For ANY `C²` Gamow solution `ψ` of `((t^2 - 1) ψ')' - R(t) ψ = 0` on `[1, cosh θs]` (`θs > 0`,
`ψ 1 = 1`, `ψ > 0` on `(1, cosh θs]`) with positive decreasing concave `R̃(θ) = R(cosh θ)` on `[0, θs]`,
letting `Φ(θ) = ∫ s in 0..θ, √(R̃ s)` and `Θ(θ) = ∫ s in 0..θ, √(R̃ s + 1/3)` be the genuine
Lebesgue interval integrals, every `θ ∈ (0, θs]` satisfies:
1. Lower: `√(Φ θ / (√(R̃ 0) * sinh θ)) * I₀(Φ θ) ≤ ψ (cosh θ)`;
2. Upper: `ψ (cosh θ) ≤ (R̃ θ + 1/3)^{-1/4} * √(Θ θ / sinh θ) * I₀(Θ θ)`. -/
theorem gamow_langer_two_sided_c2
    {R Rtilde Rtilde' Rtilde'' ψ ψ' ψ'' : ℝ → ℝ} {θs : ℝ}
    (hθs : 0 < θs) (hR_eq : ∀ θ ∈ Icc 0 θs, Rtilde θ = R (Real.cosh θ))
    (hR_pos : ∀ θ ∈ Icc 0 θs, 0 < Rtilde θ)
    (hR_d : ∀ θ ∈ Icc 0 θs, HasDerivAt Rtilde (Rtilde' θ) θ)
    (hR'_d : ∀ θ ∈ Icc 0 θs, HasDerivAt Rtilde' (Rtilde'' θ) θ)
    (hR'_le : ∀ θ ∈ Icc 0 θs, Rtilde' θ ≤ 0)
    (hR''_le : ∀ θ ∈ Icc 0 θs, Rtilde'' θ ≤ 0)
    (hψ1 : ψ 1 = 1)
    (hψ_cont0 : Tendsto (fun θ => ψ (Real.cosh θ)) (𝓝[>] 0) (𝓝 (ψ 1)))
    (hψ'_cont0 : Tendsto (fun θ => ψ' (Real.cosh θ)) (𝓝[>] 0) (𝓝 (ψ' 1)))
    (hψ_pos : ∀ θ ∈ Ioc 0 θs, 0 < ψ (Real.cosh θ))
    (hψ_d : ∀ θ ∈ Ioc 0 θs, HasDerivAt ψ (ψ' (Real.cosh θ)) (Real.cosh θ))
    (hψ'_d : ∀ θ ∈ Ioc 0 θs, HasDerivAt ψ' (ψ'' (Real.cosh θ)) (Real.cosh θ))
    (hode : ∀ θ ∈ Ioc 0 θs,
      ((Real.cosh θ) ^ 2 - 1) * ψ'' (Real.cosh θ) + 2 * Real.cosh θ * ψ' (Real.cosh θ) -
        R (Real.cosh θ) * ψ (Real.cosh θ) = 0) :
    ∀ θ ∈ Ioc 0 θs,
      let Φ : ℝ := ∫ s in (0 : ℝ)..θ, Real.sqrt (Rtilde s)
      let Θ : ℝ := ∫ s in (0 : ℝ)..θ, Real.sqrt (Rtilde s + 1 / 3)
      Real.sqrt (Φ / (Real.sqrt (Rtilde 0) * Real.sinh θ)) * besselI0 Φ ≤ ψ (Real.cosh θ) ∧
      ψ (Real.cosh θ) ≤
        lgAmp (fun x => Rtilde x + 1 / 3) θ * Real.sqrt (Θ / Real.sinh θ) * besselI0 Θ := by
  have hR_cont : ContinuousOn Rtilde (Icc 0 θs) := fun θ hθ =>
    (hR_d θ hθ).continuousAt.continuousWithinAt
  have hsqR_cont : ContinuousOn (fun s => Real.sqrt (Rtilde s)) (Icc 0 θs) :=
    Real.continuous_sqrt.comp_continuousOn hR_cont
  have hsqS_cont : ContinuousOn (fun s => Real.sqrt (Rtilde s + 1 / 3)) (Icc 0 θs) :=
    Real.continuous_sqrt.comp_continuousOn (hR_cont.add continuousOn_const)
  obtain ⟨Φ, hΦ0, hΦ_eq, hΦ_d⟩ := intervalIntegral_clamped_hasDerivAt hθs hsqR_cont
  obtain ⟨Θ, hΘ0, hΘ_eq, hΘ_d⟩ := intervalIntegral_clamped_hasDerivAt hθs hsqS_cont
  have hmain := gamow_langer_two_sided_of_antideriv hθs hR_eq hR_pos hR_d hR'_d hR'_le hR''_le
    hΦ0 hΦ_d hΘ0 hΘ_d hψ1 hψ_cont0 hψ'_cont0 hψ_pos hψ_d hψ'_d hode
  intro θ hθ
  have hθ_cc : θ ∈ Icc 0 θs := Ioc_subset_Icc_self hθ
  have hres := hmain θ hθ
  rw [hΦ_eq θ hθ_cc, hΘ_eq θ hθ_cc] at hres
  exact hres

/-! ## Concrete Non-Vacuity Witnesses -/

/-- **Witness 1 (Standalone pure-Mathlib Hyperbolic Split-DSP on `Q₋ = 8, Q₊ = 4`, `w(t) = exp(√12 t)`):** -/
example :
    (Real.exp (Real.sqrt 12 * 1)) ^ 2 ≤
      Real.exp (2 * (Real.sqrt 12 * 1 - Real.sqrt 12 * 0)) *
        ((8 + 4) * (Real.exp (Real.sqrt 12 * 0)) ^ 2 + (Real.sqrt 12 * Real.exp (Real.sqrt 12 * 0)) ^ 2) / (4 + 7) := by
  refine (hyperbolic_sdsp_two_sided_bounds (Qminus := fun _ => (8 : ℝ)) (Qplus := fun _ => (4 : ℝ))
    (Qminus' := fun _ => 0) (Qplus' := fun _ => 0) (Φ := fun x => Real.sqrt 12 * x) (Φ' := fun _ => Real.sqrt 12)
    (w := fun x => Real.exp (Real.sqrt 12 * x)) (w' := fun x => Real.sqrt 12 * Real.exp (Real.sqrt 12 * x))
    (a := 0) (b := 1) (Λp := 7) (Λm := 3) zero_le_one (fun t _ => hasDerivAt_const t 8) (fun t _ => hasDerivAt_const t 4)
    (fun t _ => by simpa using (hasDerivAt_id t).const_mul (Real.sqrt 12))
    (fun t _ => ((by simpa using (hasDerivAt_id t).const_mul (Real.sqrt 12) :
      HasDerivAt (fun x => Real.sqrt 12 * x) (Real.sqrt 12) t).exp).congr_deriv (by ring))
    (fun t _ => ((by simpa using (hasDerivAt_id t).const_mul (Real.sqrt 12) :
      HasDerivAt (fun x => Real.sqrt 12 * x) (Real.sqrt 12) t).exp.const_mul (Real.sqrt 12)).congr_deriv (by
        have hsq : Real.sqrt 12 * Real.sqrt 12 = 12 := Real.mul_self_sqrt (by norm_num)
        linear_combination Real.exp (Real.sqrt 12 * t) * hsq))
    (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => by norm_num) (fun _ _ => by norm_num)
    (fun _ _ => by norm_num) (fun _ _ => by norm_num) (fun _ _ => by norm_num) 1 ⟨zero_le_one, le_rfl⟩).2.2

/-- **Witness 2 (Constant-Cap Linear Bridge at `M = 0` on `u(t) = 1 + t` over `[0, 1]`):** -/
example : (1 + (1 : ℝ)) ≤ (1 + 0) * (1 + 1 * (1 - 0)) :=
  constant_cap_linear_bridge (u := fun t => 1 + t) (u' := fun _ => 1) (Pu := fun _ => 0)
    (θ₁ := 0) (θ₂ := 1) (lam₁ := 1) zero_le_one zero_le_one (fun t ht => by linarith [ht.1])
    (fun t _ => by simpa using (hasDerivAt_id' t).const_add (1 : ℝ))
    (fun t _ => by simpa using hasDerivAt_const t (1 : ℝ)) (fun _ _ => le_rfl) (by norm_num)

end SplitDualSoninPolya
