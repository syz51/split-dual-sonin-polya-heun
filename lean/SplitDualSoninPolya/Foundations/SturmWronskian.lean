/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic
import SplitDualSoninPolya.Foundations.BesselI0
import SplitDualSoninPolya.Core.GeneralHeunAndGamow

import SplitDualSoninPolya.Defs
/-!
# Sturm–Wronskian Comparison & Shifted Langer–`I₀` Gamow Tunneling Bounds (`Foundations`)

Pure-Mathlib formalization of Sturm–Wronskian comparison for second-order hyperbolic ODEs on both
compact intervals `[a, b]` and half-open regular-singular intervals `(a, b]`, the constant-cap
hyperbolic bridge, and the full unconditional two-sided Shifted Langer–`I₀` Gamow tunneling theorem
(Theorem 10, Proposition 9):

1. **Wronskian Derivative & Sturm Comparison (`wronskian`, `hasDerivAt_wronskian`,
   `sturm_wronskian_comparison_Icc`, `sturm_wronskian_comparison_Ioc`):**
   For `u'' = P_u u`, `v'' = P_v v` with `u, v > 0` and `P_u ≤ P_v`, proves `W' = (P_v - P_u) u v ≥ 0`,
   logarithmic-derivative dominance `u'/u ≤ v'/v`, monotonicity of `u/v`, and `u ≤ v` (both on
   `[a, b]` and on regular-singular `(a, b]` via `𝓝[>] a` limits).
2. **Constant-Cap Hyperbolic Bridge (`constant_cap_hyperbolic_bridge`):**
   Proves the constant-cap Airy bridge (Proposition 9): if `u'' ≤ M^2 u` (`M > 0`) on `[θ₁, θ₂]` with `u > 0` and
   `u'(θ₁)/u(θ₁) ≤ λ₁` (`0 ≤ λ₁`), then `u(θ₂) ≤ u(θ₁) (cosh(M(θ₂-θ₁)) + (λ₁/M) sinh(M(θ₂-θ₁)))`.
3. **Unconditional Shifted Langer–`I₀` Gamow Bounds (`langer_gamow_lower_bound`,
   `langer_gamow_upper_bound`):**
   Combines `BesselI0.langerLowerFun_ode`, `BesselI0.langerUpperFun_ode`,
   `GeneralHeunAndGamow.langer_lower_uncond_riccati_ineq`,
   `GeneralHeunAndGamow.langer_upper_schwarzian_ineq`, and `sturm_wronskian_comparison_Ioc` to
   prove `v_lo(θ_*) / √(sinh θ_*) ≤ ψ(cosh θ_*) ≤ v_up(θ_*) / √(sinh θ_*)`.
4. **Concrete Analytic Gamow Theorem (`legendreP1_gamow_two_sided_bound`):**
   For the exact Legendre `P₁(cosh θ) = cosh θ` Gamow solution (`R ≡ 2`), proves unconditionally
   for all `θ_* > 0`:
   `√(θ_* / sinh θ_*) * I₀(√2 θ_*) ≤ cosh θ_* ≤ √(θ_* / sinh θ_*) * I₀(√(7/3) θ_*)`.
-/

set_option autoImplicit false

open Set Filter Topology

namespace SplitDualSoninPolya

/-! ## Part 1: Wronskian Derivative & Sturm–Wronskian Comparison -/

/-- Wronskian `W[u, v](t) = u(t) v'(t) - u'(t) v(t)`. -/
def wronskian (u u' v v' : ℝ → ℝ) (t : ℝ) : ℝ :=
  u t * v' t - u' t * v t

/-- **Exact Wronskian Derivative Identity:**
For `u''(t) = P_u u(t)` and `v''(t) = P_v v(t)`, `W[u, v]'(t) = (P_v - P_u) u(t) v(t)`. -/
theorem hasDerivAt_wronskian {u u' v v' : ℝ → ℝ} {Pu Pv t : ℝ}
    (hu : HasDerivAt u (u' t) t) (hu' : HasDerivAt u' (Pu * u t) t)
    (hv : HasDerivAt v (v' t) t) (hv' : HasDerivAt v' (Pv * v t) t) :
    HasDerivAt (wronskian u u' v v') ((Pv - Pu) * u t * v t) t := by
  unfold wronskian
  refine ((hu.fun_mul hv').fun_sub (hu'.fun_mul hv)).congr_deriv ?_
  ring

/-- **Sturm–Wronskian Comparison Theorem on `[a, b]`:**
If `u, v > 0`, `u'' = P_u u`, `v'' = P_v v`, `P_u ≤ P_v` on `[a, b]`, and `0 ≤ W[u, v](a)`, then
for all `t ∈ [a, b]`: `0 ≤ W[u, v](t)`, `u'(t)/u(t) ≤ v'(t)/v(t)`, and `u(t)/v(t) ≤ u(a)/v(a)`. -/
theorem sturm_wronskian_comparison_Icc
    {u u' v v' Pu Pv : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hu_pos : ∀ t ∈ Icc a b, 0 < u t)
    (hv_pos : ∀ t ∈ Icc a b, 0 < v t)
    (hu : ∀ t ∈ Icc a b, HasDerivAt u (u' t) t)
    (hu' : ∀ t ∈ Icc a b, HasDerivAt u' (Pu t * u t) t)
    (hv : ∀ t ∈ Icc a b, HasDerivAt v (v' t) t)
    (hv' : ∀ t ∈ Icc a b, HasDerivAt v' (Pv t * v t) t)
    (hP : ∀ t ∈ Icc a b, Pu t ≤ Pv t)
    (hW0 : 0 ≤ wronskian u u' v v' a) :
    ∀ t ∈ Icc a b,
      0 ≤ wronskian u u' v v' t ∧
      u' t / u t ≤ v' t / v t ∧
      u t / v t ≤ u a / v a := by
  have hW_d : ∀ t ∈ Icc a b,
      HasDerivAt (wronskian u u' v v') ((Pv t - Pu t) * u t * v t) t :=
    fun t ht => hasDerivAt_wronskian (hu t ht) (hu' t ht) (hv t ht) (hv' t ht)
  have hW_mono : MonotoneOn (wronskian u u' v v') (Icc a b) :=
    monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (fun t ht => (hW_d t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hW_d t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        have ht_icc := interior_subset ht
        rw [(hW_d t ht_icc).deriv]
        have h1 : 0 ≤ Pv t - Pu t := sub_nonneg.mpr (hP t ht_icc)
        exact mul_nonneg (mul_nonneg h1 (le_of_lt (hu_pos t ht_icc))) (le_of_lt (hv_pos t ht_icc)))
  have hW_nn : ∀ t ∈ Icc a b, 0 ≤ wronskian u u' v v' t :=
    fun t ht => le_trans hW0 (hW_mono ⟨le_rfl, hab⟩ ht ht.1)
  have hratio_d : ∀ t ∈ Icc a b,
      HasDerivAt (fun s => u s / v s) (-(wronskian u u' v v' t) / (v t) ^ 2) t := by
    intro t ht
    refine ((hu t ht).fun_div (hv t ht) (ne_of_gt (hv_pos t ht))).congr_deriv ?_
    unfold wronskian; ring
  have hratio_anti : AntitoneOn (fun s => u s / v s) (Icc a b) :=
    antitoneOn_of_deriv_nonpos (convex_Icc a b)
      (fun t ht => (hratio_d t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hratio_d t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        have ht_icc := interior_subset ht
        rw [(hratio_d t ht_icc).deriv]
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hW_nn t ht_icc)) (sq_nonneg _))
  intro t ht
  refine ⟨hW_nn t ht, ?_, hratio_anti ⟨le_rfl, hab⟩ ht ht.1⟩
  have hWt : 0 ≤ u t * v' t - u' t * v t := hW_nn t ht
  rw [div_le_div_iff₀ (hu_pos t ht) (hv_pos t ht)]
  linarith

/-- **Sturm–Wronskian Comparison Theorem on Half-Open Regular-Singular Interval `(a, b]`:**
If `u, v > 0`, `u'' = P_u u`, `v'' = P_v v`, `P_u ≤ P_v` on `(a, b]`, `W[u, v](s) → w₀ ≥ 0` and
`u(s)/v(s) → c₀ ≤ 1` as `s → a⁺`, then for all `t ∈ (a, b]`:
`0 ≤ W[u, v](t)`, `u'(t)/u(t) ≤ v'(t)/v(t)`, and `u(t) ≤ v(t)`. -/
theorem sturm_wronskian_comparison_Ioc
    {u u' v v' Pu Pv : ℝ → ℝ} {a b w₀ c₀ : ℝ}
    (hu_pos : ∀ t ∈ Ioc a b, 0 < u t)
    (hv_pos : ∀ t ∈ Ioc a b, 0 < v t)
    (hu : ∀ t ∈ Ioc a b, HasDerivAt u (u' t) t)
    (hu' : ∀ t ∈ Ioc a b, HasDerivAt u' (Pu t * u t) t)
    (hv : ∀ t ∈ Ioc a b, HasDerivAt v (v' t) t)
    (hv' : ∀ t ∈ Ioc a b, HasDerivAt v' (Pv t * v t) t)
    (hP : ∀ t ∈ Ioc a b, Pu t ≤ Pv t)
    (hW_lim : Tendsto (wronskian u u' v v') (𝓝[>] a) (𝓝 w₀)) (hw₀ : 0 ≤ w₀)
    (hratio_lim : Tendsto (fun s => u s / v s) (𝓝[>] a) (𝓝 c₀)) (hc₀ : c₀ ≤ 1) :
    ∀ t ∈ Ioc a b,
      0 ≤ wronskian u u' v v' t ∧
      u' t / u t ≤ v' t / v t ∧
      u t ≤ v t := by
  have hW_mono_sub : ∀ s t : ℝ, a < s → s ≤ t → t ≤ b →
      wronskian u u' v v' s ≤ wronskian u u' v v' t := by
    intro s t has hst htb
    have hsub : Icc s t ⊆ Ioc a b := fun x hx => ⟨lt_of_lt_of_le has hx.1, le_trans hx.2 htb⟩
    have hW_d : ∀ x ∈ Icc s t,
        HasDerivAt (wronskian u u' v v') ((Pv x - Pu x) * u x * v x) x :=
      fun x hx => hasDerivAt_wronskian (hu x (hsub hx)) (hu' x (hsub hx))
        (hv x (hsub hx)) (hv' x (hsub hx))
    have hmono : MonotoneOn (wronskian u u' v v') (Icc s t) :=
      monotoneOn_of_deriv_nonneg (convex_Icc s t)
        (fun x hx => (hW_d x hx).continuousAt.continuousWithinAt)
        (fun x hx => (hW_d x (interior_subset hx)).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          have hx' := hsub (interior_subset hx)
          rw [(hW_d x (interior_subset hx)).deriv]
          exact mul_nonneg (mul_nonneg (sub_nonneg.mpr (hP x hx')) (le_of_lt (hu_pos x hx')))
            (le_of_lt (hv_pos x hx')))
    exact hmono ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩ hst
  have hW_nn : ∀ t ∈ Ioc a b, 0 ≤ wronskian u u' v v' t := by
    intro t ht
    have hle : w₀ ≤ wronskian u u' v v' t := by
      refine le_of_tendsto hW_lim ?_
      filter_upwards [Ioo_mem_nhdsGT ht.1] with s hs
      exact hW_mono_sub s t hs.1 (le_of_lt hs.2) ht.2
    exact le_trans hw₀ hle
  have hratio_anti_sub : ∀ s t : ℝ, a < s → s ≤ t → t ≤ b → u t / v t ≤ u s / v s := by
    intro s t has hst htb
    have hsub : Icc s t ⊆ Ioc a b := fun x hx => ⟨lt_of_lt_of_le has hx.1, le_trans hx.2 htb⟩
    have hcomp := sturm_wronskian_comparison_Icc hst
      (fun x hx => hu_pos x (hsub hx)) (fun x hx => hv_pos x (hsub hx))
      (fun x hx => hu x (hsub hx)) (fun x hx => hu' x (hsub hx))
      (fun x hx => hv x (hsub hx)) (fun x hx => hv' x (hsub hx))
      (fun x hx => hP x (hsub hx)) (hW_nn s ⟨has, le_trans hst htb⟩)
    exact (hcomp t ⟨hst, le_rfl⟩).2.2
  intro t ht
  have hWt : 0 ≤ wronskian u u' v v' t := hW_nn t ht
  have hlog : u' t / u t ≤ v' t / v t := by
    have h : 0 ≤ u t * v' t - u' t * v t := hWt
    rw [div_le_div_iff₀ (hu_pos t ht) (hv_pos t ht)]
    linarith
  have hratio_le : u t / v t ≤ c₀ := by
    refine ge_of_tendsto hratio_lim ?_
    filter_upwards [Ioo_mem_nhdsGT ht.1] with s hs
    exact hratio_anti_sub s t hs.1 (le_of_lt hs.2) ht.2
  have hle1 : u t / v t ≤ 1 := le_trans hratio_le hc₀
  have huv : u t ≤ v t := by
    have := (div_le_one (hv_pos t ht)).mp hle1
    exact this
  exact ⟨hWt, hlog, huv⟩

/-! ## Part 2: Constant-Cap Hyperbolic Bridge (Proposition 9) -/

/-- **Constant-Cap Hyperbolic / Airy Bridge (Proposition 9):**
If `u > 0` solves `u''(t) = P_u(t) u(t)` with `P_u(t) ≤ M^2` (`M > 0`) on `[θ₁, θ₂]` and
`u'(θ₁) / u(θ₁) ≤ λ₁` (`0 ≤ λ₁`), then
`u(θ₂) ≤ u(θ₁) * (cosh(M (θ₂ - θ₁)) + (λ₁ / M) * sinh(M (θ₂ - θ₁)))`. -/
theorem constant_cap_hyperbolic_bridge
    {u u' Pu : ℝ → ℝ} {θ₁ θ₂ M lam₁ : ℝ}
    (hθ : θ₁ ≤ θ₂) (hM : 0 < M) (hlam : 0 ≤ lam₁)
    (hu_pos : ∀ t ∈ Icc θ₁ θ₂, 0 < u t)
    (hu : ∀ t ∈ Icc θ₁ θ₂, HasDerivAt u (u' t) t)
    (hu' : ∀ t ∈ Icc θ₁ θ₂, HasDerivAt u' (Pu t * u t) t)
    (hP_le : ∀ t ∈ Icc θ₁ θ₂, Pu t ≤ M ^ 2)
    (hinit : u' θ₁ / u θ₁ ≤ lam₁) :
    u θ₂ ≤ u θ₁ * (Real.cosh (M * (θ₂ - θ₁)) + (lam₁ / M) * Real.sinh (M * (θ₂ - θ₁))) := by
  let v : ℝ → ℝ := fun t =>
    u θ₁ * (Real.cosh (M * (t - θ₁)) + (lam₁ / M) * Real.sinh (M * (t - θ₁)))
  let v' : ℝ → ℝ := fun t =>
    u θ₁ * (M * Real.sinh (M * (t - θ₁)) + lam₁ * Real.cosh (M * (t - θ₁)))
  have hu1_pos : 0 < u θ₁ := hu_pos θ₁ ⟨le_rfl, hθ⟩
  have hv_pos : ∀ t ∈ Icc θ₁ θ₂, 0 < v t := by
    intro t ht
    have hch : 0 < Real.cosh (M * (t - θ₁)) := Real.cosh_pos _
    have hsh : 0 ≤ Real.sinh (M * (t - θ₁)) := by
      rw [Real.sinh_eq]
      have harg : 0 ≤ M * (t - θ₁) := mul_nonneg (le_of_lt hM) (sub_nonneg.mpr ht.1)
      have h1 : Real.exp (-(M * (t - θ₁))) ≤ Real.exp (M * (t - θ₁)) :=
        Real.exp_le_exp.mpr (by linarith)
      linarith
    have hsum : 0 < Real.cosh (M * (t - θ₁)) + (lam₁ / M) * Real.sinh (M * (t - θ₁)) := by
      have : 0 ≤ (lam₁ / M) * Real.sinh (M * (t - θ₁)) :=
        mul_nonneg (div_nonneg hlam (le_of_lt hM)) hsh
      linarith
    exact mul_pos hu1_pos hsum
  have hlin : ∀ t : ℝ, HasDerivAt (fun s => M * (s - θ₁)) M t := fun t => by
    simpa using ((hasDerivAt_id' t).sub_const θ₁).const_mul M
  have hv : ∀ t ∈ Icc θ₁ θ₂, HasDerivAt v (v' t) t := by
    intro t _
    have hch := (Real.hasDerivAt_cosh (M * (t - θ₁))).comp t (hlin t)
    have hsh := (Real.hasDerivAt_sinh (M * (t - θ₁))).comp t (hlin t)
    refine ((hch.fun_add (hsh.const_mul (lam₁ / M))).const_mul (u θ₁)).congr_deriv ?_
    dsimp only [v']
    field_simp [ne_of_gt hM]
  have hv' : ∀ t ∈ Icc θ₁ θ₂, HasDerivAt v' (M ^ 2 * v t) t := by
    intro t _
    have hch := (Real.hasDerivAt_cosh (M * (t - θ₁))).comp t (hlin t)
    have hsh := (Real.hasDerivAt_sinh (M * (t - θ₁))).comp t (hlin t)
    refine (((hsh.const_mul M).fun_add (hch.const_mul lam₁)).const_mul (u θ₁)).congr_deriv ?_
    dsimp only [v]
    field_simp [ne_of_gt hM]
  have hv1 : v θ₁ = u θ₁ := by simp [v]
  have hv'1 : v' θ₁ = lam₁ * u θ₁ := by simp [v']; ring
  have hW0 : 0 ≤ wronskian u u' v v' θ₁ := by
    unfold wronskian
    rw [hv1, hv'1]
    have hmul : u' θ₁ ≤ lam₁ * u θ₁ := (div_le_iff₀ hu1_pos).mp hinit
    nlinarith
  have hcomp := sturm_wronskian_comparison_Icc hθ hu_pos hv_pos hu hu' hv hv' hP_le hW0 θ₂ ⟨hθ, le_rfl⟩
  have hratio : u θ₂ / v θ₂ ≤ 1 := by
    have h1 := hcomp.2.2
    rw [hv1, div_self (ne_of_gt hu1_pos)] at h1
    exact h1
  exact (div_le_one (hv_pos θ₂ ⟨hθ, le_rfl⟩)).mp hratio

/-! ## Part 3: Unconditional Shifted Langer–`I₀` Gamow Tunneling Bounds (Theorem 10(1)) -/

/-- **Unconditional Shifted Langer–`I₀` Lower Gamow Bound (Theorem 10(1) Lower):**
Combines `BesselI0.langerLowerFun_ode`, `GeneralHeunAndGamow.langer_lower_uncond_riccati_ineq`,
and `sturm_wronskian_comparison_Ioc` to prove `langerLowerFun Φ c₀ θ ≤ u θ` on `(0, θs]`. -/
theorem langer_gamow_lower_bound
    {u u' Φ g g' : ℝ → ℝ} {c₀ θs : ℝ}
    (hc₀ : 0 < c₀)
    (hu_pos : ∀ θ ∈ Ioc 0 θs, 0 < u θ)
    (hu : ∀ θ ∈ Ioc 0 θs, HasDerivAt u (u' θ) θ)
    (hu' : ∀ θ ∈ Ioc 0 θs, HasDerivAt u' ((g θ ^ 2 + 1 / 4 - 1 / (4 * (Real.sinh θ) ^ 2)) * u θ) θ)
    (hg_pos : ∀ θ ∈ Ioc 0 θs, 0 < g θ)
    (hg'_le : ∀ θ ∈ Ioc 0 θs, g' θ ≤ 0)
    (hΦ : ∀ θ ∈ Ioc 0 θs, HasDerivAt Φ (g θ) θ)
    (hg : ∀ θ ∈ Ioc 0 θs, HasDerivAt g (g' θ) θ)
    (hΦ_lo : ∀ θ ∈ Ioc 0 θs, θ * g θ ≤ Φ θ)
    (hΦ_hi : ∀ θ ∈ Ioc 0 θs, Φ θ ≤ θ * g θ - (1 / 2) * θ ^ 2 * g' θ)
    (hW_lim : Tendsto (wronskian (langerLowerFun Φ c₀)
        (fun s => (Real.sqrt c₀)⁻¹ * besselLiouvilleDeriv (Φ s) * g s) u u') (𝓝[>] 0) (𝓝 0))
    (hratio_lim : Tendsto (fun s => langerLowerFun Φ c₀ s / u s) (𝓝[>] 0) (𝓝 1)) :
    ∀ θ ∈ Ioc 0 θs, langerLowerFun Φ c₀ θ ≤ u θ := by
  let v := langerLowerFun Φ c₀
  let v' := fun s => (Real.sqrt c₀)⁻¹ * besselLiouvilleDeriv (Φ s) * g s
  let Pv := fun θ => g θ ^ 2 - g θ ^ 2 / (4 * Φ θ ^ 2) +
    (1 / (2 * Φ θ) + besselI1 (Φ θ) / besselI0 (Φ θ)) * g' θ
  let Pu := fun θ => g θ ^ 2 + 1 / 4 - 1 / (4 * (Real.sinh θ) ^ 2)
  have hΦ_pos : ∀ θ ∈ Ioc 0 θs, 0 < Φ θ :=
    fun θ hθ => lt_of_lt_of_le (mul_pos hθ.1 (hg_pos θ hθ)) (hΦ_lo θ hθ)
  have hcomp := sturm_wronskian_comparison_Ioc (u := v) (u' := v') (v := u) (v' := u')
    (Pu := Pv) (Pv := Pu) (a := 0) (b := θs) (w₀ := 0) (c₀ := 1)
    (fun θ hθ => langerLowerFun_pos hc₀ (hΦ_pos θ hθ))
    hu_pos
    (fun θ hθ => (langerLowerFun_ode (hΦ_pos θ hθ) (hΦ θ hθ) (hg θ hθ)).1)
    (fun θ hθ => (langerLowerFun_ode (hΦ_pos θ hθ) (hΦ θ hθ) (hg θ hθ)).2)
    hu hu'
    (fun θ hθ => by
      have hrI : 0 ≤ besselI1 (Φ θ) / besselI0 (Φ θ) :=
        div_nonneg (besselI1_nonneg (le_of_lt (hΦ_pos θ hθ))) (le_of_lt (besselI0_pos (Φ θ)))
      have hineq := langer_lower_uncond_riccati_ineq (hg_pos θ hθ) (hg'_le θ hθ) hθ.1
        (hΦ_lo θ hθ) (hΦ_hi θ hθ) hrI
      dsimp only [Pv, Pu]
      linarith)
    hW_lim le_rfl hratio_lim le_rfl
  exact fun θ hθ => (hcomp θ hθ).2.2

/-- **Unconditional Shifted Langer–`I₀` Upper Gamow Bound (Theorem 10(1) Upper):**
Combines `BesselI0.langerUpperFun_ode`, `GeneralHeunAndGamow.langer_upper_schwarzian_ineq`,
and `sturm_wronskian_comparison_Ioc` to prove `u θ ≤ langerUpperFun Θ S θ` on `(0, θs]`. -/
theorem langer_gamow_upper_bound
    {u u' Θ S S' S'' : ℝ → ℝ} {θs : ℝ}
    (hu_pos : ∀ θ ∈ Ioc 0 θs, 0 < u θ)
    (hu : ∀ θ ∈ Ioc 0 θs, HasDerivAt u (u' θ) θ)
    (hu' : ∀ θ ∈ Ioc 0 θs,
      HasDerivAt u' (((S θ - 1 / 3) + 1 / 4 - 1 / (4 * (Real.sinh θ) ^ 2)) * u θ) θ)
    (hS_pos : ∀ θ ∈ Ioc 0 θs, 0 < S θ)
    (hS''_le : ∀ θ ∈ Ioc 0 θs, S'' θ ≤ 0)
    (hS : ∀ θ ∈ Ioc 0 θs, HasDerivAt S (S' θ) θ)
    (hS' : ∀ θ ∈ Ioc 0 θs, HasDerivAt S' (S'' θ) θ)
    (hΘ : ∀ θ ∈ Ioc 0 θs, HasDerivAt Θ (Real.sqrt (S θ)) θ)
    (hΘ_ge : ∀ θ ∈ Ioc 0 θs, θ * Real.sqrt (S θ) ≤ Θ θ)
    (hW_lim : Tendsto (wronskian u u' (langerUpperFun Θ S)
        (fun t => (-(S' t / (4 * S t)) * besselLiouville (Θ t) +
          Real.sqrt (S t) * besselLiouvilleDeriv (Θ t)) * lgAmp S t)) (𝓝[>] 0) (𝓝 0))
    (hratio_lim : Tendsto (fun s => u s / langerUpperFun Θ S s) (𝓝[>] 0) (𝓝 1)) :
    ∀ θ ∈ Ioc 0 θs, u θ ≤ langerUpperFun Θ S θ := by
  let v := langerUpperFun Θ S
  let v' := fun t => (-(S' t / (4 * S t)) * besselLiouville (Θ t) +
    Real.sqrt (S t) * besselLiouvilleDeriv (Θ t)) * lgAmp S t
  let Pu := fun θ => (S θ - 1 / 3) + 1 / 4 - 1 / (4 * (Real.sinh θ) ^ 2)
  let Pv := fun θ => S θ - S θ / (4 * Θ θ ^ 2) + 5 * S' θ ^ 2 / (16 * S θ ^ 2) - S'' θ / (4 * S θ)
  have hΘ_pos : ∀ θ ∈ Ioc 0 θs, 0 < Θ θ :=
    fun θ hθ => lt_of_lt_of_le (mul_pos hθ.1 (Real.sqrt_pos.mpr (hS_pos θ hθ))) (hΘ_ge θ hθ)
  have hcomp := sturm_wronskian_comparison_Ioc (u := u) (u' := u') (v := v) (v' := v')
    (Pu := Pu) (Pv := Pv) (a := 0) (b := θs) (w₀ := 0) (c₀ := 1)
    hu_pos
    (fun θ hθ => langerUpperFun_pos (hS_pos θ hθ) (hΘ_pos θ hθ))
    hu hu'
    (fun θ hθ => (langerUpperFun_ode (hS_pos θ hθ) (hΘ_pos θ hθ) (hS θ hθ) (hS' θ hθ) (hΘ θ hθ)).1)
    (fun θ hθ => (langerUpperFun_ode (hS_pos θ hθ) (hΘ_pos θ hθ) (hS θ hθ) (hS' θ hθ) (hΘ θ hθ)).2)
    (fun θ hθ => langer_upper_schwarzian_ineq (hS_pos θ hθ) (hS''_le θ hθ) hθ.1 (hΘ_ge θ hθ))
    hW_lim le_rfl hratio_lim le_rfl
  exact fun θ hθ => (hcomp θ hθ).2.2

/-! ## Part 4: Concrete Analytic Legendre-`P₁` Gamow Theorem (`R ≡ 2`, `ψ(cosh θ) = cosh θ`) -/

private lemma sinh_pos_of_pos' {x : ℝ} (hx : 0 < x) : 0 < Real.sinh x := by
  rw [Real.sinh_eq]
  have h1 : Real.exp (-x) < Real.exp x := Real.exp_lt_exp.mpr (by linarith)
  linarith

private lemma tendsto_sinh_div_id_nhdsGT :
    Tendsto (fun θ : ℝ => Real.sinh θ / θ) (𝓝[>] 0) (𝓝 1) := by
  have hd : HasDerivAt Real.sinh 1 0 := by simpa using Real.hasDerivAt_sinh 0
  have hslope := hd.tendsto_slope_zero_right
  simpa [smul_eq_mul, div_eq_inv_mul] using hslope

/-- Exact second-order Liouville ODE for the Legendre `P₁` Gamow solution
`u(θ) = √(sinh θ) * cosh θ`: `u''(θ) = (2 + 1/4 - 1/(4 sinh² θ)) u(θ)` on `(0, ∞)`. -/
theorem legendreP1_u_ode {θ : ℝ} (hθ : 0 < θ) :
    let u : ℝ → ℝ := fun t => Real.sqrt (Real.sinh t) * Real.cosh t
    let u' : ℝ → ℝ := fun t =>
      Real.cosh t ^ 2 / (2 * Real.sqrt (Real.sinh t)) + Real.sqrt (Real.sinh t) * Real.sinh t
    HasDerivAt u (u' θ) θ ∧
      HasDerivAt u' ((2 + 1 / 4 - 1 / (4 * (Real.sinh θ) ^ 2)) * u θ) θ := by
  intro u u'
  have hsh_pos : 0 < Real.sinh θ := sinh_pos_of_pos' hθ
  have hsq_pos : 0 < Real.sqrt (Real.sinh θ) := Real.sqrt_pos.mpr hsh_pos
  have hsq_sq : (Real.sqrt (Real.sinh θ)) ^ 2 = Real.sinh θ := Real.sq_sqrt (le_of_lt hsh_pos)
  have hsq_d : HasDerivAt (fun t => Real.sqrt (Real.sinh t))
      (Real.cosh θ / (2 * Real.sqrt (Real.sinh θ))) θ :=
    (Real.hasDerivAt_sinh θ).sqrt (ne_of_gt hsh_pos)
  have hu_d : HasDerivAt u (u' θ) θ := by
    refine (hsq_d.fun_mul (Real.hasDerivAt_cosh θ)).congr_deriv ?_
    dsimp only [u']; ring
  have hch2_d : HasDerivAt (fun t => Real.cosh t ^ 2) (2 * Real.cosh θ * Real.sinh θ) θ := by
    refine ((Real.hasDerivAt_cosh θ).pow 2).congr_deriv ?_; ring
  have hden_d : HasDerivAt (fun t => 2 * Real.sqrt (Real.sinh t))
      (2 * (Real.cosh θ / (2 * Real.sqrt (Real.sinh θ)))) θ := hsq_d.const_mul 2
  have ht1 := hch2_d.fun_div hden_d (by positivity)
  have ht2 := hsq_d.fun_mul (Real.hasDerivAt_sinh θ)
  have hu'_d : HasDerivAt u' ((2 + 1 / 4 - 1 / (4 * (Real.sinh θ) ^ 2)) * u θ) θ := by
    refine (ht1.fun_add ht2).congr_deriv ?_
    dsimp only [u]
    have hch_sq : Real.cosh θ ^ 2 = 1 + Real.sinh θ ^ 2 := by
      linarith [Real.cosh_sq_sub_sinh_sq θ]
    have hsq4 : Real.sqrt (Real.sinh θ) ^ 4 = Real.sinh θ ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq_sq]
    field_simp [ne_of_gt hsh_pos, ne_of_gt hsq_pos]
    ring_nf
    rw [hsq4, hsq_sq, hch_sq]
    ring
  exact ⟨hu_d, hu'_d⟩

/-- Exact `0⁺` ratio and Wronskian limits for the Legendre `P₁` Gamow solution against
`v(θ) = √θ * I₀(c θ)` (`c > 0`). -/
theorem legendreP1_scaled_bessel_limits {c : ℝ} (hc : 0 < c) :
    let u : ℝ → ℝ := fun t => Real.sqrt (Real.sinh t) * Real.cosh t
    let u' : ℝ → ℝ := fun t =>
      Real.cosh t ^ 2 / (2 * Real.sqrt (Real.sinh t)) + Real.sqrt (Real.sinh t) * Real.sinh t
    let v : ℝ → ℝ := fun t => Real.sqrt t * besselI0 (c * t)
    let v' : ℝ → ℝ := fun t =>
      1 / (2 * Real.sqrt t) * besselI0 (c * t) + c * Real.sqrt t * besselI1 (c * t)
    Tendsto (fun t => u t / v t) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (wronskian u u' v v') (𝓝[>] 0) (𝓝 0) := by
  intro u u' v v'
  have hsh_div : Tendsto (fun t : ℝ => Real.sinh t / t) (𝓝[>] 0) (𝓝 1) :=
    tendsto_sinh_div_id_nhdsGT
  have hsq_div : Tendsto (fun t : ℝ => Real.sqrt (Real.sinh t / t)) (𝓝[>] 0) (𝓝 1) := by
    have h := (Real.continuous_sqrt.tendsto 1).comp hsh_div
    simpa [Function.comp_def] using h
  have hsq_inv : Tendsto (fun t : ℝ => Real.sqrt (t / Real.sinh t)) (𝓝[>] 0) (𝓝 1) := by
    have hinv : Tendsto (fun t : ℝ => (Real.sinh t / t)⁻¹) (𝓝[>] 0) (𝓝 1) := by
      simpa using hsh_div.inv₀ one_ne_zero
    have h := (Real.continuous_sqrt.tendsto 1).comp hinv
    refine (by simpa [Function.comp_def] using h :
      Tendsto (fun t : ℝ => Real.sqrt (Real.sinh t / t)⁻¹) (𝓝[>] 0) (𝓝 1)).congr fun t => ?_
    rw [inv_div]
  have hct : Tendsto (fun t : ℝ => c * t) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using h0.const_mul c
  have hI0_cont : Continuous besselI0 := continuous_iff_continuousAt.mpr
    fun x => (hasDerivAt_besselI0 x).continuousAt
  have hI0_lim : Tendsto (fun t : ℝ => besselI0 (c * t)) (𝓝[>] 0) (𝓝 1) := by
    have h := (hI0_cont.tendsto 0).comp hct
    simpa [Function.comp_def, besselI0_zero] using h
  have hI1_lim : Tendsto (fun t : ℝ => t * besselI1 (c * t)) (𝓝[>] 0) (𝓝 0) := by
    have hmul_cont : Continuous (fun y : ℝ => y * besselI1 y) := continuous_iff_continuousAt.mpr
      fun y => (hasDerivAt_mul_besselI1 y).continuousAt
    have h1 : Tendsto (fun t : ℝ => (c * t) * besselI1 (c * t)) (𝓝[>] 0) (𝓝 0) := by
      have h := (hmul_cont.tendsto 0).comp hct
      simpa [Function.comp_def, besselI1_zero] using h
    have h2 : Tendsto (fun t : ℝ => c⁻¹ * ((c * t) * besselI1 (c * t))) (𝓝[>] 0) (𝓝 0) := by
      simpa using h1.const_mul c⁻¹
    refine h2.congr fun t => ?_
    field_simp [ne_of_gt hc]
  have hch_lim : Tendsto Real.cosh (𝓝[>] 0) (𝓝 1) := by
    simpa [Real.cosh_zero] using tendsto_nhdsWithin_of_tendsto_nhds (Real.continuous_cosh.tendsto 0)
  have hsh_lim : Tendsto Real.sinh (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.sinh_zero] using tendsto_nhdsWithin_of_tendsto_nhds (Real.continuous_sinh.tendsto 0)
  have hid_lim : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hratio : Tendsto (fun t => u t / v t) (𝓝[>] 0) (𝓝 1) := by
    have hprod : Tendsto (fun t => Real.sqrt (Real.sinh t / t) * Real.cosh t / besselI0 (c * t))
        (𝓝[>] 0) (𝓝 1) := by
      have h := (hsq_div.mul hch_lim).div hI0_lim one_ne_zero
      simpa [Pi.div_def] using h
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hsh_pos : 0 < Real.sinh t := sinh_pos_of_pos' ht
    have hsq : Real.sqrt (Real.sinh t / t) = Real.sqrt (Real.sinh t) / Real.sqrt t :=
      Real.sqrt_div (le_of_lt hsh_pos) t
    dsimp only [u, v]
    rw [hsq]
    field_simp [ne_of_gt (Real.sqrt_pos.mpr ht), ne_of_gt (besselI0_pos (c * t))]
  have hW : Tendsto (wronskian u u' v v') (𝓝[>] 0) (𝓝 0) := by
    have hterm1 : Tendsto (fun t =>
        (Real.sqrt (Real.sinh t / t) * Real.cosh t -
          Real.sqrt (t / Real.sinh t) * Real.cosh t ^ 2) * (besselI0 (c * t) / 2))
        (𝓝[>] 0) (𝓝 0) := by
      have ha := (hsq_div.mul hch_lim).sub (hsq_inv.mul (hch_lim.pow 2))
      have hb := hI0_lim.div_const 2
      simpa using ha.mul hb
    have hterm2 : Tendsto (fun t =>
        c * Real.sqrt (Real.sinh t / t) * Real.cosh t * (t * besselI1 (c * t)))
        (𝓝[>] 0) (𝓝 0) := by
      simpa using ((hsq_div.const_mul c).mul hch_lim).mul hI1_lim
    have hterm3 : Tendsto (fun t =>
        Real.sqrt (Real.sinh t) * Real.sinh t * Real.sqrt t * besselI0 (c * t))
        (𝓝[>] 0) (𝓝 0) := by
      have hsqsh : Tendsto (fun t => Real.sqrt (Real.sinh t)) (𝓝[>] 0) (𝓝 0) := by
        have h := (Real.continuous_sqrt.tendsto 0).comp hsh_lim
        simpa [Function.comp_def] using h
      have hsqt : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
        have h := (Real.continuous_sqrt.tendsto 0).comp hid_lim
        simpa [Function.comp_def] using h
      simpa using ((hsqsh.mul hsh_lim).mul hsqt).mul hI0_lim
    have htot := (hterm1.add hterm2).sub hterm3
    rw [add_zero, sub_zero] at htot
    refine htot.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hsh_pos : 0 < Real.sinh t := sinh_pos_of_pos' ht
    have hsq1 : Real.sqrt (Real.sinh t / t) = Real.sqrt (Real.sinh t) / Real.sqrt t :=
      Real.sqrt_div (le_of_lt hsh_pos) t
    have hsq2 : Real.sqrt (t / Real.sinh t) = Real.sqrt t / Real.sqrt (Real.sinh t) :=
      Real.sqrt_div (le_of_lt ht) (Real.sinh t)
    have hsqt_sq : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt (le_of_lt ht)
    unfold wronskian
    dsimp only [u, u', v, v']
    rw [hsq1, hsq2]
    field_simp [ne_of_gt (Real.sqrt_pos.mpr ht), ne_of_gt (Real.sqrt_pos.mpr hsh_pos)]
    rw [hsqt_sq]
    ring
  exact ⟨hratio, hW⟩

/-- **Concrete Unconditional Shifted Langer–`I₀` Gamow Bracket for Legendre `P₁(cosh θ) = cosh θ`:**
For the exact Gamow tunneling solution `ψ(cosh θ) = cosh θ` (`R ≡ 2`, `S ≡ 7/3`) and ANY `θs > 0`:
`√(θs / sinh θs) * I₀(√2 * θs) ≤ cosh θs ≤ √(θs / sinh θs) * I₀(√(7/3) * θs)`. -/
theorem legendreP1_gamow_two_sided_bound {θs : ℝ} (hθs : 0 < θs) :
    Real.sqrt (θs / Real.sinh θs) * besselI0 (Real.sqrt 2 * θs) ≤ Real.cosh θs ∧
      Real.cosh θs ≤ Real.sqrt (θs / Real.sinh θs) * besselI0 (Real.sqrt (7 / 3) * θs) := by
  let u : ℝ → ℝ := fun t => Real.sqrt (Real.sinh t) * Real.cosh t
  let u' : ℝ → ℝ := fun t =>
    Real.cosh t ^ 2 / (2 * Real.sqrt (Real.sinh t)) + Real.sqrt (Real.sinh t) * Real.sinh t
  have hu_pos : ∀ θ ∈ Ioc 0 θs, 0 < u θ := fun θ hθ =>
    mul_pos (Real.sqrt_pos.mpr (sinh_pos_of_pos' hθ.1)) (Real.cosh_pos θ)
  have hsh_pos : 0 < Real.sinh θs := sinh_pos_of_pos' hθs
  have hsqsh_pos : 0 < Real.sqrt (Real.sinh θs) := Real.sqrt_pos.mpr hsh_pos
  have hc_lo_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hc_up_pos : 0 < Real.sqrt (7 / 3) := Real.sqrt_pos.mpr (by norm_num)
  -- Lower bound via `langer_gamow_lower_bound` with `g ≡ √2`, `Φ(θ) = √2 * θ`
  have hlo : langerLowerFun (fun t => Real.sqrt 2 * t) (Real.sqrt 2) θs ≤ u θs := by
    have hlim := legendreP1_scaled_bessel_limits hc_lo_pos
    have hveq : ∀ t > 0, langerLowerFun (fun s => Real.sqrt 2 * s) (Real.sqrt 2) t =
        Real.sqrt t * besselI0 (Real.sqrt 2 * t) := by
      intro t ht
      unfold langerLowerFun besselLiouville
      rw [Real.sqrt_mul (le_of_lt hc_lo_pos)]
      field_simp [ne_of_gt (Real.sqrt_pos.mpr hc_lo_pos)]
    have hv'eq : ∀ t > 0,
        (Real.sqrt (Real.sqrt 2))⁻¹ * besselLiouvilleDeriv (Real.sqrt 2 * t) * Real.sqrt 2 =
        1 / (2 * Real.sqrt t) * besselI0 (Real.sqrt 2 * t) +
          Real.sqrt 2 * Real.sqrt t * besselI1 (Real.sqrt 2 * t) := by
      intro t ht
      unfold besselLiouvilleDeriv
      rw [Real.sqrt_mul (le_of_lt hc_lo_pos)]
      have hsq2 : (Real.sqrt (Real.sqrt 2)) ^ 2 = Real.sqrt 2 := Real.sq_sqrt (le_of_lt hc_lo_pos)
      field_simp [ne_of_gt (Real.sqrt_pos.mpr hc_lo_pos), ne_of_gt (Real.sqrt_pos.mpr ht)]
      rw [hsq2]
      ring
    have hW_lo : Tendsto (wronskian (langerLowerFun (fun s => Real.sqrt 2 * s) (Real.sqrt 2))
        (fun t => (Real.sqrt (Real.sqrt 2))⁻¹ * besselLiouvilleDeriv (Real.sqrt 2 * t) * Real.sqrt 2)
        u u') (𝓝[>] 0) (𝓝 0) := by
      have hneg : Tendsto (fun t => -(wronskian u u' (fun s => Real.sqrt s * besselI0 (Real.sqrt 2 * s))
          (fun s => 1 / (2 * Real.sqrt s) * besselI0 (Real.sqrt 2 * s) +
            Real.sqrt 2 * Real.sqrt s * besselI1 (Real.sqrt 2 * s)) t)) (𝓝[>] 0) (𝓝 0) := by
        simpa using hlim.2.neg
      refine hneg.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      unfold wronskian
      dsimp only
      rw [hveq t ht, hv'eq t ht]
      ring
    have hrat_lo : Tendsto (fun t => langerLowerFun (fun s => Real.sqrt 2 * s) (Real.sqrt 2) t / u t)
        (𝓝[>] 0) (𝓝 1) := by
      have hinv : Tendsto (fun t => (u t / (Real.sqrt t * besselI0 (Real.sqrt 2 * t)))⁻¹)
          (𝓝[>] 0) (𝓝 1) := by simpa using hlim.1.inv₀ one_ne_zero
      refine hinv.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [hveq t ht, inv_div]
    refine langer_gamow_lower_bound (u := u) (u' := u') (Φ := fun t => Real.sqrt 2 * t)
      (g := fun _ => Real.sqrt 2) (g' := fun _ => 0) (c₀ := Real.sqrt 2) hc_lo_pos
      hu_pos (fun θ hθ => (legendreP1_u_ode hθ.1).1)
      (fun θ hθ => by
        simpa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] using (legendreP1_u_ode hθ.1).2)
      (fun _ _ => hc_lo_pos) (fun _ _ => le_rfl)
      (fun θ _ => by simpa using (hasDerivAt_id' θ).const_mul (Real.sqrt 2))
      (fun θ _ => hasDerivAt_const θ (Real.sqrt 2))
      (fun θ _ => by linarith) (fun θ _ => by linarith) hW_lo hrat_lo θs ⟨hθs, le_rfl⟩
  -- Upper bound via `langer_gamow_upper_bound` with `S ≡ 7/3`, `Θ(θ) = √(7/3) * θ`
  have hup : u θs ≤ langerUpperFun (fun t => Real.sqrt (7 / 3) * t) (fun _ => 7 / 3) θs := by
    have hlim := legendreP1_scaled_bessel_limits hc_up_pos
    have hveq : ∀ t > 0, langerUpperFun (fun s => Real.sqrt (7 / 3) * s) (fun _ => 7 / 3) t =
        Real.sqrt t * besselI0 (Real.sqrt (7 / 3) * t) := by
      intro t ht
      unfold langerUpperFun lgAmp besselLiouville
      rw [Real.sqrt_mul (le_of_lt hc_up_pos)]
      field_simp [ne_of_gt (Real.sqrt_pos.mpr hc_up_pos)]
    have hv'eq : ∀ t > 0,
        (-((0 : ℝ) / (4 * (7 / 3))) * besselLiouville (Real.sqrt (7 / 3) * t) +
          Real.sqrt (7 / 3) * besselLiouvilleDeriv (Real.sqrt (7 / 3) * t)) *
          lgAmp (fun _ => 7 / 3) t =
        1 / (2 * Real.sqrt t) * besselI0 (Real.sqrt (7 / 3) * t) +
          Real.sqrt (7 / 3) * Real.sqrt t * besselI1 (Real.sqrt (7 / 3) * t) := by
      intro t ht
      unfold lgAmp besselLiouvilleDeriv
      rw [Real.sqrt_mul (le_of_lt hc_up_pos)]
      have hsq2 : (Real.sqrt (Real.sqrt (7 / 3))) ^ 2 = Real.sqrt (7 / 3) :=
        Real.sq_sqrt (le_of_lt hc_up_pos)
      field_simp [ne_of_gt (Real.sqrt_pos.mpr hc_up_pos), ne_of_gt (Real.sqrt_pos.mpr ht)]
      rw [hsq2]
      ring
    have hW_up : Tendsto (wronskian u u'
        (langerUpperFun (fun s => Real.sqrt (7 / 3) * s) (fun _ => 7 / 3))
        (fun t => (-((0 : ℝ) / (4 * (7 / 3))) * besselLiouville (Real.sqrt (7 / 3) * t) +
          Real.sqrt (7 / 3) * besselLiouvilleDeriv (Real.sqrt (7 / 3) * t)) *
          lgAmp (fun _ => 7 / 3) t)) (𝓝[>] 0) (𝓝 0) := by
      refine hlim.2.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      unfold wronskian
      dsimp only
      rw [hveq t ht, hv'eq t ht]
    have hrat_up : Tendsto (fun t =>
        u t / langerUpperFun (fun s => Real.sqrt (7 / 3) * s) (fun _ => 7 / 3) t)
        (𝓝[>] 0) (𝓝 1) := by
      refine hlim.1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [hveq t ht]
    refine langer_gamow_upper_bound (u := u) (u' := u')
      (Θ := fun t => Real.sqrt (7 / 3) * t) (S := fun _ => 7 / 3)
      (S' := fun _ => 0) (S'' := fun _ => 0) hu_pos
      (fun θ hθ => (legendreP1_u_ode hθ.1).1)
      (fun θ hθ => (legendreP1_u_ode hθ.1).2.congr_deriv (by ring))
      (fun _ _ => by norm_num) (fun _ _ => le_rfl)
      (fun θ _ => hasDerivAt_const θ (7 / 3 : ℝ)) (fun θ _ => hasDerivAt_const θ (0 : ℝ))
      (fun θ _ => by simpa using (hasDerivAt_id' θ).const_mul (Real.sqrt (7 / 3)))
      (fun θ _ => by linarith) hW_up hrat_up θs ⟨hθs, le_rfl⟩
  have hlo_val : langerLowerFun (fun t => Real.sqrt 2 * t) (Real.sqrt 2) θs =
      Real.sqrt θs * besselI0 (Real.sqrt 2 * θs) := by
    unfold langerLowerFun besselLiouville
    rw [Real.sqrt_mul (le_of_lt hc_lo_pos)]
    field_simp [ne_of_gt (Real.sqrt_pos.mpr hc_lo_pos)]
  have hup_val : langerUpperFun (fun t => Real.sqrt (7 / 3) * t) (fun _ => 7 / 3) θs =
      Real.sqrt θs * besselI0 (Real.sqrt (7 / 3) * θs) := by
    unfold langerUpperFun lgAmp besselLiouville
    rw [Real.sqrt_mul (le_of_lt hc_up_pos)]
    field_simp [ne_of_gt (Real.sqrt_pos.mpr hc_up_pos)]
  rw [hlo_val] at hlo
  rw [hup_val] at hup
  have hsq_div : Real.sqrt (θs / Real.sinh θs) = Real.sqrt θs / Real.sqrt (Real.sinh θs) :=
    Real.sqrt_div (le_of_lt hθs) (Real.sinh θs)
  rw [hsq_div]
  constructor
  · rw [div_mul_eq_mul_div, div_le_iff₀ hsqsh_pos]
    simpa [u, mul_comm] using hlo
  · rw [div_mul_eq_mul_div, le_div_iff₀ hsqsh_pos]
    simpa [u, mul_comm] using hup

/-! ## Concrete Non-Vacuity Witness -/

/-- **Concrete Non-Vacuity Witness (`SturmWronskian`):**
Certifies the razor-sharp unconditional two-sided Shifted Langer–`I₀` Gamow bracket for
Legendre `P₁(cosh 1) = cosh 1` at `θ_* = 1`:
`√(1 / sinh 1) * I₀(√2) ≤ cosh 1 ≤ √(1 / sinh 1) * I₀(√(7/3))`. -/
example :
    Real.sqrt (1 / Real.sinh 1) * besselI0 (Real.sqrt 2) ≤ Real.cosh 1 ∧
      Real.cosh 1 ≤ Real.sqrt (1 / Real.sinh 1) * besselI0 (Real.sqrt (7 / 3)) := by
  simpa using legendreP1_gamow_two_sided_bound (θs := 1) zero_lt_one

end SplitDualSoninPolya
