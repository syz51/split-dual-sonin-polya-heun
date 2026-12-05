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
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic
import SplitDualSoninPolya.Core.GeneralHeunAndGamow
import SplitDualSoninPolya.Foundations.BesselI0
import SplitDualSoninPolya.Foundations.SturmWronskian
import SplitDualSoninPolya.Closure.HyperbolicAndGamowClosure

import SplitDualSoninPolya.Defs
/-!
# End-to-End C² Closure for Sharp `I₀(Φ)` Gamow & Slepian Phase Bounds (Theorems 10(2)–11)

Closes the sharp Gamow lower bound `besselI0 (Φ θ) ≤ ψ (cosh θ)` under `|Δ| ≤ Q'(1)` via direct
Sturm–Wronskian comparison, and proves the closed-form FTC Slepian phase bounds
`(π/4) c √(t_*^2 - 1) θ_* ≤ Φ(θ_*) ≤ (π/2) c (t_*^2 - 1) / (√t_* + 1)`.
-/

set_option autoImplicit false

open Set Filter Topology

namespace SplitDualSoninPolya


/-- **Theorem 3.3 (Sharp `I₀(Φ)` Gamow Lower Bound under `|Δ| ≤ Q'(1)`):**
Under the sharp phase condition `Φ θ ≤ θ g θ - (1/3) θ^2 g' θ` and `θ g^2 + 2 g g' ≤ 0`,
direct Sturm–Wronskian comparison of `w_sharp(θ) = √(sinh θ) I₀(Φ θ)` against
`u(θ) = √(sinh θ) ψ(cosh θ)` proves `besselI0 (Φ θ) ≤ ψ (Real.cosh θ)` for all `θ ∈ (0, θs]`. -/
private theorem gamow_langer_sharp_I0_of_antideriv
    {R Φ g g' ψ ψ' ψ'' : ℝ → ℝ} {θs : ℝ}
    (hθs : 0 < θs)
    (hg_pos : ∀ θ ∈ Ioc 0 θs, 0 < g θ)
    (hg'_le : ∀ θ ∈ Ioc 0 θs, g' θ ≤ 0)
    (hR_eq : ∀ θ ∈ Ioc 0 θs, R (Real.cosh θ) = g θ ^ 2)
    (hΦ0 : Tendsto Φ (𝓝[>] 0) (𝓝 0))
    (hΦ_pos : ∀ θ ∈ Ioc 0 θs, 0 < Φ θ)
    (hΦ_d : ∀ θ ∈ Ioc 0 θs, HasDerivAt Φ (g θ) θ)
    (hg_d : ∀ θ ∈ Ioc 0 θs, HasDerivAt g (g' θ) θ)
    (hΦ_sharp : ∀ θ ∈ Ioc 0 θs, Φ θ ≤ θ * g θ - (1 / 3) * θ ^ 2 * g' θ)
    (hK : ∀ θ ∈ Ioc 0 θs, θ * g θ ^ 2 + 2 * g θ * g' θ ≤ 0)
    (hg_lim0 : ∃ g0 : ℝ, Tendsto g (𝓝[>] 0) (𝓝 g0))
    (hψ1 : ψ 1 = 1)
    (hψ_cont0 : Tendsto (fun θ => ψ (Real.cosh θ)) (𝓝[>] 0) (𝓝 (ψ 1)))
    (hψ'_cont0 : Tendsto (fun θ => ψ' (Real.cosh θ)) (𝓝[>] 0) (𝓝 (ψ' 1)))
    (hψ_pos : ∀ θ ∈ Ioc 0 θs, 0 < ψ (Real.cosh θ))
    (hψ_d : ∀ θ ∈ Ioc 0 θs, HasDerivAt ψ (ψ' (Real.cosh θ)) (Real.cosh θ))
    (hψ'_d : ∀ θ ∈ Ioc 0 θs, HasDerivAt ψ' (ψ'' (Real.cosh θ)) (Real.cosh θ))
    (hode : ∀ θ ∈ Ioc 0 θs,
      ((Real.cosh θ) ^ 2 - 1) * ψ'' (Real.cosh θ) + 2 * Real.cosh θ * ψ' (Real.cosh θ) -
        R (Real.cosh θ) * ψ (Real.cosh θ) = 0) :
    ∀ θ ∈ Ioc 0 θs, besselI0 (Φ θ) ≤ ψ (Real.cosh θ) := by
  let u : ℝ → ℝ := fun θ => Real.sqrt (Real.sinh θ) * ψ (Real.cosh θ)
  let u' : ℝ → ℝ := fun θ =>
    Real.cosh θ / (2 * Real.sqrt (Real.sinh θ)) * ψ (Real.cosh θ) +
      Real.sqrt (Real.sinh θ) * Real.sinh θ * ψ' (Real.cosh θ)
  let w : ℝ → ℝ := fun θ => Real.sqrt (Real.sinh θ) * besselI0 (Φ θ)
  let w' : ℝ → ℝ := fun θ =>
    Real.cosh θ / (2 * Real.sqrt (Real.sinh θ)) * besselI0 (Φ θ) +
      Real.sqrt (Real.sinh θ) * besselI1 (Φ θ) * g θ
  let Pw : ℝ → ℝ := fun θ =>
    g θ ^ 2 + 1 / 4 - 1 / (4 * (Real.sinh θ) ^ 2) +
      (Real.cosh θ / Real.sinh θ + g' θ / g θ - g θ / Φ θ) * g θ * (besselI1 (Φ θ) / besselI0 (Φ θ))
  let Pu : ℝ → ℝ := fun θ => g θ ^ 2 + 1 / 4 - 1 / (4 * (Real.sinh θ) ^ 2)
  have hw_ode : ∀ θ ∈ Ioc 0 θs, HasDerivAt w (w' θ) θ ∧ HasDerivAt w' (Pw θ * w θ) θ := by
    intro θ hθ
    have hsh_pos : 0 < Real.sinh θ := sinh_pos_of_pos_p1 hθ.1
    have hsq_pos : 0 < Real.sqrt (Real.sinh θ) := Real.sqrt_pos.mpr hsh_pos
    have hsq_sq : Real.sqrt (Real.sinh θ) ^ 2 = Real.sinh θ := Real.sq_sqrt (le_of_lt hsh_pos)
    have hΦp : 0 < Φ θ := hΦ_pos θ hθ
    have hgp : 0 < g θ := hg_pos θ hθ
    have hI0p : 0 < besselI0 (Φ θ) := besselI0_pos (Φ θ)
    have hsq_d := (Real.hasDerivAt_sinh θ).sqrt (ne_of_gt hsh_pos)
    have hI0_d : HasDerivAt (fun x => besselI0 (Φ x)) (besselI1 (Φ θ) * g θ) θ :=
      (hasDerivAt_besselI0 (Φ θ)).comp θ (hΦ_d θ hθ)
    have hI1_d : HasDerivAt (fun x => besselI1 (Φ x))
        ((besselI0 (Φ θ) - besselI1 (Φ θ) / Φ θ) * g θ) θ :=
      (hasDerivAt_besselI1 (ne_of_gt hΦp)).comp θ (hΦ_d θ hθ)
    have hw_d : HasDerivAt w (w' θ) θ := by
      refine (hsq_d.fun_mul hI0_d).congr_deriv ?_
      dsimp only [w']; ring
    have hq_d : HasDerivAt (fun x => Real.cosh x / (2 * Real.sqrt (Real.sinh x)))
        ((Real.sinh θ * (2 * Real.sqrt (Real.sinh θ)) -
            Real.cosh θ * (2 * (Real.cosh θ / (2 * Real.sqrt (Real.sinh θ))))) /
          (2 * Real.sqrt (Real.sinh θ)) ^ 2) θ :=
      (Real.hasDerivAt_cosh θ).fun_div (hsq_d.const_mul 2) (by positivity)
    have ht1 := hq_d.fun_mul hI0_d
    have ht2 := (hsq_d.fun_mul hI1_d).fun_mul (hg_d θ hθ)
    have hw'_d : HasDerivAt w' (Pw θ * w θ) θ := by
      refine (ht1.fun_add ht2).congr_deriv ?_
      dsimp only [Pw, w]
      have hch2 : Real.cosh θ ^ 2 = 1 + Real.sinh θ ^ 2 := by linarith [Real.cosh_sq_sub_sinh_sq θ]
      have hsq4 : Real.sqrt (Real.sinh θ) ^ 4 = Real.sinh θ ^ 2 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq_sq]
      field_simp [ne_of_gt hsh_pos, ne_of_gt hsq_pos, ne_of_gt hΦp, ne_of_gt hgp, ne_of_gt hI0p]
      ring_nf
      rw [hsq4, hsq_sq, hch2]
      ring
    exact ⟨hw_d, hw'_d⟩
  have hP_le : ∀ θ ∈ Ioc 0 θs, Pw θ ≤ Pu θ := by
    intro θ hθ
    have hric := langer_lower_sharp_I0_ineq (hg_pos θ hθ) (hg'_le θ hθ) hθ.1
      (hΦ_pos θ hθ) (hΦ_sharp θ hθ) (hK θ hθ)
    have hrI : 0 ≤ g θ * (besselI1 (Φ θ) / besselI0 (Φ θ)) :=
      mul_nonneg (le_of_lt (hg_pos θ hθ))
        (div_nonneg (besselI1_nonneg (le_of_lt (hΦ_pos θ hθ))) (le_of_lt (besselI0_pos (Φ θ))))
    dsimp only [Pw, Pu]
    nlinarith
  have hI0_lim : Tendsto (fun θ => besselI0 (Φ θ)) (𝓝[>] 0) (𝓝 1) := by
    simpa [Function.comp_def, besselI0_zero] using (continuous_besselI0.tendsto 0).comp hΦ0
  have hΦ_limGT : Tendsto Φ (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨hΦ0, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hθs] with θ hθ
    exact hΦ_pos θ ⟨hθ.1, le_of_lt hθ.2⟩
  have hI1_lim : Tendsto (fun θ => besselI1 (Φ θ)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Function.comp_def] using tendsto_besselI1_nhdsGT_zero.comp hΦ_limGT
  have hψ_lim1 : Tendsto (fun θ => ψ (Real.cosh θ)) (𝓝[>] 0) (𝓝 1) := by rwa [hψ1] at hψ_cont0
  have hsh_lim : Tendsto Real.sinh (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.sinh_zero] using (Real.continuous_sinh.tendsto 0).mono_left nhdsWithin_le_nhds
  have hratio : Tendsto (fun θ => w θ / u θ) (𝓝[>] 0) (𝓝 1) := by
    have hbase : Tendsto (fun θ => besselI0 (Φ θ) / ψ (Real.cosh θ)) (𝓝[>] 0) (𝓝 1) := by
      simpa [Pi.div_def] using hI0_lim.div hψ_lim1 one_ne_zero
    refine hbase.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hθs] with θ hθ
    dsimp only [w, u]
    exact (mul_div_mul_left _ _ (ne_of_gt (Real.sqrt_pos.mpr (sinh_pos_of_pos_p1 hθ.1)))).symm
  have hW_lim : Tendsto (wronskian w w' u u') (𝓝[>] 0) (𝓝 0) := by
    obtain ⟨g0, hg0⟩ := hg_lim0
    have hbase : Tendsto (fun θ =>
        Real.sinh θ * (besselI0 (Φ θ) * Real.sinh θ * ψ' (Real.cosh θ) -
          besselI1 (Φ θ) * g θ * ψ (Real.cosh θ))) (𝓝[>] 0) (𝓝 0) := by
      have h := hsh_lim.mul (((hI0_lim.mul hsh_lim).mul hψ'_cont0).sub ((hI1_lim.mul hg0).mul hψ_lim1))
      simpa using h
    refine hbase.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hθs] with θ hθ
    have hsh_pos : 0 < Real.sinh θ := sinh_pos_of_pos_p1 hθ.1
    have hsq_pos : 0 < Real.sqrt (Real.sinh θ) := Real.sqrt_pos.mpr hsh_pos
    have hsq_sq : Real.sqrt (Real.sinh θ) ^ 2 = Real.sinh θ := Real.sq_sqrt (le_of_lt hsh_pos)
    unfold wronskian
    dsimp only [w, w', u, u']
    field_simp [ne_of_gt hsq_pos]
    ring_nf
    rw [hsq_sq]
    ring
  have hcomp := sturm_wronskian_comparison_Ioc (u := w) (u' := w') (v := u) (v' := u')
    (Pu := Pw) (Pv := Pu) (a := 0) (b := θs) (w₀ := 0) (c₀ := 1)
    (fun θ hθ => mul_pos (Real.sqrt_pos.mpr (sinh_pos_of_pos_p1 hθ.1)) (besselI0_pos (Φ θ)))
    (fun θ hθ => mul_pos (Real.sqrt_pos.mpr (sinh_pos_of_pos_p1 hθ.1)) (hψ_pos θ hθ))
    (fun θ hθ => (hw_ode θ hθ).1) (fun θ hθ => (hw_ode θ hθ).2)
    (fun θ hθ => (gamow_liouville_ode hθ.1 (hψ_d θ hθ) (hψ'_d θ hθ) (hode θ hθ)).1)
    (fun θ hθ => by
      have h1 := (gamow_liouville_ode hθ.1 (hψ_d θ hθ) (hψ'_d θ hθ) (hode θ hθ)).2
      rwa [hR_eq θ hθ] at h1)
    hP_le hW_lim le_rfl hratio le_rfl
  intro θ hθ
  have hle := (hcomp θ hθ).2.2
  dsimp only [w, u] at hle
  exact le_of_mul_le_mul_left hle (Real.sqrt_pos.mpr (sinh_pos_of_pos_p1 hθ.1))

/-- **Theorem 10(2) (Sharp Unweighted `I₀(Φ)` Gamow Lower Bound with Literal `intervalIntegral`):**
Directly on the genuine Lebesgue interval integral `Φ(θ) = ∫ s in 0..θ, g s`, proves
`besselI0 (∫ s in 0..θ, g s) ≤ ψ (Real.cosh θ)` for all `θ ∈ (0, θs]`. -/
theorem gamow_langer_sharp_I0_c2
    {R g g' ψ ψ' ψ'' : ℝ → ℝ} {θs : ℝ}
    (hθs : 0 < θs)
    (hg_pos : ∀ θ ∈ Ioc 0 θs, 0 < g θ)
    (hg'_le : ∀ θ ∈ Ioc 0 θs, g' θ ≤ 0)
    (hR_eq : ∀ θ ∈ Ioc 0 θs, R (Real.cosh θ) = g θ ^ 2)
    (hg_d : ∀ θ ∈ Ioc 0 θs, HasDerivAt g (g' θ) θ)
    (hΦ_sharp : ∀ θ ∈ Ioc 0 θs,
      (∫ s in (0 : ℝ)..θ, g s) ≤ θ * g θ - (1 / 3) * θ ^ 2 * g' θ)
    (hK : ∀ θ ∈ Ioc 0 θs, θ * g θ ^ 2 + 2 * g θ * g' θ ≤ 0)
    (hg_lim0 : ∃ g0 : ℝ, Tendsto g (𝓝[>] 0) (𝓝 g0))
    (hψ1 : ψ 1 = 1)
    (hψ_cont0 : Tendsto (fun θ => ψ (Real.cosh θ)) (𝓝[>] 0) (𝓝 (ψ 1)))
    (hψ'_cont0 : Tendsto (fun θ => ψ' (Real.cosh θ)) (𝓝[>] 0) (𝓝 (ψ' 1)))
    (hψ_pos : ∀ θ ∈ Ioc 0 θs, 0 < ψ (Real.cosh θ))
    (hψ_d : ∀ θ ∈ Ioc 0 θs, HasDerivAt ψ (ψ' (Real.cosh θ)) (Real.cosh θ))
    (hψ'_d : ∀ θ ∈ Ioc 0 θs, HasDerivAt ψ' (ψ'' (Real.cosh θ)) (Real.cosh θ))
    (hode : ∀ θ ∈ Ioc 0 θs,
      ((Real.cosh θ) ^ 2 - 1) * ψ'' (Real.cosh θ) + 2 * Real.cosh θ * ψ' (Real.cosh θ) -
        R (Real.cosh θ) * ψ (Real.cosh θ) = 0) :
    ∀ θ ∈ Ioc 0 θs, besselI0 (∫ s in (0 : ℝ)..θ, g s) ≤ ψ (Real.cosh θ) := by
  obtain ⟨g0, hg0⟩ := hg_lim0
  let gext : ℝ → ℝ := fun s => if s ≤ 0 then g0 else g (min s θs)
  have hgext_eq_Ioc : ∀ s ∈ Ioc 0 θs, gext s = g s := fun s hs => by
    simp [gext, not_le.mpr hs.1, min_eq_left hs.2]
  have hgext_cont : Continuous gext := by
    rw [continuous_iff_continuousAt]
    intro s
    rcases lt_trichotomy s 0 with hs_neg | rfl | hs_pos
    · have hev : gext =ᶠ[𝓝 s] fun _ => g0 := by
        filter_upwards [Iio_mem_nhds hs_neg] with u (hu : u < 0)
        simp [gext, le_of_lt hu]
      exact continuousAt_const.congr hev.symm
    · rw [Metric.continuousAt_iff]
      intro ε hε
      have hmem : {u : ℝ | dist (g u) g0 < ε} ∈ 𝓝[>] (0 : ℝ) :=
        hg0 (Metric.ball_mem_nhds g0 hε)
      rw [Metric.mem_nhdsWithin_iff] at hmem
      obtain ⟨δ, hδ, hsub⟩ := hmem
      refine ⟨min δ θs, lt_min hδ hθs, fun u hu => ?_⟩
      rw [show gext 0 = g0 by simp [gext]]
      by_cases hu0 : u ≤ 0
      · simp [gext, hu0, hε]
      · have hu0' : 0 < u := lt_of_not_ge hu0
        have hu_lt_δ : u < δ := by
          have := lt_of_lt_of_le hu (min_le_left _ _)
          rw [Real.dist_eq, sub_zero, abs_of_pos hu0'] at this; exact this
        have hu_lt_θs : u < θs := by
          have := lt_of_lt_of_le hu (min_le_right _ _)
          rw [Real.dist_eq, sub_zero, abs_of_pos hu0'] at this; exact this
        rw [hgext_eq_Ioc u ⟨hu0', le_of_lt hu_lt_θs⟩]
        exact hsub ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hu0']; exact hu_lt_δ, hu0'⟩
    · rcases lt_trichotomy s θs with hs_lt | hs_eq | hs_gt
      · have hev : gext =ᶠ[𝓝 s] g := by
          filter_upwards [Ioo_mem_nhds hs_pos hs_lt] with u hu
          exact hgext_eq_Ioc u ⟨hu.1, le_of_lt hu.2⟩
        exact (hg_d s ⟨hs_pos, le_of_lt hs_lt⟩).continuousAt.congr hev.symm
      · subst hs_eq
        rw [Metric.continuousAt_iff]
        intro ε hε
        have hc := Metric.continuousAt_iff.mp (hg_d s ⟨hθs, le_rfl⟩).continuousAt ε hε
        obtain ⟨δ, hδ, hsub⟩ := hc
        refine ⟨min δ s, lt_min hδ hθs, fun u hu => ?_⟩
        rw [hgext_eq_Ioc s ⟨hθs, le_rfl⟩]
        have hu_pos : 0 < u := by
          have := lt_of_lt_of_le hu (min_le_right _ _)
          rw [Real.dist_eq] at this
          linarith [(abs_lt.mp this).1]
        by_cases hu_le : u ≤ s
        · rw [hgext_eq_Ioc u ⟨hu_pos, hu_le⟩]
          exact hsub (lt_of_lt_of_le hu (min_le_left _ _))
        · have hu_gt : s < u := lt_of_not_ge hu_le
          have hge : gext u = g s := by
            simp [gext, not_le.mpr hu_pos, min_eq_right (le_of_lt hu_gt)]
          rw [hge, dist_self]
          exact hε
      · have hev : gext =ᶠ[𝓝 s] fun _ => g θs := by
          filter_upwards [Ioi_mem_nhds hs_gt] with u (hu : θs < u)
          simp [gext, not_le.mpr (lt_trans hθs hu), min_eq_right (le_of_lt hu)]
        exact continuousAt_const.congr hev.symm
  let Φ : ℝ → ℝ := fun θ => ∫ s in (0 : ℝ)..θ, gext s
  have hΦ_eq : ∀ θ ∈ Ioc 0 θs, Φ θ = ∫ s in (0 : ℝ)..θ, g s := by
    intro θ hθ
    dsimp only [Φ]
    rw [intervalIntegral.integral_of_le (le_of_lt hθ.1), intervalIntegral.integral_of_le (le_of_lt hθ.1)]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun s hs =>
      hgext_eq_Ioc s ⟨hs.1, le_trans hs.2 hθ.2⟩
  have hΦ_d : ∀ θ ∈ Ioc 0 θs, HasDerivAt Φ (g θ) θ := by
    intro θ hθ
    have hd := intervalIntegral.integral_hasDerivAt_right
      (hgext_cont.intervalIntegrable 0 θ)
      (hgext_cont.stronglyMeasurableAtFilter _ _)
      hgext_cont.continuousAt
    rwa [hgext_eq_Ioc θ hθ] at hd
  have hΦ0 : Tendsto Φ (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous Φ :=
      intervalIntegral.continuous_primitive (fun a b => hgext_cont.intervalIntegrable a b) 0
    have h0 : Φ 0 = 0 := intervalIntegral.integral_same
    simpa [h0] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hΦ_pos : ∀ θ ∈ Ioc 0 θs, 0 < Φ θ := by
    intro θ hθ
    have hle : θ * g θ ≤ Φ θ := by
      have hmono : MonotoneOn (fun x => Φ x - x * g θ) (Icc 0 θ) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 θ)
          (((intervalIntegral.continuous_primitive (fun a b => hgext_cont.intervalIntegrable a b) 0).continuousOn).sub
            (continuous_id.mul continuous_const).continuousOn)
          (fun x hx => by
            rw [interior_Icc] at hx
            exact ((hΦ_d x ⟨hx.1, le_trans (le_of_lt hx.2) hθ.2⟩).fun_sub
              ((hasDerivAt_id' x).mul_const (g θ))).differentiableAt.differentiableWithinAt)
          (fun x hx => by
            rw [interior_Icc] at hx
            rw [((hΦ_d x ⟨hx.1, le_trans (le_of_lt hx.2) hθ.2⟩).fun_sub
              ((hasDerivAt_id' x).mul_const (g θ))).deriv]
            have hg_anti : AntitoneOn g (Icc x θ) :=
              antitoneOn_of_deriv_nonpos (convex_Icc x θ)
                (fun u hu => (hg_d u ⟨lt_of_lt_of_le hx.1 hu.1, le_trans hu.2 hθ.2⟩).continuousAt.continuousWithinAt)
                (fun u hu => (hg_d u ⟨lt_of_lt_of_le hx.1 (interior_subset hu).1,
                  le_trans (interior_subset hu).2 hθ.2⟩).differentiableAt.differentiableWithinAt)
                (fun u hu => by
                  rw [(hg_d u ⟨lt_of_lt_of_le hx.1 (interior_subset hu).1,
                    le_trans (interior_subset hu).2 hθ.2⟩).deriv]
                  exact hg'_le u ⟨lt_of_lt_of_le hx.1 (interior_subset hu).1,
                    le_trans (interior_subset hu).2 hθ.2⟩)
            have hge := hg_anti ⟨le_rfl, le_of_lt hx.2⟩ ⟨le_of_lt hx.2, le_rfl⟩ (le_of_lt hx.2)
            linarith)
      have h0 := hmono ⟨le_rfl, le_of_lt hθ.1⟩ ⟨le_of_lt hθ.1, le_rfl⟩ (le_of_lt hθ.1)
      have hΦz : Φ 0 = 0 := intervalIntegral.integral_same
      linarith
    exact lt_of_lt_of_le (mul_pos hθ.1 (hg_pos θ hθ)) hle
  have hres := gamow_langer_sharp_I0_of_antideriv hθs hg_pos hg'_le hR_eq hΦ0 hΦ_pos hΦ_d hg_d
    (fun θ hθ => by rw [hΦ_eq θ hθ]; exact hΦ_sharp θ hθ) hK ⟨g0, hg0⟩
    hψ1 hψ_cont0 hψ'_cont0 hψ_pos hψ_d hψ'_d hode
  intro θ hθ
  have h := hres θ hθ
  rwa [hΦ_eq θ hθ] at h

/-- Pure algebraic identity for `u'(θ)` in `slepian_phase_closed_form_bounds`. -/
private lemma slepian_u_deriv_alg {ts ch sh sr : ℝ}
    (hsr : sr ≠ 0) (hsr2 : sr ^ 2 = ts ^ 2 - ch ^ 2) (hch2 : ch ^ 2 - sh ^ 2 = 1) :
    (ch * sr - sh * (-(2 * ch * sh) / (2 * sr))) / sr ^ 2 =
      (ts ^ 2 - 1) * ch / ((ts ^ 2 - ch ^ 2) * sr) := by
  have hrad : ts ^ 2 - ch ^ 2 ≠ 0 := by rw [← hsr2]; exact pow_ne_zero 2 hsr
  rw [← hsr2]
  field_simp [hsr]
  have hsh2 : sh ^ 2 = ch ^ 2 - 1 := by linarith
  rw [hsr2, hsh2]
  ring

/-- Pure algebraic identity for `Fup'(θ)` in `slepian_phase_closed_form_bounds`. -/
private lemma slepian_Fup_deriv_alg {c ts ch sh sqts sr : ℝ}
    (hts1 : ts - 1 ≠ 0) (hts2 : ts ^ 2 - 1 ≠ 0) (hsum : ch ^ 2 + ts ≠ 0)
    (hsr : sr ≠ 0) (hsqts2 : sqts ^ 2 = ts) (hsr2 : sr ^ 2 = ts ^ 2 - ch ^ 2) (hch2 : ch ^ 2 - sh ^ 2 = 1) :
    c * (ts + 1) *
      (sqts * ((sqts * ((ts ^ 2 - 1) * ch / ((ts ^ 2 - ch ^ 2) * sr))) / (1 + (sqts * (sh / sr)) ^ 2)) -
        ((ts ^ 2 - 1) * ch / ((ts ^ 2 - ch ^ 2) * sr)) / (1 + (sh / sr) ^ 2)) =
      c * sr * ((ts + 1) * ch / (ch ^ 2 + ts)) := by
  have hsh2 : sh ^ 2 = ch ^ 2 - 1 := by linarith
  have hrad : ts ^ 2 - ch ^ 2 ≠ 0 := by rw [← hsr2]; exact pow_ne_zero 2 hsr
  have hd1 : 1 + (sqts * (sh / sr)) ^ 2 = (ts - 1) * (ch ^ 2 + ts) / sr ^ 2 := by
    rw [mul_pow, div_pow, hsqts2, hsh2]
    field_simp [hsr]
    rw [hsr2]; ring
  have hd2 : 1 + (sh / sr) ^ 2 = (ts ^ 2 - 1) / sr ^ 2 := by
    rw [div_pow, hsh2]
    field_simp [hsr]
    rw [hsr2]; ring
  rw [hd1, hd2, ← hsr2]
  field_simp [hsr, hts1, hts2, hsum]
  rw [hsqts2, hsr2]; ring

private lemma slepian_phase_upper {c ts θs : ℝ} {Φ : ℝ → ℝ}
    (hc : 0 < c) (hts : 1 < ts) (hθs : 0 < θs) (hch : Real.cosh θs = ts)
    (hΦ0 : Φ 0 = 0) (hΦ_cont : ContinuousOn Φ (Icc 0 θs))
    (hΦ_d : ∀ θ ∈ Ioo 0 θs, HasDerivAt Φ (c * Real.sqrt (ts ^ 2 - (Real.cosh θ) ^ 2)) θ) :
    Φ θs ≤ (Real.pi / 2) * c * (ts ^ 2 - 1) / (Real.sqrt ts + 1) := by
  have hshs_pos : 0 < Real.sinh θs := sinh_pos_of_pos_p1 hθs
  have hch_lt : ∀ θ ∈ Ioo 0 θs, Real.cosh θ < ts := fun θ hθ => by
    rw [← hch]
    have hmono : StrictMonoOn Real.cosh (Ici 0) :=
      strictMonoOn_of_deriv_pos (convex_Ici 0) Real.continuous_cosh.continuousOn fun x hx => by
        rw [Real.deriv_cosh]; exact sinh_pos_of_pos_p1 (by simpa [interior_Ici] using hx)
    exact hmono (le_of_lt hθ.1) (le_of_lt hθs) hθ.2
  let u : ℝ → ℝ := fun θ => Real.sinh θ / Real.sqrt (ts ^ 2 - (Real.cosh θ) ^ 2)
  let Fup : ℝ → ℝ := fun θ =>
    c * (ts + 1) * (Real.sqrt ts * Real.arctan (Real.sqrt ts * u θ) - Real.arctan (u θ))
  have hts_pos : 0 < ts := by linarith
  have hsqts_pos : 0 < Real.sqrt ts := Real.sqrt_pos.mpr hts_pos
  have hsqts2 : Real.sqrt ts ^ 2 = ts := Real.sq_sqrt (le_of_lt hts_pos)
  have hFup_d : ∀ θ ∈ Ioo 0 θs,
      HasDerivAt Fup (c * Real.sqrt (ts ^ 2 - (Real.cosh θ) ^ 2) *
        ((ts + 1) * Real.cosh θ / ((Real.cosh θ) ^ 2 + ts))) θ := by
    intro θ hθ
    have hch_lt' : Real.cosh θ < ts := hch_lt θ hθ
    have hch_pos : 0 < Real.cosh θ := Real.cosh_pos θ
    have hrad_pos : 0 < ts ^ 2 - (Real.cosh θ) ^ 2 := by nlinarith
    have hsq_pos : 0 < Real.sqrt (ts ^ 2 - (Real.cosh θ) ^ 2) := Real.sqrt_pos.mpr hrad_pos
    have hsq2 : Real.sqrt (ts ^ 2 - (Real.cosh θ) ^ 2) ^ 2 = ts ^ 2 - (Real.cosh θ) ^ 2 :=
      Real.sq_sqrt (le_of_lt hrad_pos)
    have hd_rad : HasDerivAt (fun x => ts ^ 2 - (Real.cosh x) ^ 2)
        (-(2 * Real.cosh θ * Real.sinh θ)) θ := by
      refine (((Real.hasDerivAt_cosh θ).pow 2).const_sub (ts ^ 2)).congr_deriv ?_; ring
    have hd_sq := hd_rad.sqrt (ne_of_gt hrad_pos)
    have hd_u : HasDerivAt u
        ((ts ^ 2 - 1) * Real.cosh θ / ((ts ^ 2 - (Real.cosh θ) ^ 2) *
          Real.sqrt (ts ^ 2 - (Real.cosh θ) ^ 2))) θ := by
      refine ((Real.hasDerivAt_sinh θ).fun_div hd_sq (ne_of_gt hsq_pos)).congr_deriv ?_
      exact slepian_u_deriv_alg (ne_of_gt hsq_pos) hsq2 (Real.cosh_sq_sub_sinh_sq θ)
    have hd_at1 := (hd_u.const_mul (Real.sqrt ts)).arctan
    have hd_at2 := hd_u.arctan
    have hd_raw := ((hd_at1.const_mul (Real.sqrt ts)).sub hd_at2).const_mul (c * (ts + 1))
    refine (hd_raw.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by
      simp only [Fup, Pi.sub_apply])).congr_deriv ?_
    have halg := slepian_Fup_deriv_alg (c := c) (ts := ts) (ch := Real.cosh θ)
      (sh := Real.sinh θ) (sqts := Real.sqrt ts) (sr := Real.sqrt (ts ^ 2 - (Real.cosh θ) ^ 2))
      (by linarith) (by nlinarith) (by positivity)
      (ne_of_gt hsq_pos) hsqts2 hsq2 (Real.cosh_sq_sub_sinh_sq θ)
    dsimp only [u]
    rw [← halg]
    ring
  have hFup_cont_on : ∀ b ∈ Ioo 0 θs, ContinuousOn Fup (Icc 0 b) := by
    intro b hb
    have hmono_ch : MonotoneOn Real.cosh (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0) Real.continuous_cosh.continuousOn
        (fun _ _ => Real.differentiableAt_cosh.differentiableWithinAt)
        (fun x hx => by rw [Real.deriv_cosh]; exact le_of_lt (sinh_pos_of_pos_p1 (by simpa [interior_Ici] using hx)))
    have hu_cont : ContinuousOn u (Icc 0 b) :=
      Real.continuous_sinh.continuousOn.div
        (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.sub (Real.continuous_cosh.pow 2).continuousOn))
        (fun θ hθ h0 => by
          have hle_b := hmono_ch hθ.1 (le_of_lt hb.1) hθ.2
          have hlt_ts := lt_of_le_of_lt hle_b (hch_lt b hb)
          have := Real.sqrt_eq_zero'.mp h0
          nlinarith [Real.cosh_pos θ])
    exact continuousOn_const.mul ((continuousOn_const.mul (Real.continuous_arctan.comp_continuousOn
      (continuousOn_const.mul hu_cont))).sub (Real.continuous_arctan.comp_continuousOn hu_cont))
  have hle_sub : ∀ b ∈ Ioo 0 θs, Φ b ≤ Fup b := by
    intro b hb
    have hmono : MonotoneOn (fun θ => Fup θ - Φ θ) (Icc 0 b) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 b)
        ((hFup_cont_on b hb).sub (hΦ_cont.mono (Icc_subset_Icc_right (le_of_lt hb.2))))
        (fun θ hθ => by
          rw [interior_Icc] at hθ
          have hmem : θ ∈ Ioo 0 θs := ⟨hθ.1, lt_trans hθ.2 hb.2⟩
          exact ((hFup_d θ hmem).fun_sub (hΦ_d θ hmem)).differentiableAt.differentiableWithinAt)
        (fun θ hθ => by
          rw [interior_Icc] at hθ
          have hmem : θ ∈ Ioo 0 θs := ⟨hθ.1, lt_trans hθ.2 hb.2⟩
          rw [((hFup_d θ hmem).fun_sub (hΦ_d θ hmem)).deriv]
          have hch_ge1 : 1 ≤ Real.cosh θ := Real.one_le_cosh θ
          have hch_lt' := hch_lt θ hmem
          have hup := slepian_phase_integrand_upper (s := (Real.cosh θ) ^ 2) hts
            (by nlinarith) (by nlinarith [Real.cosh_pos θ])
          rw [Real.sqrt_sq (le_of_lt (Real.cosh_pos θ))] at hup
          have hge1 : 1 ≤ (ts + 1) * Real.cosh θ / ((Real.cosh θ) ^ 2 + ts) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)] at hup
            rw [one_le_div (by positivity)]
            linarith
          have hfac_nn : 0 ≤ c * Real.sqrt (ts ^ 2 - (Real.cosh θ) ^ 2) := by positivity
          nlinarith)
    have h0 := hmono ⟨le_rfl, le_of_lt hb.1⟩ ⟨le_of_lt hb.1, le_rfl⟩ (le_of_lt hb.1)
    have hF0 : Fup 0 = 0 := by simp [Fup, u]
    linarith
  have hu_top : Tendsto u (𝓝[<] θs) atTop := by
    have hrad0 : Tendsto (fun θ => Real.sqrt (ts ^ 2 - (Real.cosh θ) ^ 2)) (𝓝[<] θs) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hc_rad : Continuous (fun θ => Real.sqrt (ts ^ 2 - (Real.cosh θ) ^ 2)) :=
          Real.continuous_sqrt.comp (continuous_const.sub (Real.continuous_cosh.pow 2))
        have h : Tendsto (fun θ => Real.sqrt (ts ^ 2 - (Real.cosh θ) ^ 2)) (𝓝[<] θs)
            (𝓝 (Real.sqrt (ts ^ 2 - (Real.cosh θs) ^ 2))) :=
          (hc_rad.tendsto θs).mono_left nhdsWithin_le_nhds
        rwa [hch, sub_self, Real.sqrt_zero] at h
      · filter_upwards [Ioo_mem_nhdsLT hθs] with θ hθ
        exact Real.sqrt_pos.mpr (by nlinarith [hch_lt θ hθ, Real.cosh_pos θ])
    have hsh_lim : Tendsto Real.sinh (𝓝[<] θs) (𝓝 (Real.sinh θs)) :=
      (Real.continuous_sinh.tendsto θs).mono_left nhdsWithin_le_nhds
    have hmul := hsh_lim.pos_mul_atTop hshs_pos (tendsto_inv_nhdsGT_zero.comp hrad0)
    refine hmul.congr fun θ => ?_
    dsimp only [u, Function.comp_apply]; rw [div_eq_mul_inv]
  have hFup_lim : Tendsto Fup (𝓝[<] θs) (𝓝 ((Real.pi / 2) * c * (ts ^ 2 - 1) / (Real.sqrt ts + 1))) := by
    have hat1 : Tendsto (fun θ => Real.arctan (Real.sqrt ts * u θ)) (𝓝[<] θs) (𝓝 (Real.pi / 2)) :=
      (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp (hu_top.const_mul_atTop hsqts_pos)
    have hat2 : Tendsto (fun θ => Real.arctan (u θ)) (𝓝[<] θs) (𝓝 (Real.pi / 2)) :=
      (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hu_top
    have h := ((hat1.const_mul (Real.sqrt ts)).sub hat2).const_mul (c * (ts + 1))
    have hval : c * (ts + 1) * (Real.sqrt ts * (Real.pi / 2) - Real.pi / 2) =
        (Real.pi / 2) * c * (ts ^ 2 - 1) / (Real.sqrt ts + 1) := by
      have hden : Real.sqrt ts + 1 ≠ 0 := by positivity
      field_simp [hden]
      have hdiff : (Real.sqrt ts - 1) * (Real.sqrt ts + 1) = ts - 1 := by nlinarith [hsqts2]
      nlinarith [hdiff]
    rwa [hval] at h
  have hΦ_lim : Tendsto Φ (𝓝[<] θs) (𝓝 (Φ θs)) :=
    (hΦ_cont θs ⟨le_of_lt hθs, le_rfl⟩).mono_left
      (nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsLT hθs) Ioo_subset_Icc_self))
  exact le_of_tendsto_of_tendsto hΦ_lim hFup_lim (by
    filter_upwards [Ioo_mem_nhdsLT hθs] with b hb
    exact hle_sub b hb)

/-- **Theorem 3.4 (Closed-Form Slepian Gamow Phase Bounds):**
For `c > 0`, `t_* > 1`, `θ_* > 0` with `cosh θ_* = t_*`, and ANY continuous phase `Φ` on `[0, θ_*]`
with `Φ(0) = 0` and `Φ'(θ) = c √(t_*^2 - cosh^2 θ)` on `(0, θ_*)`:
`(π / 4) * c * √(t_*^2 - 1) * θ_* ≤ Φ(θ_*) ≤ (π / 2) * c * (t_*^2 - 1) / (√t_* + 1)`. -/
private theorem slepian_phase_closed_form_of_antideriv {c ts θs : ℝ} {Φ : ℝ → ℝ}
    (hc : 0 < c) (hts : 1 < ts) (hθs : 0 < θs) (hch : Real.cosh θs = ts)
    (hΦ0 : Φ 0 = 0) (hΦ_cont : ContinuousOn Φ (Icc 0 θs))
    (hΦ_d : ∀ θ ∈ Ioo 0 θs, HasDerivAt Φ (c * Real.sqrt (ts ^ 2 - (Real.cosh θ) ^ 2)) θ) :
    (Real.pi / 4) * c * Real.sqrt (ts ^ 2 - 1) * θs ≤ Φ θs ∧
      Φ θs ≤ (Real.pi / 2) * c * (ts ^ 2 - 1) / (Real.sqrt ts + 1) := by
  have hshs_sq : (Real.sinh θs) ^ 2 = ts ^ 2 - 1 := by
    rw [← hch]; linarith [Real.cosh_sq_sub_sinh_sq θs]
  have hshs_pos : 0 < Real.sinh θs := sinh_pos_of_pos_p1 hθs
  have hsq_ts1 : Real.sqrt (ts ^ 2 - 1) = Real.sinh θs := by
    rw [← hshs_sq, Real.sqrt_sq (le_of_lt hshs_pos)]
  have hch_lt : ∀ θ ∈ Ioo 0 θs, Real.cosh θ < ts := fun θ hθ => by
    rw [← hch]
    have hmono : StrictMonoOn Real.cosh (Ici 0) :=
      strictMonoOn_of_deriv_pos (convex_Ici 0) Real.continuous_cosh.continuousOn fun x hx => by
        rw [Real.deriv_cosh]; exact sinh_pos_of_pos_p1 (by simpa [interior_Ici] using hx)
    exact hmono (le_of_lt hθ.1) (le_of_lt hθs) hθ.2
  constructor
  · -- Lower bound via exact antiderivative `F_lo(θ) = (1/2) c sinh θs (θ √(1 - (θ/θs)^2) + θs arcsin(θ/θs))`
    let Flo : ℝ → ℝ := fun θ =>
      (1 / 2) * c * Real.sinh θs *
        (θ * Real.sqrt (1 - (θ / θs) ^ 2) + θs * Real.arcsin (θ / θs))
    have hFlo_cont : ContinuousOn Flo (Icc 0 θs) := by
      dsimp only [Flo]
      have hlin : Continuous (fun θ : ℝ => θ / θs) := continuous_id.div_const θs
      exact (continuous_const.mul ((continuous_id.mul (Real.continuous_sqrt.comp
        (continuous_const.sub (hlin.pow 2)))).add (continuous_const.mul (Real.continuous_arcsin.comp hlin)))).continuousOn
    have hFlo_d : ∀ θ ∈ Ioo 0 θs,
        HasDerivAt Flo (c * Real.sinh θs * Real.sqrt (1 - (θ / θs) ^ 2)) θ := by
      intro θ hθ
      have hu_lt1 : θ / θs < 1 := (div_lt_one hθs).mpr hθ.2
      have hu_gt : -1 < θ / θs := by
        have : 0 < θ / θs := div_pos hθ.1 hθs
        linarith
      have h1u : 0 < 1 - (θ / θs) ^ 2 := by nlinarith [div_pos hθ.1 hθs]
      have hsq : 0 < Real.sqrt (1 - (θ / θs) ^ 2) := Real.sqrt_pos.mpr h1u
      have hd_u : HasDerivAt (fun x => x / θs) (1 / θs) θ := by
        simpa using (hasDerivAt_id' θ).div_const θs
      have hd_in : HasDerivAt (fun x => 1 - (x / θs) ^ 2) (-(2 * (θ / θs) * (1 / θs))) θ := by
        refine ((hd_u.pow 2).const_sub 1).congr_deriv ?_; ring
      have hd_sq := hd_in.sqrt (ne_of_gt h1u)
      have hd_as := (Real.hasDerivAt_arcsin (ne_of_gt hu_gt) (ne_of_lt hu_lt1)).comp θ hd_u
      refine (((hasDerivAt_id' θ).fun_mul hd_sq).fun_add (hd_as.const_mul θs)).const_mul
        ((1 / 2) * c * Real.sinh θs) |>.congr_deriv ?_
      have hsq2 : Real.sqrt (1 - (θ / θs) ^ 2) ^ 2 = 1 - (θ / θs) ^ 2 := Real.sq_sqrt (le_of_lt h1u)
      have hcore : ∀ sr : ℝ, sr ≠ 0 → sr ^ 2 = 1 - (θ / θs) ^ 2 →
          1 / 2 * c * Real.sinh θs *
            (1 * sr + θ * (-(2 * (θ / θs) * (1 / θs)) / (2 * sr)) +
              θs * (1 / sr * (1 / θs))) =
            c * Real.sinh θs * sr := by
        intro sr hsr hsr2
        field_simp [ne_of_gt hθs, hsr]
        have hmul : θs ^ 2 * sr ^ 2 = θs ^ 2 - θ ^ 2 := by
          rw [hsr2]; field_simp [ne_of_gt hθs]
        nlinarith [hmul]
      exact hcore (Real.sqrt (1 - (θ / θs) ^ 2)) (ne_of_gt hsq) hsq2
    have hmono : MonotoneOn (fun θ => Φ θ - Flo θ) (Icc 0 θs) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 θs) (hΦ_cont.sub hFlo_cont)
        (fun θ hθ => by rw [interior_Icc] at hθ; exact ((hΦ_d θ hθ).fun_sub (hFlo_d θ hθ)).differentiableAt.differentiableWithinAt)
        (fun θ hθ => by
          rw [interior_Icc] at hθ
          rw [((hΦ_d θ hθ).fun_sub (hFlo_d θ hθ)).deriv]
          have h1 := slepian_phase_integrand_lower (le_of_lt hθ.1) hθs (le_of_lt hθ.2)
          have hsh_nn : 0 ≤ Real.sinh θ / Real.sinh θs :=
            div_nonneg (le_of_lt (sinh_pos_of_pos_p1 hθ.1)) (le_of_lt hshs_pos)
          have hsq_le : (Real.sinh θ / Real.sinh θs) ^ 2 ≤ (θ / θs) ^ 2 :=
            pow_le_pow_left₀ hsh_nn h1 2
          have hroot : Real.sqrt (1 - (θ / θs) ^ 2) ≤ Real.sqrt (1 - (Real.sinh θ / Real.sinh θs) ^ 2) :=
            Real.sqrt_le_sqrt (by linarith)
          have hrew : Real.sinh θs * Real.sqrt (1 - (Real.sinh θ / Real.sinh θs) ^ 2) =
              Real.sqrt (ts ^ 2 - (Real.cosh θ) ^ 2) := by
            nth_rw 1 [← Real.sqrt_sq (le_of_lt hshs_pos)]
            rw [← Real.sqrt_mul (sq_nonneg _)]
            congr 1
            have hch2 : (Real.cosh θ) ^ 2 = 1 + (Real.sinh θ) ^ 2 := by
              linarith [Real.cosh_sq_sub_sinh_sq θ]
            field_simp [ne_of_gt hshs_pos]
            nlinarith [hshs_sq, hch2]
          have hmul := mul_le_mul_of_nonneg_left hroot (mul_nonneg (le_of_lt hc) (le_of_lt hshs_pos))
          linarith [show c * Real.sinh θs * Real.sqrt (1 - (Real.sinh θ / Real.sinh θs) ^ 2) =
            c * Real.sqrt (ts ^ 2 - (Real.cosh θ) ^ 2) by rw [mul_assoc, hrew]])
    have hle := hmono ⟨le_rfl, le_of_lt hθs⟩ ⟨le_of_lt hθs, le_rfl⟩ (le_of_lt hθs)
    have hFlo0 : Flo 0 = 0 := by simp [Flo]
    have hFlos : Flo θs = (Real.pi / 4) * c * Real.sqrt (ts ^ 2 - 1) * θs := by
      dsimp only [Flo]
      rw [div_self (ne_of_gt hθs), one_pow, sub_self, Real.sqrt_zero, mul_zero, zero_add,
        Real.arcsin_one, hsq_ts1]
      ring
    linarith
  · exact slepian_phase_upper hc hts hθs hch hΦ0 hΦ_cont hΦ_d

/-- **Theorem 11 (Closed-Form Slepian Gamow Phase Bounds on Literal `intervalIntegral`):**
For `c > 0`, `t_* > 1`, `θ_* > 0` with `cosh θ_* = t_*`, the genuine Lebesgue interval integral
`∫ θ in 0..θ_*, c √(t_*^2 - cosh^2 θ)` satisfies:
`(π / 4) * c * √(t_*^2 - 1) * θ_* ≤ ∫ θ in 0..θ_*, c √(t_*^2 - cosh^2 θ) ≤ (π / 2) * c * (t_*^2 - 1) / (√t_* + 1)`. -/
theorem slepian_phase_closed_form_bounds {c ts θs : ℝ}
    (hc : 0 < c) (hts : 1 < ts) (hθs : 0 < θs) (hch : Real.cosh θs = ts) :
    (Real.pi / 4) * c * Real.sqrt (ts ^ 2 - 1) * θs ≤
      (∫ θ in (0 : ℝ)..θs, c * Real.sqrt (ts ^ 2 - (Real.cosh θ) ^ 2)) ∧
    (∫ θ in (0 : ℝ)..θs, c * Real.sqrt (ts ^ 2 - (Real.cosh θ) ^ 2)) ≤
      (Real.pi / 2) * c * (ts ^ 2 - 1) / (Real.sqrt ts + 1) := by
  let g : ℝ → ℝ := fun θ => c * Real.sqrt (ts ^ 2 - (Real.cosh θ) ^ 2)
  have hg_cont : Continuous g :=
    continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.sub (Real.continuous_cosh.pow 2)))
  exact slepian_phase_closed_form_of_antideriv hc hts hθs hch
    (Φ := fun θ => ∫ x in (0 : ℝ)..θ, g x)
    intervalIntegral.integral_same
    (intervalIntegral.continuous_primitive (fun a b => hg_cont.intervalIntegrable a b) 0).continuousOn
    (fun θ _ => intervalIntegral.integral_hasDerivAt_right
      (hg_cont.intervalIntegrable 0 θ)
      (hg_cont.stronglyMeasurableAtFilter _ _)
      hg_cont.continuousAt)


/-! ## Concrete Non-Vacuity Witness -/

/-- **Witness (Closed-Form Slepian Phase Bounds at `c = 1, t_* = cosh 1`):** -/
example :
    (Real.pi / 4) * 1 * Real.sqrt ((Real.cosh 1) ^ 2 - 1) * 1 ≤
      (∫ x in (0 : ℝ)..(1 : ℝ), 1 * Real.sqrt ((Real.cosh 1) ^ 2 - (Real.cosh x) ^ 2)) ∧
    (∫ x in (0 : ℝ)..(1 : ℝ), 1 * Real.sqrt ((Real.cosh 1) ^ 2 - (Real.cosh x) ^ 2)) ≤
      (Real.pi / 2) * 1 * ((Real.cosh 1) ^ 2 - 1) / (Real.sqrt (Real.cosh 1) + 1) := by
  have h1 : 1 < Real.cosh 1 := by
    have hch : Real.cosh 1 = (Real.exp 1 + Real.exp (-1)) / 2 := Real.cosh_eq 1
    have he : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    have hinv : Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
    have hpos : 0 < Real.exp 1 := Real.exp_pos 1
    rw [hch, hinv]
    have hsq : 0 < (Real.exp 1 - 1) ^ 2 := sq_pos_of_pos (by linarith)
    field_simp [ne_of_gt hpos]
    nlinarith
  exact slepian_phase_closed_form_bounds zero_lt_one h1 zero_lt_one rfl

end SplitDualSoninPolya
