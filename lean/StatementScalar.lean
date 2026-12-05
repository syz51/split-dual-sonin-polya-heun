/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic
import SplitDualSoninPolya.Defs

/-!
# Proof-Free Theorem Specification — Shard 1: Scalar Split-DSP, Confluent & General Heun, Jacobi, Darboux

All 19 scalar exterior-decay, turning-point ceiling, Liouville–Green, Asymmetric Jacobi,
General Heun `s = log x` rescue, Whittaker–Hill, Darboux–Heun/Lamé pullback, and sharp obstruction
theorems stated directly from `SplitDualSoninPolya.Defs` and standard Mathlib primitives.
-/

set_option autoImplicit false

open Set Filter Topology

namespace SplitDualSoninPolya

theorem sonin_polya_split_Icc_bound
    {Pminus Pplus Pminus' Pplus' w w' : ℝ → ℝ} {Λ a b : ℝ} (hab : a ≤ b)
    (hPm : ∀ t ∈ Icc a b, HasDerivAt Pminus (Pminus' t) t)
    (hPp : ∀ t ∈ Icc a b, HasDerivAt Pplus (Pplus' t) t)
    (hw : ∀ t ∈ Icc a b, HasDerivAt w (w' t) t)
    (hw' : ∀ t ∈ Icc a b, HasDerivAt w' (-(Pminus t + Pplus t) * w t) t)
    (hPm'_le : ∀ t ∈ Icc a b, Pminus' t ≤ 0)
    (hPp'_ge : ∀ t ∈ Icc a b, 0 ≤ Pplus' t)
    (hPm_ge : ∀ t ∈ Icc a b, Λ ≤ Pminus t)
    (hD_pos : ∀ t ∈ Icc a b, 0 < Pplus t + Λ) :
    ∀ t ∈ Icc a b,
      splitEnergy (fun x => Pminus x + Pplus x) Pplus Λ a w w' t ≤
        splitEnergy (fun x => Pminus x + Pplus x) Pplus Λ a w w' a ∧
      (w t) ^ 2 ≤ ((Pminus a + Pplus a) * (w a) ^ 2 + (w' a) ^ 2) / (Pplus a + Λ) := by
  sorry

theorem heun_frobenius_regularity_and_E0_limit {c χ γ κ : ℝ} {ψ : ℝ → ℝ}
    (hc : 0 < c) (hΔ : 0 ≤ heunDelta c χ γ κ) (hσ : 0 ≤ heunSigma c γ κ)
    (hsol : SolvesConfluentHeunODE c χ γ κ ψ) :
    let ψ' : ℝ → ℝ := derivWithin ψ (Set.Ici 1)
    2 * ψ' 1 + heunDelta c χ γ κ * ψ 1 = 0 ∧
      Tendsto (fun t : ℝ => (ψ t) ^ 2 + (t ^ 2 - 1) / heunQ c χ γ κ t * (ψ' t) ^ 2)
        (𝓝[>] (1 : ℝ)) (𝓝 ((ψ 1) ^ 2)) := by
  sorry

theorem heun_stage1_E0_le {c χ γ κ : ℝ} {ψ : ℝ → ℝ}
    (hc : 0 < c) (hΔ : 0 ≤ heunDelta c χ γ κ) (hσ : 0 ≤ heunSigma c γ κ)
    (hsol : SolvesConfluentHeunODE c χ γ κ ψ) :
    let ψ' : ℝ → ℝ := derivWithin ψ (Set.Ici 1)
    ∀ x : ℝ, 1 < x → (ψ x) ^ 2 + (x ^ 2 - 1) / heunQ c χ γ κ x * (ψ' x) ^ 2 ≤ (ψ 1) ^ 2 := by
  sorry

theorem heun_sdsp_exterior_decay_c2 {c χ γ κ t₀ t : ℝ} {ψ : ℝ → ℝ}
    (hc : 0 < c) (hΔ : 0 ≤ heunDelta c χ γ κ) (hσ : 0 ≤ heunSigma c γ κ)
    (ht₀ : 1 < t₀) (ht : 1 < t)
    (hsol : SolvesConfluentHeunODE c χ γ κ ψ) :
    |ψ t| ≤ heunSDSPConst c χ γ κ t₀ / Real.sqrt (t ^ 2 - 1) * |ψ 1| := by
  sorry

theorem heun_tp_ceilings_c2 {c χ γ κ t : ℝ} {ψ : ℝ → ℝ}
    (hc : 2 ≤ c) (hΔ : heunDelta c χ γ κ = 0) (hγ : γ ≤ 0) (hκ : 0 ≤ κ)
    (hσ : 0 ≤ heunSigma c γ κ) (ht : 1 < t)
    (hsol : SolvesConfluentHeunODE c χ γ κ ψ) :
    |ψ t| ≤ 3 * c ^ (-(1 : ℝ) / 3) / Real.sqrt (t ^ 2 - 1) * |ψ 1| ∧
      (0 < heunSigma c γ κ →
        |ψ t| ≤ (2 / Real.sqrt (heunSigma c γ κ * c)) / Real.sqrt (t ^ 2 - 1) * |ψ 1|) := by
  sorry

theorem dual_sonin_polya_exterior_decay_c2 {c s t : ℝ} {ψ : ℝ → ℝ}
    (hc : 0 < c) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht : 1 < t)
    (hsol : SolvesConfluentHeunODE c (c ^ 2 * s) 0 0 ψ) :
    |ψ t| ≤ dualSoninPolyaConst c s / Real.sqrt (t ^ 2 - 1) * |ψ 1| ∧
      (2 ≤ c → 2 ≤ t → |ψ t| ≤ (2116 : ℝ) / 1000 / t * |ψ 1|) := by
  sorry

theorem heun_gamow_strict_increase_near_one {c χ γ κ : ℝ} {ψ : ℝ → ℝ}
    (hΔ : heunDelta c χ γ κ < 0) (hψ1 : ψ 1 ≠ 0)
    (hsol : SolvesConfluentHeunODE c χ γ κ ψ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Ioo 1 (1 + δ), |ψ 1| < |ψ t| := by
  sorry

theorem slepian_ball_gpswf_exterior_decay_c2 {c χ ν t₀ t : ℝ} {d : ℕ} {φ : ℝ → ℝ}
    (hc : 0 < c) (hΔ : 0 ≤ heunDelta c χ 0 (ν ^ 2 - 1 / 4))
    (hσ : 0 ≤ heunSigma c 0 (ν ^ 2 - 1 / 4)) (ht₀ : 1 < t₀) (ht : 1 < t)
    (hsol : SolvesConfluentHeunODE c χ 0 (ν ^ 2 - 1 / 4) φ) :
    let Φ : ℝ → ℝ := fun x => x ^ (-(((d : ℝ) - 1) / 2)) * φ x
    |Φ t| ≤ heunSDSPConst c χ 0 (ν ^ 2 - 1 / 4) t₀ /
      (t ^ (((d : ℝ) - 1) / 2) * Real.sqrt (t ^ 2 - 1)) * |Φ 1| := by
  sorry

theorem clifford_pswf_exterior_decay_c2 {cCl χ ν t₀ t : ℝ} {φ : ℝ → ℝ}
    (hcCl : 0 < cCl)
    (hΔ : 0 ≤ heunDelta (2 * Real.pi * cCl) χ 0 (ν ^ 2 - 1 / 4))
    (hσ : 0 ≤ heunSigma (2 * Real.pi * cCl) 0 (ν ^ 2 - 1 / 4))
    (ht₀ : 1 < t₀) (ht : 1 < t)
    (hsol : SolvesConfluentHeunODE (2 * Real.pi * cCl) χ 0 (ν ^ 2 - 1 / 4) φ) :
    |φ t| ≤ heunSDSPConst (2 * Real.pi * cCl) χ 0 (ν ^ 2 - 1 / 4) t₀ /
      Real.sqrt (t ^ 2 - 1) * |φ 1| := by
  sorry

theorem two_center_coulomb_h2plus_exterior_decay_c2 {c χ γ t₀ t : ℝ} {ψ : ℝ → ℝ}
    (hc : 0 < c) (hΔ : 0 ≤ heunDelta c χ γ 0) (hσ : 0 ≤ heunSigma c γ 0)
    (ht₀ : 1 < t₀) (ht : 1 < t)
    (hsol : SolvesConfluentHeunODE c χ γ 0 ψ) :
    |ψ t| ≤ heunSDSPConst c χ γ 0 t₀ / Real.sqrt (t ^ 2 - 1) * |ψ 1| := by
  sorry

theorem lg_exterior_decay_c2 {c s t : ℝ} {ψ : ℝ → ℝ}
    (hc : 0 < c) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht : 2 ≤ t)
    (hsol : SolvesConfluentHeunODE c (c ^ 2 * s) 0 0 ψ) :
    |ψ t| ≤ 2 * (1 + 2 / (3 * c)) * Real.exp (25 / (243 * c)) / t * |ψ 1| := by
  sorry

theorem jacobi_stage1_E0_le {c χ α β : ℝ} {φ : ℝ → ℝ}
    (hc : 0 < c) (hΔ : 0 ≤ c ^ 2 - χ) (hα : -1 / 2 ≤ α)
    (hβ : (-1 / 2 ≤ β) ∨ (-1 < β ∧ 0 ≤ χ))
    (hsol : SolvesAsymJacobiODE c χ α β φ) :
    let φ' : ℝ → ℝ := derivWithin φ (Set.Ici 1)
    ∀ x : ℝ, 1 < x → (φ x) ^ 2 + (x ^ 2 - 1) / (c ^ 2 * x ^ 2 - χ) * (φ' x) ^ 2 ≤ (φ 1) ^ 2 := by
  sorry

theorem jacobi_stage1_alpha_obstruction {c χ α β : ℝ}
    (hc : 0 < c) (hΔ : 0 < c ^ 2 - χ) (hα : α < -1 / 2) :
    ∃ t : ℝ, 1 < t ∧
      (2 * α + 1) / (t - 1) + (2 * β + 1) / (t + 1) + 2 * c ^ 2 * t / (c ^ 2 * t ^ 2 - χ) < 0 := by
  sorry

theorem jacobi_sdsp_exterior_decay_c2 {c χ α β t₀ t : ℝ} {φ : ℝ → ℝ}
    (hc : 0 < c) (hΔ : 0 ≤ c ^ 2 - χ) (hα : -1 / 2 ≤ α)
    (hβ : (-1 / 2 ≤ β) ∨ (-1 < β ∧ 0 ≤ χ))
    (ht₀ : 1 < t₀) (hD0 : 0 < jacobiPplus c χ α β t₀ + c ^ 2) (ht : 1 < t)
    (hsol : SolvesAsymJacobiODE c χ α β φ) :
    |φ t| ≤ jacobiSDSPConst c χ α β t₀ *
      (t - 1) ^ (-((α + 1) / 2)) * (t + 1) ^ (-((β + 1) / 2)) * |φ 1| := by
  sorry

theorem general_heun_exterior_decay_c2 {a q apb μ γ δ x₀ x : ℝ} {u : ℝ → ℝ}
    (ha : 1 < a) (hx₀ : a < x₀) (_hμ : 0 < μ) (hx : x₀ ≤ x)
    (hsol : SolvesGeneralHeunODE a q apb μ γ δ x₀ u)
    (hD0 :
      let ε : ℝ := apb - γ - δ + 1
      let ab : ℝ := apb ^ 2 / 4 + μ ^ 2
      let A1 : ℝ := δ * (2 - δ) / 4
      let Aa : ℝ := ε * (2 - ε) / 4
      let B1 : ℝ := (q - ab) / (a - 1) - γ * δ / 2 + δ * ε / (2 * (a - 1))
      let Ba : ℝ := (ab * a - q) / (a * (a - 1)) - γ * ε / (2 * a) - δ * ε / (2 * (a - 1))
      let c1 : ℝ := B1 + 2 * A1
      let c2 : ℝ := A1
      let c3 : ℝ := a ^ 2 * Ba + 2 * a * Aa
      let c4 : ℝ := a ^ 2 * Aa
      0 < -(max (-c1) 0 / (x₀ - 1) + max (-c2) 0 / (x₀ - 1) ^ 2 +
        max (-c3) 0 / (x₀ - a) + max (-c4) 0 / (x₀ - a) ^ 2) + μ ^ 2) :
    let ε : ℝ := apb - γ - δ + 1
    let ab : ℝ := apb ^ 2 / 4 + μ ^ 2
    let A1 : ℝ := δ * (2 - δ) / 4
    let Aa : ℝ := ε * (2 - ε) / 4
    let B1 : ℝ := (q - ab) / (a - 1) - γ * δ / 2 + δ * ε / (2 * (a - 1))
    let Ba : ℝ := (ab * a - q) / (a * (a - 1)) - γ * ε / (2 * a) - δ * ε / (2 * (a - 1))
    let c1 : ℝ := B1 + 2 * A1
    let c2 : ℝ := A1
    let c3 : ℝ := a ^ 2 * Ba + 2 * a * Aa
    let c4 : ℝ := a ^ 2 * Aa
    let Ptilde : ℝ → ℝ := fun s =>
      μ ^ 2 + c1 / (Real.exp s - 1) + c2 / (Real.exp s - 1) ^ 2 +
        c3 / (Real.exp s - a) + c4 / (Real.exp s - a) ^ 2
    let Pplus : ℝ → ℝ := fun s =>
      -(max (-c1) 0 / (Real.exp s - 1) + max (-c2) 0 / (Real.exp s - 1) ^ 2 +
        max (-c3) 0 / (Real.exp s - a) + max (-c4) 0 / (Real.exp s - a) ^ 2)
    let W : ℝ → ℝ := fun s =>
      Real.exp ((γ - 1) / 2 * s) * (Real.exp s - 1) ^ (δ / 2) * (Real.exp s - a) ^ (ε / 2) * u (Real.exp s)
    let u' : ℝ → ℝ := derivWithin u (Set.Ici x₀)
    let W' : ℝ → ℝ := fun s =>
      Real.exp ((γ - 1) / 2 * s) * (Real.exp s - 1) ^ (δ / 2) * (Real.exp s - a) ^ (ε / 2) *
        (((γ - 1) / 2 + δ * Real.exp s / (2 * (Real.exp s - 1)) +
            ε * Real.exp s / (2 * (Real.exp s - a))) * u (Real.exp s) +
          Real.exp s * u' (Real.exp s))
    let s₀ : ℝ := Real.log x₀
    x ^ (γ - 1) * (x - 1) ^ δ * (x - a) ^ ε * (u x) ^ 2 ≤
      (Ptilde s₀ * (W s₀) ^ 2 + (W' s₀) ^ 2) / (Pplus s₀ + μ ^ 2) := by
  sorry

theorem general_heun_inter_singularity_obstruction {a ε : ℝ} (ha : 1 < a)
    (hε : ε < 0 ∨ 2 < ε) (M : ℝ) :
    ∃ x : ℝ, 1 < x ∧ x < a ∧ ε * (2 - ε) / 4 / (a - x) ^ 2 < M := by
  sorry

theorem whittaker_hill_sdsp_bound_c2 {a b c v : ℝ} {w w' : ℝ → ℝ}
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hΛ : 0 < a - b - 7 * c) (hv : v ∈ Set.Icc (0 : ℝ) (Real.pi / 2))
    (hw : ∀ s ∈ Set.Icc (0 : ℝ) (Real.pi / 2), HasDerivAt w (w' s) s)
    (hw' : ∀ s ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
      HasDerivAt w' (-(a + b * Real.cos (2 * s) + c * Real.cos (4 * s)) * w s) s) :
    (w v) ^ 2 ≤ ((a + b + c) * (w 0) ^ 2 + (w' 0) ^ 2) / (a - b - 7 * c) := by
  sorry

theorem darboux_heun_sn2_ode_pullback
    {m q α β γ δ v : ℝ} {x x' u u' u'' : ℝ → ℝ}
    (hm : 0 < m) (hx0 : 0 < x v) (hx1 : x v < 1) (hxm : m * x v < 1)
    (hx_d : HasDerivAt x (x' v) v)
    (hx'_d : HasDerivAt x' (2 * (1 - 2 * (1 + m) * x v + 3 * m * (x v) ^ 2)) v)
    (hx_ell : (x' v) ^ 2 = 4 * x v * (1 - x v) * (1 - m * x v))
    (hu_d : HasDerivAt u (u' (x v)) (x v))
    (hu'_d : HasDerivAt u' (u'' (x v)) (x v))
    (hode :
      let ε : ℝ := α + β - γ - δ + 1
      u'' (x v) + (γ / x v + δ / (x v - 1) + ε / (x v - 1 / m)) * u' (x v) +
        (α * β * x v - q) / (x v * (x v - 1) * (x v - 1 / m)) * u (x v) = 0) :
    let ε : ℝ := α + β - γ - δ + 1
    let f : ℝ → ℝ := fun r =>
      (x r) ^ ((γ - 1 / 2) / 2) * (1 - x r) ^ ((δ - 1 / 2) / 2) * (1 - m * x r) ^ ((ε - 1 / 2) / 2)
    let L : ℝ → ℝ := fun r =>
      (γ - 1 / 2) / (2 * x r) + (δ - 1 / 2) / (2 * (x r - 1)) + (ε - 1 / 2) * m / (2 * (m * x r - 1))
    let W : ℝ → ℝ := fun r => f r * u (x r)
    let W' : ℝ → ℝ := fun r => f r * x' r * (L r * u (x r) + u' (x r))
    let C0 : ℝ := 1 / 4 - (γ - 1) ^ 2
    let C1 : ℝ := (1 - m) * (1 / 4 - (δ - 1) ^ 2)
    let Ca : ℝ := -(1 - m) * (1 / 4 - (ε - 1) ^ 2)
    let Cinf : ℝ := m * (1 / 4 - (α - β) ^ 2)
    let hD : ℝ := -(4 * δ ^ 2 * m - 4 * δ ^ 2 - 8 * δ * γ - 8 * δ * m + 8 * δ -
        4 * ε ^ 2 * m + 4 * ε ^ 2 - 8 * ε * γ * m + 8 * ε * m - 8 * ε -
        4 * γ ^ 2 * m - 4 * γ ^ 2 + 8 * γ * m + 8 * γ + 16 * m * q - m - 1) / 4
    HasDerivAt W (W' v) v ∧
      HasDerivAt W' (-(hD + C0 / x v + C1 / (1 - x v) + Ca / (1 - m * x v) + Cinf * x v) * W v) v := by
  sorry

theorem darboux_lame_ode_pullback
    {m q ν v : ℝ} {x x' u u' u'' : ℝ → ℝ}
    (hm : 0 < m) (hx0 : 0 < x v) (hx1 : x v < 1) (hxm : m * x v < 1)
    (hx_d : HasDerivAt x (x' v) v)
    (hx'_d : HasDerivAt x' (2 * (1 - 2 * (1 + m) * x v + 3 * m * (x v) ^ 2)) v)
    (hx_ell : (x' v) ^ 2 = 4 * x v * (1 - x v) * (1 - m * x v))
    (hu_d : HasDerivAt u (u' (x v)) (x v))
    (hu'_d : HasDerivAt u' (u'' (x v)) (x v))
    (hode :
      u'' (x v) + ((1 / 2) / x v + (1 / 2) / (x v - 1) + (1 / 2) / (x v - 1 / m)) * u' (x v) +
        ((-ν / 2) * ((ν + 1) / 2) * x v - q) / (x v * (x v - 1) * (x v - 1 / m)) * u (x v) = 0) :
    HasDerivAt (fun r => u (x r)) (x' v * u' (x v)) v ∧
      HasDerivAt (fun r => x' r * u' (x r))
        (-((-4 * m * q) - ν * (ν + 1) * m * x v) * u (x v)) v := by
  sorry

end SplitDualSoninPolya
