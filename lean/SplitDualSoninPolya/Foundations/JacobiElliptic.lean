/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic
import SplitDualSoninPolya.Defs

/-!
# Pure-Mathlib Jacobi Elliptic Function `sn²(v | m)` (`Foundations/JacobiElliptic.lean`)

Constructs the genuine real Jacobi elliptic function `jacobiSnSq m v = sn²(v | m)` on `(0, K(m))`
for every parameter `m ∈ (0, 1)` directly from Mathlib's Lebesgue `intervalIntegral` and inverse
function theorem, with zero extra dependencies or axioms:

1. `ellipticF m φ = ∫_0^φ (1 - m sin² α)^{-1/2} dα` is globally smooth, strictly increasing,
   and bijective `ℝ → ℝ` with derivative `(1 - m sin² φ)^{-1/2} ≥ 1`.
2. Its global inverse `jacobiAm m` is continuous and differentiable on all of `ℝ` with
   `am'(v) = √(1 - m sin²(am(v)))`, mapping `(0, K(m))` strictly into `(0, π/2)`.
3. For every `v ∈ (0, K(m))`, `x(v) = jacobiSnSq m v` satisfies `0 < x(v) < 1`, `m x(v) < 1`,
   `HasDerivAt (jacobiSnSq m) (jacobiSnSqDeriv m v) v`,
   `HasDerivAt (jacobiSnSqDeriv m) (2 * (1 - 2 * (1 + m) * x(v) + 3 * m * x(v)^2)) v`, and
   `(jacobiSnSqDeriv m v)^2 = 4 * x(v) * (1 - x(v)) * (1 - m * x(v))`.
-/

set_option autoImplicit false

open Set Filter Topology

namespace SplitDualSoninPolya

private lemma one_sub_m_sin_sq_pos {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1) (α : ℝ) :
    0 < 1 - m * (Real.sin α) ^ 2 := by
  nlinarith [Real.sin_sq_le_one α, sq_nonneg (Real.sin α)]

private lemma ellipticIntegrand_cont {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1) :
    Continuous (fun α : ℝ => (Real.sqrt (1 - m * (Real.sin α) ^ 2))⁻¹) :=
  (Real.continuous_sqrt.comp
    (continuous_const.sub (continuous_const.mul (Real.continuous_sin.pow 2)))).inv₀
    (fun α => ne_of_gt (Real.sqrt_pos.mpr (one_sub_m_sin_sq_pos hm0 hm1 α)))

private lemma ellipticIntegrand_ge_one {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1) (α : ℝ) :
    1 ≤ (Real.sqrt (1 - m * (Real.sin α) ^ 2))⁻¹ := by
  have hpos := one_sub_m_sin_sq_pos hm0 hm1 α
  have hle1 : 1 - m * (Real.sin α) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (Real.sin α)]
  have hsq_le1 : Real.sqrt (1 - m * (Real.sin α) ^ 2) ≤ 1 :=
    Real.sqrt_le_one.mpr hle1
  exact one_le_inv₀ (Real.sqrt_pos.mpr hpos) |>.mpr hsq_le1

theorem ellipticF_hasDerivAt {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1) (φ : ℝ) :
    HasDerivAt (ellipticF m) (Real.sqrt (1 - m * (Real.sin φ) ^ 2))⁻¹ φ := by
  have hc := ellipticIntegrand_cont hm0 hm1
  exact intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 φ)
    (hc.stronglyMeasurableAtFilter _ _)
    hc.continuousAt

theorem ellipticF_strictMono {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1) :
    StrictMono (ellipticF m) := by
  refine strictMono_of_deriv_pos fun φ => ?_
  rw [(ellipticF_hasDerivAt hm0 hm1 φ).deriv]
  exact inv_pos.mpr (Real.sqrt_pos.mpr (one_sub_m_sin_sq_pos hm0 hm1 φ))

theorem ellipticF_continuous {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1) :
    Continuous (ellipticF m) :=
  continuous_iff_continuousAt.mpr fun φ => (ellipticF_hasDerivAt hm0 hm1 φ).continuousAt

theorem ellipticF_surjective {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1) :
    Function.Surjective (ellipticF m) := by
  have hge : ∀ φ : ℝ, 0 ≤ φ → φ ≤ ellipticF m φ := by
    intro φ hφ
    have hmono : MonotoneOn (fun x => ellipticF m x - x) (Icc 0 φ) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 φ)
        ((ellipticF_continuous hm0 hm1).sub continuous_id).continuousOn
        (fun x _ => ((ellipticF_hasDerivAt hm0 hm1 x).fun_sub (hasDerivAt_id' x)).differentiableAt.differentiableWithinAt)
        (fun x _ => by
          rw [((ellipticF_hasDerivAt hm0 hm1 x).fun_sub (hasDerivAt_id' x)).deriv]
          linarith [ellipticIntegrand_ge_one hm0 hm1 x])
    have h0 := hmono ⟨le_rfl, hφ⟩ ⟨hφ, le_rfl⟩ hφ
    have hf0 : ellipticF m 0 = 0 := intervalIntegral.integral_same
    linarith
  have hle : ∀ φ : ℝ, φ ≤ 0 → ellipticF m φ ≤ φ := by
    intro φ hφ
    have hmono : MonotoneOn (fun x => ellipticF m x - x) (Icc φ 0) :=
      monotoneOn_of_deriv_nonneg (convex_Icc φ 0)
        ((ellipticF_continuous hm0 hm1).sub continuous_id).continuousOn
        (fun x _ => ((ellipticF_hasDerivAt hm0 hm1 x).fun_sub (hasDerivAt_id' x)).differentiableAt.differentiableWithinAt)
        (fun x _ => by
          rw [((ellipticF_hasDerivAt hm0 hm1 x).fun_sub (hasDerivAt_id' x)).deriv]
          linarith [ellipticIntegrand_ge_one hm0 hm1 x])
    have h0 := hmono ⟨le_rfl, hφ⟩ ⟨hφ, le_rfl⟩ hφ
    have hf0 : ellipticF m 0 = 0 := intervalIntegral.integral_same
    linarith
  intro v
  have hlo : ellipticF m (-|v| - 1) ≤ v := by
    have h1 := hle (-|v| - 1) (by linarith [abs_nonneg v])
    linarith [neg_abs_le v]
  have hhi : v ≤ ellipticF m (|v| + 1) := by
    have h1 := hge (|v| + 1) (by linarith [abs_nonneg v])
    linarith [le_abs_self v]
  have hiv := intermediate_value_Icc (by linarith [abs_nonneg v] : -|v| - 1 ≤ |v| + 1)
    (ellipticF_continuous hm0 hm1).continuousOn ⟨hlo, hhi⟩
  obtain ⟨φ, _, hφ⟩ := hiv
  exact ⟨φ, hφ⟩

theorem ellipticF_jacobiAm {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1) (v : ℝ) :
    ellipticF m (jacobiAm m v) = v :=
  Function.invFun_eq (ellipticF_surjective hm0 hm1 v)

theorem jacobiAm_ellipticF {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1) (φ : ℝ) :
    jacobiAm m (ellipticF m φ) = φ :=
  Function.leftInverse_invFun (ellipticF_strictMono hm0 hm1).injective φ

theorem ellipticK_pos {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1) : 0 < ellipticK m := by
  have hf0 : ellipticF m 0 = 0 := intervalIntegral.integral_same
  rw [ellipticK, ← hf0]
  exact ellipticF_strictMono hm0 hm1 (by positivity)

theorem jacobiAm_strictMono {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1) :
    StrictMono (jacobiAm m) := by
  intro v₁ v₂ hlt
  by_contra hle
  have hge : jacobiAm m v₂ ≤ jacobiAm m v₁ := le_of_not_gt hle
  have := (ellipticF_strictMono hm0 hm1).monotone hge
  rw [ellipticF_jacobiAm hm0 hm1, ellipticF_jacobiAm hm0 hm1] at this
  linarith

theorem jacobiAm_mem_Ioo {m v : ℝ} (hm0 : 0 < m) (hm1 : m < 1)
    (hv : v ∈ Ioo 0 (ellipticK m)) : jacobiAm m v ∈ Ioo 0 (Real.pi / 2) := by
  have h0 : jacobiAm m 0 = 0 := by
    have hf0 : ellipticF m 0 = 0 := intervalIntegral.integral_same
    conv_lhs => rw [← hf0]
    exact jacobiAm_ellipticF hm0 hm1 0
  have hK : jacobiAm m (ellipticK m) = Real.pi / 2 :=
    jacobiAm_ellipticF hm0 hm1 (Real.pi / 2)
  exact ⟨h0 ▸ jacobiAm_strictMono hm0 hm1 hv.1, hK ▸ jacobiAm_strictMono hm0 hm1 hv.2⟩

theorem jacobiAm_continuousAt {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1) (v : ℝ) :
    ContinuousAt (jacobiAm m) v := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  set φ := jacobiAm m v
  have hlt1 : ellipticF m (φ - ε / 2) < v := by
    rw [← ellipticF_jacobiAm hm0 hm1 v]
    exact ellipticF_strictMono hm0 hm1 (by linarith)
  have hlt2 : v < ellipticF m (φ + ε / 2) := by
    rw [← ellipticF_jacobiAm hm0 hm1 v]
    exact ellipticF_strictMono hm0 hm1 (by linarith)
  set δ := min (v - ellipticF m (φ - ε / 2)) (ellipticF m (φ + ε / 2) - v)
  refine ⟨δ, lt_min (by linarith) (by linarith), fun u hu => ?_⟩
  rw [Real.dist_eq] at hu ⊢
  have hu1 : ellipticF m (φ - ε / 2) < u := by
    linarith [(abs_lt.mp hu).1, min_le_left (v - ellipticF m (φ - ε / 2)) (ellipticF m (φ + ε / 2) - v)]
  have hu2 : u < ellipticF m (φ + ε / 2) := by
    linarith [(abs_lt.mp hu).2, min_le_right (v - ellipticF m (φ - ε / 2)) (ellipticF m (φ + ε / 2) - v)]
  have ha1 : φ - ε / 2 < jacobiAm m u := by
    rw [← jacobiAm_ellipticF hm0 hm1 (φ - ε / 2)]
    exact jacobiAm_strictMono hm0 hm1 hu1
  have ha2 : jacobiAm m u < φ + ε / 2 := by
    rw [← jacobiAm_ellipticF hm0 hm1 (φ + ε / 2)]
    exact jacobiAm_strictMono hm0 hm1 hu2
  rw [abs_lt]; constructor <;> linarith

theorem jacobiAm_hasDerivAt {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1) (v : ℝ) :
    HasDerivAt (jacobiAm m) (Real.sqrt (1 - m * (Real.sin (jacobiAm m v)) ^ 2)) v := by
  have hf := ellipticF_hasDerivAt hm0 hm1 (jacobiAm m v)
  have hne : (Real.sqrt (1 - m * (Real.sin (jacobiAm m v)) ^ 2))⁻¹ ≠ 0 :=
    inv_ne_zero (ne_of_gt (Real.sqrt_pos.mpr (one_sub_m_sin_sq_pos hm0 hm1 (jacobiAm m v))))
  have hinv := HasDerivAt.of_local_left_inverse (jacobiAm_continuousAt hm0 hm1 v) hf hne
    (Eventually.of_forall fun u => ellipticF_jacobiAm hm0 hm1 u)
  simpa only [inv_inv] using hinv

/-- **Complete Real Jacobi Elliptic `sn²(v | m)` Characterization on `(0, K(m))`:**
Proves `0 < sn² < 1`, `m sn² < 1`, first and second derivatives, and the defining elliptic ODE
`((sn²)')² = 4 sn² (1 - sn²) (1 - m sn²)` directly from Mathlib's `intervalIntegral`. -/
theorem jacobiSnSq_bounds_and_ode {m v : ℝ} (hm0 : 0 < m) (hm1 : m < 1)
    (hv : v ∈ Ioo 0 (ellipticK m)) :
    0 < jacobiSnSq m v ∧ jacobiSnSq m v < 1 ∧ m * jacobiSnSq m v < 1 ∧
      HasDerivAt (jacobiSnSq m) (jacobiSnSqDeriv m v) v ∧
      HasDerivAt (jacobiSnSqDeriv m)
        (2 * (1 - 2 * (1 + m) * jacobiSnSq m v + 3 * m * (jacobiSnSq m v) ^ 2)) v ∧
      (jacobiSnSqDeriv m v) ^ 2 =
        4 * jacobiSnSq m v * (1 - jacobiSnSq m v) * (1 - m * jacobiSnSq m v) := by
  have ham_mem := jacobiAm_mem_Ioo hm0 hm1 hv
  have hsin_pos : 0 < Real.sin (jacobiAm m v) :=
    Real.sin_pos_of_pos_of_lt_pi ham_mem.1 (by linarith [ham_mem.2, Real.pi_pos])
  have hcos_pos : 0 < Real.cos (jacobiAm m v) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [ham_mem.1, Real.pi_pos], ham_mem.2⟩
  have hrad_pos : 0 < 1 - m * (Real.sin (jacobiAm m v)) ^ 2 :=
    one_sub_m_sin_sq_pos hm0 hm1 (jacobiAm m v)
  have hsn2_pos : 0 < jacobiSnSq m v := sq_pos_of_pos hsin_pos
  have hsn2_lt1 : jacobiSnSq m v < 1 := by
    dsimp only [jacobiSnSq, jacobiSn]
    nlinarith [Real.sin_sq_add_cos_sq (jacobiAm m v), sq_pos_of_pos hcos_pos]
  have hmsn2_lt1 : m * jacobiSnSq m v < 1 := by nlinarith
  have hd_am := jacobiAm_hasDerivAt hm0 hm1 v
  have hd_sin : HasDerivAt (fun r => Real.sin (jacobiAm m r))
      (Real.cos (jacobiAm m v) * Real.sqrt (1 - m * (Real.sin (jacobiAm m v)) ^ 2)) v :=
    (Real.hasDerivAt_sin (jacobiAm m v)).comp v hd_am
  have hd_cos : HasDerivAt (fun r => Real.cos (jacobiAm m r))
      (-Real.sin (jacobiAm m v) * Real.sqrt (1 - m * (Real.sin (jacobiAm m v)) ^ 2)) v :=
    (Real.hasDerivAt_cos (jacobiAm m v)).comp v hd_am
  have hd_sn2 : HasDerivAt (jacobiSnSq m) (jacobiSnSqDeriv m v) v := by
    have h := hd_sin.pow 2
    refine h.congr_deriv ?_
    dsimp only [jacobiSnSqDeriv]; ring
  have hd_rad : HasDerivAt (fun r => 1 - m * (Real.sin (jacobiAm m r)) ^ 2)
      (-(m * (2 * Real.sin (jacobiAm m v) * (Real.cos (jacobiAm m v) *
        Real.sqrt (1 - m * (Real.sin (jacobiAm m v)) ^ 2))))) v := by
    refine (((hd_sin.pow 2).const_mul m).const_sub 1).congr_deriv ?_; ring
  have hd_sq := hd_rad.sqrt (ne_of_gt hrad_pos)
  have hd_sn2' : HasDerivAt (jacobiSnSqDeriv m)
      (2 * (1 - 2 * (1 + m) * jacobiSnSq m v + 3 * m * (jacobiSnSq m v) ^ 2)) v := by
    have hprod := (((hd_sin.const_mul 2).fun_mul hd_cos).fun_mul hd_sq)
    refine hprod.congr_deriv ?_
    set s := Real.sin (jacobiAm m v)
    set c := Real.cos (jacobiAm m v)
    set r := Real.sqrt (1 - m * s ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hrad_pos
    have hr2 : r ^ 2 = 1 - m * s ^ 2 := Real.sq_sqrt (le_of_lt hrad_pos)
    have hc2 : c ^ 2 = 1 - s ^ 2 := by linarith [Real.sin_sq_add_cos_sq (jacobiAm m v)]
    dsimp only [jacobiSnSq, jacobiSn]
    field_simp [ne_of_gt hr_pos]
    nlinarith [hr2, hc2]
  have hell : (jacobiSnSqDeriv m v) ^ 2 =
      4 * jacobiSnSq m v * (1 - jacobiSnSq m v) * (1 - m * jacobiSnSq m v) := by
    dsimp only [jacobiSnSqDeriv, jacobiSnSq, jacobiSn]
    have hc2 : (Real.cos (jacobiAm m v)) ^ 2 = 1 - (Real.sin (jacobiAm m v)) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (jacobiAm m v)]
    have hr2 : Real.sqrt (1 - m * (Real.sin (jacobiAm m v)) ^ 2) ^ 2 =
        1 - m * (Real.sin (jacobiAm m v)) ^ 2 := Real.sq_sqrt (le_of_lt hrad_pos)
    calc (2 * Real.sin (jacobiAm m v) * Real.cos (jacobiAm m v) *
            Real.sqrt (1 - m * (Real.sin (jacobiAm m v)) ^ 2)) ^ 2
        = 4 * (Real.sin (jacobiAm m v)) ^ 2 * (Real.cos (jacobiAm m v)) ^ 2 *
            (Real.sqrt (1 - m * (Real.sin (jacobiAm m v)) ^ 2)) ^ 2 := by ring
      _ = 4 * (Real.sin (jacobiAm m v)) ^ 2 * (1 - (Real.sin (jacobiAm m v)) ^ 2) *
            (1 - m * (Real.sin (jacobiAm m v)) ^ 2) := by rw [hc2, hr2]
  exact ⟨hsn2_pos, hsn2_lt1, hmsn2_lt1, hd_sn2, hd_sn2', hell⟩

end SplitDualSoninPolya
