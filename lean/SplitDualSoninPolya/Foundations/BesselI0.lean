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
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
import SplitDualSoninPolya.Foundations.VolterraGronwall

import SplitDualSoninPolya.Defs
/-!
# Pure-Mathlib Modified Bessel Functions `I₀`, `I₁` & Shifted Langer–`I₀` ODEs (`Foundations`)

Constructs the modified Bessel functions `I₀` and `I₁` directly from their entire power series in
pure Mathlib (zero axioms, zero `sorry`), certifies their exact ODE, and derives the exact
second-order comparison ODEs for the lower and upper Shifted Langer–`I₀` Gamow functions (Theorem 10(1)):

1. **Power-Series Construction & Positivity (`besselI0`, `besselI1`):**
   - `besselI0 x = ∑' k, (x / 2)^(2k) / (k!)^2`, `besselI0 0 = 1`, `1 ≤ besselI0 x`, `0 < besselI0 x`.
   - `besselI1 x = ∑' k, (x / 2)^(2k + 1) / (k! (k + 1)!)`, `besselI1 0 = 0`, `0 ≤ besselI1 x` (`x ≥ 0`).
2. **Exact Termwise Differentiation (`hasDerivAt_besselI0`, `hasDerivAt_mul_besselI1`,
   `hasDerivAt_besselI1`):**
   - `I₀'(x) = I₁(x)`, `(x I₁(x))' = x I₀(x)`, and for `x ≠ 0`, `I₁'(x) = I₀(x) - I₁(x) / x`.
3. **Liouville-Form Bessel ODE (`besselLiouville`, `hasDerivAt_besselLiouville`,
   `hasDerivAt_besselLiouvilleDeriv`):**
   - For `x > 0`, `w₀(x) = √x I₀(x)` satisfies `w₀''(x) = (1 - 1 / (4 x^2)) w₀(x)`.
4. **Shifted Langer–`I₀` Lower & Upper Comparison ODEs (`langerLowerFun_ode`, `langerUpperFun_ode`):**
   - `v_lo(θ) = √(Φ(θ) / c₀) I₀(Φ(θ))` satisfies
     `v_lo''(θ) = (g^2 - g^2 / (4 Φ^2) + (1 / (2 Φ) + I₁(Φ) / I₀(Φ)) g') v_lo(θ)`.
   - `v_up(θ) = S(θ)^{-1/4} √(Θ(θ)) I₀(Θ(θ))` (`Θ' = √S`) satisfies
     `v_up''(θ) = (S - S / (4 Θ^2) + 5 (S')^2 / (16 S^2) - S'' / (4 S)) v_up(θ)`.
-/

set_option autoImplicit false

open Set Filter Metric

namespace SplitDualSoninPolya

/-! ## Part 1: Power-Series Definitions, Summability & Positivity -/

lemma besselI0Term_nonneg (k : ℕ) (x : ℝ) : 0 ≤ besselI0Term k x := by
  unfold besselI0Term
  have hnum : 0 ≤ (x / 2) ^ (2 * k) := by
    rw [pow_mul]
    exact pow_nonneg (sq_nonneg _) k
  exact div_nonneg hnum (sq_nonneg _)

lemma besselI1Term_nonneg (k : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ besselI1Term k x := by
  unfold besselI1Term
  positivity

private lemma one_le_factorial_real (k : ℕ) : (1 : ℝ) ≤ (k.factorial : ℝ) := by
  exact_mod_cast Nat.factorial_pos k

lemma norm_besselI0Term_le (k : ℕ) {x R : ℝ} (hx : |x| ≤ R) :
    ‖besselI0Term k x‖ ≤ ((R / 2) ^ 2) ^ k / (k.factorial : ℝ) := by
  have hR : 0 ≤ R := le_trans (abs_nonneg x) hx
  rw [Real.norm_eq_abs, abs_of_nonneg (besselI0Term_nonneg k x)]
  unfold besselI0Term
  have hpow : (x / 2) ^ (2 * k) ≤ ((R / 2) ^ 2) ^ k := by
    rw [pow_mul]
    refine pow_le_pow_left₀ (sq_nonneg _) ?_ k
    have h1 : |x / 2| ≤ R / 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact div_le_div_of_nonneg_right hx (by norm_num)
    nlinarith [sq_abs (x / 2), abs_nonneg (x / 2)]
  have hden : (k.factorial : ℝ) ≤ (k.factorial : ℝ) ^ 2 := by
    have h1 := one_le_factorial_real k
    nlinarith
  have hfpos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  exact div_le_div₀ (by positivity) hpow hfpos hden

lemma norm_besselI1Term_le (k : ℕ) {x R : ℝ} (hx : |x| ≤ R) :
    ‖besselI1Term k x‖ ≤ (R / 2) * (((R / 2) ^ 2) ^ k / (k.factorial : ℝ)) := by
  have hR : 0 ≤ R := le_trans (abs_nonneg x) hx
  rw [Real.norm_eq_abs]
  unfold besselI1Term
  have hfpos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hf1pos : (0 : ℝ) < ((k + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (k + 1)
  rw [abs_div, abs_of_pos (mul_pos hfpos hf1pos), abs_pow]
  have h1 : |x / 2| ≤ R / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact div_le_div_of_nonneg_right hx (by norm_num)
  have hpow : |x / 2| ^ (2 * k + 1) ≤ (R / 2) * ((R / 2) ^ 2) ^ k := by
    calc |x / 2| ^ (2 * k + 1)
        ≤ (R / 2) ^ (2 * k + 1) := pow_le_pow_left₀ (abs_nonneg _) h1 (2 * k + 1)
      _ = (R / 2) ^ (2 * k) * (R / 2) := pow_succ _ _
      _ = (R / 2) * ((R / 2) ^ 2) ^ k := by rw [pow_mul, mul_comm]
  have hden : (k.factorial : ℝ) ≤ (k.factorial : ℝ) * ((k + 1).factorial : ℝ) := by
    have hge1 := one_le_factorial_real (k + 1)
    nlinarith
  have hdiv : |x / 2| ^ (2 * k + 1) / ((k.factorial : ℝ) * ((k + 1).factorial : ℝ)) ≤
      ((R / 2) * ((R / 2) ^ 2) ^ k) / (k.factorial : ℝ) :=
    div_le_div₀ (by positivity) hpow hfpos hden
  simpa [mul_div_assoc] using hdiv

lemma summable_besselI0Term (x : ℝ) : Summable (fun k => besselI0Term k x) :=
  Summable.of_norm_bounded (Real.summable_pow_div_factorial ((|x| / 2) ^ 2))
    (fun k => norm_besselI0Term_le k le_rfl)

lemma summable_besselI1Term (x : ℝ) : Summable (fun k => besselI1Term k x) :=
  Summable.of_norm_bounded
    ((Real.summable_pow_div_factorial ((|x| / 2) ^ 2)).mul_left (|x| / 2))
    (fun k => norm_besselI1Term_le k le_rfl)

theorem besselI0_zero : besselI0 0 = 1 := by
  unfold besselI0
  rw [tsum_eq_single 0]
  · simp [besselI0Term]
  · intro k hk
    unfold besselI0Term
    have h2k : 2 * k ≠ 0 := by omega
    simp [zero_pow h2k]

theorem besselI1_zero : besselI1 0 = 0 := by
  unfold besselI1
  have h0 : (fun k => besselI1Term k 0) = fun _ => 0 := by
    funext k
    unfold besselI1Term
    simp [zero_pow (Nat.succ_ne_zero (2 * k))]
  rw [h0, tsum_zero]

theorem besselI0_ge_one (x : ℝ) : 1 ≤ besselI0 x := by
  unfold besselI0
  have h0 : besselI0Term 0 x = 1 := by simp [besselI0Term]
  rw [← h0]
  exact (summable_besselI0Term x).le_tsum 0 (fun k _ => besselI0Term_nonneg k x)

theorem besselI0_pos (x : ℝ) : 0 < besselI0 x :=
  lt_of_lt_of_le zero_lt_one (besselI0_ge_one x)

theorem besselI1_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ besselI1 x :=
  tsum_nonneg (fun k => besselI1Term_nonneg k hx)

theorem besselI1_pos {x : ℝ} (hx : 0 < x) : 0 < besselI1 x := by
  unfold besselI1
  have h0 : 0 < besselI1Term 0 x := by unfold besselI1Term; positivity
  exact lt_of_lt_of_le h0
    ((summable_besselI1Term x).le_tsum 0 (fun k _ => besselI1Term_nonneg k (le_of_lt hx)))

/-! ## Part 2: Termwise Differentiation & Exact Modified Bessel ODE -/

private lemma hasDerivAt_besselI0Term (k : ℕ) (x : ℝ) :
    HasDerivAt (besselI0Term k) (if k = 0 then 0 else besselI1Term (k - 1) x) x := by
  cases k with
  | zero =>
    have hconst : besselI0Term 0 = fun _ => (1 : ℝ) := by
      funext y; simp [besselI0Term]
    rw [hconst]
    simpa using hasDerivAt_const x (1 : ℝ)
  | succ n =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hhalf : HasDerivAt (fun y : ℝ => y / 2) (1 / 2) x := by
      simpa using (hasDerivAt_id' x).div_const 2
    have hpow := hhalf.pow (2 * (n + 1))
    have hdiv := hpow.div_const (((n + 1).factorial : ℝ) ^ 2)
    refine hdiv.congr_deriv ?_
    unfold besselI1Term
    have hfac : ((n + 1).factorial : ℝ) = ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ n
    have hfac_ne : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    have hn1_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hexp : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
    rw [hexp, hfac]
    push_cast
    field_simp [hfac_ne, hn1_ne]

/-- **Exact First Derivative of `I₀`:** `HasDerivAt besselI0 (besselI1 x) x` for all `x : ℝ`. -/
theorem hasDerivAt_besselI0 (x : ℝ) : HasDerivAt besselI0 (besselI1 x) x := by
  let R : ℝ := |x| + 1
  have hR_pos : 0 < R := by positivity
  let u : ℕ → ℝ := fun k =>
    if k = 0 then 0 else (R / 2) * (((R / 2) ^ 2) ^ (k - 1) / (((k - 1).factorial : ℝ)))
  have hu : Summable u := by
    have h1 : Summable (fun n : ℕ => (R / 2) * (((R / 2) ^ 2) ^ n / (n.factorial : ℝ))) :=
      (Real.summable_pow_div_factorial ((R / 2) ^ 2)).mul_left (R / 2)
    rw [← summable_nat_add_iff 1]
    simpa [u] using h1
  have hball_open : IsOpen (ball (0 : ℝ) R) := isOpen_ball
  have hball_conn : IsPreconnected (ball (0 : ℝ) R) := (convex_ball (0 : ℝ) R).isPreconnected
  have hx_mem : x ∈ ball (0 : ℝ) R := by
    simp only [mem_ball, dist_zero_right, Real.norm_eq_abs, R]; linarith
  have h0_mem : (0 : ℝ) ∈ ball (0 : ℝ) R := mem_ball_self hR_pos
  have hbound : ∀ k y, y ∈ ball (0 : ℝ) R →
      ‖(if k = 0 then 0 else besselI1Term (k - 1) y)‖ ≤ u k := by
    intro k y hy
    have hyR : |y| ≤ R := by
      simp only [mem_ball, dist_zero_right, Real.norm_eq_abs] at hy
      exact le_of_lt hy
    cases k with
    | zero => simp [u]
    | succ n =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, u]
      exact norm_besselI1Term_le n hyR
  have hd := hasDerivAt_tsum_of_isPreconnected hu hball_open hball_conn
    (fun k y _ => hasDerivAt_besselI0Term k y) hbound h0_mem (summable_besselI0Term 0) hx_mem
  refine hd.congr_deriv ?_
  have hshift : (∑' k : ℕ, if k = 0 then 0 else besselI1Term (k - 1) x) =
      ∑' n : ℕ, besselI1Term n x := by
    have hsum : Summable (fun k : ℕ => if k = 0 then 0 else besselI1Term (k - 1) x) := by
      rw [← summable_nat_add_iff 1]
      simpa using summable_besselI1Term x
    rw [hsum.tsum_eq_zero_add]
    simp
  exact hshift

private lemma hasDerivAt_mul_besselI1Term (k : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => y * besselI1Term k y) (x * besselI0Term k x) x := by
  have heq : (fun y : ℝ => y * besselI1Term k y) =
      fun y => (2 * (y / 2) ^ (2 * k + 2)) / ((k.factorial : ℝ) * ((k + 1).factorial : ℝ)) := by
    funext y
    unfold besselI1Term
    have hp : (y / 2) ^ (2 * k + 2) = (y / 2) ^ (2 * k + 1) * (y / 2) := pow_succ _ _
    rw [hp]; ring
  rw [heq]
  have hhalf : HasDerivAt (fun y : ℝ => y / 2) (1 / 2) x := by
    simpa using (hasDerivAt_id' x).div_const 2
  have hd := ((hhalf.pow (2 * k + 2)).const_mul 2).div_const
    ((k.factorial : ℝ) * ((k + 1).factorial : ℝ))
  refine hd.congr_deriv ?_
  unfold besselI0Term
  have hfac : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_succ k
  have hfac_ne : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hp : (x / 2) ^ (2 * k + 1) = (x / 2) ^ (2 * k) * (x / 2) := pow_succ _ _
  rw [show 2 * k + 2 - 1 = 2 * k + 1 by omega, hp, hfac]
  push_cast
  field_simp [hfac_ne, hk1_ne]

/-- **Exact Modified Bessel Identity:** `(x I₁(x))' = x I₀(x)` for all `x : ℝ`. -/
theorem hasDerivAt_mul_besselI1 (x : ℝ) :
    HasDerivAt (fun y : ℝ => y * besselI1 y) (x * besselI0 x) x := by
  let R : ℝ := |x| + 1
  have hR_pos : 0 < R := by positivity
  let u : ℕ → ℝ := fun k => R * (((R / 2) ^ 2) ^ k / (k.factorial : ℝ))
  have hu : Summable u := (Real.summable_pow_div_factorial ((R / 2) ^ 2)).mul_left R
  have hball_open : IsOpen (ball (0 : ℝ) R) := isOpen_ball
  have hball_conn : IsPreconnected (ball (0 : ℝ) R) := (convex_ball (0 : ℝ) R).isPreconnected
  have hx_mem : x ∈ ball (0 : ℝ) R := by
    simp only [mem_ball, dist_zero_right, Real.norm_eq_abs, R]; linarith
  have h0_mem : (0 : ℝ) ∈ ball (0 : ℝ) R := mem_ball_self hR_pos
  have hbound : ∀ k y, y ∈ ball (0 : ℝ) R → ‖y * besselI0Term k y‖ ≤ u k := by
    intro k y hy
    have hyR : |y| ≤ R := by
      simp only [mem_ball, dist_zero_right, Real.norm_eq_abs] at hy
      exact le_of_lt hy
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul hyR (norm_besselI0Term_le k hyR) (norm_nonneg _) (le_of_lt hR_pos)
  have h0_sum : Summable (fun k => (0 : ℝ) * besselI1Term k 0) := by simp
  have hd := hasDerivAt_tsum_of_isPreconnected hu hball_open hball_conn
    (fun k y _ => hasDerivAt_mul_besselI1Term k y) hbound h0_mem h0_sum hx_mem
  have hfun : (fun y : ℝ => ∑' k : ℕ, y * besselI1Term k y) = fun y => y * besselI1 y := by
    funext y
    exact tsum_mul_left
  rw [hfun] at hd
  refine hd.congr_deriv ?_
  exact tsum_mul_left

/-- **Exact Derivative of `I₁` away from `0`:** `I₁'(x) = I₀(x) - I₁(x) / x` for `x ≠ 0`. -/
theorem hasDerivAt_besselI1 {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt besselI1 (besselI0 x - besselI1 x / x) x := by
  have hdiv := (hasDerivAt_mul_besselI1 x).fun_div (hasDerivAt_id' x) hx
  have hev : (fun y : ℝ => y * besselI1 y / y) =ᶠ[nhds x] besselI1 := by
    filter_upwards [eventually_ne_nhds hx] with y hy
    exact mul_div_cancel_left₀ (besselI1 y) hy
  refine (hdiv.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  field_simp [hx]

/-! ## Part 3: Liouville-Form Bessel ODE & Shifted Langer–`I₀` Comparison ODEs -/

/-- Liouville-transformed modified Bessel function `w₀(x) = √x I₀(x)`. -/
noncomputable def besselLiouville (x : ℝ) : ℝ :=
  Real.sqrt x * besselI0 x

/-- First derivative of `w₀(x) = √x I₀(x)` for `x > 0`:
`w₀'(x) = (1 / (2 √x)) I₀(x) + √x I₁(x)`. -/
noncomputable def besselLiouvilleDeriv (x : ℝ) : ℝ :=
  1 / (2 * Real.sqrt x) * besselI0 x + Real.sqrt x * besselI1 x

lemma besselLiouville_pos {x : ℝ} (hx : 0 < x) : 0 < besselLiouville x :=
  mul_pos (Real.sqrt_pos.mpr hx) (besselI0_pos x)

lemma besselLiouvilleDeriv_eq_logDeriv {x : ℝ} (hx : 0 < x) :
    besselLiouvilleDeriv x = (1 / (2 * x) + besselI1 x / besselI0 x) * besselLiouville x := by
  have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hsq_sq : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt (le_of_lt hx)
  have hI0_pos : 0 < besselI0 x := besselI0_pos x
  unfold besselLiouvilleDeriv besselLiouville
  field_simp [ne_of_gt hx, ne_of_gt hsq_pos, ne_of_gt hI0_pos]
  rw [hsq_sq]
  ring

theorem hasDerivAt_besselLiouville {x : ℝ} (hx : 0 < x) :
    HasDerivAt besselLiouville (besselLiouvilleDeriv x) x := by
  have h1 : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt x)) x :=
    (hasDerivAt_id' x).sqrt (ne_of_gt hx)
  exact (h1.fun_mul (hasDerivAt_besselI0 x)).congr_deriv rfl

/-- **Exact Liouville-Form Bessel `I₀` Second-Order ODE:**
For all `x > 0`, `w₀(x) = √x I₀(x)` satisfies `w₀''(x) = (1 - 1 / (4 x^2)) w₀(x)`. -/
theorem hasDerivAt_besselLiouvilleDeriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt besselLiouvilleDeriv ((1 - 1 / (4 * x ^ 2)) * besselLiouville x) x := by
  have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hsq_sq : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt (le_of_lt hx)
  have hsq_d : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt x)) x :=
    (hasDerivAt_id' x).sqrt (ne_of_gt hx)
  have hcoef_d : HasDerivAt (fun y => 1 / (2 * Real.sqrt y))
      (-(2 * (1 / (2 * Real.sqrt x))) / (2 * Real.sqrt x) ^ 2) x := by
    have h2 : HasDerivAt (fun y => 2 * Real.sqrt y) (2 * (1 / (2 * Real.sqrt x))) x :=
      hsq_d.const_mul 2
    simpa using (hasDerivAt_const x (1 : ℝ)).fun_div h2 (by positivity)
  have ht1 := hcoef_d.fun_mul (hasDerivAt_besselI0 x)
  have ht2 := hsq_d.fun_mul (hasDerivAt_besselI1 (ne_of_gt hx))
  refine (ht1.fun_add ht2).congr_deriv ?_
  unfold besselLiouville
  have hsq4 : Real.sqrt x ^ 4 = x ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq_sq]
  field_simp [ne_of_gt hx, ne_of_gt hsq_pos]
  ring_nf
  rw [hsq4, hsq_sq]
  ring

/-- **Lower Shifted Langer–`I₀` Comparison Function (Theorem 10, Proposition 9):**
`v_lo(θ) = (√c₀)⁻¹ * √(Φ θ) * I₀(Φ θ) = √(Φ θ / c₀) * I₀(Φ θ)`. -/
noncomputable def langerLowerFun (Φ : ℝ → ℝ) (c₀ θ : ℝ) : ℝ :=
  (Real.sqrt c₀)⁻¹ * besselLiouville (Φ θ)

lemma langerLowerFun_pos {Φ : ℝ → ℝ} {c₀ θ : ℝ} (hc₀ : 0 < c₀) (hΦ : 0 < Φ θ) :
    0 < langerLowerFun Φ c₀ θ :=
  mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr hc₀)) (besselLiouville_pos hΦ)

/-- **Exact Second-Order ODE for the Lower Shifted Langer–`I₀` Comparison Function:**
Whenever `Φ'(θ) = g(θ)` and `g` has derivative `g'` at `θ` (`c₀ > 0`, `Φ(θ) > 0`),
`v_lo(θ) = √(Φ(θ)/c₀) I₀(Φ(θ))` satisfies:
`v_lo''(θ) = (g(θ)^2 - g(θ)^2 / (4 Φ(θ)^2) + (1 / (2 Φ(θ)) + I₁(Φ(θ)) / I₀(Φ(θ))) * g') * v_lo(θ)`. -/
theorem langerLowerFun_ode {Φ g : ℝ → ℝ} {c₀ g' θ : ℝ}
    (hΦ_pos : 0 < Φ θ)
    (hΦ : HasDerivAt Φ (g θ) θ)
    (hg : HasDerivAt g g' θ) :
    let v : ℝ → ℝ := langerLowerFun Φ c₀
    let v' : ℝ → ℝ := fun s => (Real.sqrt c₀)⁻¹ * besselLiouvilleDeriv (Φ s) * g s
    HasDerivAt v (v' θ) θ ∧
      HasDerivAt v'
        ((g θ ^ 2 - g θ ^ 2 / (4 * Φ θ ^ 2) +
            (1 / (2 * Φ θ) + besselI1 (Φ θ) / besselI0 (Φ θ)) * g') * v θ) θ := by
  intro v v'
  have hv_d : HasDerivAt v (v' θ) θ := by
    have hcomp := (hasDerivAt_besselLiouville hΦ_pos).comp θ hΦ
    refine (hcomp.const_mul (Real.sqrt c₀)⁻¹).congr_deriv ?_
    dsimp only [v']; ring
  have hv'_d : HasDerivAt v'
      ((g θ ^ 2 - g θ ^ 2 / (4 * Φ θ ^ 2) +
          (1 / (2 * Φ θ) + besselI1 (Φ θ) / besselI0 (Φ θ)) * g') * v θ) θ := by
    have hcomp := (hasDerivAt_besselLiouvilleDeriv hΦ_pos).comp θ hΦ
    have hprod := (hcomp.const_mul (Real.sqrt c₀)⁻¹).fun_mul hg
    refine hprod.congr_deriv ?_
    simp only [Function.comp_apply]
    rw [besselLiouvilleDeriv_eq_logDeriv hΦ_pos]
    dsimp only [v, langerLowerFun]
    ring
  exact ⟨hv_d, hv'_d⟩

/-- **Upper Shifted Langer–`I₀` Comparison Function (Theorem 10, Proposition 9):**
`v_up(θ) = S(θ)^{-1/4} * √(Θ(θ)) * I₀(Θ(θ)) = √(Θ(θ) / √(S(θ))) * I₀(Θ(θ))`. -/
noncomputable def langerUpperFun (Θ S : ℝ → ℝ) (θ : ℝ) : ℝ :=
  lgAmp S θ * besselLiouville (Θ θ)

lemma langerUpperFun_pos {Θ S : ℝ → ℝ} {θ : ℝ} (hS : 0 < S θ) (hΘ : 0 < Θ θ) :
    0 < langerUpperFun Θ S θ := by
  unfold langerUpperFun lgAmp
  exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hS))) (besselLiouville_pos hΘ)

/-- **Exact Second-Order ODE for the Upper Shifted Langer–`I₀` Comparison Function:**
Whenever `S > 0` is `C²` (`S'`, `S''`) and `Θ'(θ) = √(S(θ))` (`Θ(θ) > 0`), the exact
Liouville–Green cancellation eliminates the `w₀'(Θ)` cross-term identically, yielding:
`v_up''(θ) = (S - S / (4 Θ^2) + 5 (S')^2 / (16 S^2) - S'' / (4 S)) * v_up(θ)`. -/
theorem langerUpperFun_ode {Θ S S' : ℝ → ℝ} {s'' θ : ℝ}
    (hS_pos : 0 < S θ) (hΘ_pos : 0 < Θ θ)
    (hS : HasDerivAt S (S' θ) θ)
    (hS' : HasDerivAt S' s'' θ)
    (hΘ : HasDerivAt Θ (Real.sqrt (S θ)) θ) :
    let v : ℝ → ℝ := langerUpperFun Θ S
    let v' : ℝ → ℝ := fun t =>
      (-(S' t / (4 * S t)) * besselLiouville (Θ t) +
        Real.sqrt (S t) * besselLiouvilleDeriv (Θ t)) * lgAmp S t
    HasDerivAt v (v' θ) θ ∧
      HasDerivAt v'
        ((S θ - S θ / (4 * Θ θ ^ 2) + 5 * S' θ ^ 2 / (16 * S θ ^ 2) - s'' / (4 * S θ)) * v θ) θ := by
  intro v v'
  have hsq_pos : 0 < Real.sqrt (S θ) := Real.sqrt_pos.mpr hS_pos
  have hsq_sq : (Real.sqrt (S θ)) ^ 2 = S θ := Real.sq_sqrt (le_of_lt hS_pos)
  have hA_d := hasDerivAt_lgAmp hS_pos hS
  have hw_d := (hasDerivAt_besselLiouville hΘ_pos).comp θ hΘ
  have hw'_d := (hasDerivAt_besselLiouvilleDeriv hΘ_pos).comp θ hΘ
  have hv_d : HasDerivAt v (v' θ) θ := by
    refine (hA_d.fun_mul hw_d).congr_deriv ?_
    simp only [Function.comp_apply]
    dsimp only [v']; ring
  have h4S_d : HasDerivAt (fun t => 4 * S t) (4 * S' θ) θ := hS.const_mul 4
  have ht1 := ((hS'.fun_div h4S_d (by positivity)).neg).fun_mul hw_d
  have ht2 := (hS.sqrt (ne_of_gt hS_pos)).fun_mul hw'_d
  have hv'_d : HasDerivAt v'
      ((S θ - S θ / (4 * Θ θ ^ 2) + 5 * S' θ ^ 2 / (16 * S θ ^ 2) - s'' / (4 * S θ)) * v θ) θ := by
    refine ((ht1.fun_add ht2).fun_mul hA_d).congr_deriv ?_
    simp only [Function.comp_apply, Pi.neg_apply]
    dsimp only [v, langerUpperFun]
    have hsq_cube : Real.sqrt (S θ) ^ 3 = S θ * Real.sqrt (S θ) := by
      rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, hsq_sq]
    field_simp [ne_of_gt hS_pos, ne_of_gt hsq_pos, ne_of_gt hΘ_pos]
    ring_nf
    rw [hsq_cube, hsq_sq]
    ring
  exact ⟨hv_d, hv'_d⟩

/-! ## Concrete Non-Vacuity Witness -/

/-- **Concrete Non-Vacuity Witness (`BesselI0`):**
Certifies `I₀(0) = 1`, `I₀(1) ≥ 1`, `I₁(1) > 0`, and the exact Liouville-form Bessel ODE
`w₀''(1) = (3 / 4) w₀(1)` for `w₀(x) = √x I₀(x)`. -/
example :
    besselI0 0 = 1 ∧ 1 ≤ besselI0 1 ∧ 0 < besselI1 1 ∧
      HasDerivAt besselLiouvilleDeriv ((3 / 4 : ℝ) * besselLiouville 1) 1 := by
  refine ⟨besselI0_zero, besselI0_ge_one 1, besselI1_pos zero_lt_one, ?_⟩
  refine (hasDerivAt_besselLiouvilleDeriv (x := 1) zero_lt_one).congr_deriv ?_
  ring

end SplitDualSoninPolya
