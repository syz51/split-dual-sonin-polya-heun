/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Solution

/-!
# Headline Five-Minute Referee Showcase (`Headline.lean`)

Five self-contained headline theorems stated **directly in raw Mathlib primitives**
(`ContDiffOn`, `derivWithin`, `HasDerivAt`, `Matrix.PosDef`, `Matrix.PosSemidef`,
`Matrix.det`, `Real.sqrt`, `Real.exp`, `Real.cosh`, `Real.sinh`, `Filter.Tendsto`)
with zero custom wrapper definitions in the statements, so any external auditor can verify
the paper's flagship theorems in five minutes without even opening `Defs.lean`.
-/

set_option autoImplicit false

open scoped Matrix ComplexOrder
open Set Filter Topology

namespace SplitDualSoninPolya.Headline

/-- **Headline Theorem 1 (Uniform 1D Prolate Spheroidal Wave Function Exterior Decay `2.116 / t`):**
For any `c ≥ 2`, `0 ≤ χ ≤ c^2`, and any `C²([1, ∞))` solution `ψ` of the prolate spheroidal ODE
`(t^2 - 1) ψ'' + 2 t ψ' + (c^2 t^2 - χ) ψ = 0` on `[1, ∞)`, every `t ≥ 2` obeys
`|ψ(t)| ≤ (2.116 / t) |ψ(1)|` and `|ψ(t)| ≤ 2 (1 + 2/(3 c)) exp(25/(243 c)) / t · |ψ(1)|`. -/
theorem elementary_pswf_exterior_decay {c χ t : ℝ} {ψ : ℝ → ℝ}
    (hc : 2 ≤ c) (hχ0 : 0 ≤ χ) (hχ1 : χ ≤ c ^ 2) (ht : 2 ≤ t)
    (hψ_c2 : ContDiffOn ℝ 2 ψ (Set.Ici (1 : ℝ)))
    (hode : ∀ x ∈ Set.Ici (1 : ℝ),
      (x ^ 2 - 1) * derivWithin (derivWithin ψ (Set.Ici 1)) (Set.Ici 1) x +
        2 * x * derivWithin ψ (Set.Ici 1) x + (c ^ 2 * x ^ 2 - χ) * ψ x = 0) :
    |ψ t| ≤ (2116 : ℝ) / 1000 / t * |ψ 1| ∧
      |ψ t| ≤ 2 * (1 + 2 / (3 * c)) * Real.exp (25 / (243 * c)) / t * |ψ 1| := by
  have hc_pos : 0 < c := by linarith
  have hc2_pos : 0 < c ^ 2 := sq_pos_of_pos hc_pos
  set s : ℝ := χ / c ^ 2
  have hs0 : 0 ≤ s := div_nonneg hχ0 (le_of_lt hc2_pos)
  have hs1 : s ≤ 1 := (div_le_one hc2_pos).mpr hχ1
  have hsol : SolvesConfluentHeunODE c (c ^ 2 * s) 0 0 ψ := by
    refine ⟨hψ_c2, fun x hx => ?_⟩
    have hq : heunQ c (c ^ 2 * s) 0 0 x = c ^ 2 * x ^ 2 - χ := by
      unfold heunQ
      have hcs : c ^ 2 * s = χ := mul_div_cancel₀ χ (ne_of_gt hc2_pos)
      rw [hcs]; ring
    rw [hq]; exact hode x hx
  exact ⟨(dual_sonin_polya_exterior_decay_c2 hc_pos hs0 hs1 (by linarith) hsol).2 hc ht,
         lg_exterior_decay_c2 hc_pos hs0 hs1 ht hsol⟩

/-- **Headline Theorem 2 (Confluent Heun Turning-Point Universal Ceilings: Simple `O(c^{-1/2})` & Double `O(c^{-1/3})`):**
For any `c ≥ 2`, `γ ≤ 0`, `κ ≥ 0` with `σ = 1 - (-γ)/(2 c^2) - κ/c^2 ≥ 0`, critical turning point
`χ = c^2 + γ + κ`, and any `C²([1, ∞))` solution `ψ` of `((t^2 - 1) ψ')' + (c^2 t^2 + γ t - χ + κ / t^2) ψ = 0`:
for every `t > 1`, `|ψ(t)| ≤ 3 c^{-1/3} / √(t^2 - 1) · |ψ(1)|`, and whenever `σ > 0`,
`|ψ(t)| ≤ (2 / √(σ c)) / √(t^2 - 1) · |ψ(1)|`. -/
theorem elementary_confluent_heun_tp_ceilings {c γ κ t : ℝ} {ψ : ℝ → ℝ}
    (hc : 2 ≤ c) (hγ : γ ≤ 0) (hκ : 0 ≤ κ)
    (hσ : 0 ≤ 1 - (-γ) / (2 * c ^ 2) - κ / c ^ 2) (ht : 1 < t)
    (hψ_c2 : ContDiffOn ℝ 2 ψ (Set.Ici (1 : ℝ)))
    (hode : ∀ x ∈ Set.Ici (1 : ℝ),
      (x ^ 2 - 1) * derivWithin (derivWithin ψ (Set.Ici 1)) (Set.Ici 1) x +
        2 * x * derivWithin ψ (Set.Ici 1) x +
        (c ^ 2 * x ^ 2 + γ * x - (c ^ 2 + γ + κ) + κ / x ^ 2) * ψ x = 0) :
    |ψ t| ≤ 3 * c ^ (-(1 : ℝ) / 3) / Real.sqrt (t ^ 2 - 1) * |ψ 1| ∧
      (0 < 1 - (-γ) / (2 * c ^ 2) - κ / c ^ 2 →
        |ψ t| ≤ (2 / Real.sqrt ((1 - (-γ) / (2 * c ^ 2) - κ / c ^ 2) * c)) /
          Real.sqrt (t ^ 2 - 1) * |ψ 1|) := by
  have hσ_eq : heunSigma c γ κ = 1 - (-γ) / (2 * c ^ 2) - κ / c ^ 2 := by
    unfold heunSigma
    rw [max_eq_left (by linarith : 0 ≤ -γ), max_eq_left hκ]
  have hΔ : heunDelta c (c ^ 2 + γ + κ) γ κ = 0 := by unfold heunDelta; ring
  have hsol : SolvesConfluentHeunODE c (c ^ 2 + γ + κ) γ κ ψ := ⟨hψ_c2, hode⟩
  have h := heun_tp_ceilings_c2 hc hΔ hγ hκ (by rwa [hσ_eq]) ht hsol
  rwa [hσ_eq] at h

/-- **Headline Theorem 3 (Closed-Form Slepian Gamow Tunneling Phase Bounds on Literal `intervalIntegral`):**
For every `c > 0`, `t_* > 1`, `θ_* > 0` with `cosh θ_* = t_*`, the genuine Lebesgue interval integral
`∫ θ in 0..θ_*, c √(t_*^2 - cosh^2 θ)` satisfies:
`(π / 4) c √(t_*^2 - 1) θ_* ≤ ∫ θ in 0..θ_*, c √(t_*^2 - cosh^2 θ) ≤ (π / 2) c (t_*^2 - 1) / (√t_* + 1)`. -/
theorem elementary_slepian_gamow_phase_bounds {c ts θs : ℝ}
    (hc : 0 < c) (hts : 1 < ts) (hθs : 0 < θs) (hch : Real.cosh θs = ts) :
    (Real.pi / 4) * c * Real.sqrt (ts ^ 2 - 1) * θs ≤
      (∫ θ in (0 : ℝ)..θs, c * Real.sqrt (ts ^ 2 - (Real.cosh θ) ^ 2)) ∧
    (∫ θ in (0 : ℝ)..θs, c * Real.sqrt (ts ^ 2 - (Real.cosh θ) ^ 2)) ≤
      (Real.pi / 2) * c * (ts ^ 2 - 1) / (Real.sqrt ts + 1) :=
  slepian_phase_closed_form_bounds hc hts hθs hch

/-- **Headline Theorem 4 (Commutativity-Free Matrix Canonical Determinant Split-DSP):**
For ANY `m × m` canonical Hamiltonian system `J y' = -(H₋ + H₊) y` (`Jᴴ = -J`) on `[t₀, t]` with
Hermitian `H₋, H₊`, `H₋' ⪯ 0 ⪯ H₊'`, `H₋ ⪰ Λ₋`, and `H₊ + Λ₋ ≻ 0` (ZERO commutativity!):
`(det(H₊(t₀) + Λ₋).re / det(H₊(t) + Λ₋).re) Re(y(t)ᴴ (H₋(t) + H₊(t)) y(t)) ≤ Re(y(t₀)ᴴ (H₋(t₀) + H₊(t₀)) y(t₀))`. -/
theorem elementary_matrix_canonical_det_sdsp
    {m : Type*} [Fintype m] [DecidableEq m]
    (J Λm : Matrix m m ℂ) (hJ : Jᴴ = -J)
    (Hm Hp Hm' Hp' : ℝ → Matrix m m ℂ) (y y' : ℝ → m → ℂ)
    (t₀ t : ℝ) (ht₀_le : t₀ ≤ t)
    (hHm_h : ∀ s ∈ Icc t₀ t, (Hm s).IsHermitian)
    (hHp_h : ∀ s ∈ Icc t₀ t, (Hp s).IsHermitian)
    (hGp_pd : ∀ s ∈ Icc t₀ t, (Hp s + Λm).PosDef)
    (hHm_d : ∀ s ∈ Icc t₀ t, ∀ i j, HasDerivAt (fun u => Hm u i j) (Hm' s i j) s)
    (hHp_d : ∀ s ∈ Icc t₀ t, ∀ i j, HasDerivAt (fun u => Hp u i j) (Hp' s i j) s)
    (hy_d : ∀ s ∈ Icc t₀ t, ∀ i, HasDerivAt (fun u => y u i) (y' s i) s)
    (hode : ∀ s ∈ Icc t₀ t, J *ᵥ y' s = -((Hm s + Hp s) *ᵥ y s))
    (hHm'_le : ∀ s ∈ Icc t₀ t, (-(Hm' s)).PosSemidef)
    (hHp'_ge : ∀ s ∈ Icc t₀ t, (Hp' s).PosSemidef)
    (hHm_ge : ∀ s ∈ Icc t₀ t, (Hm s - Λm).PosSemidef) :
    (((Hp t₀ + Λm).det).re / ((Hp t + Λm).det).re) * (star (y t) ⬝ᵥ (Hm t + Hp t) *ᵥ y t).re ≤
      (star (y t₀) ⬝ᵥ (Hm t₀ + Hp t₀) *ᵥ y t₀).re :=
  matrix_sdsp_determinant_monotonicity_unconditional J Λm hJ Hm Hp Hm' Hp' y y' t₀ t ht₀_le
    hHm_h hHp_h hGp_pd hHm_d hHp_d hy_d hode hHm'_le hHp'_ge hHm_ge

/-- **Headline Theorem 5 (Commutativity-Free Matrix Schrödinger Jost Scattering Bounds):**
For ANY `C²([x₀, ∞))` solution `w` of `-w'' + (V_att + V_rep) w = k² w` (`k > 0`) with
`V_att ⪯ 0`, `V_att' ⪰ 0`, `V_rep' ⪯ 0`, `k² I - V_rep ≻ 0` (ZERO commutativity!),
decaying potentials `V_att(s) → 0`, `V_rep(s) → 0`, and textbook Jost vector asymptotics
`w(s) - exp(i k s) v → 0`, `w'(s) - i k exp(i k s) v → 0` as `s → +∞`, every `x ≥ x₀` obeys
`‖w(x)‖² ≤ 2 k^{2n} / (det(k² I - V_rep(x))).re · ‖v‖²`. -/
theorem elementary_matrix_schrodinger_jost_det_bound
    {n : Type*} [Fintype n] [DecidableEq n]
    {Vatt Vatt' Vrep Vrep' : ℝ → Matrix n n ℂ} {w w' : ℝ → n → ℂ} {v : n → ℂ} {k x₀ x : ℝ}
    (hk : 0 < k) (hx : x₀ ≤ x)
    (hVatt_neg : ∀ s ∈ Set.Ici x₀, (-(Vatt s)).PosSemidef)
    (hVatt'_ge : ∀ s ∈ Set.Ici x₀, (Vatt' s).PosSemidef)
    (hVrep'_le : ∀ s ∈ Set.Ici x₀, (-(Vrep' s)).PosSemidef)
    (hGrep_pd : ∀ s ∈ Set.Ici x₀, ((k ^ 2) • (1 : Matrix n n ℂ) - Vrep s).PosDef)
    (hVatt_d : ∀ s ∈ Set.Ici x₀, ∀ i j, HasDerivAt (fun u => Vatt u i j) (Vatt' s i j) s)
    (hVrep_d : ∀ s ∈ Set.Ici x₀, ∀ i j, HasDerivAt (fun u => Vrep u i j) (Vrep' s i j) s)
    (hVatt_lim : ∀ i j : n, Tendsto (fun s : ℝ => Vatt s i j) atTop (𝓝 0))
    (hVrep_lim : ∀ i j : n, Tendsto (fun s : ℝ => Vrep s i j) atTop (𝓝 0))
    (hw_d : ∀ s ∈ Set.Ici x₀, ∀ i, HasDerivAt (fun u => w u i) (w' s i) s)
    (hw'_d : ∀ s ∈ Set.Ici x₀, ∀ i,
      HasDerivAt (fun u => w' u i)
        ((-(((k ^ 2) • (1 : Matrix n n ℂ) - Vatt s - Vrep s) *ᵥ w s)) i) s)
    (hw_jost : ∀ i : n, Tendsto (fun s : ℝ =>
      w s i - Complex.exp (Complex.I * (k : ℂ) * (s : ℂ)) * v i) atTop (𝓝 0))
    (hw'_jost : ∀ i : n, Tendsto (fun s : ℝ =>
      w' s i - Complex.I * (k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (s : ℂ)) * v i)
      atTop (𝓝 0)) :
    (star (w x) ⬝ᵥ (1 : Matrix n n ℂ) *ᵥ w x).re ≤
      2 * k ^ (2 * Fintype.card n) / ((((k ^ 2) • (1 : Matrix n n ℂ) - Vrep x).det).re) *
        (star v ⬝ᵥ (1 : Matrix n n ℂ) *ᵥ v).re :=
  matrix_schrodinger_jost_det_bound_c2 hk hx hVatt_neg hVatt'_ge hVrep'_le hGrep_pd
    hVatt_d hVrep_d hVatt_lim hVrep_lim hw_d hw'_d hw_jost hw'_jost

end SplitDualSoninPolya.Headline
