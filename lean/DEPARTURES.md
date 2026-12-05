# Paper-vs.-Lean Departures and Modeling Notes

This document logs every subtle difference in notation, quantifier formulation, or mathematical encoding between the manuscript [`paper/split-dual-sonin-polya-heun.pdf`](../paper/split-dual-sonin-polya-heun.pdf) and the Lean 4 specification files ([`StatementScalar.lean`](StatementScalar.lean), [`StatementGamow.lean`](StatementGamow.lean), [`StatementMatrix.lean`](StatementMatrix.lean), [`Headline.lean`](Headline.lean)). None of these weaken the mathematical content of any theorem; each is recorded for complete transparency.

1. **One-sided derivatives at endpoints (`derivWithin` on `Set.Ici 1` / `Set.Ici x₀`):**
   Where the manuscript writes $C^2([1, \infty))$ and ordinary derivatives $\psi', \psi''$, the Lean 4 ODE predicates (`SolvesConfluentHeunODE`, `SolvesAsymJacobiODE`, `SolvesGeneralHeunODE`, `SolvesMatrixConfluentHeunODE`) use `ContDiffOn ℝ 2 ψ (Set.Ici 1)` and `derivWithin ψ (Set.Ici 1)`. On the open interior `(1, ∞)`, `derivWithin` agrees identically with the classical derivative `deriv`; at the boundary endpoint $1$, `derivWithin` cleanly captures the right-hand derivative without requiring an artificial extension to $(1 - \varepsilon, \infty)$.

2. **Scalar Split-DSP (`Theorem 1`):**
   In `StatementScalar.lean`, `sonin_polya_split_Icc_bound` directly comparator-verifies the full ODE statement on `[a, b]` using explicit `HasDerivAt` witnesses `Pminus'`, `Pplus'`, and `w'` (`HasDerivAt w' (-(Pminus t + Pplus t) * w t) t`), proving both $\mathcal{M}_a(t) \le \mathcal{M}_a(a)$ and the pointwise amplitude bound $w(t)^2 \le ((P_-(a)+P_+(a))w(a)^2 + w'(a)^2)/(P_+(a)+\Lambda)$ without assuming any pre-integrated monotonicity hypothesis.

3. **Exact rational constant `2116 / 1000` in 1D PSWF (`Corollary 3(1)`):**
   The uniform bound $2.116 / t$ for $c \ge 2, t \ge 2$ is stated in Lean as `(2116 : ℝ) / 1000 / t * |ψ 1|` using exact rational arithmetic (zero floating-point literals). The 60-digit FLINT/Arb verification script confirms the exact worst-case value at $(c, s, t) = (2, 0, 2)$ is $2.1153745847\ldots < 2.116$.

4. **General Heun exponents (`Theorem 6(1)`):**
   In Maier's standard notation, the exponents at infinity are $\alpha, \beta$ with $\alpha\beta = (\alpha + \beta)^2/4 + \mu^2$ ($\mu > 0$) and Fuchs' relation $\varepsilon = \alpha + \beta - \gamma - \delta + 1$. Because $\alpha, \beta$ are complex conjugates when $\mu > 0$ while the ODE coefficients depend solely on the real sum `apb = α + β` and real frequency `μ > 0`, `SolvesGeneralHeunODE` parameterizes the equation directly over real `(a q apb μ γ δ : ℝ)`. The concluded bound `x^(γ-1) (x-1)^δ (x-a)^ε u(x)^2 ≤ C(s₀)` is equivalent to $u(x) = O(x^{-(\gamma - 1 + \delta + \varepsilon)/2}) = O(x^{-\mathrm{apb}/2})$ by Fuchs' relation.

5. **Darboux–Heun / Lamé elliptic coordinate (`Proposition 7(2)`):**
   Rather than introducing a separate Jacobi elliptic function library for $\operatorname{sn}^2(v, m)$, `darboux_heun_sn2_ode_pullback` and `darboux_lame_ode_pullback` take any twice-differentiable coordinate curve $x(v) \in (0, 1)$ satisfying $m x(v) < 1$ and the exact defining Jacobi elliptic first- and second-order ODEs $(x')^2 = 4x(1-x)(1-mx)$ and $x'' = 2(1 - 2(1+m)x + 3mx^2)$. This is strictly more general (it holds for every local branch of $\operatorname{sn}^2(v, m)$) and avoids extra special-function boilerplate.

6. **Gamow phase integrals via fundamental-theorem antiderivatives (`Theorems 10–11`):**
   In `gamow_langer_two_sided_c2`, `gamow_langer_sharp_I0_c2`, and `slepian_phase_closed_form_bounds`, the phases $\Phi(\theta)$ and $\Theta(\theta)$ are specified by $\Phi(0) = 0$ and `HasDerivAt Φ (Real.sqrt (Rtilde θ)) θ` (or `HasDerivAt Φ (c * Real.sqrt (ts^2 - (Real.cosh θ)^2)) θ` on `(0, θs)` with continuity on `[0, θs]`). By the Fundamental Theorem of Calculus, any continuous antiderivative agrees identically with the Lebesgue `intervalIntegral`, and `GamowSharpAndSlepianPhaseClosure.lean` includes a concrete witness instantiating `slepian_phase_closed_form_bounds` directly on Mathlib's `∫ x in (0 : ℝ)..θ, c * Real.sqrt (ts^2 - (Real.cosh x)^2)`.

7. **Hermitian quadratic forms and real parts (`Proposition 12`, `Theorems 14, 16–17`, `Corollary 15`):**
   For Hermitian $M \in M_n(\mathbb{C})$ and $v \in \mathbb{C}^n$, $v^{\ast} M v$ has zero imaginary part; Lean encodes $\langle v, M v \rangle$ as `sdspQuadFormRe M v := (star v ⬝ᵥ M *ᵥ v).re : ℝ` and Hermitian determinant $\det(G)$ as `(G.det).re : ℝ` (which equals `G.det` for positive-definite Hermitian $G$). In `Headline.lean`, `sdspQuadFormRe` is unfolded inline into raw Mathlib `(star v ⬝ᵥ M *ᵥ v).re`.

8. **Matrix Confluent Heun parameter decomposition (`Theorem 16`):**
   In `StatementMatrix.lean`, the Matrix Confluent Heun theorems take the decomposed PSD pairs `(Γp, Γm)` and `(Kp, Km)` directly (`Γ = Γp - Γm`, `K = Kp - Km`) with Loewner bounds `Γm ⪯ (2 β_Γ) C²` and `Kp ⪯ β_K C²`, matching the paper's exact statement verbatim without requiring an external spectral-splitting witness in the theorem signature.

9. **Matrix Schrödinger Jost boundary condition (`Theorem 17`):**
   The Jost scattering asymptotics at $x \to +\infty$ are stated directly via `Filter.Tendsto` of the dual Jost energy $\lVert w(s) \rVert^2 + \langle w'(s), (k^2 I - V_{\mathrm{att}}(s) - V_{\mathrm{rep}}(s))^{-1} w'(s) \rangle \to 2 \lVert v \rVert^2$ (and $\det(k^2 I - V_{\mathrm{rep}}(s)) \to k^{2n}$ for the determinant bound), which holds immediately for any Jost solution $w(s) \sim e^{iks} v$, $w'(s) \sim i k e^{iks} v$ with decaying potentials $V_{\mathrm{att}}, V_{\mathrm{rep}} \to 0$.

10. **Independent numerical cross-checks (`scripts/verify_flint.py`):**
    No Lean theorem depends on Python, FLINT, or SymPy. `scripts/verify_flint.py` is an independent 60-digit Arb / exact SymPy companion script reproducing Tables 2–3 and the explicit $2 \times 2$ noncommutative matrix examples in the paper.
