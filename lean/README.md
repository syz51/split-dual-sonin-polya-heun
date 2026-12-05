# Lean 4 Formalization Guide

This directory contains the complete, end-to-end Mathlib-closed Lean 4 formalization (`leanprover/lean4:v4.36.0`, pinned Mathlib `v4.36.0`) of **Split-Potential Dual Sonin–Pólya Theory, Matrix Canonical Systems, General Heun Uniformization, and Two-Sided Shifted Langer–I₀ Gamow Tunneling Bounds**.

## Five-Minute Audit Entry Points

1. **[`Headline.lean`](Headline.lean)** — Five flagship theorems stated **directly in raw Mathlib primitives** (`ContDiffOn`, `derivWithin`, `HasDerivAt`, `Matrix.PosDef`, `Matrix.PosSemidef`, `Matrix.det`, `Real.sqrt`, `Real.exp`, `Real.cosh`, `Real.sinh`, `Filter.Tendsto`) with **zero custom definitions** in their signatures.
2. **[`SplitDualSoninPolya/Defs.lean`](SplitDualSoninPolya/Defs.lean)** — Minimal, proof-free mathematical definitions (~230 lines) shared by all three proof-free specification shards and all zero-`sorry` implementation modules.
3. **[`StatementScalar.lean`](StatementScalar.lean)**, **[`StatementGamow.lean`](StatementGamow.lean)**, **[`StatementMatrix.lean`](StatementMatrix.lean)** (aggregated in [`Statement.lean`](Statement.lean)) — Proof-free specifications (`by sorry`) of all 40 comparator-verified theorems.
4. **[`INDEX.md`](INDEX.md)** — Complete 1-to-1 mapping from every printed PDF theorem, proposition, lemma, and corollary number (`1`–`17`) to its Lean 4 declaration and shard.
5. **[`DEPARTURES.md`](DEPARTURES.md)** — Brutally honest log of every minor notational or modeling difference between the paper prose and the formal Lean 4 statements.

## Architecture and Three-Shard Comparator Design

Every theorem is proved directly from standard Mathlib definitions with **zero custom axioms**, **zero `sorry`**, **zero axiomatic structures**, and `autoImplicit = false`. To keep multi-kernel verification (`lake comparator` with C++ + Rust `nanoda_bin`, `con-ron --verified`, `con-leche --verified`) fast and comfortably within CI runner memory limits, the 40 specification theorems are partitioned across three disjoint parallel shards:

| Shard | Spec & Solution Files | Comparator Config | Theorems | Scope |
| :--- | :--- | :--- | :---: | :--- |
| **Scalar** | `StatementScalar.lean` / `SolutionScalar.lean` | `comparator-scalar.json` | 19 | Scalar Split-DSP, 4-param Confluent Heun, 4-family PSWF / $H_2^+$, elementary LG, Asymmetric Jacobi, 5-param General Heun $s = \log x$, Whittaker–Hill, Darboux–Heun & Lamé |
| **Gamow** | `StatementGamow.lean` / `SolutionGamow.lean` | `comparator-gamow.json` | 6 | Hyperbolic Split-DSP, constant-cap Airy/linear bridge, two-sided Shifted Langer–I₀ Gamow enclosure, sharp $I_0(\Phi)$ lower bound, closed-form Slepian phase bounds |
| **Matrix** | `StatementMatrix.lean` / `SolutionMatrix.lean` | `comparator-matrix.json` | 15 | Local Lyapunov commutator obstruction, PSD trace dominance, matrix-inverse derivative, primal/dual canonical determinant Split-DSP, weighted matrix SL, Schur dominance, Matrix Confluent Heun, Matrix Schrödinger Jost |

## Module Tree (`SplitDualSoninPolya/`)

- **`Defs.lean`**: Core definitions (`splitEnergy`, `heunQ`, `SolvesConfluentHeunODE`, `SolvesAsymJacobiODE`, `SolvesGeneralHeunODE`, `hypUpperEnergy`, `besselI0`, `sdspQuadFormRe`, `lyapunovD`, `matHeunQ`, `SolvesMatrixConfluentHeunODE`).
- **`Foundations/`** (5 modules): Pure-Mathlib adjugate Jacobi determinant derivative (`JacobiDetDeriv.lean`), real Jacobi elliptic function `sn²(v | m)` via `intervalIntegral` (`JacobiElliptic.lean`), differential Gronwall and finite-interval Split-DSP (`VolterraGronwall.lean`), `tsum` modified Bessel $I_0$ and $I_1$ & Langer comparison ODEs (`BesselI0.lean`), and Sturm–Wronskian comparison (`SturmWronskian.lean`).
- **`Core/`** (4 modules): Core algebraic/analytic identities and obstructions for 1D PSWF/LG (`ProlateExteriorDecay.lean`), 4-param Confluent Heun (`SplitDualSoninPolya.lean`), General Heun/Jacobi/Gamow (`GeneralHeunAndGamow.lean`), and matrix Lyapunov obstructions/trace bounds (`MatrixSplitDualSoninPolya.lean`).
- **`Closure/`** (10 modules): Complete $C^2$ ODE and matrix closure proofs wiring `ContDiffOn` / `HasDerivAt` equations, Frobenius boundary limits, Schur-complement dominance, and $x \to +\infty$ Jost limits directly into the final theorems.
- **`VerifyAxioms.lean`**: `#print axioms` verification confirming all 40 comparator theorems plus all 5 `Headline.lean` theorems depend strictly on `[propext, Classical.choice, Quot.sound]`.

## Local Reproduction

```bash
cd lean
lake exe cache get
lake build --wfail SplitDualSoninPolya SolutionScalar SolutionGamow SolutionMatrix Solution Headline
lake env lean SplitDualSoninPolya/VerifyAxioms.lean
for mod in SolutionScalar SolutionGamow SolutionMatrix Solution Headline; do
  lake env leanchecker "$mod"
done
```
