# Split-Potential Dual Sonin–Pólya Theory, Matrix Canonical Systems, General Heun Uniformization, and Two-Sided Shifted Langer–I₀ Gamow Tunneling Bounds

[![5-Kernel Verification](https://github.com/syz51/split-dual-sonin-polya-heun/actions/workflows/verify.yml/badge.svg)](https://github.com/syz51/split-dual-sonin-polya-heun/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24867611.svg)](https://doi.org/10.5281/zenodo.24867611)
[![Palomar Registry](https://img.shields.io/badge/Palomar-PALOMAR--2026--12--06--000071-2ea44f.svg)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-06-000071&version=1)
[![License: MIT / CC-BY-4.0](https://img.shields.io/badge/License-MIT%20%2F%20CC--BY--4.0-blue.svg)](LICENSE)

**[Read the Paper (PDF)](paper/split-dual-sonin-polya-heun.pdf)** · [Zenodo Preprint (`v1.1.0`)](https://doi.org/10.5281/zenodo.24926831) · [Palomar Registry (`PALOMAR-2026-12-06-000071`)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-06-000071&version=1) · [Yizhe Sun](https://orcid.org/0009-0005-6505-5461) (2026)

This repository contains the LaTeX source, end-to-end Mathlib-closed Lean 4 formalization (`leanprover/lean4:v4.36.0`, verified across five independent Lean kernels in three languages — start with [`lean/Headline.lean`](lean/Headline.lean) or [`lean/Statement.lean`](lean/Statement.lean)), and 60-digit FLINT / SymPy verification suite.

> **Companion Journal-Ready Split (Dec 2026):** For focused journal submission with full self-contained proofs, this archival multi-part preprint (`v1.0.0`/`v1.1.0`, [`PALOMAR-2026-12-06-000071`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-06-000071&version=1)) has been split into two standalone companion papers:
> - **Paper A (Scalar Split-DSP & Shifted Langer–I₀ Gamow Envelopes):** [`syz51/scalar-split-dsp-heun-gamow`](https://github.com/syz51/scalar-split-dsp-heun-gamow) · Zenodo Concept DOI [`10.5281/zenodo.24945381`](https://doi.org/10.5281/zenodo.24945381)
> - **Paper B (Commutativity-Free Determinant-Weighted Matrix Split-DSP):** [`syz51/matrix-split-dsp-canonical-heun`](https://github.com/syz51/matrix-split-dsp-canonical-heun) · Zenodo Concept DOI [`10.5281/zenodo.24945853`](https://doi.org/10.5281/zenodo.24945853)

## Main Results

The classical Sonin–Pólya theorem breaks down on non-monotone potentials, classically forbidden tunneling zones, and noncommutative matrix differential systems. We introduce an integral-free, Gronwall-free **Split-Potential Dual Sonin–Pólya (Split-DSP)** framework across four pillars:

### 1. Scalar Split-DSP, Confluent Heun-Type, Four-Family Unification & Elementary Liouville–Green (Theorems 1–2, 4, Corollary 3)

For any split $P = P_- + P_+$ with $P_-' \le 0 \le P_+'$, floor $P_- \ge \Lambda$, and $P_+ + \Lambda > 0$, the ratio functional

$$
\mathcal{M}_{t_0}(t) = \frac{P_+(t_0) + \Lambda}{P_+(t) + \Lambda}\Big(P(t) w(t)^2 + w'(t)^2\Big)
$$

is nonincreasing along $w'' + P w = 0$. Applied to the four-parameter confluent Heun-type equation $((t^2 - 1)\psi')' + (c^2 t^2 + \gamma t - \chi + \kappa/t^2)\psi = 0$ on $[1, \infty)$ (standard confluent Heun when $\kappa = 0$, reducible via $u = t^2$ to standard confluent Heun when $\gamma = 0$, and a three-finite-regular-singular-point confluent Heun-type extension at $t = -1, 0, 1$ plus $\infty$ with indicial difference $\sqrt{1 + 4\kappa}$ at $t = 0$ when $\gamma < 0$ and $\kappa > 0$):

- **Universal exterior decay & 3-regime Frobenius limit (Theorem 2):** Across bulk ($\Delta > 0$), simple turning point ($\Delta = 0, Q'(1) > 0$), and coalescing double turning point ($\Delta = 0, Q'(1) = 0$) regimes, $\lvert \psi(t) \rvert \le C_{\mathrm{SDSP}}(c, \chi, \gamma, \kappa; t_0) (t^2 - 1)^{-1/2} \lvert \psi(1) \rvert$, with universal turning-point ceilings $2/\sqrt{\sigma c}$ (simple TP, $\sigma > 0$) and $3 c^{-1/3}$ (double TP, $\sigma = 0$), plus a sharp $\Delta < 0$ strict-increase obstruction.
- **Four-family unification (Corollary 3):** Specializes directly to 1D PSWFs (uniform constant $2.116/t$ for $c \ge 2, t \ge 2$), higher-dimensional ball Slepian GPSWFs (dimension $d$), Clifford PSWFs, and two-center Coulomb $H_2^+$ wave functions.
- **Elementary Liouville–Green (Theorem 4):** Independent Airy-free uniform 1D PSWF bound $\lvert \psi(t) \rvert \le 2(1 + \frac{2}{3c})\exp(\frac{25}{243c}) \lvert \psi(1) \rvert / t$ for all $c > 0$, $0 \le s \le 1$, $t \ge 2$.

### 2. Asymmetric Jacobi GPSWFs, Five-Parameter General Heun Rescue & Darboux–Lamé / Whittaker–Hill (Theorems 5–6, Proposition 7)

- **Asymmetric Jacobi GPSWFs (Theorem 5):** Global Split-DSP decay $O((t-1)^{-(\alpha+1)/2}(t+1)^{-(\beta+1)/2})$ for $\alpha \ge -\frac{1}{2}$ (with $\beta \ge -\frac{1}{2}$, or $\beta > -1$ and $\chi \ge 0$), paired with a sharp obstruction proving Stage-1 monotonicity fails for every $\alpha < -\frac{1}{2}$.
- **General Heun logarithmic rescue (Theorem 6):** Passing to $s = \log x$ restores a strictly positive asymptotic floor $\Lambda = \mu^2 > 0$ on $[x_0, \infty)$ ($x_0 > a > 1$), giving explicit $O(x^{-(\alpha+\beta)/2})$ decay, paired with the sharp inter-singularity obstruction on $(1, a)$ for $\varepsilon \notin [0, 2]$.
- **Periodic & elliptic uniformization (Proposition 7):** Explicit Whittaker–Hill envelope $(a + b + c)/(a - b - 7c)$ on $[0, \pi/2]$ and exact Darboux–Heun pullback along the real Jacobi elliptic function $\mathrm{sn}^2(v \mid m)$ specializing cleanly to Lamé's equation.

### 3. Hyperbolic Split-DSP & Two-Sided Shifted Langer–I₀ Gamow Tunneling Bounds (Theorems 8, 10–11, Proposition 9)

- **Hyperbolic Split-DSP & Airy/linear bridge (Theorem 8, Proposition 9):** Two-sided exponential Lyapunov bounds for $w'' = (Q_- + Q_+) w$ and a constant-cap Sturm–Wronskian bridge across turning points (including the degenerate $M = 0$ linear limit).
- **Two-sided Shifted Langer–I₀ enclosure & sharp $I_0(\Phi)$ lower bound (Theorem 10):** Shifting the Langer potential by $+1/3$ brackets $\psi(\cosh\theta)$ between scaled $I_0(\Phi(\theta))$ and $I_0(\Theta(\theta))$ envelopes for all concave positive $\widetilde{R}(\theta) = R(\cosh\theta)$, together with the sharp unweighted bound $I_0(\Phi(\theta)) \le \psi(\cosh\theta)$.
- **Closed-form Slepian phase bounds (Theorem 11):** For $R(t) = c^2(t_{\ast}^2 - t^2)$ ($t_{\ast} = \cosh\theta_{\ast} > 1$),

$$
\frac{\pi}{4} c \sqrt{t_{\ast}^2 - 1} \theta_{\ast} \le \Phi(\theta_{\ast}) \le \frac{\pi}{2} c \frac{t_{\ast}^2 - 1}{\sqrt{t_{\ast}} + 1}.
$$

### 4. Commutativity-Free Matrix Canonical Systems, Matrix Heun & Matrix Schrödinger Jost Bounds (Proposition 12, Lemma 13, Theorems 14, 16–17, Corollary 15)

- **Exact commutator obstruction & trace dominance bypass (Proposition 12):** No local Hermitian Lyapunov matrix can cancel cross-terms when $P R \ne R P$, and naive symmetrization $Q = \frac{1}{2}(PR + RP)$ fails; PSD congruence trace dominance $\mathrm{Re} \mathrm{tr}(G^{-1} H) G \succeq H$ bypasses commutativity completely.
- **Matrix Canonical Determinant Split-DSP & Weighted Matrix SL (Theorem 14, Corollary 15):** For any canonical system $J y' = -(H_- + H_+) y$ ($J^{\ast} = -J$, $H_-' \preceq 0 \preceq H_+'$) with **zero commutativity assumptions**, both primal ($`\det(H_+ + \Lambda_-)^{-1}`$) and dual ($`\det(H_- + \Lambda_+)`$) determinant-weighted energies are globally nonincreasing, yielding primal eigenvalue-product bounds and global weighted matrix Sturm–Liouville monotonicity for both $A' \succeq 0$ and $A' \preceq 0$.
- **Dimension-free Matrix Confluent Heun decay (Theorem 16):** Schur-complement dominance ($\Delta - \Delta Q^{-1} \Delta \succeq 0$) establishes the three-regime matrix Frobenius limit $\lim_{t \to 1^+} E_0(t) = \lVert \Psi(1) \rVert^2$ and dimension-free exterior decay $O((t^2 - 1)^{-1/2})$.
- **Matrix Schrödinger Jost scattering bounds (Theorem 17):** Backward Dual Split-DSP yields both dimension-free envelope bounds $2/(1 - \phi(x)/k^2)$ and general commutativity-free determinant bounds $\lVert w(x) \rVert^2 \le 2 k^{2n} / \det(k^2 I - V_{\mathrm{rep}}(x)) \lVert v \rVert^2$.

## Five-Kernel, Three-Language Verification

Every numbered theorem, proposition, lemma, and corollary (40 comparator-checked theorems across three parallel shards plus 5 raw-Mathlib flagship corollaries in [`lean/Headline.lean`](lean/Headline.lean)) is proved end-to-end in Lean 4 directly from standard Mathlib definitions (`[propext, Classical.choice, Quot.sound]` only, zero `sorry`, zero custom axioms, zero axiomatic wrappers) and verified in clean CI (`.github/workflows/verify.yml`) by five independent Lean kernels in three programming languages:

1. **C++ official Lean kernel** (`bwrap`-sandboxed `lake comparator`, `lake build --wfail`, `leanchecker`, and `leanchecker-paranoid`).
2. **Rust `nanoda_bin`** (`ammkrn/nanoda_lib`) inside sandboxed `lake comparator`.
3. **Rust `con-ron --verified`** (Aeneas-verified checker on SHA-256-checked NDJSON proof exports).
4. **Lean `con-leche --verified`** (formally verified checker on the same exports).
5. **Lean `digama0/lean4lean --fresh Headline`** (pure-Lean kernel replaying the full transitive closure).

## Repository Layout

```text
.
├── .github/workflows/verify.yml          # Unmodified upstream 5-kernel CI + FLINT + Tectonic
├── .zenodo.json                          # Zenodo preprint metadata (ORCID 0009-0005-6505-5461)
├── CITATION.cff                          # Citation metadata (MIT / ORCID)
├── LICENSE                               # Dual license: MIT (code/Lean) & CC-BY-4.0 (paper)
├── REFERENCES.md                         # Primary-source verification & prior-art audit log
├── paper/
│   ├── split-dual-sonin-polya-heun.tex   # amsart manuscript source
│   ├── references.bib                    # Verified primary bibliography
│   └── split-dual-sonin-polya-heun.pdf   # Zero-warning Tectonic-compiled PDF
├── lean/
│   ├── lean-toolchain                    # leanprover/lean4:v4.36.0
│   ├── lakefile.toml                     # autoImplicit = false, allowNonModules = true
│   ├── lake-manifest.json                # Pinned Mathlib v4.36.0
│   ├── comparator-{scalar,gamow,matrix}.json  # 3 parallel comparator shards (40 theorems)
│   ├── Headline.lean                     # 5-minute raw-Mathlib audit showcase (5 theorems)
│   ├── Statement{Scalar,Gamow,Matrix,}.lean   # Proof-free theorem specifications
│   ├── Solution{Scalar,Gamow,Matrix,}.lean    # Zero-sorry proof exports
│   ├── README.md                         # Plain-prose formalization guide
│   ├── INDEX.md                          # 1-to-1 PDF theorem number -> Lean declaration map
│   ├── DEPARTURES.md                     # Transparent paper-vs.-Lean modeling notes
│   └── SplitDualSoninPolya/
│       ├── Defs.lean                     # Minimal proof-free shared definitions
│       ├── Foundations/                  # JacobiDetDeriv, JacobiElliptic, VolterraGronwall, BesselI0, SturmWronskian
│       ├── Core/                         # Prolate, Split-DSP, GeneralHeun/Gamow, Matrix Split-DSP
│       ├── Closure/                      # End-to-end C^2 ODE & matrix closures (10 modules)
│       └── VerifyAxioms.lean             # #print axioms audit across all 45 theorems
└── scripts/
    ├── pyproject.toml                    # uv Python environment (python-flint, sympy)
    ├── uv.lock                           # Pinned Python dependencies
    └── verify_flint.py                   # 60-digit FLINT/Arb & exact SymPy cross-checks
```

## Quick Start

```bash
# 1. Verify all 45 theorem axiom closures and build with zero warnings
cd lean
lake exe cache get
lake build --wfail SplitDualSoninPolya SolutionScalar SolutionGamow SolutionMatrix Solution Headline
lake env lean SplitDualSoninPolya/VerifyAxioms.lean

# 2. Run independent 60-digit FLINT/Arb and exact SymPy cross-checks
cd ../scripts
uv run python verify_flint.py

# 3. Recompile the manuscript PDF with Tectonic
cd ../paper
tectonic -X compile split-dual-sonin-polya-heun.tex
```

## Transparency Disclosure

The author conceived the overarching research program, designed and engineered the automated research, formal-audit, and multi-kernel verification workflow, chose the research direction and publication scope, directed the AI agents, and takes responsibility for the release and its formal-verification pipeline. Large-language-model agents (Gemini 4 Neon via Antigravity) carried out the mathematical derivations, literature and primary-source checks, Lean 4 formalization, Python/FLINT verification scripts, LaTeX manuscript drafting, and isolated adversarial referee audits. The author did not independently hand-verify every mathematical proof step on paper; instead, mathematical soundness rests on end-to-end machine checking of every numbered result directly from standard Mathlib definitions across the five independent Lean 4 kernels listed above, whose exact theorem statements can be audited directly in [`lean/SplitDualSoninPolya/Defs.lean`](lean/SplitDualSoninPolya/Defs.lean), [`lean/Statement.lean`](lean/Statement.lean), and [`lean/Headline.lean`](lean/Headline.lean).
