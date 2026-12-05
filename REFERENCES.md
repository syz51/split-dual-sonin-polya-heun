# Primary-Source Verification and Prior-Art Log

Every bibliographic entry cited in [`paper/references.bib`](paper/references.bib) was verified against published journal metadata (DOI / OpenAlex) or primary arXiv/Zenodo full texts prior to manuscript freeze (audit date: December 5, 2026). No citation was generated from memory.

## 1. Directly Inspected Primary Sources (Equations and Theorems Checked)

| BibTeX Key | Authors & Publication Record | Primary Text / Equations Verified |
| :--- | :--- | :--- |
| `Dunster2017` | T. M. Dunster, *J. Classical Anal.* **11** (2017), no. 1, 1–21 (`10.7153/jca-11-01`, arXiv:1601.00699v3) | Confluent Heun / PSWF asymptotic normal form eq. (1.1) |
| `Greengard2024` | P. Greengard, *Pure Appl. Anal.* **6** (2024), no. 3, 789–833 (`10.2140/paa.2024.6.789`, arXiv:1811.02733v3) | Ball Slepian GPSWF radial ODE & spectral bounds (dimension $d$): eqs. (88), (92)–(93), Theorems 2.19, 2.20, 3.5 |
| `GhaffariSouabni2025` | H. B. Ghaffari & A. Souabni, Preprint, arXiv:2512.20646v1 (Dec 2025) | Clifford PSWF radial differential operator: Definition 2.13, eq. (2.5), Proposition 3.3 |
| `KarouiSouabni2016` | A. Karoui & A. Souabni, *J. Fourier Anal. Appl.* **22** (2016), no. 2, 383–412 (`10.1007/s00041-015-9420-3`, arXiv:1503.01745v2) | Asymmetric Jacobi GPSWF ODE eq. (1), Proposition 1, property (P2) eq. (25) |
| `Bondarenko2026` | N. P. Bondarenko, Preprint, arXiv:2506.15300v2 (Feb 2026) | Matrix Sturm–Liouville system formulation §1 eqs. (1.1)–(1.3) |
| `MakarovPoltoratskiZhang2026` | N. Makarov, A. Poltoratski & A. Zhang, Preprint, arXiv:2603.13586v1 (Mar 2026) | Canonical Hamiltonian system notation §1 eq. (1.1) |
| `LaptevWeidl2000` | A. Laptev & T. Weidl, *Acta Math.* **184** (2000), no. 1, 87–111 (`10.1007/BF02392782`, arXiv:math-ph/9903007v2) | Matrix Schrödinger operator framework §1.1 eqs. (1.1)–(1.5) |
| `Maier2007` | R. S. Maier, *Math. Comp.* **76** (2007), no. 258, 811–843 (`10.1090/S0025-5718-06-01939-9`, arXiv:math/0408317v2) | Canonical five-parameter General Heun ODE §1 eq. (1.2) and Fuchs' relation |
| `Idiong2026` | U. S. Idiong, Preprint, arXiv:2609.24807v1 (Sep 2026) | Lamé–Heun spectral geometry normal forms eqs. (31)–(35) |
| `BonamiJamingKaroui2021` | A. Bonami, P. Jaming & A. Karoui, *J. Math. Phys.* **62** (2021), no. 3, 033511 (`10.1063/1.5140496`, arXiv:1804.01257v1) | Non-asymptotic PSWF spectral baseline and forward-citation audit (2024–2026) |

## 2. Classical Textbooks and Foundational Articles

- `SlepianPollak1961` (*Bell System Tech. J.* **40**, 43–63), `LandauPollak1961` (*Bell System Tech. J.* **40**, 65–84), `Slepian1964` (*Bell System Tech. J.* **43**, 3009–3057): foundational PSWF and multi-dimensional GPSWF differential equations.
- `Szego1975` (*Orthogonal Polynomials*, 4th ed., AMS Colloq. Publ. 23, Theorem 7.31.1): classical Sonin–Pólya theorem.
- `Ronveaux1995` (*Heun's Differential Equations*, Oxford Univ. Press): Confluent/General Heun, two-center Coulomb $H_2^+$, and Darboux–Lamé reductions.
- `Olver1997` (*Asymptotics and Special Functions*, AKP Classics): Liouville–Green and turning-point comparison theory.
- `XiaoRokhlinYarvin2001` (*Inverse Problems* **17**, 805–838) and `OsipovRokhlinXiao2013` (Springer AMS 187): modern PSWF analytic and computational theory.
- `Remling2018` (*Spectral Theory of Canonical Systems*, De Gruyter Studies in Math. 70): canonical Hamiltonian systems.

## 3. Three-Channel Prior-Art Audit (Through December 5, 2026)

A three-channel search across arXiv (`math.CA`, `math.AP`, `math.NA`, `math-ph`), OpenAlex forward citations of all anchor papers, and the Zenodo API through December 5, 2026 confirmed **zero supersession** of our main theorems. Three complementary late-2026 Zenodo preprints were identified and differentiated in Section 1 of the manuscript:

1. `Mori2026` (`10.5281/zenodo.23092453`, Oct 2026): proves an integrated $L^2$ exterior-mass bound for deep bulk 1D PSWF modes ($0 \le n \le 4$, $c \ge 10\pi$) whose elliptic factor diverges as $\chi_n \to c^2$. Complementary to our pointwise uniform $O((t^2 - 1)^{-1/2})$ decay for all $c > 0$ and all $0 \le \chi \le c^2$ including simple and coalescing double turning points.
2. `Eriksson2026` (`10.5281/zenodo.24671535`, Nov 2026): applies classical Sonin–Pólya theory to degree $n$ Legendre polynomials on $(-1, 1)$; does not treat Confluent/General Heun potentials, non-monotone Split-DSP, Gamow envelopes, or matrix systems.
3. `He2026` (`10.5281/zenodo.24699440`, Dec 2026): studies only the top discrete DPSS mode ($n = 0$, $2\pi NW \ge 10^9$); complementary to our continuous multi-family differential bounds.
