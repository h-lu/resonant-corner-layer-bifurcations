[![Lean CI](https://github.com/h-lu/resonant-corner-layer-bifurcations/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/h-lu/resonant-corner-layer-bifurcations/actions/workflows/lean.yml?query=branch%3Amain)

# Prescribed bifurcations of resonant corner layers with fixed interface jets of the reaction roots

**Haibo Lu · Shanghai Institute of Technology**

[Paper (59 pages)](paper.pdf) · [Zenodo](https://doi.org/10.5281/zenodo.25721603) · [Hexagon](https://hexagonmath.org/2612.10485v1) · [LaTeX](manuscript.tex) · [Lean proofs](formalization/)

## Background and research question

Singular diffusion smooths the corner formed by two crossing reaction roots. When a tangential eigenmode of the resulting internal layer becomes neutral, does the full Taylor jet of the roots along the interface determine the bifurcation diagram?

The paper develops the exchange-of-stabilities and internal-layer theory of [Butuzov, Nefedov and Schneider (2001)](https://doi.org/10.1006/jdeq.2000.3904) and the resonance analyses of [Karali and Sourdis (2012)](https://doi.org/10.1016/j.anihpc.2011.09.005), [also here](https://doi.org/10.1080/03605302.2012.681333). It considers

$$-h^3\Delta u+(u-p)^2-q^2=0,\qquad \partial_\nu u=0,$$

with transverse interior interface $\Sigma=\lbrace q=0\rbrace$ and roots $p\pm q$.

## Main results

- **Theorem 1.2:** In spherical shells of every dimension $N\ge3$, arbitrary sequences of crossings, separated regular branches and gaps can be prescribed in disjoint shrinking parameter windows while preserving the full interface jets. In exact amplitude coordinates, the reduced equation is $X^2=(t-c_j\delta_j)^2-\eta_j\delta_j^2$. The branch counts, Morse indices and true near-zero eigenvalue separations are controlled.
- **Theorem 9.1:** For a residual set of smooth means in a fixed-jet one-sided collar, infinitely many gaps and separated graphs occur, with no exact late crossings.
- **Theorem 1.3 and Theorem 12.4:** Lower layers persist for all sufficiently small $h$ on closed transverse plane interfaces and almost every torus in specified three-dimensional families, with Weyl-type index asymptotics and lower bounds on the number of singular parameters.

The conclusion is that **even identical infinite interface jets do not determine resonant bifurcations**.

## Main methods

Normal-profile matching and physical spectral comparison give the exact finite-dimensional reduction and Morse-index calculation. Flat perturbations prescribe the scalar reduced equation and near-zero eigenvalues; on curves and specified tori, cubic Brouwer degree yields persistence through resonance.

The results concern the stated layer regularity class, spherical shells and specified full-measure torus families, not all Neumann solutions or arbitrary interfaces.

## Lean formalization

**41 results: 12 principal and 29 supporting results**, checked in 26 independent CI groups.

| Principal formalized results | Paper |
| --- | --- |
| Prescribed spherical-shell bifurcations | Thm. 1.2 |
| Plane and torus persistence and singular-parameter counts | Thms. 1.3, 12.4; Cor. 12.2 |
| Invariant lifts | Cor. 12.3 |
| Away-from-resonance solutions and index one | Thm. 5.1; Cor. 5.2 |
| Exact reduction and single-mode structure | Thms. 5.3, 6.1; Lem. 6.2 |
| Prescription from a mode and arbitrary exterior | Thm. 7.1; Cors. 7.5, 8.3; Thm. 9.1 |
| Generic means and off-interface perturbations | Thm. 9.1; Lem. 12.6 |

The supporting results include normal profiles, physical and line spectra, locality, continuation, finite-slice Sard, cubic degree, reference profiles, curve and torus modes, transfer and endpoints. [Exact theorem-to-proof correspondence (all 41)](formalization/THEOREMS.tsv) · [Lean project](formalization/README.md) · [Proof provenance](formalization/PROVENANCE.md).

The CI runs the Lean default kernel, Con-Ron and NanoDa with the pinned Palomar-standard verification workflow; only the three standard axioms are permitted.

## Reproduction and license

Run `python3 -B scripts/check_identities.py` for exact arithmetic checks and `sha256sum -c SHA256SUMS` for the paper files. Compile [manuscript.tex](manuscript.tex) with pdfLaTeX (three passes). The finite computations supplement the analytic proofs.

Paper: [CC BY 4.0](PAPER-LICENSE.md). Original code: [Apache-2.0](LICENSE). [License scope](LICENSE-SCOPE.md). The paper contains its AI-use declaration.
