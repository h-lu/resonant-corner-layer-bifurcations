[![Lean CI](https://github.com/h-lu/resonant-corner-layer-bifurcations/actions/workflows/lean.yml/badge.svg?branch=lean-c798-20270102)](https://github.com/h-lu/resonant-corner-layer-bifurcations/actions/workflows/lean.yml?query=branch%3Alean-c798-20270102)

# Prescribed bifurcations of resonant corner layers with fixed interface jets of the reaction roots

**Haibo Lu — Shanghai Institute of Technology**

[Read the paper (59 pages)](paper.pdf) · [Zenodo DOI](https://doi.org/10.5281/zenodo.25721603) · [Hexagon preprint](https://hexagonmath.org/2612.10485v1) · [Complete LaTeX source](manuscript.tex) · [Exact-arithmetic checks](data/README.md) · [Version checksums](SHA256SUMS)

## Problem and motivation

When two roots of a reaction term cross, the maximum of the roots has a corner. Singular diffusion smooths it into an internal layer. In the exchange-of-stabilities problem, two such normal profiles can occur, one stable and one unstable. A basic question is what happens when an eigenmode tangent to the interface becomes neutral as the diffusion tends to zero. Is the resulting bifurcation diagram already determined by all Taylor coefficients of the reaction roots along the interface?

This question is connected to the Vasil'eva–Butuzov–Nefedov internal-layer tradition and to resonance in the work of Karali and Sourdis. See [Butuzov, Nefedov and Schneider (2001)](https://doi.org/10.1006/jdeq.2000.3904), [Karali and Sourdis (2012, radial and bifurcating solutions)](https://doi.org/10.1016/j.anihpc.2011.09.005), and [Karali and Sourdis (2012, resonance phenomena)](https://doi.org/10.1080/03605302.2012.681333). Section 1.4 gives the precise comparison, including the access limits for two earlier full texts.

The paper studies the Neumann problem

$$-h^3\Delta u + (u-p)^2-q^2=0\quad\text{in }\Omega,\qquad \partial_\nu u=0\quad\text{on }\partial\Omega,$$

where $h=\varepsilon^{2/3}$, the reaction roots are $p+q$ and $p-q$, and the smooth closed interior interface $\Sigma=\lbrace q=0\rbrace$ is transverse ($\lVert\nabla q\rVert\gt 0$ on $\Sigma$). A lower layer still tends to the larger root on both sides of the interface.

## Main results

**Bifurcation patterns with identical interface jets (Theorem 1.2).** In a spherical shell of every dimension $N\ge3$, one smooth mean $p$ realizes an arbitrarily prescribed sequence of local crossings, separate regular branches and gaps in common, disjoint shrinking parameter windows. The mean can be chosen in any prescribed smooth neighbourhood of zero. The two roots have the same infinite jets on the interface across all prescriptions. In appropriate smooth amplitude coordinates the exact equation is

$$X^2=(t-c_j\delta_j)^2-\eta_j\delta_j^2,$$

with $t=\log(h/H_j)$ and $(c_j,\eta_j)\in[-1,1]^2$. Each root occurs once within the specified class; indices differ by one across positive and negative amplitudes. Both fold positions within their range of control, or the minimum separation of the true near-zero eigenvalues on the disconnected branches and its location, can be prescribed, including scales smaller than every power of $H_j$.

**Stable upper layer and exact unstable-layer counts.** The stable upper layer persists. Within the class of layers defined by tangential derivative and outer-region bounds, the paper computes the Morse index and nullity using the actual Neumann linearization. In a fixed-jet one-sided collar, a residual set of means gives infinitely many gaps and separated graphs, with no exact late crossings (Theorem 9.1).

**Existence through resonance (Theorem 1.3).** In dimension two, on smooth closed transverse interfaces, and in dimension three for almost every torus in specified smooth families with prescribed normal Taylor data, the lower layers exist for every sufficiently small $h$. Their indices satisfy the Weyl-type leading asymptotic (1.11). Theorem 12.4 supplies lower bounds on the number of singular parameter values in dyadic windows, with improved bounds for generic perturbations.

The central conclusion is that local interface jets do not determine all the resonant bifurcation behaviour. Smooth changes that are flat at the interface can control the exact small spectral and nonlinear terms.

## Lean formalization

The frozen 59-page paper has Lean proofs of **12 principal results** (including Theorems 1.2, 1.3, 5.1, 5.3, 6.1, 7.1, 9.1 and 12.4; Corollaries 5.2, 7.5, 8.3, 12.2 and 12.3; and Lemma 12.6) and **29 supporting results**. See [the exact theorem correspondence](formalization/THEOREMS.tsv), [the Lean project](formalization/README.md), and [source attribution](formalization/PROVENANCE.md). Local Lean, Con-Ron and NanoDa checks passed; the dynamic CI badge gives the hosted verification status. The paper and all frozen theorem types are unchanged.

## Scope

The prescription and counting result is for the indicated spherical-shell construction and the regularity class in Definition 1.1, not a classification of all Neumann solutions. A gap excludes those lower layers; other types of solutions can still exist. The existence-through-resonance result for tori is a full-measure statement in the specified families, not a theorem for arbitrary higher-dimensional interfaces. Section 1.4 identifies comparisons for which only abstracts and later accounts could be verified. See the precise theorem hypotheses and constants in the paper.

## Proof structure and reproduction

The argument proceeds through normal-profile matching, low-spectrum estimates, an exact finite-dimensional reduction and a full Morse-index calculation. The isolated spherical harmonic yields a nonzero quadratic coefficient; two flat perturbations prescribe its scalar reduced equation and the true eigenvalue separation. On closed curves and the specified tori, opposite frequencies suppress the quadratic projection, and a cubic field of nonzero Brouwer degree provides persistence. The four diagrams in the paper illustrate these steps.

The PDF is the exact final 59-page manuscript. `manuscript.tex` is a complete single-file LaTeX source, with original TikZ figures. The modular sources in `paper/` offer the same document. `data/` contains exact rational tables and `scripts/check_identities.py` independently recomputes their contents without a PDE solver, random input, or a numerical optimizer. These finite identities supplement, but do not replace, the analytic proofs.

With Python 3.10+ (standard library only):

```sh
python3 -B scripts/check_identities.py
sha256sum -c SHA256SUMS
```

To reproduce the PDF using pdfLaTeX with AMS, Latin Modern, TikZ, geometry, microtype and hyperref installed, copy `manuscript.tex` into a fresh directory, then run three passes. With the original TeX Live 2025 setup the following fixed build environment reproduces the exact PDF (other TeX distributions may differ bytewise):

```sh
export SOURCE_DATE_EPOCH=1767225600 FORCE_SOURCE_DATE=1 TZ=UTC LC_ALL=C
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error manuscript.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error manuscript.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error manuscript.tex
```

## Citation and license

Haibo Lu, *Prescribed bifurcations of resonant corner layers with fixed interface jets of the reaction roots*, preprint, December 2026.

The paper, original LaTeX text and original figures are released under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Third-party works and software retain their own rights and licenses. The accompanying original computational material is distributed for inspection and reproduction; no additional software license is asserted. No third-party publications or software distributions are bundled.

The paper contains its declaration of AI use and author responsibility.
