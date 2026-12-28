# Exact arithmetic accompanying the paper

From the package root, run `python3 -B scripts/check_identities.py` to recompute and compare all three files in memory. The optional `--write` switch regenerates them. All arithmetic in the checks uses integers and Python's exact rational numbers. No library optimizer, random input, eigenvalue solver or experimental PDE data are used. Column names and fractions are ASCII. There is one header line per TSV.

These are finite checks on formulas in the proof. They neither find the coefficients of a particular example nor establish any asymptotic bound, transversality, nonexistence or existence statement.

## Interpolation and eigenvalue separation

`interpolation.tsv` covers 90 cases with \(c\in\{-1,-1/2,0,1/2,1\}\), \(\delta\in\{1/16,2^{-56},10^{-128}\}\) and \(\eta\in\{-1,-10^{-168},0,10^{-168},1/4,1\}\). The centers are \(t_0=c\delta\), the half-distances are \(\omega=\delta\sqrt{\max(\eta,0)}\) and the target values are \(L=\delta^2\min(\eta,0)\) in units with \(\mathfrak a=1\). The scalar tests use

\[
  q_{\rm test}(t)=1+t/17,\quad s=q_{\rm test}^2,\qquad
  \widetilde m=L-(1+t/19+t^2/23)((t-t_0)^2-\omega^2),\quad
  m=s\widetilde m.
\]

The two residual columns are the numerators in the interpolation equations of §7. The average of \(m'\) is integrated term by term before comparison to the secant slope or, at a coincident pair, to \(m'(t_0)\). The script subtracts \(L s'(t_0)\), which is nonzero for every negative \(\eta\). It verifies strict concavity on \([-1/4,1/4]\) by bounding the nonconstant terms in the second derivatives and checks the fold orientations. The root count at zero is for the lower scalar equation only.

For \(\eta<0\), the test level is \(\mu(t,Y)=2Y/q_{\rm test}(t)+Y^2/11+Y(Y^2+m(t))/13\). The last column is the square of the minimum separation at \(t_0\). It is marked `na` for the other two types. This tests the use of the odd part in Lemma 6.2. The spectral check in `checks.json` uses this same polynomial example for all 90 cases. In the relation \(Y^2=-m\), it reduces \(q_{\rm test}\mu\) to its constant and linear terms in \(Y\), and verifies the centered eigenvalue equation (7.24) as a polynomial identity. For each positive \(\eta\) it differentiates \(Y^2+m(t)=0\) at both folds. The resulting \(\omega t_{YY}/\mu_Y^2\) must equal \(\pm 1/(4a(t_\pm))\), with \(a(t)=1+t/19+t^2/23\). This gives 90 checks. At \(\eta=0\) it verifies the 15 pairs of opposite slopes using \(\mu_Y^2(-m''/2)=4a(t_0)\).

The Schur complement test for (6.9) runs **72 cases on 54 distinct matrices**. Each real symmetric \(4\)-by-\(4\) matrix has an indefinite diagonal complementary block. For each of six choices of the gap and shift, the grid tests \(0,\pm10^{-k}\) at each \(k=8,40,128,256\). The four zero cases give the same matrix within that choice, leaving \(6(1+2\cdot4)=54\) distinct matrices. The field `schur_matrices` in `checks.json` counts all 72 cases. Direct multiplication checks the eigenpair. Subtracting the Schur complements at zero and at the prescribed level checks the identity without division by that level, including when it vanishes.

## Spherical modes

`sphere.tsv` has 56 rows for dimensions \(3\le N\le9\) and even degrees \(2\le\ell\le16\). The offset is the sum of the harmonic dimensions below \(\ell\). For all \(0\le j\le\ell\), monic polynomials obtained from the differential equation are integrated against the probability weight proportional to \((1-x^2)^{j+(d-2)/2}\), \(d=N-1\). Their normalized quadratic averages of \(x^2\) are compared with the recurrence in §8, giving 560 entries. The gap is the difference between the largest and the next compressed eigenvalues of \(P_2\) within the angular space, before the radial factor.

The last two columns use probability measure on the unit sphere. They give the squared cubic integral of the corresponding unit zonal harmonic and the integral of the product of the three complex harmonics from Lemma 8.2. In the manuscript the unit zonal harmonic is normalized in surface measure, so its squared cubic integral is the tabulated value divided by the area of the sphere. The three-form average is computed by expanding in three independent Gaussian coordinates and dividing by the radial moment. The generating function result and the tensor inequality are checked separately.

## Wave interactions and counts

`checks.json` summarizes the cases and gives the following additional tests.

* Differentiate the comparison profile and the two even eigenfunctions in §10 as polynomials in \(\tanh z\) after factoring out powers of \(\operatorname{sech} z\). Check the constants \(1/8\) and \(-29/24\).
* Convolve four formal plane waves for 36 pairs of complex integer amplitudes. Compare each of four inverse pairings with the coefficients of \(B,C\) in §11. Test the squared cubic norm in 396 rational cases, including \(B+C=0\) as an algebraic limiting case.
* For \(B=1\), \(C=3,-3,1/2\), compute the endpoint minima by index from the normal Hessians, the circle and torus Betti numbers and the central root. A single right endpoint root gives the fold bound from the count difference. In the other case, the absence of correction zero on the left and four on the right requires changes in two disjoint adjacent pairs. The two rows drawn in Figure 4 use \(C>B\) and \(C<-B\). The sector weights are \(1/3\) each, including both outer sectors. The area \(3/16\) and the generic bound \(5/8\) use the units specified in the JSON keys.
