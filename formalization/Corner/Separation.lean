module
public import Corner.Variation
public import Corner.Directions

/-! The real hypotheses and the spectral conclusion of Lemma 6.2.
A parameter a runs along a data direction at a = 0. An index can encode both
a base and a direction. Neighbourhoods in a may shrink with either and with i.
All asymptotic estimates have a common tail for the entire index set. -/
@[expose] public noncomputable section
namespace Corner
open Set Filter MeasureTheory Topology
open scoped ContDiff Classical InnerProductSpace
set_option autoImplicit false
variable {N : ℕ}

/-- Real data only. No slots for a complex continuation, a perturbed level
or the scale. The mean, the gap function q and the reference may all vary. -/
structure RealPath (N : ℕ) where
  data : ℝ → Data N
  ref : ℝ → Family N
  graph : ℝ → RealChart N

def timeBox (H p : ℝ) := Icc (-(H^p)) (H^p)

/-- The real rank-one rectangle used before the holomorphic construction.
The quantitative margins follow by shortening the initial window. The
projected equation holds off the roots. Nothing requires m to be negative. -/
def RealRectangle (Ω : Set (E N)) (H L A₀ T p : ℝ) (f : RealPath N) (a : ℝ) :=
  let d := f.data a
  let U := f.ref a
  let X := f.graph a
  d.Ω = Ω ∧ Smooth d.closed d.p ∧ Smooth d.closed d.q ∧
  ∀ t ∈ timeBox H p,
    let h := timeH H t
    Neumann d (U h) ∧ (∀ x ∈ d.closed, ContDiffAt ℝ ∞ (Function.uncurry U) (h,x)) ∧
    ContinueMode d U H t X ∧ |X.b t| < H^L/8 ∧ H^A₀/2 ≤ X.M₃ d t ∧
    (∀ l, Level d h (U h) l → l ≠ X.b t → 3*H^L/4 ≤ |l|) ∧
    ContDiffAt ℝ ∞ X.m t ∧ Minimum d U H t (H^T) X

/-- C^k bounds for the actual coefficients Z and R, the real frame, the
orthogonal correction and the scalar projection, with one data variation.
Time and amplitude derivatives are included in the product-space jets. -/
def RealJetBounds (Ω : Set (E N)) (H T p : ℝ) (f : RealPath N) (k : ℕ) (b : ℝ) :=
  let I := timeBox H p
  let J := I ×ˢ timeBox H T
  let S := I ×ˢ closure Ω
  FirstJet S (fun a z => Z (f.data a) (f.ref a) (timeH H z.1) z.2) k b ∧
  FirstJet S (fun a z => residual (f.data a) (f.ref a) (timeH H z.1) z.2) k b ∧
  FirstJet I (fun a => (f.graph a).b) k b ∧
  FirstJet S (fun a => Function.uncurry (f.graph a).ψ) k b ∧
  FirstJet (J ×ˢ closure Ω) (fun a z => (f.graph a).z z.1.1 z.1.2 z.2) k b ∧
  FirstJet J (fun a => Function.uncurry (f.graph a).G) k b

/-- Only the unvaried data need these flat bounds. In particular an
infinitesimal motion of the center is allowed to be merely polynomial. -/
def RealSmall (Ω : Set (E N)) (H p : ℝ) (f : RealPath N) (b : ℝ) :=
  let X := f.graph 0
  |X.b 0| ≤ b ∧ ∀ t ∈ timeBox H p, ∀ y ∈ closure Ω,
    |residual (f.data 0) (f.ref 0) (timeH H t) y| ≤ b ∧
    |X.z t 0 y| ≤ b ∧ |deriv (fun x => X.z t x y) 0| ≤ b

def RealPaths {ι : Type} (Ω : Set (E N)) (H : ℕ → ℝ) (L A₀ T p : ℝ)
    (f : ℕ → ι → RealPath N) :=
  (∀ᶠ i in atTop, ∀ j, ∀ᶠ a in 𝓝 (0 : ℝ), RealRectangle Ω (H i) L A₀ T p (f i j) a) ∧
  (∀ k : ℕ, ∃ C > (0 : ℝ), ∀ᶠ i in atTop, ∀ j,
    RealJetBounds Ω (H i) T p (f i j) k (C*(H i)^(-C))) ∧
  ∀ K > (0 : ℝ), ∃ C > 0, ∀ᶠ i in atTop, ∀ j, RealSmall Ω (H i) p (f i j) (C*(H i)^K)

/-- The continuation is pinned by *every real Y* in the disk. Its operator
is P(d,h,U h + h w) = P(d,h,U h) + 2w with the physical Neumann condition.
The real identity and the odd quotient also determine the scale inside gaps. -/
def GraphSpectrum (d : Data N) (U : Family N) (H L T p b : ℝ)
    (χ : ScalarChart N) (F : ℝ → ℂ → ℂ) :=
  ∀ t ∈ timeBox H p,
    let h := timeH H t
    let r := H^b
    DiskAt F χ.m t r ∧ SplitScale F χ.m χ.s t r ∧
    (∀ Y : ℂ, ‖Y‖ < r → ContDiffAt ℝ ∞ (Function.uncurry F) (t,Y)) ∧
    ∀ Y : ℝ, |Y| < r →
      F t (Y : ℂ) = (χ.μ t Y : ℂ) ∧
      ∃! x : ℝ, |x| ≤ H^T ∧ χ.Y t x = Y ∧ ScalarGraph d U H t x χ.toRealChart ∧
        Same d (χ.u t Y) (lift U h (χ.w t x)) ∧
        OnlyLevel d h (lift U h (χ.w t x)) (H^L/3) (χ.μ t Y)

/-- One completion for the whole germ. All time derivatives of the scale,
and of the holomorphic level on a smaller disk, have a first data derivative
at the center, uniformly over every base-direction index and the full window. -/
def SpectralPaths {ι : Type} (H : ℕ → ℝ) (L T p b : ℝ) (f : ℕ → ι → RealPath N)
    (χ : ℕ → ι → ℝ → ScalarChart N) (F : ℕ → ι → VarLevel) :=
  (∀ᶠ i in atTop, ∀ j, ∀ᶠ a in 𝓝 (0 : ℝ),
    (χ i j a).toRealChart = (f i j).graph a ∧
    GraphSpectrum ((f i j).data a) ((f i j).ref a) (H i) L T p b (χ i j a) (F i j a)) ∧
  (∀ ε > (0 : ℝ), ∀ᶠ i in atTop, ∀ j, ∀ t ∈ timeBox (H i) p, |(χ i j 0).s t - 1| ≤ ε) ∧
  (∀ k : ℕ, ∃ C > (0 : ℝ), ∀ᶠ i in atTop, ∀ j,
    FirstBound (timeBox (H i) p) (fun a => iteratedDeriv k (χ i j a).s) (C*(H i)^(-C))) ∧
  ∀ k l : ℕ, ∃ C > (0 : ℝ), ∀ᶠ i in atTop, ∀ j,
    FirstBound (timeBox (H i) p ×ˢ Metric.closedBall (0 : ℂ) ((H i)^b/2))
      (fun a z => iteratedDeriv k (fun t => iteratedDeriv l (F i j a t) z.2) z.1)
      (C*(H i)^(-C))

/-- The fixed chart itself satisfies the real preconditions. Every admissible
direction through that chart uses its very same s, μ, lifted field and
holomorphic level at a = 0. The power b is chosen before the directions. -/
def ThroughChart (d : Data N) (U : Family N) (H : ℕ → ℝ) (L A₀ T p : ℝ)
    (χ : ℕ → ScalarChart N) :=
  RealPaths d.Ω H L A₀ T p (fun i (_ : Unit) =>
    ⟨fun _ => d, fun _ => U, fun _ => (χ i).toRealChart⟩) ∧
  ∃ b > (0 : ℝ), ∃ F : ℕ → ℝ → ℂ → ℂ,
    (∀ᶠ i in atTop, GraphSpectrum d U (H i) L T p b (χ i) (F i)) ∧
    ∀ (ι : Type) (f : ℕ → ι → RealPath N), RealPaths d.Ω H L A₀ T p f →
      (∀ i j, (f i j).data 0 = d ∧ (f i j).ref 0 = U ∧ (f i j).graph 0 = (χ i).toRealChart) →
      ∃ X G, (∀ i j, X i j 0 = χ i ∧ G i j 0 = F i) ∧ SpectralPaths H L T p b f X G

/-- Theorem 6.1 and Lemma 6.2 on one final window, with a single simultaneous
choice of the real reduction, true spectral branch and positive scale. -/
def JointScalarReduction (d : Data N) (D : Set (E N)) (U : Family N)
    (H : ℕ → ℝ) (L A₀ : ℝ) :=
  ∃ T₀ > 0, ∀ M θ, Orders M θ → T₀ < m₀ M θ → ∀ᶠ B in atTop, ∀ᶠ pwr in atTop,
    ∃ T : ℝ, 0 < T ∧ T < m₀ M θ ∧ ∃ χ e,
      ScalarSequence d D U H L A₀ B M θ T pwr χ e ∧ ThroughChart d U H L A₀ T pwr χ

end Corner
