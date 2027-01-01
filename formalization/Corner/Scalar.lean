module
public import Corner.Reduction
public import Corner.Control

@[expose] public noncomputable section
namespace Corner
open Set Filter MeasureTheory Topology
open scoped ContDiff Classical InnerProductSpace
set_option autoImplicit false
variable {N : ℕ}

/-! The isolated real mode, exact complement graph and uniform relative estimates. -/

/-- Scalar functions and fields only. All differential, projection, regularity
and classification requirements are specified below as conclusions. -/
structure RealChart (N : ℕ) where
  b : Line
  ψ : Family N
  z : ℝ → ℝ → Field N
  G : ℝ → Line
  Y : ℝ → Line
  m : Line
  u : ℝ → ℝ → Field N

/-- The spectral outputs are selected after the real graph has been given. -/
structure ScalarChart (N : ℕ) extends RealChart N where
  μ : ℝ → Line
  s : Line

def RealChart.w (χ : RealChart N) (t x : ℝ) : Field N := x • χ.ψ t + χ.z t x
def RealChart.M₃ (χ : RealChart N) (d : Data N) (t : ℝ) := cube d (χ.ψ t)
def ScalarChart.normalized (χ : ScalarChart N) (t : ℝ) := χ.m t / χ.s t

/-- (5.4) in a real rank-one frame. Projection is exact at every point of
the rectangle, including amplitudes which do not solve the PDE. -/
def ScalarGraph (d : Data N) (U : Family N) (H t x : ℝ) (χ : RealChart N) :=
  let h := timeH H t
  let w := χ.w t x
  let g := P d h (U h) w + residual d U h + (fun y => (w y)^2)
  ClassicalField d (χ.z t x) ∧ Pairing d (χ.ψ t) (χ.z t x) = 0 ∧
  χ.G t x = Pairing d (χ.ψ t) g ∧ (∀ y ∈ d.Ω, g y = χ.G t x * χ.ψ t y) ∧
  ContDiffAt ℝ ∞ (Function.uncurry χ.G) (t,x) ∧ AnalyticAt ℝ (χ.G t) x ∧
  (∀ y ∈ d.closed, ContDiffAt ℝ ∞
    (fun p : (ℝ × ℝ) × E N => χ.z p.1.1 p.1.2 p.2) ((t,x),y) ∧
    AnalyticAt ℝ (fun b => χ.z t b y) x) ∧
  ContDiffAt ℝ ∞ (Function.uncurry χ.Y) (t,x) ∧ 0 < deriv (χ.Y t) x ∧
  χ.M₃ d t * χ.G t x = χ.m t + (χ.Y t x)^2 ∧
  Same d (χ.u t (χ.Y t x)) (lift U h w)

/-- Exactly one interior minimum of M₃G. The full interval in x is used. -/
def Minimum (d : Data N) (U : Family N) (H t r : ℝ) (χ : RealChart N) :=
  let f := fun x => χ.M₃ d t * χ.G t x
  StrictConvexOn ℝ (Icc (-r) r) f ∧
    (∀ x : ℝ, |x| ≤ r → ScalarGraph d U H t x χ) ∧
    (∃ x₀ : ℝ, |x₀| < r ∧ f x₀ = χ.m t ∧
      ∀ x : ℝ, |x| ≤ r → x ≠ x₀ → χ.m t < f x) ∧
    (∀ Y : ℝ, Y^2 = -χ.m t → ∃! x, |x| ≤ r ∧ χ.G t x = 0 ∧ χ.Y t x = Y)

def ContinueMode (d : Data N) (U : Family N) (H t : ℝ) (χ : RealChart N) :=
  let h := timeH H t
  ContDiffAt ℝ ∞ χ.b t ∧
  (∀ y ∈ d.closed, ContDiffAt ℝ ∞ (Function.uncurry χ.ψ) (t,y)) ∧
  Mode d h (U h) (χ.b t) (χ.ψ t) ∧ Count d h (U h) {χ.b t} 1 ∧ 0 < χ.M₃ d t

/-- (6.3) and the squared separation identity (6.10), both in physical
normalizations. No division by Y is used at a singularity. -/
def RootEstimates (d : Data N) (H t L e : ℝ) (χ : ScalarChart N) :=
  let h := timeH H t
  (∀ Y, Y^2 = -χ.m t →
    OnlyLevel d h (χ.u t Y) (H^L/3) (χ.μ t Y) ∧ |χ.μ t Y - 2*Y| ≤ e*|Y| ∧
      (Y ≠ 0 → 0 < χ.μ t Y * Y)) ∧
  (χ.m t < 0 →
    let y := Real.sqrt (-χ.m t)
    let b := h * y / χ.M₃ d 0
    |norm₂ d (χ.u t y - χ.u t (-y)) - 2*b| ≤ e*b ∧
    (χ.μ t y - χ.μ t (-y))^2 = -16 * χ.normalized t)

def ScalarChart.separation (χ : ScalarChart N) (t : ℝ) :=
  let y := Real.sqrt (-χ.m t)
  χ.μ t y - χ.μ t (-y)

/-- Width is a relative estimate even if the positive maximum is flat. -/
def Centers (χ : ScalarChart N) (r e : ℝ) :=
  (∀ b : ℝ, |b| < r → (∀ t : ℝ, |t| ≤ r → χ.m t ≤ χ.m b) → 0 < χ.m b →
    let a := 2 * Real.sqrt (χ.m b) / deriv χ.b 0
    ∃ l u, GapEnds χ.m r l u ∧ |l-b+a| ≤ e*a ∧ |u-b-a| ≤ e*a) ∧
  (Two χ.m r → ∃ b : ℝ, |b| < r ∧
    ∀ t : ℝ, |t| ≤ r → t ≠ b → χ.separation b < χ.separation t)

def ScalarWindow (d : Data N) (D : Set (E N)) (U : Family N)
    (B : ℝ) (M : ℕ) (θ H L A₀ T pwr e : ℝ) (χ : ScalarChart N) :=
  let r := H^pwr
  (∃ n, Count d H (U H) (Iio (-(H^L/2))) n ∧
    Branches d D B M θ H r n χ.m χ.u) ∧
  0 < deriv χ.b 0 ∧ H^A₀ ≤ χ.M₃ d 0 ∧ |χ.b 0| < H^L/2 ∧
  (∀ c, Level d H (U H) c → c ≠ χ.b 0 → H^L ≤ |c|) ∧
  Centers χ r e ∧
  ∀ t : ℝ, |t| ≤ r →
    ContinueMode d U H t χ.toRealChart ∧ Minimum d U H t (H^T) χ.toRealChart ∧
    RootEstimates d H t L e χ ∧
    |iteratedDeriv 2 χ.m t + (deriv χ.b 0)^2/2| ≤ e ∧
    ContDiffAt ℝ ∞ χ.s t ∧ 0 < χ.s t ∧ |χ.s t - 1| ≤ e ∧
    |iteratedDeriv 2 χ.normalized t + (deriv χ.b 0)^2/2| ≤ e

/-- The fixed-data portion of Theorem 6.1 and Lemma 6.2. The error
sequence is common to all t, both signs and every root. -/
def ScalarSequence (d : Data N) (D : Set (E N)) (U : Family N)
    (H : ℕ → ℝ) (L A₀ B : ℝ) (M : ℕ) (θ T pwr : ℝ)
    (χ : ℕ → ScalarChart N) (e : ℕ → ℝ) :=
  (∀ i, 0 ≤ e i) ∧ Tendsto e atTop (𝓝 0) ∧
  SeqFlat H (fun i => (χ i).b 0) ∧ SeqFlat H (fun i => (χ i).m 0) ∧
  SeqFlat H (fun i => deriv (χ i).m 0) ∧
  (∀ᶠ i in atTop, ScalarWindow d D U B M θ (H i) L A₀ T pwr (e i) (χ i)) ∧
  ∀ j : ℕ, ∃ C > (0 : ℝ), ∀ᶠ i in atTop, ∀ t : ℝ, |t| ≤ (H i)^pwr →
    |iteratedDeriv j (χ i).s t| ≤ C*(H i)^(-C)

end Corner
