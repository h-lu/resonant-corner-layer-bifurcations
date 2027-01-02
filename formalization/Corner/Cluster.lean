module
public import Corner.Reduction

@[expose] public noncomputable section
namespace Corner
open Set Filter MeasureTheory Topology
open scoped ContDiff Classical InnerProductSpace
set_option autoImplicit false
variable {N : ℕ}

/-! Lemma 5.4. Weighted physical modes and smooth cluster charts.
The frame may rotate within a spectral subspace and need not diagonalize it. -/
variable {k : ℕ}

def PolynomialLog (c : Line) :=
  ∀ i : ℕ, ∃ C > (0 : ℝ), ∀ᶠ h in 𝓝[>] (0 : ℝ), |logD i c h| ≤ C*h^(-C)

def Multiplier (d : Data N) (b : Field N) (c : Line) :=
  Smooth d.closed b ∧ (∀ x ∈ d.closed, 0 < b x) ∧
  (∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < c h ∧ ContDiffAt ℝ ∞ c h) ∧
  PolynomialLog c ∧ PolynomialLog (fun h => (c h)⁻¹)

/-- Positive weight c_h b⁻². Over the paired-mode geometries c_h=((2π)^d h)⁻¹. -/
def weighted (d : Data N) (b : Field N) (c : Line) (h : ℝ) (u v : Field N) :=
  ∫ x in d.Ω, c h / (b x)^2 * u x * v x

def Tphys (d : Data N) (U : Family N) (b : Field N) (h : ℝ) (u : Field N) :=
  fun x => (b x)^2 * P d h (U h) u x

def WMode (d : Data N) (U : Family N) (b : Field N) (c : Line) (h l : ℝ) (u : Field N) :=
  ClassicalField d u ∧ weighted d b c h u u = 1 ∧ ∀ x ∈ d.Ω, Tphys d U b h u x = l*u x

def WCount (d : Data N) (U : Family N) (b : Field N) (c : Line) (h : ℝ) (S : Set ℝ) (n : ℕ) :=
  IsGreatest {m : ℕ | ∃ a : Fin m → ℝ, ∃ e : Fin m → Field N,
    (∀ i, a i ∈ S ∧ WMode d U b c h (a i) (e i)) ∧
    ∀ i j, i ≠ j → weighted d b c h (e i) (e j) = 0} n

def coeffs (d : Data N) (b : Field N) (c : Line) (h : ℝ) (e : Fin k → Field N)
    (u : Field N) : E k := WithLp.toLp 2 (fun i => weighted d b c h (e i) u)

def WFrame (d : Data N) (U : Family N) (b : Field N) (c : Line) (h : ℝ)
    (S : Set ℝ) (e : Fin k → Field N) :=
  WCount d U b c h S k ∧ (∀ i, ClassicalField d (e i)) ∧
  (∀ i j, weighted d b c h (e i) (e j) = if i = j then 1 else 0) ∧
  ∀ l ∈ S, ∀ u, WMode d U b c h l u → Same d (synth e (coeffs d b c h e u)) u

structure ClusterChart (N k : ℕ) where
  frame : ℝ → Fin k → Field N
  z : ℝ → E k → Field N
  G : ℝ → E k → E k

def ClusterChart.w (C : ClusterChart N k) (t : ℝ) (x : E k) := synth (C.frame t) x + C.z t x

def graphEnergy (d : Data N) (U : Family N) (b : Field N) (c : Line) (h : ℝ)
    (w : Field N) :=
  weighted d b c h w (Tphys d U b h w) / 2 +
    weighted d b c h (fun y => (b y)^2 * residual d U h y) w +
    c h * (∫ y in d.Ω, (w y)^3)/3

/-- Projected equation on the full small ball, including the nonlinear complement. -/
def ClusterEquation (d : Data N) (U : Family N) (b : Field N) (c : Line) (h t : ℝ)
    (C : ClusterChart N k) (x : E k) :=
  let w := C.w t x
  let g := fun y => Tphys d U b h w y + (b y)^2 * (residual d U h y + (w y)^2)
  ClassicalField d (C.z t x) ∧ coeffs d b c h (C.frame t) (C.z t x) = 0 ∧
  (∀ y ∈ d.Ω, g y = synth (C.frame t) (C.G t x) y) ∧
  C.G t x = coeffs d b c h (C.frame t) g ∧
  C.G t x = gradient (fun a => graphEnergy d U b c h (C.w t a)) x ∧
  ContDiffAt ℝ ∞ (Function.uncurry C.G) (t,x) ∧ AnalyticAt ℝ (C.G t) x ∧
  ∀ y ∈ d.closed, ContDiffAt ℝ ∞
    (fun p : (ℝ × E k) × E N => C.z p.1.1 p.1.2 p.2) ((t,x),y) ∧
    AnalyticAt ℝ (fun a => C.z t a y) x

def ClusterSlice (d : Data N) (U : Family N) (b : Field N) (c : Line) (H h t T C₀ : ℝ)
    (S : Set ℝ) (C : ClusterChart N k) :=
  WFrame d U b c h S (C.frame t) ∧
  (∀ i, ∀ y ∈ d.closed, ContDiffAt ℝ ∞ (fun p : ℝ × E N => C.frame p.1 i p.2) (t,y)) ∧
  (∀ u, Solves d h u → SupLE d (u - U h) (h*H^(T+C₀)) →
    ∃ x : E k, ‖x‖ ≤ H^T ∧ C.G t x = 0 ∧ Same d u (lift U h (C.w t x))) ∧
  ∃ off, WCount d U b c h (Iio 0 \ S) off ∧
    ∀ x : E k, ‖x‖ ≤ H^T → ClusterEquation d U b c h t C x ∧
      (C.G t x = 0 → Solves d h (lift U h (C.w t x)) ∧
        LiftInertia d h (lift U h (C.w t x)) (fderiv ℝ (C.G t) x) off)

/-- All fixed joint derivatives, allowing losses depending on the order. -/
def ChartBound (d : Data N) (C : ClusterChart N k) (i : ℕ) (t : ℝ) (x : E k) (a : ℝ) :=
  ‖iteratedFDeriv ℝ i (Function.uncurry C.G) (t,x)‖ ≤ a ∧
  ∀ y ∈ d.closed,
    ‖iteratedFDeriv ℝ i (fun p : (ℝ × E k) × E N => C.z p.1.1 p.1.2 p.2) ((t,x),y)‖ ≤ a ∧
    ∀ l, ‖iteratedFDeriv ℝ i (fun p : ℝ × E N => C.frame p.1 l p.2) (t,y)‖ ≤ a

def ChartFlat (d : Data N) (C : ClusterChart N k) (i : ℕ) (t a : ℝ) :=
  ∀ y ∈ d.closed,
    ‖iteratedFDeriv ℝ i (fun p : ℝ × E N => C.z p.1 0 p.2) (t,y)‖ ≤ a ∧
    ‖iteratedFDeriv ℝ i (fun p : ℝ × E N =>
      fderiv ℝ (fun x => C.z p.1 x p.2) 0) (t,y)‖ ≤ a

abbrev ComplexAmp (k : ℕ) := EuclideanSpace ℂ (Fin k)
def realAmp (x : E k) : ComplexAmp k := WithLp.toLp 2 (fun i => (x i : ℂ))

structure ComplexGraph (N k : ℕ) where
  z : ℝ → ComplexAmp k → E N → ℂ
  G : ℝ → ComplexAmp k → ComplexAmp k

def complexSynth (e : Fin k → Field N) (x : ComplexAmp k) (y : E N) :=
  ∑ i, x i * (e i y : ℂ)

/-- Complexification of the same projected equation. The frame is real.
The nonlinearity is a square, with no conjugation. -/
def ComplexEquation (d : Data N) (U : Family N) (b : Field N) (c : Line)
    (h t : ℝ) (C : ClusterChart N k) (F : ComplexGraph N k) (x : ComplexAmp k) :=
  let z := F.z t x
  let w := complexSynth (C.frame t) x + z
  let a := fun y => (z y).re
  let a' := fun y => (z y).im
  ClassicalField d a ∧ ClassicalField d a' ∧
  coeffs d b c h (C.frame t) a = 0 ∧ coeffs d b c h (C.frame t) a' = 0 ∧
  ∀ y ∈ d.Ω,
    let Pw := (P d h (U h) (fun q => (w q).re) y : ℂ) +
      Complex.I * (P d h (U h) (fun q => (w q).im) y : ℂ)
    (b y : ℂ)^2 * (Pw + (residual d U h y : ℂ) + (w y)^2) =
      complexSynth (C.frame t) (F.G t x) y

open scoped BoundedContinuousFunction

/-- Holomorphy in amplitude in the actual uniform norm of every spatial
jet, including fixed time derivatives. All jets come from the same field. -/
def AnalyticJets (d : Data N) (F : ComplexGraph N k) (t r : ℝ) :=
  ∀ j l : ℕ, ∃ J : ComplexAmp k → (↥d.closed →ᵇ (E N [×l]→L[ℝ] ℂ)),
    ∀ x, ‖x‖ < r →
      AnalyticAt ℂ J x ∧ AnalyticAt ℂ (fun a => iteratedDeriv j (fun u => F.G u a) t) x ∧
      ∀ y : ↥d.closed, J x y =
        iteratedFDeriv ℝ l (fun z => iteratedDeriv j (fun u => F.z u x z) t) y.val

def ComplexSlice (d : Data N) (U : Family N) (b : Field N) (c : Line) (h t r : ℝ)
    (C : ClusterChart N k) (F : ComplexGraph N k) :=
  AnalyticJets d F t (2*r) ∧
  (∀ x : E k, ‖x‖ ≤ r → F.G t (realAmp x) = realAmp (C.G t x) ∧
    ∀ y ∈ d.closed, F.z t (realAmp x) y = (C.z t x y : ℂ)) ∧
  ∀ x, ‖x‖ < 2*r → ComplexEquation d U b c h t C F x ∧
    ContDiffAt ℝ ∞ (Function.uncurry F.G) (t,x) ∧
    ∀ y ∈ d.closed, ContDiffAt ℝ ∞
      (fun p : (ℝ × ComplexAmp k) × E N => F.z p.1.1 p.1.2 p.2) ((t,x),y)

def ComplexBound (d : Data N) (F : ComplexGraph N k) (i : ℕ) (t r a : ℝ) :=
  ∀ x : ComplexAmp k, ‖x‖ < 2*r →
    ‖iteratedFDeriv ℝ i (Function.uncurry F.G) (t,x)‖ ≤ a ∧
    ∀ y ∈ d.closed, ‖iteratedFDeriv ℝ i
      (fun p : (ℝ × ComplexAmp k) × E N => F.z p.1.1 p.1.2 p.2) ((t,x),y)‖ ≤ a

def ClusterGraphs (d : Data N) (U : Family N) (b : Field N) (c : Line)
    (H : ℕ → ℝ) (k : ℕ → ℕ) (S : ℕ → Set ℝ) (move : Bool) :=
  ∃ T > (0 : ℝ), ∃ C₀ > (0 : ℝ), ∃ p > (0 : ℝ),
  ∃ C : ∀ i, ClusterChart N (k i), ∃ F : ∀ i, ComplexGraph N (k i),
    (∀ᶠ i in atTop, ∀ t : ℝ, |t| ≤ (H i)^p →
      let h := if move then timeH (H i) t else H i
      ClusterSlice d U b c (H i) h t T C₀ (S i) (C i) ∧
      ComplexSlice d U b c h t ((H i)^T) (C i) (F i)) ∧
    (∀ l : ℕ, ∃ a > (0 : ℝ), ∀ᶠ i in atTop, ∀ t : ℝ, |t| ≤ (H i)^p →
      ComplexBound d (F i) l t ((H i)^T) (a*(H i)^(-a)) ∧
      ∀ x : E (k i), ‖x‖ ≤ (H i)^T → ChartBound d (C i) l t x (a*(H i)^(-a))) ∧
    ∀ l : ℕ, ∀ K > (0 : ℝ), ∃ a > 0, ∀ᶠ i in atTop, ∀ t : ℝ, |t| ≤ (H i)^p →
      ChartFlat d (C i) l t (a*(H i)^K)

def Clusters (d : Data N) (U : Family N) (b : Field N) (c : Line)
    (H : ℕ → ℝ) (k : ℕ → ℕ) (L : ℝ) :=
  ∀ᶠ i in atTop, let a := (H i)^L
    WCount d U b c (H i) (Icc (-a/4) (a/4)) (k i) ∧
    ∀ l u, WMode d U b c (H i) l u → |l| ≤ a/4 ∨ a ≤ |l|

def FixedClusters (d : Data N) (U : Family N) (b : Field N) (c : Line)
    (H : ℕ → ℝ) (k : ℕ → ℕ) (L : ℝ) (S : ℕ → Set ℝ) :=
  ∃ R > (0 : ℝ), ∀ᶠ i in atTop,
    S i ⊆ Icc (-R) R ∧ WCount d U b c (H i) (S i) (k i) ∧
    ∀ l u, WMode d U b c (H i) l u → l ∉ S i →
      (H i)^L ≤ |l| ∧ ∀ a ∈ S i, (H i)^L ≤ |l-a|

end Corner
