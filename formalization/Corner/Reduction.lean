module
public import Corner.Actual

@[expose] public noncomputable section
namespace Corner
open Set Filter MeasureTheory Topology
open scoped ContDiff Classical InnerProductSpace
set_option autoImplicit false
variable {N : ℕ}

/-! Theorem 5.3. Closed spectral band, global modified equation and full inertia.
No simplicity of the band or positivity of its complement is imposed. -/

variable {k : ℕ}

def synth (e : Fin k → Field N) (x : E k) : Field N :=
  fun y => ∑ i, x i * e i y

def analyze (d : Data N) (e : Fin k → Field N) (f : Field N) : E k :=
  WithLp.toLp 2 (fun i => Pairing d (e i) f)

def projection (d : Data N) (e : Fin k → Field N) (f : Field N) :=
  synth e (analyze d e f)

def SpectralFrame (d : Data N) (h : ℝ) (U : Field N) (S : Set ℝ) (e : Fin k → Field N) :=
  Count d h U S k ∧
  (∀ i, ∃ b ∈ S, Mode d h U b (e i)) ∧
  ∀ i j, i ≠ j → Pairing d (e i) (e j) = 0

/-- f is the square continued by the two tangents at ±b. -/
def clippedSquare (b t : ℝ) := if |t| ≤ b then t^2 else 2*b*|t|-b^2

def modified (d : Data N) (h b : ℝ) (U : Family N) (w : Field N) :=
  residual d U h + clippedSquare b ∘ w

def lift (U : Family N) (h : ℝ) (w : Field N) : Field N := U h + h • w

/-- Solve the complement equation without postulating an abstract inverse.
P(w-Ex)=-Q(R+f(w)), E*w=x and the exact Neumann boundary condition. -/
def Complement (d : Data N) (h b : ℝ) (U : Family N) (e : Fin k → Field N)
    (x : E k) (w : Field N) :=
  ClassicalField d w ∧ analyze d e w = x ∧
    ∀ y ∈ d.Ω, P d h (U h) (w - synth e x) y =
      projection d e (modified d h b U w) y - modified d h b U w y

def GlobalGraph (d : Data N) (h b : ℝ) (U : Family N) (e : Fin k → Field N)
    (w : E k → Field N) (G : E k → E k) :=
  ∀ x, Complement d h b U e x (w x) ∧
    (∀ y, Complement d h b U e x y → Same d y (w x)) ∧
    G x = analyze d e (P d h (U h) (synth e x) + modified d h b U (w x))

/-- This test does not assume that the lift solves the original PDE. -/
def Retained (d : Data N) (h b B : ℝ) (M : ℕ) (θ : ℝ) (U : Family N)
    (w : E k → Field N) (G : E k → E k) (x : E k) :=
  G x = 0 ∧ (∀ y ∈ d.closed, |w x y| < b) ∧ Bounds d B M θ h (lift U h (w x))

/-- Real symmetric Jacobian, using Mathlib's eigenvalue list with multiplicity. -/
def FiniteInertia (J : E k →L[ℝ] E k) (n z : ℕ) :=
  ∃ hs : LinearMap.IsSymmetric J.toLinearMap,
    ∃ hk : Module.finrank ℝ (E k) = k,
      ({i | hs.eigenvalues hk i < 0} : Set (Fin k)).ncard = n ∧
      Module.finrank ℝ (LinearMap.ker J.toLinearMap) = z

def LocalBranch (d : Data N) (h : ℝ) (u : Field N) :=
  ∃ a > 0, ∃ b > 0, ∃ f : Family N, Same d (f h) u ∧
    ∀ t : ℝ, |t-h| < a → Solves d t (f t) ∧ Close d 2 b (f t) u ∧
      (∀ x ∈ d.closed, ContDiffAt ℝ ∞ (Function.uncurry f) (t,x)) ∧
      ∀ v, Solves d t v → Close d 2 b v u → Same d v (f t)

def LiftInertia (d : Data N) (h : ℝ) (u : Field N) (J : E k →L[ℝ] E k) (off : ℕ) :=
  ∃ n z, FiniteInertia J n z ∧ Inertia d h u (off+n) z ∧
    (Function.Bijective J → LocalBranch d h u)

/-- The lifted zero set and its inverse, including the empty spectral band k=0. -/
def ReductionAt (d : Data N) (D : Set (E N)) (U : Family N)
    (B : ℝ) (M : ℕ) (θ L h : ℝ) :=
  let a := h^L
  let b := a/4
  ∃ k off : ℕ, ∃ e : Fin k → Field N,
    SpectralFrame d h (U h) (Icc (-a) a) e ∧ Count d h (U h) (Iio (-a)) off ∧
    ∃ w : E k → Field N, ∃ G : E k → E k, GlobalGraph d h b U e w G ∧
      (∀ x, Retained d h b B M θ U w G x →
        let u := lift U h (w x)
        Layer d D B M θ h u ∧ AnalyticAt ℝ G x ∧
        LiftInertia d h u (fderiv ℝ G x) off) ∧
      ∀ u, Layer d D B M θ h u →
        ∃! x, Retained d h b B M θ U w G x ∧ Same d u (lift U h (w x))

end Corner
