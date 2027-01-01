module
public import Corner.Control

@[expose] public noncomputable section
namespace Corner
open Set Filter MeasureTheory Topology
open scoped ContDiff Classical InnerProductSpace
set_option autoImplicit false
variable {N : ℕ}

/-! §§3–4. Tangential recovery, the effective operator and comparison of true
and reference spectra. Indices begin at one throughout. -/

def Automatic (d : Data N) (R : Set (E N) → Family N) (B : ℝ) (M : ℕ) (θ : ℝ) :=
  ∃ C > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ u, Member d B M θ h u →
    (∃! D, Label d D ∧ ProfileSign d D u) ∧
    ∀ D, Label d D → ProfileSign d D u → SupLE d (u - R D h) (C*h^(1+m₀ M θ))

def Converse (d : Data N) (R : Set (E N) → Family N) (B : ℝ) (M : ℕ) (θ : ℝ) :=
  ∃ c > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ D, Label d D → ∀ u, Solves d h u →
    SupLE d (u - R D h) (c*h^(1+m₀ M θ)) → Layer d D B M θ h u

/-- Laplace–Beltrami operator via the trace of the induced Hessian. -/
def surfaceLap (d : Data N) (f : Field N) (y : E N) :=
  ∑ i : Fin N, cov d f 2 y (fun _ => EuclideanSpace.single i 1)

def beta (v : Normal) (d : Data N) (W : Coeff N) (y : E N) :=
  2 * ∫ s, W 1 y s * (fiber v d y s)^2

def effective (v : Normal) (d : Data N) (W : Coeff N) (h : ℝ) (f : Field N) (y : E N) :=
  -(h^2)*surfaceLap d f y + (h*beta v d W y - alpha v d y) * f y

def surfacePair (D : Set (E N)) (f g : Field N) := ∫ y in D, f y * g y ∂area N

def SurfaceMode (v : Normal) (d : Data N) (D : Set (E N)) (W : Coeff N)
    (h b : ℝ) (f : Field N) :=
  Smooth D f ∧ surfacePair D f f = 1 ∧ ∀ y ∈ D, effective v d W h f y = b*f y

def SurfaceCount (v : Normal) (d : Data N) (D : Set (E N)) (W : Coeff N)
    (h : ℝ) (S : Set ℝ) (n : ℕ) :=
  IsGreatest {k : ℕ | ∃ b : Fin k → ℝ, ∃ e : Fin k → Field N,
    (∀ i, b i ∈ S ∧ SurfaceMode v d D W h (b i) (e i)) ∧
    ∀ i j, i ≠ j → surfacePair D (e i) (e j) = 0} n

def SurfaceOrdered (v : Normal) (d : Data N) (D : Set (E N)) (W : Coeff N)
    (h : ℝ) (i : ℕ) (b : ℝ) :=
  (∃ f, SurfaceMode v d D W h b f) ∧
  ∃ m n, SurfaceCount v d D W h (Iio b) m ∧ SurfaceCount v d D W h (Iic b) n ∧ m < i ∧ i ≤ n

def CompareAt (v : Normal) (d : Data N) (D : Set (E N)) (W : Coeff N)
    (h c e : ℝ) (u : Field N) :=
  ∀ i : ℕ, 0 < i → ∃ b a, Ordered d h u i b ∧ SurfaceOrdered v d D W h i a ∧
    (min b a ≤ c → |b-a| ≤ e)

def BothCounts (v : Normal) (d : Data N) (D : Set (E N)) (h : ℝ) (u : Field N) (b : ℝ) :=
  ∃ n z, Inertia d h u n z ∧ |(n : ℝ) - leading v d D h| ≤ b ∧
    |(n : ℝ) + z - leading v d D h| ≤ b

/-- The comparison has two regimes for distance to the reference. The relative
o(1) conclusion is stated without demanding a full family of exact solutions. -/
def Comparison (v : Normal) (d : Data N) (D : Set (E N)) (U : Family N) (W : Coeff N) :=
  (D = ∅ → ∃ c > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ b, Level d h (U h) b → c ≤ b) ∧
  (D.Nonempty →
    (∃ c > 0, ∃ C > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ),
      CompareAt v d D W h c (C*h^2) (U h) ∧
      ∀ u, Solves d h u → ∀ δ ∈ Icc 0 (c/4), SupLE d (u - U h) (h*δ) →
        CompareAt v d D W h (c/2) (C*h^2+2*δ) u) ∧
    (∀ b > (0 : ℝ), ∃ C > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ u, Solves d h u →
      SupLE d (u - U h) (b*h^2) →
        BothCounts v d D h u (C*h^(1-((N-1 : ℕ) : ℝ)))) ∧
    ∀ ε > (0 : ℝ), ∃ δ > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ u, Solves d h u →
      SupLE d (u - U h) (h*δ) → BothCounts v d D h u (ε * leading v d D h))

def jac (d : Data N) (y : E N) (r : ℝ) :=
  LinearMap.det (LinearMap.id + r • (fderiv ℝ d.normal y).toLinearMap)

/-- I* after the unitary h-rescaling and exact fibre normalization. -/
def compressed (v : Normal) (d : Data N) (χ : Line) (h : ℝ) (ψ : Field N) (y : E N) :=
  let a := fun s => χ (h*s) * fiber v d y s
  (∫ s, a s * Real.sqrt (h*jac d y (h*s)) * ψ (d.atR y (h*s))) /
    Real.sqrt (∫ s, (a s)^2)

def speedForm (d : Data N) (U : Family N) (h : ℝ) (ψ : Field N) :=
  Pairing d ψ (fun x => logD 1 (fun b => P d b (U b) ψ x) h)

def Speed (v : Normal) (d : Data N) (D : Set (E N)) (U : Family N) :=
  ∃ χ, Cut χ d.r₀ ∧ ∃ c > 0, ∃ C > 0,
    (∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ l, |l| ≤ c → ∀ ψ, Mode d h (U h) l ψ →
      let f := compressed v d χ h ψ
      |surfacePair D f f - 1| ≤ C*h^2 ∧
      |speedForm d U h ψ - 2*(∫ y in D, (alpha v d y + l)*(f y)^2 ∂area N)| ≤ C*h) ∧
    (∃ ε > 0, ∃ b : ℕ → Line, ∀ i, 0 < i →
      LocallyLipschitzOn (Ioo 0 ε) (b i) ∧
      (∀ h ∈ Ioo 0 ε, Ordered d h (U h) i (b i h)) ∧
      ∀ᵐ h ∂volume.restrict (Ioo 0 ε), |b i h| ≤ c →
        DifferentiableAt ℝ (b i) h ∧ c ≤ h*deriv (b i) h ∧ h*deriv (b i) h ≤ C) ∧
    (∀ᶠ H in 𝓝[>] (0 : ℝ), ∀ τ ∈ Ioo 0 c,
      volume.real {h ∈ Icc H (2*H) | ∃ l, Level d h (U h) l ∧ |l| ≤ τ} ≤
        C * H ^ (1 - ((N-1 : ℕ) : ℝ)) * τ)

/-- Reference or a true solution flat to it, at the same h. -/
def LocalChoice (S : Set ℝ) (d : Data N) (D : Set (E N)) (U u : Family N) :=
  u = U ∨ ((∀ᶠ h in 𝓝[>] (0 : ℝ), h ∈ S → Solves d h (u h) ∧ ProfileSign d D (u h)) ∧
    ∀ K > (0 : ℝ), ∃ C > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ), h ∈ S → SupLE d (u h-U h) (C*h^(K+1)))

def SeparatedAt (d : Data N) (h : ℝ) (u : Field N) (a L : ℝ) :=
  Count d h u {a} 1 ∧ ∀ b, Level d h u b → b ≠ a → h^L ≤ |a-b|

def SpatialBound (S : Set (E N)) (f : Field N) (k : ℕ) (b : ℝ) :=
  ∀ x ∈ S, ‖iteratedFDeriv ℝ k f x‖ ≤ b

/-- Choose the sign once from the overlap on the fixed common tube.
Neither the spatial order nor the desired flat power enters this definition. -/
def overlapSign (T : Set (E N)) (u w : Field N) : ℝ :=
  if (∫ x in T, u x * w x) < 0 then -1 else 1

def AgreeModes (d e : Data N) (T : Set (E N)) (u w : Field N) (k : ℕ) (b : ℝ) :=
  let σ := overlapSign T u w
  Smooth d.Ω u ∧ Smooth e.Ω w ∧ 0 < σ * (∫ x in T, u x * w x) ∧
    SpatialBound (d.Ω \ T) u k b ∧ SpatialBound (e.Ω \ T) w k b ∧
    SpatialBound T (u - σ • w) k b

/-- An ordered branch at a simple reference level. The derivative is
in log h. The equation is evaluated at fixed physical spatial points. -/
def SimpleSpeed (d : Data N) (U : Family N) (h : ℝ) (i : ℕ) (ψ : Field N) (l : Line) :=
  ContDiffAt ℝ ∞ l h ∧ (∀ᶠ r in 𝓝 h, Ordered d r (U r) i (l r)) ∧
    HasDerivAt (fun t => l (timeH h t)) (speedForm d U h ψ) 0 ∧
    logD 1 l h = speedForm d U h ψ

def CompareSimple (d e : Data N) (T : Set (E N)) (U V : Family N)
    (u w : Field N) (h c L : ℝ) (k : ℕ) (err : ℝ) :=
  ∀ i a b, Ordered d h u i a → Ordered e h w i b → min a b ≤ c →
    (SeparatedAt d h u a L ∨ SeparatedAt e h w b L) →
    Count d h u {a} 1 ∧ Count e h w {b} 1 ∧
    ∀ ψ φ, Mode d h u a ψ → Mode e h w b φ →
      AgreeModes d e T ψ φ k err ∧
      (Same d u (U h) → Same e w (V h) →
        |speedForm d U h ψ - speedForm e V h φ| ≤ err ∧
        ∃ l m, l h = a ∧ m h = b ∧ SimpleSpeed d U h i ψ l ∧ SimpleSpeed e V h i φ m ∧
          |logD 1 l h - logD 1 m h| ≤ err)

/-- (4.8), including simple levels isolated on either side and actual
logarithmic derivatives for references. The tube is common to all orders. -/
def LocalSpectrum (S : Set ℝ) (d e : Data N) (D : Set (E N)) (U V u w : Family N) :=
  ∃ c > 0, ∃ r ∈ Ioo 0 (min d.r₀ e.r₀),
    let T := d.tube D (Ioo (-r) r)
    T = e.tube D (Ioo (-r) r) ∧
    (∀ K > (0 : ℝ), ∃ C > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ), h ∈ S → LowClose d e h (u h) (w h) c (C*h^K)) ∧
    ∀ L > (0 : ℝ), ∀ k : ℕ, ∀ K > (0 : ℝ), ∃ C > 0,
      ∀ᶠ h in 𝓝[>] (0 : ℝ), h ∈ S →
        CompareSimple d e T U V (u h) (w h) h c L k (C*h^K)

end Corner
