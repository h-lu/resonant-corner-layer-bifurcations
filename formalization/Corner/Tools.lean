module
public import Corner.Comparison
public import Corner.Sphere

@[expose] public noncomputable section
namespace Corner
open Set Filter MeasureTheory Topology
open scoped ContDiff Classical InnerProductSpace
set_option autoImplicit false
variable {N : ℕ}

/-! Normal inversion with tail coefficients and finite-slice transversality. -/

abbrev Bundle (N : ℕ) := E N → Line

def BundleSmooth (d : Data N) (f : Bundle N) :=
  ∀ y ∈ d.surface, ∀ s, ContDiffAt ℝ ∞ (Function.uncurry f) (y,s)

def Mixed (d : Data N) (f : Bundle N) (i j : ℕ) (y : E N) (s : ℝ) :=
  covNorm d (fun z => iteratedDeriv j (f z) s) i y

def Rapid (d : Data N) (f : Bundle N) :=
  ∀ i j k : ℕ, ∃ C > 0, ∀ y ∈ d.surface, ∀ s : ℝ,
    (1+|s|)^k * Mixed d f i j y s ≤ C

abbrev TailSeries (N : ℕ) := ℝ → ℕ → Field N

/-- A separate descending series for each sign, with symbol estimates. -/
def HasTails (d : Data N) (f : Bundle N) (m : ℤ) (a : TailSeries N) :=
  ∀ σ : ℝ, (σ = -1 ∨ σ = 1) →
    (∀ k, Smooth d.surface (a σ k)) ∧
    ∀ l i j : ℕ, ∃ C > 0, ∀ y ∈ d.surface, ∀ s : ℝ, 1 ≤ σ*s →
      Mixed d (fun z t => f z t - ∑ k ∈ Finset.range l, a σ k z * |t|^(m-(k : ℤ)))
        i j y s ≤ C*|s|^(m-(l : ℤ)-(j : ℤ))

/-- Coefficient identity for (-∂²+2κ|s|)Y=f, up to exponentially decaying terms. -/
def Division (d : Data N) (m : ℤ) (a b : TailSeries N) :=
  ∀ σ : ℝ, (σ = -1 ∨ σ = 1) → ∀ k : ℕ, ∀ y ∈ d.surface,
    let t := (m : ℝ) + 2 - k
    2*d.κ y * b σ k y = a σ k y +
      if 3 ≤ k then t*(t-1)*b σ (k-3) y else 0

def NormalSolve (v : Normal) (d : Data N) (D : Set (E N)) (f Y : Bundle N) :=
  BundleSmooth d Y ∧ ∀ y ∈ d.surface, PolynomialGrowth (Y y) ∧
    ∀ s, A (W₀ v d D y) (Y y) s = f y s

def NormalInverse (v : Normal) (d : Data N) (D : Set (E N)) :=
  ∀ f : Bundle N, BundleSmooth d f → ∀ m a, HasTails d f m a →
    ∃ Y, NormalSolve v d D f Y ∧
      (∀ y ∈ d.surface, ∀ w : Line, ContDiff ℝ 2 w → PolynomialGrowth w →
        (∀ s, A (W₀ v d D y) w s = f y s) → w = Y y) ∧
      (∃ b, HasTails d Y (m-1) b ∧ Division d m a b) ∧ (Rapid d f → Rapid d Y)

def ShiftedSolve (V f u : Line) (b : ℝ) :=
  ContDiff ℝ 2 u ∧ Integrable (fun s => (u s)^2) ∧ ∀ s, A V u s + b*u s = f s

/-- Relative to the interface. An open ambient set supplies an actual
neighbourhood in both the tangential and the parameter variables. -/
def overSurface {X : Type} (d : Data N) (O : Set (E N × X)) :=
  {z ∈ O | z.1 ∈ d.surface}

/-- All seminorms of the forcing, including the shift derivatives,
are locally bounded on a neighbourhood, with one constant on each compact. -/
def BundleRapid (d : Data N) (O : Set (E N × ℝ)) (f : ℝ → Bundle N) :=
  (∀ z ∈ overSurface d O, ∀ s, ContDiffAt ℝ ∞
    (fun p : (E N × ℝ) × ℝ => f p.1.2 p.1.1 p.2) (z,s)) ∧
  ∀ K ⊆ overSurface d O, IsCompact K → ∀ i j k l : ℕ, ∃ C > 0, ∀ z ∈ K, ∀ s : ℝ,
    (1+|s|)^k * Mixed d (fun y t => iteratedDeriv l (fun b => f b y t) z.2) i j z.1 s ≤ C

def OrthogonalLine (φ f : Line) :=
  Integrable (fun s => f s * φ s) ∧ (∫ s, f s * φ s) = 0

def ShiftedInverse (v : Normal) (d : Data N) (D : Set (E N)) :=
  (∀ O : Set (E N × ℝ), IsOpen O → ∀ K ⊆ overSurface d O, IsCompact K →
    (∀ z ∈ K, ¬ ∃ w, LineMode (W₀ v d D z.1) (-z.2) w) →
    ∀ f, BundleRapid d O f → ∃ V ⊆ O, IsOpen V ∧ K ⊆ overSurface d V ∧
      ∃ Y, BundleRapid d V Y ∧ ∀ z ∈ overSurface d V,
        let eqn := fun u => ShiftedSolve (W₀ v d D z.1) (f z.2 z.1) u z.2
        eqn (Y z.2 z.1) ∧ ∀ w, eqn w → w = Y z.2 z.1) ∧
  (∀ f, BundleSmooth d f → Rapid d f → (∀ y ∈ D, (∫ s, f y s * fiber v d y s) = 0) →
    ∃ Y, BundleSmooth d Y ∧ Rapid d Y ∧ ∀ y ∈ D,
      let eqn := fun u => ShiftedSolve (W₀ v d D y) (f y) u (alpha v d y) ∧
        OrthogonalLine (fiber v d y) u
      eqn (Y y) ∧ ∀ w, eqn w → w = Y y)

section Parameters

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Mixed derivatives use arbitrary unit directions in the parameter space
and intrinsic tensor norms on the hypersurface. -/
def ParamMixed (d : Data N) (f : E N × X → Line) (i j l : ℕ)
    (z : E N × X) (s : ℝ) (v : Fin l → X) :=
  Mixed d (fun y t => iteratedFDeriv ℝ l (fun a => f (y,a) t) z.2 v) i j z.1 s

def LineSmooth (d : Data N) (O : Set (E N × X)) (f : E N × X → Line) :=
  ∀ z ∈ overSurface d O, ∀ s, ContDiffAt ℝ ∞ (Function.uncurry f) (z,s)

def LocalSchwartz (d : Data N) (O : Set (E N × X)) (f : E N × X → Line) :=
  LineSmooth d O f ∧ ∀ K ⊆ overSurface d O, IsCompact K →
    ∀ i j k l : ℕ, ∃ C > 0, ∀ z ∈ K, ∀ s, ∀ v : Fin l → X, (∀ a, ‖v a‖ ≤ 1) →
      (1+|s|)^k * ParamMixed d f i j l z s v ≤ C

def ParamTails (d : Data N) (O : Set (E N × X)) (f : E N × X → Line)
    (m : ℤ) (a : ℝ → ℕ → E N × X → ℝ) :=
  LineSmooth d O f ∧ ∀ σ : ℝ, (σ = -1 ∨ σ = 1) →
    (∀ k, ∀ z ∈ overSurface d O, ContDiffAt ℝ ∞ (a σ k) z) ∧
    ∀ K ⊆ overSurface d O, IsCompact K → ∀ r i j l : ℕ, ∃ C > 0,
      ∀ z ∈ K, ∀ s : ℝ, 1 ≤ σ*s → ∀ v : Fin l → X, (∀ p, ‖v p‖ ≤ 1) →
        ParamMixed d (fun y t => f y t -
          ∑ k ∈ Finset.range r, a σ k y * |t|^(m-(k : ℤ))) i j l z s v ≤
            C*|s|^(m-(r : ℤ)-(j : ℤ))

/-- Allow the dilation and the shift to vary with smooth real parameters.
The sign is that of the same fixed component label as in (2.4). -/
def ParamInverse (v : Normal) (d : Data N) (D : Set (E N)) (O : Set (E N × X))
    (κ : E N × X → ℝ) :=
  let V := fun z : E N × X => fun s : ℝ =>
    (κ z)^(2/3 : ℝ) * (if z.1 ∈ D then v.lower else v.upper) ((κ z)^(1/3 : ℝ)*s)
  let φ := fun z : E N × X => fun s : ℝ => (κ z)^(1/6 : ℝ)*v.φ ((κ z)^(1/3 : ℝ)*s)
  (∀ f m a, ParamTails d O f m a → ∃ Y b, ParamTails d O Y (m-1) b ∧
    (LocalSchwartz d O f → LocalSchwartz d O Y) ∧
    ∀ z ∈ overSurface d O,
      let eqn := fun w => ContDiff ℝ 2 w ∧ PolynomialGrowth w ∧ ∀ s, A (V z) w s = f z s
      eqn (Y z) ∧ (∀ w, eqn w → w = Y z) ∧
      ∀ σ : ℝ, (σ = -1 ∨ σ = 1) → ∀ k : ℕ,
        let t := (m : ℝ) + 2 - k
        2*κ z*b σ k z = a σ k z + if 3 ≤ k then t*(t-1)*b σ (k-3) z else 0) ∧
  (∀ τ : E N × X → ℝ, (∀ z ∈ overSurface d O, ContDiffAt ℝ ∞ τ z) →
    ∀ K ⊆ overSurface d O, IsCompact K → (∀ z ∈ K, ¬ ∃ w, LineMode (V z) (-τ z) w) →
    ∀ f, LocalSchwartz d O f → ∃ W ⊆ O, IsOpen W ∧ K ⊆ overSurface d W ∧
      ∃ Y, LocalSchwartz d W Y ∧ ∀ z ∈ overSurface d W,
        let eqn := fun u => ShiftedSolve (V z) (f z) u (τ z)
        eqn (Y z) ∧ ∀ w, eqn w → w = Y z) ∧
  (∀ f, LocalSchwartz d O f →
    (∀ z ∈ overSurface d O, z.1 ∈ D → OrthogonalLine (φ z) (f z)) →
    ∃ Y, LocalSchwartz d O Y ∧ ∀ z ∈ overSurface d O, z.1 ∈ D →
      let eqn := fun u => ShiftedSolve (V z) (f z) u (v.a*(κ z)^(2/3 : ℝ)) ∧
        OrthogonalLine (φ z) u
      eqn (Y z) ∧ ∀ w, eqn w → w = Y z)

end Parameters

def SmoothNormalParameters (v : Normal) (d : Data N) (D : Set (E N)) :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X],
    ∀ O : Set (E N × X), IsOpen O → ∀ κ : E N × X → ℝ,
      (∀ z ∈ overSurface d O, ContDiffAt ℝ ∞ κ z ∧ 0 < κ z) → ParamInverse v d D O κ

/-- J(t) in Lemma 10.2 via an actual inhomogeneous equation on the line. -/
def ResolventMoment (v : Normal) (t b : ℝ) :=
  ∃ w, ShiftedSolve v.lower (fun s => (v.φ s)^2) w (t*v.a) ∧
    Integrable (fun s => (v.φ s)^2*w s) ∧ b = ∫ s, (v.φ s)^2*w s

def NormalSign (v : Normal) :=
  let q₀ := ∫ s, (v.φ s)^3
  0 < q₀ ∧ ∃ J : Line, (∀ t : ℝ, 0 ≤ t → t ≠ 1 → ResolventMoment v t (J t)) ∧
    2*J 0+J 4 ≤ -(29*q₀^2)/(24*v.a)

section Sard

variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [AddCommGroup Z] [Module ℝ Z] [TopologicalSpace Z] [IsTopologicalAddGroup Z]
  [ContinuousSMul ℝ Z]

def PartialX (f : X × Z → Y) (z : X × Z) := fderiv ℝ (fun x => f (x,z.2)) z.1

/-- Smooth on all finite real affine slices in Z, jointly with the unknown. -/
def Slices (U : Set X) (V : Set Z) (f : X × Z → Y) :=
  ContinuousOn f (U ×ˢ V) ∧ ContinuousOn (PartialX f) (U ×ˢ V) ∧
  ∀ (k : ℕ) (L : E k →L[ℝ] Z) (a : Z), ∀ x ∈ U, ∀ b : E k, a+L b ∈ V →
    ContDiffAt ℝ ∞ (fun p : X × E k => f (p.1,a+L p.2)) (x,b)

def Selected (U : Set X) (V : Set Z) (f : X × Z → Y) (K : Z → Set X) :=
  (∀ a ∈ V, ∀ x ∈ K a, x ∈ U ∧ f (x,a) = 0) ∧
  ∀ a ∈ V, ∀ A : ℕ → Z, (∀ i, A i ∈ V) → Tendsto A atTop (𝓝 a) →
    ∀ u : ℕ → X, (∀ i, u i ∈ K (A i)) →
      ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ x ∈ K a, Tendsto (u ∘ s) atTop (𝓝 x)

def AugmentedOnto (f : X × Z → Y) (x : X) (a : Z) :=
  (PartialX f (x,a)).IsFredholm ∧
  (PartialX f (x,a)).range ⊔ Submodule.span ℝ
    (Set.range (fun v : Z => deriv (fun t : ℝ => f (x,a+t • v)) 0)) = ⊤

def RegularParameters (V : Set Z) (f : X × Z → Y) (K : Z → Set X) :=
  {a ∈ V | ∀ x ∈ K a, Function.Surjective (PartialX f (x,a))}

end Sard

end Corner
