module
public import Mathlib

/-! Self-contained statement of the supporting results below. The definitions
follow the corresponding Corner modules. Only the listed goals are open. -/
@[expose] public noncomputable section
namespace Corner
open Set Filter MeasureTheory Topology
open scoped ContDiff Classical InnerProductSpace
set_option autoImplicit false
variable {N : ℕ}

-- Local instances retain the names and terms of proofs from the separate modules.
section -- Corner.Basic
local instance ClassicalField._proof_1 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1

abbrev E (N : ℕ) := EuclideanSpace ℝ (Fin N)

abbrev Field (N : ℕ) := E N → ℝ

abbrev Family (N : ℕ) := ℝ → Field N

structure Data (N : ℕ) where
  Ω : Set (E N)
  p : Field N
  q : Field N
  r₀ : ℝ

def Data.closed (d : Data N) := closure d.Ω

def Data.surface (d : Data N) := {x ∈ d.closed | d.q x = 0}

def Data.m (d : Data N) (x : E N) := d.p x + |d.q x|

def Data.κ (d : Data N) (y : E N) := ‖gradient d.q y‖

def Data.normal (d : Data N) (y : E N) := (d.κ y)⁻¹ • gradient d.q y

def Data.atR (d : Data N) (y : E N) (r : ℝ) := y + r • d.normal y

def Data.tube (d : Data N) (D : Set (E N)) (I : Set ℝ) :=
  {x | ∃ y ∈ D, ∃ r ∈ I, x = d.atR y r}

def Data.strip (d : Data N) := d.tube d.surface (Ioo (-d.r₀) d.r₀)

def Smooth (S : Set (E N)) (f : Field N) := ∀ x ∈ S, ContDiffAt ℝ ∞ f x

def Lap (f : Field N) : Field N := Laplacian.laplacian f

def Outward (Ω : Set (E N)) (x v : E N) : Prop :=
  ∃ f : Field N, ContDiffAt ℝ ∞ f x ∧ f x = 0 ∧ gradient f x ≠ 0 ∧
    (∀ᶠ y in 𝓝 x, y ∈ Ω ↔ f y < 0) ∧ v = ‖gradient f x‖⁻¹ • gradient f x

def Domain (Ω : Set (E N)) : Prop :=
  IsOpen Ω ∧ Bornology.IsBounded Ω ∧ IsConnected Ω ∧ ∀ x ∈ frontier Ω, ∃ v, Outward Ω x v

def Tubular (d : Data N) : Prop :=
  0 < d.r₀ ∧ ∃ R > d.r₀, ∃ r : Field N, ∃ y : E N → E N,
    (∀ x, Metric.infDist x d.surface < R → x ∈ d.Ω ∧
      ContDiffAt ℝ ∞ r x ∧ ContDiffAt ℝ ∞ y x ∧ y x ∈ d.surface ∧
      x = d.atR (y x) (r x) ∧ |r x| = Metric.infDist x d.surface ∧
      (∀ z ∈ d.surface, dist x z = |r x| → z = y x) ∧ (0 < r x ↔ 0 < d.q x)) ∧
    (∀ z ∈ d.surface, ∀ t : ℝ, |t| < R → r (d.atR z t) = t ∧ y (d.atR z t) = z)

def Geometry (d : Data N) : Prop :=
  2 ≤ N ∧ Domain d.Ω ∧ Smooth d.closed d.p ∧ Smooth d.closed d.q ∧
  d.surface.Nonempty ∧ IsCompact d.surface ∧ d.surface ⊆ d.Ω ∧ (∀ y ∈ d.surface, 0 < d.κ y) ∧ Tubular d

def Label (d : Data N) (D : Set (E N)) : Prop :=
  D ⊆ d.surface ∧ ∀ x ∈ D, connectedComponentIn d.surface x ⊆ D

def Neumann (d : Data N) (u : Field N) : Prop :=
  ∀ x ∈ frontier d.Ω, ∀ v, Outward d.Ω x v → fderiv ℝ u x v = 0

def F (d : Data N) (h : ℝ) (u : Field N) (x : E N) :=
  -(h^3) * Lap u x + (u x - d.p x)^2 - (d.q x)^2

def project (d : Data N) (y v : E N) := v - (@inner ℝ (E N)
    (@InnerProductSpace.toInner ℝ (E N) _
      (@PiLp.seminormedAddCommGroup 2 (Fin N) (fun _ => ℝ) _ _
        (fun _ => NormedAddCommGroup.toSeminormedAddCommGroup)) _)
    (d.normal y) v) • d.normal y

def cov (d : Data N) (f : Field N) :
    (j : ℕ) → E N → (Fin j → E N) → ℝ
  | 0, y, _ => f y
  | j+1, y, v =>
    fderiv ℝ (fun z => cov d f j z (fun i => project d y (v i.succ))) y
      (project d y (v 0))

def covNorm (d : Data N) (f : Field N) (j : ℕ) (y : E N) :=
  Real.sqrt (∑ I : Fin j → Fin N, (cov d f j y (fun i => EuclideanSpace.single (I i) 1))^2)

def traceError (d : Data N) (u : Field N) (r : ℝ) (y : E N) :=
  let x := d.atR y r
  u x - d.p x - (if r = 0 then 0 else |d.q x|)

def FlatOn (d : Data N) (S : Set ℝ) (u v : Family N) : Prop :=
  (∀ᶠ h in 𝓝[>] (0 : ℝ), h ∈ S → Smooth d.closed (u h) ∧ Smooth d.closed (v h)) ∧
  ∀ j : ℕ, ∀ K : ℝ, 0 < K → ∃ C > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ),
    h ∈ S → ∀ x ∈ d.closed, ‖iteratedFDeriv ℝ j (u h - v h) x‖ ≤ C*h^K
end

section -- Corner.Normal

abbrev Line := ℝ → ℝ

def Matched (V : Line) :=
  ContDiff ℝ 2 V ∧ (∀ s, -iteratedDeriv 2 V s + (V s)^2 = s^2) ∧
    ∃ C > 0, ∀ s, |V s - abs s| ≤ C

def A (V w : Line) (s : ℝ) := -iteratedDeriv 2 w s + 2 * V s * w s

def LineMode (V : Line) (b : ℝ) (w : Line) :=
  ContDiff ℝ 2 w ∧ Integrable (fun s => (w s)^2) ∧ (∫ s, (w s)^2) = 1 ∧
    ∀ s, A V w s = b * w s

def First (V : Line) (b : ℝ) :=
  (∃ w, LineMode V b w) ∧ ∀ c w, LineMode V c w → b ≤ c

structure Normal where
  lower : Line
  upper : Line
  φ : Line
  a : ℝ

def Calibrated (v : Normal) :=
  Matched v.lower ∧ Matched v.upper ∧ v.lower 0 < 0 ∧ 0 < v.upper 0 ∧ 0 < v.a ∧
  First v.lower (-v.a) ∧ LineMode v.lower (-v.a) v.φ ∧ ∀ s, 0 < v.φ s

def alpha (v : Normal) (d : Data N) (y : E N) := v.a * (d.κ y) ^ (2 / 3 : ℝ)

def W₀ (v : Normal) (d : Data N) (D : Set (E N)) (y : E N) (s : ℝ) :=
  (d.κ y) ^ (2 / 3 : ℝ) *
    (if D.Nonempty ∧ (D = d.surface ∨ Metric.infDist y D < Metric.infDist y (d.surface \ D))
      then v.lower else v.upper) ((d.κ y) ^ (1 / 3 : ℝ) * s)

def fiber (v : Normal) (d : Data N) (y : E N) (s : ℝ) :=
  (d.κ y) ^ (1 / 6 : ℝ) * v.φ ((d.κ y) ^ (1 / 3 : ℝ) * s)

def residual (d : Data N) (U : Family N) (h : ℝ) (x : E N) :=
  F d h (U h) x / h^2

def Z (d : Data N) (U : Family N) (h : ℝ) (x : E N) := 2 * (U h x - d.p x) / h

def weight (d : Data N) (h : ℝ) (x : E N) := 1 + |d.q x|/h

def logD (i : ℕ) (g : Line) (h : ℝ) := iteratedDeriv i (fun t => g (h * Real.exp t)) 0

def SmoothN (d : Data N) (U : Family N) :=
  ∀ᶠ h in 𝓝[>] (0 : ℝ), Neumann d (U h) ∧
    ∀ x ∈ d.closed, ContDiffAt ℝ ∞ (fun z : ℝ × E N => U z.1 z.2) (h,x)

def ResidualFlat (d : Data N) (U : Family N) :=
  ∀ i : ℕ, FlatOn d univ (fun h x => logD i (fun a => residual d U a x) h) 0

def Weights (d : Data N) (U : Family N) :=
  ∃ c > 0, ∃ C > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ x ∈ d.closed,
    c * weight d h x - C ≤ Z d U h x ∧
    |Z d U h x| + |logD 1 (fun a => Z d U a x) h| ≤ C * weight d h x

abbrev Coeff (N : ℕ) := ℕ → E N → ℝ → ℝ

def jetError (d : Data N) (U : Family N) (W : Coeff N) (l : ℕ)
    (h : ℝ) (y : E N) (s : ℝ) :=
  Z d U h (d.atR y (h*s)) - 2 * ∑ i ∈ Finset.range (l+1), h^i * W i y s

def Expansion (v : Normal) (d : Data N) (D : Set (E N)) (U : Family N) (W : Coeff N) :=
  (∀ y ∈ d.surface, ∀ s, W 0 y s = W₀ v d D y s) ∧
  (∀ i, ∀ y ∈ d.surface, ∀ s, ContDiffAt ℝ ∞ (Function.uncurry (W i)) (y,s)) ∧
  (∀ i, ∃ C > 0, ∀ y ∈ d.surface, ∀ s : ℝ, |W i y s| ≤ C * (Real.sqrt (1+s^2))^(i+1)) ∧
  ∀ l i j k : ℕ, ∃ C > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ),
    ∀ y ∈ d.surface, ∀ s : ℝ, |h*s| ≤ Real.sqrt h →
      covNorm d (fun z => iteratedDeriv k
        (fun u => logD i (fun a => jetError d U W l a z u) h) s) j y ≤
        C * h^(l+1) * (Real.sqrt (1+s^2))^(l+2)

def Cut (χ : Line) (r : ℝ) :=
  0 < r ∧ ContDiff ℝ ∞ χ ∧ (∀ᶠ t in 𝓝 (0 : ℝ), χ t = 1) ∧ tsupport χ ⊆ Ioo (-r) r

def BoundaryCollar (d : Data N) (b : ℝ) :=
  0 < b ∧ ∀ z ∈ frontier d.Ω, ∀ n, Outward d.Ω z n → ∀ s ∈ Ico 0 b,
    let x := z - s • n
    x ∈ d.closed ∧ x ∉ d.strip ∧ Metric.infDist x (frontier d.Ω) = s ∧
    (∀ w ∈ frontier d.Ω, dist x w = s → w = z)

def innerTerm (v : Normal) (d : Data N) (D : Set (E N)) (χ : Line)
    (h : ℝ) (y : E N) (r : ℝ) :=
  h * χ r * (W₀ v d D y (r/h) - d.κ y * abs (r/h))

def boundaryTerm (d : Data N) (χ : Line) (h : ℝ) (z n : E N) (s : ℝ) :=
  let ε := h^(3/2 : ℝ)
  let γ := Real.sqrt (2 * |d.q z|)
  (-ε) * χ s * (fderiv ℝ d.m z n / γ) * Real.exp (-γ*s/ε)

def Composite (v : Normal) (d : Data N) (D : Set (E N)) (U : Family N)
    (χ χb : Line) (b : ℝ) :=
  Cut χ d.r₀ ∧ Cut χb b ∧ BoundaryCollar d b ∧
  (∀ i j : ℕ, ∃ C > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ y ∈ d.surface,
    ∀ r : ℝ, |r| < d.r₀ →
      covNorm d (fun z => logD i (fun a =>
        traceError d (U a) r z - innerTerm v d D χ a z r) h) j y ≤
          C*h^3/(h+|d.q (d.atR y r)|)) ∧
  (∀ i : ℕ, ∃ C > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ),
    ∀ z ∈ frontier d.Ω, ∀ n, Outward d.Ω z n → ∀ s ∈ Ico 0 b,
      let x := z - s • n
      |logD i (fun a => U a x - d.m x - boundaryTerm d χb a z n s) h| ≤
        C*h^3/(h+|d.q x|)) ∧
  (∀ i : ℕ, ∃ C > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ x ∈ d.closed \ d.strip,
    b ≤ Metric.infDist x (frontier d.Ω) →
      |logD i (fun a => U a x - d.m x) h| ≤ C*h^3/(h+|d.q x|))

def Reference (v : Normal) (d : Data N) (D : Set (E N)) (U : Family N) :=
  SmoothN d U ∧ ResidualFlat d U ∧ Weights d U ∧
  (∃ W, Expansion v d D U W) ∧ ∃ χ χb b, Composite v d D U χ χb b

def References (v : Normal) (d : Data N) (R : Set (E N) → Family N) :=
  ∀ D, Label d D → Reference v d D (R D)
end

section -- Corner.Sphere

def PolynomialGrowth (u : Line) :=
  ∃ C > 0, ∃ k : ℕ, ∀ s : ℝ, |u s| ≤ C*(1+|s|)^k
end

section -- Corner.Tools
local instance Division._proof_1 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1
local instance ParamInverse._proof_1 : Nat.AtLeastTwo (2 + 1) := Nat.instAtLeastTwoHAddOfNat 2
local instance ParamInverse._proof_2 : Nat.AtLeastTwo (5 + 1) := Nat.instAtLeastTwoHAddOfNat 5

abbrev Bundle (N : ℕ) := E N → Line

def BundleSmooth (d : Data N) (f : Bundle N) :=
  ∀ y ∈ d.surface, ∀ s, ContDiffAt ℝ ∞ (Function.uncurry f) (y,s)

def Mixed (d : Data N) (f : Bundle N) (i j : ℕ) (y : E N) (s : ℝ) :=
  covNorm d (fun z => iteratedDeriv j (f z) s) i y

def Rapid (d : Data N) (f : Bundle N) :=
  ∀ i j k : ℕ, ∃ C > 0, ∀ y ∈ d.surface, ∀ s : ℝ,
    (1+|s|)^k * Mixed d f i j y s ≤ C

abbrev TailSeries (N : ℕ) := ℝ → ℕ → Field N

def HasTails (d : Data N) (f : Bundle N) (m : ℤ) (a : TailSeries N) :=
  ∀ σ : ℝ, (σ = -1 ∨ σ = 1) →
    (∀ k, Smooth d.surface (a σ k)) ∧
    ∀ l i j : ℕ, ∃ C > 0, ∀ y ∈ d.surface, ∀ s : ℝ, 1 ≤ σ*s →
      Mixed d (fun z t => f z t - ∑ k ∈ Finset.range l, a σ k z * |t|^(m-(k : ℤ)))
        i j y s ≤ C*|s|^(m-(l : ℤ)-(j : ℤ))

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

def overSurface {X : Type} (d : Data N) (O : Set (E N × X)) :=
  {z ∈ O | z.1 ∈ d.surface}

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
end

section -- Corner.Tori
local instance period._proof_1 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1

def period := 2 * Real.pi
end

section -- Corner.Cylinder
local instance ModelSmooth._proof_1 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1

abbrev Wave := ℝ → ℝ → ℂ

structure Cylinder where
  toroidal : Bool
  ρ : ℝ
  γ : ℝ → E 2
  n : ℝ → E 2
  a : Line
  potential : ℝ → ℝ → ℝ → ℝ
  first : ℝ → Line
  cutoff : Line

def Cylinder.b (M : Cylinder) (r x : ℝ) :=
  if M.toroidal then M.a x + r * M.n x 0 else M.a x

def Cylinder.c (M : Cylinder) (r x : ℝ) :=
  ‖deriv M.γ x + r • deriv M.n x‖ / ‖deriv M.γ x‖

def Cylinder.U (M : Cylinder) (r x : ℝ) :=
  Real.sqrt ((M.a x)^2*M.c r x /
    (M.ρ * (M.b r x)^(if M.toroidal then 1 else 2 : ℕ)))

def Rlog (h : ℝ) := (Real.log (1/h))^2

def switch (M : Cylinder) (h z : ℝ) := M.cutoff (z/Rlog h)

def Nzero (M : Cylinder) (x : ℝ) := (M.a x)^2 / M.U 0 x

def multiplier (M : Cylinder) (h z x : ℝ) :=
  let r := h*M.a x*z
  let t := switch M h z
  (1-t)*Nzero M x + t*(M.b r x)^2 / M.U r x

def ModelSmooth (M : Cylinder) :=
  0 < M.ρ ∧ 0 < period ∧
  (∀ g ∈ ({M.γ,M.n} : Set (ℝ → E 2)), ContDiff ℝ ∞ g ∧ Function.Periodic g period) ∧
  ContDiff ℝ ∞ M.a ∧ Function.Periodic M.a period ∧
  (∀ x, 0 < M.a x ∧ ‖deriv M.γ x‖ = M.a x / M.ρ) ∧
  ContDiff ℝ ∞ (Function.uncurry M.first) ∧ (∀ z, Function.Periodic (M.first z) period) ∧
  (∃ C > 0, ∀ z x, |M.first z x| ≤ C*(1+z^2)) ∧
  Cut M.cutoff 2 ∧ Function.Even M.cutoff ∧
  (∀ s, 0 ≤ M.cutoff s ∧ M.cutoff s ≤ 1 ∧ (|s| ≤ 1 → M.cutoff s = 1)) ∧
  ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ z : ℝ, |z| ≤ 2*Rlog h →
    Function.Periodic (M.potential h z) period ∧
    ∀ x, ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℝ => M.potential p.1 p.2.1 p.2.2) (h,z,x)

def dz (u : Wave) (z x : ℝ) := deriv (fun t => u t x) z

def dx (u : Wave) (z x : ℝ) := deriv (u z) x

def fixedR (M : Cylinder) (u : Wave) (z x : ℝ) :=
  dx u z x - (z * deriv M.a x / M.a x : ℝ) * dz u z x

def rapidWave (u : Wave) :=
  ContDiff ℝ ∞ (Function.uncurry u) ∧ (∀ z, Function.Periodic (u z) period) ∧
    ∀ i j : ℕ, ∃ C > 0, ∀ z x : ℝ,
      (1+|z|)^j * ‖iteratedFDeriv ℝ i (Function.uncurry u) (z,x)‖ ≤ C

def cylInt (f : Wave) := (∫ x in (0 : ℝ)..period, ∫ z, f z x) / (period : ℂ)

def bracket (u w : Wave) := cylInt (fun z x => star (u z x)*w z x)

def waveNorm (u : Wave) := Real.sqrt (bracket u u).re

def logU (M : Cylinder) (h : ℝ) : Wave :=
  fun z x => (Real.log (M.U (h*M.a x*z) x) : ℂ)

def sesq (z w : ℂ) := star z * w

structure WaveJet where
  val : Wave
  z : Wave
  x : Wave

def waveJet (u : Wave) : WaveJet := ⟨u, dz u, dx u⟩

def jetNormal (M : Cylinder) (h : ℝ) (u : WaveJet) (z x : ℝ) :=
  u.z z x - dz (logU M h) z x * u.val z x

def jetTangent (M : Cylinder) (h : ℝ) (u : WaveJet) (z x : ℝ) :=
  u.x z x - (z * deriv M.a x / M.a x : ℝ) * u.z z x -
    fixedR M (logU M h) z x * u.val z x

def jetForm (v : Normal) (M : Cylinder) (h : ℝ) (m : ℕ) (u w : WaveJet) : ℂ :=
  cylInt fun z x =>
    let r := h * M.a x * z
    let s := switch M h z
    let product := sesq (u.z z x) (w.z z x) +
      ((h*M.ρ)^2 : ℝ) * sesq (u.x z x) (w.x z x) +
      (2*v.lower z : ℝ)*sesq (u.val z x) (w.val z x)
    let localForm :=
      ((M.b r x / M.a x)^2 : ℝ) * sesq (jetNormal M h u z x) (jetNormal M h w z x) +
      ((h*M.ρ*M.b r x / (M.a x*M.c r x))^2 : ℝ) *
        sesq (jetTangent M h u z x) (jetTangent M h w z x) +
      ((M.b r x)^2 * M.potential h z x : ℝ) * sesq (u.val z x) (w.val z x)
    product + (s : ℂ)*(localForm-product) + ((h*m)^2 : ℝ)*sesq (u.val z x) (w.val z x)

def cylinderForm (v : Normal) (M : Cylinder) (h : ℝ) (m : ℕ) (u w : Wave) : ℂ :=
  jetForm v M h m (waveJet u) (waveJet w)

def CMode (v : Normal) (M : Cylinder) (h : ℝ) (m : ℕ) (l : ℝ) (u : Wave) :=
  rapidWave u ∧ bracket u u = 1 ∧
  ∀ w, rapidWave w → cylinderForm v M h m w u = (l : ℂ) * bracket w u

def CCount (v : Normal) (M : Cylinder) (h : ℝ) (m : ℕ) (S : Set ℝ) (n : ℕ) :=
  IsGreatest {k : ℕ | ∃ l : Fin k → ℝ, ∃ e : Fin k → Wave,
    (∀ i, l i ∈ S ∧ CMode v M h m (l i) (e i)) ∧
    ∀ i j, i ≠ j → bracket (e i) (e j) = 0} n

def COrdered (v : Normal) (M : Cylinder) (h : ℝ) (m i : ℕ) (l : ℝ) :=
  (∃ u, CMode v M h m l u) ∧
  ∃ a b, CCount v M h m (Iio l) a ∧ CCount v M h m (Iic l) b ∧ a < i ∧ i ≤ b

def CInverse (v : Normal) (M : Cylinder) (h : ℝ) (m : ℕ) (f u : Wave) :=
  rapidWave u ∧ (∀ w, rapidWave w → cylinderForm v M h m w u = bracket w f) ∧
  ¬ ∃ z, CMode v M h m 0 z
end

section -- Corner.Waves

def phase (s : ℝ) : ℂ := Complex.exp (Complex.I * s)

def conjugateWave (u : Wave) : Wave := fun z x => star (u z x)
end

section -- Corner.Transfer
variable {r k : ℕ}

abbrev Packet (r : ℕ) := Fin r → ℤ → Wave

def RealPacket (M : Fin r → Cylinder) (u : Packet r) :=
  ∀ i, (Function.support (u i)).Finite ∧
    ∀ m, rapidWave (u i m) ∧ u i (-m) = conjugateWave (u i m) ∧
      ((M i).toroidal = false → m ≠ 0 → u i m = 0)

def evaluatePacket (u : Packet r) (i : Fin r) (z x φ : ℝ) :=
  (∑' m : ℤ, phase (m*φ) * u i m z x).re

def packetPair (u w : Packet r) :=
  ∑ i, (∑' m : ℤ, bracket (u i m) (w i m)).re

def packetForm (v : Normal) (M : Fin r → Cylinder) (h : ℝ) (u w : Packet r) :=
  ∑ i, (∑' m : ℤ, cylinderForm v (M i) h m.natAbs (u i m) (w i m)).re

def packetSquare (M : Fin r → Cylinder) (h : ℝ) (u : Packet r) : Packet r :=
  fun i m z x => (multiplier (M i) h z x : ℂ) * ∑' j : ℤ, u i j z x * u i (m-j) z x

def MMode (v : Normal) (M : Fin r → Cylinder) (h l : ℝ) (u : Packet r) :=
  RealPacket M u ∧ packetPair u u = 1 ∧
  ∀ w, RealPacket M w → packetForm v M h w u = l*packetPair w u

def MCount (v : Normal) (M : Fin r → Cylinder) (h : ℝ) (S : Set ℝ) (n : ℕ) :=
  IsGreatest {j : ℕ | ∃ a : Fin j → ℝ, ∃ e : Fin j → Packet r,
    (∀ i, a i ∈ S ∧ MMode v M h (a i) (e i)) ∧
    ∀ i l, i ≠ l → packetPair (e i) (e l) = 0} n

def packetSum (e : Fin k → Packet r) (x : E k) := ∑ i, x i • e i

def MFrame (v : Normal) (M : Fin r → Cylinder) (h : ℝ) (S : Set ℝ) (e : Fin k → Packet r) :=
  MCount v M h S k ∧ (∀ i, RealPacket M (e i)) ∧
  (∀ i j, packetPair (e i) (e j) = if i = j then 1 else 0) ∧
  ∀ l ∈ S, ∀ u, MMode v M h l u → ∃ x : E k, packetSum e x = u

def MPerp (e : Fin k → Packet r) (u : Packet r) :=
  ∀ i, packetPair (e i) u = 0

def ModelInverseSquare (v : Normal) (M : Fin r → Cylinder) (h : ℝ)
    (e : Fin k → Packet r) (x : E k) (Y : Packet r) :=
  RealPacket M Y ∧ MPerp e Y ∧
  ∀ w, RealPacket M w → MPerp e w →
    packetForm v M h w Y = packetPair w (packetSquare M h (packetSum e x))
end

section -- Corner.FormDomains
local instance WaveL2._proof_1 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1
variable {r k : ℕ}

def meridianMeasure : Measure (ℝ × ℝ) :=
  (volume : Measure ℝ).prod (volume.restrict (Ico 0 period))

def WaveL2 (u : Wave) := MemLp (Function.uncurry u) 2 meridianMeasure

def WaveEqual (u w : Wave) := Function.uncurry u =ᵐ[meridianMeasure] Function.uncurry w

def WaveJet.same (u w : WaveJet) :=
  WaveEqual u.val w.val ∧ WaveEqual u.z w.z ∧ WaveEqual u.x w.x

def confine (u : Wave) : Wave := fun z x => (Real.sqrt (1+|z|) : ℂ) * u z x

def WaveDomain (u : WaveJet) :=
  WaveL2 u.val ∧ WaveL2 u.z ∧ WaveL2 u.x ∧ WaveL2 (confine u.val) ∧
  ∀ w, rapidWave w →
    bracket (dz w) u.val + bracket w u.z = 0 ∧
    bracket (dx w) u.val + bracket w u.x = 0

def jetDistSq (u w : WaveJet) :=
  waveNorm (u.z-w.z)^2 + waveNorm (u.x-w.x)^2 + waveNorm (confine (u.val-w.val))^2

def zeroJet : WaveJet := ⟨0,0,0⟩

def MeridianCore :=
  (∀ w, rapidWave w → WaveDomain (waveJet w)) ∧
  (∀ u, WaveDomain u → ∀ ε > (0 : ℝ), ∃ w, rapidWave w ∧ jetDistSq u (waveJet w) < ε^2) ∧
  (∀ u : ℕ → WaveJet, (∀ i, WaveDomain (u i) ∧ jetDistSq (u i) zeroJet ≤ 1) →
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ w, WaveL2 w ∧
      Tendsto (fun i => waveNorm ((u (σ i)).val - w)) atTop (𝓝 0))

def FormMode (v : Normal) (M : Cylinder) (h : ℝ) (m : ℕ) (l : ℝ) (u : WaveJet) :=
  WaveDomain u ∧ bracket u.val u.val = 1 ∧
  ∀ w, WaveDomain w → jetForm v M h m w u = (l : ℂ)*bracket w.val u.val

def FormSolve (v : Normal) (M : Cylinder) (h : ℝ) (m : ℕ) (f : Wave) (u : WaveJet) :=
  WaveDomain u ∧ ∀ w, WaveDomain w → jetForm v M h m w u = bracket w.val f

def MeridianSpectrum (v : Normal) (M : Cylinder) (h : ℝ) (m : ℕ) :=
  (∃ l : ℕ → ℝ, ∃ e : ℕ → Wave, Monotone l ∧ Tendsto l atTop atTop ∧
    (∀ i, CMode v M h m (l i) (e i) ∧ COrdered v M h m (i+1) (l i)) ∧
    (∀ i j, i ≠ j → bracket (e i) (e j) = 0) ∧
    ∀ f, WaveL2 f → ∀ ε > (0 : ℝ), ∃ n : ℕ, ∃ a : Fin n → ℂ,
      waveNorm (f - ∑ i, a i • e i.val) < ε) ∧
  (∀ l u, CMode v M h m l u → FormMode v M h m l (waveJet u)) ∧
  (∀ l u, FormMode v M h m l u → ∃ w, CMode v M h m l w ∧ u.same (waveJet w)) ∧
  ((¬ ∃ w, CMode v M h m 0 w) → ∀ f, rapidWave f →
    ∃ u, CInverse v M h m f u ∧ FormSolve v M h m f (waveJet u) ∧
      (∀ w, CInverse v M h m f w → w = u) ∧
      ∀ w, FormSolve v M h m f w → w.same (waveJet u))

def CylinderSpectrum (v : Normal) (M : Cylinder) (h : ℝ) :=
  (∀ m, MeridianSpectrum v M h m) ∧
  ∃ C > (0 : ℝ), ∀ (m : ℕ) l u, CMode v M h m l u → (h*m)^2 - C ≤ l

abbrev FormPacket (r : ℕ) := Fin r → ℤ → WaveJet

def packetJet (u : Packet r) : FormPacket r := fun i m => waveJet (u i m)

def realDomain (M : Fin r → Cylinder) (u : FormPacket r) :=
  ∀ i, (∀ m, WaveDomain (u i m) ∧ WaveEqual (u i (-m)).val (conjugateWave (u i m).val) ∧
    ((M i).toroidal = false → m ≠ 0 → WaveEqual (u i m).val 0)) ∧
    Summable (fun m : ℤ => jetDistSq (u i m) zeroJet + (m : ℝ)^2 * waveNorm (u i m).val^2)

def packetDistanceSq (u w : FormPacket r) :=
  ∑ i, ∑' m : ℤ, (jetDistSq (u i m) (w i m) + (m : ℝ)^2 * waveNorm ((u i m).val-(w i m).val)^2)

def SamePacket (u w : FormPacket r) := ∀ i m, (u i m).same (w i m)

def fullPair (u w : FormPacket r) :=
  ∑ i, (∑' m : ℤ, bracket (u i m).val (w i m).val).re

def fullForm (v : Normal) (M : Fin r → Cylinder) (h : ℝ) (u w : FormPacket r) :=
  ∑ i, (∑' m : ℤ, jetForm v (M i) h m.natAbs (u i m) (w i m)).re

def FullMode (v : Normal) (M : Fin r → Cylinder) (h l : ℝ) (u : FormPacket r) :=
  realDomain M u ∧ fullPair u u = 1 ∧
    ∀ w, realDomain M w → fullForm v M h w u = l*fullPair w u

def FullInverseSquare (v : Normal) (M : Fin r → Cylinder) (h : ℝ)
    (e : Fin k → Packet r) (x : E k) (u : FormPacket r) :=
  let orth := fun w => realDomain M w ∧ ∀ i, fullPair (packetJet (e i)) w = 0
  orth u ∧ ∀ w, orth w →
    fullForm v M h w u = fullPair w (packetJet (packetSquare M h (packetSum e x)))

def PacketCore (v : Normal) (M : Fin r → Cylinder) (h : ℝ) :=
  (∀ u, RealPacket M u → realDomain M (packetJet u) ∧ RealPacket M (packetSquare M h u) ∧
    ∀ i z x φ, evaluatePacket (packetSquare M h u) i z x φ =
      multiplier (M i) h z x * (evaluatePacket u i z x φ)^2) ∧
  (∀ u, realDomain M u → ∀ ε > (0 : ℝ), ∃ w, RealPacket M w ∧
    packetDistanceSq u (packetJet w) < ε^2) ∧
  (∀ u w, realDomain M u → realDomain M w → ∀ i,
    Summable (fun m : ℤ => bracket (u i m).val (w i m).val) ∧
    Summable (fun m : ℤ => jetForm v (M i) h m.natAbs (u i m) (w i m))) ∧
  (∀ l u, MMode v M h l u → FullMode v M h l (packetJet u)) ∧
  (∀ R : ℝ, ∃ J : ℕ, ∀ l ≤ R, ∀ u, FullMode v M h l u →
    ∃ w, MMode v M h l w ∧ SamePacket u (packetJet w) ∧
      ∀ i m, J < m.natAbs → w i m = 0) ∧
  ∀ (k : ℕ) (e : Fin k → Packet r) (S : Set ℝ), MFrame v M h S e →
    (∀ w, MMode v M h 0 w → 0 ∈ S) → ∀ x,
    ∃ Y, ModelInverseSquare v M h e x Y ∧ FullInverseSquare v M h e x (packetJet Y) ∧
      (∀ w, ModelInverseSquare v M h e x w → w = Y) ∧
      ∀ w, FullInverseSquare v M h e x w → SamePacket w (packetJet Y)
end

/-- Proposition 3.1. Single-problem reference, fixed before selecting a solution. -/
theorem referenceExists (v : Normal) (hv : Calibrated v) (d : Data N) (hd : Geometry d) :
    ∃ R, References v d R := by
  sorry

/-- Lemma 2.2. Formal division and both shifted alternatives. -/
theorem normalInversion (v : Normal) (hv : Calibrated v) (d : Data N) (hd : Geometry d)
    (D : Set (E N)) (hD : Label d D) :
    NormalInverse v d D ∧ ShiftedInverse v d D ∧ SmoothNormalParameters v d D := by
  sorry

/-- §§10–12. Identify the rapid tests and finite real Fourier packets with
the full form problems, including the inverse on the orthogonal complement. -/
theorem cylinderSpectrum (v : Normal) (hv : Calibrated v) (r : ℕ) (M : Fin r → Cylinder)
    (hs : ∀ i, ModelSmooth (M i)) :
    MeridianCore ∧ ∀ᶠ h in 𝓝[>] (0 : ℝ),
      (∀ i, CylinderSpectrum v (M i) h) ∧ PacketCore v M h := by
  sorry

end Corner
