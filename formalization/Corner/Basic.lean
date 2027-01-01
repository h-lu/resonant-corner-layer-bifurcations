module
public import Mathlib

/-! Frozen manuscript §§1–2. All spatial functions are representatives on an ambient
Euclidean space. Agreement, distinctness and counting use the closed physical domain. -/
@[expose] public noncomputable section
namespace Corner
open Set Filter MeasureTheory Topology
open scoped ContDiff Classical InnerProductSpace
set_option autoImplicit false

abbrev E (N : ℕ) := EuclideanSpace ℝ (Fin N)
abbrev Field (N : ℕ) := E N → ℝ
abbrev Family (N : ℕ) := ℝ → Field N
variable {N : ℕ}

/-- Data only. No solution, spectral or existence conditions are bundled here. -/
structure Data (N : ℕ) where
  Ω : Set (E N)
  p : Field N
  q : Field N
  r₀ : ℝ

def Data.closed (d : Data N) := closure d.Ω
def Data.surface (d : Data N) := {x ∈ d.closed | d.q x = 0}
def Data.mean (d : Data N) (p : Field N) := {d with p := p}
def Data.perturb (d : Data N) (g : Field N) := {d with q := d.q + g}
def Data.m (d : Data N) (x : E N) := d.p x + |d.q x|
def Data.κ (d : Data N) (y : E N) := ‖gradient d.q y‖
def Data.normal (d : Data N) (y : E N) := (d.κ y)⁻¹ • gradient d.q y
def Data.atR (d : Data N) (y : E N) (r : ℝ) := y + r • d.normal y
def Data.tube (d : Data N) (D : Set (E N)) (I : Set ℝ) :=
  {x | ∃ y ∈ D, ∃ r ∈ I, x = d.atR y r}
def Data.strip (d : Data N) := d.tube d.surface (Ioo (-d.r₀) d.r₀)
def Same (d : Data N) (u v : Field N) := EqOn u v d.closed
def Smooth (S : Set (E N)) (f : Field N) := ∀ x ∈ S, ContDiffAt ℝ ∞ f x
def Lap (f : Field N) : Field N := Laplacian.laplacian f

/-- Local defining function negative on the interior, giving the outward normal. -/
def Outward (Ω : Set (E N)) (x v : E N) : Prop :=
  ∃ f : Field N, ContDiffAt ℝ ∞ f x ∧ f x = 0 ∧ gradient f x ≠ 0 ∧
    (∀ᶠ y in 𝓝 x, y ∈ Ω ↔ f y < 0) ∧ v = ‖gradient f x‖⁻¹ • gradient f x

def Domain (Ω : Set (E N)) : Prop :=
  IsOpen Ω ∧ Bornology.IsBounded Ω ∧ IsConnected Ω ∧ ∀ x ∈ frontier Ω, ∃ v, Outward Ω x v

/-- A larger normal tube in which the signed normal coordinate is a smooth
distance coordinate and its foot point is the unique nearest point. -/
def Tubular (d : Data N) : Prop :=
  0 < d.r₀ ∧ ∃ R > d.r₀, ∃ r : Field N, ∃ y : E N → E N,
    (∀ x, Metric.infDist x d.surface < R → x ∈ d.Ω ∧
      ContDiffAt ℝ ∞ r x ∧ ContDiffAt ℝ ∞ y x ∧ y x ∈ d.surface ∧
      x = d.atR (y x) (r x) ∧ |r x| = Metric.infDist x d.surface ∧
      (∀ z ∈ d.surface, dist x z = |r x| → z = y x) ∧ (0 < r x ↔ 0 < d.q x)) ∧
    (∀ z ∈ d.surface, ∀ t : ℝ, |t| < R → r (d.atR z t) = t ∧ y (d.atR z t) = z)

/-- (1.2), including the tube fixed before the layer class. -/
def Geometry (d : Data N) : Prop :=
  2 ≤ N ∧ Domain d.Ω ∧ Smooth d.closed d.p ∧ Smooth d.closed d.q ∧
  d.surface.Nonempty ∧ IsCompact d.surface ∧ d.surface ⊆ d.Ω ∧ (∀ y ∈ d.surface, 0 < d.κ y) ∧ Tubular d

/-- Component unions, including the two extreme labels. -/
def Label (d : Data N) (D : Set (E N)) : Prop :=
  D ⊆ d.surface ∧ ∀ x ∈ D, connectedComponentIn d.surface x ⊆ D

def ProfileSign (d : Data N) (D : Set (E N)) (u : Field N) : Prop :=
  (∀ y ∈ D, u y < d.p y) ∧ (∀ y ∈ d.surface \ D, d.p y < u y)

def Neumann (d : Data N) (u : Field N) : Prop :=
  ∀ x ∈ frontier d.Ω, ∀ v, Outward d.Ω x v → fderiv ℝ u x v = 0

def ClassicalField (d : Data N) (u : Field N) :=
  (∀ x ∈ d.closed, ContDiffAt ℝ 2 u x) ∧ Neumann d u

def F (d : Data N) (h : ℝ) (u : Field N) (x : E N) :=
  -(h^3) * Lap u x + (u x - d.p x)^2 - (d.q x)^2

/-- (1.1). The change of variables is ε = h^(3/2). -/
def Solves (d : Data N) (h : ℝ) (u : Field N) : Prop :=
  0 < h ∧ ClassicalField d u ∧ ∀ x ∈ d.Ω, F d h u x = 0

def project (d : Data N) (y v : E N) := v - (inner ℝ (d.normal y) v) • d.normal y

/-- Project every slot of the ambient derivative of the preceding tangential
tensor. This is the induced Levi-Civita derivative on Σ, including curvature terms. -/
def cov (d : Data N) (f : Field N) :
    (j : ℕ) → E N → (Fin j → E N) → ℝ
  | 0, y, _ => f y
  | j+1, y, v =>
    fderiv ℝ (fun z => cov d f j z (fun i => project d y (v i.succ))) y
      (project d y (v 0))

/-- Hilbert tensor norm via the projected ambient orthonormal basis. -/
def covNorm (d : Data N) (f : Field N) (j : ℕ) (y : E N) :=
  Real.sqrt (∑ I : Fin j → Fin N, (cov d f j y (fun i => EuclideanSpace.single (I i) 1))^2)

/-- At r=0 use the identically zero extension of the trace of |q|. -/
def traceError (d : Data N) (u : Field N) (r : ℝ) (y : E N) :=
  let x := d.atR y r
  u x - d.p x - (if r = 0 then 0 else |d.q x|)

def Orders (M : ℕ) (θ : ℝ) := 2 ≤ M ∧ 0 ≤ θ ∧ θ < 1
def m₀ (M : ℕ) (θ : ℝ) : ℝ := (1-θ)*M

/-- Both inequalities of (1.3), including order zero and the tube edge. -/
def Bounds (d : Data N) (B : ℝ) (M : ℕ) (θ h : ℝ) (u : Field N) : Prop :=
  0 < B ∧ Orders M θ ∧
  (∀ y ∈ d.surface, ∀ r : ℝ, |r| < d.r₀ → ∀ j ≤ M,
    covNorm d (traceError d u r) j y ≤ B * h ^ (1 - θ * j)) ∧
  ∀ x ∈ d.closed \ d.strip, |u x - d.m x| ≤ |d.q x| / 2

def Member (d : Data N) (B : ℝ) (M : ℕ) (θ h : ℝ) (u : Field N) :=
  Solves d h u ∧ Bounds d B M θ h u

def Layer (d : Data N) (D : Set (E N)) (B : ℝ) (M : ℕ) (θ h : ℝ) (u : Field N) :=
  Label d D ∧ Member d B M θ h u ∧ ProfileSign d D u

/-- Uniform C^l comparisons on the physical closure. -/
def Close (d : Data N) (l : ℕ) (ε : ℝ) (u v : Field N) :=
  ∀ j ≤ l, ∀ x ∈ d.closed, ‖iteratedFDeriv ℝ j (u-v) x‖ < ε

def JetEq (S : Set (E N)) (u v : Field N) :=
  ∀ y ∈ S, ∀ j : ℕ, iteratedFDeriv ℝ j u y = iteratedFDeriv ℝ j v y

/-- Neighbourhoods and residuality for the relative C^∞ topology. -/
def Near (d : Data N) (p : Field N) (U : Set (Field N)) :=
  ∃ l : ℕ, ∃ ε > 0, ∀ q, Smooth d.closed q → Close d l ε q p → q ∈ U

def Generic (d : Data N) (A : Set (Field N)) (P : Field N → Prop) :=
  ∃ O : ℕ → Set (Field N),
    (∀ i, O i ⊆ A ∧ (∀ p ∈ O i, ∃ l : ℕ, ∃ ε > 0, ∀ q ∈ A, Close d l ε q p → q ∈ O i) ∧
      (∀ p ∈ A, ∀ l : ℕ, ∀ ε > 0, ∃ q ∈ O i, Close d l ε q p)) ∧
    ∀ p ∈ A, (∀ i, p ∈ O i) → P p

def Flat (f : ℝ → ℝ) : Prop :=
  ∀ K : ℝ, 0 < K → ∃ C > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ), |f h| ≤ C*h^K

def SeqFlat (H f : ℕ → ℝ) : Prop :=
  ∀ K : ℝ, 0 < K → ∃ C > 0, ∀ᶠ i in atTop, |f i| ≤ C*(H i)^K

def Down (H : ℕ → ℝ) := (∀ i, 0 < H i) ∧ Antitone H ∧ Tendsto H atTop (𝓝 0)

def FlatOn (d : Data N) (S : Set ℝ) (u v : Family N) : Prop :=
  (∀ᶠ h in 𝓝[>] (0 : ℝ), h ∈ S → Smooth d.closed (u h) ∧ Smooth d.closed (v h)) ∧
  ∀ j : ℕ, ∀ K : ℝ, 0 < K → ∃ C > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ),
    h ∈ S → ∀ x ∈ d.closed, ‖iteratedFDeriv ℝ j (u h - v h) x‖ ≤ C*h^K

def SupLE (d : Data N) (f : Field N) (b : ℝ) := ∀ x ∈ d.closed, |f x| ≤ b

def Pairing (d : Data N) (u v : Field N) := ∫ x in d.Ω, u x * v x
def norm₂ (d : Data N) (u : Field N) := Real.sqrt (Pairing d u u)
def cube (d : Data N) (u : Field N) := ∫ x in d.Ω, (u x)^3

/-- The unscaled full linearization. -/
def Lin (d : Data N) (h : ℝ) (u v : Field N) (x : E N) :=
  -(h^3) * Lap v x + 2 * (u x - d.p x) * v x

/-- At a reference u this is P, at a solution it is L_u / h. -/
def P (d : Data N) (h : ℝ) (u v : Field N) (x : E N) := Lin d h u v x / h

def Mode (d : Data N) (h : ℝ) (u : Field N) (eval : ℝ) (ψ : Field N) :=
  ClassicalField d ψ ∧ Pairing d ψ ψ = 1 ∧ ∀ x ∈ d.Ω, P d h u ψ x = eval * ψ x

def Level (d : Data N) (h : ℝ) (u : Field N) (eval : ℝ) := ∃ ψ, Mode d h u eval ψ

/-- Multiplicity count by maximal cardinality of orthonormal real eigenfamilies.
IsGreatest includes attainment and excludes a fictitious finite count at infinity. -/
def Count (d : Data N) (h : ℝ) (u : Field N) (S : Set ℝ) (n : ℕ) :=
  IsGreatest {k : ℕ | ∃ vals : Fin k → ℝ, ∃ e : Fin k → Field N,
    (∀ i, vals i ∈ S ∧ Mode d h u (vals i) (e i)) ∧
    ∀ i j, i ≠ j → Pairing d (e i) (e j) = 0} n

def Ordered (d : Data N) (h : ℝ) (u : Field N) (i : ℕ) (eval : ℝ) :=
  Level d h u eval ∧ ∃ m n, Count d h u (Iio eval) m ∧ Count d h u (Iic eval) n ∧ m < i ∧ i ≤ n

def Inertia (d : Data N) (h : ℝ) (u : Field N) (n z : ℕ) :=
  Count d h u (Iio 0) n ∧ Count d h u {0} z

def Stable (d : Data N) (h : ℝ) (u : Field N) :=
  ∃ eval, Ordered d h u 1 eval ∧ 0 < eval
def Semistable (d : Data N) (h : ℝ) (u : Field N) :=
  ∃ eval, Ordered d h u 1 eval ∧ 0 ≤ eval
def Regular (d : Data N) (h : ℝ) (u : Field N) := ¬ Level d h u 0

def Nearest (d : Data N) (h : ℝ) (u : Field N) (μ : ℝ) :=
  Level d h u μ ∧ Count d h u {μ} 1 ∧ ∀ ν, Level d h u ν → ν ≠ μ → |μ| < |ν|

def OnlyLevel (d : Data N) (h : ℝ) (u : Field N) (b μ : ℝ) :=
  Nearest d h u μ ∧ |μ| < b ∧ Count d h u (Ioo (-b) b) 1

/-- Local PDE curve normalized by the kernel projection. The second derivative
is in λ=h³ and the derivative of the small eigenvalue is unscaled, as in (12.7).
The inverse condition ranges over all nearby solutions on the closure. -/
def FoldArc (d : Data N) (h : ℝ) (u ψ : Field N) :=
  ∃ a μ : ℝ → ℝ, ∃ w : Family N, ∃ r > 0, ∃ ε > 0, ∃ n : ℕ,
    a 0 = h ∧ Same d (w 0) u ∧ μ 0 = 0 ∧ deriv a 0 = 0 ∧
    (∀ x ∈ d.closed, deriv (fun t => w t x) 0 = ψ x) ∧
    iteratedDeriv 2 (fun t => (a t)^3) 0 = -2*cube d ψ / Pairing d ψ (-Lap u) ∧
    deriv μ 0 = 2*cube d ψ ∧
    (∀ t : ℝ, |t| < r →
      ContDiffAt ℝ ∞ a t ∧ ContDiffAt ℝ ∞ μ t ∧
      (∀ x ∈ d.closed, ContDiffAt ℝ ∞ (Function.uncurry w) (t,x)) ∧
      Solves d (a t) (w t) ∧ Pairing d ψ (w t - u) = t ∧
      Nearest d (a t) (w t) (μ t / a t) ∧
      Inertia d (a t) (w t) (n + if μ t < 0 then 1 else 0) (if t = 0 then 1 else 0)) ∧
    ∀ b v, Solves d b v → |b-h| < ε → Close d 2 ε v u →
      ∃! t, |t| < r ∧ a t = b ∧ Same d (w t) v

/-- Nondegenerate Neumann fold with both nonvanishing pairings and its curve. -/
def Fold (d : Data N) (h : ℝ) (u : Field N) :=
  Solves d h u ∧ Count d h u {0} 1 ∧
    ∃ ψ, Mode d h u 0 ψ ∧ cube d ψ ≠ 0 ∧ Pairing d ψ (-Lap u) ≠ 0 ∧ FoldArc d h u ψ

end Corner
