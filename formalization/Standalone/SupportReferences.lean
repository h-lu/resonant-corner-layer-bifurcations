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

def Data.mean (d : Data N) (p : Field N) := {d with p := p}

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

def ProfileSign (d : Data N) (D : Set (E N)) (u : Field N) : Prop :=
  (∀ y ∈ D, u y < d.p y) ∧ (∀ y ∈ d.surface \ D, d.p y < u y)

def Neumann (d : Data N) (u : Field N) : Prop :=
  ∀ x ∈ frontier d.Ω, ∀ v, Outward d.Ω x v → fderiv ℝ u x v = 0

def ClassicalField (d : Data N) (u : Field N) :=
  (∀ x ∈ d.closed, ContDiffAt ℝ 2 u x) ∧ Neumann d u

def F (d : Data N) (h : ℝ) (u : Field N) (x : E N) :=
  -(h^3) * Lap u x + (u x - d.p x)^2 - (d.q x)^2

def Solves (d : Data N) (h : ℝ) (u : Field N) : Prop :=
  0 < h ∧ ClassicalField d u ∧ ∀ x ∈ d.Ω, F d h u x = 0

def project (d : Data N) (y v : E N) := v - (inner ℝ (d.normal y) v) • d.normal y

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

def Orders (M : ℕ) (θ : ℝ) := 2 ≤ M ∧ 0 ≤ θ ∧ θ < 1

def m₀ (M : ℕ) (θ : ℝ) : ℝ := (1-θ)*M

def Bounds (d : Data N) (B : ℝ) (M : ℕ) (θ h : ℝ) (u : Field N) : Prop :=
  0 < B ∧ Orders M θ ∧
  (∀ y ∈ d.surface, ∀ r : ℝ, |r| < d.r₀ → ∀ j ≤ M,
    covNorm d (traceError d u r) j y ≤ B * h ^ (1 - θ * j)) ∧
  ∀ x ∈ d.closed \ d.strip, |u x - d.m x| ≤ |d.q x| / 2

def Member (d : Data N) (B : ℝ) (M : ℕ) (θ h : ℝ) (u : Field N) :=
  Solves d h u ∧ Bounds d B M θ h u

def Layer (d : Data N) (D : Set (E N)) (B : ℝ) (M : ℕ) (θ h : ℝ) (u : Field N) :=
  Label d D ∧ Member d B M θ h u ∧ ProfileSign d D u

def Close (d : Data N) (l : ℕ) (ε : ℝ) (u v : Field N) :=
  ∀ j ≤ l, ∀ x ∈ d.closed, ‖iteratedFDeriv ℝ j (u-v) x‖ < ε

def JetEq (S : Set (E N)) (u v : Field N) :=
  ∀ y ∈ S, ∀ j : ℕ, iteratedFDeriv ℝ j u y = iteratedFDeriv ℝ j v y

def Flat (f : ℝ → ℝ) : Prop :=
  ∀ K : ℝ, 0 < K → ∃ C > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ), |f h| ≤ C*h^K

def FlatOn (d : Data N) (S : Set ℝ) (u v : Family N) : Prop :=
  (∀ᶠ h in 𝓝[>] (0 : ℝ), h ∈ S → Smooth d.closed (u h) ∧ Smooth d.closed (v h)) ∧
  ∀ j : ℕ, ∀ K : ℝ, 0 < K → ∃ C > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ),
    h ∈ S → ∀ x ∈ d.closed, ‖iteratedFDeriv ℝ j (u h - v h) x‖ ≤ C*h^K

def SupLE (d : Data N) (f : Field N) (b : ℝ) := ∀ x ∈ d.closed, |f x| ≤ b

def Pairing (d : Data N) (u v : Field N) := ∫ x in d.Ω, u x * v x

def Lin (d : Data N) (h : ℝ) (u v : Field N) (x : E N) :=
  -(h^3) * Lap v x + 2 * (u x - d.p x) * v x

def P (d : Data N) (h : ℝ) (u v : Field N) (x : E N) := Lin d h u v x / h

def Mode (d : Data N) (h : ℝ) (u : Field N) (eval : ℝ) (ψ : Field N) :=
  ClassicalField d ψ ∧ Pairing d ψ ψ = 1 ∧ ∀ x ∈ d.Ω, P d h u ψ x = eval * ψ x

def Level (d : Data N) (h : ℝ) (u : Field N) (eval : ℝ) := ∃ ψ, Mode d h u eval ψ

def Count (d : Data N) (h : ℝ) (u : Field N) (S : Set ℝ) (n : ℕ) :=
  IsGreatest {k : ℕ | ∃ vals : Fin k → ℝ, ∃ e : Fin k → Field N,
    (∀ i, vals i ∈ S ∧ Mode d h u (vals i) (e i)) ∧
    ∀ i j, i ≠ j → Pairing d (e i) (e j) = 0} n

def Ordered (d : Data N) (h : ℝ) (u : Field N) (i : ℕ) (eval : ℝ) :=
  Level d h u eval ∧ ∃ m n, Count d h u (Iio eval) m ∧ Count d h u (Iic eval) n ∧ m < i ∧ i ≤ n
end

section -- Corner.Normal
local instance Matched._proof_1 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1
local instance alpha._proof_1 : Nat.AtLeastTwo (2 + 1) := Nat.instAtLeastTwoHAddOfNat 2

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

def W₀ (v : Normal) (d : Data N) (D : Set (E N)) (y : E N) (s : ℝ) :=
  (d.κ y) ^ (2 / 3 : ℝ) *
    (if D.Nonempty ∧ (D = d.surface ∨ Metric.infDist y D < Metric.infDist y (d.surface \ D))
      then v.lower else v.upper) ((d.κ y) ^ (1 / 3 : ℝ) * s)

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
end

section -- Corner.Diagrams

def timeH (H t : ℝ) := H * Real.exp t
end

section -- Corner.Control

def LowClose (d e : Data N) (h : ℝ) (u w : Field N) (c b : ℝ) :=
  ∀ i : ℕ, 0 < i → ∃ l m, Ordered d h u i l ∧ Ordered e h w i m ∧ (min l m ≤ c → |l-m| ≤ b)
end

section -- Corner.Directions

def UniformFirst {ι F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (S : Set ι) (f : ℝ → ι → F) (v : ι → F) :=
  (∀ x ∈ S, HasDerivAt (fun a => f a x) (v x) 0) ∧
  ∀ ε > (0 : ℝ), ∀ᶠ a in 𝓝 (0 : ℝ), ∀ x ∈ S,
    ‖f a x - f 0 x - a • v x‖ ≤ ε*|a|
end

section -- Corner.Comparison

def speedForm (d : Data N) (U : Family N) (h : ℝ) (ψ : Field N) :=
  Pairing d ψ (fun x => logD 1 (fun b => P d b (U b) ψ x) h)

def SeparatedAt (d : Data N) (h : ℝ) (u : Field N) (a L : ℝ) :=
  Count d h u {a} 1 ∧ ∀ b, Level d h u b → b ≠ a → h^L ≤ |a-b|

def SpatialBound (S : Set (E N)) (f : Field N) (k : ℕ) (b : ℝ) :=
  ∀ x ∈ S, ‖iteratedFDeriv ℝ k f x‖ ≤ b
local instance overlapSign._proof_1 {N : ℕ} : type_of% (@Lap._proof_1 N) :=
  beta% (fun (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [h : FiniteDimensional ℝ X] => h) (E N)
local instance overlapSign._proof_2 {N : ℕ} : type_of% (@Pairing._proof_1 N) :=
  beta% (fun (X : Type) [NormedAddCommGroup X] [MeasurableSpace X]
    [h : BorelSpace X] => h) (E N)
def overlapSign (T : Set (E N)) (u w : Field N) : ℝ :=
  if (∫ x in T, u x * w x) < 0 then -1 else 1

def AgreeModes (d e : Data N) (T : Set (E N)) (u w : Field N) (k : ℕ) (b : ℝ) :=
  let σ := overlapSign T u w
  Smooth d.Ω u ∧ Smooth e.Ω w ∧ 0 < σ * (∫ x in T, u x * w x) ∧
    SpatialBound (d.Ω \ T) u k b ∧ SpatialBound (e.Ω \ T) w k b ∧
    SpatialBound T (u - σ • w) k b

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
end

section -- Corner.Uniform

def CompactData (d : Data N) (S : Set (Data N)) :=
  (∀ a ∈ S, Geometry a ∧ a.Ω = d.Ω ∧ a.r₀ = d.r₀) ∧
  (∃ c > 0, ∀ a ∈ S, ∀ y ∈ a.surface, c ≤ a.κ y) ∧
  ∀ u : ℕ → Data N, (∀ n, u n ∈ S) →
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ a ∈ S, ∀ l : ℕ, ∀ ε > 0, ∀ᶠ i in atTop,
      Close d l ε (u (s i)).p a.p ∧ Close d l ε (u (s i)).q a.q

def BoundedDirections (d : Data N) (Y : Set (Field N)) :=
  (∀ g ∈ Y, Smooth d.closed g) ∧ ∀ j : ℕ, ∃ C > 0, ∀ g ∈ Y, Close d j C g 0

def DomainChart (a e : Data N) (Φ : E N → E N) :=
  ∃ Ψ : E N → E N, (∀ x ∈ a.closed, ContDiffAt ℝ ∞ Φ x ∧ Φ x ∈ e.closed ∧ Ψ (Φ x) = x) ∧
    (∀ y ∈ e.closed, ContDiffAt ℝ ∞ Ψ y ∧ Ψ y ∈ a.closed ∧ Φ (Ψ y) = y) ∧
    MapsTo Φ a.Ω e.Ω ∧ MapsTo Ψ e.Ω a.Ω

def SmoothCompactData (S : Set (Data N)) :=
  (∀ a ∈ S, Geometry a) ∧ (∃ c > 0, ∀ a ∈ S, c ≤ a.r₀ ∧ ∀ y ∈ a.surface, c ≤ a.κ y) ∧
  ∀ u : ℕ → Data N, (∀ n, u n ∈ S) →
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ a ∈ S, ∃ Φ : ℕ → E N → E N,
      (∀ i, DomainChart a (u (s i)) (Φ i)) ∧ Tendsto (fun i => (u (s i)).r₀) atTop (𝓝 a.r₀) ∧
      ∀ l : ℕ, ∀ ε > 0, ∀ᶠ i in atTop,
        (∀ j ≤ l, ∀ x ∈ a.closed, ‖iteratedFDeriv ℝ j (fun y => Φ i y - y) x‖ < ε) ∧
        Close a l ε ((u (s i)).p ∘ Φ i) a.p ∧ Close a l ε ((u (s i)).q ∘ Φ i) a.q

abbrev Refs (N : ℕ) := Data N → Set (E N) → Family N

abbrev Jets (N : ℕ) := Data N → Set (E N) → Coeff N

abbrev Directions (N : ℕ) := Data N → Set (Field N)

def UniformDirections (S : Set (Data N)) (Y : Directions N) :=
  (∀ a ∈ S, ∀ g ∈ Y a, Smooth a.closed g) ∧
  ∀ k, ∃ C > 0, ∀ a ∈ S, ∀ g ∈ Y a, Close a k C g 0

def vary (a : Data N) (g : Field N) (t : ℝ) := a.mean (a.p + t • g)

def Along (a : Data N) (Y : Set (Field N)) (f : Data N → ℝ) (b : ℝ) :=
  |f a| ≤ b ∧ ∀ g ∈ Y, DifferentiableAt ℝ (fun t => f (vary a g t)) 0 ∧
    |deriv (fun t => f (vary a g t)) 0| ≤ b

def FieldVariation (a : Data N) (K : Set (E N)) (f : ℝ → Field N) (v : Field N) :=
  Smooth K v ∧ UniformFirst K f v ∧ (∀ᶠ t in 𝓝 (0 : ℝ), Smooth K (f t)) ∧
  (∀ k : ℕ, UniformFirst K (fun t => iteratedFDeriv ℝ k (f t)) (iteratedFDeriv ℝ k v)) ∧
  (K = a.surface → ∀ k : ℕ,
    UniformFirst (K ×ˢ (univ : Set (Fin k → Fin N)))
      (fun t z => cov a (f t) k z.1 (fun i => EuclideanSpace.single (z.2 i) 1))
      (fun z => cov a v k z.1 (fun i => EuclideanSpace.single (z.2 i) 1)))

def AlongField (a : Data N) (Y : Set (Field N)) (K : Set (E N)) (f : Data N → Field N)
    (L : Field N → ℝ) (b : ℝ) :=
  Smooth K (f a) ∧ L (f a) ≤ b ∧ ∀ g ∈ Y, ∃ v,
    FieldVariation a K (fun t => f (vary a g t)) v ∧ L v ≤ b

def RegularReferenceAt (a : Data N) (U : Family N) (h : ℝ) :=
  Neumann a (U h) ∧ ∀ x ∈ a.closed, ContDiffAt ℝ ∞ (Function.uncurry U) (h,x)

def CommonRegularity (S : Set (Data N)) (Y : Directions N) (U : Refs N) (W : Jets N) :=
  ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ a ∈ S, ∀ D, Label a D →
    RegularReferenceAt a (U a D) h ∧
    ∀ g ∈ Y a, ∀ t ∈ Ioo (-1 : ℝ) 1,
      let e := vary a g t
      RegularReferenceAt e (U e D) h ∧
      (∀ x ∈ a.closed, ContDiffAt ℝ ∞
        (fun z : (ℝ × ℝ) × E N => U (vary a g z.1.1) D z.1.2 z.2) ((t,h),x)) ∧
      ∀ l, ∀ y ∈ a.surface, ∀ s, ContDiffAt ℝ ∞
        (fun z : (ℝ × E N) × ℝ => W (vary a g z.1.1) D l z.1.2 z.2) ((t,y),s)

def CommonReferences (v : Normal) (S : Set (Data N)) (Y : Directions N) (U : Refs N)
    (W : Jets N) (χ χb : Line) (b : ℝ) :=
  CommonRegularity S Y U W ∧
  (∀ a ∈ S, ∀ D, Label a D → Reference v a D (U a D) ∧
    Expansion v a D (U a D) (W a D) ∧ Composite v a D (U a D) χ χb b) ∧
  ∀ a ∈ S, ∀ e ∈ S, ∀ D F, Label a D → Label e F →
    ∀ y ∈ a.surface ∩ e.surface, (y ∈ D ↔ y ∈ F) →
      JetEq {y} a.q e.q → JetEq {y} (Lap a.p) (Lap e.p) →
      ∀ i s, W a D i y s = W e F i y s

def UniformCoefficients (S : Set (Data N)) (Y : Directions N) (W : Jets N) :=
  ∀ l j k : ℕ, ∃ C > 0, ∀ a ∈ S, ∀ D, Label a D → ∀ y ∈ a.surface, ∀ s,
    AlongField a (Y a) a.surface (fun e z => iteratedDeriv k (W e D l z) s)
      (fun f => covNorm a f j y) (C*(Real.sqrt (1+s^2))^((l : ℤ)+1-k))

def UniformResidual (S : Set (Data N)) (Y : Directions N) (U : Refs N) :=
  ∀ j l : ℕ, ∀ K > (0 : ℝ), ∃ C > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ),
    ∀ a ∈ S, ∀ D, Label a D → ∀ x ∈ a.closed,
      AlongField a (Y a) a.closed (fun e z => logD j (fun u => residual e (U e D) u z) h)
        (fun f => ‖iteratedFDeriv ℝ l f x‖) (C*h^K)

def UniformWeights (S : Set (Data N)) (Y : Directions N) (U : Refs N) :=
  ∃ c > 0, ∃ C > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ a ∈ S, ∀ D, Label a D → ∀ x ∈ a.closed,
    c*weight a h x-C ≤ Z a (U a D) h x ∧
    ∀ i ≤ 1, Along a (Y a) (fun e => logD i (fun u => Z e (U e D) u x) h) (C*weight a h x)

def UniformExpansion (S : Set (Data N)) (Y : Directions N) (U : Refs N) (W : Jets N) :=
  ∀ l i j k : ℕ, ∃ C > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ),
    ∀ a ∈ S, ∀ D, Label a D → ∀ y ∈ a.surface, ∀ s : ℝ, |h*s| ≤ Real.sqrt h →
      AlongField a (Y a) a.surface (fun e z => iteratedDeriv k
          (fun t => logD i (fun u => jetError e (U e D) (W e D) l u z t) h) s)
        (fun f => covNorm a f j y) (C*h^(l+1)*(Real.sqrt (1+s^2))^(l+2))

def UniformComposite (v : Normal) (S : Set (Data N)) (Y : Directions N)
    (U : Refs N) (χ χb : Line) (b : ℝ) :=
  (∀ i j : ℕ, ∃ C > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ a ∈ S, ∀ D, Label a D →
    ∀ y ∈ a.surface, ∀ r : ℝ, |r| < a.r₀ →
      AlongField a (Y a) a.surface (fun e z => logD i (fun u =>
        traceError e (U e D u) r z - innerTerm v e D χ u z r) h)
        (fun f => covNorm a f j y) (C*h^3/(h+|a.q (a.atR y r)|))) ∧
  (∀ i : ℕ, ∃ C > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ a ∈ S, ∀ D, Label a D →
    ∀ z ∈ frontier a.Ω, ∀ n, Outward a.Ω z n → ∀ s ∈ Ico 0 b,
      let x := z - s • n
      Along a (Y a) (fun e => logD i (fun u => U e D u x - e.m x - boundaryTerm e χb u z n s) h)
        (C*h^3/(h+|a.q x|))) ∧
  (∀ i : ℕ, ∃ C > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ a ∈ S, ∀ D, Label a D →
    ∀ x ∈ a.closed \ a.strip, b ≤ Metric.infDist x (frontier a.Ω) →
      Along a (Y a) (fun e => logD i (fun u => U e D u x - e.m x) h) (C*h^3/(h+|a.q x|)))

def UniformRecovery (S : Set (Data N)) (U : Refs N) :=
  ∀ M θ, Orders M θ →
  (∀ B > 0, ∃ C > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ a ∈ S, ∀ u, Member a B M θ h u →
    (∃! D, Label a D ∧ ProfileSign a D u) ∧
    ∀ D, Label a D → ProfileSign a D u → SupLE a (u - U a D h) (C*h^(1+m₀ M θ))) ∧
  ∀ᶠ B in atTop, ∃ c > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ a ∈ S, ∀ D, Label a D → ∀ u,
    Solves a h u → SupLE a (u - U a D h) (c*h^(1+m₀ M θ)) → Layer a D B M θ h u

def UniformPotential (S : Set (Data N)) (Y : Directions N) (U : Refs N) :=
  ∀ j l : ℕ, ∃ C > (0 : ℝ), ∀ᶠ h in 𝓝[>] (0 : ℝ),
    ∀ a ∈ S, ∀ D, Label a D → ∀ x ∈ a.closed,
      AlongField a (Y a) a.closed
        (fun e z => logD j (fun u => Z e (U e D) u z) h)
        (fun f => ‖iteratedFDeriv ℝ l f x‖) (C*h^(-C))

def ReferenceBounds (v : Normal) (S : Set (Data N)) (Y : Directions N) (U : Refs N)
    (W : Jets N) (χ χb : Line) (b : ℝ) :=
  CommonReferences v S Y U W χ χb b ∧ UniformResidual S Y U ∧
  UniformWeights S Y U ∧ UniformPotential S Y U ∧ UniformCoefficients S Y W ∧
  UniformExpansion S Y U W ∧ UniformComposite v S Y U χ χb b

def ComparisonField (d : Data N) (D : Set (E N)) (U : Family N)
    (h δ : ℝ) (u : Field N) :=
  Same d u (U h) ∨ (Solves d h u ∧ ProfileSign d D u ∧ SupLE d (u - U h) (h*|δ|))

def CommonLowerJets (d e : Data N) (D : Set (E N)) :=
  D.Nonempty ∧ Label d D ∧ Label e D ∧ JetEq D d.q e.q ∧ JetEq D (Lap d.p) (Lap e.p)

def UniformLocalSpectrum (S : Set (Data N)) (U V : Refs N) :=
  ∃ c > 0, ∃ r > 0,
    (∀ a ∈ S, r < a.r₀) ∧
    (∀ a ∈ S, ∀ e ∈ S, ∀ D, CommonLowerJets a e D →
      a.tube D (Ioo (-r) r) = e.tube D (Ioo (-r) r)) ∧
    ∀ δ, Flat δ → ∀ L > (0 : ℝ), ∀ k : ℕ, ∀ K > (0 : ℝ), ∃ C > 0,
      ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ a ∈ S, ∀ e ∈ S, ∀ D, CommonLowerJets a e D →
        ∀ u w, ComparisonField a D (U a D) h (δ h) u →
          ComparisonField e D (V e D) h (δ h) w →
          LowClose a e h u w c (C*h^K) ∧
          CompareSimple a e (a.tube D (Ioo (-r) r)) (U a D) (V e D) u w h c L k (C*h^K)

def CompactReferences (v : Normal) (S : Set (Data N)) (Y : Directions N) :=
  ∃ U W χ χb b, ReferenceBounds v S Y U W χ χb b ∧ UniformRecovery S U ∧
    UniformLocalSpectrum S U U
end

/-- Propositions 3.1–3.2 on compact smooth data, with a bounded set of directions. -/
theorem compactReferences (v : Normal) (hv : Calibrated v) (d : Data N)
    (S : Set (Data N)) (hs : CompactData d S)
    (Y : Set (Field N)) (hy : BoundedDirections d Y) :
    CompactReferences v S (fun _ => Y) := by
  sorry

/-- Propositions 3.1, 3.2 and 4.3 in domain coordinates varying smoothly
up to the boundary. Directions act on p in each fixed physical fiber. -/
theorem movingReferences (v : Normal) (hv : Calibrated v) (S : Set (Data N))
    (hs : SmoothCompactData S) (Y : Directions N) (hy : UniformDirections S Y) :
    CompactReferences v S Y := by
  sorry

end Corner
