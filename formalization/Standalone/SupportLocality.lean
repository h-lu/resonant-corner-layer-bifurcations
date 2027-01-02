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

def Down (H : ℕ → ℝ) := (∀ i, 0 < H i) ∧ Antitone H ∧ Tendsto H atTop (𝓝 0)

def FlatOn (d : Data N) (S : Set ℝ) (u v : Family N) : Prop :=
  (∀ᶠ h in 𝓝[>] (0 : ℝ), h ∈ S → Smooth d.closed (u h) ∧ Smooth d.closed (v h)) ∧
  ∀ j : ℕ, ∀ K : ℝ, 0 < K → ∃ C > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ),
    h ∈ S → ∀ x ∈ d.closed, ‖iteratedFDeriv ℝ j (u h - v h) x‖ ≤ C*h^K

def SupLE (d : Data N) (f : Field N) (b : ℝ) := ∀ x ∈ d.closed, |f x| ≤ b

def Pairing (d : Data N) (u v : Field N) := ∫ x in d.Ω, u x * v x

def norm₂ (d : Data N) (u : Field N) := Real.sqrt (Pairing d u u)

def cube (d : Data N) (u : Field N) := ∫ x in d.Ω, (u x)^3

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

def Inertia (d : Data N) (h : ℝ) (u : Field N) (n z : ℕ) :=
  Count d h u (Iio 0) n ∧ Count d h u {0} z

def Nearest (d : Data N) (h : ℝ) (u : Field N) (μ : ℝ) :=
  Level d h u μ ∧ Count d h u {μ} 1 ∧ ∀ ν, Level d h u ν → ν ≠ μ → |μ| < |ν|

def OnlyLevel (d : Data N) (h : ℝ) (u : Field N) (b μ : ℝ) :=
  Nearest d h u μ ∧ |μ| < b ∧ Count d h u (Ioo (-b) b) 1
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

def References (v : Normal) (d : Data N) (R : Set (E N) → Family N) :=
  ∀ D, Label d D → Reference v d D (R D)
end

section -- Corner.Diagrams

def timeH (H t : ℝ) := H * Real.exp t
end

section -- Corner.Reduction
variable {k : ℕ}

def synth (e : Fin k → Field N) (x : E k) : Field N :=
  fun y => ∑ i, x i * e i y

def lift (U : Family N) (h : ℝ) (w : Field N) : Field N := U h + h • w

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
end

section -- Corner.Control

def LowClose (d e : Data N) (h : ℝ) (u w : Field N) (c b : ℝ) :=
  ∀ i : ℕ, 0 < i → ∃ l m, Ordered d h u i l ∧ Ordered e h w i m ∧ (min l m ≤ c → |l-m| ≤ b)
end

section -- Corner.Scalar

structure RealChart (N : ℕ) where
  b : Line
  ψ : Family N
  z : ℝ → ℝ → Field N
  G : ℝ → Line
  Y : ℝ → Line
  m : Line
  u : ℝ → ℝ → Field N

structure ScalarChart (N : ℕ) extends RealChart N where
  μ : ℝ → Line
  s : Line

def RealChart.w (χ : RealChart N) (t x : ℝ) : Field N := x • χ.ψ t + χ.z t x

def RealChart.M₃ (χ : RealChart N) (d : Data N) (t : ℝ) := cube d (χ.ψ t)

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
end

section -- Corner.Variation
local instance AnalyticBounds._proof_1 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1

abbrev VarLevel := ℝ → ℝ → ℂ → ℂ

def DiskAt (μ : ℝ → ℂ → ℂ) (m : Line) (t r : ℝ) :=
  ContDiffAt ℝ ∞ m t ∧ μ t 0 = 0 ∧
  ∀ Y : ℂ, ‖Y‖ < r →
    AnalyticAt ℂ (μ t) Y ∧ ContDiffAt ℝ ∞ (fun u => μ u Y) t ∧
    μ t (star Y) = star (μ t Y)

def SplitScale (μ : ℝ → ℂ → ℂ) (m s : Line) (t r : ℝ) :=
  ContDiffAt ℝ ∞ s t ∧ 0 < s t ∧ |m t| < r^2/2 ∧
  ∃ D E₀ : ℂ → ℂ, (∀ v : ℂ, ‖v‖ < r^2 → AnalyticAt ℂ D v ∧ AnalyticAt ℂ E₀ v ∧
      D (star v) = star (D v) ∧ E₀ (star v) = star (E₀ v)) ∧
    (∀ Y : ℂ, ‖Y‖ < r → μ t Y = 2*Y*D (Y^2) + Y^2*E₀ (Y^2)) ∧
    0 < (D (-(m t : ℂ))).re ∧ (s t : ℂ) * (D (-(m t : ℂ)))^2 = 1 ∧
    (m t < 0 →
      let y : ℂ := Real.sqrt (-m t)
      (μ t y - μ t (-y))^2 = ((-16*m t/s t : ℝ) : ℂ))
end

section -- Corner.Directions

def UniformFirst {ι F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (S : Set ι) (f : ℝ → ι → F) (v : ι → F) :=
  (∀ x ∈ S, HasDerivAt (fun a => f a x) (v x) 0) ∧
  ∀ ε > (0 : ℝ), ∀ᶠ a in 𝓝 (0 : ℝ), ∀ x ∈ S,
    ‖f a x - f 0 x - a • v x‖ ≤ ε*|a|

def FirstBound {ι F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (S : Set ι) (f : ℝ → ι → F) (b : ℝ) :=
  ∃ v, UniformFirst S f v ∧ ∀ x ∈ S, ‖f 0 x‖ ≤ b ∧ ‖v x‖ ≤ b

def FirstJet {X F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (S : Set X) (f : ℝ → X → F)
    (k : ℕ) (b : ℝ) :=
  FirstBound S (fun a => iteratedFDeriv ℝ k (f a)) b
end

section -- Corner.Separation
local instance RealRectangle._proof_2 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1

structure RealPath (N : ℕ) where
  data : ℝ → Data N
  ref : ℝ → Family N
  graph : ℝ → RealChart N

def timeBox (H p : ℝ) := Icc (-(H^p)) (H^p)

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
end

section -- Corner.Comparison

def Automatic (d : Data N) (R : Set (E N) → Family N) (B : ℝ) (M : ℕ) (θ : ℝ) :=
  ∃ C > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ u, Member d B M θ h u →
    (∃! D, Label d D ∧ ProfileSign d D u) ∧
    ∀ D, Label d D → ProfileSign d D u → SupLE d (u - R D h) (C*h^(1+m₀ M θ))

def Converse (d : Data N) (R : Set (E N) → Family N) (B : ℝ) (M : ℕ) (θ : ℝ) :=
  ∃ c > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ D, Label d D → ∀ u, Solves d h u →
    SupLE d (u - R D h) (c*h^(1+m₀ M θ)) → Layer d D B M θ h u

def speedForm (d : Data N) (U : Family N) (h : ℝ) (ψ : Field N) :=
  Pairing d ψ (fun x => logD 1 (fun b => P d b (U b) ψ x) h)

def LocalChoice (S : Set ℝ) (d : Data N) (D : Set (E N)) (U u : Family N) :=
  u = U ∨ ((∀ᶠ h in 𝓝[>] (0 : ℝ), h ∈ S → Solves d h (u h) ∧ ProfileSign d D (u h)) ∧
    ∀ K > (0 : ℝ), ∃ C > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ), h ∈ S → SupLE d (u h-U h) (C*h^(K+1)))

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

def LocalSpectrum (S : Set ℝ) (d e : Data N) (D : Set (E N)) (U V u w : Family N) :=
  ∃ c > 0, ∃ r ∈ Ioo 0 (min d.r₀ e.r₀),
    let T := d.tube D (Ioo (-r) r)
    T = e.tube D (Ioo (-r) r) ∧
    (∀ K > (0 : ℝ), ∃ C > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ), h ∈ S → LowClose d e h (u h) (w h) c (C*h^K)) ∧
    ∀ L > (0 : ℝ), ∀ k : ℕ, ∀ K > (0 : ℝ), ∃ C > 0,
      ∀ᶠ h in 𝓝[>] (0 : ℝ), h ∈ S →
        CompareSimple d e T U V (u h) (w h) h c L k (C*h^K)
end

section -- Corner.Uniform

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

def vary (a : Data N) (g : Field N) (t : ℝ) := a.mean (a.p + t • g)

def Along (a : Data N) (Y : Set (Field N)) (f : Data N → ℝ) (b : ℝ) :=
  |f a| ≤ b ∧ ∀ g ∈ Y, DifferentiableAt ℝ (fun t => f (vary a g t)) 0 ∧
    |deriv (fun t => f (vary a g t)) 0| ≤ b
theorem FieldVariation._proof_1 : type_of%
    (@Algebra.to_smulCommClass ℝ ℝ _ (CommSemiring.toSemiring) (Algebra.id ℝ)) :=
  @Algebra.to_smulCommClass ℝ ℝ _ (CommSemiring.toSemiring) (Algebra.id ℝ)
def FieldVariation (a : Data N) (K : Set (E N)) (f : ℝ → Field N) (v : Field N) :=
  Smooth K v ∧ UniformFirst K f v ∧ (∀ᶠ t in 𝓝 (0 : ℝ), Smooth K (f t)) ∧
  (∀ k : ℕ, @UniformFirst (E N) (type_of% (iteratedFDeriv ℝ k v 0))
    (@ContinuousMultilinearMap.normedAddCommGroup' ℝ (Fin k) ℝ (E N) _ _ _
      (@InnerProductSpace.toNormedSpace ℝ ℝ _ NormedAddCommGroup.toSeminormedAddCommGroup _) _ _)
    (@ContinuousMultilinearMap.normedSpace' ℝ (Fin k) ℝ (E N) _ _ _ _ _ _ ℝ _ _
      FieldVariation._proof_1) K (fun t => iteratedFDeriv ℝ k (f t)) (iteratedFDeriv ℝ k v)) ∧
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
end

section -- Corner.Cluster
local instance Clusters._proof_1 : Nat.AtLeastTwo (3 + 1) := Nat.instAtLeastTwoHAddOfNat 3
local instance coeffs._proof_1 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1
local instance graphEnergy._proof_1 : Nat.AtLeastTwo (2 + 1) := Nat.instAtLeastTwoHAddOfNat 2
variable {k : ℕ}

def PolynomialLog (c : Line) :=
  ∀ i : ℕ, ∃ C > (0 : ℝ), ∀ᶠ h in 𝓝[>] (0 : ℝ), |logD i c h| ≤ C*h^(-C)

def Multiplier (d : Data N) (b : Field N) (c : Line) :=
  Smooth d.closed b ∧ (∀ x ∈ d.closed, 0 < b x) ∧
  (∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < c h ∧ ContDiffAt ℝ ∞ c h) ∧
  PolynomialLog c ∧ PolynomialLog (fun h => (c h)⁻¹)
local instance weighted._proof_1 {N : ℕ} : type_of% (@Lap._proof_1 N) :=
  beta% (fun (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [h : FiniteDimensional ℝ X] => h) (E N)
local instance weighted._proof_2 {N : ℕ} : type_of% (@Pairing._proof_1 N) :=
  beta% (fun (X : Type) [NormedAddCommGroup X] [MeasurableSpace X]
    [h : BorelSpace X] => h) (E N)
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
local instance ClusterEquation._proof_1 {k : ℕ} : type_of% (@Data.κ._proof_1 k) :=
  beta% (fun (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [h : CompleteSpace X] => h) (E k)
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
end

section -- Corner.PhysicalForms
local instance LineDomain._proof_1 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1

structure PhysicalJet (N : ℕ) where
  val : Field N
  grad : E N → E N
local instance fieldJet._proof_1 {N : ℕ} : type_of% (@Data.κ._proof_1 N) :=
  beta% (fun (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [h : CompleteSpace X] => h) (E N)
def fieldJet (u : Field N) : PhysicalJet N := ⟨u, gradient u⟩
theorem PhysicalJet.same._proof_1 {N : ℕ} : type_of% (@Lap._proof_1 N) :=
  beta% (fun (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [h : FiniteDimensional ℝ X] => h) (E N)
theorem PhysicalJet.same._proof_2 {N : ℕ} : type_of% (@Pairing._proof_1 N) :=
  beta% (fun (X : Type) [NormedAddCommGroup X] [MeasurableSpace X]
    [h : BorelSpace X] => h) (E N)
-- The type refers to both preceding proofs. The measure instance in its
-- proof term is inferred independently, as in Corner.PhysicalForms.
local instance PhysicalJet.same._proof_3 {N : ℕ} : type_of%
    (@Measure.instOuterMeasureClass (E N) (@MeasureSpace.toMeasurableSpace (E N)
      (@measureSpaceOfInnerProductSpace (E N) _ _ (@PhysicalJet.same._proof_1 N)
        _ (@PhysicalJet.same._proof_2 N)))) :=
  @Measure.instOuterMeasureClass (E N) (@MeasureSpace.toMeasurableSpace (E N) _)
attribute [local instance] PhysicalJet.same._proof_1 PhysicalJet.same._proof_2
def PhysicalJet.same (d : Data N) (u w : PhysicalJet N) :=
  u.val =ᵐ[volume.restrict d.Ω] w.val ∧ u.grad =ᵐ[volume.restrict d.Ω] w.grad

def SobolevOne (d : Data N) (u : PhysicalJet N) :=
  MemLp u.val 2 (volume.restrict d.Ω) ∧ MemLp u.grad 2 (volume.restrict d.Ω) ∧
  ∀ φ : Field N, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ d.Ω →
    ∀ i : Fin N, (∫ x in d.Ω, u.val x * gradient φ x i + u.grad x i * φ x) = 0

def CompactEmbedding (d : Data N) :=
  ∀ u : ℕ → PhysicalJet N, (∀ i, SobolevOne d (u i) ∧
    (∫ x in d.Ω, ((u i).val x)^2 + ‖(u i).grad x‖^2) ≤ 1) →
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ w : Field N, MemLp w 2 (volume.restrict d.Ω) ∧
      Tendsto (fun i => norm₂ d ((u (σ i)).val - w)) atTop (𝓝 0)

def neumannForm (d : Data N) (U : Family N) (c : Line) (h : ℝ) (u w : PhysicalJet N) :=
  c h * ∫ x in d.Ω, h^2 * @inner ℝ (E N)
    (@InnerProductSpace.toInner ℝ (E N) _
      (@PiLp.seminormedAddCommGroup 2 (Fin N) (fun _ => ℝ) _ _
        (fun _ => NormedAddCommGroup.toSeminormedAddCommGroup)) _)
    (u.grad x) (w.grad x) + Z d U h x * u.val x * w.val x

def WeakMode (d : Data N) (U : Family N) (b : Field N) (c : Line) (h l : ℝ)
    (u : PhysicalJet N) :=
  SobolevOne d u ∧ weighted d b c h u.val u.val = 1 ∧
    ∀ w, SobolevOne d w → neumannForm d U c h w u = l * weighted d b c h w.val u.val

def PhysicalSpectrum (d : Data N) (U : Family N) (b : Field N) (c : Line) (h : ℝ) :=
  (∀ l u, WMode d U b c h l u → WeakMode d U b c h l (fieldJet u)) ∧
  (∀ l u, WeakMode d U b c h l u →
    ∃ w, WMode d U b c h l w ∧ u.same d (fieldJet w)) ∧
  (∃ l : ℕ → ℝ, ∃ e : ℕ → Field N, Monotone l ∧ Tendsto l atTop atTop ∧
    (∀ i, WMode d U b c h (l i) (e i)) ∧
    (∀ i j, i ≠ j → weighted d b c h (e i) (e j) = 0) ∧
    ∀ f : Field N, MemLp f 2 (volume.restrict d.Ω) → ∀ ε > (0 : ℝ),
      ∃ n : ℕ, ∃ a : Fin n → ℝ,
        let w := f - ∑ i, a i • e i.val
        weighted d b c h w w < ε^2) ∧
  (∀ i : ℕ, 0 < i → ∃! l, Ordered d h (U h) i l) ∧
  (∀ l u, Mode d h (U h) l u ↔ WMode d U 1 1 h l u) ∧
  ∃ n z, Inertia d h (U h) n z ∧ WCount d U b c h (Iio 0) n ∧ WCount d U b c h {0} z
end

/-- §§4–5. Weighted and unweighted Neumann spectra at a fixed parameter,
including equality of the inertia under the positive multiplier. -/
theorem physicalSpectrum (d : Data N) (hd : Geometry d) (U : Family N) (h : ℝ)
    (hh : 0 < h) (hu : ∀ x ∈ d.closed, ContDiffAt ℝ 2 (U h) x)
    (b : Field N) (hb : Smooth d.closed b) (hpos : ∀ x ∈ d.closed, 0 < b x)
    (c : Line) (hc : 0 < c h) :
    CompactEmbedding d ∧ PhysicalSpectrum d U b c h := by
  sorry

/-- Proposition 3.2. The forward assertion uses every fixed positive B. -/
theorem profileRecovery (v : Normal) (hv : Calibrated v) (d : Data N) (hd : Geometry d)
    (R : Set (E N) → Family N) (hR : References v d R)
    (M : ℕ) (θ : ℝ) (ho : Orders M θ) :
    (∀ B > 0, Automatic d R B M θ) ∧ (∀ᶠ B in atTop, Converse d R B M θ) := by
  sorry

/-- Proposition 4.3. D is the same Euclidean subset, the domains may differ. -/
theorem jetLocality (v : Normal) (hv : Calibrated v) (d e : Data N)
    (hd : Geometry d) (he : Geometry e) (D : Set (E N)) (hne : D.Nonempty)
    (hD : Label d D) (hE : Label e D) (hq : JetEq D d.q e.q)
    (hp : JetEq D (Lap d.p) (Lap e.p)) (U V u w : Family N)
    (hU : Reference v d D U) (hV : Reference v e D V)
    (S : Set ℝ) (hu : LocalChoice S d D U u) (hw : LocalChoice S e D V w) :
    LocalSpectrum S d e D U V u w := by
  sorry

/-- Uniform comparison also for different uniform choices of the reference. -/
theorem compactLocality (v : Normal) (hv : Calibrated v) (S : Set (Data N))
    (hs : SmoothCompactData S) (U V : Refs N)
    (hU : ∃ Y W χ χb b, ReferenceBounds v S Y U W χ χb b)
    (hV : ∃ Y W χ χb b, ReferenceBounds v S Y V W χ χb b) :
    UniformLocalSpectrum S U V := by
  sorry

/-- Lemma 5.4. The moving interval has a polynomial logarithmic radius.
The fixed-parameter alternative uses a constant external parameter. -/
theorem boundedClusters (v : Normal) (hv : Calibrated v) (d : Data N) (hd : Geometry d)
    (D : Set (E N)) (hD : Label d D) (U : Family N) (hU : Reference v d D U)
    (b : Field N) (c : Line) (hb : Multiplier d b c) (H : ℕ → ℝ) (hh : Down H)
    (k : ℕ → ℕ) (hk : ∃ K, ∀ i, k i ≤ K) (L : ℝ) (hL : 0 < L) :
    (Clusters d U b c H k L →
      ClusterGraphs d U b c H k (fun i => Icc (-((H i)^L)/2) ((H i)^L/2)) true) ∧
    (∀ S, FixedClusters d U b c H k L S → ClusterGraphs d U b c H k S false) := by
  sorry

/-- Lemma 6.2 for a collection of varying base points and directions on
a common physical domain. Only real input is supplied. The power disk and
all estimates are conclusions, uniform on a sufficiently short window. -/
theorem dataSeparation {ι : Type} (Ω : Set (E N)) (ho : Domain Ω) (hN : 2 ≤ N)
    (H : ℕ → ℝ) (hh : Down H) (L A₀ T p : ℝ)
    (hL : 0 < L) (hA : 0 < A₀) (hT : 0 < T) (hp : 0 < p)
    (f : ℕ → ι → RealPath N) (hreal : RealPaths Ω H L A₀ T p f) :
    ∃ b > (0 : ℝ), ∀ᶠ P₀ in atTop, p < P₀ ∧
      ∃ χ F, SpectralPaths H L T P₀ b f χ F := by
  sorry

end Corner
