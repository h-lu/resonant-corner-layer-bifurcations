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
def Down (H : ℕ → ℝ) := (∀ i, 0 < H i) ∧ Antitone H ∧ Tendsto H atTop (𝓝 0)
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
def Inertia (d : Data N) (h : ℝ) (u : Field N) (n z : ℕ) :=
  Count d h u (Iio 0) n ∧ Count d h u {0} z
def Regular (d : Data N) (h : ℝ) (u : Field N) := ¬ Level d h u 0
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
section -- Corner.Comparison
def SpatialBound (S : Set (E N)) (f : Field N) (k : ℕ) (b : ℝ) :=
  ∀ x ∈ S, ‖iteratedFDeriv ℝ k f x‖ ≤ b
end
section -- Corner.Tools
local instance Division._proof_1 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1
def ShiftedSolve (V f u : Line) (b : ℝ) :=
  ContDiff ℝ 2 u ∧ Integrable (fun s => (u s)^2) ∧ ∀ s, A V u s + b*u s = f s
def ResolventMoment (v : Normal) (t b : ℝ) :=
  ∃ w, ShiftedSolve v.lower (fun s => (v.φ s)^2) w (t*v.a) ∧
    Integrable (fun s => (v.φ s)^2*w s) ∧ b = ∫ s, (v.φ s)^2*w s
end
section -- Corner.Cluster
local instance coeffs._proof_1 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1
variable {k : ℕ}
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
open scoped BoundedContinuousFunction
end
section -- Corner.Tori
local instance period._proof_1 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1
structure Revolution where
  I : Set ℝ
  γ : ℝ → ℝ → E 2
  normal : ℝ → ℝ → E 2
  qjet : ℕ → ℝ → ℝ → ℝ
  pjet : ℕ → ℝ → ℝ → ℝ
def period := 2 * Real.pi
def SmoothPeriodic {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (I : Set ℝ) (g : ℝ → ℝ → V) :=
  ∀ ρ ∈ I, Function.Periodic (g ρ) period ∧
    ∀ s : ℝ, ContDiffAt ℝ ∞ (Function.uncurry g) (ρ,s)
def Meridian (γ n : ℝ → E 2) (ρ : ℝ) :=
  InjOn γ (Ico 0 period) ∧
  (∀ t, deriv γ t ≠ 0 ∧ 0 < γ t 0) ∧
  (∃ A : Set (E 2), Domain A ∧ frontier A = Set.range γ ∧
    ∀ t, Outward A (γ t) (n t)) ∧
  ρ = period / (∫ t in (0 : ℝ)..period, ‖deriv γ t‖ / γ t 0)
def TorusFamily (f : Revolution) :=
  IsOpen f.I ∧ IsConnected f.I ∧ f.I ⊆ Ioi 0 ∧
  SmoothPeriodic f.I f.γ ∧ SmoothPeriodic f.I f.normal ∧
  (∀ i, SmoothPeriodic f.I (f.qjet i) ∧ SmoothPeriodic f.I (f.pjet i)) ∧
  ∀ ρ ∈ f.I, Meridian (f.γ ρ) (f.normal ρ) ρ ∧
    ∀ t, f.qjet 0 ρ t = 0 ∧ f.qjet 1 ρ t = 1/(f.γ ρ t 0)^3 ∧ f.pjet 0 ρ t = 0
def revPoint (f : Revolution) (ρ t φ r : ℝ) : E 3 :=
  let a := f.γ ρ t 0 + r*f.normal ρ t 0
  !₂[a*Real.cos φ, a*Real.sin φ, f.γ ρ t 1 + r*f.normal ρ t 1]
abbrev Placement := E 3 ≃ᵃⁱ[ℝ] E 3
def torus (f : Revolution) (ρ : ℝ) (g : Placement) :=
  {x | ∃ t φ, x = g (revPoint f ρ t φ 0)}
def Realizes (f : Revolution) (ρ : ℝ) (g : Placement) (q source : Field 3) :=
  ∀ i : ℕ, ∀ t φ : ℝ,
    iteratedDeriv i (fun r => q (g (revPoint f ρ t φ r))) 0 = f.qjet i ρ t ∧
    iteratedDeriv i (fun r => source (g (revPoint f ρ t φ r))) 0 = f.pjet i ρ t
def Full (I G : Set ℝ) := G ⊆ I ∧ volume (I \ G) = 0
end
section -- Corner.Cylinder
local instance ModelSmooth._proof_1 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1
local instance PlaneModel._proof_1 : Nat.AtLeastTwo (2 + 1) := Nat.instAtLeastTwoHAddOfNat 2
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
local instance Cylinder.b._proof_1 : type_of% Meridian._proof_1 := @Nat.instNeZeroSucc 1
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
def Summed (v : Normal) (M : Cylinder) (d : Data N) (D : Set (E N))
    (U : Family N) (point : ℝ → ℝ → E N) :=
  (∀ W, Expansion v d D U W → ∀ z x φ, M.first z x = W 1 (point x φ) (M.a x*z)) ∧
  ∀ i j : ℕ, ∀ K > (0 : ℝ), ∃ C > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ),
    ∀ z : ℝ, |z| ≤ 2*Rlog h → ∀ x φ : ℝ,
    ‖iteratedFDeriv ℝ i (fun p : ℝ × ℝ × ℝ => logD j (fun t =>
      M.potential t p.1 p.2.1 -
      Z d U t (d.atR (point p.2.1 p.2.2) (t * M.a p.2.1 * p.1))) h) (z,x,φ)‖ ≤ C*h^K
def PlaneModel (v : Normal) (d : Data 2) (D : Set (E 2)) (M : Cylinder) :=
  ModelSmooth M ∧ M.toroidal = false ∧ InjOn M.γ (Ico 0 period) ∧ Set.range M.γ = D ∧
  (∀ x, M.n x = d.normal (M.γ x) ∧ M.a x = (d.κ (M.γ x))^(-1/3 : ℝ)) ∧
  ∀ A, Label d A → D ⊆ A → ∀ U, Reference v d A U → Summed v M d A U (fun x _ => M.γ x)
def rev (M : Cylinder) (x φ : ℝ) : E 3 :=
  !₂[M.a x*Real.cos φ, M.a x*Real.sin φ, M.γ x 1]
def TorusModel (v : Normal) (f : Revolution) (ρ : ℝ) (M : Cylinder) :=
  ModelSmooth M ∧ M.toroidal = true ∧ M.ρ = ρ ∧
  (∀ x, M.a x = M.γ x 0) ∧
  (∃ y : Line, ContDiff ℝ ∞ y ∧ (∀ x, 0 < deriv y x ∧ y (x+period) = y x + period) ∧
    M.γ = f.γ ρ ∘ y ∧ M.n = f.normal ρ ∘ y) ∧
  ∀ (d : Data 3) (g : Placement), Geometry d → Label d (torus f ρ g) →
    Realizes f ρ g d.q (Lap d.p) → ∀ D, Label d D → torus f ρ g ⊆ D →
    ∀ U, Reference v d D U → Summed v M d D U (fun x φ => g (rev M x φ))
def dz (u : Wave) (z x : ℝ) := deriv (fun t => u t x) z
def dx (u : Wave) (z x : ℝ) := deriv (u z) x
def fixedR (M : Cylinder) (u : Wave) (z x : ℝ) :=
  dx u z x - (z * deriv M.a x / M.a x : ℝ) * dz u z x
def rapidWave (u : Wave) :=
  ContDiff ℝ ∞ (Function.uncurry u) ∧ (∀ z, Function.Periodic (u z) period) ∧
    ∀ i j : ℕ, ∃ C > 0, ∀ z x : ℝ,
      (1+|z|)^j * ‖iteratedFDeriv ℝ i (Function.uncurry u) (z,x)‖ ≤ C
def avg (f : Line) := (∫ x in (0 : ℝ)..period, f x) / period
def cylInt (f : Wave) := (∫ x in (0 : ℝ)..period, ∫ z, f z x) / (period : ℂ)
def bracket (u w : Wave) := cylInt (fun z x => star (u z x)*w z x)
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
def pairingValue (v : Normal) (M : Cylinder) (h : ℝ) (m : ℕ) (f : Wave) (b : ℝ) :=
  ∃ u, CInverse v M h m f u ∧ bracket f u = (b : ℂ)
def modeIndex (n : ℕ) (second : Bool) :=
  if n = 0 then 1 else 2*n + if second then 1 else 0
abbrev Levels := ℝ → ℕ → ℕ → Bool → ℝ
def Enumerates (v : Normal) (M : Cylinder) (L : Levels) :=
  ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ n m s, COrdered v M h m (modeIndex n s) (L h n m s)
def meanLevel (L : Levels) (h : ℝ) (n m : ℕ) := (L h n m false+L h n m true)/2
def meridianK (M : Cylinder) (h : ℝ) (n : ℕ) := h*M.ρ*n
def betaZero (v : Normal) (M : Cylinder) (x : ℝ) :=
  2*(M.a x)^2 * ∫ z, M.first z x * (v.φ z)^2
def waveCompare (v : Normal) (M : Cylinder) (h : ℝ) (n m : ℕ) :=
  -v.a + (meridianK M h n)^2 + (h*m)^2 + h*avg (betaZero v M)
end
section -- Corner.Summation
local instance InnerSum._proof_1 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1
def ShapeInterval (I K : Set ℝ) :=
  K ⊆ I ∧ ∃ a b : ℝ, a < b ∧ K = Icc a b
abbrev ShapeJets := ℕ → ℝ → ℝ → Line
def radialVolume (M : Cylinder) (x r : ℝ) := M.c r x * M.b r x
def meanCurvature (M : Cylinder) (x r : ℝ) :=
  deriv (radialVolume M x) r / radialVolume M x r
def parallelLap (M : Cylinder) (r : ℝ) (u : Line) (x : ℝ) :=
  let lengthX := fun y => M.a y * M.c r y / M.ρ
  deriv (fun y => M.b r y * deriv u y / lengthX y) x / (lengthX x * M.b r x)
def formalDefect (f : Revolution) (ρ : ℝ) (M : Cylinder) (y : Line)
    (W : ShapeJets) (j : ℕ) (x s h : ℝ) :=
  let w := fun t u => ∑ l ∈ Finset.range (j+1), h^l * W l ρ t u
  let q := ∑ l ∈ Finset.range (j+1),
    h^l * s^(l+1) * f.qjet (l+1) ρ (y x) / (l+1).factorial
  let p := ∑ l ∈ Finset.range (j+1),
    (h*s)^l * f.pjet l ρ (y x) / l.factorial
  let r := h*s
  (-iteratedDeriv 2 (fun t => w t x) s) + (w s x)^2 - q^2 - h*p -
    h * meanCurvature M x r * deriv (fun t => w t x) s - h^2 * parallelLap M r (w s) x
def JetRecursion (v : Normal) (f : Revolution) (ρ : ℝ) (M : Cylinder)
    (y : Line) (W : ShapeJets) :=
  (∀ x, 0 < deriv y x ∧ y (x+period) = y x + period) ∧
  M.γ = f.γ ρ ∘ y ∧ M.n = f.normal ρ ∘ y ∧
  (∀ x s, W 0 ρ s x = v.lower (s / M.a x) / (M.a x)^2) ∧
  (∀ x z, M.first z x = W 1 ρ (M.a x*z) x) ∧
  ∀ j x s, iteratedDeriv j (formalDefect f ρ M y W j x s) 0 = 0
def scaledTerm (M : ℝ → Cylinder) (W : ShapeJets) (θ : Line) (ε : ℕ → ℝ)
    (j : ℕ) (ρ h z x : ℝ) :=
  θ (h / ε j) * h^(j+1) * W (j+1) ρ ((M ρ).a x*z) x
def InnerSum (v : Normal) (f : Revolution) (K : Set ℝ) (M : ℝ → Cylinder) :=
  ∃ y : ℝ → Line, ∃ W : ShapeJets, ∃ χ : Line, ∃ θ : Line, ∃ ε : ℕ → ℝ,
    Cut θ 1 ∧ Down ε ∧ StrictAnti ε ∧
    (∀ ρ ∈ K, (M ρ).cutoff = χ ∧ JetRecursion v f ρ (M ρ) (y ρ) W ∧
      ∀ x, ContDiffAt ℝ ∞ (Function.uncurry y) (ρ,x) ∧
        ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => (M z.1).γ z.2) (ρ,x) ∧
        ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => (M z.1).n z.2) (ρ,x) ∧
        ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => (M z.1).a z.2) (ρ,x)) ∧
    (∀ j, ∀ ρ ∈ K, ∀ s, Function.Periodic (W j ρ s) period ∧ ∀ x, ContDiffAt ℝ ∞
      (fun p : ℝ × ℝ × ℝ => W j p.1 p.2.1 p.2.2) (ρ,s,x)) ∧
    (∀ j k : ℕ, ∃ C > 0, ∀ ρ ∈ K, ∀ s x,
      ‖iteratedFDeriv ℝ k (fun p : ℝ × ℝ × ℝ => W j p.1 p.2.1 p.2.2) (ρ,s,x)‖ ≤
        C*(1+|s|)^(j+1)) ∧
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ ρ ∈ K, ∀ z : ℝ, |z| ≤ 2*Rlog h → ∀ x,
      ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℝ × ℝ =>
        (M p.1).potential p.2.1 p.2.2.1 p.2.2.2) (ρ,h,z,x) ∧
      (M ρ).potential h z x = 2 * (W 0 ρ ((M ρ).a x*z) x +
        ∑' j, scaledTerm M W θ ε j ρ h z x) ∧
      ∀ j : ℕ, ∀ k ≤ j+1,
        ‖iteratedFDeriv ℝ k (fun p : ℝ × ℝ × ℝ × ℝ =>
          scaledTerm M W θ ε j (ρ*Real.exp p.1) (h*Real.exp p.2.1)
            p.2.2.1 p.2.2.2) (0,0,z,x)‖ ≤
              (1/2 : ℝ)^(j+1) * h^(((j : ℝ)+1)/2)
end
section -- Corner.Waves
local instance High._proof_1 : Nat.AtLeastTwo (2 + 1) := Nat.instAtLeastTwoHAddOfNat 2
local instance WaveSpeed._proof_1 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1
def phase (s : ℝ) : ℂ := Complex.exp (Complex.I * s)
def conjugateWave (u : Wave) : Wave := fun z x => star (u z x)
def demodulate (n : ℕ) (u : Wave) : Wave := fun z x => phase (-(n*x)) * u z x
def PairFrame (v : Normal) (M : Cylinder) (L : Levels) (h : ℝ) (n m : ℕ) (u : Wave) :=
  rapidWave u ∧ bracket u u = 1 ∧ bracket u (conjugateWave u) = 0 ∧
  ∀ s : Bool, ∀ w, CMode v M h m (L h n m s) w →
    ∃ a b : ℂ, ∀ z x, w z x = a*u z x + b*star (u z x)
def NearEnergy (v : Normal) (M : Cylinder) (L : Levels) (c h : ℝ) (n m : ℕ) :=
  (M.toroidal = true ∨ m = 0) ∧
  (|waveCompare v M h n m| ≤ c ∨ ∃ s, |L h n m s| ≤ c)
def High (h : ℝ) (n : ℕ) := h^(-1/3 : ℝ) ≤ (n : ℝ)
abbrev Traveling := ℝ → ℕ → ℕ → Wave
abbrev PhaseFamily := ℝ → ℕ → ℕ → Line
def LeadingWave (v : Normal) (p : Line) : Wave := fun z x => phase (p x) * v.φ z
def WaveError (u : Wave) (i j : ℕ) (b : ℝ) :=
  ∀ z x : ℝ, (1+|z|)^j * ‖iteratedFDeriv ℝ i (Function.uncurry u) (z,x)‖ ≤ b
def LevelLaw (v : Normal) (M : Cylinder) (L : Levels) (c C h : ℝ) :=
  (∀ n m s, COrdered v M h m (modeIndex n s) (L h n m s)) ∧
  (∀ m, M.toroidal = true ∨ m = 0 →
    ∃ p ≤ 2, CCount v M h m (Icc (-(h^3)) (h^3)) p) ∧
  ∀ n m, NearEnergy v M L c h n m → ∀ s, |L h n m s - waveCompare v M h n m| ≤ C*h^2
def WaveSpeed (M : Cylinder) (L : Levels) (h C : ℝ) (n m : ℕ) (s : Bool) :=
  DifferentiableAt ℝ (fun a => L a n m s) h ∧
  |logD 1 (fun a => L a n m s) h - 2*((meridianK M h n)^2 + (h*m)^2)| ≤
    C * (if M.toroidal then h^2 else h)
def TravelingAt (v : Normal) (M : Cylinder) (L : Levels) (ψ : Traveling) (p : PhaseFamily)
    (h : ℝ) (n m : ℕ) :=
  PairFrame v M L h n m (ψ h n m) ∧
  ContDiff ℝ ∞ (p h n m) ∧ Function.Periodic (p h n m) period ∧
  (M.toroidal = true → p h n m = 0) ∧
  ∀ x, deriv (p h n m) x = (avg (betaZero v M) - betaZero v M x)/(2*M.ρ*meridianK M h n)
def WaveExpansion (v : Normal) (M : Cylinder) (L : Levels) (ψ : Traveling) (p : PhaseFamily)
    (c : ℝ) :=
  ∃ a : ℕ → ℝ → Wave,
    (∀ l, ∀ k > (0 : ℝ), rapidWave (a l k) ∧ ∀ z x,
      ContDiffAt ℝ ∞ (fun w : ℝ × ℝ × ℝ => a l w.1 w.2.1 w.2.2) (k,z,x)) ∧
    ∀ i j J : ℕ, ∃ C > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ),
    ∀ n m, NearEnergy v M L c h n m → High h n →
      let k := meridianK M h n
      let approx := LeadingWave v (p h n m) +
        ∑ l ∈ Finset.range J, (h^(l+1)) • a (l+1) k
      WaveError (demodulate n (ψ h n m) - approx) i j (C*(h/k)^(J+1))
def Waves (v : Normal) (M : Cylinder) (L : Levels) (ψ : Traveling) :=
  Enumerates v M L ∧ (M.toroidal = true → betaZero v M = 0) ∧
  ∃ c > 0, ∃ C > 0, ∃ ε > 0, ∃ p : PhaseFamily,
    (∀ n m s, LocallyLipschitzOn (Ioo 0 ε) (fun h => L h n m s)) ∧
    (∀ h ∈ Ioo 0 ε, LevelLaw v M L c C h ∧
      ∀ n m, NearEnergy v M L c h n m → High h n → TravelingAt v M L ψ p h n m) ∧
    (∀ᵐ h ∂volume.restrict (Ioo 0 ε), ∀ n m, NearEnergy v M L c h n m →
      ∀ s, WaveSpeed M L h C n m s) ∧
    (∀ K > (0 : ℝ), ∃ b > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ n m,
      NearEnergy v M L c h n m → High h n → |L h n m true - L h n m false| ≤ b*h^K) ∧
    WaveExpansion v M L ψ p c
def ShapeBounds (v : Normal) (I : Set ℝ) (M : ℝ → Cylinder) (L : ℝ → Levels)
    (ψ : ℝ → Traveling) :=
  ∀ K : Set ℝ, IsCompact K → K ⊆ I → ∃ c > 0, ∃ C > 0, ∃ ε > 0,
    (∀ n m s, LocallyLipschitzOn (K ×ˢ Ioo 0 ε) (fun z => L z.1 z.2 n m s)) ∧
    (∀ ρ ∈ K, ∀ h ∈ Ioo 0 ε, LevelLaw v (M ρ) (L ρ) c C h ∧
      ∀ n m, NearEnergy v (M ρ) (L ρ) c h n m → High h n →
        PairFrame v (M ρ) (L ρ) h n m (ψ ρ h n m) ∧
        ∀ z x, ContDiffAt ℝ ∞ (fun w : ℝ × ℝ × ℝ × ℝ =>
          ψ w.1 w.2.1 n m w.2.2.1 w.2.2.2) (ρ,h,z,x)) ∧
    (∀ ρ ∈ K, ∀ᵐ h ∂volume.restrict (Ioo 0 ε), ∀ n m,
      NearEnergy v (M ρ) (L ρ) c h n m → ∀ s, WaveSpeed (M ρ) (L ρ) h C n m s) ∧
    (∀ h ∈ Ioo 0 ε, ∀ᵐ ρ ∂volume.restrict K, ∀ n m,
      NearEnergy v (M ρ) (L ρ) c h n m → ∀ s,
        DifferentiableAt ℝ (fun r => L r h n m s) ρ ∧
        |logD 1 (fun r => L r h n m s) ρ - 2*(meridianK (M ρ) h n)^2| ≤ C*h^2) ∧
    (∀ j > (0 : ℝ), ∃ b > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ ρ ∈ K, ∀ n m,
      NearEnergy v (M ρ) (L ρ) c h n m → High h n →
      |L ρ h n m true - L ρ h n m false| ≤ b*h^j) ∧
    ∀ i j k l : ℕ, ∃ b > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ ρ ∈ K, ∀ n m,
      NearEnergy v (M ρ) (L ρ) c h n m → High h n →
      WaveError (fun z x => iteratedDeriv k (fun t => iteratedDeriv l (fun u =>
        demodulate n (ψ (ρ*Real.exp u) (h*Real.exp t) n m) z x - (v.φ z : ℂ)) 0) 0)
        i j (b*h/meridianK (M ρ) h n)
def TransportBounds (K : Set ℝ) (a : ℕ → ℝ → ℝ → Wave) :=
  (∀ l, ∀ ρ ∈ K, ∀ k > (0 : ℝ), rapidWave (a l ρ k) ∧
    ∀ z x, ContDiffAt ℝ ∞ (fun w : ℝ × ℝ × ℝ × ℝ =>
      a l w.1 w.2.1 w.2.2.1 w.2.2.2) (ρ,k,z,x)) ∧
  ∀ R > (0 : ℝ), ∀ l i j p q : ℕ, ∃ C > 0, ∀ ρ ∈ K, ∀ k ∈ Ioc 0 R,
    WaveError (fun z x => iteratedDeriv p (fun u => iteratedDeriv q
      (fun t => a l (ρ*Real.exp u) (k*Real.exp t) z x) 0) 0) i j (C/k^l)
def TorusExpansion (v : Normal) (I : Set ℝ) (M : ℝ → Cylinder) (L : ℝ → Levels)
    (ψ : ℝ → Traveling) :=
  ∀ K : Set ℝ, IsCompact K → K ⊆ I →
    ∃ c > 0, ∃ a : ℕ → ℝ → ℝ → Wave, TransportBounds K a ∧
    ∀ i j p q J : ℕ,
    ∃ b > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ ρ ∈ K, ∀ n m,
      NearEnergy v (M ρ) (L ρ) c h n m → High h n →
      let err := fun t u : ℝ =>
        let r := ρ * Real.exp u
        let H := h * Real.exp t
        let k := meridianK (M r) H n
        demodulate n (ψ r H n m) - LeadingWave v 0 -
          ∑ l ∈ Finset.range J, H^(l+1) • a (l+1) r k
      (∀ z x, ContDiffAt ℝ ∞ (fun w : ℝ × ℝ × ℝ × ℝ =>
        err w.1 w.2.1 w.2.2.1 w.2.2.2) (0,0,z,x)) ∧
      WaveError (fun z x => iteratedDeriv p (fun t =>
        iteratedDeriv q (fun u => err t u z x) 0) 0)
        i j (b*(h/meridianK (M ρ) h n)^(J+1))
def SeparateDegrees (v : Normal) (M : Cylinder) :=
  ∀ᶠ h in 𝓝[>] (0 : ℝ),
    {m : ℕ | ∃ l : ℝ, |l| ≤ h^8 ∧ ∃ u, CMode v M h m l u}.Subsingleton
def sourceK (M : Cylinder) (h : ℝ) (u : Wave) : Wave :=
  fun z x => (multiplier M h z x : ℂ) * u z x * star (u z x)
def sourceW (M : Cylinder) (h : ℝ) (u : Wave) : Wave :=
  fun z x => (multiplier M h z x : ℂ) * (u z x)^2
def Coefficients (v : Normal) (M : Cylinder) (h : ℝ) (m : ℕ) (ψ : Wave) (B C : ℝ) :=
  let K := sourceK M h ψ
  let W := sourceW M h ψ
  ∃ p q r s : ℝ, pairingValue v M h 0 K p ∧ pairingValue v M h 0 W q ∧
    pairingValue v M h (2*m) K r ∧ pairingValue v M h (2*m) W s ∧
    B = -4*p-2*s ∧ C = -4*(p+q+r)
def Bstar (v : Normal) (M : Cylinder) (b : ℝ) :=
  ∃ p q, ResolventMoment v 0 p ∧ ResolventMoment v 4 q ∧
    b = -avg (fun x => (Nzero M x)^2) * (4*p+2*q) ∧ 0 < b
def RealQuartic (v : Normal) (M : Cylinder) (h : ℝ) (m : ℕ) (d : Wave) (Q : ℝ) :=
  ∃ p q, pairingValue v M h 0 (sourceK M h d) p ∧
    pairingValue v M h (2*m) (sourceW M h d) q ∧ Q = -4*p-2*q
def OneQuartic (v : Normal) (M : Cylinder) (h : ℝ) (ψ : Wave) (u : ℂ) (Q : ℝ) :=
  let w := fun z x => u*ψ z x + star (u*ψ z x)
  let f := sourceW M h w
  let orth := fun a => rapidWave a ∧ bracket ψ a = 0 ∧ bracket (conjugateWave ψ) a = 0
  ∃ Y, orth Y ∧ (∀ a, orth a → cylinderForm v M h 0 a Y = bracket a f) ∧
    bracket f Y = -(Q : ℂ)
def OnePair (v : Normal) (M : Cylinder) (L : Levels) (ψ : Traveling) :=
  ∃ B, Bstar v M B ∧ ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ᶠ h in 𝓝[>] (0 : ℝ),
    ∀ n : ℕ, 0 < n → (∀ s, |L h n 0 s| ≤ δ*h) → ∀ u : ℂ,
      ∃ Q, OneQuartic v M h (ψ h n 0) u Q ∧ |Q-B*‖u‖^4| ≤ ε*‖u‖^4
def twoWave (ψ : Wave) (u w : ℂ) : Wave :=
  fun z x => u * ψ z x + star w * star (ψ z x)
def quartic (B C : ℝ) (u w : ℂ) := B*(‖u‖^4 + ‖w‖^4) + 2*C*‖u*w‖^2
def CenterAt (L : Levels) (h : ℝ) (n m : ℕ) := High h n ∧ 0 < m ∧ meanLevel L h n m = 0
def SectorSign (s B C : ℝ) :=
  ((s < 1/4 ∨ 3/4 < s) → 0 < B+C) ∧ (1/4 < s → s < 3/4 → B+C < 0)
def Interaction (v : Normal) (M : Cylinder) (L : Levels) (ψ : Traveling) :=
  ∃ b, Bstar v M b ∧ ∃ c > 0, ∃ B C : ℝ → ℕ → ℕ → ℝ,
    (∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ n m, CenterAt L h n m →
      Coefficients v M h m (ψ h n m) (B h n m) (C h n m) ∧
      c*h^8 ≤ |B h n m + C h n m| ∧ c*h^8 ≤ |B h n m - C h n m|) ∧
    (∀ ε > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ n m, CenterAt L h n m → |B h n m - b| ≤ ε) ∧
    (∀ K > (0 : ℝ), ∃ a > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ n m, CenterAt L h n m →
      ∀ u w, ∃ Q, RealQuartic v M h m (twoWave (ψ h n m) u w) Q ∧
        |Q - quartic (B h n m) (C h n m) u w| ≤ a*h^K*(‖u‖+‖w‖)^4) ∧
    ∀ K : Set ℝ, IsCompact K → K ⊆ Ioo 0 1 \ {1/4,3/4} →
      ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ n m, CenterAt L h n m →
        let s := (meridianK M h n)^2/v.a
        s ∈ K → SectorSign s (B h n m) (C h n m)
def MeridianSpan (v : Normal) (M : Cylinder) (h : ℝ) (m : ℕ) (r : ℝ) :=
  Submodule.span ℂ {u : Wave | ∃ l : ℝ, |l| ≤ r ∧ CMode v M h m l u}
def LowMeridian (v : Normal) (M : Cylinder) (L : Levels) :=
  ∃ c > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ (n m : ℕ) (s : Bool), (n : ℝ) ≤ h^(-1/3 : ℝ) →
    |L h n m s| ≤ h^9 → 0 < m ∧
    ∀ u ∈ MeridianSpan v M h m (h^9), 2*(bracket u u).re = 1 →
      ∃ Q, RealQuartic v M h m u Q ∧ c ≤ Q
def CentersLaw (v : Normal) (M : Cylinder) (L : Levels) :=
  ∃ ε > (0 : ℝ), ∃ H : ℕ → ℕ → ℝ, ∀ δ > (0 : ℝ), ∃ j : ℕ, ∀ n m : ℕ,
    j ≤ n+m → (M.toroidal = true ∨ m = 0) →
    let a := Real.sqrt v.a / Real.sqrt ((M.ρ*n)^2+(m : ℝ)^2)
    (∀ s, ∃! h, h ∈ Ioo 0 ε ∧ L h n m s = 0) ∧
    (∀ s, ∀ h ∈ Ioo 0 ε, L h n m s = 0 → |h/a-1| ≤ δ) ∧
    (0 < n → H n m ∈ Ioo 0 ε ∧ |H n m/a-1| ≤ δ ∧
      meanLevel L (H n m) n m = 0 ∧
      ∀ h ∈ Ioo 0 ε, meanLevel L h n m = 0 → h = H n m)
def ShapeCenters (v : Normal) (K : Set ℝ) (L : ℝ → Levels) :=
  ∃ ε > (0 : ℝ), ∃ C > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ j : ℕ, ∀ n m : ℕ, j ≤ n+m →
    let rootAt := fun (F : ℝ → Line) (H : Line) =>
      LocallyLipschitzOn K H ∧
      (∀ ρ ∈ K, H ρ ∈ Ioo 0 ε ∧ F ρ (H ρ) = 0 ∧
        |H ρ * Real.sqrt ((ρ*n)^2+(m : ℝ)^2) / Real.sqrt v.a - 1| ≤ δ ∧
        ∀ h ∈ Ioo 0 ε, F ρ h = 0 → h = H ρ) ∧
      ∀ᵐ ρ ∂volume.restrict K, DifferentiableAt ℝ H ρ ∧
        |logD 1 H ρ / H ρ + (H ρ*ρ*n)^2/v.a| ≤ C*(H ρ)^2
    (∀ s, ∃ H, rootAt (fun ρ h => L ρ h n m s) H) ∧
    (0 < n → ∃ H, rootAt (fun ρ h => meanLevel (L ρ) h n m) H ∧
      ∀ ρ ∈ K, High (H ρ) n →
        ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => meanLevel (L z.1) z.2 n m) (ρ,H ρ))
structure ShapeBlock where
  M : ℝ → Cylinder
  L : ℝ → Levels
  ψ : ℝ → Traveling
  good : Set ℝ
def BlockAnalysis (v : Normal) (f : Revolution) (K : Set ℝ) (A : ShapeBlock) :=
  InnerSum v f K A.M ∧
  (∀ ρ ∈ K, TorusModel v f ρ (A.M ρ) ∧ Waves v (A.M ρ) (A.L ρ) (A.ψ ρ) ∧
    CentersLaw v (A.M ρ) (A.L ρ) ∧ OnePair v (A.M ρ) (A.L ρ) (A.ψ ρ) ∧
    (SeparateDegrees v (A.M ρ) → LowMeridian v (A.M ρ) (A.L ρ))) ∧
  TorusExpansion v K A.M A.L A.ψ ∧ ShapeBounds v K A.M A.L A.ψ ∧ ShapeCenters v K A.L ∧
  Full K A.good ∧ ∀ ρ ∈ A.good, SeparateDegrees v (A.M ρ) ∧
    Interaction v (A.M ρ) (A.L ρ) (A.ψ ρ) ∧ LowMeridian v (A.M ρ) (A.L ρ)
structure ShapeSelection where
  K : ℕ → Set ℝ
  blocks : ℕ → ShapeBlock
  good : Set ℝ
  pick : ℝ → ℕ
def ShapeSelection.atShape (A : ShapeSelection) (ρ : ℝ) := A.blocks (A.pick ρ)
def Exhaustion (v : Normal) (f : Revolution) (A : ShapeSelection) :=
  (∀ i, ShapeInterval f.I (A.K i) ∧ BlockAnalysis v f (A.K i) (A.blocks i)) ∧
  (⋃ i, interior (A.K i)) = f.I ∧
  A.good = f.I \ ⋃ i, (A.K i \ (A.blocks i).good) ∧ Full f.I A.good ∧
  ∀ ρ ∈ A.good, ρ ∈ interior (A.K (A.pick ρ)) ∧ ρ ∈ (A.atShape ρ).good
def TorusAnalysis (v : Normal) (f : Revolution) :=
  (∀ K, ShapeInterval f.I K → ∃ A, BlockAnalysis v f K A) ∧
  ∃ A, Exhaustion v f A
end
section -- Corner.Transfer
local instance ModelCoefficients._proof_1 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1
local instance ModelCoefficients._proof_2 : Nat.AtLeastTwo (2 + 1) := Nat.instAtLeastTwoHAddOfNat 2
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
def ModelCoefficients (v : Normal) (M : Fin r → Cylinder) (h : ℝ)
    (e : Fin k → Packet r) (x : E k) (E₀ : ℕ → ℝ) :=
  let u := packetSum e x
  let f := packetSquare M h u
  E₀ 0 = 0 ∧ E₀ 1 = 0 ∧ E₀ 2 = packetForm v M h u u/2 ∧ E₀ 3 = packetPair f u/3 ∧
    ∃ Y, ModelInverseSquare v M h e x Y ∧ E₀ 4 = -packetPair f Y/2
def physicalCoeff (d : Data N) (U : Family N) (b : Field N) (c : Line) (h : ℝ)
    (C : ClusterChart N k) (x : E k) (j : ℕ) :=
  iteratedDeriv j (fun t : ℝ => graphEnergy d U b c h (C.w 0 (t • x))) 0 / j.factorial
def density (N : ℕ) (h : ℝ) := 1 / (period^(N-1)*h)
abbrev Feet (N r : ℕ) := Fin r → ℝ → ℝ → E N
def Pieces (d : Data N) (D : Set (E N)) (P₀ : Feet N r) :=
  let S := fun i => Set.range (Function.uncurry (P₀ i))
  (∀ i, Label d (S i) ∧ IsConnected (S i)) ∧ Pairwise (fun i j => Disjoint (S i) (S j)) ∧
    D = ⋃ i, S i
def WeightNear (d : Data N) (P₀ : Feet N r) (M : Fin r → Cylinder) (b : Field N) :=
  Smooth d.closed b ∧ (∀ x ∈ d.closed, 0 < b x) ∧
    ∃ ε ∈ Ioo 0 d.r₀, ∀ i x φ t, |t| < ε →
      b (d.atR (P₀ i x φ) t) = (M i).b t x
def CutoffLift (d : Data N) (D : Set (E N)) (P₀ : Feet N r) (M : Fin r → Cylinder)
    (h : ℝ) (u : Packet r) (f : Field N) :=
  Smooth d.closed f ∧ EqOn f 0 (d.closed \ d.tube D (Ioo (-d.r₀) d.r₀)) ∧
  ∀ i x φ t, |t| < d.r₀ →
    let z := t/(h*(M i).a x)
    f (d.atR (P₀ i x φ) t) =
      (M i).cutoff (2*z/Rlog h) * evaluatePacket u i z x φ / (M i).U t x
def IsBand (v : Normal) (M : Fin r → Cylinder) (h a b L : ℝ) (k : ℕ) :=
  a ≤ b ∧ MCount v M h (Icc a b) k ∧
    ∀ l u, MMode v M h l u → h^L ≤ |l-a| ∧ h^L ≤ |l-b|
def Covers (v : Normal) (M : Fin r → Cylinder) (h a b L : ℝ) :=
  ∀ l u, MMode v M h l u → |l| ≤ h^L → l ∈ Icc a b
def TransferAt (v : Normal) (d : Data N) (U : Family N)
    (M : Fin r → Cylinder) (b : Field N)
    (h a t : ℝ) (k : ℕ) (e : Fin k → Packet r) (C : ClusterChart N k) :=
  MFrame v M h (Icc a t) e ∧ WFrame d U b (density N) h (Icc a t) (C.frame 0) ∧
    ∀ i, Smooth d.closed (C.frame 0 i)
def TransferError (v : Normal) (d : Data N) (D : Set (E N)) (U : Family N)
    (P₀ : Feet N r) (M : Fin r → Cylinder) (b : Field N)
    (h : ℝ) (e : Fin k → Packet r) (C : ClusterChart N k) (j : ℕ) (ε : ℝ) :=
  (∀ i, ∃ f, CutoffLift d D P₀ M h (e i) f ∧
    SpatialBound d.closed (f - C.frame 0 i) j ε) ∧
  ∀ i l, |weighted d b (density N) h (C.frame 0 i) (Tphys d U b h (C.frame 0 l)) -
    packetForm v M h (e i) (e l)| ≤ ε
def EnergyError (v : Normal) (d : Data N) (U : Family N)
    (M : Fin r → Cylinder) (b : Field N) (h : ℝ)
    (e : Fin k → Packet r) (C : ClusterChart N k) (ε : ℝ) :=
  ∀ x : E k, ‖x‖ ≤ 1 → ∃ m, ModelCoefficients v M h e x m ∧
    ∀ j ≤ 4, |physicalCoeff d U b (density N) h C x j - m j| ≤ ε
def TaylorMatch (v : Normal) (d : Data N) (U : Family N)
    (M : Fin r → Cylinder) (b : Field N) (h : ℝ)
    (e : Fin k → Packet r) (C : ClusterChart N k) (ε : ℝ) :=
  let energy := fun x => graphEnergy d U b (density N) h (C.w 0 x)
  ContDiffAt ℝ ∞ energy 0 ∧
  ∃ F : (j : ℕ) → (E k [×j]→L[ℝ] ℝ),
    (∀ x : E k, ModelCoefficients v M h e x (fun j => F j (fun _ => x))) ∧
    ∀ j ≤ 4, (∀ z : Fin j → E k, ∀ σ : Equiv.Perm (Fin j), F j (z ∘ σ) = F j z) ∧
      ‖((j.factorial : ℝ)⁻¹) • iteratedFDeriv ℝ j energy 0 - F j‖ ≤ ε
def Transfer (v : Normal) (d : Data N) (D : Set (E N)) (U : Family N)
    (P₀ : Feet N r) (M : Fin r → Cylinder) (b : Field N) :=
  ∃ c > (0 : ℝ), ∀ L > (0 : ℝ), ∀ rank : ℕ,
    let band := fun h a t k => -c < a ∧ t < c ∧ k ≤ rank ∧ IsBand v M h a t L k
    ∃ e : ℝ → ℝ → ℝ → (k : ℕ) → Fin k → Packet r,
    ∃ C : ℝ → ℝ → ℝ → (k : ℕ) → ClusterChart N k,
      (∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ a t k, band h a t k →
        TransferAt v d U M b h a t k (e h a t k) (C h a t k)) ∧
      (∀ j : ℕ, ∀ K > (0 : ℝ), ∃ A₀ > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ a t k, band h a t k →
        TransferError v d D U P₀ M b h (e h a t k) (C h a t k) j (A₀*h^K)) ∧
      ∀ R > (0 : ℝ),
        (∃ T > 0, ∃ C₀ > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ a t k, band h a t k →
          Covers v M h a t R →
          ClusterSlice d U b (density N) h h 0 T C₀ (Icc a t) (C h a t k)) ∧
        ∀ K > (0 : ℝ), ∃ A₀ > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ a t k, band h a t k →
          Covers v M h a t R →
          EnergyError v d U M b h (e h a t k) (C h a t k) (A₀*h^K) ∧
          TaylorMatch v d U M b h (e h a t k) (C h a t k) (A₀*h^K)
def PlaneSystems (v : Normal) (d : Data 2) (D : Set (E 2)) (U : Family 2) :=
  ∀ r (M : Fin r → Cylinder),
    let P₀ : Feet 2 r := fun i x _ => (M i).γ x
    Pieces d D P₀ → (∀ i, PlaneModel v d (Set.range (M i).γ) (M i)) →
      ∀ b, WeightNear d P₀ M b → Transfer v d D U P₀ M b
def TorusSystems (v : Normal) (d : Data 3) (D : Set (E 3)) (U : Family 3) :=
  ∀ r (M : Fin r → Cylinder) (f : Fin r → Revolution) (ρ : Fin r → ℝ) (g : Fin r → Placement),
    let P₀ : Feet 3 r := fun i x φ => g i (rev (M i) x φ)
    Pieces d D P₀ → (∀ i, TorusFamily (f i) ∧ ρ i ∈ (f i).I ∧ TorusModel v (f i) (ρ i) (M i) ∧
      Realizes (f i) (ρ i) (g i) d.q (Lap d.p)) →
      ∀ b, WeightNear d P₀ M b → Transfer v d D U P₀ M b
end
section -- Corner.Endpoint
local instance InteriorBounds._proof_1 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1
variable {k : ℕ}
def InteriorBounds (d : Data N) (A : ℝ) (M : ℕ) (θ h : ℝ) (u : Field N) :=
  (∀ y ∈ d.surface, ∀ r : ℝ, |r| < d.r₀ → ∀ j ≤ M,
    covNorm d (traceError d u r) j y < A * h ^ (1 - θ*j)) ∧
  ∀ x ∈ d.closed \ d.strip, |u x - d.m x| < |d.q x|/2
def phaseDim (i : Fin 3) := if i.val = 2 then 2 else 1
def Active (tor : Bool) (t B C : ℝ) (i : Fin 3) :=
  if tor then (if i.val = 2 then t*(B+C) < 0 else t < 0) else i.val = 0 ∧ t < 0
def correction (tor : Bool) (B C : ℝ) (i : Fin 3) : ℕ :=
  if tor then
    if i.val = 2 then (if B+C < 0 then 1 else 0) + (if B-C < 0 then 1 else 0)
    else if C < B then 2 else 0
  else 0
abbrev Angles := (i : Fin 3) × E (phaseDim i)
abbrev PhaseEnergy := (i : Fin 3) → E (phaseDim i) → ℝ
def OnPhases (f : PhaseEnergy) :=
  ∀ i, ContDiff ℝ ∞ (f i) ∧
    ∀ j, Function.Periodic (f i) (EuclideanSpace.single j period)
def Critical (tor : Bool) (t B C : ℝ) (f : PhaseEnergy) (z : Angles) :=
  Active tor t B C z.1 ∧ (∀ j, z.2 j ∈ Ico 0 period) ∧ gradient (f z.1) z.2 = 0
def rootBall (χ : ClusterChart N k) (t r : ℝ) :=
  {x : E k | ‖x‖ ≤ r ∧ χ.G t x = 0}
abbrev PhaseBox (k : ℕ) :=
  (i : Fin 3) × (E (phaseDim i) × E (k-phaseDim i))
abbrev PhaseCoords (k : ℕ) :=
  (i : Fin 3) → E (phaseDim i) → E (k-phaseDim i) → E k
theorem PhaseReduction._proof_3 {k : ℕ} : type_of% (@Data.κ._proof_1 k) :=
  beta% (fun (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [h : CompleteSpace X] => h) (E k)
def PhaseReduction (energy : E k → ℝ) (G : E k → E k) (tor : Bool)
    (t r B C : ℝ) (centerRoot : E k) (f : PhaseEnergy) (a : Angles → E k) :=
  ∃ δ > (0 : ℝ), ∃ Φ : PhaseCoords k,
    InjOn (fun z : PhaseBox k => Φ z.1 z.2.1 z.2.2)
      {z | Active tor t B C z.1 ∧ (∀ j, z.2.1 j ∈ Ico 0 period) ∧ ‖z.2.2‖ < δ} ∧
    ∀ i, Active tor t B C i →
      (∀ j, Function.Periodic (Φ i) (EuclideanSpace.single j period)) ∧
      ∀ θ : E (phaseDim i),
        let g := fun v => energy (Φ i θ v)
        a ⟨i,θ⟩ = Φ i θ 0 ∧ f i θ = g 0 ∧
        FiniteInertia (fderiv ℝ (gradient g) 0) (correction tor B C i) 0 ∧
        (gradient (f i) θ = 0 ↔ G (Φ i θ 0) = 0) ∧
        ∀ v, ‖v‖ < δ →
          ContDiffAt ℝ ∞ (Function.uncurry (Φ i)) (θ,v) ∧
          Function.Bijective (fderiv ℝ (Function.uncurry (Φ i)) (θ,v)) ∧
          ‖Φ i θ v‖ < r ∧ Φ i θ v ≠ centerRoot ∧
          ContDiffAt ℝ ∞ energy (Φ i θ v) ∧ @gradient ℝ (E k) _ _ _ (@PhaseReduction._proof_3 k) energy (Φ i θ v) = G (Φ i θ v) ∧
          (gradient g v = 0 ↔ v = 0)
def AtEnd (d : Data N) (U : Family N) (b : Field N) (χ : ClusterChart N k) (tor : Bool)
    (off : ℕ) (h t r B C : ℝ) :=
  let u := fun x => lift U h (χ.w t x)
  let energy := fun x => graphEnergy d U b (density N) h (χ.w t x)
  ∃ x ∈ rootBall χ t r,
    Regular d h (u x) ∧ Inertia d h (u x) (off + if t < 0 then k else 0) 0 ∧
    ∃ f : PhaseEnergy, OnPhases f ∧ ∃ a : Angles → E k,
      PhaseReduction energy (χ.G t) tor t r B C x f a ∧
      BijOn a {z | Critical tor t B C f z} (rootBall χ t r \ {x}) ∧
      ∀ z, Critical tor t B C f z → ∃ n l,
        FiniteInertia (fderiv ℝ (gradient (f z.1)) z.2) n l ∧
        FiniteInertia (fderiv ℝ (χ.G t) (a z)) (correction tor B C z.1 + n) l ∧
        Inertia d h (u (a z)) (off + correction tor B C z.1 + n) l
def EndWindow (d : Data N) (U : Family N) (b : Field N) (tor : Bool) (k : ℕ)
    (A : ℝ) (M : ℕ) (θ H p T C₀ B C : ℝ) :=
  ∃ χ : ClusterChart N k, ∃ off : ℕ, ∀ t : ℝ, |t| ≤ H^p →
    let h := timeH H t
    let S := Icc (-(H^9)) (H^9)
    ClusterSlice d U b (density N) H h t T C₀ S χ ∧
    WCount d U b (density N) h (Iio 0 \ S) off ∧
    (∀ u, Layer d d.surface A M θ h u →
      ∃! x, x ∈ rootBall χ t (H^T) ∧ Same d u (lift U h (χ.w t x))) ∧
    (∀ x ∈ rootBall χ t (H^T), ‖x‖ < H^T ∧
      let u := lift U h (χ.w t x)
      Layer d d.surface A M θ h u ∧ InteriorBounds d A M θ h u) ∧
    (H^p/2 ≤ |t| → AtEnd d U b χ tor off h t (H^T) B C)
def EndLaw (v : Normal) (d : Data N) (U : Family N) (b : Field N)
    (Y : Cylinder) (L : Levels) (ψ : Traveling) :=
  ∃ R > 0, ∀ M θ, Orders M θ → R < m₀ M θ →
    ∀ᶠ A in atTop, ∀ᶠ p in atTop, ∃ T > 0, ∃ C₀ > 0, ∀ᶠ H in 𝓝[>] (0 : ℝ),
    ∀ n m : ℕ, 0 < n → High H n → meanLevel L H n m = 0 →
      if Y.toroidal then 0 < m → ∃ B C,
        Coefficients v Y H m (ψ H n m) B C ∧ 0 < B ∧ B+C ≠ 0 ∧ B-C ≠ 0 ∧
          EndWindow d U b true 4 A M θ H p T C₀ B C
      else m = 0 → EndWindow d U b false 2 A M θ H p T C₀ 0 0
def PlaneEnds (v : Normal) (d : Data 2) :=
  ∃ Y L ψ, PlaneModel v d d.surface Y ∧ Waves v Y L ψ ∧ CentersLaw v Y L ∧ OnePair v Y L ψ ∧
    ∃ b, WeightNear d (fun _ : Fin 1 => fun x _ => Y.γ x) (fun _ => Y) b ∧
      ∀ U, Reference v d d.surface U → EndLaw v d U b Y L ψ
def ShapeEnds (v : Normal) (f : Revolution) :=
  ∃ A, Exhaustion v f A ∧ ∀ ρ ∈ A.good,
    let Y := (A.atShape ρ).M ρ
    let L := (A.atShape ρ).L ρ
    let ψ := (A.atShape ρ).ψ ρ
    TorusModel v f ρ Y ∧ Waves v Y L ψ ∧ CentersLaw v Y L ∧
    SeparateDegrees v Y ∧ Interaction v Y L ψ ∧
    ∀ d : Data 3, ∀ g, Geometry d → d.surface = torus f ρ g → Realizes f ρ g d.q (Lap d.p) →
      ∃ b, WeightNear d (fun _ : Fin 1 => fun x φ => g (rev Y x φ)) (fun _ => Y) b ∧
        ∀ U, Reference v d d.surface U → EndLaw v d U b Y L ψ
end

/-- Lemma 10.1 on a single lower plane component, with the averaged centers. -/
theorem curveModes (v : Normal) (hv : Calibrated v) (d : Data 2) (hd : Geometry d)
    (D : Set (E 2)) (hD : Label d D) (hc : IsConnected D) :
    ∃ M L ψ, PlaneModel v d D M ∧ Waves v M L ψ ∧ CentersLaw v M L ∧
      OnePair v M L ψ := by
  sorry

/-- Lemmas 10.1, 11.1, 11.2 and 11.3 for families with the prescribed jets. -/
theorem torusModes (v : Normal) (hv : Calibrated v) (f : Revolution) (hf : TorusFamily f) :
    TorusAnalysis v f := by
  sorry

/-- Lemma 12.1, for each of the two physical direct sums. -/
theorem curveTransfer (v : Normal) (hv : Calibrated v) (d : Data 2) (hd : Geometry d)
    (D : Set (E 2)) (hD : Label d D) (hne : D.Nonempty)
    (U : Family 2) (hU : Reference v d D U) : PlaneSystems v d D U := by
  sorry

theorem torusTransfer (v : Normal) (hv : Calibrated v) (d : Data 3) (hd : Geometry d)
    (D : Set (E 3)) (hD : Label d D) (hne : D.Nonempty)
    (U : Family 3) (hU : Reference v d D U) : TorusSystems v d D U := by
  sorry

/-- Lemma 12.5. All solutions of the lower class enter the same graph. -/
theorem curveEndpoints (v : Normal) (hv : Calibrated v) (d : Data 2) (hd : Geometry d)
    (hc : IsConnected d.surface) : PlaneEnds v d := by
  sorry

/-- The four-dimensional version uses the coefficients at the model center. -/
theorem torusEndpoints (v : Normal) (hv : Calibrated v) (f : Revolution) (hf : TorusFamily f) :
    ShapeEnds v f := by
  sorry

end Corner
