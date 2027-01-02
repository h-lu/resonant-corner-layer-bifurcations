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
def Near (d : Data N) (p : Field N) (U : Set (Field N)) :=
  ∃ l : ℕ, ∃ ε > 0, ∀ q, Smooth d.closed q → Close d l ε q p → q ∈ U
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
def Fold (d : Data N) (h : ℝ) (u : Field N) :=
  Solves d h u ∧ Count d h u {0} 1 ∧
    ∃ ψ, Mode d h u 0 ψ ∧ cube d ψ ≠ 0 ∧ Pairing d ψ (-Lap u) ≠ 0 ∧ FoldArc d h u ψ
end
section -- Corner.Normal
local instance Matched._proof_1 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1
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
section
local instance omega._proof_1 (d : ℕ) : type_of% (@Lap._proof_1 d) :=
  beta% (fun (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [h : FiniteDimensional ℝ X] => h) (E d)
local instance omega._proof_2 (d : ℕ) : type_of% (@Pairing._proof_1 d) :=
  beta% (fun (X : Type) [NormedAddCommGroup X] [MeasurableSpace X]
    [h : BorelSpace X] => h) (E d)
def omega (d : ℕ) := volume.real (Metric.ball (0 : E d) 1)
end
def area (N : ℕ) : Measure (E N) :=
  ENNReal.ofReal (omega (N-1) / 2^(N-1)) • Measure.hausdorffMeasure ((N-1 : ℕ) : ℝ)
end
section -- Corner.Diagrams
local instance IsolatedTrue._proof_1 : Nat.AtLeastTwo (2 + 1) := Nat.instAtLeastTwoHAddOfNat 2
local instance Windows.valid._proof_1 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1
abbrev Datum := Set.Icc (-1 : ℝ) 1
abbrev Code := ℕ → Datum × Datum
def center (z : Code) (i : ℕ) : ℝ := (z i).1.val
def kind (z : Code) (i : ℕ) : ℝ := (z i).2.val
def timeH (H t : ℝ) := H * Real.exp t
def win (H p : ℝ) := {h : ℝ | 0 < h ∧ |Real.log (h/H)| ≤ H^p}
structure Windows where
  H : ℕ → ℝ
  δ : ℕ → ℝ
  power : ℝ
  M : ℕ
  B : ℝ
def Windows.valid (w : Windows) :=
  Down w.H ∧ StrictAnti w.H ∧ 0 < w.power ∧ 2 ≤ w.M ∧ 0 < w.B ∧
  (∀ j, 0 < w.δ j ∧ 2 * w.δ j < (w.H j)^w.power) ∧ SeqFlat w.H w.δ ∧
  Pairwise (fun i j => Disjoint (win (w.H i) w.power) (win (w.H j) w.power))
def Embeds (d : Data N) (S : Set (ℝ × ℝ)) (u : ℝ → ℝ → Field N) :=
  ∃ U : Set (ℝ × ℝ), IsOpen U ∧ S ⊆ U ∧
  ∃ e : Family N, ∃ g : ℝ × ℝ → ℝ, ∀ z ∈ U,
    (∀ x ∈ d.closed,
      ContDiffAt ℝ ∞ (fun a : (ℝ × ℝ) × E N => u a.1.1 a.1.2 a.2) (z,x) ∧
      ContDiffAt ℝ ∞ (fun a : ℝ × E N => e a.1 a.2) (z.1,x)) ∧
    (let b := Pairing d (e z.1) (u z.1 z.2)
     ContDiffAt ℝ ∞ g (z.1,b) ∧ g (z.1,b) = z.2) ∧
    (∀ Y, (z.1,Y) ∈ U → Same d (u z.1 z.2) (u z.1 Y) → Y = z.2)
def ExactSlice (d : Data N) (D : Set (E N)) (B : ℝ) (M : ℕ) (θ h : ℝ)
    (R : ℝ → Prop) (lift : ℝ → Field N) :=
  (∀ X, R X → Layer d D B M θ h (lift X)) ∧
  (∀ u, Layer d D B M θ h u → ∃! X, R X ∧ Same d u (lift X))
def SignedInertia (d : Data N) (h : ℝ) (u : Field N) (n : ℕ) (X : ℝ) :=
  Inertia d h u (n + if X < 0 then 1 else 0) (if X = 0 then 1 else 0)
def shell (N : ℕ) : Data N :=
  ⟨{x | 1/2 < ‖x‖ ∧ ‖x‖ < 3/2}, 0, fun x => ‖x‖-1, 1/5⟩
def sphere (N : ℕ) := {x : E N | ‖x‖ = 1}
def offset (N l : ℕ) :=
  let m := N-1
  Nat.choose (l+m-1) m + Nat.choose (l+m-2) m
def Degrees (H : ℕ → ℝ) (l : ℕ → ℕ) :=
  StrictMono l ∧ (∀ j, 0 < l j ∧ Even (l j)) ∧
  ∃ c > 0, ∃ C > 0, ∀ j, c ≤ H j * l j ∧ H j * l j ≤ C
end
section -- Corner.Reduction
variable {k : ℕ}
def lift (U : Family N) (h : ℝ) (w : Field N) : Field N := U h + h • w
end
section -- Corner.Control
def Isolated (d : Data N) (U : Family N) (H : ℕ → ℝ) (L A₀ factor : ℝ) :=
  Down H ∧ 0 < L ∧ 0 < A₀ ∧
  ∃ b : ℕ → ℝ, SeqFlat H b ∧ ∀ᶠ i in atTop, ∃ ψ : Field N,
    Mode d (H i) (U (H i)) (b i) ψ ∧ Count d (H i) (U (H i)) {b i} 1 ∧
    (∀ c, Level d (H i) (U (H i)) c → c ≠ b i → factor*(H i)^L ≤ |c|) ∧
    factor*(H i)^A₀ ≤ cube d ψ
def AlphaRange (v : Normal) (d : Data N) (D : Set (E N)) (a : ℝ) :=
  (∃ x ∈ D, alpha v d x ≤ a) ∧ (∃ y ∈ D, a ≤ alpha v d y)
def LowClose (d e : Data N) (h : ℝ) (u w : Field N) (c b : ℝ) :=
  ∀ i : ℕ, 0 < i → ∃ l m, Ordered d h u i l ∧ Ordered e h w i m ∧ (min l m ≤ c → |l-m| ≤ b)
def Two (m : Line) (r : ℝ) := ∀ t : ℝ, |t| ≤ r → m t < 0
def GapEnds (m : Line) (r l u : ℝ) :=
  -r < l ∧ l < u ∧ u < r ∧ m l = 0 ∧ m u = 0 ∧
  0 < deriv m l ∧ deriv m u < 0 ∧
  (∀ t ∈ Ioo l u, 0 < m t) ∧ (∀ t : ℝ, |t| ≤ r → t < l ∨ u < t → m t < 0)
def TwoFolds (d : Data N) (H r : ℝ) (m : Line) (u : ℝ → ℝ → Field N) :=
  ∃ l b, GapEnds m r l b ∧ Fold d (timeH H l) (u l 0) ∧ Fold d (timeH H b) (u b 0)
def OneCrossing (d : Data N) (r : ℝ) (m : Line) (u : ℝ → ℝ → Field N) :=
  ∃ b : ℝ, |b| < r ∧ m b = 0 ∧ deriv m b = 0 ∧ iteratedDeriv 2 m b < 0 ∧
    (∀ t : ℝ, |t| ≤ r → t ≠ b → m t < 0) ∧
    ∃ Y Z : Line, (∀ t : ℝ, |t| ≤ r → ContDiffAt ℝ ∞ Y t ∧ ContDiffAt ℝ ∞ Z t ∧
      (∀ X : ℝ, X^2 = -m t ↔ X = Y t ∨ X = Z t)) ∧
      deriv Y b ≠ deriv Z b ∧ ∃ x ∈ d.closed,
        deriv (fun t => u t (Y t) x) b ≠ deriv (fun t => u t (Z t) x) b
def Branches (d : Data N) (D : Set (E N)) (B : ℝ) (M : ℕ) (θ H r : ℝ)
    (n : ℕ) (m : Line) (u : ℝ → ℝ → Field N) :=
  Embeds d {z | |z.1| ≤ r ∧ z.2^2 = -m z.1} u ∧
  (∀ t : ℝ, |t| ≤ r →
    let h := timeH H t
    ContDiffAt ℝ ∞ m t ∧ iteratedDeriv 2 m t < 0 ∧
    ExactSlice d D B M θ h (fun X => X^2 = -m t) (u t) ∧
      ∀ X, X^2 = -m t → SignedInertia d h (u t X) n X) ∧
  m (-r) < 0 ∧ m r < 0 ∧
  ∃ b : ℝ, |b| < r ∧ (∀ t : ℝ, |t| ≤ r → t ≠ b → m t < m b) ∧
    (m b < 0 → Two m r) ∧ (m b = 0 → OneCrossing d r m u) ∧
    (0 < m b → TwoFolds d H r m u)
end
section -- Corner.Scalar
local instance RootEstimates._proof_1 : Nat.AtLeastTwo (2 + 1) := Nat.instAtLeastTwoHAddOfNat 2
local instance RootEstimates._proof_2 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1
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
def ScalarChart.normalized (χ : ScalarChart N) (t : ℝ) := χ.m t / χ.s t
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
end
section -- Corner.Variation
local instance AnalyticBounds._proof_1 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1
local instance SplitScale._proof_1 : Nat.AtLeastTwo (15 + 1) := Nat.instAtLeastTwoHAddOfNat 15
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
local instance RealRectangle._proof_3 : Nat.AtLeastTwo (2 + 1) := Nat.instAtLeastTwoHAddOfNat 2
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
local instance beta._proof_1 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1
def surfacePair (D : Set (E N)) (f g : Field N) := ∫ y in D, f y * g y ∂area N
def jac (d : Data N) (y : E N) (r : ℝ) :=
  LinearMap.det (LinearMap.id + r • (fderiv ℝ d.normal y).toLinearMap)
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
section -- Corner.Sphere
local instance LowestRadial._proof_1 : Nat.AtLeastTwo (2 + 1) := Nat.instAtLeastTwoHAddOfNat 2
local instance Moment._proof_1 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1
local instance SeedOK._proof_1 : Nat.AtLeastTwo (3 + 1) := Nat.instAtLeastTwoHAddOfNat 3
def PolynomialGrowth (u : Line) :=
  ∃ C > 0, ∃ k : ℕ, ∀ s : ℝ, |u s| ≤ C*(1+|s|)^k
def Moment (v : Normal) (k : ℕ) (I : ℝ) :=
  I ≠ 0 ∧ ∃ Y : Line, ContDiff ℝ ∞ Y ∧ PolynomialGrowth Y ∧
    (∀ s, A v.lower Y s = s^k) ∧ Integrable (fun s => (v.φ s)^2 * Y s) ∧
    I = 2 * ∫ s, (v.φ s)^2 * Y s
def pole (N : ℕ) : E N := WithLp.toLp 2 (fun i : Fin N => if i.val = N-1 then 1 else 0)
def quadrupole (x : E N) : ℝ :=
  let ξ := @inner ℝ (E N)
    (@InnerProductSpace.toInner ℝ (E N) _
      (@PiLp.seminormedAddCommGroup 2 (Fin N) (fun _ => ℝ) _ _
        (fun _ => NormedAddCommGroup.toSeminormedAddCommGroup)) _)
    (pole N) x / ‖x‖
  ((N : ℝ)*ξ^2-1)/((N-1 : ℕ) : ℝ)
def seed (N k : ℕ) (I : ℝ) (χ : Line) (x : E N) : ℝ :=
  let r := ‖x‖-1
  (-χ r * r^(k+2) * quadrupole x) / (I * (k+1 : ℕ) * (k+2 : ℕ))
def SeedOK (v : Normal) (N k : ℕ) (I : ℝ) (χ : Line) :=
  6*N+10 ≤ k ∧ Even k ∧ Moment v k I ∧ Cut χ (1/4)
def Zonal (N l : ℕ) (Y : Field N) :=
  ContDiff ℝ ∞ Y ∧ (∀ x, Lap Y x = 0) ∧
  (∀ t : ℝ, ∀ x, Y (t • x) = t^l * Y x) ∧ 0 < Y (pole N) ∧
  (∫ x in sphere N, (Y x)^2 ∂area N) = 1 ∧
  ∀ g : E N ≃ₗᵢ[ℝ] E N, g (pole N) = pole N → ∀ x, Y (g x) = Y x
def angularLift (f : Line) (Y : Field N) (x : E N) :=
  f ‖x‖ * Y (‖x‖⁻¹ • x)
def LowestRadial (U : Family N) (h : ℝ) (Y : Field N) (z : Field N) :=
  (∃ f : Line, (∀ r ∈ Ioo (1/2 : ℝ) (3/2), 0 < f r) ∧ Same (shell N) z (angularLift f Y)) ∧
  ∃ b, Mode (shell N) h (U h) b z ∧
    ∀ c f, Mode (shell N) h (U h) c (angularLift f Y) → b ≤ c
def Gaunt (N : ℕ) :=
  let m := ((N-1 : ℕ) : ℝ)
  ∃ c > 0, ∀ᶠ l : ℕ in atTop, Even l → (∃ Y, Zonal N l Y) ∧
    ∀ Y, Zonal N l Y →
      c*(l : ℝ)^(-m-3*(m-1)/2) ≤ ∫ x in sphere N, (Y x)^3 ∂area N
def AngularEnergy (N l : ℕ) : ℝ := (l : ℝ) * ((l : ℝ) + ((N-1 : ℕ) : ℝ) - 1)
def Splitting (v : Normal) (N k : ℕ) (I : ℝ) (χ : Line) :=
  let d := (shell N).mean (seed N k I χ)
  ∃ U R : Family N, Reference v d d.surface U ∧
    Reference v (shell N) (sphere N) R ∧
    (∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ x ∈ d.closed, ∀ y ∈ d.closed, ‖x‖ = ‖y‖ → R h x = R h y) ∧
    ∃ H : ℕ → ℝ, Down H ∧ StrictAnti H ∧ ∃ c > 0, ∃ C > 0, ∀ᶠ l in atTop,
      let h := H l
      |h - Real.sqrt v.a / Real.sqrt (AngularEnergy N l)| ≤ C/(l : ℝ)^3 ∧
      Inertia d h (U h) (offset N l) 1 ∧
      (∀ b, Level d h (U h) b → b ≠ 0 → c*h^(k+3) ≤ |b|) ∧
      ∃ ψ Y z, Mode d h (U h) 0 ψ ∧ Zonal N l Y ∧ LowestRadial R h Y z ∧
        norm₂ d (ψ-z) ≤ C*h^k ∧ (Even l → 2*h^(3*(N-1)) ≤ cube d ψ)
def SphereJets (v : Normal) (d : Data N) (k : ℕ) (I : ℝ) (χ : Line) :=
  SeedOK v N k I χ ∧ Label d (sphere N) ∧
  JetEq (sphere N) d.q (fun x => ‖x‖ - 1) ∧
  JetEq (sphere N) (Lap d.p) (Lap (seed N k I χ))
end
section -- Corner.Tools
local instance Division._proof_1 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1
def ShiftedSolve (V f u : Line) (b : ℝ) :=
  ContDiff ℝ 2 u ∧ Integrable (fun s => (u s)^2) ∧ ∀ s, A V u s + b*u s = f s
end
section -- Corner.Zonal
local instance ZonalTransfer._proof_1 : Nat.AtLeastTwo (3 + 1) := Nat.instAtLeastTwoHAddOfNat 3
local instance ZonalTransfer._proof_2 : Nat.AtLeastTwo (2 + 1) := Nat.instAtLeastTwoHAddOfNat 2
local instance ZonalWitness._proof_1 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1
def ZonalWitness (v : Normal) (N k : ℕ) (I : ℝ) (χ : Line)
    (U R : Family N) (H : ℕ → ℝ) :=
  let d := (shell N).mean (seed N k I χ)
  Reference v d d.surface U ∧
    Reference v (shell N) (sphere N) R ∧
    (∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ x ∈ d.closed, ∀ y ∈ d.closed, ‖x‖ = ‖y‖ → R h x = R h y) ∧
    Down H ∧ StrictAnti H ∧ ∃ c > 0, ∃ C > 0, ∀ᶠ l in atTop,
      let h := H l
      |h - Real.sqrt v.a / Real.sqrt (AngularEnergy N l)| ≤ C/(l : ℝ)^3 ∧
      Inertia d h (U h) (offset N l) 1 ∧
      (∀ b, Level d h (U h) b → b ≠ 0 → c*h^(k+3) ≤ |b|) ∧
      ∃ ψ Y z, Mode d h (U h) 0 ψ ∧ Zonal N l Y ∧ LowestRadial R h Y z ∧
        norm₂ d (ψ-z) ≤ C*h^k ∧ (Even l → 2*h^(3*(N-1)) ≤ cube d ψ)
def ZonalTransfer (v : Normal) (N k : ℕ) (I : ℝ) (χ : Line) :=
  ∀ U R H, ZonalWitness v N k I χ U R H →
    ∀ d : Data N, Geometry d → SphereJets v d k I χ →
    ∀ V, Reference v d (sphere N) V →
      let L := (k : ℝ)+4
      let base := (shell N).mean (seed N k I χ)
      ∃ l₀ : ℕ, 0 < l₀ ∧ Even l₀ ∧
        let l := fun j : ℕ => l₀+2*j
        let h := H ∘ l
        Degrees h l ∧ Isolated d V h L (3*((N-1 : ℕ) : ℝ)+1) 2 ∧
        (∀ j, Inertia base (h j) (U (h j)) (offset N (l j)) 1 ∧
          Count d (h j) (V (h j)) (Iio (-((h j)^L))) (offset N (l j))) ∧
        (∃ C > 0, ∀ j, |h j - Real.sqrt v.a / Real.sqrt (AngularEnergy N (l j))| ≤
          C/(l j : ℝ)^3) ∧ ∀ y ∈ sphere N, alpha v d y = v.a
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
abbrev Refs (N : ℕ) := Data N → Set (E N) → Family N
abbrev Jets (N : ℕ) := Data N → Set (E N) → Coeff N
abbrev Directions (N : ℕ) := Data N → Set (Field N)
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
end
section -- Corner.Pulses
local instance Annuli._proof_1 : Nat.AtLeastTwo (2 + 1) := Nat.instAtLeastTwoHAddOfNat 2
local instance PulseTests._proof_1 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1
local instance PulseWindows._proof_1 : Nat.AtLeastTwo (3 + 1) := Nat.instAtLeastTwoHAddOfNat 3
local instance Pulses.D₀._proof_1 : Nat.AtLeastTwo (4 + 1) := Nat.instAtLeastTwoHAddOfNat 4
abbrev Controls := ℕ → ℝ × ℝ
def Box (r : Controls) := ∀ i, |(r i).1| ≤ 1 ∧ |(r i).2| ≤ 1
def move (r u : Controls) (t : ℝ) : Controls := r + t • u
def SquareBound (f : Controls → ℝ) (a : ℝ) :=
  ∀ r, Box r → |f r| ≤ a ∧
    ∀ u, Box u → DifferentiableAt ℝ (fun t => f (move r u t)) 0 ∧
      |deriv (fun t => f (move r u t)) 0| ≤ a
def SquareJet (d : Data N) (f : Controls → Field N) (k : ℕ) (a : ℝ) :=
  ∀ r, Box r → Smooth d.closed (f r) ∧
    (∀ x ∈ d.closed, ‖iteratedFDeriv ℝ k (f r) x‖ ≤ a) ∧
    ∀ u, Box u → ∃ v, FieldVariation d d.closed (fun t => f (move r u t)) v ∧
      ∀ x ∈ d.closed, ‖iteratedFDeriv ℝ k v x‖ ≤ a
def PulseTests (v : Normal) (χ₁ χ₂ : Line) (d₀ J₂ : ℝ) :=
  (∀ χ ∈ ({χ₁,χ₂} : Set Line), ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
    tsupport χ ⊆ Ioi 0 ∧ ∀ s, 0 ≤ χ s) ∧
  Disjoint (tsupport χ₁) (tsupport χ₂) ∧
  d₀ = -2 * (∫ s, v.lower s * χ₁ s * (v.φ s)^2) ∧ 0 < d₀ ∧
  J₂ ≠ 0 ∧ ∃ w, ShiftedSolve v.lower (iteratedDeriv 2 χ₂) w 0 ∧
    J₂ = ∫ s, (v.φ s)^2 * w s
structure Pulses (N : ℕ) where
  H : ℕ → ℝ
  J : ℕ
  L : ℝ
  χ₁ : Line
  χ₂ : Line
  Ψ : ℕ → Field N
  e : ℕ → Field N
  f : ℕ → Field N
def Pulses.D₀ (p : Pulses N) := (N : ℝ)+p.L+5
def Pulses.S (p : Pulses N) (i : ℕ) := (p.H i) ^ (((p.J+i+N : ℕ) : ℝ) + p.D₀)
def Pulses.nu (p : Pulses N) (i : ℕ) := p.S i * (p.H i)^(-p.D₀)
def Pulses.term (p : Pulses N) (r : Controls) (i : ℕ) : Field N :=
  fun x => p.H i * (p.S i*(r i).1*p.e i x + p.nu i*(r i).2*p.f i x)
def Pulses.earlier (p : Pulses N) (d : Data N) (r : Controls) (i : ℕ) :=
  d.mean (d.p + ∑ j ∈ Finset.range i, p.term r j)
def Pulses.dataAt (p : Pulses N) (d : Data N) (r : Controls) :=
  d.mean (fun x => d.p x + ∑' i, p.term r i x)
def Annuli (d : Data N) (D : Set (E N)) (r₁ : ℝ) (p : Pulses N) :=
  ∃ a b : ℝ, 0 < a ∧ a < b ∧ ∀ i,
    let H := p.H i
    let ann := d.tube D (Icc (a*H) (b*H))
    p.H (i+1) < H^2 ∧ b*p.H (i+1) < a*H ∧ b*H < r₁ ∧
    Smooth d.closed (p.e i) ∧ Smooth d.closed (p.f i) ∧
    EqOn (p.e i) 0 (d.closed \ ann) ∧ EqOn (p.f i) 0 (d.closed \ ann) ∧
    ∀ y ∈ D, ∀ t ∈ Ioo 0 d.r₀,
      let x := d.atR y t
      let ζ := (d.κ y)^(1/3 : ℝ)*t/H
      p.e i x = (d.κ y)^(-2/3 : ℝ)*p.χ₁ ζ*p.Ψ i x ∧ p.f i x = p.χ₂ ζ
def PulseFamily (d : Data N) (D : Set (E N)) (U : Family N) (γ r₁ : ℝ)
    (V : Set (Field N)) (p : Pulses N) :=
  Annuli d D r₁ p ∧
  (∃ b : ℕ → ℝ, SeqFlat p.H b ∧ ∀ i,
    Mode d (p.H i) (U (p.H i)) (b i) (p.Ψ i) ∧
    Count d (p.H i) (U (p.H i)) {b i} 1 ∧
    (∀ l, Level d (p.H i) (U (p.H i)) l → l ≠ b i → 2*(p.H i)^p.L ≤ |l|) ∧
    2*(p.H i)^γ ≤ cube d (p.Ψ i)) ∧
  (∀ r, Box r → let a := p.dataAt d r
    Smooth d.closed a.p ∧ a.p ∈ V ∧ JetEq d.surface a.p d.p ∧
      EqOn a.p d.p (d.closed \ d.tube D (Ioo 0 r₁))) ∧
  (∀ k : ℕ, ∀ ε > 0, ∀ᶠ i in atTop, ∀ r, Box r →
    Close d k ε (p.earlier d r i).p (p.dataAt d r).p) ∧
  ∀ r, Box r → ∀ k : ℕ, ∀ ε > 0, ∀ᶠ s in 𝓝 r, Box s →
    Close d k ε (p.dataAt d s).p (p.dataAt d r).p
abbrev Past (N : ℕ) := ℕ → Controls → Family N
def adjusted (p : Pulses N) (d : Data N) (A₀ : Past N) (i : ℕ) (r : Controls) : Family N :=
  fun h => (p.dataAt d r).p + (A₀ i r h - (p.earlier d r i).p)
def deltaTail (p : Pulses N) (d : Data N) (i : ℕ) (r : Controls) (h : ℝ) :=
  h • Lap ((p.dataAt d r).p - (p.earlier d r i).p)
def FrozenError (p : Pulses N) (d : Data N) (A₀ : Past N) :=
  (∀ i r, Box r → ∀ h ∈ Icc (p.H i/2) (2*p.H i),
    EqOn (residual (p.dataAt d r) (adjusted p d A₀ i r) h)
      (residual (p.earlier d r i) (A₀ i r) h - deltaTail p d i r h) d.Ω) ∧
  ∀ k l : ℕ, ∃ C > 0, ∀ᶠ i in atTop, ∀ h ∈ Icc (p.H i/2) (2*p.H i),
    let b := C * (p.H i)^(3*(p.J+i))
    SquareJet d (fun r x => logD l (fun t =>
      residual (p.earlier d r i) (A₀ i r) t x) h) k b ∧
    SquareJet d (fun r x => logD l (fun t => deltaTail p d (i+1) r t x) h) k b
def Freeze (v : Normal) (p : Pulses N) (d : Data N) (D : Set (E N)) (U : Family N)
    (A₀ : Past N) (γ p₀ : ℝ) (χ : ℕ → Controls → ScalarChart N) :=
  FrozenError p d A₀ ∧
  (∀ i r, Box r → Reference v (p.earlier d r i) D (A₀ i r) ∧
    (∀ s, Box s → (∀ j < i, r j = s j) → A₀ i r = A₀ i s)) ∧
  (∃ C > 0, ∀ᶠ i in atTop,
    let H := p.H i
    let b := H^(3*(p.J+i))
    SquareBound (fun r => (χ i r).b 0) (C*b) ∧
    ∀ r, Box r →
      let e := p.dataAt d r
      let R := adjusted p d A₀ i r
      norm₂ d ((χ i r).ψ 0 - p.Ψ i) ≤ b ∧ H^γ ≤ (χ i r).M₃ d 0 ∧
      (∃ n, Count d H (U H) (Iio (-(H^p.L))) n ∧ Count e H (R H) (Iio (-(H^p.L))) n) ∧
      (∀ l, Level e H (R H) l → l ≠ (χ i r).b 0 → H^p.L ≤ |l|) ∧
      ∀ t : ℝ, |t| ≤ H^p₀ →
        ContinueMode e R H t (χ i r).toRealChart ∧
        ∀ l, Level e (timeH H t) (R (timeH H t)) l →
          l ≠ (χ i r).b t → H^p.L/2 ≤ |l-(χ i r).b t|) ∧
  ∀ k l : ℕ, ∀ K > (0 : ℝ), ∃ C > 0, ∀ᶠ i in atTop,
    ∀ t : ℝ, |t| ≤ (p.H i)^p₀ / (if l = 0 then 1 else 2) →
    ∀ r u, Box r → Box u →
      DifferentiableAt ℝ (fun a => iteratedDeriv l (χ i (move r u a)).b t) 0 ∧
      |deriv (fun a => iteratedDeriv l (χ i (move r u a)).b t) 0| ≤ C*(p.H i)^K ∧
      ∃ w, FieldVariation d d.closed
          (fun a y => iteratedDeriv l (fun s => (χ i (move r u a)).ψ s y) t) w ∧
        ∀ x ∈ d.closed, ‖iteratedFDeriv ℝ k w x‖ ≤ C*(p.H i)^K
def Responses (p : Pulses N) (d : Data N) (a d₀ J₂ pwr : ℝ)
    (χ : ℕ → Controls → ScalarChart N) :=
  ∀ ε > 0, ∀ᶠ i in atTop,
    SquareBound (fun r => (χ i r).m 0 / (p.S i * (χ i r).M₃ d 0) - d₀*(r i).1) ε ∧
    SquareBound (fun r => deriv (χ i r).m 0 / p.nu i + 2*a*J₂*(r i).2) ε ∧
    ∀ t : ℝ, |t| ≤ (p.H i)^pwr →
      SquareBound (fun r => iteratedDeriv 2 (χ i r).m t + 2*a^2) ε
def Targets (p : Pulses N) (χ : ℕ → Controls → ScalarChart N)
    (a ε : ℝ) (z : Code) (r : Controls) (i : ℕ) :=
  let δ := ε*p.nu i
  let t₀ := center z i * δ
  let half := δ * Real.sqrt (max (kind z i) 0)
  let target := a^2*δ^2*min (kind z i) 0
  let m := (χ i r).m
  let s := (χ i r).s
  (m (t₀+half) + m (t₀-half))/2 = target*s t₀ ∧
    (∫ y in (-1 : ℝ)..1, deriv m (t₀+y*half))/2 = target*deriv s t₀
def targetMap (p : Pulses N) (d : Data N) (χ : ℕ → Controls → ScalarChart N)
    (a ε : ℝ) (i : ℕ) (z : Code) (r : Controls) :=
  let δ := ε*p.nu i
  let t₀ := center z i * δ
  let half := δ * Real.sqrt (max (kind z i) 0)
  let target := a^2*δ^2*min (kind z i) 0
  let m := (χ i r).m
  let s := (χ i r).s
  (((m (t₀+half) + m (t₀-half))/2 - target*s t₀) / (p.S i * (χ i r).M₃ d 0),
    ((∫ y in (-1 : ℝ)..1, deriv m (t₀+y*half))/2 - target*deriv s t₀) / p.nu i)
def TargetBounds (p : Pulses N) (d : Data N) (χ : ℕ → Controls → ScalarChart N)
    (a d₀ J₂ ε : ℝ) :=
  (∀ i, ContinuousOn (Function.uncurry (targetMap p d χ a ε i))
    (univ ×ˢ {r | Box r})) ∧
  ∀ η > 0, ∀ᶠ i in atTop, ∀ z,
    let f := targetMap p d χ a ε i z
    SquareBound (fun r => (f r).1 - d₀*(r i).1) η ∧
    SquareBound (fun r => (f r).2 + 2*a*J₂*(r i).2 + 2*a^2*ε*center z i) η
def Interpolate (p : Pulses N) (χ : ℕ → Controls → ScalarChart N) (a ε : ℝ) :=
  ∃ R : Code → Controls, Continuous R ∧
    ∀ z, Box (R z) ∧ (∀ i, Targets p χ a ε z (R z) i) ∧
      (∀ r, Box r → (∀ i, Targets p χ a ε z r i) → r = R z)
def FrozenMatch (v : Normal) (p : Pulses N) (d : Data N) (D : Set (E N)) (A₀ : Past N) :=
  let S := (p.dataAt d) '' {r | Box r}
  let Y := (fun r => (p.dataAt d r).p - d.p) '' {r | Box r}
  CompactData d S ∧ BoundedDirections d Y ∧
  (∀ r u, Box r → Box u → ∀ t ∈ Ioo (-1 : ℝ) 1,
    p.dataAt d (move r u t) = vary (p.dataAt d r) ((p.dataAt d u).p - d.p) t) ∧
  (∀ᶠ i in atTop, ∀ h ∈ Icc (p.H i/2) (2*p.H i), ∀ r, Box r →
    RegularReferenceAt (p.earlier d r i) (A₀ i r) h ∧
    RegularReferenceAt (p.dataAt d r) (adjusted p d A₀ i r) h) ∧
  ∃ U W χ χb b, ReferenceBounds v S (fun _ => Y) U W χ χb b ∧
    UniformRecovery S U ∧ UniformLocalSpectrum S U U ∧
    ∀ k l : ℕ, ∀ K > (0 : ℝ), ∃ C > 0, ∀ᶠ i in atTop, ∀ h ∈ Icc (p.H i/2) (2*p.H i),
      SquareJet d (fun r x => logD l
        (fun t => adjusted p d A₀ i r t x - U (p.dataAt d r) D t x) h) k (C*(p.H i)^K)
abbrev ControlLine := {r : Controls // Box r} × {u : Controls // Box u}
def alongControl (j : ControlLine) (a : ℝ) := move j.1.val j.2.val a
def pulsePath (p : Pulses N) (d : Data N) (A₀ : Past N)
    (χ : ℕ → Controls → ScalarChart N) (i : ℕ) (j : ControlLine) : RealPath N :=
  ⟨fun a => p.dataAt d (alongControl j a), fun a => adjusted p d A₀ i (alongControl j a),
    fun a => (χ i (alongControl j a)).toRealChart⟩
def PulseWindows (p : Pulses N) (d : Data N) (D : Set (E N)) (A₀ : Past N)
    (χ : ℕ → Controls → ScalarChart N) (a d₀ J₂ γ p₀ B T : ℝ) (M : ℕ) :=
  ∃ pwr > p₀, ∃ ε ∈ Ioo 0 (|J₂|/(4*a)),
    Windows.valid ⟨p.H, fun i => ε*p.nu i, pwr, M, B⟩ ∧
    (∀ i, (p.H i)^pwr ≤ (p.H i)^p₀/2) ∧
    Responses p d a d₀ J₂ pwr χ ∧ TargetBounds p d χ a d₀ J₂ ε ∧
    Interpolate p χ a ε ∧ RealPaths d.Ω p.H p.L γ T pwr (pulsePath p d A₀ χ) ∧
    ∃ b > (0 : ℝ), ∃ F : ℕ → Controls → ℝ → ℂ → ℂ,
      SpectralPaths p.H p.L T pwr b (pulsePath p d A₀ χ)
        (fun i j t => χ i (alongControl j t)) (fun i j t => F i (alongControl j t)) ∧
      ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ i, 0 ≤ e i ∧ ∀ r, Box r →
        let R := adjusted p d A₀ i r
        ScalarWindow (p.dataAt d r) D R B M 0 (p.H i) p.L γ T pwr (e i) (χ i r) ∧
        GraphSpectrum (p.dataAt d r) R (p.H i) p.L T pwr b (χ i r) (F i r)
def PulseReduction (v : Normal) (d : Data N) (D : Set (E N)) (U : Family N)
    (H : ℕ → ℝ) (L γ r₁ : ℝ) (V : Set (Field N)) :=
  ∃ p : Pulses N, ∃ s : ℕ → ℕ, StrictMono s ∧ p.H = H ∘ s ∧ p.L = L ∧
    PulseFamily d D U γ r₁ V p ∧
    ∃ a d₀ J₂ p₀ : ℝ, AlphaRange v d D a ∧ PulseTests v p.χ₁ p.χ₂ d₀ J₂ ∧ 0 < p₀ ∧
    Tendsto (fun i => speedForm d U (p.H i) (p.Ψ i)/2) atTop (𝓝 a) ∧
    ∃ A₀ : Past N, ∃ χ : ℕ → Controls → ScalarChart N,
      Freeze v p d D U A₀ γ p₀ χ ∧ FrozenMatch v p d D A₀ ∧
      (∀ l : ℕ, ∃ C > (0 : ℝ), ∀ᶠ i in atTop, ∀ t : ℝ, |t| ≤ (p.H i)^p₀/2 →
        SquareBound (fun r => iteratedDeriv l (χ i r).s t) (C*(p.H i)^(-C))) ∧
      ∃ M : ℕ, 2 ≤ M ∧ ∃ B T : ℝ, 0 < B ∧ 0 < T ∧ T < M ∧
      PulseWindows p d D A₀ χ a d₀ J₂ γ p₀ B T M ∧
      ∀ᶠ pwr in atTop, p₀ < pwr ∧ Responses p d a d₀ J₂ pwr χ ∧
        ∀ ε > 0, ∀ᶠ i in atTop, ∀ r, Box r →
          ScalarWindow (p.dataAt d r) D (adjusted p d A₀ i r) B M 0 (p.H i)
            p.L γ T pwr ε (χ i r)
end

/-- Lemmas 8.1 and 8.2, with the oriented cubic moment and exact negative count. -/
theorem isolateZonal (v : Normal) (hv : Calibrated v) (hN : 3 ≤ N)
    (k : ℕ) (I : ℝ) (χ : Line) (hs : SeedOK v N k I χ) :
    Splitting v N k I χ ∧ Gaunt N ∧ ZonalTransfer v N k I χ := by
  sorry

/-- Lemma 4.2. Positive speeds and dyadic measure of loss. -/
theorem referenceSpeed (v : Normal) (hv : Calibrated v) (d : Data N) (hd : Geometry d)
    (D : Set (E N)) (hD : Label d D) (hne : D.Nonempty) (U : Family N)
    (hU : Reference v d D U) : Speed v d D U := by
  sorry

/-- Construction 7.2, Lemma 7.3, Proposition 7.4 and the two-point equations
for the simultaneous continuous choice of controls. -/
theorem annularResponses (v : Normal) (hv : Calibrated v) (d : Data N) (hd : Geometry d)
    (D : Set (E N)) (hD : Label d D) (hne : D.Nonempty) (U : Family N)
    (hU : Reference v d D U) (H : ℕ → ℝ) (L γ : ℝ) (hmode : Isolated d U H L γ 2)
    (V : Set (Field N)) (hV : Near d d.p V) (r : ℝ) (hr : r ∈ Ioo 0 d.r₀) :
    PulseReduction v d D U H L γ r V := by
  sorry

end Corner
