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

def Inertia (d : Data N) (h : ℝ) (u : Field N) (n z : ℕ) :=
  Count d h u (Iio 0) n ∧ Count d h u {0} z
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

def leading (v : Normal) (d : Data N) (D : Set (E N)) (h : ℝ) :=
  let m := N-1
  omega m * v.a ^ ((m : ℝ)/2) / (2*Real.pi*h)^m *
    ∫ y in D, (d.κ y) ^ ((m : ℝ)/3) ∂area N
end

section -- Corner.Comparison
local instance beta._proof_1 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1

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
end

/-- Proposition 4.1, including counts with and without null modes. -/
theorem lowComparison (v : Normal) (hv : Calibrated v) (d : Data N) (hd : Geometry d)
    (D : Set (E N)) (hD : Label d D) (U : Family N) (hU : Reference v d D U)
    (W : Coeff N) (hW : Expansion v d D U W) : Comparison v d D U W := by
  sorry

end Corner
