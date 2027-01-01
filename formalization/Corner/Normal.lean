module
public import Corner.Basic

/-! Normal operator, calibration of a*, and physical reference families. -/
@[expose] public noncomputable section
namespace Corner
open Set Filter MeasureTheory Topology
open scoped ContDiff Classical
set_option autoImplicit false

abbrev Line := ℝ → ℝ
variable {N : ℕ}

/-- The class of entire classical profiles in (2.2), before selecting either sign. -/
def Matched (V : Line) :=
  ContDiff ℝ 2 V ∧ (∀ s, -iteratedDeriv 2 V s + (V s)^2 = s^2) ∧
    ∃ C > 0, ∀ s, |V s - abs s| ≤ C

def A (V w : Line) (s : ℝ) := -iteratedDeriv 2 w s + 2 * V s * w s

def LineMode (V : Line) (b : ℝ) (w : Line) :=
  ContDiff ℝ 2 w ∧ Integrable (fun s => (w s)^2) ∧ (∫ s, (w s)^2) = 1 ∧
    ∀ s, A V w s = b * w s

def First (V : Line) (b : ℝ) :=
  (∃ w, LineMode V b w) ∧ ∀ c w, LineMode V c w → b ≤ c

/-- The symbols in the paper, with no properties built into the data type. -/
structure Normal where
  lower : Line
  upper : Line
  φ : Line
  a : ℝ

def Calibrated (v : Normal) :=
  Matched v.lower ∧ Matched v.upper ∧ v.lower 0 < 0 ∧ 0 < v.upper 0 ∧ 0 < v.a ∧
  First v.lower (-v.a) ∧ LineMode v.lower (-v.a) v.φ ∧ ∀ s, 0 < v.φ s

def Tail (f : Line) :=
  ∀ j : ℕ, ∀ b > (0 : ℝ), ∃ C > 0, ∃ R > 0, ∀ s : ℝ, R < |s| →
    |iteratedDeriv j f s| ≤ C * Real.exp (-b * |s|)

def ProfileLaws (v : Normal) :=
  Calibrated v ∧ (∀ V, Matched V ↔ V = v.lower ∨ V = v.upper) ∧
  (∀ s, v.lower s < v.upper s) ∧
  (∀ V, Matched V → ContDiff ℝ ∞ V ∧ Function.Even V ∧ StrictMonoOn V (Ioi 0) ∧
    Tail (fun s => V s - |s|)) ∧ Tail v.φ ∧ (∃ b > 0, First v.upper b) ∧
  (∀ w, LineMode v.lower (-v.a) w → w = v.φ ∨ w = -v.φ) ∧
  ∃ b > 0, (∃ w, LineMode v.lower b w) ∧
    ∀ c w, LineMode v.lower c w → c ≠ -v.a → b ≤ c

def alpha (v : Normal) (d : Data N) (y : E N) := v.a * (d.κ y) ^ (2 / 3 : ℝ)

def W₀ (v : Normal) (d : Data N) (D : Set (E N)) (y : E N) (s : ℝ) :=
  (d.κ y) ^ (2 / 3 : ℝ) *
    (if D.Nonempty ∧ (D = d.surface ∨ Metric.infDist y D < Metric.infDist y (d.surface \ D))
      then v.lower else v.upper) ((d.κ y) ^ (1 / 3 : ℝ) * s)

def fiber (v : Normal) (d : Data N) (y : E N) (s : ℝ) :=
  (d.κ y) ^ (1 / 6 : ℝ) * v.φ ((d.κ y) ^ (1 / 3 : ℝ) * s)

/-- (3.11) is in w=(u-uᵃ)/h. -/
def residual (d : Data N) (U : Family N) (h : ℝ) (x : E N) :=
  F d h (U h) x / h^2
def Z (d : Data N) (U : Family N) (h : ℝ) (x : E N) := 2 * (U h x - d.p x) / h
def weight (d : Data N) (h : ℝ) (x : E N) := 1 + |d.q x|/h

/-- Iterates of h∂ₕ, keeping the other independent variables fixed. -/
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

/-- Inner expansion (3.3). All h derivatives here keep s fixed. -/
def Expansion (v : Normal) (d : Data N) (D : Set (E N)) (U : Family N) (W : Coeff N) :=
  (∀ y ∈ d.surface, ∀ s, W 0 y s = W₀ v d D y s) ∧
  (∀ i, ∀ y ∈ d.surface, ∀ s, ContDiffAt ℝ ∞ (Function.uncurry (W i)) (y,s)) ∧
  (∀ i, ∃ C > 0, ∀ y ∈ d.surface, ∀ s : ℝ, |W i y s| ≤ C * (Real.sqrt (1+s^2))^(i+1)) ∧
  ∀ l i j k : ℕ, ∃ C > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ),
    ∀ y ∈ d.surface, ∀ s : ℝ, |h*s| ≤ Real.sqrt h →
      covNorm d (fun z => iteratedDeriv k
        (fun u => logD i (fun a => jetError d U W l a z u) h) s) j y ≤
        C * h^(l+1) * (Real.sqrt (1+s^2))^(l+2)

/-- Cutoff supported in a sufficiently short normal collar. -/
def Cut (χ : Line) (r : ℝ) :=
  0 < r ∧ ContDiff ℝ ∞ χ ∧ (∀ᶠ t in 𝓝 (0 : ℝ), χ t = 1) ∧ tsupport χ ⊆ Ioo (-r) r

/-- Coordinates on the boundary collar. The radius is chosen independently of h. -/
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

/-- The three regions of (3.1), with the sign of the outward boundary correction.
The first remainder is differentiated tangentially at fixed physical r. -/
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

/-- Intrinsic reference requirements. No exact solution or true spectral conclusion
enters this predicate. Existence for each label is a separate obligation. -/
def Reference (v : Normal) (d : Data N) (D : Set (E N)) (U : Family N) :=
  SmoothN d U ∧ ResidualFlat d U ∧ Weights d U ∧
  (∃ W, Expansion v d D U W) ∧ ∃ χ χb b, Composite v d D U χ χb b

def References (v : Normal) (d : Data N) (R : Set (E N) → Family N) :=
  ∀ D, Label d D → Reference v d D (R D)

/-- The Euclidean volume of the unit d-ball. -/
def omega (d : ℕ) := volume.real (Metric.ball (0 : E d) 1)

/-- Mathlib uses diameter^d in the coverings. Restore the normalization ω_d/2^d. -/
def area (N : ℕ) : Measure (E N) :=
  ENNReal.ofReal (omega (N-1) / 2^(N-1)) • Measure.hausdorffMeasure ((N-1 : ℕ) : ℝ)

def leading (v : Normal) (d : Data N) (D : Set (E N)) (h : ℝ) :=
  let m := N-1
  omega m * v.a ^ ((m : ℝ)/2) / (2*Real.pi*h)^m *
    ∫ y in D, (d.κ y) ^ ((m : ℝ)/3) ∂area N

def Weyl (v : Normal) (d : Data N) (D : Set (E N)) (u : Family N) :=
  ∃ C > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ), ∃ n : ℕ, Count d h (u h) (Iio 0) n ∧
    |(n : ℝ) - leading v d D h| ≤ C * h ^ (1 - ((N-1 : ℕ) : ℝ))

end Corner
