module
public import Corner.Actual

@[expose] public noncomputable section
namespace Corner
open Set Filter MeasureTheory Topology
open scoped ContDiff Classical InnerProductSpace
set_option autoImplicit false
variable {N : ℕ}

/-! General prescription with fixed jets, the enlarged classes, and Baire genericity. -/

/-- The hypotheses in (6.1) and (7.1). A reference is fixed in advance, with
a genuine real L²-normalized mode. Flip its sign for a positive third moment. -/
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

/-- All fixed derivative orders, including through the boundary by continuity
from Ω. The extension of a classical solution off the closure is immaterial. -/
def JetBound (d : Data N) (u w : Field N) (l : ℕ) (b : ℝ) :=
  ∀ x ∈ d.Ω, ‖iteratedFDeriv ℝ l (u-w) x‖ ≤ b

def ExcludesGaps (d : Data N) (D : Set (E N)) (w : Windows)
    (p : Code → Field N) (B : ℝ) (M : ℕ) (θ : ℝ) :=
  ∀ᶠ j in atTop, ∀ z t, |t| ≤ (w.H j)^w.power →
    rad (center z j) (kind z j) (w.δ j) t < 0 →
    ¬ ∃ u, Layer (d.mean (p z)) D B M θ (timeH (w.H j) t) u

def InnerCounts (d : Data N) (D : Set (E N)) (w : Windows) (p : Code → Field N)
    (charts : Code → ℕ → Chart N) (n : ℕ → ℕ) (B : ℝ) (M : ℕ) (θ C : ℝ) :=
  ∀ᶠ j in atTop, ∀ z t, |t| ≤ C * w.δ j →
    let h := timeH (w.H j) t
    let R := root (center z j) (kind z j) (w.δ j) t
    let e := d.mean (p z)
    ExactSlice e D B M θ h R ((charts z j).lift t) ∧
      ∀ X, R X → SignedInertia e h ((charts z j).lift t X) (n j) X

def InnerFlat (v : Normal) (d : Data N) (D : Set (E N)) (w : Windows)
    (p : Code → Field N) (B : ℝ) (M : ℕ) (θ C : ℝ) :=
  ∀ z U, Reference v (d.mean (p z)) D U →
    ∀ l : ℕ, ∀ K : ℝ, 0 < K → ∃ b > 0, ∀ᶠ j in atTop, ∀ t : ℝ, |t| ≤ C*w.δ j →
      let h := timeH (w.H j) t
      ∀ u, Layer (d.mean (p z)) D B M θ h u → JetBound d u (U h) l (b*h^K)

def InnerSpectra (d : Data N) (D : Set (E N)) (w : Windows)
    (p : Code → Field N) (B : ℝ) (M : ℕ) (θ C : ℝ) :=
  ∃ c > 0, ∀ K : ℝ, 0 < K → ∃ b > 0, ∀ᶠ j in atTop, ∀ t : ℝ, |t| ≤ C*w.δ j →
    let h := timeH (w.H j) t
    ∀ z z' u u', Layer (d.mean (p z)) D B M θ h u →
      Layer (d.mean (p z')) D B M θ h u' →
        LowClose (d.mean (p z)) (d.mean (p z')) h u u' c (b*h^K)

/-- Corollary 7.5. Exclusion for every B over gaps. Exact counts only at
sufficiently large B on the smaller O(δ) interval when the orders change. -/
def WiderClasses (v : Normal) (d : Data N) (D : Set (E N)) (w : Windows)
    (p : Code → Field N) (charts : Code → ℕ → Chart N) (n : ℕ → ℕ) :=
  ∃ T > 0, ∀ M θ, Orders M θ → T < m₀ M θ →
    (∀ B > 0, ExcludesGaps d D w p B M θ) ∧
    ∀ C > 0, ∀ᶠ B in atTop, InnerCounts d D w p charts n B M θ C ∧
      InnerFlat v d D w p B M θ C ∧ InnerSpectra d D w p B M θ C

/-- A prescription attached to the original sequence. The subsequence,
perturbation collar, index offsets and spectral coefficient are common. -/
def ControlData (v : Normal) (d : Data N) (D : Set (E N)) (U : Family N)
    (H : ℕ → ℝ) (L r₁ : ℝ) (V : Set (Field N)) (a : ℝ) (s n : ℕ → ℕ) :=
  StrictMono s ∧ AlphaRange v d D a ∧
  ∃ w : Windows, ∃ p : Code → Field N, ∃ charts : Code → ℕ → Chart N,
    w.H = H ∘ s ∧ Injection d V p ∧
    (∀ z, EqOn (p z) d.p (d.closed \ d.tube D (Ioo 0 r₁)) ∧ JetEq d.surface (p z) d.p) ∧
    (∀ j, Count d (w.H j) (U (w.H j)) (Iio (-((w.H j)^L))) (n j)) ∧
    Prescribed d D w p n a charts ∧ IsolatedTrue d w p charts L ∧
    WiderClasses v d D w p charts n

def Control (v : Normal) (d : Data N) (D : Set (E N)) (U : Family N) (H : ℕ → ℝ) (L : ℝ) :=
  ∀ V, Near d d.p V → ∀ r₁ ∈ Ioo 0 d.r₀, ∃ a s n, ControlData v d D U H L r₁ V a s n

/-- One-sided affine space (9.1), including the closed r₁ edge. -/
def CollarMeans (d : Data N) (D : Set (E N)) (r₁ : ℝ) :=
  {p : Field N | Smooth d.closed p ∧ EqOn p d.p (d.closed \ d.tube D (Icc 0 r₁))}

def Two (m : Line) (r : ℝ) := ∀ t : ℝ, |t| ≤ r → m t < 0

/-- Positive maximum yields precisely two simple zeros with the indicated signs. -/
def GapEnds (m : Line) (r l u : ℝ) :=
  -r < l ∧ l < u ∧ u < r ∧ m l = 0 ∧ m u = 0 ∧
  0 < deriv m l ∧ deriv m u < 0 ∧
  (∀ t ∈ Ioo l u, 0 < m t) ∧ (∀ t : ℝ, |t| ≤ r → t < l ∨ u < t → m t < 0)

def TwoFolds (d : Data N) (H r : ℝ) (m : Line) (u : ℝ → ℝ → Field N) :=
  ∃ l b, GapEnds m r l b ∧ Fold d (timeH H l) (u l 0) ∧ Fold d (timeH H b) (u b 0)

/-- One and only one transverse crossing in a window. -/
def OneCrossing (d : Data N) (r : ℝ) (m : Line) (u : ℝ → ℝ → Field N) :=
  ∃ b : ℝ, |b| < r ∧ m b = 0 ∧ deriv m b = 0 ∧ iteratedDeriv 2 m b < 0 ∧
    (∀ t : ℝ, |t| ≤ r → t ≠ b → m t < 0) ∧
    ∃ Y Z : Line, (∀ t : ℝ, |t| ≤ r → ContDiffAt ℝ ∞ Y t ∧ ContDiffAt ℝ ∞ Z t ∧
      (∀ X : ℝ, X^2 = -m t ↔ X = Y t ∨ X = Z t)) ∧
      deriv Y b ≠ deriv Z b ∧ ∃ x ∈ d.closed,
        deriv (fun t => u t (Y t) x) b ≠ deriv (fun t => u t (Z t) x) b

/-- Geometric part of Theorem 6.1, also used to specify Theorem 9.1. -/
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

/-- Fixed B,M and power for the original sequence. Eventual and frequent
quantifiers are inside the residual property, so the initial omission may vary. -/
def Typical (d : Data N) (D : Set (E N)) (U : Family N) (H : ℕ → ℝ) (L r₁ : ℝ) :=
  ∃ M : ℕ, 2 ≤ M ∧ ∃ B > 0, ∃ pwr > 0,
    Generic d (CollarMeans d D r₁) fun p =>
      let e := d.mean p
      JetEq d.surface p d.p ∧
      ∃ m : ℕ → Line, ∃ u : ℕ → ℝ → ℝ → Field N, ∃ n : ℕ → ℕ,
        (∀ᶠ i in atTop,
          let r := (H i) ^ pwr
          Count d (H i) (U (H i)) (Iio (-((H i)^L))) (n i) ∧
          Branches e D B M 0 (H i) r (n i) (m i) (u i) ∧
          (Two (m i) r ∨ TwoFolds e (H i) r (m i) (u i)) ∧
          (∀ w, Layer e D B M 0 (H i) w → Regular e (H i) w)) ∧
        (∃ᶠ i in atTop, Two (m i) ((H i)^pwr)) ∧
        (∃ᶠ i in atTop, 0 < m i 0)

end Corner
