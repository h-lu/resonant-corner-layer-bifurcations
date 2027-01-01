module
public import Corner.Diagrams

@[expose] public noncomputable section
namespace Corner
open Set Filter MeasureTheory Topology
open scoped ContDiff Classical InnerProductSpace
set_option autoImplicit false
variable {N : ℕ}

/-! Singular parameter counts, perturbations and persistence in the physical domain. -/

/-- Positive-radius closed test ball compactly inside Ω off the whole interface. -/
def TestBall (d : Data N) (K : Set (E N)) :=
  (∃ x, ∃ r > (0 : ℝ), K = Metric.closedBall x r) ∧ K ⊆ d.Ω \ d.surface

/-- (12.2) in the relative space of smooth functions on the closure. -/
def Changes (d : Data N) (K : Set (E N)) : Set (Field N) :=
  {g | Smooth d.closed g ∧ EqOn g 0 (d.closed \ K) ∧
    ∀ x ∈ d.closed, ∀ y ∈ K, |g x| < |d.q y|/2}

def Singular (d : Data N) (h : ℝ) (u : Field N) :=
  Solves d h u ∧ Level d h u 0

/-- All h>0 without class or sign restrictions. The finite set counts physical
parameters. Uniqueness on the closure makes this also finiteness of folds. -/
def SimpleFolds (d : Data N) :=
  (∀ h u, Singular d h u → Fold d h u ∧ ∀ v, Singular d h v → Same d u v) ∧
  ∀ a b R : ℝ, 0 < a → a ≤ b → 0 < R →
    {h ∈ Icc a b | ∃ u, Singular d h u ∧ SupLE d u R}.Finite

def singularSet (d : Data N) (B : ℝ) (M : ℕ) (θ H : ℝ) :=
  {h ∈ Icc H (2*H) | ∃ u, Layer d d.surface B M θ h u ∧ Level d h u 0}

/-- Distinct h, with ∞ for infinite sets. The lower limit is from positive H. -/
def many (d : Data N) (B : ℝ) (M : ℕ) (θ c : ℝ) :=
  ENNReal.ofReal c ≤ Filter.liminf (fun H : ℝ =>
    ENNReal.ofReal (H^(N-1)) * (singularSet d B M θ H).encard.toENNReal) (𝓝[>] 0)

def LowerBound (d : Data N) (c : ℝ) :=
  ∃ T > 0, ∀ M θ, Orders M θ → T < m₀ M θ → ∀ᶠ B in atTop, many d B M θ c

/-- Theorem 12.4, including the order of the parameter and residual quantifiers.
A new realization may have different thresholds. -/
def SingularCounts (d : Data N) (c cgen : ℝ) :=
  LowerBound d c ∧ ∀ K, TestBall d K →
    Generic d (Changes d K) (fun g => SimpleFolds (d.perturb g) ∧ LowerBound (d.perturb g) cgen)

def curveConstant (v : Normal) (d : Data 2) :=
  (∫ y in d.surface, Real.sqrt (alpha v d y) ∂area 2) / (4*Real.pi)

/-- The explicit simple-torus Weyl coefficient in (1.11). -/
def TorusIndex (v : Normal) (d : Data 3) (ρ : ℝ) (u : Family 3) :=
  ∃ C > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ), ∃ n : ℕ, Count d h (u h) (Iio 0) n ∧
    |(n : ℝ) - Real.pi*v.a/(ρ*h^2)| ≤ C/h

/-- A single selection works at every sufficiently small h, simultaneously to
all orders. No continuity in h of that selection is asserted. -/
def Select (v : Normal) (d : Data N) (D : Set (E N)) (U u : Family N) :=
  FlatOn d univ u U ∧
  (∀ᶠ h in 𝓝[>] (0 : ℝ), Solves d h (u h) ∧ ProfileSign d D (u h)) ∧
  (∀ M θ, Orders M θ → ∀ᶠ B in atTop, ∀ᶠ h in 𝓝[>] (0 : ℝ), Layer d D B M θ h (u h)) ∧
  (D.Nonempty → Weyl v d D u)

/-- Includes reference existence to prevent vacuity in the all-realizations claim. -/
def Persistence (v : Normal) (d : Data N) :=
  (∃ R, References v d R) ∧
  ∀ D, Label d D → ∀ U, Reference v d D U → ∃ u, Select v d D U u

def PlaneResults (v : Normal) (d : Data 2) :=
  Persistence v d ∧ (IsConnected d.surface →
    SingularCounts d (curveConstant v d) (curveConstant v d))

def TorusResults (v : Normal) (d : Data 3) (ρ : ℝ) :=
  (∃ R, References v d R) ∧
  (∀ D, Label d D → ∀ U, Reference v d D U → ∃ u,
    Select v d D U u ∧ (D.Nonempty → TorusIndex v d ρ u)) ∧
  SingularCounts d (3*Real.pi*v.a/(16*ρ)) (5*Real.pi*v.a/(8*ρ))

/-- On a gap, count only the class. This is intentionally separate from global
semistability and from the index-one solution outside any fixed class. -/
def StrongUpper (d : Data N) :=
  ∀ᶠ h in 𝓝[>] (0 : ℝ), ∃ u, Upper d h u

def OneOutside (d : Data N) :=
  ∃ u : Family N, (∀ᶠ h in 𝓝[>] (0 : ℝ), Solves d h (u h) ∧ Count d h (u h) (Iio 0) 1) ∧
  ∀ B : ℝ, 0 < B → ∀ M θ, Orders M θ → ∀ᶠ h in 𝓝[>] (0 : ℝ), ¬ Member d B M θ h (u h)

def Nonresonant (d : Data N) (R : Set (E N) → Family N) (L h : ℝ) :=
  ∀ D, Label d D → D.Nonempty → ∀ b, Level d h (R D h) b → h^L < |b|

def outsideLength (S : Set ℝ) (H : ℝ) := volume.real (Ioo 0 H \ S)

def AllLabels (d : Data N) (B : ℝ) (M : ℕ) (θ h : ℝ) :=
  (∀ D, Label d D → ∃ u, Layer d D B M θ h u ∧
    ∀ w, Layer d D B M θ h w → Same d u w) ∧
  (∀ u, Member d B M θ h u → ∃! D, Label d D ∧ ProfileSign d D u) ∧
  (Set.image (fun u : Field N => d.closed.domRestrict u)
    {u | Member d B M θ h u}).encard =
    (2 : ℕ∞) ^ Nat.card (ConnectedComponents d.surface)

def GoodSet (d : Data N) (R : Set (E N) → Family N) :=
  ∃ S : Set ℝ, IsOpen S ∧ S ⊆ Ioi 0 ∧ Flat (outsideLength S) ∧
  ∀ D, Label d D → ∃ u : Family N, FlatOn d S u (R D) ∧
    ∀ h ∈ S, Solves d h (u h) ∧ ProfileSign d D (u h) ∧ Regular d h (u h)

def PowerTest (d : Data N) (R : Set (E N) → Family N) :=
  ∀ M θ, Orders M θ → ∀ L : ℝ, ((N-1 : ℕ) : ℝ) < L → L < m₀ M θ →
    (∀ᶠ B in atTop, ∀ᶠ h in 𝓝[>] (0 : ℝ), Nonresonant d R L h → AllLabels d B M θ h) ∧
    ∃ C > 0, ∀ᶠ H in 𝓝[>] (0 : ℝ),
      outsideLength {h | Nonresonant d R L h} H ≤ C * H ^ (1+L-((N-1 : ℕ) : ℝ))

end Corner
