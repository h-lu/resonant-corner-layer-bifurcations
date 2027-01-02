module
public import Mathlib

/-!
# Coordinates, form domains and the spectral convention

All fields use ordinary volume. On a cylinder we use lifts and integrate over one
strip. A jet stores a representative and its two distributional first derivatives.
Positive mass in the dimension tests enforces independence modulo null sets.
-/

@[expose] public noncomputable section
namespace Tangential
open MeasureTheory Filter Set
open scoped Topology ContDiff

abbrev Pt := ℝ × ℝ
abbrev Field := Pt → ℝ
abbrev Line := ℝ → ℝ
abbrev Jet := Field × Field × Field

def tau : ℝ := 2 * Real.pi
def dot2 (x y : Pt) : ℝ := x.1 * y.1 + x.2 * y.2
def mag (x : Pt) := Real.sqrt (dot2 x x)
def dx (u : Field) (x : Pt) := deriv (fun t => u (t,x.2)) x.1
def dy (u : Field) (x : Pt) := deriv (fun t => u (x.1,t)) x.2
def grad (u : Field) (x : Pt) : Pt := (dx u x, dy u x)
def lap (u : Field) : Field := dx (dx u) + dy (dy u)
def mixed (u : Field) (i j : ℕ) (x : Pt) :=
  iteratedDeriv i (fun a => iteratedDeriv j (fun b => u (a,b)) x.2) x.1

def SmoothNear (S : Set Pt) (u : Field) := ∀ x ∈ S, ContDiffAt ℝ ∞ u x
def Uniform (S : Set Pt) (u : Field) (B : ℝ) := ∀ x ∈ S, |u x| ≤ B
def supAbs (S : Set Pt) (u : Field) := sSup ((fun x => |u x|) '' S)
def BoundedField (u : Field) := ∃ B : ℝ, Uniform univ u B
def sqMass (S : Set Pt) (u : Field) := ∫ x in S, (u x)^2
def l2Norm (S : Set Pt) (u : Field) := Real.sqrt (sqMass S u)
def slab (T : ℝ) : Set Pt := {x | x.2 ∈ Ioo 0 T}
def shift (u : Field) (a : ℝ) : Field := fun x => u (x.1,x.2+a)
def Translate (u v : Field) := ∃ a : ℝ, u = shift v a
def Period (u : Field) (T : ℝ) := shift u T = u
def Least (u : Field) (L : ℝ) :=
  0 < L ∧ Period u L ∧ ∀ t : ℝ, 0 < t → Period u t → L ≤ t
def SameAngle (T a b : ℝ) := ∃ m : ℤ, a - b = m * T
def Varies (u : Field) := ∃ s z t : ℝ, u (s,z) ≠ u (s,t)
def liftLine (v : Line) : Field := fun x => v x.1

/-- A finite cardinality assertion, including for a prescribed count of zero. -/
def Exactly {α : Type} (s : Set α) (n : ℕ) := s.Finite ∧ s.ncard = n

/-- Uniform for every h in a deleted right neighborhood of zero. -/
def Small (P : ℝ → Prop) := ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h ∈ Ioo 0 h₀, P h
def Estimate (P : ℝ → ℝ → Prop) := ∃ C : ℝ, 0 < C ∧ Small (P C)
def Flat (P : ℝ → ℝ → Prop) :=
  ∀ m : ℝ, 0 < m → Estimate fun C h => P (C * h ^ m) h

/-- d independent directions all of whose nonzero combinations pass the test.
The predicate at every use includes nonzero norm on the actual domain. -/
def Directions (𝕜 : Type) [FieldClass : NontriviallyNormedField 𝕜]
    {E : Type} [AddCommGroup E] [Module 𝕜 E] (P : E → Prop) (d : ℕ) :=
  ∃ b : Fin d → E, ∀ a : Fin d → 𝕜, a ≠ 0 → P (∑ i, a i • b i)

def Count (𝕜 : Type) [NontriviallyNormedField 𝕜]
    {E : Type} [AddCommGroup E] [Module 𝕜 E] (P : E → Prop) (d : ℕ) :=
  Directions 𝕜 P d ∧ ¬ Directions 𝕜 P (d+1)

def testOn (S : Set Pt) (φ : Field) :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ S

def WeakJet (S : Set Pt) (v : Jet) :=
  LocallyIntegrableOn v.1 S ∧ LocallyIntegrableOn v.2.1 S ∧
  LocallyIntegrableOn v.2.2 S ∧ ∀ φ, testOn S φ →
    (∫ x in S, v.2.1 x * φ x) = -(∫ x in S, v.1 x * dx φ x) ∧
    (∫ x in S, v.2.2 x * φ x) = -(∫ x in S, v.1 x * dy φ x)

def SquareJet (S : Set Pt) (v : Jet) :=
  MemLp v.1 2 (volume.restrict S) ∧ MemLp v.2.1 2 (volume.restrict S) ∧
  MemLp v.2.2 2 (volume.restrict S)

def HOne (S : Set Pt) (v : Jet) := WeakJet S v ∧ SquareJet S v
def Confined (S : Set Pt) (v : Jet) :=
  SquareJet S v ∧ IntegrableOn (fun x => |x.1| * v.1 x ^ 2) S
def PeriodJet (T : ℝ) (v : Jet) :=
  Period v.1 T ∧ Period v.2.1 T ∧ Period v.2.2 T

/-- none means the entire plane. A positive T means a cylinder of length T. -/
def region : Option ℝ → Set Pt
  | none => univ
  | some T => slab T

def Allowed : Option ℝ → Field → Prop
  | none, _ => True
  | some T, u => 0 < T ∧ Period u T

def CellForm (t : Option ℝ) (v : Jet) :=
  WeakJet univ v ∧ Confined (region t) v ∧
    match t with
    | none => True
    | some T => 0 < T ∧ PeriodJet T v

def form (S : Set Pt) (diff : ℝ) (potential : Field) (v : Jet) :=
  ∫ x in S, diff * (v.2.1 x ^ 2 + v.2.2 x ^ 2) + potential x * v.1 x ^ 2

def Below {E : Type} (D : E → Prop) (m q : E → ℝ) (a : ℝ) (v : E) :=
  D v ∧ 0 < m v ∧ q v < a * m v

/-- One-based ordered levels via the strict variational counting function. -/
def level {E : Type} [AddCommGroup E] [Module ℝ E]
    (D : E → Prop) (m q : E → ℝ) (i : ℕ) :=
  sInf {a | Directions ℝ (Below D m q a) i}

/-- The full list including repetitions. Both the min–max counts and the actual
eigenspace dimensions are required at every threshold. Index 0 is unused. -/
def Ordered {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (D : E → Prop) (m q : E → ℝ) (mode : ℝ → F → Prop) (l : ℕ → ℝ) :=
  MonotoneOn l (Ici 1) ∧ Tendsto l atTop atTop ∧
  (∀ i : ℕ, 1 ≤ i → l i = level D m q i ∧ ∃ v, mode (l i) v) ∧
  (∀ a : ℝ, ∃ d : ℕ, Exactly {i : ℕ | 1 ≤ i ∧ l i < a} d ∧
    Count ℝ (Below D m q a) d) ∧
  ∀ a : ℝ, ∃ d : ℕ, Exactly {i : ℕ | 1 ≤ i ∧ l i = a} d ∧ Count ℝ (mode a) d

def cellQ (t : Option ℝ) (U : Field) := form (region t) 1 (fun x => 2 * U x)
def cellMass (t : Option ℝ) (v : Jet) := sqMass (region t) v.1
def Negative (t : Option ℝ) (U : Field) := Below (CellForm t) (cellMass t) (cellQ t U) 0

/-- Smooth representatives of L² null modes of the actual lifted differential operator. -/
def CellKernel (t : Option ℝ) (U v : Field) :=
  ContDiff ℝ 2 v ∧ Allowed t v ∧ MemLp v 2 (volume.restrict (region t)) ∧
    ∀ x, -lap v x + 2 * U x * v x = 0

def IndexKernel (t : Option ℝ) (U W : Field) (d : ℕ) :=
  Count ℝ (Negative t U) d ∧ dy W ≠ 0 ∧
  ∀ v, CellKernel t U v ↔ ∃ a : ℝ, v = a • dy W

def InfiniteIndex (U : Field) := ∀ d, Directions ℝ (Negative none U) d

end Tangential
