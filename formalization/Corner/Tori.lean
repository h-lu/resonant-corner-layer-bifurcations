module
public import Corner.Actual

@[expose] public noncomputable section
namespace Corner
open Set Filter MeasureTheory Topology
open scoped ContDiff Classical InnerProductSpace
set_option autoImplicit false
variable {N : ℕ}

/-! Revolution tori with smooth meridians and all prescribed normal derivatives.
The meridian parameter is 2π-periodic, with the speed included in the modulus. -/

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

/-- (1.9)–(1.10). No smooth variation of an eventual extension is demanded. -/
def TorusFamily (f : Revolution) :=
  IsOpen f.I ∧ IsConnected f.I ∧ f.I ⊆ Ioi 0 ∧
  SmoothPeriodic f.I f.γ ∧ SmoothPeriodic f.I f.normal ∧
  (∀ i, SmoothPeriodic f.I (f.qjet i) ∧ SmoothPeriodic f.I (f.pjet i)) ∧
  ∀ ρ ∈ f.I, Meridian (f.γ ρ) (f.normal ρ) ρ ∧
    ∀ t, f.qjet 0 ρ t = 0 ∧ f.qjet 1 ρ t = 1/(f.γ ρ t 0)^3 ∧ f.pjet 0 ρ t = 0

def revPoint (f : Revolution) (ρ t φ r : ℝ) : E 3 :=
  let a := f.γ ρ t 0 + r*f.normal ρ t 0
  !₂[a*Real.cos φ, a*Real.sin φ, f.γ ρ t 1 + r*f.normal ρ t 1]

/-- Rigid placement is free in the physical problem. -/
abbrev Placement := E 3 ≃ᵃⁱ[ℝ] E 3

def torus (f : Revolution) (ρ : ℝ) (g : Placement) :=
  {x | ∃ t φ, x = g (revPoint f ρ t φ 0)}

/-- Jets use derivatives, with no factorial in the data. The p-data are for
Δp, or Δⱼp in the lift. All azimuths use exactly the same derivative sequence. -/
def Realizes (f : Revolution) (ρ : ℝ) (g : Placement) (q source : Field 3) :=
  ∀ i : ℕ, ∀ t φ : ℝ,
    iteratedDeriv i (fun r => q (g (revPoint f ρ t φ r))) 0 = f.qjet i ρ t ∧
    iteratedDeriv i (fun r => source (g (revPoint f ρ t φ r))) 0 = f.pjet i ρ t

def Full (I G : Set ℝ) := G ⊆ I ∧ volume (I \ G) = 0

def SingleTorus (v : Normal) (f : Revolution) (ρ : ℝ) :=
  ∀ (d : Data 3) (g : Placement), Geometry d → d.surface = torus f ρ g →
    Realizes f ρ g d.q (Lap d.p) → TorusResults v d ρ

/-- Arbitrary finite disjoint collections. No simultaneous nonresonance condition. -/
def SeveralTori (v : Normal) (good : Revolution → Set ℝ) :=
  ∀ (m : ℕ) (f : Fin m → Revolution) (ρ : Fin m → ℝ) (g : Fin m → Placement),
    (∀ i, TorusFamily (f i) ∧ ρ i ∈ good (f i)) →
    Pairwise (fun i j => Disjoint (torus (f i) (ρ i) (g i)) (torus (f j) (ρ j) (g j))) →
    ∀ d : Data 3, Geometry d →
      d.surface = ⋃ i, torus (f i) (ρ i) (g i) →
      (∀ i, Realizes (f i) (ρ i) (g i) d.q (Lap d.p)) → Persistence v d

/-- Good shapes are chosen per family before any placement, realization or union. -/
def TorusTheorems (v : Normal) :=
  ∃ good : Revolution → Set ℝ,
    (∀ f, TorusFamily f → Full f.I (good f) ∧ ∀ ρ ∈ good f, SingleTorus v f ρ) ∧
    SeveralTori v good

/-- Coordinate extraction with zero extension, used only at physical indices. -/
def coord (x : E N) (i : ℕ) := ∑ k : Fin N, if k.val = i then x k else 0

def tau (x : E N) := coord x (N-1)

/-- π(x',ξ)=(x',‖ξ‖) with ξ in dimension j+1. -/
def quotient (k j : ℕ) (x : E (k+j)) : E k :=
  WithLp.toLp 2 (fun i : Fin k =>
    if i.val = k-1 then Real.sqrt (∑ l : Fin (j+1), (coord x (k-1+l.val))^2)
    else coord x i.val)

def rotated (d : Data N) (j : ℕ) (r : ℝ) : Data (N+j) :=
  ⟨(quotient N j) ⁻¹' d.Ω, d.p ∘ quotient N j, d.q ∘ quotient N j, r⟩

def WeightedLap (j : ℕ) (p : Field 3) (x : E 3) :=
  Lap p x + (j : ℝ) / tau x * fderiv ℝ p x (EuclideanSpace.single 2 1)

/-- Fibre constancy is O(j+1)-invariance. Spectrum and area in Select are in
dimension k+j, over the entire lifted domain. -/
def Lifted (v : Normal) (d : Data N) (j : ℕ) :=
  (∃ r, Tubular (rotated d j r)) ∧
  ∀ r : ℝ, Tubular (rotated d j r) →
    let a := rotated d j r
    Geometry a ∧ (∃ R, References v a R) ∧
    ∀ D, Label a D → ∀ U, Reference v a D U → ∃ u,
      Select v a D U u ∧ ∀ᶠ h in 𝓝[>] (0 : ℝ),
        ∀ x ∈ a.closed, ∀ y ∈ a.closed, quotient N j x = quotient N j y → u h x = u h y

def HalfSpace (d : Data N) := ∀ x ∈ d.closed, 0 < tau x

def LiftShapes (v : Normal) (f : Revolution) (j : ℕ) :=
  ∃ G : Set ℝ, Full f.I G ∧ ∀ ρ ∈ G,
    ∀ d : Data 3, Geometry d → HalfSpace d →
      d.surface = torus f ρ (AffineIsometryEquiv.refl ℝ (E 3)) →
      Realizes f ρ (AffineIsometryEquiv.refl ℝ (E 3)) d.q (WeightedLap j d.p) →
        Lifted v d j

end Corner
