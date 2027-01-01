module
public import Corner.Transfer

@[expose] public noncomputable section
namespace Corner
open Set Filter MeasureTheory Topology
open scoped ContDiff Classical InnerProductSpace
set_option autoImplicit false
variable {N : ℕ}

/-! Lemma 12.5. A single graph for the entire class, exact phase critical sets
and physical inertia at both endpoints. Angular coordinates use a half-open
fundamental box so each point on a circle or a torus is counted just once. -/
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

/-- Disjoint smooth periodic coordinates in the actual amplitude ball.
The variable v is measured from the graph solving the normal equation.
The Hessian in v has precisely the advertised negative directions. -/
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
          ContDiffAt ℝ ∞ energy (Φ i θ v) ∧ gradient energy (Φ i θ v) = G (Φ i θ v) ∧
          (gradient g v = 0 ↔ v = 0)

/-- The phase functions are restrictions of the very same graph energy.
Positive rescaling in the endpoint proof preserves its critical sets and
inertia, so use physical amplitude coordinates for this restriction. -/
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

end Corner
