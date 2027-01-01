module
public import Corner.Control

@[expose] public noncomputable section
namespace Corner
open Set Filter MeasureTheory Topology
open scoped ContDiff Classical InnerProductSpace
set_option autoImplicit false
variable {N : ℕ}

/-! §8. The spherical jet, zonal harmonic and specialization to arbitrary extensions. -/

def PolynomialGrowth (u : Line) :=
  ∃ C > 0, ∃ k : ℕ, ∀ s : ℝ, |u s| ≤ C*(1+|s|)^k

def Moment (v : Normal) (k : ℕ) (I : ℝ) :=
  I ≠ 0 ∧ ∃ Y : Line, ContDiff ℝ ∞ Y ∧ PolynomialGrowth Y ∧
    (∀ s, A v.lower Y s = s^k) ∧ Integrable (fun s => (v.φ s)^2 * Y s) ∧
    I = 2 * ∫ s, (v.φ s)^2 * Y s

def pole (N : ℕ) : E N := WithLp.toLp 2 (fun i : Fin N => if i.val = N-1 then 1 else 0)

def quadrupole (x : E N) : ℝ :=
  let ξ := inner ℝ (pole N) x / ‖x‖
  ((N : ℝ)*ξ^2-1)/((N-1 : ℕ) : ℝ)

def seed (N k : ℕ) (I : ℝ) (χ : Line) (x : E N) : ℝ :=
  let r := ‖x‖-1
  (-χ r * r^(k+2) * quadrupole x) / (I * (k+1 : ℕ) * (k+2 : ℕ))

def SeedOK (v : Normal) (N k : ℕ) (I : ℝ) (χ : Line) :=
  6*N+10 ≤ k ∧ Even k ∧ Moment v k I ∧ Cut χ (1/4)

/-- Smooth homogeneous harmonic function, restricted to the sphere and normalized
in surface measure, oriented positively at the north pole. -/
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

/-- Lemmas 8.1 and 8.2. The exact zero runs through all large degrees before
the restriction to even ones for the cubic. -/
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

/-- The sphere is just one chosen component. Equality of the Laplacian jets
is required, with no equality of p itself and no radial exterior hypothesis. -/
def SphereJets (v : Normal) (d : Data N) (k : ℕ) (I : ℝ) (χ : Line) :=
  SeedOK v N k I χ ∧ Label d (sphere N) ∧
  JetEq (sphere N) d.q (fun x => ‖x‖ - 1) ∧
  JetEq (sphere N) (Lap d.p) (Lap (seed N k I χ))

/-- Includes the full large-even-degree sequence for genericity, as well as the
common subsequence allowed in prescribing diagrams. -/
def SphericalExtension (v : Normal) (d : Data N) (k : ℕ) (I : ℝ) (χ : Line) :=
  let D := sphere N
  let L := (k : ℝ)+4
  ∃ H : ℕ → ℝ, ∃ l : ℕ → ℕ, Degrees H l ∧ (∀ j, l (j+1) = l j + 2) ∧
    (∃ C > 0, ∀ j, |H j - Real.sqrt v.a / Real.sqrt (AngularEnergy N (l j))| ≤
      C/(l j : ℝ)^3) ∧
    (let base := (shell N).mean (seed N k I χ)
     ∃ U₀, Reference v base D U₀ ∧ ∀ i, Inertia base (H i) (U₀ (H i)) (offset N (l i)) 1) ∧
    (∃ U, Reference v d D U ∧ Isolated d U H L (3*((N-1 : ℕ) : ℝ)+1) 2 ∧
      (∀ r ∈ Ioo 0 d.r₀, Typical d D U H L r) ∧
      ∀ V, Near d d.p V → ∀ r ∈ Ioo 0 d.r₀, ∃ s : ℕ → ℕ,
        ControlData v d D U H L r V v.a s (fun j => offset N (l (s j))))

end Corner
