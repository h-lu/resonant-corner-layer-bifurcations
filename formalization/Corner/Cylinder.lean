module
public import Corner.Tori
public import Corner.Tools
public import Corner.Cluster

@[expose] public noncomputable section
namespace Corner
open Set Filter MeasureTheory Topology
open scoped ContDiff Classical InnerProductSpace
set_option autoImplicit false
variable {N : ℕ}

/-! §§10–11. The model on the full normal line times the meridian circle.
Azimuthal Fourier degree is a separate nonnegative integer. -/

abbrev Wave := ℝ → ℝ → ℂ

/-- Geometry in the normalized angle x, plus the actual summation of Z.
b=a+rn₁ in dimension three, b=a on curves. -/
structure Cylinder where
  toroidal : Bool
  ρ : ℝ
  γ : ℝ → E 2
  n : ℝ → E 2
  a : Line
  potential : ℝ → ℝ → ℝ → ℝ
  first : ℝ → Line
  cutoff : Line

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

/-- Agreement to all algebraic orders in the logarithmic tube, with derivatives.
The real extension may depend on azimuth while the model does not. -/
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
def waveNorm (u : Wave) := Real.sqrt (bracket u u).re

def logU (M : Cylinder) (h : ℝ) : Wave :=
  fun z x => (Real.log (M.U (h*M.a x*z) x) : ℂ)

def normalD (M : Cylinder) (h : ℝ) (u : Wave) (z x : ℝ) :=
  dz u z x - dz (logU M h) z x * u z x

def tangentD (M : Cylinder) (h : ℝ) (u : Wave) (z x : ℝ) :=
  fixedR M u z x - fixedR M (logU M h) z x * u z x

def sesq (z w : ℂ) := star z * w

/-- Values and the two weak partials in meridian coordinates. The domain
conditions on a jet are given in Corner.FormDomains. -/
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

/-- Polarization of (10.4) blended with the product operator (10.5).
The last term is exactly the azimuthal shift h²m². -/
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

/-- Resolvent equation on the whole meridian cylinder in one fixed degree. -/
def CInverse (v : Normal) (M : Cylinder) (h : ℝ) (m : ℕ) (f u : Wave) :=
  rapidWave u ∧ (∀ w, rapidWave w → cylinderForm v M h m w u = bracket w f) ∧
  ¬ ∃ z, CMode v M h m 0 z

def pairingValue (v : Normal) (M : Cylinder) (h : ℝ) (m : ℕ) (f : Wave) (b : ℝ) :=
  ∃ u, CInverse v M h m f u ∧ bracket f u = (b : ℂ)

def modeIndex (n : ℕ) (second : Bool) :=
  if n = 0 then 1 else 2*n + if second then 1 else 0

/-- All meridian energies indexed by h, n, |m| and copy. -/
abbrev Levels := ℝ → ℕ → ℕ → Bool → ℝ

def Enumerates (v : Normal) (M : Cylinder) (L : Levels) :=
  ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ n m s, COrdered v M h m (modeIndex n s) (L h n m s)

def meanLevel (L : Levels) (h : ℝ) (n m : ℕ) := (L h n m false+L h n m true)/2
def meridianK (M : Cylinder) (h : ℝ) (n : ℕ) := h*M.ρ*n
def betaZero (v : Normal) (M : Cylinder) (x : ℝ) :=
  2*(M.a x)^2 * ∫ z, M.first z x * (v.φ z)^2

def waveCompare (v : Normal) (M : Cylinder) (h : ℝ) (n m : ℕ) :=
  -v.a + (meridianK M h n)^2 + (h*m)^2 + h*avg (betaZero v M)

end Corner
