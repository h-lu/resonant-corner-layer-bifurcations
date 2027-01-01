module
public import Resonant.FibreMultiplier.Source
public import Corner.Waves
public import Corner.Transfer
public import Corner.FormDomains

@[expose] public noncomputable section
set_option linter.concreteInstances false
variable [warp : Corner.FibreGauge.Warp]

-- Fibre-weighted version of Corner.Waves
namespace Corner
open Set Filter MeasureTheory Topology
open scoped ContDiff Classical InnerProductSpace
set_option autoImplicit false
variable {N : ℕ}

def axial_sourceK (M : Cylinder) (h : ℝ) (u : Wave) : Wave :=
  fun z x => (FibreMultiplier.value M h z x : ℂ) * u z x * star (u z x)

def axial_sourceW (M : Cylinder) (h : ℝ) (u : Wave) : Wave :=
  fun z x => (FibreMultiplier.value M h z x : ℂ) * (u z x)^2

/-- Formula (11.4) using the four genuine inverse pairings. -/
def AxialCoefficients (v : Normal) (M : Cylinder) (h : ℝ) (m : ℕ) (ψ : Wave) (B C : ℝ) :=
  let K := axial_sourceK M h ψ
  let W := axial_sourceW M h ψ
  ∃ p q r s : ℝ, pairingValue v M h 0 K p ∧ pairingValue v M h 0 W q ∧
    pairingValue v M h (2*m) K r ∧ pairingValue v M h (2*m) W s ∧
    B = -4*p-2*s ∧ C = -4*(p+q+r)

def AxialBstar (v : Normal) (M : Cylinder) (b : ℝ) :=
  ∃ p q, ResolventMoment v 0 p ∧ ResolventMoment v 4 q ∧
    b = -avg (fun x => (FibreMultiplier.leading M x)^2) * (4*p+2*q) ∧ 0 < b

/-- The field is d e^{imφ} + conjugate for m>0. Its square has only the
degrees 0, ±2m. The factor two counts both nonzero degrees. -/
def AxialRealQuartic (v : Normal) (M : Cylinder) (h : ℝ) (m : ℕ) (d : Wave) (Q : ℝ) :=
  ∃ p q, pairingValue v M h 0 (axial_sourceK M h d) p ∧
    pairingValue v M h (2*m) (axial_sourceW M h d) q ∧ Q = -4*p-2*q

/-- In degree zero the two conjugate meridian modes must themselves be
projected out when inverting the source of the quartic. -/
def AxialOneQuartic (v : Normal) (M : Cylinder) (h : ℝ) (ψ : Wave) (u : ℂ) (Q : ℝ) :=
  let w := fun z x => u*ψ z x + star (u*ψ z x)
  let f := axial_sourceW M h w
  let orth := fun a => rapidWave a ∧ bracket ψ a = 0 ∧ bracket (conjugateWave ψ) a = 0
  ∃ Y, orth Y ∧ (∀ a, orth a → cylinderForm v M h 0 a Y = bracket a f) ∧
    bracket f Y = -(Q : ℂ)

/-- (10.16). Uniform as both ordered copies become o(h). -/
def AxialOnePair (v : Normal) (M : Cylinder) (L : Levels) (ψ : Traveling) :=
  ∃ B, AxialBstar v M B ∧ ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ᶠ h in 𝓝[>] (0 : ℝ),
    ∀ n : ℕ, 0 < n → (∀ s, |L h n 0 s| ≤ δ*h) → ∀ u : ℂ,
      ∃ Q, AxialOneQuartic v M h (ψ h n 0) u Q ∧ |Q-B*‖u‖^4| ≤ ε*‖u‖^4

def AxialInteraction (v : Normal) (M : Cylinder) (L : Levels) (ψ : Traveling) :=
  ∃ b, AxialBstar v M b ∧ ∃ c > 0, ∃ B C : ℝ → ℕ → ℕ → ℝ,
    (∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ n m, CenterAt L h n m →
      AxialCoefficients v M h m (ψ h n m) (B h n m) (C h n m) ∧
      c*h^8 ≤ |B h n m + C h n m| ∧ c*h^8 ≤ |B h n m - C h n m|) ∧
    (∀ ε > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ n m, CenterAt L h n m → |B h n m - b| ≤ ε) ∧
    (∀ K > (0 : ℝ), ∃ a > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ n m, CenterAt L h n m →
      ∀ u w, ∃ Q, AxialRealQuartic v M h m (twoWave (ψ h n m) u w) Q ∧
        |Q - quartic (B h n m) (C h n m) u w| ≤ a*h^K*(‖u‖+‖w‖)^4) ∧
    ∀ K : Set ℝ, IsCompact K → K ⊆ Ioo 0 1 \ {1/4,3/4} →
      ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ n m, CenterAt L h n m →
        let s := (meridianK M h n)^2/v.a
        s ∈ K → SectorSign s (B h n m) (C h n m)
end Corner

-- Fibre-weighted version of Corner.Transfer
namespace Corner
open Set Filter MeasureTheory Topology
open scoped ContDiff Classical InnerProductSpace
set_option autoImplicit false
variable {N : ℕ}
variable {r k : ℕ}

def axial_packetSquare (M : Fin r → Cylinder) (h : ℝ) (u : Packet r) : Packet r :=
  fun i m z x => (FibreMultiplier.value (M i) h z x : ℂ) * ∑' j : ℤ, u i j z x * u i (m-j) z x

/-- Model equation T Y = Q N_h (Ex)² on the full orthogonal complement. -/
def AxialModelInverseSquare (v : Normal) (M : Fin r → Cylinder) (h : ℝ)
    (e : Fin k → Packet r) (x : E k) (Y : Packet r) :=
  RealPacket M Y ∧ MPerp e Y ∧
  ∀ w, RealPacket M w → MPerp e w →
    packetForm v M h w Y = packetPair w (axial_packetSquare M h (packetSum e x))

/-- The Taylor coefficients at 0 for the zero-residual model through degree four. -/
def AxialModelCoefficients (v : Normal) (M : Fin r → Cylinder) (h : ℝ)
    (e : Fin k → Packet r) (x : E k) (E₀ : ℕ → ℝ) :=
  let u := packetSum e x
  let f := axial_packetSquare M h u
  E₀ 0 = 0 ∧ E₀ 1 = 0 ∧ E₀ 2 = packetForm v M h u u/2 ∧ E₀ 3 = packetPair f u/3 ∧
    ∃ Y, AxialModelInverseSquare v M h e x Y ∧ E₀ 4 = -packetPair f Y/2
end Corner

-- Fibre-weighted version of Corner.FormDomains
namespace Corner
open Set Filter MeasureTheory Topology
open scoped ContDiff Classical InnerProductSpace
set_option autoImplicit false
variable {r k : ℕ}

def AxialFullInverseSquare (v : Normal) (M : Fin r → Cylinder) (h : ℝ)
    (e : Fin k → Packet r) (x : E k) (u : FormPacket r) :=
  let orth := fun w => realDomain M w ∧ ∀ i, fullPair (packetJet (e i)) w = 0
  orth u ∧ ∀ w, orth w →
    fullForm v M h w u = fullPair w (packetJet (axial_packetSquare M h (packetSum e x)))
end Corner
