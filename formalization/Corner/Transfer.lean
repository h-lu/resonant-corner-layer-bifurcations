module
public import Corner.Waves

@[expose] public noncomputable section
namespace Corner
open Set Filter MeasureTheory Topology
open scoped ContDiff Classical InnerProductSpace
set_option autoImplicit false
variable {N : ℕ}

/-! Lemma 12.1. Direct sums in Fourier coordinates, the full model inverse
pairing, and Taylor coefficients of the lifted physical energy. -/
variable {r k : ℕ}

/-- A finite Fourier superposition per component, with conjugate symmetry for
the real problem. Only degree zero is allowed for a plane component. -/
abbrev Packet (r : ℕ) := Fin r → ℤ → Wave

def RealPacket (M : Fin r → Cylinder) (u : Packet r) :=
  ∀ i, (Function.support (u i)).Finite ∧
    ∀ m, rapidWave (u i m) ∧ u i (-m) = conjugateWave (u i m) ∧
      ((M i).toroidal = false → m ≠ 0 → u i m = 0)

def evaluatePacket (u : Packet r) (i : Fin r) (z x φ : ℝ) :=
  (∑' m : ℤ, phase (m*φ) * u i m z x).re

def packetPair (u w : Packet r) :=
  ∑ i, (∑' m : ℤ, bracket (u i m) (w i m)).re

def packetForm (v : Normal) (M : Fin r → Cylinder) (h : ℝ) (u w : Packet r) :=
  ∑ i, (∑' m : ℤ, cylinderForm v (M i) h m.natAbs (u i m) (w i m)).re

def packetSquare (M : Fin r → Cylinder) (h : ℝ) (u : Packet r) : Packet r :=
  fun i m z x => (multiplier (M i) h z x : ℂ) * ∑' j : ℤ, u i j z x * u i (m-j) z x

def MMode (v : Normal) (M : Fin r → Cylinder) (h l : ℝ) (u : Packet r) :=
  RealPacket M u ∧ packetPair u u = 1 ∧
  ∀ w, RealPacket M w → packetForm v M h w u = l*packetPair w u

def MCount (v : Normal) (M : Fin r → Cylinder) (h : ℝ) (S : Set ℝ) (n : ℕ) :=
  IsGreatest {j : ℕ | ∃ a : Fin j → ℝ, ∃ e : Fin j → Packet r,
    (∀ i, a i ∈ S ∧ MMode v M h (a i) (e i)) ∧
    ∀ i l, i ≠ l → packetPair (e i) (e l) = 0} n

def packetSum (e : Fin k → Packet r) (x : E k) := ∑ i, x i • e i

def MFrame (v : Normal) (M : Fin r → Cylinder) (h : ℝ) (S : Set ℝ) (e : Fin k → Packet r) :=
  MCount v M h S k ∧ (∀ i, RealPacket M (e i)) ∧
  (∀ i j, packetPair (e i) (e j) = if i = j then 1 else 0) ∧
  ∀ l ∈ S, ∀ u, MMode v M h l u → ∃ x : E k, packetSum e x = u

def MPerp (e : Fin k → Packet r) (u : Packet r) :=
  ∀ i, packetPair (e i) u = 0

/-- Model equation T Y = Q N_h (Ex)² on the full orthogonal complement. -/
def ModelInverseSquare (v : Normal) (M : Fin r → Cylinder) (h : ℝ)
    (e : Fin k → Packet r) (x : E k) (Y : Packet r) :=
  RealPacket M Y ∧ MPerp e Y ∧
  ∀ w, RealPacket M w → MPerp e w →
    packetForm v M h w Y = packetPair w (packetSquare M h (packetSum e x))

/-- The Taylor coefficients at 0 for the zero-residual model through degree four. -/
def ModelCoefficients (v : Normal) (M : Fin r → Cylinder) (h : ℝ)
    (e : Fin k → Packet r) (x : E k) (E₀ : ℕ → ℝ) :=
  let u := packetSum e x
  let f := packetSquare M h u
  E₀ 0 = 0 ∧ E₀ 1 = 0 ∧ E₀ 2 = packetForm v M h u u/2 ∧ E₀ 3 = packetPair f u/3 ∧
    ∃ Y, ModelInverseSquare v M h e x Y ∧ E₀ 4 = -packetPair f Y/2

def physicalCoeff (d : Data N) (U : Family N) (b : Field N) (c : Line) (h : ℝ)
    (C : ClusterChart N k) (x : E k) (j : ℕ) :=
  iteratedDeriv j (fun t : ℝ => graphEnergy d U b c h (C.w 0 (t • x))) 0 / j.factorial

def density (N : ℕ) (h : ℝ) := 1 / (period^(N-1)*h)

/-- The physical charts of disjoint components, at the meridian/azimuthal foot. -/
abbrev Feet (N r : ℕ) := Fin r → ℝ → ℝ → E N

def Pieces (d : Data N) (D : Set (E N)) (P₀ : Feet N r) :=
  let S := fun i => Set.range (Function.uncurry (P₀ i))
  (∀ i, Label d (S i) ∧ IsConnected (S i)) ∧ Pairwise (fun i j => Disjoint (S i) (S j)) ∧
    D = ⋃ i, S i

def WeightNear (d : Data N) (P₀ : Feet N r) (M : Fin r → Cylinder) (b : Field N) :=
  Smooth d.closed b ∧ (∀ x ∈ d.closed, 0 < b x) ∧
    ∃ ε ∈ Ioo 0 d.r₀, ∀ i x φ t, |t| < ε →
      b (d.atR (P₀ i x φ) t) = (M i).b t x

/-- The cutoff U⁻¹ transport of a real packet. -/
def CutoffLift (d : Data N) (D : Set (E N)) (P₀ : Feet N r) (M : Fin r → Cylinder)
    (h : ℝ) (u : Packet r) (f : Field N) :=
  Smooth d.closed f ∧ EqOn f 0 (d.closed \ d.tube D (Ioo (-d.r₀) d.r₀)) ∧
  ∀ i x φ t, |t| < d.r₀ →
    let z := t/(h*(M i).a x)
    f (d.atR (P₀ i x φ) t) =
      (M i).cutoff (2*z/Rlog h) * evaluatePacket u i z x φ / (M i).U t x

def IsBand (v : Normal) (M : Fin r → Cylinder) (h a b L : ℝ) (k : ℕ) :=
  a ≤ b ∧ MCount v M h (Icc a b) k ∧
    ∀ l u, MMode v M h l u → h^L ≤ |l-a| ∧ h^L ≤ |l-b|

def Covers (v : Normal) (M : Fin r → Cylinder) (h a b L : ℝ) :=
  ∀ l u, MMode v M h l u → |l| ≤ h^L → l ∈ Icc a b

def TransferAt (v : Normal) (d : Data N) (U : Family N)
    (M : Fin r → Cylinder) (b : Field N)
    (h a t : ℝ) (k : ℕ) (e : Fin k → Packet r) (C : ClusterChart N k) :=
  MFrame v M h (Icc a t) e ∧ WFrame d U b (density N) h (Icc a t) (C.frame 0) ∧
    ∀ i, Smooth d.closed (C.frame 0 i)

def TransferError (v : Normal) (d : Data N) (D : Set (E N)) (U : Family N)
    (P₀ : Feet N r) (M : Fin r → Cylinder) (b : Field N)
    (h : ℝ) (e : Fin k → Packet r) (C : ClusterChart N k) (j : ℕ) (ε : ℝ) :=
  (∀ i, ∃ f, CutoffLift d D P₀ M h (e i) f ∧
    SpatialBound d.closed (f - C.frame 0 i) j ε) ∧
  ∀ i l, |weighted d b (density N) h (C.frame 0 i) (Tphys d U b h (C.frame 0 l)) -
    packetForm v M h (e i) (e l)| ≤ ε

def EnergyError (v : Normal) (d : Data N) (U : Family N)
    (M : Fin r → Cylinder) (b : Field N) (h : ℝ)
    (e : Fin k → Packet r) (C : ClusterChart N k) (ε : ℝ) :=
  ∀ x : E k, ‖x‖ ≤ 1 → ∃ m, ModelCoefficients v M h e x m ∧
    ∀ j ≤ 4, |physicalCoeff d U b (density N) h C x j - m j| ≤ ε

/-- Coefficientwise form of Lemma 12.1. The diagonal is fixed on every
amplitude by the genuine inverse pairing. Compare the symmetric multilinear
coefficients in operator norm, with the physical derivatives divided by j!. -/
def TaylorMatch (v : Normal) (d : Data N) (U : Family N)
    (M : Fin r → Cylinder) (b : Field N) (h : ℝ)
    (e : Fin k → Packet r) (C : ClusterChart N k) (ε : ℝ) :=
  let energy := fun x => graphEnergy d U b (density N) h (C.w 0 x)
  ContDiffAt ℝ ∞ energy 0 ∧
  ∃ F : (j : ℕ) → (E k [×j]→L[ℝ] ℝ),
    (∀ x : E k, ModelCoefficients v M h e x (fun j => F j (fun _ => x))) ∧
    ∀ j ≤ 4, (∀ z : Fin j → E k, ∀ σ : Equiv.Perm (Fin j), F j (z ∘ σ) = F j z) ∧
      ‖((j.factorial : ℝ)⁻¹) • iteratedFDeriv ℝ j energy 0 - F j‖ ≤ ε

/-- Quantify over each admissible band at the given h. This includes
bands used only at isolated centers. A single choice of frames works
for every derivative order and every required accuracy. -/
def Transfer (v : Normal) (d : Data N) (D : Set (E N)) (U : Family N)
    (P₀ : Feet N r) (M : Fin r → Cylinder) (b : Field N) :=
  ∃ c > (0 : ℝ), ∀ L > (0 : ℝ), ∀ rank : ℕ,
    let band := fun h a t k => -c < a ∧ t < c ∧ k ≤ rank ∧ IsBand v M h a t L k
    ∃ e : ℝ → ℝ → ℝ → (k : ℕ) → Fin k → Packet r,
    ∃ C : ℝ → ℝ → ℝ → (k : ℕ) → ClusterChart N k,
      (∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ a t k, band h a t k →
        TransferAt v d U M b h a t k (e h a t k) (C h a t k)) ∧
      (∀ j : ℕ, ∀ K > (0 : ℝ), ∃ A₀ > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ a t k, band h a t k →
        TransferError v d D U P₀ M b h (e h a t k) (C h a t k) j (A₀*h^K)) ∧
      ∀ R > (0 : ℝ),
        (∃ T > 0, ∃ C₀ > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ a t k, band h a t k →
          Covers v M h a t R →
          ClusterSlice d U b (density N) h h 0 T C₀ (Icc a t) (C h a t k)) ∧
        ∀ K > (0 : ℝ), ∃ A₀ > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ a t k, band h a t k →
          Covers v M h a t R →
          EnergyError v d U M b h (e h a t k) (C h a t k) (A₀*h^K) ∧
          TaylorMatch v d U M b h (e h a t k) (C h a t k) (A₀*h^K)

def PlaneSystems (v : Normal) (d : Data 2) (D : Set (E 2)) (U : Family 2) :=
  ∀ r (M : Fin r → Cylinder),
    let P₀ : Feet 2 r := fun i x _ => (M i).γ x
    Pieces d D P₀ → (∀ i, PlaneModel v d (Set.range (M i).γ) (M i)) →
      ∀ b, WeightNear d P₀ M b → Transfer v d D U P₀ M b

def TorusSystems (v : Normal) (d : Data 3) (D : Set (E 3)) (U : Family 3) :=
  ∀ r (M : Fin r → Cylinder) (f : Fin r → Revolution) (ρ : Fin r → ℝ) (g : Fin r → Placement),
    let P₀ : Feet 3 r := fun i x φ => g i (rev (M i) x φ)
    Pieces d D P₀ → (∀ i, TorusFamily (f i) ∧ ρ i ∈ (f i).I ∧ TorusModel v (f i) (ρ i) (M i) ∧
      Realizes (f i) (ρ i) (g i) d.q (Lap d.p)) →
      ∀ b, WeightNear d P₀ M b → Transfer v d D U P₀ M b

end Corner
