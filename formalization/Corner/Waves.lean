module
public import Corner.Summation

@[expose] public noncomputable section
namespace Corner
open Set Filter MeasureTheory Topology
open scoped ContDiff Classical InnerProductSpace
set_option autoImplicit false
variable {N : ℕ}

/-! Lemmas 10.1, 11.1–11.3. Complex amplitudes and conjugate waves. -/

def phase (s : ℝ) : ℂ := Complex.exp (Complex.I * s)
def conjugateWave (u : Wave) : Wave := fun z x => star (u z x)
def demodulate (n : ℕ) (u : Wave) : Wave := fun z x => phase (-(n*x)) * u z x

def PairFrame (v : Normal) (M : Cylinder) (L : Levels) (h : ℝ) (n m : ℕ) (u : Wave) :=
  rapidWave u ∧ bracket u u = 1 ∧ bracket u (conjugateWave u) = 0 ∧
  ∀ s : Bool, ∀ w, CMode v M h m (L h n m s) w →
    ∃ a b : ℂ, ∀ z x, w z x = a*u z x + b*star (u z x)

def NearEnergy (v : Normal) (M : Cylinder) (L : Levels) (c h : ℝ) (n m : ℕ) :=
  (M.toroidal = true ∨ m = 0) ∧
  (|waveCompare v M h n m| ≤ c ∨ ∃ s, |L h n m s| ≤ c)

def High (h : ℝ) (n : ℕ) := h^(-1/3 : ℝ) ≤ (n : ℝ)
abbrev Traveling := ℝ → ℕ → ℕ → Wave
abbrev PhaseFamily := ℝ → ℕ → ℕ → Line

def LeadingWave (v : Normal) (p : Line) : Wave := fun z x => phase (p x) * v.φ z

def WaveError (u : Wave) (i j : ℕ) (b : ℝ) :=
  ∀ z x : ℝ, (1+|z|)^j * ‖iteratedFDeriv ℝ i (Function.uncurry u) (z,x)‖ ≤ b

/-- Uniform bounds for one model. Constants and thresholds are shared by
all integer frequencies. The low-frequency count uses actual multiplicity. -/
def LevelLaw (v : Normal) (M : Cylinder) (L : Levels) (c C h : ℝ) :=
  (∀ n m s, COrdered v M h m (modeIndex n s) (L h n m s)) ∧
  (∀ m, M.toroidal = true ∨ m = 0 →
    ∃ p ≤ 2, CCount v M h m (Icc (-(h^3)) (h^3)) p) ∧
  ∀ n m, NearEnergy v M L c h n m → ∀ s, |L h n m s - waveCompare v M h n m| ≤ C*h^2

def WaveSpeed (M : Cylinder) (L : Levels) (h C : ℝ) (n m : ℕ) (s : Bool) :=
  DifferentiableAt ℝ (fun a => L a n m s) h ∧
  |logD 1 (fun a => L a n m s) h - 2*((meridianK M h n)^2 + (h*m)^2)| ≤
    C * (if M.toroidal then h^2 else h)

def TravelingAt (v : Normal) (M : Cylinder) (L : Levels) (ψ : Traveling) (p : PhaseFamily)
    (h : ℝ) (n m : ℕ) :=
  PairFrame v M L h n m (ψ h n m) ∧
  ContDiff ℝ ∞ (p h n m) ∧ Function.Periodic (p h n m) period ∧
  (M.toroidal = true → p h n m = 0) ∧
  ∀ x, deriv (p h n m) x = (avg (betaZero v M) - betaZero v M x)/(2*M.ρ*meridianK M h n)

/-- The coefficient functions are indexed by the scaled momentum k. The
zeroth order statement retains the phase correction on curves. -/
def WaveExpansion (v : Normal) (M : Cylinder) (L : Levels) (ψ : Traveling) (p : PhaseFamily)
    (c : ℝ) :=
  ∃ a : ℕ → ℝ → Wave,
    (∀ l, ∀ k > (0 : ℝ), rapidWave (a l k) ∧ ∀ z x,
      ContDiffAt ℝ ∞ (fun w : ℝ × ℝ × ℝ => a l w.1 w.2.1 w.2.2) (k,z,x)) ∧
    ∀ i j J : ℕ, ∃ C > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ),
    ∀ n m, NearEnergy v M L c h n m → High h n →
      let k := meridianK M h n
      let approx := LeadingWave v (p h n m) +
        ∑ l ∈ Finset.range J, (h^(l+1)) • a (l+1) k
      WaveError (demodulate n (ψ h n m) - approx) i j (C*(h/k)^(J+1))

def Waves (v : Normal) (M : Cylinder) (L : Levels) (ψ : Traveling) :=
  Enumerates v M L ∧ (M.toroidal = true → betaZero v M = 0) ∧
  ∃ c > 0, ∃ C > 0, ∃ ε > 0, ∃ p : PhaseFamily,
    (∀ n m s, LocallyLipschitzOn (Ioo 0 ε) (fun h => L h n m s)) ∧
    (∀ h ∈ Ioo 0 ε, LevelLaw v M L c C h ∧
      ∀ n m, NearEnergy v M L c h n m → High h n → TravelingAt v M L ψ p h n m) ∧
    (∀ᵐ h ∂volume.restrict (Ioo 0 ε), ∀ n m, NearEnergy v M L c h n m →
      ∀ s, WaveSpeed M L h C n m s) ∧
    (∀ K > (0 : ℝ), ∃ b > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ n m,
      NearEnergy v M L c h n m → High h n → |L h n m true - L h n m false| ≤ b*h^K) ∧
    WaveExpansion v M L ψ p c

/-- Uniform compact shape bounds and a.e. derivative at fixed integers. -/
def ShapeBounds (v : Normal) (I : Set ℝ) (M : ℝ → Cylinder) (L : ℝ → Levels)
    (ψ : ℝ → Traveling) :=
  ∀ K : Set ℝ, IsCompact K → K ⊆ I → ∃ c > 0, ∃ C > 0, ∃ ε > 0,
    (∀ n m s, LocallyLipschitzOn (K ×ˢ Ioo 0 ε) (fun z => L z.1 z.2 n m s)) ∧
    (∀ ρ ∈ K, ∀ h ∈ Ioo 0 ε, LevelLaw v (M ρ) (L ρ) c C h ∧
      ∀ n m, NearEnergy v (M ρ) (L ρ) c h n m → High h n →
        PairFrame v (M ρ) (L ρ) h n m (ψ ρ h n m) ∧
        ∀ z x, ContDiffAt ℝ ∞ (fun w : ℝ × ℝ × ℝ × ℝ =>
          ψ w.1 w.2.1 n m w.2.2.1 w.2.2.2) (ρ,h,z,x)) ∧
    (∀ ρ ∈ K, ∀ᵐ h ∂volume.restrict (Ioo 0 ε), ∀ n m,
      NearEnergy v (M ρ) (L ρ) c h n m → ∀ s, WaveSpeed (M ρ) (L ρ) h C n m s) ∧
    (∀ h ∈ Ioo 0 ε, ∀ᵐ ρ ∂volume.restrict K, ∀ n m,
      NearEnergy v (M ρ) (L ρ) c h n m → ∀ s,
        DifferentiableAt ℝ (fun r => L r h n m s) ρ ∧
        |logD 1 (fun r => L r h n m s) ρ - 2*(meridianK (M ρ) h n)^2| ≤ C*h^2) ∧
    (∀ j > (0 : ℝ), ∃ b > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ ρ ∈ K, ∀ n m,
      NearEnergy v (M ρ) (L ρ) c h n m → High h n →
      |L ρ h n m true - L ρ h n m false| ≤ b*h^j) ∧
    ∀ i j k l : ℕ, ∃ b > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ ρ ∈ K, ∀ n m,
      NearEnergy v (M ρ) (L ρ) c h n m → High h n →
      WaveError (fun z x => iteratedDeriv k (fun t => iteratedDeriv l (fun u =>
        demodulate n (ψ (ρ*Real.exp u) (h*Real.exp t) n m) z x - (v.φ z : ℂ)) 0) 0)
        i j (b*h/meridianK (M ρ) h n)

/-- The coefficient of order l has at most k^(-l) growth as k approaches
zero, also after fixed logarithmic derivatives in shape and momentum. -/
def TransportBounds (K : Set ℝ) (a : ℕ → ℝ → ℝ → Wave) :=
  (∀ l, ∀ ρ ∈ K, ∀ k > (0 : ℝ), rapidWave (a l ρ k) ∧
    ∀ z x, ContDiffAt ℝ ∞ (fun w : ℝ × ℝ × ℝ × ℝ =>
      a l w.1 w.2.1 w.2.2.1 w.2.2.2) (ρ,k,z,x)) ∧
  ∀ R > (0 : ℝ), ∀ l i j p q : ℕ, ∃ C > 0, ∀ ρ ∈ K, ∀ k ∈ Ioc 0 R,
    WaveError (fun z x => iteratedDeriv p (fun u => iteratedDeriv q
      (fun t => a l (ρ*Real.exp u) (k*Real.exp t) z x) 0) 0) i j (C/k^l)

/-- The torus expansion with arbitrarily many fixed logarithmic derivatives.
All parameter differentiation holds the two integer frequencies fixed. -/
def TorusExpansion (v : Normal) (I : Set ℝ) (M : ℝ → Cylinder) (L : ℝ → Levels)
    (ψ : ℝ → Traveling) :=
  ∀ K : Set ℝ, IsCompact K → K ⊆ I →
    ∃ c > 0, ∃ a : ℕ → ℝ → ℝ → Wave, TransportBounds K a ∧
    ∀ i j p q J : ℕ,
    ∃ b > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ ρ ∈ K, ∀ n m,
      NearEnergy v (M ρ) (L ρ) c h n m → High h n →
      let err := fun t u : ℝ =>
        let r := ρ * Real.exp u
        let H := h * Real.exp t
        let k := meridianK (M r) H n
        demodulate n (ψ r H n m) - LeadingWave v 0 -
          ∑ l ∈ Finset.range J, H^(l+1) • a (l+1) r k
      (∀ z x, ContDiffAt ℝ ∞ (fun w : ℝ × ℝ × ℝ × ℝ =>
        err w.1 w.2.1 w.2.2.1 w.2.2.2) (0,0,z,x)) ∧
      WaveError (fun z x => iteratedDeriv p (fun t =>
        iteratedDeriv q (fun u => err t u z x) 0) 0)
        i j (b*(h/meridianK (M ρ) h n)^(J+1))

def SeparateDegrees (v : Normal) (M : Cylinder) :=
  ∀ᶠ h in 𝓝[>] (0 : ℝ),
    {m : ℕ | ∃ l : ℝ, |l| ≤ h^8 ∧ ∃ u, CMode v M h m l u}.Subsingleton

def sourceK (M : Cylinder) (h : ℝ) (u : Wave) : Wave :=
  fun z x => (multiplier M h z x : ℂ) * u z x * star (u z x)
def sourceW (M : Cylinder) (h : ℝ) (u : Wave) : Wave :=
  fun z x => (multiplier M h z x : ℂ) * (u z x)^2

/-- Formula (11.4) using the four genuine inverse pairings. -/
def Coefficients (v : Normal) (M : Cylinder) (h : ℝ) (m : ℕ) (ψ : Wave) (B C : ℝ) :=
  let K := sourceK M h ψ
  let W := sourceW M h ψ
  ∃ p q r s : ℝ, pairingValue v M h 0 K p ∧ pairingValue v M h 0 W q ∧
    pairingValue v M h (2*m) K r ∧ pairingValue v M h (2*m) W s ∧
    B = -4*p-2*s ∧ C = -4*(p+q+r)

def Bstar (v : Normal) (M : Cylinder) (b : ℝ) :=
  ∃ p q, ResolventMoment v 0 p ∧ ResolventMoment v 4 q ∧
    b = -avg (fun x => (Nzero M x)^2) * (4*p+2*q) ∧ 0 < b

/-- The field is d e^{imφ} + conjugate for m>0. Its square has only the
degrees 0, ±2m. The factor two counts both nonzero degrees. -/
def RealQuartic (v : Normal) (M : Cylinder) (h : ℝ) (m : ℕ) (d : Wave) (Q : ℝ) :=
  ∃ p q, pairingValue v M h 0 (sourceK M h d) p ∧
    pairingValue v M h (2*m) (sourceW M h d) q ∧ Q = -4*p-2*q

/-- In degree zero the two conjugate meridian modes must themselves be
projected out when inverting the source of the quartic. -/
def OneQuartic (v : Normal) (M : Cylinder) (h : ℝ) (ψ : Wave) (u : ℂ) (Q : ℝ) :=
  let w := fun z x => u*ψ z x + star (u*ψ z x)
  let f := sourceW M h w
  let orth := fun a => rapidWave a ∧ bracket ψ a = 0 ∧ bracket (conjugateWave ψ) a = 0
  ∃ Y, orth Y ∧ (∀ a, orth a → cylinderForm v M h 0 a Y = bracket a f) ∧
    bracket f Y = -(Q : ℂ)

/-- (10.16). Uniform as both ordered copies become o(h). -/
def OnePair (v : Normal) (M : Cylinder) (L : Levels) (ψ : Traveling) :=
  ∃ B, Bstar v M B ∧ ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ᶠ h in 𝓝[>] (0 : ℝ),
    ∀ n : ℕ, 0 < n → (∀ s, |L h n 0 s| ≤ δ*h) → ∀ u : ℂ,
      ∃ Q, OneQuartic v M h (ψ h n 0) u Q ∧ |Q-B*‖u‖^4| ≤ ε*‖u‖^4

def twoWave (ψ : Wave) (u w : ℂ) : Wave :=
  fun z x => u * ψ z x + star w * star (ψ z x)
def quartic (B C : ℝ) (u w : ℂ) := B*(‖u‖^4 + ‖w‖^4) + 2*C*‖u*w‖^2
def cubicField (B C : ℝ) (z : ℂ × ℂ) : ℂ × ℂ :=
  (z.1 * (B*‖z.1‖^2+C*‖z.2‖^2 : ℝ), z.2 * (B*‖z.2‖^2+C*‖z.1‖^2 : ℝ))

def CenterAt (L : Levels) (h : ℝ) (n m : ℕ) := High h n ∧ 0 < m ∧ meanLevel L h n m = 0

def SectorSign (s B C : ℝ) :=
  ((s < 1/4 ∨ 3/4 < s) → 0 < B+C) ∧ (1/4 < s → s < 3/4 → B+C < 0)

def Interaction (v : Normal) (M : Cylinder) (L : Levels) (ψ : Traveling) :=
  ∃ b, Bstar v M b ∧ ∃ c > 0, ∃ B C : ℝ → ℕ → ℕ → ℝ,
    (∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ n m, CenterAt L h n m →
      Coefficients v M h m (ψ h n m) (B h n m) (C h n m) ∧
      c*h^8 ≤ |B h n m + C h n m| ∧ c*h^8 ≤ |B h n m - C h n m|) ∧
    (∀ ε > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ n m, CenterAt L h n m → |B h n m - b| ≤ ε) ∧
    (∀ K > (0 : ℝ), ∃ a > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ n m, CenterAt L h n m →
      ∀ u w, ∃ Q, RealQuartic v M h m (twoWave (ψ h n m) u w) Q ∧
        |Q - quartic (B h n m) (C h n m) u w| ≤ a*h^K*(‖u‖+‖w‖)^4) ∧
    ∀ K : Set ℝ, IsCompact K → K ⊆ Ioo 0 1 \ {1/4,3/4} →
      ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ n m, CenterAt L h n m →
        let s := (meridianK M h n)^2/v.a
        s ∈ K → SectorSign s (B h n m) (C h n m)

def MeridianSpan (v : Normal) (M : Cylinder) (h : ℝ) (m : ℕ) (r : ℝ) :=
  Submodule.span ℂ {u : Wave | ∃ l : ℝ, |l| ≤ r ∧ CMode v M h m l u}

def LowMeridian (v : Normal) (M : Cylinder) (L : Levels) :=
  ∃ c > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ (n m : ℕ) (s : Bool), (n : ℝ) ≤ h^(-1/3 : ℝ) →
    |L h n m s| ≤ h^9 → 0 < m ∧
    ∀ u ∈ MeridianSpan v M h m (h^9), 2*(bracket u u).re = 1 →
      ∃ Q, RealQuartic v M h m u Q ∧ c ≤ Q

/-- Degree +1 certificate formulated by nonvanishing homotopy to the identity. -/
def UnitPair (z : ℂ × ℂ) := ‖z.1‖^2+‖z.2‖^2 = 1
def CubicDegree (B C : ℝ) :=
  (∀ z, UnitPair z →
    let a := cubicField B C z
    let p := ‖z.1*z.2‖^2
    ‖a.1‖^2+‖a.2‖^2 = B^2*(1-4*p)+(B+C)^2*p) ∧
  ∃ H : ℝ → (ℂ × ℂ) → ℂ × ℂ, ContinuousOn (Function.uncurry H)
    (Icc 0 1 ×ˢ {z | UnitPair z}) ∧
    ∀ z, UnitPair z → H 0 z = cubicField B C z ∧ H 1 z = z ∧ ∀ t ∈ Icc 0 1, H t z ≠ 0

/-- Jumps through the averaged center, not through a postulated simultaneous
double zero. The leading approximation is relative and uniform in n,m. -/
def CentersLaw (v : Normal) (M : Cylinder) (L : Levels) :=
  ∃ ε > (0 : ℝ), ∃ H : ℕ → ℕ → ℝ, ∀ δ > (0 : ℝ), ∃ j : ℕ, ∀ n m : ℕ,
    j ≤ n+m → (M.toroidal = true ∨ m = 0) →
    let a := Real.sqrt v.a / Real.sqrt ((M.ρ*n)^2+(m : ℝ)^2)
    (∀ s, ∃! h, h ∈ Ioo 0 ε ∧ L h n m s = 0) ∧
    (∀ s, ∀ h ∈ Ioo 0 ε, L h n m s = 0 → |h/a-1| ≤ δ) ∧
    (0 < n → H n m ∈ Ioo 0 ε ∧ |H n m/a-1| ≤ δ ∧
      meanLevel L (H n m) n m = 0 ∧
      ∀ h ∈ Ioo 0 ε, meanLevel L h n m = 0 → h = H n m)

/-- Small zeros as graphs over one compact shape interval. Each ordered
copy is followed separately. The sum defining the high-frequency mean
is smooth even through a coincidence inside the isolated pair. -/
def ShapeCenters (v : Normal) (K : Set ℝ) (L : ℝ → Levels) :=
  ∃ ε > (0 : ℝ), ∃ C > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ j : ℕ, ∀ n m : ℕ, j ≤ n+m →
    let rootAt := fun (F : ℝ → Line) (H : Line) =>
      LocallyLipschitzOn K H ∧
      (∀ ρ ∈ K, H ρ ∈ Ioo 0 ε ∧ F ρ (H ρ) = 0 ∧
        |H ρ * Real.sqrt ((ρ*n)^2+(m : ℝ)^2) / Real.sqrt v.a - 1| ≤ δ ∧
        ∀ h ∈ Ioo 0 ε, F ρ h = 0 → h = H ρ) ∧
      ∀ᵐ ρ ∂volume.restrict K, DifferentiableAt ℝ H ρ ∧
        |logD 1 H ρ / H ρ + (H ρ*ρ*n)^2/v.a| ≤ C*(H ρ)^2
    (∀ s, ∃ H, rootAt (fun ρ h => L ρ h n m s) H) ∧
    (0 < n → ∃ H, rootAt (fun ρ h => meanLevel (L ρ) h n m) H ∧
      ∀ ρ ∈ K, High (H ρ) n →
        ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => meanLevel (L z.1) z.2 n m) (ρ,H ρ))

/-- Choices local to one compact interval. -/
structure ShapeBlock where
  M : ℝ → Cylinder
  L : ℝ → Levels
  ψ : ℝ → Traveling
  good : Set ℝ

def BlockAnalysis (v : Normal) (f : Revolution) (K : Set ℝ) (A : ShapeBlock) :=
  InnerSum v f K A.M ∧
  (∀ ρ ∈ K, TorusModel v f ρ (A.M ρ) ∧ Waves v (A.M ρ) (A.L ρ) (A.ψ ρ) ∧
    CentersLaw v (A.M ρ) (A.L ρ) ∧ OnePair v (A.M ρ) (A.L ρ) (A.ψ ρ) ∧
    (SeparateDegrees v (A.M ρ) → LowMeridian v (A.M ρ) (A.L ρ))) ∧
  TorusExpansion v K A.M A.L A.ψ ∧ ShapeBounds v K A.M A.L A.ψ ∧ ShapeCenters v K A.L ∧
  Full K A.good ∧ ∀ ρ ∈ A.good, SeparateDegrees v (A.M ρ) ∧
    Interaction v (A.M ρ) (A.L ρ) (A.ψ ρ) ∧ LowMeridian v (A.M ρ) (A.L ρ)

structure ShapeSelection where
  K : ℕ → Set ℝ
  blocks : ℕ → ShapeBlock
  good : Set ℝ
  pick : ℝ → ℕ

def ShapeSelection.atShape (A : ShapeSelection) (ρ : ℝ) := A.blocks (A.pick ρ)

/-- T3820–3836. The full set and index choice precede every realization.
No compatibility between distinct compact-interval sums is presumed. -/
def Exhaustion (v : Normal) (f : Revolution) (A : ShapeSelection) :=
  (∀ i, ShapeInterval f.I (A.K i) ∧ BlockAnalysis v f (A.K i) (A.blocks i)) ∧
  (⋃ i, interior (A.K i)) = f.I ∧
  A.good = f.I \ ⋃ i, (A.K i \ (A.blocks i).good) ∧ Full f.I A.good ∧
  ∀ ρ ∈ A.good, ρ ∈ interior (A.K (A.pick ρ)) ∧ ρ ∈ (A.atShape ρ).good

def TorusAnalysis (v : Normal) (f : Revolution) :=
  (∀ K, ShapeInterval f.I K → ∃ A, BlockAnalysis v f K A) ∧
  ∃ A, Exhaustion v f A

end Corner
