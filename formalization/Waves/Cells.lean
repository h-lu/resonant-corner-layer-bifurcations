module
public import Waves.Analysis

/-!
# Matched elliptic cells, Sections 1–6

The independent variables in a field are (normal s, tangential z). The data
record contains functions and numbers only. All constraints on these data,
including existence, exhaustion and spectral counts, are conclusions.
-/

@[expose] public noncomputable section
namespace Tangential
open MeasureTheory Filter Set
open scoped Topology ContDiff

def Matched (U : Field) :=
  ContDiff ℝ 2 U ∧ (∀ x, -lap U x + U x ^ 2 = x.1 ^ 2) ∧
  BoundedField (fun x => U x - |x.1|)

def MatchedLine (V : Line) :=
  ContDiff ℝ 2 V ∧ (∀ s, -deriv (deriv V) s + V s ^ 2 = s^2) ∧
  ∃ B : ℝ, ∀ s, |V s - (|s|)| ≤ B

def DeficitPDE (V : Line) (W : Field) :=
  ContDiff ℝ 2 W ∧ ∀ x, -lap W x + 2 * V x.1 * W x = W x ^ 2

def PositiveCell (V : Line) (W : Field) :=
  DeficitPDE V W ∧ BoundedField W ∧ ∀ x, 0 < W x

def NormalShape (W : Field) :=
  (∀ x, 0 < W x) ∧ (∀ s z, W (-s,z) = W (s,z)) ∧
    ∀ s z, 0 < s → dx W (s,z) < 0

def Centered (W : Field) := ∃ s, ∀ x, W x ≤ W (s,0)
def EvenZ (W : Field) := ∀ s z, W (s,-z) = W (s,z)
def Decays (W : Field) :=
  ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ x, R ≤ mag x → |W x| < ε

/-- Definition 3.1. Finite energy is genuine integrability on the plane. -/
def Pulse (V : Line) (W : Field) :=
  PositiveCell V W ∧ Integrable (fun x => dx W x ^ 2 + dy W x ^ 2 + 2 * V x.1 * W x ^ 2)

def Wave (V : Line) (W : Field) (L : ℝ) :=
  PositiveCell V W ∧ 0 < L ∧ Period W L ∧ EvenZ W ∧
    ∀ s : ℝ, ∀ z ∈ Ioo 0 (L/2), dy W (s,z) < 0

def LineMode (V : Line) (a : ℝ) (v : Line) :=
  ContDiff ℝ 2 v ∧ MemLp v 2 ∧ 0 < (∫ s, v s ^ 2) ∧
    ∀ s, -deriv (deriv v) s + 2 * V s * v s = a * v s

/-- Discrete simple spectrum, complete in real L². Eigenvalues start at 1. -/
def LineSpectrum (V : Line) (first : ℝ) (φ : Line) :=
  ∃ (l : ℕ → ℝ) (e : ℕ → Line), StrictMonoOn l (Ici 1) ∧
    Tendsto l atTop atTop ∧ l 1 = first ∧ 0 < l 2 ∧ e 1 = φ ∧
    (∀ s, 0 < φ s) ∧
    (∀ i : ℕ, 1 ≤ i → LineMode V (l i) (e i) ∧ (∫ s, e i s ^ 2) = 1) ∧
    (∀ a v, LineMode V a v → ∃ i : ℕ, 1 ≤ i ∧ a = l i ∧ ∃ c : ℝ, v = c • e i) ∧
    ∀ f : Line, MemLp f 2 → (∀ i : ℕ, 1 ≤ i → (∫ s, f s * e i s) = 0) →
      f =ᵐ[volume] 0

structure Cells where
  upper : Line
  lower : Line
  a : ℝ
  μ : ℝ
  φ : Line
  φplus : Line
  Q : Field
  W : ℝ → Field
  B₂ : ℝ
  L : Line
  k : Line

namespace Cells
variable (c : Cells)
def w₀ := c.upper - c.lower
def v₀ := 2 * c.upper 0
def kStar := Real.sqrt c.a
def LStar := tau / c.kStar
def U (W : Field) := liftLine c.upper - W

def Lines :=
  MatchedLine c.upper ∧ MatchedLine c.lower ∧
  (∀ V, MatchedLine V ↔ V = c.upper ∨ V = c.lower) ∧
  ContDiff ℝ ∞ c.upper ∧ ContDiff ℝ ∞ c.lower ∧
  (∀ s, |s| < c.upper s ∧ c.lower s < c.upper s ∧ c.upper (-s) = c.upper s ∧
    c.lower (-s) = c.lower s) ∧ c.lower 0 < 0 ∧
  (∀ s : ℝ, 0 < s → 0 < deriv c.upper s ∧ 0 < deriv c.lower s) ∧
  (∀ w : Line, PositiveCell c.upper (liftLine w) ↔ w = c.w₀) ∧
  0 < c.a ∧ 0 < c.μ ∧ LineSpectrum c.lower (-c.a) c.φ ∧
  LineSpectrum c.upper (c.μ^2) c.φplus

def Reduction :=
  (∀ W, Matched (c.U W) ↔ W = 0 ∨ PositiveCell c.upper W) ∧
  (∀ W, PositiveCell c.upper W → NormalShape W ∧ ContDiff ℝ ∞ W) ∧
  ∀ B b : ℝ, 0 < B → 0 < b → ∀ i j : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ W, PositiveCell c.upper W → Uniform univ W B →
    ∀ x, |mixed W i j x| ≤ C * Real.exp (-b * |x.1|)

def AmplitudeBound :=
  0 < c.B₂ ∧
  (∀ W, PositiveCell c.upper W → c.v₀ ≤ supAbs univ W ∧ supAbs univ W ≤ c.B₂) ∧
  (∀ t U, Allowed t U → Matched U →
    ((∀ v, CellForm t v → 0 ≤ cellQ t U v) ↔ U = liftLine c.upper)) ∧
  ∀ T : ℝ, 0 < T → 2*c.B₂ - c.v₀ < (tau/T)^2 →
    ∀ U, Matched U → Period U T → ¬ Varies U

def PulseStatement :=
  (∀ W, Pulse c.upper W ↔ PositiveCell c.upper W ∧ Decays W) ∧
  (∀ W, Pulse c.upper W ∧ Centered W ↔ W = c.Q) ∧
  EvenZ c.Q ∧ (∀ s z : ℝ, 0 < z → dy c.Q (s,z) < 0) ∧
  IndexKernel none (c.U c.Q) c.Q 1 ∧
  ∀ W, Pulse c.upper W → Translate W c.Q ∧ IndexKernel none (c.U W) W 1

def WaveStatement :=
  (∀ L : ℝ, c.LStar < L → Wave c.upper (c.W L) L ∧ Centered (c.W L) ∧
    Least (c.W L) L ∧
    (∀ W, PositiveCell c.upper W → Centered W → Least W L → W = c.W L) ∧
    (∀ a b, shift (c.W L) a = shift (c.W L) b ↔ SameAngle L a b)) ∧
  (∀ W L, Wave c.upper W L → c.LStar < L ∧ W = c.W L) ∧
  ∀ W L, PositiveCell c.upper W → Least W L →
    c.LStar < L ∧ Translate W (c.W L) ∧ InfiniteIndex (c.U W) ∧ ¬ MemLp (dy W) 2

def Exhaustion :=
  ∀ U : Field, Matched U ↔ U = liftLine c.upper ∨ U = liftLine c.lower ∨
    Translate (liftLine c.upper - U) c.Q ∨
    ∃ L : ℝ, c.LStar < L ∧ Translate (liftLine c.upper - U) (c.W L)

def Cylinders :=
  ∀ T : ℝ, 0 < T →
    (∀ W, (Matched (c.U W) ∧ Period W T ∧ Varies W) ↔
       ∃ n : ℕ, 1 ≤ n ∧ (n : ℝ) < T / c.LStar ∧ Translate W (c.W (T/n))) ∧
    ∀ n : ℕ, 1 ≤ n → (n : ℝ) < T / c.LStar →
      ∀ W, Translate W (c.W (T/n)) → Least W (T/n) ∧
        IndexKernel (some T) (c.U W) W (2*n-1)

def LineCounts :=
  (∀ t v, CellForm t v → 0 < cellMass t v →
    c.μ^2 * cellMass t v ≤ cellQ t (liftLine c.upper) v) ∧
  (∀ t, Allowed t (liftLine c.upper) →
    Count ℝ (Negative t (liftLine c.upper)) 0 ∧
    Count ℝ (fun v => CellKernel t (liftLine c.upper) v ∧ v ≠ 0) 0) ∧
  InfiniteIndex (liftLine c.lower) ∧
  ∀ T : ℝ, 0 < T →
    let E := fun j : ℤ => -c.a + (tau * j / T)^2
    let Uminus := liftLine c.lower
    let Qminus := cellQ (some T) Uminus
    (∀ a : ℝ, a ≤ 0 → ∃ d : ℕ, Exactly {j | E j < a} d ∧
      Count ℝ (Below (CellForm (some T)) (cellMass (some T)) Qminus a) d ∧
      ∃ m : ℕ, Exactly {j | E j = a} m ∧ Count ℝ
        (fun v => CellKernel (some T) (fun x => Uminus x - a/2) v ∧ v ≠ 0) m) ∧
    (∀ n : ℕ, 1 ≤ n → T = n * c.LStar →
      Count ℝ (fun v => CellKernel (some T) Uminus v ∧ v ≠ 0) 2 ∧
      ¬ ∃ W, Wave c.upper W (T/n))

def Planar :=
  c.Lines ∧ c.Reduction ∧ c.AmplitudeBound ∧ c.PulseStatement ∧
  c.WaveStatement ∧ c.Exhaustion ∧ c.Cylinders ∧ c.LineCounts

def stress (W : Field) (z : ℝ) :=
  ∫ s : ℝ, dx W (s,z)^2/2 - dy W (s,z)^2/2 +
    c.upper s * W (s,z)^2 - W (s,z)^3/3
def HStar := c.stress (liftLine c.w₀) 0
def WH (H : ℝ) := c.W (c.L H)
def flux (L : ℝ) := sqMass (slab L) (dy (c.W L)) / tau
def jMax := sqMass univ (dy c.Q) / tau
def j (H : ℝ) := if H = 0 then c.jMax else if H = c.HStar then 0 else c.flux (c.L H)
def F (j : ℝ) : Field :=
  if j = 0 then liftLine c.w₀ else fun x => c.W (tau / c.k j) (x.1,x.2 / c.k j)
def angleProfile (family : ℝ → Field) (H : ℝ) : Field :=
  fun x => family H (x.1,x.2*c.L H/tau)
def lengthStress (L : ℝ) := c.stress (c.W L) 0

end Cells

/-- Real analyticity into the graph space H² ∩ {v | s v ∈ L²} on a fixed angle.
The seven entries represent v, its first and second derivatives, and s v. -/
def graphData (f : Field) : Fin 7 → Field :=
  ![f, dx f, dy f, dx (dx f), dx (dy f), dy (dy f), fun x => x.1 * f x]
abbrev AngleL2 := Lp ℝ 2 (volume.restrict (slab tau))
def AnalyticProfiles (p : ℝ → Field) (S : Set ℝ) :=
  ∃ e : ℝ → Fin 7 → AngleL2, AnalyticOnNhd ℝ e S ∧ ∀ t ∈ S,
    ContDiff ℝ 2 (p t) ∧ Period (p t) tau ∧
    ∀ i, (e t i : Pt → ℝ) =ᵐ[volume.restrict (slab tau)] graphData (p t) i

namespace Cells
variable (c : Cells)
/-- Theorem 4.3 uses a profile indexed by stress independently of the period.
It does not need global injectivity of the period as input. -/
def ByStress (family : ℝ → Field) :=
  0 < c.HStar ∧ c.HStar = (∫ s, c.w₀ s ^ 3) / 6 ∧
  (∀ W, PositiveCell c.upper W → ∀ z, c.stress W z = c.stress W 0) ∧
  (∀ W, Pulse c.upper W → c.stress W 0 = 0) ∧
  (∀ H ∈ Ioo 0 c.HStar, Wave c.upper (family H) (c.L H) ∧
    Least (family H) (c.L H) ∧ c.stress (family H) 0 = H ∧
    ∀ W L, Wave c.upper W L → c.stress W 0 = H → W = family H ∧ L = c.L H) ∧
  (∀ W L, Wave c.upper W L → ∃ H ∈ Ioo 0 c.HStar, W = family H ∧ L = c.L H) ∧
  AnalyticOnNhd ℝ c.L (Ioo 0 c.HStar) ∧ AnalyticProfiles (c.angleProfile family) (Ioo 0 c.HStar) ∧
  Tendsto c.L (𝓝[>] 0) atTop ∧ Tendsto c.L (𝓝[<] c.HStar) (𝓝 c.LStar) ∧
  (∀ L ∈ Ioi c.LStar, ∃ W, Wave c.upper W L) ∧
  (∀ W, Pulse c.upper W ∧ Centered W ↔ W = c.Q) ∧
  (∃ A b R : ℝ, 0 < A ∧ 0 < b ∧ c.LStar < R ∧ ∀ L : ℝ, R ≤ L →
    (∃! W, Wave c.upper W L) ∧ ∀ W, Wave c.upper W L →
      ∀ s z : ℝ, |z| ≤ L/2 → |W (s,z) - c.Q (s,z)| ≤ A * Real.exp (-b*L)) ∧
  (∀ᶠ H in 𝓝[>] (0 : ℝ), deriv c.L H < 0) ∧
  (∀ᶠ H in 𝓝[<] c.HStar, deriv c.L H < 0)

def StressFamily := c.ByStress c.WH

def FrequencyLaw :=
  BijOn c.L (Ioo 0 c.HStar) (Ioi c.LStar) ∧
  AnalyticOnNhd ℝ c.lengthStress (Ioi c.LStar) ∧
  (∀ L ∈ Ioi c.LStar, c.L (c.lengthStress L) = L) ∧
  (∀ H ∈ Ioo 0 c.HStar, deriv c.L H < 0 ∧
    HasDerivAt c.j (-c.L H / tau) H ∧ c.k (c.j H) = tau / c.L H) ∧
  0 < c.jMax ∧ ContinuousOn c.j (Icc 0 c.HStar) ∧
  StrictAntiOn c.j (Icc 0 c.HStar) ∧ BijOn c.j (Icc 0 c.HStar) (Icc 0 c.jMax) ∧
  StrictMonoOn c.flux (Ioi c.LStar) ∧ BijOn c.flux (Ioi c.LStar) (Ioo 0 c.jMax) ∧
  c.k 0 = c.kStar ∧ c.k c.jMax = 0 ∧ ContinuousOn c.k (Icc 0 c.jMax) ∧
  AnalyticOnNhd ℝ c.k (Ico 0 c.jMax) ∧
  (∃ b : ℝ, 0 < b ∧ ∀ j ∈ Ico 0 c.jMax, deriv c.k j ≤ -b) ∧
  (∀ j ∈ Ioo 0 c.jMax, 0 < c.k j ∧ Period (c.F j) tau ∧
    c.flux (tau / c.k j) = j ∧
    ∀ x, -dx (dx (c.F j)) x - c.k j ^ 2 * dy (dy (c.F j)) x +
      2*c.upper x.1*c.F j x = c.F j x ^ 2) ∧
  ∃ p : ℝ → Field, AnalyticProfiles p (Ico 0 (Real.sqrt c.jMax)) ∧
    ∀ a ∈ Ico 0 (Real.sqrt c.jMax), p a = c.F (a^2)

end Cells
end Tangential
