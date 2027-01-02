module
public import Resonant.RealShift.Window
public import Resonant.Confinement.Law

@[expose] public noncomputable section
namespace Corner.WaveGram
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open Harmonics Ripple Pencil TransportFlow
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {Z : Peel.Entries} {A : RaySeries.Terms} {e : RaySeries.Shifts} {P : RaySeries.Powers}
  {B D : ℝ → Wave} {Q : Action} {i j n m l : ℕ} {h k C b t a z x : ℝ}
  {f g u w : Wave} {q : Window v M} {X Y : Window v M → Wave}
  {d r : Window v M → ℂ} {I J : Axis} {α β : ℂ}
open Truncated FluxSeries
variable {F G : ℕ → Wave} {U V : ℕ → ℕ → Window v M → ℂ}


lemma mode_bracket (q : Window v M) (f g : Wave) :
    bracket (q.mode f) (q.mode g) = bracket f g := by
  unfold bracket
  congr 1
  funext z x
  simp only [Window.mode,Pi.mul_apply,Meridian.angular,Complex.star_def,map_mul]
  rw [show conj (f z x) * conj (q.spinor x) * (g z x * q.spinor x) =
    conj (f z x) * g z x * (conj (q.spinor x) * q.spinor x) by ring,
    Complex.conj_mul',q.unit]
  simp

lemma symm (hf : rapidWave f) (hg : rapidWave g) : waveNorm (f-g) = waveNorm (g-f) := by
  simpa using Trial.wave_smul (sub_rapid hg hf) (-1)

lemma first (hF : ∀ i, rapidWave (F i)) (hg : rapidWave g) (n : ℕ) (h : ℝ) :
    bracket (Triangular.eval n (h:ℂ) F) g =
      Triangular.eval n (h:ℂ) (fun i => bracket (F i) g) := by
  rw [← Quartic.bracket_conj hg (rapid_eval hF _ _),(bracket_linear hg).eval hF]
  simp only [Triangular.eval,smul_eq_mul,map_sum,map_mul,map_pow,Complex.conj_ofReal,
    Quartic.bracket_conj hg (hF _)]

lemma square (hF : ∀ i, rapidWave (F i)) (n : ℕ) (h : ℝ) :
    bracket (Triangular.eval n (h:ℂ) F) (Triangular.eval n (h:ℂ) F) =
      Triangular.eval n (h:ℂ) (Triangular.diagonal (fun i j => bracket (F i) (F j))) +
      (h:ℂ)^n * Triangular.high n (h:ℂ) (fun i j => bracket (F i) (F j)) := by
  rw [first hF (rapid_eval hF _ _),← smul_eq_mul,← Triangular.compose]
  simp only [(bracket_linear (hF _)).eval hF]

lemma overlap (H : Development v M S Z A e) (n : ℕ) (q : Window v M) :
    (bracket (q.mode (ground v)) (FluxSeries.wave A n q)).im = 0 := by
  rw [FluxSeries.wave,mode_bracket,partialWave,(bracket_linear (ground_ok H.calibrated)).eval
    (F := fun i => A i q.k) (fun i => (H.series.amp i).rapid _)]
  simp [Triangular.eval,← Complex.ofReal_pow,H.series.overlap]


end Corner.WaveGram
