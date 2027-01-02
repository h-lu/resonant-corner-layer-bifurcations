module
public import Resonant.WaveBounds.Actual

@[expose] public noncomputable section
namespace Corner.WaveBounds
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Words
open Away GraphBounds
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {c C h t k a b z x : ℝ} {i j n m l : ℕ} {σ : Bool} {α β : ℂ}
  {f g u w e d : Wave} {s r : List Letter} {D : Letter}
  {A : RaySeries.Terms} {d₁ : Data 2} {D₁ : Set (Corner.E 2)}
  {ι : Type} {R : Regime ι} {F G : ι → Wave} {X : ι → ℂ} {N : ι → ℕ}
variable {q : Point v M S L ψ c C}
open Ripple Harmonics
variable {Z Y : Window v M → Wave} {B : ℝ → Wave} {p : Window v M}


def bendWave (p : Window v M) (f : Wave) := f * angular (phase ∘ p.bend)

lemma bend_rapid (hb : Envelope.Smooth (betaZero v M)) (p : Window v M) (hf : rapidWave f) :
    rapidWave (bendWave p f) := by
  exact Ripple.tint hf ⟨Orbit.phase_smooth.comp (p.regular hb).1,
    fun x => congrArg phase ((p.regular hb).2 x)⟩

lemma bend_z (p : Window v M) (hf : rapidWave f) :
    dz (bendWave p f) = bendWave p (dz f) :=
  funext fun z => funext fun x => ((has_dz hf z x).mul_const (phase (p.bend x))).deriv

lemma bend_x (hb : Envelope.Smooth (betaZero v M)) (p : Window v M) (hf : rapidWave f) :
    dx (bendWave p f) = bendWave p (p.slow f) := by
  funext z x
  have he := ((Orbit.phase_smooth.comp (p.regular hb).1).differentiable (by simp) x).hasDerivAt
  rw [Carrier.spin_deriv (p.regular hb).1,p.gradient hb] at he
  refine ((has_dx hf z x).mul he).deriv.trans ?_
  simp only [bendWave,Window.slow,Pi.mul_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    angular,Function.comp_apply,Complex.ofReal_mul]
  ring

lemma bend_moment (p : Window v M) (f : Wave) :
    gen .phase (bendWave p f) = bendWave p (gen .phase f) := by
  rw [gen,bendWave,bendWave,gen,smul_mul_assoc,mul_assoc]

lemma moments (hf : FiniteWaves F) :
    FiniteWaves (fun i => gen .phase (F i)) := by
  induction hf with
  | fixed h => exact .fixed (gen_rapid .phase h)
  | add h g i j =>
    simp_rw [gen_add .phase (h.rapid _) (g.rapid _)]
    exact i.add j
  | scale h g i =>
    simp_rw [gen_mul .phase (g.rapid _)]
    exact .scale h i

lemma slow_run (hv : Calibrated v) (hm : ModelSmooth M) (hb : Envelope.Smooth (betaZero v M))
    (hf : FiniteWaves Z) (s : List Letter) :
    ∃ Y, FiniteWaves Y ∧ ∀ p : Window v M, run s (bendWave p (Z p)) = bendWave p (Y p) := by
  induction s with
  | nil => exact ⟨Z,hf,fun _ => rfl⟩
  | cons d s ih =>
    obtain ⟨Y,hy,he⟩ := ih
    simp only [run,he]
    cases d with
    | vertical => exact ⟨_,hy.normal,fun p => bend_z p (hy.rapid p)⟩
    | angle => exact ⟨_,slowed hv hm hb hy,fun p => bend_x hb p (hy.rapid p)⟩
    | phase => exact ⟨_,moments hy,fun p => bend_moment p _⟩


end Corner.WaveBounds
