module
public import Resonant.WaveBounds.Slow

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


def coefficient (v : Normal) (M : Cylinder) (A : RaySeries.Terms) (l : ℕ) (k : ℝ) :=
  A l k * angular (phase ∘ Envelope.profile v M 1 k)

lemma bend_eq (A : RaySeries.Terms) (l : ℕ) (q : Point v M S L ψ c C) :
    coefficient v M A l q.momentum = bendWave q.window (A l q.window.k) := rfl

lemma coefficient_rapid (hb : Envelope.Smooth (betaZero v M))
    (ha : Amplitude (A l)) (k : ℝ) : rapidWave (coefficient v M A l k) := by
  have hp := Envelope.profile_reg hb 1 k
  exact Ripple.tint (ha.rapid k) ⟨Orbit.phase_smooth.comp hp.1,
    fun x => congrArg phase (hp.2 x)⟩

lemma coefficient_regular (hm : ModelSmooth M) (hb : Envelope.Smooth (betaZero v M))
    (ha : Amplitude (A l)) (hk : 0 < k) (z x : ℝ) :
    ContDiffAt ℝ ∞ (fun w : ℝ × ℝ × ℝ => coefficient v M A l w.1 w.2.1 w.2.2) (k,z,x) := by
  refine (ha.regular hk z x).mul (Orbit.phase_smooth.contDiffAt.comp _
    (f := fun w : ℝ × ℝ × ℝ => Envelope.profile v M 1 w.1 w.2.2) ?_)
  have he : ContDiffAt ℝ ∞ (fun w : ℝ × ℝ × ℝ => w.2.2) (k,z,x) :=
    contDiffAt_snd.comp _ contDiffAt_snd
  exact (contDiffAt_const.mul ((Envelope.primitive_reg hb).1.contDiffAt.comp _ he)).div
    (contDiffAt_const.mul contDiffAt_fst) (mul_pos (mul_pos (by norm_num) hm.1) hk).ne'

lemma leading (ha : A 0 = fun _ => Ripple.ground v) (M : Cylinder) (h : ℝ) (n m : ℕ) :
    coefficient v M A 0 (meridianK M h n) = LeadingWave v (Compass.angles v M h n m) := by
  funext z x
  rw [coefficient,ha]
  exact mul_comm _ _

lemma wave_limit (hf : FiniteWaves F) : ∃ C > 0, ∀ i, waveNorm (F i) ≤ C := by
  induction hf with
  | @fixed f h =>
    exact ⟨waveNorm f + 1,add_pos_of_nonneg_of_pos (Quartic.wave_nonneg _) one_pos,
      fun _ => le_add_of_nonneg_right zero_le_one⟩
  | add h g i j =>
    obtain ⟨C,hc,h₁⟩ := i
    obtain ⟨D,hd,h₂⟩ := j
    exact ⟨C+D,by positivity,fun i => (Trial.wave_add (h.rapid i) (g.rapid i)).trans
      (add_le_add (h₁ i) (h₂ i))⟩
  | @scale d G h g i =>
    obtain ⟨C,hc,h₁⟩ := h
    obtain ⟨D,hd,h₂⟩ := i
    refine ⟨C*D,by positivity,fun i => ?_⟩
    rw [Trial.wave_smul (g.rapid i)]
    exact mul_le_mul (h₁ i) (h₂ i) (Quartic.wave_nonneg _) hc.le

lemma bend_limit (hb : Envelope.Smooth (betaZero v M)) (hf : FiniteWaves Z) :
    ∃ C > 0, ∀ p, waveNorm (bendWave p (Z p)) ≤ C := by
  obtain ⟨C,hC,he⟩ := wave_limit hf
  refine ⟨C,hC,fun p => ?_⟩
  refine (Carrier.monotone_norm (c := 1) (bend_rapid hb p (hf.rapid p)) (hf.rapid p)
    (fun z x => ?_)).trans ((one_mul _).le.trans (he p))
  simp [bendWave,angular,Orbit.phase_norm]

def UniformWords (F : ι → Wave) :=
  ∀ s, ∃ C > 0, ∀ i, waveNorm (run s (F i)) ≤ C

lemma coefficients (hv : Calibrated v) (hm : ModelSmooth M) (hb : Envelope.Smooth (betaZero v M))
    (ha : Amplitude (A l)) (S : Scale) (L : Levels) (ψ : Traveling) (c C : ℝ) :
    UniformWords (fun q : Point v M S L ψ c C => coefficient v M A l q.momentum) := by
  intro s
  have hh := ha.finite (p := Window.k (v := v) (M := M)) (Passage.pos_low hv.2.2.2.2.1)
    (b := Passage.high v) Window.band
  obtain ⟨Y,hy,he⟩ := slow_run hv hm hb hh s
  obtain ⟨B,hB,ht⟩ := bend_limit hb hy
  exact ⟨B,hB,fun q => by simpa only [bend_eq,he] using ht q.window⟩


end Corner.WaveBounds
