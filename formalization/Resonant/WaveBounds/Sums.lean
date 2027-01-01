module
public import Resonant.WaveBounds.Coefficient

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


lemma word_zero (s : List Letter) : run s 0 = 0 := by
  simpa using run_mul s zero_rapid 0

lemma UniformWords.zero (ι : Type) : UniformWords (fun _ : ι => 0) :=
  fun s => ⟨1,one_pos,fun _ => by simp [word_zero,waveNorm,bracket,cylInt]⟩

lemma UniformWords.add (hf : UniformWords F) (hg : UniformWords G)
    (hr : ∀ i, rapidWave (F i)) (hs : ∀ i, rapidWave (G i)) :
    UniformWords (fun i => F i + G i) := by
  intro s
  obtain ⟨C,hC,h⟩ := hf s
  obtain ⟨D,hD,g⟩ := hg s
  refine ⟨C+D,by positivity,fun i => ?_⟩
  simp only [run_add s (hr i) (hs i)]
  exact (Trial.wave_add (Words.rapid s (hr i)) (Words.rapid s (hs i))).trans (add_le_add (h i) (g i))

lemma UniformWords.mul (hf : UniformWords F) (hr : ∀ i, rapidWave (F i)) (hx : ∀ i, ‖X i‖ ≤ 1) :
    UniformWords (fun i => X i • F i) := by
  intro s
  obtain ⟨C,hC,h⟩ := hf s
  refine ⟨C,hC,fun i => ?_⟩
  simp only [run_mul s (hr i),Trial.wave_smul (Words.rapid s (hr i))]
  exact (mul_le_of_le_one_left (Quartic.wave_nonneg _) (hx i)).trans (h i)

def trunc (A : RaySeries.Terms) (j : ℕ) (q : Point v M S L ψ c C) :=
  Triangular.eval j (q.h:ℂ) (fun i => coefficient v M A i q.momentum)

lemma trunc_rapid (H : WaveGram.Approximation v M S L ψ c C A) (j : ℕ)
    (q : Point v M S L ψ c C) : rapidWave (trunc A j q) :=
  sum_rapid (Finset.range j) (fun i _ =>
    smul_rapid (coefficient_rapid H.beta (H.amplitude i) q.momentum) ((q.h:ℂ)^i))

lemma trunc_more (A : RaySeries.Terms) (j : ℕ) (q : Point v M S L ψ c C) :
    trunc A (j+1) q = trunc A j q + (q.h:ℂ)^j • coefficient v M A j q.momentum :=
  Finset.sum_range_succ _ j

lemma trunc_bound (hv : Calibrated v) (hm : ModelSmooth M)
    (H : WaveGram.Approximation v M S L ψ c C A) (j : ℕ) :
    UniformWords (fun q : Point v M S L ψ c C => trunc A j q) := by
  induction j with
  | zero => simpa only [trunc,Triangular.eval,Finset.range_zero,Finset.sum_empty] using
      UniformWords.zero (Point v M S L ψ c C)
  | succ j ih =>
    simp only [trunc_more]
    have ha := H.amplitude j
    refine ih.add ((coefficients hv hm H.beta ha S L ψ c C).mul
      (fun q => coefficient_rapid H.beta ha q.momentum) ?_) (trunc_rapid H j)
      (fun q => smul_rapid (coefficient_rapid H.beta ha _) _)
    intro q
    rw [norm_pow,Complex.norm_real,Real.norm_of_nonneg q.band.valid.hp.le]
    exact pow_le_one₀ q.band.valid.hp.le q.band.size

lemma demod_poly (A : RaySeries.Terms) (j : ℕ) (q : Point v M S L ψ c C) :
    demodulate q.n (WaveGram.polynomial v M A j q.h q.n) = trunc A (j+2) q := by
  let w : Wave := angular (phase ∘ Compass.angles v M q.h q.n 0)
  have he : trunc A (j+2) q =
      Triangular.eval (j+2) (q.h:ℂ) (fun i => A i q.momentum) * w := by
    rw [trunc,Triangular.eval,Triangular.eval,Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => (smul_mul_assoc ..).symm
  rw [he]
  funext z x
  simp only [WaveGram.polynomial,demodulate,w,Point.momentum,Pi.mul_apply,angular,
    Function.comp_apply,phase,Complex.ofReal_neg,mul_neg,Complex.exp_neg]
  field_simp


end Corner.WaveBounds
