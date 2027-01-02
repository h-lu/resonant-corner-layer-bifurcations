module
public import Resonant.TubeJets.Matrix
public import Resonant.WaveGram.Plane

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


structure Tame (R : Regime ι) (F : ι → Wave) : Prop where
  rapid : ∀ y, rapidWave (F y)
  growth : ∀ s, Growth R (fun i => waveNorm (run s (F i)))

lemma Tame.base (hf : Tame R F) : Growth R (fun i => waveNorm (F i)) := hf.growth []

lemma Tame.add (hf : Tame R F) (hg : Tame R G) : Tame R (fun i => F i + G i) := by
  refine ⟨fun i => add_rapid (hf.rapid i) (hg.rapid i),fun s => ?_⟩
  apply grow_le ((hf.growth s).add (hg.growth s) R.scale)
    (Eventually.of_forall fun _ => Quartic.wave_nonneg _)
  exact Eventually.of_forall fun i => by
    rw [run_add s (hf.rapid i) (hg.rapid i)]
    exact Trial.wave_add (Words.rapid s (hf.rapid i)) (Words.rapid s (hg.rapid i))

lemma Tame.mul (hf : Tame R F) (hx : Cost R false X) :
    Tame R (fun i => X i • F i) := by
  refine ⟨fun i => smul_rapid (hf.rapid i) _,fun s => ?_⟩
  have he : Growth R (fun i => ‖X i‖) := hx
  apply grow_le (he.mul (hf.growth s) R.scale) (Eventually.of_forall fun _ => Quartic.wave_nonneg _)
  exact Eventually.of_forall fun i => by
    rw [run_mul s (hf.rapid i),Trial.wave_smul (Words.rapid s (hf.rapid i))]

lemma Tame.step (hf : Tame R F) (D : Letter) :
    Tame R (fun i => gen D (F i)) := by
  refine ⟨fun i => gen_rapid D (hf.rapid i),fun s => ?_⟩
  simpa only [Words.append,run] using hf.growth (s++[D])

lemma Tame.sub (hf : Tame R F) (hg : Tame R G) : Tame R (fun i => F i - G i) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using hf.add (hg.mul (Cost.const R (-1:ℂ)))

lemma Tame.congr (hf : Tame R F) (he : ∀ i, G i = F i) : Tame R G := funext he ▸ hf


end Corner.WaveBounds
