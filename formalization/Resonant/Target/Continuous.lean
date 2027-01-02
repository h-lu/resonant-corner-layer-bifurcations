module
public import Resonant.Target.Integral

@[expose] public noncomputable section
namespace Corner.Target
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 400000
open Control Prescription
variable {F G M S : Controls → Line} {I J : Set ℝ} {r u : Controls}
  {C K D a b c x y t ε η ξ δ ν h L q : ℝ} {H : ℕ → ℝ} {z : Code}
  {N i n k j : ℕ} {p : Pulses N} {d : Data N} {Ξ : ℕ → Controls → ScalarChart N}
  {d₀ J₂ pwr γ T₀ : ℝ} {hh : Down p.H}

lemma evaluation.sample (hm : evaluation M I) {f : Code → ℝ} (hf : Continuous f)
    (he : ∀ z, f z ∈ I) :
    ContinuousOn (fun z : Code × Controls => M z.2 (f z.1)) Inputs :=
  ContinuousOn.comp hm (continuous_snd.prodMk (hf.comp continuous_fst)).continuousOn
    (fun z hz => ⟨hz.2,he z.1⟩)

structure DataContinuous (d : Data N) (χ : Controls → ScalarChart N) (h : ℝ) : Prop where
  mass : ContinuousOn (fun r => (χ r).M₃ d 0) Pulse.cubeSet
  nonzero : ∀ r, Box r → (χ r).M₃ d 0 ≠ 0
  value : evaluation (fun r => (χ r).m) (Icc (-h) h)
  slope : evaluation (fun r => deriv (χ r).m) (Icc (-h) h)
  scale : evaluation (fun r => (χ r).s) (Icc (-h) h)
  speed : evaluation (fun r => deriv (χ r).s) (Icc (-h) h)

lemma continuous (hh : Down p.H) (he : 0 < ε) (hr : 2*(ε*p.nu i) < h)
    (hc : DataContinuous d (Ξ i) h) (a : ℝ) :
    ContinuousOn (Function.uncurry (targetMap p d Ξ a ε i)) Inputs := by
  let δ := ε*p.nu i
  have hp := mul_pos he (Slope.positive hh i)
  have hw (z : Code) : Schedule h (center z i) (kind z i) δ :=
    ⟨Pulse.center_abs ..,Pulse.kind_abs ..,hp,hr⟩
  have h₀ := (center_cont i).mul (continuous_const (y := δ))
  have h₁ := hc.value.sample (h₀.add (width_cont δ i)) (fun z => abs_le.mp (hw z).right.le)
  have h₂ := hc.value.sample (h₀.sub (width_cont δ i)) (fun z => abs_le.mp (hw z).left.le)
  have h₃ := hc.scale.sample h₀ (fun z => abs_le.mp (hw z).center_lt.le)
  have h₄ := hc.speed.sample h₀ (fun z => abs_le.mp (hw z).center_lt.le)
  have h₅ := average_cont (M := fun r => (Ξ i r).m) hp hr i hc.slope
  have h₆ : ContinuousOn (fun z : Code × Controls => target a (kind z.1 i) δ) Inputs :=
    (continuous_const.mul (((kind_cont i).comp continuous_fst).min continuous_const)).continuousOn
  have hd : ContinuousOn (fun z : Code × Controls => p.S i * (Ξ i z.2).M₃ d 0) Inputs :=
    continuousOn_const.mul (hc.mass.comp continuous_snd.continuousOn (fun _ hz => hz.2))
  exact ((((h₁.add h₂).div_const 2).sub (h₆.mul h₃)).div hd
    (fun _ hz => mul_ne_zero (PulsePrep.positive_S hh i).ne' (hc.nonzero _ hz.2))).prodMk
    ((h₅.sub (h₆.mul h₄)).div_const (p.nu i))

lemma eventual_continuity (hh : Down p.H) (he : 0 < ε)
    (hc : ∀ᶠ i in atTop, DataContinuous d (Ξ i) (p.H i^q)) (a : ℝ) :
    ∀ᶠ i in atTop, ContinuousOn (Function.uncurry (targetMap p d Ξ a ε i)) Inputs := by
  filter_upwards [hc,fits hh ε q] with i hi ht
  exact continuous hh he (by linarith only [ht,mul_pos he (Slope.positive hh i)]) hi a


end Corner.Target
