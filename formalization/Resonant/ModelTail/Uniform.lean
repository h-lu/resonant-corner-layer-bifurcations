module
public import Resonant.ModelTail.Solution
public import Resonant.SupWave.Split

@[expose] public noncomputable section
namespace Corner.ModelTail
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {F G : Line} {a b C h z x t k : ℝ} {i j n m l : ℕ} {α β : ℂ}
  {f g u w : Wave} {p q : Plane} {I J : Axis}
open Words
variable {d e : Letter} {s r : List Letter} {P Q : Strip.Field}
variable {y y' : H} {c : ℝ} {T U : Words.Pairing}
open Away
variable {ι : Type} {R : Regime ι} {A D : ι → Words.Pairing}
  {B K : ι → ℝ} {Y W : ι → Wave} {χ : ι → ℂ} {E : ι → Strip.Field}
variable {H₁ H₂ : ι → Wave → ℂ}
variable {δ : ℝ}
open GraphBounds
variable {H₀ : Wave → ℝ} {Z₁ : ι → Wave}


lemma majorant (hk : SupWave.Majorant H₀) (hy : Jets R Y) :
    Growth R (fun i => H₀ (Y i)) := by
  induction hk with
  | word s => exact hy.growth s
  | add _ _ i j => exact i.add j R.scale
  | scale h _ i => exact (Variation.Growth.const h).mul i R.scale

lemma Jets.uniform (hy : Jets R Y) :
    ∃ K, Growth R K ∧ ∀ᶠ i in R.l, ∀ z x, ‖Y i z x‖ ≤ K i := by
  obtain ⟨H,hk,he⟩ := SupWave.valuation
  exact ⟨_,majorant hk hy,hy.rapid.mono fun i hi => he hi⟩

lemma Jets.sobolev (hy : Jets R Y) (n j : ℕ) :
    ∃ K, Growth R K ∧ ∀ᶠ i in R.l, WaveError (Y i) n j (K i) := by
  obtain ⟨H,hk,he⟩ := SupWave.sobolev n j
  exact ⟨_,majorant hk hy,hy.rapid.mono fun i hi => he hi⟩

lemma Jets.base (hy : Jets R Y) : Growth R (fun i => waveNorm (Y i)) := hy.growth []

lemma Jets.cost (hy : Jets R Y) (s : List Letter) :
    Cost R false (fun i => waveNorm (run s (Y i))) :=
  Cost.of_le (show Rate R false _ from hy.growth s)
    (Eventually.of_forall fun _ => (Real.norm_of_nonneg (Quartic.wave_nonneg _)).le)

lemma wave_mono (hf : rapidWave f) (hg : rapidWave g)
    (he : ∀ z x, ‖f z x‖ ≤ C * ‖g z x‖) :
    waveNorm f ≤ C * waveNorm g := by
  have hi := read (Meridian.mem hf)
  have hj := read (Meridian.mem hg)
  have hh : ‖rep f‖ ≤ C * ‖rep g‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hi,hj] with p h₁ h₂
    rw [h₁,h₂]
    exact he p.1 p.2
  rw [hi.normalized,hj.normalized,← mul_div_assoc]
  exact div_le_div_of_nonneg_right hh (Real.sqrt_nonneg _)

lemma grow_add (s : List Letter) (hy : ∀ᶠ i in R.l, rapidWave (Y i))
    (hw : ∀ᶠ i in R.l, rapidWave (W i))
    (ha : Growth R (fun i => waveNorm (run s (Y i))))
    (hb : Growth R (fun i => waveNorm (run s (W i)))) :
    Growth R (fun i => waveNorm (run s (Y i + W i))) := by
  apply grow_le (ha.add hb R.scale) (Eventually.of_forall fun _ => Quartic.wave_nonneg _)
  filter_upwards [hy,hw] with i hi hj
  rw [run_add s hi hj]
  exact Trial.wave_add (Words.rapid s hi) (Words.rapid s hj)

lemma Jets.add (hy : Jets R Y) (hw : Jets R W) : Jets R (fun i => Y i + W i) :=
  ⟨(hy.rapid.and hw.rapid).mono fun _ hi => add_rapid hi.1 hi.2,
    fun s => grow_add s hy.rapid hw.rapid (hy.growth s) (hw.growth s)⟩

lemma Jets.mul (hy : Jets R Y) (hx : Cost R false χ) : Jets R (fun i => χ i • Y i) := by
  refine ⟨hy.rapid.mono (fun _ hi => smul_rapid hi _),fun s => ?_⟩
  have ha : Growth R (fun i => ‖χ i‖) := hx
  apply grow_le (ha.mul (hy.growth s) R.scale) (Eventually.of_forall fun _ => Quartic.wave_nonneg _)
  filter_upwards [hy.rapid] with i hi
  rw [run_mul s hi,Trial.wave_smul (Words.rapid s hi)]

lemma Jets.sub (hy : Jets R Y) (hw : Jets R W) : Jets R (fun i => Y i - W i) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using hy.add (hw.mul (Cost.const R (-1:ℂ)))

end Corner.ModelTail
