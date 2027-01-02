module
public import Resonant.CubicDecay.Product

@[expose] public noncomputable section
namespace Corner.CubicDecay
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Words
open Away WaveBounds
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {c C h t k a b z x : ℝ} {i j n m l : ℕ} {α β : ℂ}
  {f g u w : Wave} {s r : List Letter} {D : Letter} {p : Orbit.Plane}
  {A : RaySeries.Terms} {d₁ : Data 2} {D₁ : Set (Corner.E 2)}
  {ι : Type} {R : Regime ι} {F G : ι → Wave}
  {K B : Wave → ℝ} {φ : Orbit.Plane → ℂ}


open SupWave
variable {N : ι → ℕ} {Y : ι → Strip.Field} {P : Strip.Field}
  {X : ι → ℂ} {W : ι → Wave} {d : ℕ}

lemma majorant_x (hk : Majorant K) (n : ℕ) : Majorant (fun f => K (dx^[n] f)) := by
  induction n with
  | zero => exact hk
  | succ n ih => exact ih.pre .angle

lemma rapid_x (hf : rapidWave f) (n : ℕ) : rapidWave (dx^[n] f) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact dx_rapid ih

lemma demodulated (hv : Calibrated v) (hd : Geometry d₁) (hD : Label d₁ D₁)
    (hm : PlaneModel v d₁ D₁ M) (H : WaveGram.Approximation v M S L ψ c C A) :
    Slow (WaveBounds.regime v M S L ψ c C) actual := by
  intro n
  obtain ⟨K,hk,he⟩ := valuation
  have hg : Majorant (fun f => waveNorm f + K f) := (Majorant.word []).add hk
  obtain ⟨B,hB,ht⟩ := below hv hd hD hm H (majorant_x hg n) 0
  refine ⟨B,hB,?_⟩
  filter_upwards [ht] with q hq
  simp only [trunc,Triangular.eval,Finset.range_zero,Finset.sum_empty,sub_zero,pow_zero,
    mul_one] at hq
  have hh := rapid_x (demod_rapid q.frame.1 q.n) n
  exact ⟨hh,(le_add_of_nonneg_right (hk.nonneg _)).trans hq,fun z x =>
    (he hh z x).trans ((le_add_of_nonneg_left (Quartic.wave_nonneg _)).trans hq)⟩

end Corner.CubicDecay
