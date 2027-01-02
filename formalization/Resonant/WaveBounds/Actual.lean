module
public import Resonant.WaveBounds.Demodulate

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


lemma frequency (hm : ModelSmooth M) (v : Normal) (S : Scale) (L : Levels) (ψ : Traveling)
    (c C : ℝ) :
    Cost (regime v M S L ψ c C) false (fun q => (q.n:ℂ)) := by
  let R := regime v M S L ψ c C
  obtain ⟨B,hb,he⟩ := Ripple.vel_limit (v := v) hm
  have ht : Cost R false (fun q => (q.window.vel:ℂ)) :=
    Cost.of_le (Rate.const R hb.le) (Eventually.of_forall fun q => he q.window)
  apply (ht.mul ((Isolate.inv R).clm Complex.ofRealCLM)).congr
  filter_upwards with q
  change (q.n:ℂ) = ((q.h*(q.n:ℝ):ℝ):ℂ) * ((q.h⁻¹:ℝ):ℂ)
  have hp := q.band.valid.hp
  push_cast
  have hn : (q.h:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  field_simp

def actual (q : Point v M S L ψ c C) := demodulate q.n q.wave

theorem actual_tame (hv : Calibrated v) (hd : Geometry d₁) (hD : Label d₁ D₁)
    (hm : PlaneModel v d₁ D₁ M) (hr : Compass.Ready v M S L ψ c C) :
    Tame (regime v M S L ψ c C) actual :=
  (frame hv hd hD hm hr).demod (frequency hm.1 ..)


end Corner.WaveBounds
