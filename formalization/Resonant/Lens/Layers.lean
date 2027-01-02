module
public import Resonant.Lens.Symbols

@[expose] public noncomputable section
namespace Corner.Lens
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Outside RefBuild Mobile Shore Sample NormalODE
variable {N : ℕ} {d e : Data N} {x y : E N} {s t r : ℝ} {i j k m : ℕ}
    {p q g : Field N} {ι κ X Y Z : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
open Gauge OuterPath
variable {M : Setup N} {L L' A B : ℝ} {v : Normal} {R : Whorl.Branches M.P v}
variable {b : ι → Probe M} {p₀ : Probe M} {f g u w : Piece N}


lemma Cost.either (hf : Cost b L A f) (hg : Cost b L A g)
    (hu : ∀ i, (b i).read u =ᶠ[𝓝 (b i).loc] (b i).read f ∨
      (b i).read u =ᶠ[𝓝 (b i).loc] (b i).read g) : Cost b L A u := by
  refine split hu ?_ ?_
  · exact (hf.reindex _).congr fun i => i.property
  exact (hg.reindex _).congr fun i => i.property

abbrev Transform (N : ℕ) := Site N → (E N → Line) → E N → Line

def picked (R : Whorl.Branches M.P v) (j : ℕ) (T : Transform N) : Piece N :=
  fun a D h x => T a (R.layer a D j) x (a.tube.ρ x/h)

def sampled (R : Whorl.Branches M.P v) (j : ℕ) : Piece N :=
  fun a D h => sample a.tube.ρ h (R.layer a D j)

namespace Focus
variable (H : Focus b L) (R : Whorl.Branches M.P v)
include H

lemma branches (j : ℕ) (T : Transform N)
    (ht : ∀ (a : Site N) (Y Z : E N → Line) (x : E N),
      Y =ᶠ[𝓝 x] Z → T a Y x = T a Z x)
    (h : ∀ W, Whorl.Expressed M.P (idx j) W →
      Cost b L A (readout (fun a => T a (W a)))) :
    Cost b L A (picked R j T) := by
  refine (h _ (R.lower.bound j)).either (h _ (R.upper.bound j)) fun i => ?_
  have lift (W : Profile N)
      (he : Sample.along (Gauge.layer R (b i).D j) (b i).c =ᶠ[𝓝 (b i).spot.point]
        Sample.along W (b i).c) :
      (b i).read (picked R j T) =ᶠ[𝓝 (b i).loc]
        (b i).read (readout (fun a => T a (W a))) := by
    filter_upwards [(continuousAt_snd : ContinuousAt Prod.snd (b i).loc).eventually
      he.eventuallyEq_nhds] with z hz
    let a := (b i).c.run z.2.1
    have hw : R.layer a (b i).D j =ᶠ[𝓝 z.2.2] W a :=
      hz.comp_tendsto (continuousAt_const.prodMk_nhds continuousAt_id)
    exact congrFun (ht a _ _ _ hw) _
  by_cases hc : (b i).c.base.tube.π (b i).x ∈ (b i).D
  · exact Or.inl (lift _ (Gauge.local_low R (b i).label (H.tube i) hc _ j))
  exact Or.inr (lift _ (Gauge.local_high R (b i).label (H.tube i) hc _ j))

lemma samples (j : ℕ) : Cost b L (-1) (sampled R j) :=
  H.branches R j (fun _ => id) (fun _ _ _ _ h => h.eq_of_nhds)
    (fun _ h => H.linear (h.mono (idx_le _)))

lemma remaining (j : ℕ) : Cost b L 0 (sampled R (j+1)) :=
  H.branches R (j+1) (fun _ => id) (fun _ _ _ _ h => h.eq_of_nhds)
    (fun _ h => H.bounded (h.mono (idx_succ _)))

lemma horizontal (j : ℕ) : Cost b L (-1) (picked R j (fun _ => RefBuild.slow)) :=
  H.branches R j _ (fun _ _ _ _ h => PulseBase.slow_local h)
    (fun _ h => H.linear (h.slow.mono (idx_le _)))

lemma middle (j : ℕ) : Cost b L 0 (picked R j (fun a => RefBuild.mixed a.tube.ρ)) :=
  H.branches R j _ (fun _ _ _ _ h => PulseBase.mixed_local h _)
    (fun _ h => H.bounded (h.mixed.mono (by have := idx_le j; omega)))

end Focus

end Corner.Lens
