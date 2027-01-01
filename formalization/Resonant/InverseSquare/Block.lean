module
public import Resonant.InverseSquare.Separate
public import Resonant.Shapes.Choice

@[expose] public noncomputable section
namespace Corner.InverseSquare
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Crossing
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {F : Bool → Line} {f g : Line} {a b x y h c r s t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
open Centers Azimuth
variable {K : Set ℝ} {U : ℝ → Levels} {σ τ : Bool} {l k d q : ℕ}
variable {H : Family}
variable {Y : ℝ → Cylinder} {W : ℝ → Traveling} {P : Revolution}


theorem separate (hv : Calibrated v) (hi : ShapeInterval P.I K)
    (hm : ∀ ρ ∈ K, TorusModel v P ρ (Y ρ) ∧ Waves v (Y ρ) (U ρ) (W ρ))
    (hs : ShapeCenters v K U) :
    ∀ᵐ ρ ∂volume, ρ ∈ K → SeparateDegrees v (Y ρ) := by
  obtain ⟨_,a,b,hab,rfl⟩ := hi
  have hp : Icc a b ⊆ Ioi 0 := by
    intro ρ hρ
    have ht := (hm ρ hρ).1
    rw [mem_Ioi,← ht.2.2.1]
    exact ht.1.1
  obtain ⟨H,j,C,R⟩ := roots hv.2.2.2.2.1 hp measurableSet_Icc hs
  obtain ⟨d,hd⟩ := R.expand (hp (left_mem_Icc.mpr hab.le)) hv.2.2.2.2.1
  filter_upwards [sparse hd] with ρ hx hρ
  obtain ⟨hy,hw⟩ := hm ρ hρ
  have he := hy.2.2.1
  exact Sparse.separate (H := H) (d := d) R (by rw [he]; exact hx hρ)
    hv hy.1 hy.2.1 (by rwa [he]) (ψ := W ρ) (by rwa [he])

theorem full (hv : Calibrated v) (hi : ShapeInterval P.I K)
    (hm : ∀ ρ ∈ K, TorusModel v P ρ (Y ρ) ∧ Waves v (Y ρ) (U ρ) (W ρ))
    (hs : ShapeCenters v K U) :
    Full K {ρ ∈ K | SeparateDegrees v (Y ρ)} :=
  ⟨fun _ hx => hx.1,measure_mono_null
    (by exact fun _ hx h => hx.2 ⟨hx.1,h hx.1⟩) (ae_iff.mp (separate hv hi hm hs))⟩

theorem block (hv : Calibrated v) (hi : ShapeInterval P.I K) (hs : InnerSum v P K Y)
    (hm : ∀ ρ ∈ K, TorusModel v P ρ (Y ρ) ∧ Waves v (Y ρ) (U ρ) (W ρ) ∧
      OnePair v (Y ρ) (U ρ) (W ρ) ∧ (SeparateDegrees v (Y ρ) → LowMeridian v (Y ρ) (U ρ)))
    (he : TorusExpansion v K Y U W) (hb : ShapeBounds v K Y U W) (hc : ShapeCenters v K U)
    (hg : ∀ᵐ ρ ∂volume, ρ ∈ K → SeparateDegrees v (Y ρ) → Interaction v (Y ρ) (U ρ) (W ρ)) :
    ∃ T, BlockAnalysis v P K T := by
  let G := {ρ ∈ K | SeparateDegrees v (Y ρ) ∧ Interaction v (Y ρ) (U ρ) (W ρ)}
  have ha : ∀ᵐ ρ ∂volume, ρ ∈ K → ρ ∈ G := by
    filter_upwards [separate hv hi (Y := Y) (U := U) (W := W)
      (fun ρ hρ => ⟨(hm ρ hρ).1,(hm ρ hρ).2.1⟩) hc,hg] with ρ hd ht hρ
    exact ⟨hρ,hd hρ,ht hρ (hd hρ)⟩
  refine ⟨⟨Y,U,W,G⟩,hs,?_,he,hb,hc,⟨fun _ h => h.1,measure_mono_null
    (by exact fun _ h hz => h.2 (hz h.1)) (ae_iff.mp ha)⟩,?_⟩
  · intro ρ hρ
    obtain ⟨hy,hw,ho,hl⟩ := hm ρ hρ
    exact ⟨hy,hw,Centers.law hv hy.1 hw,ho,hl⟩
  intro ρ hρ
  exact ⟨hρ.2.1,hρ.2.2,(hm ρ hρ.1).2.2.2 hρ.2.1⟩


end Corner.InverseSquare
