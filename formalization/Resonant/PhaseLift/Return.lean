module
public import Resonant.PhaseLift.Charts

@[expose] public noncomputable section
namespace Corner.PhaseLift
open Set Filter Topology MeasureTheory Metric
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
open MovingJet RadialJet BlockSpeed
variable {k n m j l : ℕ} {x y u w : E k} {Φ Ψ : E k → ℝ} {F G Q : E k → E k}
    {a b c d s t r A B C H ε δ η ρ p : ℝ} {J K : E k →L[ℝ] E k} {tor : Bool}
open EndCriteria DilateField
variable {z : E k} {W : E k → E k} {f : PhaseEnergy} {σ : Angles → E k}
    {P : PhaseCoords k} {i : Fin 3}

theorem physical (hs : 0 < s) (h : Potential Φ F r)
    (hp : Reduced (pull s Φ) (actual s F) tor t (r/s) B C) :
    Reduced Φ F tor t r B C := by
  obtain ⟨z,hz,hj,f,hf,σ,hp,hb,hi⟩ := hp
  refine ⟨_,(root hs).mp hz,inertia hs h hz.1 hj,f,hf,_,phase hs h hp,
    (outside hs z).comp hb,fun a ha => ?_⟩
  obtain ⟨n,l,he,hu⟩ := hi a ha
  exact ⟨n,l,he,inertia hs h (hb.1 ha).1.1 hu⟩

theorem planar (h : DilateField.Sufficient a b) :
    ∃ ε > (0:ℝ), ∃ A > (0:ℝ), ∀ {Φ : E 2 → ℝ} {F : E 2 → E 2} {r t : ℝ},
      A < r/Real.sqrt |t| → MovingJet.Slice Φ F (radial b) (a*t) t r ε →
        Reduced Φ F false t r 0 0 := by
  obtain ⟨ε,hε,A,hA,H⟩ := h
  refine ⟨ε,hε,A,hA,fun hr hs => ?_⟩
  exact physical (Real.sqrt_pos.mpr (abs_pos.mpr hs.nonzero)) hs.potential
    (H hs.nonzero hr (DilateField.planar hs))

end Corner.PhaseLift
