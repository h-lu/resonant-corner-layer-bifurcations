module
public import Resonant.TransportFlow.Solve

@[expose] public noncomputable section
namespace Corner.TransportFlow
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Envelope Falloff
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {F G U V : ℝ → Line} {f g w u : Wave} {v : Normal} {M : Cylinder}
  {i j n m : ℕ} {k h a t z x b C : ℝ} {l : ℤ} {A B D : ℝ → Wave}
  {d e : ℝ → ℂ} {α β : ℂ} {r : Line}
open Harmonics Ripple
variable {P Q : ℝ → Wave → Wave} {q : Window v M} {W T : ℝ → Wave}


theorem Initial.prescribe (H : Initial v M P D) (hv : Calibrated v) (hm : ModelSmooth M)
    (ha : Amplitude A) (hb : Amplitude B) (he : Scalar e) :
    ∃ T W d, Solves v M P A T W d ∧
      ∀ k, bracket (Ripple.ground v) (B k + T k) = e k := by
  obtain ⟨T,W,d,hs⟩ := H.solve hv hm ha
  have h₁ := (hb.add hs.along).pair_fixed (ground_ok hv)
  have h₂ := Solves.add H.toOperator hs (H.freedom hv (he.sub h₁))
  rw [add_zero,add_zero] at h₂
  refine ⟨_,_,_,h₂,fun k => ?_⟩
  simp only [Pi.add_apply,Pi.sub_apply]
  rw [← add_assoc,Quartic.bracket_add (ground_ok hv)
    (add_rapid (hb.rapid _) (hs.along.rapid _)) (smul_rapid (ground_ok hv) _),
    Quartic.bracket_mul (ground_ok hv) (ground_ok hv),ground_norm hv,mul_one,
    add_sub_cancel]


end Corner.TransportFlow
