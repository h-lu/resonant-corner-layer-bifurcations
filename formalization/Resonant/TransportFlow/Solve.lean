module
public import Resonant.TransportFlow.Primitive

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


lemma Operator.zero (hp : Operator P) (k : ℝ) : P k 0 = 0 := by
  simpa using hp.scale zero_rapid k 0

lemma Initial.single (H : Initial v M P D) (hv : Calibrated v) (hm : ModelSmooth M)
    (hf : Light F) :
    ∃ T W d, Solves v M P (fun _ => toWave F) T W d := by
  obtain ⟨U,hU,hu⟩ := Falloff.projected hv hf
  let r := moment F (row v.φ)
  have hr : Envelope.Smooth r := hf.pulse.moment (base hv)
  have h₁ := H.transport hv hm (primitive_reg hr)
  have h₂ : Solves v M P (fun _ => radial v (toWave U) - (-(avg r:ℂ)) • Ripple.ground v)
      0 (fun _ => toWave U) (fun _ => -(avg r:ℂ)) := by
    refine ⟨.zero,.wave hU,Scalar.const _,fun k => ?_,fun q _ => ?_⟩
    · simpa using radial_scale v zero_rapid 0
    rw [Pi.zero_apply,H.toOperator.zero,add_zero]
  have hs := Solves.add H.toOperator h₂ h₁
  have he : (fun _ : ℝ => radial v (toWave U) - (-(avg r:ℂ)) • Ripple.ground v) +
      (fun _ => -(Ripple.ground v * Amplitude.color (deriv (primitive r)))) =
      (fun _ => toWave F) := funext fun _ => inverse_eq hv hf hu
  rw [he] at hs
  exact ⟨_,_,_,hs⟩

theorem Initial.solve (H : Initial v M P D) (hv : Calibrated v) (hm : ModelSmooth M)
    (ha : Amplitude A) : ∃ T W d, Solves v M P A T W d := by
  induction ha with
  | wave hf => exact H.single hv hm hf
  | add _ _ h₁ h₂ =>
    obtain ⟨_,_,_,h₁⟩ := h₁
    obtain ⟨_,_,_,h₂⟩ := h₂
    exact ⟨_,_,_,Solves.add H.toOperator h₁ h₂⟩
  | scale h _ h₁ =>
    obtain ⟨_,_,_,h₁⟩ := h₁
    exact ⟨_,_,_,Solves.scale H.toOperator h₁ h⟩


end Corner.TransportFlow
