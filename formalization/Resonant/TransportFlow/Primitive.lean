module
public import Resonant.TransportFlow.Linear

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


lemma radial_color (v : Normal) (hf : rapidWave f) (r : Line) :
    radial v (f * Amplitude.color r) = radial v f * Amplitude.color r :=
  radial_tint v hf _

lemma Initial.transport (H : Initial v M P D) (hv : Calibrated v) (hm : ModelSmooth M)
    (hr : Envelope.Smooth r) :
    Solves v M P (fun _ => -(Ripple.ground v * Amplitude.color (deriv r)))
      (fun k => (factor M k)⁻¹ • (Ripple.ground v * Amplitude.color r))
      (fun k => (factor M k)⁻¹ • (D k * Amplitude.color r)) 0 := by
  have he := (coefficient M).inv (fun k _ => nonzero hm k)
  have hg := (Amplitude.base hv).tint hr
  have hd := H.seed.tint hr
  refine ⟨.scale he hg,.scale he hd,Scalar.const 0,fun k => ?_,fun q hq => ?_⟩
  · rw [radial_scale _ (hg.rapid k),radial_color _ (ground_ok hv),radial_ground hv,zero_mul,smul_zero]
  rw [radial_scale _ (hd.rapid q.k),radial_color _ (H.seed.rapid q.k),H.scale (hg.rapid q.k),
    H.shift _ hr q hq,← smul_add,← add_sub_assoc,← add_mul,H.cancel q hq,zero_mul,
    zero_sub,smul_neg,inv_smul_smul₀ (nonzero hm _),Pi.zero_apply,zero_smul,sub_zero]

lemma inverse_eq (hv : Calibrated v) (hf : Light F) {U : ℝ → Line}
    (hU : Response v (Envelope.remainder v F) U) :
    radial v (toWave U) - (-(avg (moment F (row v.φ)):ℂ)) • Ripple.ground v +
      -(Ripple.ground v * Amplitude.color (deriv (primitive (moment F (row v.φ))))) = toWave F := by
  funext z x
  have hr := hf.pulse.moment (base hv)
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.neg_apply,Pi.mul_apply,
    radial_real v hU.1,Amplitude.color,angular,Ripple.ground,toWave,row,(primitive_d hr x).deriv]
  rw [show applyNormal v (U x) z = Envelope.remainder v F x z from hU.eq x z,Envelope.remainder]
  push_cast
  ring


end Corner.TransportFlow
