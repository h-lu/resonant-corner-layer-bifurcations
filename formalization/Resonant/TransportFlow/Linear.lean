module
public import Resonant.TransportFlow.Inputs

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


variable {W' T' : ℝ → Wave}

lemma Solves.add (hp : Operator P) (h₁ : Solves v M P A T W d)
    (h₂ : Solves v M P B T' W' e) : Solves v M P (A+B) (T+T') (W+W') (d+e) := by
  refine ⟨h₁.along.add h₂.along,h₁.next.add h₂.next,h₁.energy.add h₂.energy,fun k => ?_,fun q hq => ?_⟩
  · rw [Pi.add_apply,radial_add _ (h₁.along.rapid _) (h₂.along.rapid _),h₁.free,h₂.free,zero_add]
  simp only [Pi.add_apply,radial_add _ (h₁.next.rapid _) (h₂.next.rapid _),
    hp.add (h₁.along.rapid _) (h₂.along.rapid _),add_smul]
  rw [← h₁.equation q hq,← h₂.equation q hq]
  abel

lemma Solves.scale (hp : Operator P) (h₁ : Solves v M P A T W d)
    (he : Scalar e) : Solves v M P (fun k => e k • A k) (fun k => e k • T k)
      (fun k => e k • W k) (e*d) := by
  refine ⟨.scale he h₁.along,.scale he h₁.next,he.mul h₁.energy,fun k => ?_,fun q hq => ?_⟩
  · rw [radial_scale _ (h₁.along.rapid _),h₁.free,smul_zero]
  rw [radial_scale _ (h₁.next.rapid _),hp.scale (h₁.along.rapid _),← h₁.equation q hq,
    Pi.mul_apply,smul_sub,smul_add,smul_smul]

lemma Initial.freedom (H : Initial v M P D) (hv : Calibrated v) (he : Scalar e) :
    Solves v M P 0 (fun k => e k • Ripple.ground v) (fun k => e k • D k) 0 := by
  refine ⟨.scale he (.base hv),.scale he H.seed,Scalar.const 0,fun k => ?_,fun q hq => ?_⟩
  · rw [radial_scale _ (ground_ok hv),radial_ground hv,smul_zero]
  rw [radial_scale _ (H.seed.rapid _),H.scale (ground_ok hv),← smul_add,H.cancel q hq,
    smul_zero,Pi.zero_apply,zero_smul,sub_zero]
  rfl


end Corner.TransportFlow
