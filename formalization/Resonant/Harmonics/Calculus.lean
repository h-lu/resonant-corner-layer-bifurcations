module
public import Resonant.Harmonics.Amplitude

@[expose] public noncomputable section
namespace Corner.Harmonics
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Envelope Falloff
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {F G U V : ℝ → Line} {f g w u : Wave} {v : Normal} {M : Cylinder}
  {i j n m : ℕ} {k h a t z x b C : ℝ} {l : ℤ} {A B D : ℝ → Wave}
  {d e : ℝ → ℂ} {α β : ℂ} {r : Line}


lemma dx_real (hu : Pulse U) : dx (toWave U) = toWave (circle U) := by
  funext z x
  have he : ContDiff ℝ ∞ (fun y => U y z) :=
    (Envelope.smooth (hu.sym 0)).comp (contDiff_id.prodMk contDiff_const)
  exact ((he.differentiable (by simp) x).hasDerivAt.ofReal_comp).deriv

namespace Amplitude

lemma normal (ha : Amplitude A) : Amplitude (fun k => dz (A k)) := by
  induction ha with
  | wave hf =>
    simp only [Ripple.dz_real hf.pulse]
    exact wave hf.deriv
  | add a b i j =>
    simp only [Pi.add_apply,Ripple.add_z (a.rapid _) (b.rapid _)]
    exact i.add j
  | scale h a i =>
    simp_rw [Ripple.smul_z (a.rapid _)]
    exact scale h i

lemma angle (ha : Amplitude A) : Amplitude (fun k => dx (A k)) := by
  induction ha with
  | wave hf =>
    simp only [dx_real hf.pulse]
    exact wave hf.angle
  | add a b i j =>
    simp only [Pi.add_apply,Ripple.add_x (a.rapid _) (b.rapid _)]
    exact i.add j
  | scale h a i =>
    simp_rw [Ripple.smul_x (a.rapid _)]
    exact scale h i

lemma mul (ha : Amplitude A) (hg : Symbolic l G) :
    Amplitude (fun k => A k * toWave G) := by
  induction ha with
  | @wave F hf =>
    simp only [show toWave F * toWave G = toWave (F*G) by funext z x; simp [toWave]]
    exact wave (hf.mul hg)
  | add _ _ i j =>
    simp only [Pi.add_apply,add_mul]
    exact i.add j
  | scale h _ i =>
    simp_rw [smul_mul_assoc]
    exact scale h i

def color (r : Line) := angular (fun x => (r x:ℂ))

lemma tint (ha : Amplitude A) (hr : Envelope.Smooth r) :
    Amplitude (fun k => A k * color r) := by
  induction ha with
  | @wave F hf =>
    simp only [show toWave F * color r = toWave (fun x z => r x * F x z) by
      funext z x; simp [toWave,color,angular,mul_comm]]
    exact wave (hf.scale hr)
  | add _ _ i j =>
    simp only [Pi.add_apply,add_mul]
    exact i.add j
  | scale h _ i =>
    simp_rw [smul_mul_assoc]
    exact scale h i

end Amplitude


end Corner.Harmonics
