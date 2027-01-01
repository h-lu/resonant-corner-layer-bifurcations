module
public import Resonant.Pencil.ProductRule

@[expose] public noncomputable section
namespace Corner.Pencil
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Envelope Falloff
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {F G U V : ℝ → Line} {f g w u : Wave} {v : Normal} {M : Cylinder}
  {i j n m : ℕ} {k h a t z x b C : ℝ} {l : ℤ} {A B D : ℝ → Wave}
  {d e : ℝ → ℂ} {α β : ℂ} {r : Line}
open Harmonics Ripple
variable {P Q : ℝ → Wave → Wave} {q : Window v M} {W T : ℝ → Wave}
open Strip TransportFlow
variable {S : Scale} {Z : Peel.Entries} {I J : Axis} {Y : Strip.Field}


lemma rate (hm : ModelSmooth M) (k : ℝ) :
    -(2*Complex.I*M.ρ^2) * velocity M k = -factor M k := by
  have h₀ : (M.ρ:ℂ) ≠ 0 := by exact_mod_cast hm.1.ne'
  rw [velocity,factor]
  field_simp

lemma transport_tint (hf : rapidWave f) (hr : Envelope.Smooth r) (v : Normal)
    (hm : ModelSmooth M) (k : ℝ) :
    transport v M k (f * Amplitude.color r) =
      transport v M k f * Amplitude.color r - factor M k • (f * Amplitude.color (deriv r)) := by
  rw [transport,transport,rate hm,slow_tint hf hr,smul_add,sub_mul,smul_mul_assoc,smul_mul_assoc,
    neg_smul,neg_smul]
  abel

lemma shift (hv : Calibrated v) (hm : ModelSmooth M) (hb : Envelope.Smooth (betaZero v M))
    (hZ : Peel.Table S M Z) (hr : Envelope.Smooth r) (k : ℝ) :
    powers v M Z 0 k (Ripple.ground v * Amplitude.color r) =
      powers v M Z 0 k (Ripple.ground v) * Amplitude.color r -
        factor M k • (Ripple.ground v * Amplitude.color (deriv r)) := by
  simp only [powers,free,Pi.add_apply,main_tint hv hm hb hZ,transport_tint (ground_ok hv) hr _ hm,
    add_mul]
  abel


end Corner.Pencil
