module
public import Resonant.Pencil.Powers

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


lemma front_tint (hf : rapidWave f) (M : Cylinder) (r : Line) (i : Axis) (k : ℝ) :
    front M i k (f * Amplitude.color r) = front M i k f * Amplitude.color r := by
  fin_cases i
  · rfl
  · exact dz_tint hf _
  exact (smul_mul_assoc ..).symm

lemma row_tint (hf : rapidWave f) (v : Normal) (M : Cylinder) (Z : Peel.Entries)
    (r : Line) (i : Axis) (k : ℝ) :
    row v M Z i 0 k (f * Amplitude.color r) =
      row v M Z i 0 k f * Amplitude.color r := by
  simp only [row,product,Finset.sum_apply,front_tint hf,Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => mul_right_comm .. 

lemma main_tint (hv : Calibrated v) (hm : ModelSmooth M) (hb : Envelope.Smooth (betaZero v M))
    (hZ : Peel.Table S M Z) (r : Line) (k : ℝ) :
    main v M Z 0 k (Ripple.ground v * Amplitude.color r) =
      main v M Z 0 k (Ripple.ground v) * Amplitude.color r := by
  have hh := ((row_ok hm hb hZ 1 0).apply (Amplitude.base hv)).rapid k
  simp only [main,divisor,row_tint (ground_ok hv),sub_mul,smul_mul_assoc]
  rw [show dz (row v M Z 1 0 k (Ripple.ground v) * Amplitude.color r) =
    dz (row v M Z 1 0 k (Ripple.ground v)) * Amplitude.color r from dz_tint hh _]

lemma dx_tint (hf : rapidWave f) (hr : Envelope.Smooth r) :
    dx (f * Amplitude.color r) =
      dx f * Amplitude.color r + f * Amplitude.color (deriv r) := by
  funext z x
  exact ((has_dx hf z x).mul ((hr.1.differentiable (by simp) x).hasDerivAt.ofReal_comp)).deriv

lemma slow_tint (hf : rapidWave f) (hr : Envelope.Smooth r) (v : Normal) (M : Cylinder) (k : ℝ) :
    slow v M k (f * Amplitude.color r) =
      slow v M k f * Amplitude.color r + f * Amplitude.color (deriv r) := by
  rw [slow,slow,dx_tint hf hr,add_mul,smul_mul_assoc,mul_right_comm f (Amplitude.color r)]
  abel


end Corner.Pencil
