module
public import Resonant.Pencil.Shift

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


def start (v : Normal) (M : Cylinder) (U V : ℝ → Line) (k : ℝ) : Wave :=
  (-1:ℂ) • toWave U +
    ((-1:ℂ) * velocity M k * velocity M k) • shade V (Shear.warp M) +
    ((Complex.I * M.ρ^2 / 2) * velocity M k) • shade (dilation v) (Shear.twist M)

lemma start_eq (hv : Calibrated v) (hm : ModelSmooth M) (q : Window v M) (U V : ℝ → Line) :
    start v M U V q.k = q.adjust U V := by
  rw [start,vel hv hm]
  rfl

lemma start_ok (hv : Calibrated v) (hm : ModelSmooth M) (hf : Symbolic 2 (Envelope.first M))
    (hc : Corrections v M U V) : Amplitude (start v M U V) := by
  have hu := Falloff.response hv
    (((Falloff.ground hv).mul (Envelope.pot hm hf)).remainder hv).fast hc.direct
  have hw := Falloff.response hv (Falloff.ground hv).times.fast hc.slope
  have ht : Light (dilation v) := (Falloff.ground hv).times.times
  have hl := velocity_ok M
  exact ((Amplitude.scale (Scalar.const (-1)) (.wave hu)).add
    (.scale (((Scalar.const (-1)).mul hl).mul hl)
      ((Amplitude.wave hw).tint (Shear.warp_reg (frame hm))))).add
      (.scale ((Scalar.const (Complex.I * M.ρ^2 / 2)).mul hl)
        ((Amplitude.wave ht).tint (Shear.twist_reg (frame hm))))

lemma system (hv : Calibrated v) (hm : ModelSmooth M) (hf : Symbolic 2 (Envelope.first M))
    (hc : Corrections v M U V) (hZ : Peel.Table S M Z) :
    RaySeries.System v M (powers v M Z) (start v M U V) := by
  refine ⟨hv,hm,⟨(powers_ok hm hc.beta hZ 0).op,start_ok hv hm hf hc,
    fun q ht => ?_,fun _ hr q _ => shift hv hm hc.beta hZ hr q.k⟩,
    fun n => (powers_ok hm hc.beta hZ n).op⟩
  rw [first_power hv hm hZ ht,start_eq hv hm,← add_assoc]
  have he := q.cancel hv hm hc
  simpa [ht] using he


end Corner.Pencil
