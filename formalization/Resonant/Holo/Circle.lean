module
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Topology.ContinuousMap.Compact

@[expose] public noncomputable section
namespace Corner.Holo
open Set Filter Topology Metric
open scoped Classical ContDiff Real
set_option autoImplicit false
set_option maxHeartbeats 280000
variable {Y V W : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    {r : ℝ} {z : ℂ}
abbrev Rim (r : ℝ) := ↥(sphere (0:ℂ) r)

def trace (f : C(Rim r,V)) (w : ℂ) :=
  if h : w ∈ sphere (0:ℂ) r then f ⟨w,h⟩ else 0

omit [NormedSpace ℂ V] in
lemma trace_eq (f : C(Rim r,V)) (w : Rim r) : trace f w = f w := dite_eq_left w.2

omit [NormedSpace ℂ V] in
lemma trace_cont (f : C(Rim r,V)) : ContinuousOn (trace f) (sphere 0 r) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact f.continuous.congr (fun w => (trace_eq f w).symm)

omit [NormedSpace ℂ V] in
lemma integrable (h : 0 < r) (f : C(Rim r,V)) : CircleIntegrable (trace f) 0 r :=
  (trace_cont f).circleIntegrable h.le

def contour (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] (h : 0 < r) :
    C(Rim r,V) →L[ℂ] V :=
  LinearMap.mkContinuous
    { toFun := fun f => circleIntegral (trace f) 0 r
      map_add' := by
        intro f g
        rw [← circleIntegral.integral_add (integrable h f) (integrable h g)]
        exact circleIntegral.integral_congr h.le fun w hw => by
          simp only [trace,dite_eq_left hw,ContinuousMap.add_apply]
      map_smul' := by
        intro a f
        change circleIntegral (trace (a • f)) 0 r = a • circleIntegral (trace f) 0 r
        rw [← circleIntegral.integral_smul]
        exact circleIntegral.integral_congr h.le fun w hw => by
          simp only [trace,dite_eq_left hw,ContinuousMap.smul_apply] }
    (2 * π * r) (fun f => circleIntegral.norm_integral_le_of_norm_le_const h.le
      (fun w hw => (congrArg norm (trace_eq f ⟨w,hw⟩)).le.trans (f.norm_coe_le_norm _)))

lemma map_contour [CompleteSpace V] [CompleteSpace W] (h : 0 < r) (f : C(Rim r,V))
    (L : V →L[ℂ] W) :
    L (contour V h f) = circleIntegral (fun w => L (trace f w)) 0 r := by
  change L (circleIntegral (trace f) 0 r) = _
  simp only [circleIntegral,← L.intervalIntegral_comp_comm (integrable h f).out,map_smul]


end Corner.Holo
