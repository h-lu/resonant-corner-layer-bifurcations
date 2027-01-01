module
public import Resonant.Holo.Polydisc
public import Corner.Cluster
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
variable {k N : ℕ} {α : Type} {L : α → V →L[ℂ] W}
    {f : ComplexAmp k → V} {S : Set (ComplexAmp k)} {y : ComplexAmp k}

def direction (i : Fin k) : ComplexAmp k := EuclideanSpace.single i 1

lemma expand (x : ComplexAmp k) :
    ∑ i : Fin k, x i • direction i = x := by
  ext j
  change (EuclideanSpace.proj j : ComplexAmp k →L[ℂ] ℂ) _ = _
  rw [map_sum]
  simp [direction]

lemma analytic_probes [CompleteSpace V] [CompleteSpace W] (he : Separates L)
    (ho : IsOpen S) (hy : y ∈ S) (hc : ContinuousOn f S) (hs : Separate S direction L f) :
    AnalyticAt ℂ f y := by
  have h := separate_analytic he ho hy hc hs
    (fun i => (EuclideanSpace.proj i : ComplexAmp k →L[ℂ] ℂ)) Finset.univ
  have hid : shift direction (fun i => EuclideanSpace.proj i) y Finset.univ =
      (fun u => y+u) := by
    funext u
    exact congrArg (y + ·) (expand u)
  rw [hid] at h
  have ha : AnalyticAt ℂ (fun u : ComplexAmp k => u - y) y := analyticAt_id.sub analyticAt_const
  rw [← sub_self y] at h
  exact (h.comp (f := fun u => u - y) ha).congr (Eventually.of_forall fun u => by
    simp [Function.comp_def])


end Corner.Holo
