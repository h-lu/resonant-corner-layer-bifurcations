/-
The nearest-point and connectedness argument adapts the final part of
OAI.YauCounterexamples.weak_unique_continuation from OpenAI Math,
lean/OAI/Geometry/SmoothYau/Geometry/ZeroInterior.lean, revision
231fff3d84657fd4e36282e32c099d048bbe6b68. Apache-2.0, see the included
licenses/OpenAI-Math-LICENSE. Changes here use local C² representatives,
a continuous potential and the annular estimate of Corner.UC.zero_beyond.
-/
module
public import Resonant.Continuation.Ball

public noncomputable section
namespace Corner
open Set Filter Topology Metric
open scoped ContDiff
set_option autoImplicit false
variable {N : ℕ}

lemma UC.propagation (Ω : Set (E N)) (ho : IsOpen Ω) (hc : IsPreconnected Ω)
    (V w : Field N) (hv : ContinuousOn V Ω) (hw : ∀ x ∈ Ω, ContDiffAt ℝ 2 w x)
    (he : ∀ x ∈ Ω, -Lap w x + V x*w x = 0)
    (hz : ∃ U, IsOpen U ∧ U.Nonempty ∧ U ⊆ Ω ∧ EqOn w 0 U) : EqOn w 0 Ω := by
  let Z := {x | w =ᶠ[𝓝 x] 0}
  have hZ : IsOpen Z := isOpen_setOfPred_eventually_nhds
  have hit : (Ω ∩ Z).Nonempty := by
    obtain ⟨U,hU,⟨x,hx⟩,hs,h⟩ := hz
    exact ⟨x,hs hx,(hU.eventually_mem hx).mono fun _ ht => h ht⟩
  have hclosed : closure Z ∩ Ω ⊆ Z := by
    intro x hx
    by_contra hn
    obtain ⟨R,hR,hsub⟩ := Metric.isOpen_iff.mp ho x hx.2
    obtain ⟨y,hy,hyx⟩ := Metric.mem_closure_iff.mp hx.1 (R/4) (by positivity)
    have hne : Zᶜ.Nonempty := ⟨x,hn⟩
    have hzc := hZ.isClosed_compl
    obtain ⟨z,hz,hzd⟩ := hzc.exists_infDist_eq_dist hne y
    let r := infDist y Zᶜ
    have hr : 0 < r := (hzc.notMem_iff_infDist_pos hne).mp (by simpa using hy)
    have hr' : r ≤ dist y x := infDist_le_dist_of_mem hn
    have hin : closedBall y (2*r) ⊆ Ω := by
      intro t ht
      apply hsub
      rw [mem_closedBall] at ht
      rw [mem_ball]
      rw [dist_comm x y] at hyx
      linarith [dist_triangle t y x]
    have hball (t) (ht : t ∈ ball y r) : w t = 0 := by
      have ht' : t ∈ Z := by
        by_contra h
        have hh : r ≤ dist y t := infDist_le_dist_of_mem h
        exact hh.not_gt (by rwa [dist_comm,← mem_ball])
      exact (show w =ᶠ[𝓝 t] 0 from ht').eq_of_nhds
    exact hz (UC.zero_beyond hr (fun t ht => hw t (hin ht)) (hv.mono hin)
      (fun t ht => he t (hin ht)) hball (show dist z y = r by rw [dist_comm,← hzd]))
  intro x hx
  exact (show w =ᶠ[𝓝 x] 0 from hc.subset_of_closure_inter_subset hZ hit hclosed hx).eq_of_nhds

-- The annular calculation is dimension-free. Keep the frozen binder and its name.
set_option linter.unusedVariables false in
theorem continuation (hN : 2 ≤ N) (Ω : Set (E N)) (ho : IsOpen Ω) (hc : IsConnected Ω)
    (V w : Field N) (hv : Smooth Ω V) (hw : ∀ x ∈ Ω, ContDiffAt ℝ 2 w x)
    (he : ∀ x ∈ Ω, -Lap w x + V x*w x = 0)
    (hz : ∃ U, IsOpen U ∧ U.Nonempty ∧ U ⊆ Ω ∧ EqOn w 0 U) : EqOn w 0 Ω :=
  UC.propagation Ω ho hc.isPreconnected V w
    (fun x hx => (hv x hx).continuousAt.continuousWithinAt) hw he hz

end Corner
