module
public import Resonant.Curve.Vector

@[expose] public noncomputable section
namespace Corner.Curve
open Set Filter Topology Metric MeasureTheory TopologicalSpace Physical Outside
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 500000
variable {d : Data 2} {D : Set (E 2)} {T : Collar d}
  {x y w e : E 2} {f : Field 2} {g u : ℝ → E 2} {F : E 2 → E 2}
  {a b c r s t h ρ z : ℝ} {v : Normal}


lemma Along.zero (H : Along T F) (hg : Stream.Path F g) (ht : g t ∈ RefBuild.region T) :
    HasDerivAt (T.ρ ∘ g) 0 t := by
  have hr := ((RefBuild.coord_smooth T _ ht).differentiableAt (by simp)).hasFDerivAt
  have h := hr.comp_hasDerivAt t (hg t)
  rw [H.orth _ ht] at h
  exact h

lemma Along.surface_open (hd : Geometry d) (H : Along T F) (hg : Stream.Path F g) :
    IsOpen (g ⁻¹' d.surface) := by
  rw [isOpen_iff_mem_nhds]
  intro t ht
  obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff_ball.mp
    ((hg t).continuousAt.eventually (T.near hd ht))
  have hz (s : ℝ) (hs : s ∈ ball t ε) := H.zero hg (he s hs)
  apply mem_of_superset (ball_mem_nhds t hε)
  intro s hs
  have hc := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball t ε).isPreconnected
    (show DifferentiableOn ℝ (T.ρ ∘ g) (ball t ε) from fun s hs =>
      (hz s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (hz s hs).deriv) hs (mem_ball_self hε)
  have hr : T.ρ (g s) = 0 := hc.trans (T.base hd ht).1
  have hm := T.local_info (g s) (he s hs)
  have h : g s = T.π (g s) := by
    simpa only [Data.atR,hr,zero_smul,add_zero] using hm.2.2.2.2.1
  rw [mem_preimage,h]
  exact hm.2.2.2.1

lemma Along.surface (hd : Geometry d) (H : Along T F) (hg : Stream.Path F g)
    (hx : g 0 ∈ d.surface) : range g ⊆ d.surface := by
  have hc : IsClopen (g ⁻¹' d.surface) :=
    ⟨hd.surface_compact.isClosed.preimage hg.diff.continuous,H.surface_open hd hg⟩
  have he := hc.eq_univ ⟨0,hx⟩
  exact range_subset_iff.mpr fun t => (show t ∈ g ⁻¹' d.surface by rw [he]; trivial)

lemma Along.fixed (hd : Geometry d) (hD : Label d D) (H : Along T F)
    (hg : Stream.Path F g) (hx : g 0 ∈ D) : ∀ t, g t ∈ D := by
  have hp := (isPreconnected_range hg.diff.continuous).subset_connectedComponentIn
    (mem_range_self 0) (H.surface hd hg (hD.1 hx))
  exact range_subset_iff.mp (hp.trans (hD.2 _ hx))


end Corner.Curve
